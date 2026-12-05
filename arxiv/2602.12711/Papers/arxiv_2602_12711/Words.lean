module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitatsu Tomita, Tomohiro I, "Another Way to
   Lower the Bound for Distinct Squares", arXiv:2602.12711, https://arxiv.org/abs/2602.12711.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Lex

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.WLOG

/-!
# Combinatorics on Words, Lyndon Words, and Squares for `arXiv:2602.12711`

This module formalizes the word-combinatorial preliminaries from Section 2 of
Eitatsu Tomita and Tomohiro I, *"Another Way to Lower the Bound for Distinct Squares"*
(`arXiv:2602.12711`):

- Integer powers `wordPow`, fractional powers `fracPow`, periods `IsPeriod`, primitivity
  `IsPrimitive`, squares `IsSquare`, and conjugacy classes `conjClass` / `conjPowers`.
- Lyndon words `IsLyndon` (`define:lyndon`, `main.tex:174-178`) together with the equivalence
  between conjugacy-class minimality and proper-suffix strict minimality, and
  `lyndon_smallest_period` (`lemma:lyndon_period`, `main.tex:179-184`).
- Unique primitive roots, unique Lyndon roots of squares, and the disjoint decomposition of
  `squares w` by Lyndon root (`main.tex:186-204`).
- Concrete verification of the paper's example `z = aab` (`main.tex:168-170`).
-/

public section

namespace Papers.arxiv_2602_12711

section PowersAndRotations

variable {α : Type*}

/-- The `k`-fold concatenation `x^k` of a word `x`. -/
def wordPow (x : List α) (k : ℕ) : List α :=
  (List.replicate k x).flatten

@[simp]
theorem wordPow_zero (x : List α) : wordPow x 0 = [] := by
  simp [wordPow]

@[simp]
theorem wordPow_succ (x : List α) (k : ℕ) : wordPow x (k + 1) = x ++ wordPow x k := by
  simp [wordPow, List.replicate_succ]

theorem wordPow_one (x : List α) : wordPow x 1 = x := by
  simp [wordPow]

theorem wordPow_two (x : List α) : wordPow x 2 = x ++ x := by
  simp [wordPow]

@[simp]
theorem wordPow_nil (k : ℕ) : wordPow ([] : List α) k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simpa using ih

@[simp]
theorem length_wordPow (x : List α) (k : ℕ) : (wordPow x k).length = k * x.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem wordPow_add (x : List α) (m n : ℕ) :
    wordPow x (m + n) = wordPow x m ++ wordPow x n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, List.append_assoc]

theorem wordPow_succ_right (x : List α) (k : ℕ) :
    wordPow x (k + 1) = wordPow x k ++ x := by
  rw [wordPow_add, wordPow_one]

theorem wordPow_mul (x : List α) (m n : ℕ) :
    wordPow x (m * n) = wordPow (wordPow x m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, wordPow_add, ih, wordPow_succ_right]

theorem getElem_wordPow {x : List α} {k i : ℕ} (hi : i < (wordPow x k).length) :
    (wordPow x k)[i] = x[i % x.length]'(Nat.mod_lt _ (by
      rw [length_wordPow] at hi
      exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi)) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    have hxpos : 0 < x.length := by
      rw [length_wordPow] at hi
      exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
    simp only [wordPow_succ]
    rw [List.getElem_append]
    split_ifs with hlt
    · congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hle : x.length ≤ i := Nat.le_of_not_lt hlt
      have hi' : i - x.length < (wordPow x k).length := by
        rw [length_wordPow] at hi ⊢
        rw [Nat.succ_mul] at hi
        omega
      rw [ih hi']
      congr 1
      rw [Nat.mod_eq_sub_mod hle]

/-- Indexing into a cyclic rotation `x.rotate r` of a word `x`. -/
theorem getElem_rotate' {x : List α} (r : ℕ) {i : ℕ} (hi : i < (x.rotate r).length) :
    (x.rotate r)[i] = x[(r + i) % x.length]'(Nat.mod_lt _ (by
      rw [List.length_rotate] at hi; omega)) := by
  have hi' : i < x.length := by simpa using hi
  have hxpos : 0 < x.length := by omega
  have hrot : x.rotate r = x.drop (r % x.length) ++ x.take (r % x.length) := by
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.le_of_lt (Nat.mod_lt r hxpos))]
  have hrm : r % x.length < x.length := Nat.mod_lt r hxpos
  simp only [hrot]
  rw [List.getElem_append]
  split_ifs with hlt
  · rw [List.getElem_drop]
    congr 1
    rw [List.length_drop] at hlt
    have hsum : r % x.length + i < x.length := by omega
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hsum]
  · rw [List.getElem_take]
    congr 1
    rw [List.length_drop] at hlt ⊢
    have hge : x.length ≤ r % x.length + i := by omega
    have hlt2 : r % x.length + i - x.length < x.length := by omega
    rw [← Nat.mod_add_mod, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    omega

/-- The fractional power `x^{m/|x|}` of length `m` (returning `[]` if `x = []`). -/
def fracPow (x : List α) (m : ℕ) : List α :=
  if hx : x = [] then []
  else List.ofFn fun i : Fin m ↦ x[i.1 % x.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hx))

@[simp]
theorem fracPow_nil (m : ℕ) : fracPow ([] : List α) m = [] := by
  simp [fracPow]

@[simp]
theorem fracPow_zero (x : List α) : fracPow x 0 = [] := by
  unfold fracPow
  split_ifs <;> simp

@[simp]
theorem length_fracPow {x : List α} (hx : x ≠ []) (m : ℕ) : (fracPow x m).length = m := by
  simp [fracPow, hx]

theorem getElem_fracPow {x : List α} (hx : x ≠ []) (m i : ℕ) (hi : i < (fracPow x m).length) :
    (fracPow x m)[i] = x[i % x.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hx)) := by
  simp [fracPow, hx]

@[simp]
theorem fracPow_length (x : List α) : fracPow x x.length = x := by
  by_cases hx : x = []
  · simp [hx]
  · refine List.ext_getElem (length_fracPow hx x.length) fun i hi _ ↦ ?_
    rw [getElem_fracPow hx _ _ hi]
    have hix : i < x.length := by rwa [length_fracPow hx] at hi
    congr 1
    exact Nat.mod_eq_of_lt hix

theorem fracPow_mul (x : List α) (k : ℕ) : fracPow x (k * x.length) = wordPow x k := by
  by_cases hx : x = []
  · simp [hx]
  · refine List.ext_getElem (by rw [length_fracPow hx, length_wordPow]) fun i hi hi' ↦ ?_
    rw [getElem_fracPow hx _ _ hi, getElem_wordPow hi']

theorem fracPow_take {x : List α} (hx : x ≠ []) {k m : ℕ} (h : k ≤ m) :
    (fracPow x m).take k = fracPow x k := by
  refine List.ext_getElem (by rw [List.length_take, length_fracPow hx, length_fracPow hx]; omega)
    fun i hi hi' ↦ ?_
  rw [List.getElem_take, getElem_fracPow hx _ _ (by rw [length_fracPow hx] at hi' ⊢; omega),
    getElem_fracPow hx _ _ hi']

theorem fracPow_isPrefix_of_le {x : List α} (hx : x ≠ []) {k m : ℕ} (h : k ≤ m) :
    fracPow x k <+: fracPow x m := by
  rw [← fracPow_take hx h]
  exact List.take_prefix k (fracPow x m)

theorem fracPow_dropLast {x : List α} (hx : x ≠ []) (m : ℕ) :
    (fracPow x m).dropLast = fracPow x (m - 1) := by
  rw [List.dropLast_eq_take, length_fracPow hx, fracPow_take hx (Nat.sub_le m 1)]

theorem fracPow_tail {x : List α} (hx : x ≠ []) {m : ℕ} (hm : 0 < m) :
    (fracPow x m).tail = fracPow (x.rotate 1) (m - 1) := by
  have hx1 : x.rotate 1 ≠ [] := by
    intro h
    exact hx (List.length_eq_zero_iff.mp (by simpa using congrArg List.length h))
  refine List.ext_getElem
    (by rw [List.length_tail, length_fracPow hx, length_fracPow hx1]) fun i hi hi' ↦ ?_
  have him : i + 1 < m := by rw [length_fracPow hx1] at hi'; omega
  rw [List.getElem_tail, getElem_fracPow hx m (i + 1) (by rw [length_fracPow hx]; omega),
    getElem_fracPow hx1 (m - 1) i hi', getElem_rotate' 1]
  congr 1
  rw [List.length_rotate, Nat.add_mod_mod, Nat.add_comm]

theorem fracPow_drop_take {x : List α} (hx : x ≠ []) {d k m : ℕ} (h : d + k ≤ m) :
    ((fracPow x m).drop d).take k = fracPow (x.rotate d) k := by
  have hxd : x.rotate d ≠ [] := by
    intro h0
    exact hx (List.length_eq_zero_iff.mp (by simpa using congrArg List.length h0))
  refine List.ext_getElem
    (by rw [List.length_take, List.length_drop, length_fracPow hx, length_fracPow hxd]; omega)
    fun i hi hi' ↦ ?_
  have hik : i < k := by rwa [length_fracPow hxd] at hi'
  rw [List.getElem_take, List.getElem_drop,
    getElem_fracPow hx m (d + i) (by rw [length_fracPow hx]; omega),
    getElem_fracPow hxd k i hi', getElem_rotate' d]
  congr 1
  rw [List.length_rotate, Nat.add_mod_mod]

theorem fracPow_rotate_isInfix_fracPow {x : List α} (hx : x ≠ []) {r k m : ℕ}
    (h : r % x.length + k ≤ m) :
    fracPow (x.rotate r) k <:+: fracPow x m := by
  rw [← List.rotate_mod, ← fracPow_drop_take hx h]
  exact (List.take_prefix k _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem fracPow_rotate_isInfix_wordPow {x : List α} (hx : x ≠ []) {r k d : ℕ}
    (h : r % x.length + k ≤ d * x.length) :
    fracPow (x.rotate r) k <:+: wordPow x d := by
  rw [← fracPow_mul]
  exact fracPow_rotate_isInfix_fracPow hx h

end PowersAndRotations

section PeriodsAndPrimitivity

variable {α : Type*}

/-- An integer `p` is a period of `w` if `1 ≤ p ≤ |w|` and `w = (w.take p)^{|w|/p}`
(`main.tex:151`). -/
def IsPeriod (w : List α) (p : ℕ) : Prop :=
  0 < p ∧ p ≤ w.length ∧ w = fracPow (w.take p) w.length

theorem isPeriod_self {w : List α} (hw : w ≠ []) : IsPeriod w w.length :=
  ⟨List.length_pos_iff.mpr hw, le_rfl, by simp [List.take_length]⟩

theorem isPeriod_iff_getElem (w : List α) (p : ℕ) :
    IsPeriod w p ↔
      0 < p ∧ p ≤ w.length ∧
        ∀ (i : ℕ) (hi : i + p < w.length), w[i]'(by omega) = w[i + p] := by
  constructor
  · rintro ⟨hp, hpl, heq⟩
    refine ⟨hp, hpl, fun i hi ↦ ?_⟩
    have hne : w.take p ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_take, List.length_nil] at this
      omega
    have hget_eq : ∀ {l₁ l₂ : List α} (_ : l₁ = l₂) {j : ℕ}
        (hj1 : j < l₁.length) (hj2 : j < l₂.length), l₁[j] = l₂[j] := by
      rintro l _ rfl _ _ _; rfl
    have h1 := hget_eq heq (j := i) (by omega) (by rw [length_fracPow hne]; omega)
    have h2 := hget_eq heq (j := i + p) hi (by rw [length_fracPow hne]; omega)
    rw [h1, h2, getElem_fracPow hne, getElem_fracPow hne]
    congr 1
    rw [List.length_take_of_le hpl, Nat.add_mod_right]
  · rintro ⟨hp, hpl, hget⟩
    refine ⟨hp, hpl, ?_⟩
    have hne : w.take p ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_take, List.length_nil] at this
      omega
    refine List.ext_getElem (by rw [length_fracPow hne]) fun i hi hi' ↦ ?_
    rw [getElem_fracPow hne _ _ hi', List.getElem_take]
    have hlen : (w.take p).length = p := List.length_take_of_le hpl
    suffices ∀ k : ℕ, ∀ (j : ℕ) (hj : j < w.length), j < (k + 1) * p →
        w[j] = w[j % p]'(by have := Nat.mod_lt j hp; omega) by
      simpa only [hlen] using this (i / p) i hi (by
        have := Nat.div_add_mod i p
        have := Nat.mod_lt i hp
        nlinarith)
    intro k
    induction k with
    | zero =>
      intro j hj hjp
      simp only [zero_add, one_mul] at hjp
      congr 1
      exact (Nat.mod_eq_of_lt hjp).symm
    | succ k ih =>
      intro j hj hjp
      by_cases hlt : j < p
      · congr 1
        exact (Nat.mod_eq_of_lt hlt).symm
      · have hle : p ≤ j := Nat.le_of_not_lt hlt
        have hstep : w[j - p]'(by omega) = w[j] := by
          simpa [Nat.sub_add_cancel hle] using hget (j - p) (by omega)
        rw [← hstep, ih (j - p) (by omega) (by rw [Nat.succ_mul] at hjp; omega)]
        congr 1
        exact (Nat.mod_eq_sub_mod hle).symm

theorem isPeriod_iff_exists_fracPow (w : List α) (p : ℕ) :
    IsPeriod w p ↔ ∃ x : List α, x.length = p ∧ 0 < p ∧ p ≤ w.length ∧ w = fracPow x w.length := by
  constructor
  · rintro ⟨hp, hpl, heq⟩
    exact ⟨w.take p, List.length_take_of_le hpl, hp, hpl, heq⟩
  · rintro ⟨x, hxp, hp, hpl, heq⟩
    have hx : x ≠ [] := List.ne_nil_of_length_pos (by omega)
    have htake : w.take p = x := by
      rw [heq, fracPow_take hx hpl, ← hxp, fracPow_length]
    exact ⟨hp, hpl, by rw [htake]; exact heq⟩

/-- A word `w` is primitive if it cannot be written as `x^k` for any word `x` and `k ≥ 2`
(`main.tex:152`). -/
def IsPrimitive (w : List α) : Prop :=
  ∀ (x : List α) (k : ℕ), 2 ≤ k → w ≠ wordPow x k

theorem IsPrimitive.ne_nil {w : List α} (hw : IsPrimitive w) : w ≠ [] := by
  intro h
  exact hw [] 2 le_rfl (by simp [h])

theorem IsPrimitive.length_pos {w : List α} (hw : IsPrimitive w) : 0 < w.length :=
  List.length_pos_iff.mpr hw.ne_nil

/-- Two commuting words `x ++ y = y ++ x` are integer powers of a common word. -/
theorem exists_common_root_of_append_eq_append :
    ∀ {x y : List α}, x ++ y = y ++ x →
      ∃ (r : List α) (p q : ℕ), x = wordPow r p ∧ y = wordPow r q := by
  intro x y h
  suffices ∀ n : ℕ, ∀ (x y : List α), x.length + y.length ≤ n → x ++ y = y ++ x →
      ∃ (r : List α) (p q : ℕ), x = wordPow r p ∧ y = wordPow r q from
    this (x.length + y.length) x y le_rfl h
  intro n
  induction n with
  | zero =>
    intro x y hlen _
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], 0, 0, by simp [hx], by simp [hy]⟩
  | succ n ih =>
    intro x y hlen hcomm
    by_cases hx : x = []
    · exact ⟨y, 0, 1, by simp [hx], by simp⟩
    by_cases hy : y = []
    · exact ⟨x, 1, 0, by simp, by simp [hy]⟩
    have hxpos : 0 < x.length := List.length_pos_iff.mpr hx
    have hypos : 0 < y.length := List.length_pos_iff.mpr hy
    by_cases hxy : x.length ≤ y.length
    · have hpref : x <+: y := by
        have ht := congrArg (List.take x.length) hcomm
        rw [List.take_left, List.take_append_of_le_length hxy] at ht
        rw [ht]
        exact List.take_prefix _ _
      obtain ⟨z, rfl⟩ := hpref
      have hzcomm : x ++ z = z ++ x :=
        List.append_cancel_left (as := x) (by simpa [List.append_assoc] using hcomm)
      have hlen' : x.length + z.length ≤ n := by
        rw [List.length_append] at hlen; omega
      obtain ⟨r, p, q, rfl, rfl⟩ := ih x z hlen' hzcomm
      exact ⟨r, p, p + q, rfl, (wordPow_add r p q).symm⟩
    · have hyx : y.length ≤ x.length := by omega
      have hpref : y <+: x := by
        have ht := congrArg (List.take y.length) hcomm.symm
        rw [List.take_left, List.take_append_of_le_length hyx] at ht
        rw [ht]
        exact List.take_prefix _ _
      obtain ⟨z, rfl⟩ := hpref
      have hzcomm : z ++ y = y ++ z :=
        List.append_cancel_left (as := y) (by simpa [List.append_assoc] using hcomm)
      have hlen' : z.length + y.length ≤ n := by
        rw [List.length_append] at hlen; omega
      obtain ⟨r, p, q, rfl, rfl⟩ := ih z y hlen' hzcomm
      exact ⟨r, q + p, q, (wordPow_add r q p).symm, rfl⟩

/-- Every nonempty word is a positive power of a primitive word. -/
theorem exists_primitive_root :
    ∀ {w : List α}, w ≠ [] → ∃ (x : List α) (k : ℕ), IsPrimitive x ∧ 1 ≤ k ∧ w = wordPow x k := by
  suffices ∀ n : ℕ, ∀ (w : List α), w.length ≤ n → w ≠ [] →
      ∃ (x : List α) (k : ℕ), IsPrimitive x ∧ 1 ≤ k ∧ w = wordPow x k from
    fun {w} hw ↦ this w.length w le_rfl hw
  intro n
  induction n with
  | zero =>
    intro w hlen hw
    exact absurd (List.length_eq_zero_iff.mp (by omega)) hw
  | succ n ih =>
    intro w hlen hw
    classical
    by_cases hprim : IsPrimitive w
    · exact ⟨w, 1, hprim, le_rfl, (wordPow_one w).symm⟩
    · simp only [IsPrimitive, not_forall, Classical.not_not] at hprim
      obtain ⟨y, k, hk, rfl⟩ := hprim
      have hy : y ≠ [] := fun h0 ↦ hw (by simp [h0])
      have hypos : 0 < y.length := List.length_pos_iff.mpr hy
      have hylen : y.length ≤ n := by
        rw [length_wordPow] at hlen
        have : 2 * y.length ≤ k * y.length := Nat.mul_le_mul_right _ hk
        omega
      obtain ⟨x, m, hxprim, hm, rfl⟩ := ih y hylen hy
      exact ⟨x, m * k, hxprim, Nat.mul_pos hm (by omega), (wordPow_mul x m k).symm⟩

/-- Uniqueness of the primitive root and exponent of a nonempty word. -/
theorem primitive_root_unique {x y : List α} {a b : ℕ}
    (hx : IsPrimitive x) (hy : IsPrimitive y) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (heq : wordPow x a = wordPow y b) : x = y ∧ a = b := by
  have hxpos : 0 < x.length := hx.length_pos
  have hypos : 0 < y.length := hy.length_pos
  have hcomm : x ++ y = y ++ x := by
    by_cases ha1 : a = 1
    · subst ha1
      rw [wordPow_one] at heq
      by_cases hb1 : b = 1
      · subst hb1; rw [wordPow_one] at heq; subst heq; rfl
      · exact (hx y b (by omega) heq).elim
    by_cases hb1 : b = 1
    · subst hb1
      rw [wordPow_one] at heq
      exact (hy x a (by omega) heq.symm).elim
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    have hsum : x.length + y.length ≤ (wordPow x a).length := by
      have hlen1 : 2 * x.length ≤ (wordPow x a).length := by
        rw [length_wordPow]; exact Nat.mul_le_mul_right _ ha2
      have hlen2 : 2 * y.length ≤ (wordPow x a).length := by
        rw [heq, length_wordPow]; exact Nat.mul_le_mul_right _ hb2
      omega
    have hxy_take : x ++ y = (wordPow x a).take (x.length + y.length) := by
      refine List.ext_getElem (by rw [List.length_append, List.length_take]; omega)
        fun i hi hi' ↦ ?_
      rw [List.getElem_take]
      have hi_sum : i < x.length + y.length := by simpa using hi
      have hiu : i < (wordPow x a).length := by omega
      rw [List.getElem_append]
      split_ifs with hlt
      · rw [getElem_wordPow hiu]
        congr 1
        exact (Nat.mod_eq_of_lt hlt).symm
      · have hle : x.length ≤ i := Nat.le_of_not_lt hlt
        have hiy : i - x.length < y.length := by omega
        have hiy_u : i - x.length < (wordPow y b).length := by
          rw [← heq]; omega
        have hy_eq : y[i - x.length] = (wordPow y b)[i - x.length] := by
          rw [getElem_wordPow hiy_u]
          congr 1
          exact (Nat.mod_eq_of_lt hiy).symm
        have hu_eq : (wordPow y b)[i - x.length] = (wordPow x a)[i - x.length]'(by omega) := by
          simp only [heq]
        rw [hy_eq, hu_eq, getElem_wordPow, getElem_wordPow]
        congr 1
        exact (Nat.mod_eq_sub_mod hle).symm
    have hyx_take : y ++ x = (wordPow y b).take (y.length + x.length) := by
      have hsum' : y.length + x.length ≤ (wordPow y b).length := by rw [← heq]; omega
      refine List.ext_getElem (by rw [List.length_append, List.length_take]; omega)
        fun i hi hi' ↦ ?_
      rw [List.getElem_take]
      have hi_sum : i < y.length + x.length := by simpa using hi
      have hiu : i < (wordPow y b).length := by omega
      rw [List.getElem_append]
      split_ifs with hlt
      · rw [getElem_wordPow hiu]
        congr 1
        exact (Nat.mod_eq_of_lt hlt).symm
      · have hle : y.length ≤ i := Nat.le_of_not_lt hlt
        have hix : i - y.length < x.length := by omega
        have hix_u : i - y.length < (wordPow x a).length := by rw [heq]; omega
        have hx_eq : x[i - y.length] = (wordPow x a)[i - y.length] := by
          rw [getElem_wordPow hix_u]
          congr 1
          exact (Nat.mod_eq_of_lt hix).symm
        have hu_eq : (wordPow x a)[i - y.length] = (wordPow y b)[i - y.length]'(by omega) := by
          simp only [heq]
        rw [hx_eq, hu_eq, getElem_wordPow, getElem_wordPow]
        congr 1
        exact (Nat.mod_eq_sub_mod hle).symm
    rw [hxy_take, hyx_take, heq, Nat.add_comm]
  obtain ⟨r, p, q, hxr, hyr⟩ := exists_common_root_of_append_eq_append hcomm
  have hp1 : p = 1 := by
    by_cases hp0 : p = 0
    · exact absurd (by simpa [hp0] using hxr) hx.ne_nil
    · by_contra hne
      exact hx r p (by omega) hxr
  have hq1 : q = 1 := by
    by_cases hq0 : q = 0
    · exact absurd (by simpa [hq0] using hyr) hy.ne_nil
    · by_contra hne
      exact hy r q (by omega) hyr
  have hxy : x = y := by rw [hxr, hyr, hp1, hq1, wordPow_one]
  refine ⟨hxy, ?_⟩
  have hlen := congrArg List.length heq
  rw [length_wordPow, length_wordPow, hxy] at hlen
  exact Nat.eq_of_mul_eq_mul_right hypos hlen

theorem rotate_wordPow (x : List α) (k r : ℕ) :
    (wordPow x k).rotate r = wordPow (x.rotate r) k := by
  by_cases hx : x = []
  · simp [hx]
  · have hxr : x.rotate r ≠ [] := by
      intro h0
      exact hx (List.length_eq_zero_iff.mp (by simpa using congrArg List.length h0))
    refine List.ext_getElem
      (by rw [List.length_rotate, length_wordPow, length_wordPow, List.length_rotate])
      fun i hi hi' ↦ ?_
    rw [getElem_rotate' r hi, getElem_wordPow, getElem_wordPow hi', getElem_rotate' r]
    congr 1
    rw [length_wordPow, List.length_rotate, Nat.mod_mul_left_mod, Nat.add_mod_mod]

theorem isPrimitive_rotate {x : List α} (hx : IsPrimitive x) (r : ℕ) :
    IsPrimitive (x.rotate r) := by
  intro y k hk heq
  have hback : x = wordPow (y.rotate (x.length - r % x.length)) k := by
    have h1 := congrArg (fun l ↦ l.rotate (x.length - r % x.length)) heq
    rw [List.rotate_rotate, rotate_wordPow] at h1
    have hmod : (r + (x.length - r % x.length)) % x.length = 0 := by
      have hlt : r % x.length < x.length := Nat.mod_lt r hx.length_pos
      calc (r + (x.length - r % x.length)) % x.length
          = (r % x.length + (x.length - r % x.length)) % x.length := by rw [Nat.mod_add_mod]
        _ = x.length % x.length := by rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        _ = 0 := Nat.mod_self _
    rw [← List.rotate_mod, hmod, List.rotate_zero] at h1
    exact h1
  exact hx _ k hk hback

theorem isPrimitive_rotate_iff (x : List α) (r : ℕ) :
    IsPrimitive (x.rotate r) ↔ IsPrimitive x := by
  constructor
  · intro h
    by_cases hx : x = []
    · subst hx
      simpa using h
    · have hlen : 0 < x.length := List.length_pos_iff.mpr hx
      have hback : (x.rotate r).rotate (x.length - r % x.length) = x := by
        rw [List.rotate_rotate, ← List.rotate_mod]
        have hlt : r % x.length < x.length := Nat.mod_lt r hlen
        have hmod : (r + (x.length - r % x.length)) % x.length = 0 := by
          calc (r + (x.length - r % x.length)) % x.length
              = (r % x.length + (x.length - r % x.length)) % x.length := by rw [Nat.mod_add_mod]
            _ = x.length % x.length := by rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]
            _ = 0 := Nat.mod_self _
        rw [hmod, List.rotate_zero]
      rw [← hback]
      exact isPrimitive_rotate h _
  · exact fun h ↦ isPrimitive_rotate h r

/-- Distinct cyclic shifts `< |x|` of a primitive word are pairwise distinct. -/
theorem rotate_inj_of_isPrimitive {x : List α} (hx : IsPrimitive x) {i j : ℕ}
    (hi : i < x.length) (hj : j < x.length) (heq : x.rotate i = x.rotate j) : i = j := by
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this hj hi heq.symm (Ne.symm hne) (by omega)
  have hd : 0 < j - i := by omega
  have hdl : j - i < x.length := by omega
  have hfix : x.rotate (j - i) = x := by
    have h1 := congrArg (fun l ↦ l.rotate (x.length - i)) heq
    rw [List.rotate_rotate, List.rotate_rotate] at h1
    have hleft : (i + (x.length - i)) % x.length = 0 := by
      rw [Nat.add_sub_of_le (Nat.le_of_lt hi), Nat.mod_self]
    have hright : (j + (x.length - i)) % x.length = j - i := by
      have : j + (x.length - i) = x.length + (j - i) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hdl]
    rw [← List.rotate_mod x (i + _), hleft, List.rotate_zero,
      ← List.rotate_mod x (j + _), hright] at h1
    exact h1.symm
  rw [List.rotate_eq_drop_append_take (Nat.le_of_lt hdl)] at hfix
  have hcomm : x.take (j - i) ++ x.drop (j - i) = x.drop (j - i) ++ x.take (j - i) := by
    rw [List.take_append_drop, hfix]
  obtain ⟨r, p, q, hp, hq⟩ := exists_common_root_of_append_eq_append hcomm
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    have hlen := congrArg List.length hp
    rw [hpz, wordPow_zero, List.length_nil, List.length_take] at hlen
    omega
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hqz : q = 0 := by omega
    have hlen := congrArg List.length hq
    rw [hqz, wordPow_zero, List.length_nil, List.length_drop] at hlen
    omega
  have hxpow : x = wordPow r (p + q) := by
    rw [← List.take_append_drop (j - i) x, hp, hq, ← wordPow_add]
  exact hx r (p + q) (by omega) hxpow

/-- A word is a square if it is of the form `x ++ x` for a nonempty word `x` (`main.tex:154`). -/
def IsSquare (w : List α) : Prop :=
  ∃ x : List α, x ≠ [] ∧ w = x ++ x

theorem isSquare_iff (w : List α) : IsSquare w ↔ ∃ x : List α, x ≠ [] ∧ w = x ++ x :=
  Iff.rfl

theorem isSquare_iff_take_drop (w : List α) :
    IsSquare w ↔ 0 < w.length ∧ w.length % 2 = 0 ∧
      w.take (w.length / 2) = w.drop (w.length / 2) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxpos : 0 < x.length := List.length_pos_iff.mpr hx
    have hlen : (x ++ x).length = 2 * x.length := by rw [List.length_append]; omega
    refine ⟨by omega, by omega, ?_⟩
    have hhalf : (x ++ x).length / 2 = x.length := by omega
    rw [hhalf, List.take_left, List.drop_left]
  · rintro ⟨hpos, heven, htd⟩
    refine ⟨w.take (w.length / 2), ?_, ?_⟩
    · intro h0
      have := congrArg List.length h0
      rw [List.length_take, List.length_nil] at this
      omega
    · conv_lhs => rw [← List.take_append_drop (w.length / 2) w, ← htd]

instance instDecidablePredIsSquare [DecidableEq α] : DecidablePred (IsSquare (α := α)) :=
  fun w ↦ decidable_of_iff' _ (isSquare_iff_take_drop w)

theorem isSquare_iff_exists_primitive (w : List α) :
    IsSquare w ↔ ∃ (x : List α) (r : ℕ), IsPrimitive x ∧ 1 ≤ r ∧ w = wordPow x (2 * r) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, r, hx, hr, rfl⟩ := exists_primitive_root hu
    refine ⟨x, r, hx, hr, ?_⟩
    rw [Nat.two_mul, wordPow_add]
  · rintro ⟨x, r, hx, hr, rfl⟩
    refine ⟨wordPow x r, ?_, ?_⟩
    · intro h0
      have := congrArg List.length h0
      rw [length_wordPow, List.length_nil] at this
      have := hx.length_pos
      nlinarith
    · rw [Nat.two_mul, wordPow_add]

end PeriodsAndPrimitivity

section FactorsAndConjugacy

variable {α : Type*} [DecidableEq α]

/-- The finite set `Fac_w` of all factors (contiguous subwords) of `w` (`main.tex:193`). -/
def factors (w : List α) : Finset (List α) :=
  (Finset.range (w.length + 1)).biUnion fun i ↦
    (Finset.range (w.length + 1 - i)).image fun d ↦ (w.drop i).take d

theorem mem_factors_iff {w x : List α} : x ∈ factors w ↔ x <:+: w := by
  simp only [factors, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, _, d, _, rfl⟩
    exact (List.take_prefix d (w.drop i)).isInfix.trans (List.drop_suffix i w).isInfix
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp; omega, x.length, by simp; omega, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]

@[simp]
theorem nil_mem_factors (w : List α) : [] ∈ factors w :=
  mem_factors_iff.mpr List.nil_infix

@[simp]
theorem self_mem_factors (w : List α) : w ∈ factors w :=
  mem_factors_iff.mpr (List.infix_refl w)

theorem length_le_of_mem_factors {w x : List α} (hx : x ∈ factors w) : x.length ≤ w.length :=
  (mem_factors_iff.mp hx).length_le

theorem isInfix_trans_mem_factors {w x y : List α} (hxy : x <:+: y) (hy : y ∈ factors w) :
    x ∈ factors w :=
  mem_factors_iff.mpr (hxy.trans (mem_factors_iff.mp hy))

/-- The finite set `Fac_w(ℓ)` of factors of `w` of length `ℓ` (`main.tex:194`). -/
def factorsLen (w : List α) (ℓ : ℕ) : Finset (List α) :=
  (factors w).filter fun x ↦ x.length = ℓ

theorem mem_factorsLen_iff {w x : List α} {ℓ : ℕ} :
    x ∈ factorsLen w ℓ ↔ x ∈ factors w ∧ x.length = ℓ := by
  simp [factorsLen]

theorem factorsLen_zero (w : List α) : factorsLen w 0 = {[]} := by
  ext x
  simp only [mem_factorsLen_iff, List.length_eq_zero_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ nil_mem_factors w, h⟩⟩

theorem factorsLen_eq_empty_of_gt {w : List α} {ℓ : ℕ} (h : w.length < ℓ) :
    factorsLen w ℓ = ∅ := by
  ext x
  simp only [mem_factorsLen_iff, Finset.notMem_empty, iff_false, not_and]
  intro hx hlen
  have := length_le_of_mem_factors hx
  omega

/-- The finite set `SQ_w` of all distinct squares occurring in `w` (`main.tex:196`). -/
def squares (w : List α) : Finset (List α) :=
  (factors w).filter IsSquare

theorem mem_squares_iff {w s : List α} : s ∈ squares w ↔ s ∈ factors w ∧ IsSquare s := by
  simp [squares]

/-- The conjugacy class `[z]` of cyclic rotations of `z` (`main.tex:159`). -/
def conjClass (z : List α) : Finset (List α) :=
  (Finset.range z.length).image fun i ↦ z.rotate i

theorem mem_conjClass_iff {z x : List α} :
    x ∈ conjClass z ↔ ∃ i < z.length, z.rotate i = x := by
  simp [conjClass]

theorem self_mem_conjClass {z : List α} (hz : z ≠ []) : z ∈ conjClass z :=
  mem_conjClass_iff.mpr ⟨0, List.length_pos_iff.mpr hz, List.rotate_zero z⟩

theorem rotate_mem_conjClass {z : List α} (hz : z ≠ []) (r : ℕ) : z.rotate r ∈ conjClass z :=
  mem_conjClass_iff.mpr ⟨r % z.length, Nat.mod_lt r (List.length_pos_iff.mpr hz),
    List.rotate_mod z r⟩

theorem length_eq_of_mem_conjClass {z x : List α} (hx : x ∈ conjClass z) :
    x.length = z.length := by
  obtain ⟨i, _, rfl⟩ := mem_conjClass_iff.mp hx
  exact List.length_rotate z i

theorem perm_of_mem_conjClass {z x : List α} (hx : x ∈ conjClass z) : x.Perm z := by
  obtain ⟨i, _, rfl⟩ := mem_conjClass_iff.mp hx
  exact List.rotate_perm z i

theorem isPrimitive_of_mem_conjClass {z x : List α} (hz : IsPrimitive z) (hx : x ∈ conjClass z) :
    IsPrimitive x := by
  obtain ⟨i, _, rfl⟩ := mem_conjClass_iff.mp hx
  exact isPrimitive_rotate hz i

theorem conjClass_eq_of_mem {z x : List α} (hx : x ∈ conjClass z) : conjClass x = conjClass z := by
  obtain ⟨i, hi, rfl⟩ := mem_conjClass_iff.mp hx
  have hz : z ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hzr : z.rotate i ≠ [] := by
    intro h0; exact hz (List.length_eq_zero_iff.mp (by simpa using congrArg List.length h0))
  ext y
  rw [mem_conjClass_iff, mem_conjClass_iff]
  constructor
  · rintro ⟨j, _, rfl⟩
    rw [List.rotate_rotate]
    exact ⟨(i + j) % z.length, Nat.mod_lt _ (by omega), List.rotate_mod z (i + j)⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(z.length - i + k) % z.length, ?_, ?_⟩
    · rw [List.length_rotate]
      exact Nat.mod_lt _ (by omega)
    · rw [List.rotate_rotate, ← List.rotate_mod]
      have hmod : (i + (z.length - i + k) % z.length) % z.length = k := by
        rw [Nat.add_mod_mod]
        have : i + (z.length - i + k) = z.length + k := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
      rw [hmod]

theorem card_conjClass_of_isPrimitive {z : List α} (hz : IsPrimitive z) :
    (conjClass z).card = z.length := by
  rw [conjClass, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  exact rotate_inj_of_isPrimitive hz hi hj hij

/-- The set `[z]_m = { x^{m/|x|} | x ∈ [z] }` of length-`m` factors of `z^∞` (`main.tex:163`). -/
def conjPowers (z : List α) (m : ℕ) : Finset (List α) :=
  (conjClass z).image fun x ↦ fracPow x m

theorem mem_conjPowers_iff {z u : List α} {m : ℕ} :
    u ∈ conjPowers z m ↔ ∃ x ∈ conjClass z, fracPow x m = u := by
  simp [conjPowers]

theorem length_eq_of_mem_conjPowers {z u : List α} {m : ℕ} (hz : z ≠ [])
    (hu : u ∈ conjPowers z m) : u.length = m := by
  obtain ⟨x, hx, rfl⟩ := mem_conjPowers_iff.mp hu
  have hne : x ≠ [] := List.ne_nil_of_length_pos (by
    rw [length_eq_of_mem_conjClass hx]
    exact List.length_pos_iff.mpr hz)
  exact length_fracPow hne m

end FactorsAndConjugacy

section LyndonWords

variable {α : Type*} [LinearOrder α]

/-- Auxiliary lexicographic characterization: `u < v` iff `u` is a proper prefix of `v` or there is
a first mismatch index where `u[k] < v[k]`. -/
theorem lex_lt_of_isPrefix_ne {u v : List α} (hp : u <+: v) (hne : u ≠ v) : u < v := by
  obtain ⟨t, rfl⟩ := hp
  have ht : t ≠ [] := fun h0 ↦ hne (by simp [h0])
  cases t with
  | nil => exact (ht rfl).elim
  | cons a l =>
    change List.Lex (· < ·) u (u ++ a :: l)
    simpa only [List.append_nil] using
      List.Lex.append_left (· < ·) (List.Lex.nil (a := a) (l := l)) u

theorem lex_append_left_iff (p u v : List α) : p ++ u < p ++ v ↔ u < v := by
  induction p with
  | nil => simp
  | cons a p ih =>
    change List.Lex (· < ·) (a :: (p ++ u)) (a :: (p ++ v)) ↔ u < v
    rw [List.lex_cons_iff]
    exact ih

private theorem lex_le_append_left_iff (p u v : List α) : p ++ u ≤ p ++ v ↔ u ≤ v := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, lex_append_left_iff, List.append_right_inj]

theorem lex_lt_append_of_not_isPrefix {u v : List α} (huv : u < v) (hnp : ¬ u <+: v)
    (a b : List α) : u ++ a < v ++ b := by
  induction u generalizing v with
  | nil => exact (hnp (List.nil_prefix)).elim
  | cons x u ih =>
    cases v with
    | nil =>
      change List.Lex (· < ·) (x :: u) [] at huv
      cases huv
    | cons y v =>
      change List.Lex (· < ·) (x :: u) (y :: v) at huv
      cases huv with
      | rel hxy => exact List.Lex.rel hxy
      | cons huv' =>
        have hnp' : ¬ u <+: v := fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
        exact List.Lex.cons (ih huv' hnp')

theorem lex_lt_of_eq_length_append {u v : List α} (hlen : u.length = v.length) (huv : u < v)
    (a b : List α) : u ++ a < v ++ b := by
  apply lex_lt_append_of_not_isPrefix huv
  intro hp
  have hEq : u = v := hp.eq_of_length hlen
  exact (ne_of_lt huv) hEq

theorem lex_le_of_eq_length_append {u v : List α} (hlen : u.length = v.length) (a b : List α)
    (h : u ++ a ≤ v ++ b) : u ≤ v := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge h (lex_lt_of_eq_length_append hlen.symm hlt b a)

/-- **Definition (`define:lyndon`, `main.tex:174-178`)**: a word `z` is a Lyndon word if it is
primitive and lexicographically smallest in its conjugacy class `[z]`. -/
def IsLyndon (z : List α) : Prop :=
  IsPrimitive z ∧ ∀ x ∈ conjClass z, z ≤ x

theorem IsLyndon.isPrimitive {z : List α} (hz : IsLyndon z) : IsPrimitive z := hz.1

theorem IsLyndon.ne_nil {z : List α} (hz : IsLyndon z) : z ≠ [] := hz.1.ne_nil

theorem IsLyndon.length_pos {z : List α} (hz : IsLyndon z) : 0 < z.length := hz.1.length_pos

theorem IsLyndon.le_of_mem_conjClass {z x : List α} (hz : IsLyndon z) (hx : x ∈ conjClass z) :
    z ≤ x := hz.2 x hx

theorem IsLyndon.lt_of_mem_conjClass_ne {z x : List α} (hz : IsLyndon z) (hx : x ∈ conjClass z)
    (hne : x ≠ z) : z < x :=
  lt_of_le_of_ne (hz.le_of_mem_conjClass hx) hne.symm

/-- **Equivalence in `define:lyndon` (`main.tex:176-177`)**: `z` is a Lyndon word if and only if
`z ≠ []` and `z < z.drop i` for every `1 ≤ i < z.length`. -/
theorem isLyndon_iff_lt_proper_suffix (z : List α) :
    IsLyndon z ↔ z ≠ [] ∧ ∀ i : ℕ, 1 ≤ i → i < z.length → z < z.drop i := by
  constructor
  · intro hz
    refine ⟨hz.ne_nil, fun i hi1 hil ↦ ?_⟩
    set u := z.take i
    set v := z.drop i
    have huv : u ++ v = z := List.take_append_drop i z
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by simp [u]; omega)
    have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by simp [v]; omega)
    have hv_lt_len : v.length < z.length := by simp [v]; omega
    by_contra hle
    push Not at hle
    by_cases hpref : v <+: z
    · obtain ⟨w, hw⟩ := hpref
      have hwu : w.length = u.length := by
        have h1 := congrArg List.length huv
        have h2 := congrArg List.length hw
        rw [List.length_append] at h1 h2
        omega
      have hvu_mem : v ++ u ∈ conjClass z := by
        refine mem_conjClass_iff.mpr ⟨i, hil, ?_⟩
        rw [List.rotate_eq_drop_append_take (Nat.le_of_lt hil)]
      have hwv_mem : w ++ v ∈ conjClass z := by
        refine mem_conjClass_iff.mpr ⟨v.length, hv_lt_len, ?_⟩
        rw [List.rotate_eq_drop_append_take (Nat.le_of_lt hv_lt_len), ← hw,
          List.drop_left, List.take_left]
      have h1 : w ≤ u := by
        have hzw : v ++ w ≤ v ++ u := by rw [hw]; exact hz.le_of_mem_conjClass hvu_mem
        exact (lex_le_append_left_iff v w u).mp hzw
      have h2 : u ≤ w := by
        have hzu : u ++ v ≤ w ++ v := by rw [huv]; exact hz.le_of_mem_conjClass hwv_mem
        exact lex_le_of_eq_length_append hwu.symm v v hzu
      have hwu_eq : w = u := le_antisymm h1 h2
      have hcomm : u ++ v = v ++ u := by rw [huv, ← hw, hwu_eq]
      obtain ⟨r, p, q, hp, hq⟩ := exists_common_root_of_append_eq_append hcomm
      have hp_pos : 1 ≤ p := by
        by_contra hp0
        have hpz : p = 0 := by omega
        exact hu_ne (by simpa [hpz] using hp)
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have hqz : q = 0 := by omega
        exact hv_ne (by simpa [hqz] using hq)
      exact hz.1 r (p + q) (by omega) (by rw [← huv, hp, hq, ← wordPow_add])
    · have hv_lt : v < z := lt_of_le_of_ne hle (fun hEq ↦ hv_lt_len.ne (congrArg List.length hEq))
      have hvu_lt : v ++ u < z ++ [] := lex_lt_append_of_not_isPrefix hv_lt hpref u []
      rw [List.append_nil] at hvu_lt
      have hvu_mem : v ++ u ∈ conjClass z :=
        mem_conjClass_iff.mpr ⟨i, hil, List.rotate_eq_drop_append_take (Nat.le_of_lt hil)⟩
      exact not_lt_of_ge (hz.le_of_mem_conjClass hvu_mem) hvu_lt
  · rintro ⟨hzne, hsuf⟩
    refine ⟨?_, ?_⟩
    · intro x k hk heq
      have hxne : x ≠ [] := fun h0 ↦ hzne (by simp [heq, h0])
      have hxpos : 0 < x.length := List.length_pos_iff.mpr hxne
      have hxlt : x.length < z.length := by
        rw [heq, length_wordPow]
        have : 2 * x.length ≤ k * x.length := Nat.mul_le_mul_right _ hk
        omega
      have hdrop : z.drop x.length = wordPow x (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        rw [heq]
        conv_lhs => rw [hk1, Nat.add_comm, wordPow_add, wordPow_one, List.drop_left]
      have hpref : z.drop x.length <+: z := by
        rw [hdrop, heq]
        have hk1 : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk1, wordPow_add]
        exact List.prefix_append _ _
      have hne : z.drop x.length ≠ z := fun h ↦ by
        have := congrArg List.length h
        rw [List.length_drop] at this
        omega
      exact not_lt_of_gt (lex_lt_of_isPrefix_ne hpref hne) (hsuf x.length hxpos hxlt)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_conjClass_iff.mp hx
      by_cases hi0 : i = 0
      · simp [hi0]
      · have hlt : z < z.drop i := hsuf i (by omega) hi
        have hnp : ¬ z <+: z.drop i := fun hp ↦ by
          have := hp.length_le
          rw [List.length_drop] at this
          omega
        have hrot : z.rotate i = z.drop i ++ z.take i :=
          List.rotate_eq_drop_append_take (Nat.le_of_lt hi)
        rw [hrot]
        have hlt' : z ++ [] < z.drop i ++ z.take i :=
          lex_lt_append_of_not_isPrefix hlt hnp [] (z.take i)
        rw [List.append_nil] at hlt'
        exact le_of_lt hlt'

instance instDecidablePredIsLyndon : DecidablePred (IsLyndon (α := α)) := fun z ↦
  decidable_of_iff
    (z ≠ [] ∧ ∀ i ∈ Finset.range z.length, 1 ≤ i → z < z.drop i)
    (by
      rw [isLyndon_iff_lt_proper_suffix]
      simp only [Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi1 hil ↦ h2 i hil hi1⟩,
             fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hil hi1 ↦ h2 i hi1 hil⟩⟩)

/-- **Lemma `lemma:lyndon_period` (`main.tex:179-184`)**: the smallest period of a Lyndon word `z`
is `|z|`. -/
theorem lyndon_smallest_period {z : List α} (hz : IsLyndon z) {p : ℕ} (hp : IsPeriod z p) :
    z.length ≤ p := by
  by_contra hlt
  push Not at hlt
  have hget := (isPeriod_iff_getElem z p).mp hp
  have hsuf_eq : z.drop p = z.take (z.length - p) := by
    refine List.ext_getElem
      (by rw [List.length_drop, List.length_take]; omega) fun i hi hi' ↦ ?_
    rw [List.getElem_drop, List.getElem_take]
    have hidx : i + p < z.length := by rw [List.length_drop] at hi; omega
    have hcomm : p + i = i + p := Nat.add_comm p i
    simpa only [hcomm] using (hget.2.2 i hidx).symm
  have hpref : z.drop p <+: z := by
    rw [hsuf_eq]
    exact List.take_prefix _ _
  have hne : z.drop p ≠ z := fun h ↦ by
    have := congrArg List.length h
    rw [List.length_drop] at this
    omega
  have hlt1 : z.drop p < z := lex_lt_of_isPrefix_ne hpref hne
  have hlt2 : z < z.drop p := ((isLyndon_iff_lt_proper_suffix z).mp hz).2 p hget.1 hlt
  exact lt_asymm hlt1 hlt2

/-- A Lyndon word `z` has unique period `|z|`. -/
theorem lyndon_isPeriod_iff {z : List α} (hz : IsLyndon z) {p : ℕ} :
    IsPeriod z p ↔ p = z.length :=
  ⟨fun hp ↦ le_antisymm hp.2.1 (lyndon_smallest_period hz hp),
   fun h ↦ h ▸ isPeriod_self hz.ne_nil⟩

/-- Every primitive word has a unique Lyndon word in its conjugacy class (`main.tex:186-188`). -/
theorem existsUnique_lyndon_of_isPrimitive {x : List α} (hx : IsPrimitive x) :
    ∃! z : List α, IsLyndon z ∧ x ∈ conjClass z := by
  have hne : (conjClass x).Nonempty := ⟨x, self_mem_conjClass hx.ne_nil⟩
  let z := (conjClass x).min' hne
  have hz_mem : z ∈ conjClass x := Finset.min'_mem _ hne
  have hcc_eq : conjClass z = conjClass x := conjClass_eq_of_mem hz_mem
  have hz_prim : IsPrimitive z := isPrimitive_of_mem_conjClass hx hz_mem
  have hz_lyn : IsLyndon z := ⟨hz_prim, fun y hy ↦ Finset.min'_le _ y (hcc_eq ▸ hy)⟩
  have hx_mem : x ∈ conjClass z := by rw [hcc_eq]; exact self_mem_conjClass hx.ne_nil
  refine ⟨z, ⟨hz_lyn, hx_mem⟩, ?_⟩
  rintro z' ⟨hz'_lyn, hx_mem'⟩
  have hcc' : conjClass z' = conjClass z := by
    rw [← conjClass_eq_of_mem hx_mem', conjClass_eq_of_mem hx_mem]
  have hz_in_z' : z ∈ conjClass z' := by rw [hcc']; exact self_mem_conjClass hz_lyn.ne_nil
  have hz'_in_z : z' ∈ conjClass z := by rw [← hcc']; exact self_mem_conjClass hz'_lyn.ne_nil
  exact le_antisymm (hz'_lyn.le_of_mem_conjClass hz_in_z') (hz_lyn.le_of_mem_conjClass hz'_in_z)

/-- The finite set `Lyn_w` of Lyndon factors of `w` (`main.tex:195`). -/
def lyndonFactors (w : List α) : Finset (List α) :=
  (factors w).filter IsLyndon

theorem mem_lyndonFactors_iff {w z : List α} :
    z ∈ lyndonFactors w ↔ z ∈ factors w ∧ IsLyndon z := by
  simp [lyndonFactors]

/-- The finite set `SQ_w(z)` of squares in `w` whose Lyndon root is `z` (`main.tex:197-198`). -/
noncomputable def squaresWithRoot (w z : List α) : Finset (List α) := by
  classical
  exact (squares w).filter fun s ↦ ∃ x ∈ conjClass z, ∃ r : ℕ, 1 ≤ r ∧ s = wordPow x (2 * r)

theorem mem_squaresWithRoot_iff {w z s : List α} :
    s ∈ squaresWithRoot w z ↔
      s ∈ squares w ∧ ∃ x ∈ conjClass z, ∃ r : ℕ, 1 ≤ r ∧ s = wordPow x (2 * r) := by
  classical
  simp [squaresWithRoot]

theorem squaresWithRoot_subset_squares (w z : List α) : squaresWithRoot w z ⊆ squares w := by
  intro s hs
  exact (mem_squaresWithRoot_iff.mp hs).1

/-- **Remark (`main.tex:202-204`, disjointness)**: the sets `SQ_w(z)` for distinct `z ∈ Lyn_w`
are pairwise disjoint. -/
theorem squaresWithRoot_pairwiseDisjoint (w : List α) :
    Set.PairwiseDisjoint (lyndonFactors w : Set (List α)) (squaresWithRoot w) := by
  intro z₁ hz₁ z₂ hz₂ hne
  change Disjoint (squaresWithRoot w z₁) (squaresWithRoot w z₂)
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  obtain ⟨_, x₁, hx₁, r₁, hr₁, hs₁_eq⟩ := mem_squaresWithRoot_iff.mp hs₁
  obtain ⟨_, x₂, hx₂, r₂, hr₂, hs₂_eq⟩ := mem_squaresWithRoot_iff.mp hs₂
  have hz₁_lyn : IsLyndon z₁ := (mem_lyndonFactors_iff.mp (Finset.mem_coe.mp hz₁)).2
  have hz₂_lyn : IsLyndon z₂ := (mem_lyndonFactors_iff.mp (Finset.mem_coe.mp hz₂)).2
  have hx₁_prim : IsPrimitive x₁ := isPrimitive_of_mem_conjClass hz₁_lyn.isPrimitive hx₁
  have hx₂_prim : IsPrimitive x₂ := isPrimitive_of_mem_conjClass hz₂_lyn.isPrimitive hx₂
  have hxx : x₁ = x₂ := (primitive_root_unique hx₁_prim hx₂_prim (by omega) (by omega)
    (hs₁_eq.symm.trans hs₂_eq)).1
  subst hxx
  obtain ⟨z, _, huniq⟩ := existsUnique_lyndon_of_isPrimitive hx₁_prim
  exact hne ((huniq z₁ ⟨hz₁_lyn, hx₁⟩).trans (huniq z₂ ⟨hz₂_lyn, hx₂⟩).symm)

/-- **Remark (`main.tex:202-204`, union)**: `SQ_w = ⋃_{z ∈ Lyn_w} SQ_w(z)`. -/
theorem squares_eq_biUnion_squaresWithRoot (w : List α) :
    squares w = (lyndonFactors w).biUnion (squaresWithRoot w) := by
  ext s
  simp only [Finset.mem_biUnion]
  constructor
  · intro hs
    obtain ⟨hs_fac, hs_sq⟩ := mem_squares_iff.mp hs
    obtain ⟨x, r, hx_prim, hr, rfl⟩ := (isSquare_iff_exists_primitive s).mp hs_sq
    obtain ⟨z, ⟨hz_lyn, hx_mem⟩, _⟩ := existsUnique_lyndon_of_isPrimitive hx_prim
    have hz_in_x : z ∈ conjClass x := by
      rw [conjClass_eq_of_mem hx_mem]
      exact self_mem_conjClass hz_lyn.ne_nil
    obtain ⟨i, hi, hrot⟩ := mem_conjClass_iff.mp hz_in_x
    have hz_infix : z <:+: wordPow x (2 * r) := by
      have hlen_eq : z.length = x.length := by rw [← hrot, List.length_rotate]
      have hmod : i % x.length + x.length ≤ (2 * r) * x.length := by
        rw [Nat.mod_eq_of_lt hi]
        have : 2 * x.length ≤ 2 * r * x.length := by nlinarith [hx_prim.length_pos]
        omega
      have hfp := fracPow_rotate_isInfix_wordPow hx_prim.ne_nil hmod
      have hrot_len : (x.rotate i).length = x.length := List.length_rotate x i
      rw [← hrot_len, fracPow_length, hrot] at hfp
      exact hfp
    have hz_fac : z ∈ factors w := isInfix_trans_mem_factors hz_infix hs_fac
    exact ⟨z, mem_lyndonFactors_iff.mpr ⟨hz_fac, hz_lyn⟩,
      mem_squaresWithRoot_iff.mpr ⟨hs, x, hx_mem, r, hr, rfl⟩⟩
  · rintro ⟨z, _, hs⟩
    exact squaresWithRoot_subset_squares w z hs

/-- **Remark (`main.tex:202-204`, cardinality)**: `|SQ_w| = ∑_{z ∈ Lyn_w} |SQ_w(z)|`. -/
theorem card_squares_eq_sum_squaresWithRoot (w : List α) :
    (squares w).card = ∑ z ∈ lyndonFactors w, (squaresWithRoot w z).card := by
  rw [squares_eq_biUnion_squaresWithRoot,
    Finset.card_biUnion (squaresWithRoot_pairwiseDisjoint w)]

/-- For a Lyndon word `z` and `m ≥ |z|`, `z^{m/|z|}` is the lexicographically smallest element
of `[z]_m` (`main.tex:323`). -/
theorem fracPow_le_of_mem_conjPowers {z u : List α} {m : ℕ} (hz : IsLyndon z) (hm : z.length ≤ m)
    (hu : u ∈ conjPowers z m) : fracPow z m ≤ u := by
  obtain ⟨x, hx, rfl⟩ := mem_conjPowers_iff.mp hu
  by_cases hxz : x = z
  · subst hxz; exact le_rfl
  · have hxne : x ≠ [] := List.ne_nil_of_length_pos
      (by rw [length_eq_of_mem_conjClass hx]; exact hz.length_pos)
    have hlt : z < x := hz.lt_of_mem_conjClass_ne hx hxz
    have hlen : z.length = x.length := (length_eq_of_mem_conjClass hx).symm
    have hz_split : fracPow z m = z ++ (fracPow z m).drop z.length := by
      conv_lhs => rw [← List.take_append_drop z.length (fracPow z m)]
      rw [fracPow_take hz.ne_nil hm, fracPow_length]
    have hx_split : fracPow x m = x ++ (fracPow x m).drop x.length := by
      conv_lhs => rw [← List.take_append_drop x.length (fracPow x m)]
      rw [fracPow_take hxne (hlen ▸ hm), fracPow_length]
    rw [hz_split, hx_split]
    exact le_of_lt (lex_lt_of_eq_length_append hlen hlt _ _)

/-- For distinct Lyndon words `z₁, z₂` and `m ≥ max |z₁| |z₂|`, `z₁^{m/|z₁|} ≠ z₂^{m/|z₂|}`
(`main.tex:324-327`). -/
theorem fracPow_lyndon_ne_of_ne {z₁ z₂ : List α} {m : ℕ} (hz₁ : IsLyndon z₁) (hz₂ : IsLyndon z₂)
    (hm₁ : z₁.length ≤ m) (hm₂ : z₂.length ≤ m) (hne : z₁ ≠ z₂) :
    fracPow z₁ m ≠ fracPow z₂ m := by
  intro heq
  wlog hlen : z₁.length ≤ z₂.length generalizing z₁ z₂
  · exact this hz₂ hz₁ hm₂ hm₁ hne.symm heq.symm (by omega)
  by_cases heq_len : z₁.length = z₂.length
  · have ht := congrArg (List.take z₁.length) heq
    rw [fracPow_take hz₁.ne_nil hm₁, fracPow_length, heq_len,
      fracPow_take hz₂.ne_nil hm₂, fracPow_length] at ht
    exact hne ht
  · have ht := congrArg (List.take z₂.length) heq
    rw [fracPow_take hz₁.ne_nil hm₂, fracPow_take hz₂.ne_nil hm₂, fracPow_length] at ht
    have hper : IsPeriod z₂ z₁.length :=
      (isPeriod_iff_exists_fracPow z₂ z₁.length).mpr ⟨z₁, rfl, hz₁.length_pos, hlen, ht.symm⟩
    have hge := lyndon_smallest_period hz₂ hper
    omega

end LyndonWords

section Examples

/-- Concrete verification of the paper's example (`main.tex:168-170`) for `z = aab`
(represented over `Bool` with `false < true`). -/
theorem example_conjPowers_aab :
    let z : List Bool := [false, false, true]
    IsLyndon z ∧
    conjPowers z 0 = {[]} ∧
    conjPowers z 1 = {[false], [true]} ∧
    conjPowers z 2 = {[false, false], [false, true], [true, false]} ∧
    conjPowers z 3 = {[false, false, true], [false, true, false], [true, false, false]} ∧
    conjPowers z 4 = {[false, false, true, false], [false, true, false, false],
      [true, false, false, true]} ∧
    conjPowers z 5 = {[false, false, true, false, false], [false, true, false, false, true],
      [true, false, false, true, false]} := by
  dsimp only
  refine ⟨(isLyndon_iff_lt_proper_suffix _).mpr ⟨by decide, fun i hi1 hil ↦ ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : i = 1 ∨ i = 2 := by simp at hil; omega
    rcases this with rfl | rfl <;> decide
  all_goals
    simp only [conjPowers, conjClass, fracPow, List.length_cons, List.length_nil]
    decide

end Examples

end Papers.arxiv_2602_12711
