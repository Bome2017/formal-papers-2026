module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Sóstai, "A Linear-Size
   Block-Partition Fibonacci Encoding for Gödel Numbering", arXiv:2603.25307 (v1),
   https://arxiv.org/abs/2603.25307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
import PaperLib.Data.Nat.Zeckendorf
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Block-Partition Fibonacci Encoding: Definitions and Preliminaries

Core definitions, Zeckendorf support API, Fibonacci decimal-digit bounds, block partition, and
block-partition encoding for `arXiv:2603.25307v1`.

## Main declarations

- `Papers.arxiv_2603_25307.zeckendorfSupport`, `Papers.arxiv_2603_25307.IsZeckendorfSupport`:
  finite-set Zeckendorf support `Z(n)` and non-consecutive index predicate.
- `Papers.arxiv_2603_25307.zeckendorf_unique`: Zeckendorf's theorem for positive natural numbers.
- `Papers.arxiv_2603_25307.decimalDigits`: base-10 digit count and growth bounds for Fibonacci
  numbers via `Real.goldenRatio`.
- `Papers.arxiv_2603_25307.blockSize`, `Papers.arxiv_2603_25307.blockIndex`,
  `Papers.arxiv_2603_25307.gapIndex`, `Papers.arxiv_2603_25307.positionBlock`:
  block partition of Fibonacci indices with single-index gaps.
- `Papers.arxiv_2603_25307.encode`, `Papers.arxiv_2603_25307.encodedIndices`,
  `Papers.arxiv_2603_25307.encodedIndexList`: block-partition Fibonacci encoding of finite
  strings over `Fin k`.

## Source correspondence

- `main.tex` (`arXiv:2603.25307v1`):
  - Section 2.1 (`binet_formula`, `goldenRatio_pow_sub_two_le_fib`,
    `fib_le_goldenRatio_pow_sub_one`)
  - Section 2.2, `thm:zeck` (`zeckendorf_unique`, `zeckendorf_greedy`, `zeckendorfSupport`)
  - Section 3.2, `def:block` (`blockSize`, `blockIndex`, `gapIndex`, `positionBlock`)
  - Section 3.3, `def:encoding` (`encode`, `encodedIndices`, `encodedIndexList`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_25307

/-! ### Section 2: Zeckendorf Support and Zeckendorf's Theorem -/

/-- The Zeckendorf support `Z(n)` of a natural number `n`, defined as the finite set of Fibonacci
indices appearing in its canonical Zeckendorf representation (with `Z(0) = ∅`). -/
def zeckendorfSupport (n : ℕ) : Finset ℕ :=
  (Nat.zeckendorf n).toFinset

theorem zeckendorfSupport_def (n : ℕ) :
    zeckendorfSupport n = (Nat.zeckendorf n).toFinset := by
  rfl

@[simp]
theorem zeckendorfSupport_zero : zeckendorfSupport 0 = ∅ := by
  simp [zeckendorfSupport, Nat.zeckendorf_zero]

@[simp]
theorem mem_zeckendorfSupport_iff {n e : ℕ} :
    e ∈ zeckendorfSupport n ↔ e ∈ Nat.zeckendorf n := by
  simp [zeckendorfSupport]

/-- The cardinality of `Z(n)` equals the length of `Nat.zeckendorf n`. -/
theorem card_zeckendorfSupport (n : ℕ) :
    (zeckendorfSupport n).card = (Nat.zeckendorf n).length := by
  rw [zeckendorfSupport, List.toFinset_card_of_nodup (Nat.isZeckendorfRep_zeckendorf n).nodup]

/-- A finite set of natural numbers is a valid Zeckendorf support if every index is at least `2`
and any two distinct indices differ by at least `2`. -/
def IsZeckendorfSupport (S : Finset ℕ) : Prop :=
  (∀ e ∈ S, 2 ≤ e) ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → a + 2 ≤ b

theorem isZeckendorfSupport_iff {S : Finset ℕ} :
    IsZeckendorfSupport S ↔
      (∀ e ∈ S, 2 ≤ e) ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → a + 2 ≤ b := by
  rfl

@[simp]
theorem isZeckendorfSupport_empty : IsZeckendorfSupport ∅ := by
  simp [IsZeckendorfSupport]

private theorem pairwise_rel_or_swap {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction h with
  | nil => cases ha
  | @cons x xs hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inl (hx b hb')
    · exact Or.inr (hx a ha')
    · exact ih ha' hb'

/-- The Zeckendorf support of every natural number satisfies `IsZeckendorfSupport`. -/
theorem isZeckendorfSupport_zeckendorfSupport (n : ℕ) :
    IsZeckendorfSupport (zeckendorfSupport n) := by
  have hrep := Nat.isZeckendorfRep_zeckendorf n
  refine ⟨fun e he ↦ hrep.two_le_of_mem (mem_zeckendorfSupport_iff.mp he), ?_⟩
  intro a ha b hb hab
  have ha' : a ∈ Nat.zeckendorf n := mem_zeckendorfSupport_iff.mp ha
  have hb' : b ∈ Nat.zeckendorf n := mem_zeckendorfSupport_iff.mp hb
  rcases pairwise_rel_or_swap hrep.pairwise_add_two_le ha' hb' (ne_of_lt hab) with h | h
  · omega
  · exact h

private theorem list_isZeckendorfRep_of_pairwise_add_two {l : List ℕ}
    (h2 : ∀ e ∈ l, 2 ≤ e) (hpair : l.Pairwise (fun a b ↦ b + 2 ≤ a)) :
    l.IsZeckendorfRep := by
  induction l with
  | nil => exact List.IsZeckendorfRep_nil
  | cons a t ih =>
    rw [List.isZeckendorfRep_cons_iff]
    rw [List.pairwise_cons] at hpair
    refine ⟨h2 a List.mem_cons_self, ?_, ih (fun e he ↦ h2 e (List.mem_cons_of_mem a he)) hpair.2⟩
    intro b hb
    exact hpair.1 b (List.mem_of_head? hb)

private theorem sort_ge_isZeckendorfRep_of_isZeckendorfSupport {S : Finset ℕ}
    (hS : IsZeckendorfSupport S) :
    (S.sort (· ≥ ·)).IsZeckendorfRep := by
  apply list_isZeckendorfRep_of_pairwise_add_two
  · intro e he
    exact hS.1 e ((Finset.mem_sort (· ≥ ·)).mp he)
  · have hsorted : (S.sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
    have hnodup : (S.sort (· ≥ ·)).Nodup := Finset.sort_nodup S (· ≥ ·)
    have hpair : (S.sort (· ≥ ·)).Pairwise (fun a b ↦ a ≥ b ∧ a ≠ b) :=
      List.Pairwise.and hsorted hnodup
    refine hpair.imp_of_mem ?_
    intro a b ha hb ⟨hge, hne⟩
    have hlt : b < a := lt_of_le_of_ne hge (Ne.symm hne)
    exact hS.2 b ((Finset.mem_sort (· ≥ ·)).mp hb) a ((Finset.mem_sort (· ≥ ·)).mp ha) hlt

/-- The sum of Fibonacci numbers over the Zeckendorf support `Z(n)` recovers `n`. -/
theorem sum_fib_zeckendorfSupport (n : ℕ) :
    ∑ e ∈ zeckendorfSupport n, Nat.fib e = n := by
  have hnodup := (Nat.isZeckendorfRep_zeckendorf n).nodup
  rw [zeckendorfSupport, List.sum_toFinset _ hnodup, Nat.sum_zeckendorf_fib]

/-- Summing Fibonacci numbers over a valid Zeckendorf support `S` has Zeckendorf support `S`. -/
theorem zeckendorfSupport_sum_fib {S : Finset ℕ} (hS : IsZeckendorfSupport S) :
    zeckendorfSupport (∑ e ∈ S, Nat.fib e) = S := by
  let l := S.sort (· ≥ ·)
  have hrep : l.IsZeckendorfRep := sort_ge_isZeckendorfRep_of_isZeckendorfSupport hS
  have hsum : (l.map Nat.fib).sum = ∑ e ∈ S, Nat.fib e := by
    have hnodup : l.Nodup := Finset.sort_nodup S (· ≥ ·)
    rw [← List.sum_toFinset _ hnodup]
    congr 1
    ext x
    simp [l]
  rw [zeckendorfSupport, ← hsum, Nat.zeckendorf_sum_fib hrep]
  ext x
  simp [l]

/-- The Zeckendorf support of `n` is empty if and only if `n = 0`. -/
theorem zeckendorfSupport_eq_empty_iff {n : ℕ} :
    zeckendorfSupport n = ∅ ↔ n = 0 := by
  constructor
  · intro h
    have := sum_fib_zeckendorfSupport n
    rw [h, Finset.sum_empty] at this
    exact this.symm
  · rintro rfl
    exact zeckendorfSupport_zero

/-- The Zeckendorf support of `n` is nonempty if and only if `0 < n`. -/
theorem zeckendorfSupport_nonempty_iff {n : ℕ} :
    (zeckendorfSupport n).Nonempty ↔ 0 < n := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, zeckendorfSupport_eq_empty_iff, Nat.pos_iff_ne_zero]

/-- For `n > 0`, the maximum element of `Z(n)` equals `Nat.greatestFib n`. -/
theorem max'_zeckendorfSupport {n : ℕ} (hn : 0 < n) :
    (zeckendorfSupport n).max' (zeckendorfSupport_nonempty_iff.mpr hn) = Nat.greatestFib n := by
  have hpos := Nat.zeckendorf_of_pos hn
  have hrep := Nat.isZeckendorfRep_zeckendorf n
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro e he
    have he' : e ∈ Nat.zeckendorf n := mem_zeckendorfSupport_iff.mp he
    rw [hpos] at he' hrep
    rcases List.mem_cons.mp he' with rfl | htail
    · exact le_rfl
    · have hpair := hrep.pairwise_gt
      rw [List.pairwise_cons] at hpair
      exact le_of_lt (hpair.1 e htail)
  · apply Finset.le_max'
    rw [mem_zeckendorfSupport_iff, hpos]
    exact List.mem_cons_self

/-- For `k ≥ 2`, the Zeckendorf support of `F_k` is `{k}`. -/
theorem zeckendorfSupport_fib {k : ℕ} (hk : 2 ≤ k) :
    zeckendorfSupport (Nat.fib k) = {k} := by
  rw [zeckendorfSupport, Nat.zeckendorf_fib hk]
  simp

/-- The sum of Fibonacci numbers over a valid Zeckendorf support with maximum index at most `e`
is strictly less than `F_{e + 1}`. -/
theorem sum_fib_lt_fib_succ_of_isZeckendorfSupport {S : Finset ℕ} {e : ℕ}
    (hS : IsZeckendorfSupport S) (hle : ∀ x ∈ S, x ≤ e) :
    ∑ x ∈ S, Nat.fib x < Nat.fib (e + 1) := by
  let l := S.sort (· ≥ ·)
  have hrep : l.IsZeckendorfRep := sort_ge_isZeckendorfRep_of_isZeckendorfSupport hS
  have hsum : (l.map Nat.fib).sum = ∑ x ∈ S, Nat.fib x := by
    have hnodup : l.Nodup := Finset.sort_nodup S (· ≥ ·)
    rw [← List.sum_toFinset _ hnodup]
    congr 1
    ext x
    simp [l]
  rw [← hsum]
  apply hrep.sum_fib_lt
  intro a ha
  cases hl : l with
  | nil =>
    rw [hl] at ha
    cases ha
    omega
  | cons hd tl =>
    rw [hl] at ha
    cases ha
    have hmem : a ∈ S :=
      (Finset.mem_sort (· ≥ ·)).mp (show a ∈ l by rw [hl]; exact List.mem_cons_self)
    exact Nat.lt_succ_of_le (hle a hmem)

/-- For `n > 0`, the Fibonacci number at `max Z(n)` is at most `n`. -/
theorem fib_max'_zeckendorfSupport_le {n : ℕ} (hn : 0 < n) :
    Nat.fib ((zeckendorfSupport n).max' (zeckendorfSupport_nonempty_iff.mpr hn)) ≤ n := by
  rw [max'_zeckendorfSupport hn]
  exact Nat.le_greatestFib.mp le_rfl

/-- For `n > 0`, `n` is strictly less than the Fibonacci number at `max Z(n) + 1`. -/
theorem lt_fib_succ_max'_zeckendorfSupport {n : ℕ} (hn : 0 < n) :
    n < Nat.fib ((zeckendorfSupport n).max' (zeckendorfSupport_nonempty_iff.mpr hn) + 1) := by
  rw [max'_zeckendorfSupport hn, ← Nat.greatestFib_lt]
  exact Nat.lt_succ_self _

/-- Zeckendorf's theorem (`thm:zeck`): every positive natural number `n` has a unique nonempty
valid Zeckendorf support whose Fibonacci sum equals `n`. -/
theorem zeckendorf_unique {n : ℕ} (hn : 0 < n) :
    ∃! S : Finset ℕ, S.Nonempty ∧ IsZeckendorfSupport S ∧ ∑ e ∈ S, Nat.fib e = n := by
  refine ⟨zeckendorfSupport n,
    ⟨zeckendorfSupport_nonempty_iff.mpr hn, isZeckendorfSupport_zeckendorfSupport n,
      sum_fib_zeckendorfSupport n⟩, ?_⟩
  rintro S ⟨_, hS, hsum⟩
  rw [← hsum, zeckendorfSupport_sum_fib hS]

/-- Greedy algorithm recurrence for `Nat.zeckendorf` on positive integers. -/
theorem zeckendorf_greedy {n : ℕ} (hn : 0 < n) :
    Nat.zeckendorf n = Nat.greatestFib n :: Nat.zeckendorf (n - Nat.fib (Nat.greatestFib n)) :=
  Nat.zeckendorf_of_pos hn

/-! ### Section 2.1: Fibonacci Growth and Decimal Digit Count -/

/-- Binet's formula for the Fibonacci sequence. -/
theorem binet_formula (n : ℕ) :
    (Nat.fib n : ℝ) = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 :=
  Real.coe_fib_eq n

/-- Elementary lower bound `φ^(n - 2) ≤ F_n` for all `n ≥ 2`. -/
theorem goldenRatio_pow_sub_two_le_fib :
    ∀ {n : ℕ}, 2 ≤ n → Real.goldenRatio ^ (n - 2) ≤ (Nat.fib n : ℝ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => simp [Nat.fib_two]
    | 3 =>
      have hlt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
      simp only [show (3 : ℕ) - 2 = 1 by rfl, pow_one, show Nat.fib 3 = 2 by rfl, Nat.cast_ofNat]
      exact le_of_lt hlt
    | m + 4 =>
      have h1 : Real.goldenRatio ^ m ≤ (Nat.fib (m + 2) : ℝ) :=
        ih (m + 2) (by omega) (by omega)
      have h2 : Real.goldenRatio ^ (m + 1) ≤ (Nat.fib (m + 3) : ℝ) :=
        ih (m + 3) (by omega) (by omega)
      have hsq :
          Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ m + Real.goldenRatio ^ (m + 1) := by
        have h := Real.goldenRatio_sq
        calc
          Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ m * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ m * (Real.goldenRatio + 1) := by rw [h]
          _ = Real.goldenRatio ^ m + Real.goldenRatio ^ (m + 1) := by ring
      have hfib : (Nat.fib (m + 4) : ℝ) = (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := m + 2)
      simp only [show m + 4 - 2 = m + 2 by omega]
      linarith

/-- Elementary upper bound `F_n ≤ φ^(n - 1)` for all `n ≥ 1`. -/
theorem fib_le_goldenRatio_pow_sub_one :
    ∀ {n : ℕ}, 1 ≤ n → (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ (n - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp [Nat.fib_one]
    | 2 =>
      have hgt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
      simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.fib_two, Nat.cast_one]
      exact le_of_lt hgt
    | m + 3 =>
      have h1 : (Nat.fib (m + 1) : ℝ) ≤ Real.goldenRatio ^ m :=
        ih (m + 1) (by omega) (by omega)
      have h2 : (Nat.fib (m + 2) : ℝ) ≤ Real.goldenRatio ^ (m + 1) :=
        ih (m + 2) (by omega) (by omega)
      have hsq :
          Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ m + Real.goldenRatio ^ (m + 1) := by
        have h := Real.goldenRatio_sq
        calc
          Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ m * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ m * (Real.goldenRatio + 1) := by rw [h]
          _ = Real.goldenRatio ^ m + Real.goldenRatio ^ (m + 1) := by ring
      have hfib : (Nat.fib (m + 3) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 2) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := m + 1)
      simp only [show m + 3 - 1 = m + 2 by omega]
      linarith

/-- Base-10 digit count of a natural number, defined as `(Nat.digits 10 n).length`. For `n ≥ 1`,
this equals `Nat.log 10 n + 1 = ⌊log₁₀ n⌋ + 1`. -/
def decimalDigits (n : ℕ) : ℕ :=
  (Nat.digits 10 n).length

theorem decimalDigits_def (n : ℕ) :
    decimalDigits n = (Nat.digits 10 n).length := by
  rfl

@[simp]
theorem decimalDigits_zero : decimalDigits 0 = 0 := by
  simp [decimalDigits]

/-- For every positive `n`, `decimalDigits n = Nat.log 10 n + 1`. -/
theorem decimalDigits_eq_log_add_one {n : ℕ} (hn : n ≠ 0) :
    decimalDigits n = Nat.log 10 n + 1 :=
  Nat.length_digits 10 n (by omega) hn

/-- `decimalDigits` is monotone. -/
theorem decimalDigits_mono : Monotone decimalDigits :=
  fun _ _ h ↦ Nat.le_length_digits_le 10 _ _ h

theorem decimalDigits_le_iff {n d : ℕ} :
    decimalDigits n ≤ d ↔ n < 10 ^ d :=
  Nat.digits_length_le_iff (by omega) n

theorem lt_decimalDigits_iff {n d : ℕ} :
    d < decimalDigits n ↔ 10 ^ d ≤ n :=
  Nat.lt_digits_length_iff (by omega) n

/-- Strict lower bound `log₁₀ n < decimalDigits n` for every positive `n`. -/
theorem logb_lt_decimalDigits {n : ℕ} (hn : 0 < n) :
    Real.logb 10 (n : ℝ) < (decimalDigits n : ℝ) := by
  have hlt : (n : ℝ) < (10 : ℝ) ^ (decimalDigits n) := by
    exact_mod_cast (decimalDigits_le_iff.mp le_rfl)
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h10 : (1 : ℝ) < 10 := by norm_num
  calc
    Real.logb 10 (n : ℝ) < Real.logb 10 ((10 : ℝ) ^ (decimalDigits n)) :=
      Real.logb_lt_logb h10 hpos hlt
    _ = (decimalDigits n : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one h10, mul_one]

/-- Upper bound `decimalDigits n ≤ log₁₀ n + 1` for every positive `n`. -/
theorem decimalDigits_le_logb_add_one {n : ℕ} (hn : 0 < n) :
    (decimalDigits n : ℝ) ≤ Real.logb 10 (n : ℝ) + 1 := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  have hpow : 10 ^ (Nat.log 10 n) ≤ n := Nat.pow_log_le_self 10 hne
  have hpowR : (10 : ℝ) ^ (Nat.log 10 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hlog : (Nat.log 10 n : ℝ) ≤ Real.logb 10 (n : ℝ) := by
    calc
      (Nat.log 10 n : ℝ) = Real.logb 10 ((10 : ℝ) ^ (Nat.log 10 n)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h10, mul_one]
      _ ≤ Real.logb 10 (n : ℝ) := Real.logb_le_logb_of_le h10 (by positivity) hpowR
  rw [decimalDigits_eq_log_add_one hne, Nat.cast_add, Nat.cast_one]
  linarith

private theorem logb_ten_goldenRatio_pos : 0 < Real.logb 10 Real.goldenRatio :=
  Real.logb_pos (by norm_num) Real.one_lt_goldenRatio

/-- Lower bound `(n - 2) * log₁₀ φ < decimalDigits (F_n)` for all `n ≥ 2`. -/
theorem decimalDigits_fib_lower {n : ℕ} (hn : 2 ≤ n) :
    ((n - 2 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio < (decimalDigits (Nat.fib n) : ℝ) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hfib_pos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hpow : Real.goldenRatio ^ (n - 2) ≤ (Nat.fib n : ℝ) :=
    goldenRatio_pow_sub_two_le_fib hn
  have hlog : ((n - 2 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio ≤
      Real.logb 10 (Nat.fib n : ℝ) := by
    calc
      ((n - 2 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio
          = Real.logb 10 (Real.goldenRatio ^ (n - 2)) := by rw [Real.logb_pow]
      _ ≤ Real.logb 10 (Nat.fib n : ℝ) :=
        Real.logb_le_logb_of_le h10 (pow_pos Real.goldenRatio_pos _) hpow
  exact lt_of_le_of_lt hlog (logb_lt_decimalDigits hfib_pos)

/-- Upper bound `decimalDigits (F_n) ≤ (n - 1) * log₁₀ φ + 1` for all `n ≥ 1`. -/
theorem decimalDigits_fib_upper {n : ℕ} (hn : 1 ≤ n) :
    (decimalDigits (Nat.fib n) : ℝ) ≤
      ((n - 1 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio + 1 := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hfib_pos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hpow : (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ (n - 1) :=
    fib_le_goldenRatio_pow_sub_one hn
  have hlog : Real.logb 10 (Nat.fib n : ℝ) ≤
      ((n - 1 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio := by
    calc
      Real.logb 10 (Nat.fib n : ℝ) ≤ Real.logb 10 (Real.goldenRatio ^ (n - 1)) :=
        Real.logb_le_logb_of_le h10 (Nat.cast_pos.mpr hfib_pos) hpow
      _ = ((n - 1 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio := by rw [Real.logb_pow]
  linarith [decimalDigits_le_logb_add_one hfib_pos]

/-- Two-sided decimal digit count bounds for any `n` sandwiched between Fibonacci numbers
`F_a ≤ n < F_b` (with `2 ≤ a`). -/
theorem decimalDigits_bounds_of_fib_le_lt {n a b : ℕ} (ha : 2 ≤ a)
    (hlo : Nat.fib a ≤ n) (hhi : n < Nat.fib b) :
    ((a - 2 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio < (decimalDigits n : ℝ) ∧
      (decimalDigits n : ℝ) ≤ ((b - 1 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio + 1 := by
  have hb : 1 ≤ b := by
    by_contra h
    push Not at h
    have hb0 : b = 0 := by omega
    subst hb0
    simp [Nat.fib_zero] at hhi
  have h1 : (decimalDigits (Nat.fib a) : ℝ) ≤ (decimalDigits n : ℝ) := by
    exact_mod_cast decimalDigits_mono hlo
  have h2 : (decimalDigits n : ℝ) ≤ (decimalDigits (Nat.fib b) : ℝ) := by
    exact_mod_cast decimalDigits_mono (le_of_lt hhi)
  exact ⟨lt_of_lt_of_le (decimalDigits_fib_lower ha) h1,
    le_trans h2 (decimalDigits_fib_upper hb)⟩

/-! ### Section 3.2: Block Partition (`def:block`) -/

/-- Block size `β = k + 1` for a `k`-symbol alphabet (`def:block`). -/
def blockSize (k : ℕ) : ℕ :=
  k + 1

theorem blockSize_def (k : ℕ) : blockSize k = k + 1 := by
  rfl

/-- The block size `β = k + 1` is always positive. -/
theorem blockSize_pos (k : ℕ) : 0 < blockSize k := by
  rw [blockSize_def]
  omega

/-- Fibonacci index `2 + i * β + c` selected for symbol `c : Fin k` at 0-indexed position `i`
(`def:block`, `def:encoding`). -/
def blockIndex (k i : ℕ) (c : Fin k) : ℕ :=
  2 + i * blockSize k + c.val

theorem blockIndex_def (k i : ℕ) (c : Fin k) :
    blockIndex k i c = 2 + i * (k + 1) + c.val := by
  rfl

/-- The unused gap index `2 + i * β + k` immediately following position block `B_i`
(`def:block`). -/
def gapIndex (k i : ℕ) : ℕ :=
  2 + i * blockSize k + k

theorem gapIndex_def (k i : ℕ) :
    gapIndex k i = 2 + i * (k + 1) + k := by
  rfl

/-- The position block `B_i = {2 + iβ, 2 + iβ + 1, ..., 2 + iβ + (k - 1)}` for a `k`-symbol
alphabet (`def:block`). -/
def positionBlock (k i : ℕ) : Finset ℕ :=
  Finset.Ico (2 + i * blockSize k) (2 + i * blockSize k + k)

theorem positionBlock_def (k i : ℕ) :
    positionBlock k i = Finset.Ico (2 + i * (k + 1)) (2 + i * (k + 1) + k) := by
  rfl

@[simp]
theorem mem_positionBlock_iff {k i e : ℕ} :
    e ∈ positionBlock k i ↔ 2 + i * (k + 1) ≤ e ∧ e < 2 + i * (k + 1) + k := by
  simp [positionBlock_def]

/-- Every position block `B_i` contains exactly `k` indices (`def:block`). -/
theorem card_positionBlock (k i : ℕ) : (positionBlock k i).card = k := by
  rw [positionBlock_def, Nat.card_Ico]
  omega

/-- Every block index lies in its corresponding position block. -/
theorem blockIndex_mem_positionBlock (k i : ℕ) (c : Fin k) :
    blockIndex k i c ∈ positionBlock k i := by
  rw [mem_positionBlock_iff, blockIndex_def]
  omega

/-- Every position block equals the image of `Fin k` under `blockIndex k i`. -/
theorem positionBlock_eq_image (k i : ℕ) :
    positionBlock k i = Finset.univ.image (fun c : Fin k ↦ blockIndex k i c) := by
  ext e
  simp only [mem_positionBlock_iff, Finset.mem_image, Finset.mem_univ, true_and, blockIndex_def]
  constructor
  · intro ⟨hlo, hhi⟩
    refine ⟨⟨e - (2 + i * (k + 1)), by omega⟩, ?_⟩
    dsimp only
    omega
  · rintro ⟨c, rfl⟩
    omega

/-- No gap index belongs to any position block (`def:block`). -/
theorem gapIndex_not_mem_positionBlock (k i j : ℕ) :
    gapIndex k i ∉ positionBlock k j := by
  rw [mem_positionBlock_iff, gapIndex_def]
  intro ⟨hlo, hhi⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · have : (i + 1) * (k + 1) ≤ j * (k + 1) := Nat.mul_le_mul_right (k + 1) hij
    nlinarith
  · omega
  · have : (j + 1) * (k + 1) ≤ i * (k + 1) := Nat.mul_le_mul_right (k + 1) hij
    nlinarith

/-- Any index in block `B_i` and any index in block `B_j` with `i < j` are separated by at
least `2` (`def:block`). -/
theorem positionBlock_sep {k i j a b : ℕ} (hij : i < j)
    (ha : a ∈ positionBlock k i) (hb : b ∈ positionBlock k j) :
    a + 2 ≤ b := by
  rw [mem_positionBlock_iff] at ha hb
  have hmul : (i + 1) * (k + 1) ≤ j * (k + 1) := Nat.mul_le_mul_right (k + 1) hij
  nlinarith

/-- Distinct position blocks are disjoint. -/
theorem positionBlock_disjoint {k i j : ℕ} (hij : i ≠ j) :
    Disjoint (positionBlock k i) (positionBlock k j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · have := positionBlock_sep h hxi hxj
    omega
  · have := positionBlock_sep h hxj hxi
    omega

/-- Every block index is at least `2`. -/
theorem two_le_blockIndex (k i : ℕ) (c : Fin k) : 2 ≤ blockIndex k i c := by
  rw [blockIndex_def]
  omega

/-- For `i < j`, indices from blocks `B_i` and `B_j` differ by at least `2`. -/
theorem blockIndex_add_two_le_of_lt {k i j : ℕ} (hij : i < j) (c₁ c₂ : Fin k) :
    blockIndex k i c₁ + 2 ≤ blockIndex k j c₂ :=
  positionBlock_sep hij (blockIndex_mem_positionBlock k i c₁)
    (blockIndex_mem_positionBlock k j c₂)

/-- Recovering the 0-indexed position `i` from `blockIndex k i c` via division by `β = k + 1`. -/
theorem blockIndex_div_blockSize (k i : ℕ) (c : Fin k) :
    (blockIndex k i c - 2) / blockSize k = i := by
  rw [blockIndex_def, blockSize_def]
  have hsub : 2 + i * (k + 1) + c.val - 2 = c.val + (k + 1) * i := by ring_nf; omega
  rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

/-- Recovering the symbol code `c.val` from `blockIndex k i c` via remainder modulo `β = k + 1`. -/
theorem blockIndex_mod_blockSize (k i : ℕ) (c : Fin k) :
    (blockIndex k i c - 2) % blockSize k = c.val := by
  rw [blockIndex_def, blockSize_def]
  have hsub : 2 + i * (k + 1) + c.val - 2 = c.val + (k + 1) * i := by ring_nf; omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Equal block indices determine equal positions and symbol codes. -/
theorem eq_of_blockIndex_eq {k i₁ i₂ : ℕ} {c₁ c₂ : Fin k}
    (h : blockIndex k i₁ c₁ = blockIndex k i₂ c₂) : i₁ = i₂ ∧ c₁ = c₂ := by
  have hi : i₁ = i₂ := by
    rw [← blockIndex_div_blockSize k i₁ c₁, ← blockIndex_div_blockSize k i₂ c₂, h]
  have hc : c₁.val = c₂.val := by
    rw [← blockIndex_mod_blockSize k i₁ c₁, ← blockIndex_mod_blockSize k i₂ c₂, h]
  exact ⟨hi, Fin.ext hc⟩

/-- `blockIndex k` is injective in the pair `(i, c)`. -/
theorem blockIndex_injective (k : ℕ) :
    Function.Injective (fun p : ℕ × Fin k ↦ blockIndex k p.1 p.2) := by
  rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
  dsimp only at h
  rcases eq_of_blockIndex_eq h with ⟨rfl, rfl⟩
  rfl

/-! ### Section 3.3: Block-Partition Encoding (`def:encoding`) -/

/-- The list of Fibonacci indices `[2 + 0·β + c₁, ..., 2 + (m-1)·β + c_m]` selected by `s`, in
ascending position order. -/
def encodedIndexList {k : ℕ} (s : List (Fin k)) : List ℕ :=
  s.mapIdx fun i c ↦ blockIndex k i c

theorem encodedIndexList_def {k : ℕ} (s : List (Fin k)) :
    encodedIndexList s = s.mapIdx fun i c ↦ blockIndex k i c := by
  rfl

@[simp]
theorem encodedIndexList_nil {k : ℕ} :
    encodedIndexList ([] : List (Fin k)) = [] := by
  rfl

@[simp]
theorem length_encodedIndexList {k : ℕ} (s : List (Fin k)) :
    (encodedIndexList s).length = s.length := by
  simp [encodedIndexList]

/-- The `i`-th entry of `encodedIndexList s` is `blockIndex k i s[i]`. -/
theorem getElem_encodedIndexList {k : ℕ} (s : List (Fin k)) (i : ℕ)
    (hi : i < (encodedIndexList s).length) :
    (encodedIndexList s)[i] = blockIndex k i (s[i]'(by simpa using hi)) := by
  simp [encodedIndexList]

/-- The finite set of Fibonacci indices selected by the block-partition encoding of `s`. -/
def encodedIndices {k : ℕ} (s : List (Fin k)) : Finset ℕ :=
  Finset.univ.image (fun i : Fin s.length ↦ blockIndex k i.val (s.get i))

theorem encodedIndices_def {k : ℕ} (s : List (Fin k)) :
    encodedIndices s =
      Finset.univ.image (fun i : Fin s.length ↦ blockIndex k i.val (s.get i)) := by
  rfl

@[simp]
theorem encodedIndices_nil {k : ℕ} :
    encodedIndices ([] : List (Fin k)) = ∅ := by
  simp [encodedIndices]

theorem mem_encodedIndices_iff {k : ℕ} {s : List (Fin k)} {e : ℕ} :
    e ∈ encodedIndices s ↔ ∃ i : Fin s.length, blockIndex k i.val (s.get i) = e := by
  simp [encodedIndices]

/-- `encodedIndices s` equals `(encodedIndexList s).toFinset`. -/
theorem encodedIndices_eq_toFinset {k : ℕ} (s : List (Fin k)) :
    encodedIndices s = (encodedIndexList s).toFinset := by
  ext e
  rw [mem_encodedIndices_iff, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by simp, by simp [encodedIndexList]⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, by simpa using hi⟩, ?_⟩
    simp [encodedIndexList]

/-- `encodedIndices s` has cardinality `s.length`. -/
theorem card_encodedIndices {k : ℕ} (s : List (Fin k)) :
    (encodedIndices s).card = s.length := by
  rw [encodedIndices, Finset.card_image_of_injective]
  · simp
  · intro i j h
    dsimp only at h
    exact Fin.ext (eq_of_blockIndex_eq h).1

/-- The block-partition Fibonacci encoding `⌜s⌝ = ∑_{i=0}^{m-1} F_{2 + iβ + c_{i+1}}`, with
`⌜ε⌝ = 0` (`def:encoding`). -/
def encode {k : ℕ} (s : List (Fin k)) : ℕ :=
  ∑ i : Fin s.length, Nat.fib (blockIndex k i.val (s.get i))

theorem encode_def {k : ℕ} (s : List (Fin k)) :
    encode s = ∑ i : Fin s.length, Nat.fib (blockIndex k i.val (s.get i)) := by
  rfl

@[simp]
theorem encode_nil {k : ℕ} : encode ([] : List (Fin k)) = 0 := by
  simp [encode]

/-- Computational formula `encode s = (s.mapIdx fun i c ↦ F_{2 + iβ + c}).sum`. -/
theorem encode_eq_sum_mapIdx {k : ℕ} (s : List (Fin k)) :
    encode s = (s.mapIdx fun i c ↦ Nat.fib (blockIndex k i c)).sum := by
  rw [encode_def, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- `encode s` equals the sum of `Nat.fib` over `encodedIndices s`. -/
theorem encode_eq_sum_encodedIndices {k : ℕ} (s : List (Fin k)) :
    encode s = ∑ e ∈ encodedIndices s, Nat.fib e := by
  rw [encodedIndices, Finset.sum_image]
  · rfl
  · intro i _ j _ h
    exact Fin.ext (eq_of_blockIndex_eq h).1

/-- `encode s` is positive if and only if `s` is nonempty. -/
theorem encode_pos_iff {k : ℕ} {s : List (Fin k)} :
    0 < encode s ↔ s ≠ [] := by
  constructor
  · intro h hs
    subst hs
    simp at h
  · intro hs
    have hlen : 0 < s.length := List.length_pos_of_ne_nil hs
    rw [encode_def]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨⟨0, hlen⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    exact Nat.fib_pos.mpr (by have := two_le_blockIndex k 0 (s.get ⟨0, hlen⟩); omega)

/-- `encode s = 0` if and only if `s = []`. -/
theorem encode_eq_zero_iff {k : ℕ} {s : List (Fin k)} :
    encode s = 0 ↔ s = [] := by
  rw [← not_iff_not]
  exact Nat.pos_iff_ne_zero.symm.trans encode_pos_iff

end Papers.arxiv_2603_25307

end
