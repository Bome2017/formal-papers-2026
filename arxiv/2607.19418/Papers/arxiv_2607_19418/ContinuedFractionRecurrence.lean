module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Lerner, "The Irrationality of $e$ and
   $π$", arXiv:2607.19418 (v1), https://arxiv.org/abs/2607.19418v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continued-Fraction Recurrences and Block-3 Sequences for $e$

Formalizes the continued-fraction convergent recurrences, block-3 sequence decomposition,
eliminated second-order recurrence, factorial growth lower bounds, and indexing erratum
counterexample from Section 2 (part 1) of L. Lerner, "The Irrationality of $e$ and $\pi$"
(`arXiv:2607.19418v1`), under standard Lean axioms.

## Main declarations

- **Partial quotients of $e$**: `eCFSeq`, `eCFSeq_def`, `eCFSeq_zero`, `eCFSeq_one`,
  `eCFSeq_three_mul_add_two`, `eCFSeq_three_mul_sub_one`, `eCFSeq_three_mul`,
  `eCFSeq_three_mul_add_one`, `eCFSeq_triple`, `one_le_eCFSeq`.
- **Integer-indexed convergents & replacement identity**: `pSeq`, `pSeq_def`, `pSeq_natCast`,
  `pSeq_neg_one`, `pSeq_zero`, `qSeq`, `qSeq_def`, `qSeq_natCast`, `qSeq_neg_one`, `qSeq_zero`,
  `pSeq_rec`, `qSeq_rec`, `pSeq_pos`, `qSeq_pos`, `finEval_eCFSeq_eq_div`,
  `convergent_replacement_identity`.
- **Block-3 sequences & eliminated recurrences**: `seqB`, `seqC`, `seqA`, `seqB'`, `seqC'`,
  `seqA'`, `seqA_init`, `seqA'_init`, `seqB_eq`, `seqA_eq`, `seqC_eq`, `seqB'_eq`, `seqA'_eq`,
  `seqC'_eq`, `seqA_rec`, `seqA'_rec`.
- **Positivity, factorial growth, & errata counterexample**: `seqA_pos`, `seqA'_pos`,
  `factorial_bound_seqA`, `factorial_bound_seqA'`, `errata_unshifted_indexing_counterexample`,
  `errata_unshifted_indexing_counterexample_den`.

## Source correspondence

In `Irrationality_of_e_Math_Mag.tex` (`arXiv:2607.19418v1`,
Section 2):
- Footnote 1 convergent identity: `convergent_replacement_identity`.
- Two-term convergent recurrences $p_n = p_{n-2} + a_n p_{n-1}$,
  $q_n = q_{n-2} + a_n q_{n-1}$: `pSeq_rec`, `qSeq_rec`.
- Regular pattern $(a_{3i-1}, a_{3i}, a_{3i+1}) = (2i, 1, 1)$: `eCFSeq_triple`.
- Block-3 linear system and eliminated second-order recurrence
  $A_{n+1} = 2(2n + 1) A_n + A_{n-1}$ with $(A_0, A_1) = (1, 3)$ and $(A_0', A_1') = (1, 1)$:
  `seqB_eq`, `seqA_eq`, `seqC_eq`, `seqB'_eq`, `seqA'_eq`, `seqC'_eq`, `seqA_rec`, `seqA'_rec`,
  `seqA_init`, `seqA'_init`.

## Formalization Notes

In Section 2 of `Irrationality_of_e_Math_Mag.tex` (`arXiv:2607.19418v1`), the display
$(p_{3i-1}, p_{3i}, p_{3i+1}) \equiv (B_i, C_i, A_i)$ (and analogously for $q_n$) is shifted
by one block relative to the linear relations $B_i = 2i A_i + C_{i-1}$,
$A_i = C_{i-1} + B_{i-1}$, $C_i = A_i + B_i$ and the subsequent identification
$(A_1, A_2) = (p_1, p_4)$ with $(A_0, A_1) = (1, 3)$ and $(A_0', A_1') = (1, 1)$. Under the
unshifted formula $A_i = p_{3i+1}$, all three relations $A_1 = C_0 + B_0$,
$B_1 = 2 \cdot 1 \cdot A_1 + C_0$, and $A_2 = 6 A_1 + A_0$ fail
(`errata_unshifted_indexing_counterexample` and `errata_unshifted_indexing_counterexample_den`).
The corrected indexing is $B_i = p_{3i-1}$, $C_i = p_{3i}$, and $A_i = p_{3i-2}$ for $i \ge 1$
with $A_0 = 1$ (and similarly for $q_n$).
-/

public section

open scoped Nat

namespace Papers.arxiv_2607_19418

/-! ### Partial Quotients of $e$ -/

/-- Simple continued-fraction partial quotient sequence `[2; 1, 2, 1, 1, 4, 1, 1, 6, ...]` of
Euler's number `e`. -/
def eCFSeq : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => if n % 3 = 0 then 2 * (n / 3 + 1) else 1

/-- Definitional unfolding of `eCFSeq`. -/
theorem eCFSeq_def (n : ℕ) :
    eCFSeq n = match n with
      | 0 => 2
      | 1 => 1
      | k + 2 => if k % 3 = 0 then 2 * (k / 3 + 1) else 1 := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Initial partial quotient `eCFSeq 0 = 2`. -/
@[simp, grind =] theorem eCFSeq_zero : eCFSeq 0 = 2 := by rfl

/-- First tail partial quotient `eCFSeq 1 = 1`. -/
@[simp, grind =] theorem eCFSeq_one : eCFSeq 1 = 1 := by rfl

/-- Even-multiple block entry `eCFSeq (3 * i + 2) = 2 * (i + 1)`. -/
@[simp, grind =] theorem eCFSeq_three_mul_add_two (i : ℕ) :
    eCFSeq (3 * i + 2) = 2 * (i + 1) := by
  simp [eCFSeq]

/-- Block-3 partial quotient `eCFSeq (3 * i - 1) = 2 * i` for `1 ≤ i`. -/
theorem eCFSeq_three_mul_sub_one {i : ℕ} (hi : 1 ≤ i) : eCFSeq (3 * i - 1) = 2 * i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
  rw [h1, eCFSeq_three_mul_add_two]

/-- Block-3 partial quotient `eCFSeq (3 * i) = 1` for `1 ≤ i`. -/
theorem eCFSeq_three_mul {i : ℕ} (hi : 1 ≤ i) : eCFSeq (3 * i) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 : 3 * (k + 1) = (3 * k + 1) + 2 := by omega
  rw [h1]
  simp [eCFSeq]

/-- Block-3 partial quotient `eCFSeq (3 * i + 1) = 1` for `1 ≤ i`. -/
theorem eCFSeq_three_mul_add_one {i : ℕ} (hi : 1 ≤ i) : eCFSeq (3 * i + 1) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 : 3 * (k + 1) + 1 = (3 * k + 2) + 2 := by omega
  rw [h1]
  simp [eCFSeq]

/-- Repeat pattern `(eCFSeq (3 * i - 1), eCFSeq (3 * i), eCFSeq (3 * i + 1)) = (2 * i, 1, 1)`
for `1 ≤ i`. -/
theorem eCFSeq_triple {i : ℕ} (hi : 1 ≤ i) :
    (eCFSeq (3 * i - 1), eCFSeq (3 * i), eCFSeq (3 * i + 1)) = (2 * i, 1, 1) := by
  rw [eCFSeq_three_mul_sub_one hi, eCFSeq_three_mul hi, eCFSeq_three_mul_add_one hi]

/-- Every partial quotient of `eCFSeq` is at least `1`. -/
theorem one_le_eCFSeq : ∀ i, 1 ≤ eCFSeq i := by
  intro i
  rcases i with _ | _ | k <;> simp [eCFSeq]
  split_ifs <;> omega

/-! ### Convergent Sequences and Replacement Identity -/

/-- Integer-indexed convergent numerator sequence `pₙ` of `eCFSeq` (with `p₋₁ = 1`, `p₀ = 2`). -/
def pSeq : ℤ → ℤ
  | (n : ℕ) => (GenContFract.cfNumSeq eCFSeq n : ℤ)
  | -1 => 1
  | _ => 0

/-- Definitional unfolding of `pSeq`. -/
theorem pSeq_def (k : ℤ) :
    pSeq k = match k with
      | (n : ℕ) => (GenContFract.cfNumSeq eCFSeq n : ℤ)
      | -1 => 1
      | _ => 0 := by
  cases k with
  | ofNat n => rfl
  | negSucc m => cases m <;> rfl

/-- Compatibility of `pSeq` on `ℕ` with `GenContFract.cfNumSeq eCFSeq`. -/
@[simp, grind =] theorem pSeq_natCast (n : ℕ) :
    pSeq n = (GenContFract.cfNumSeq eCFSeq n : ℤ) := by
  rfl

/-- Initial value `pSeq (-1) = 1`. -/
@[simp, grind =] theorem pSeq_neg_one : pSeq (-1) = 1 := by rfl

/-- Initial value `pSeq 0 = 2`. -/
@[simp, grind =] theorem pSeq_zero : pSeq 0 = 2 := by
  rw [← Nat.cast_zero, pSeq_natCast]
  simp

/-- Integer-indexed convergent denominator sequence `qₙ` of `eCFSeq` (with `q₋₁ = 0`, `q₀ = 1`). -/
def qSeq : ℤ → ℤ
  | (n : ℕ) => (GenContFract.cfDenSeq eCFSeq n : ℤ)
  | -1 => 0
  | _ => 1

/-- Definitional unfolding of `qSeq`. -/
theorem qSeq_def (k : ℤ) :
    qSeq k = match k with
      | (n : ℕ) => (GenContFract.cfDenSeq eCFSeq n : ℤ)
      | -1 => 0
      | _ => 1 := by
  cases k with
  | ofNat n => rfl
  | negSucc m => cases m <;> rfl

/-- Compatibility of `qSeq` on `ℕ` with `GenContFract.cfDenSeq eCFSeq`. -/
@[simp, grind =] theorem qSeq_natCast (n : ℕ) :
    qSeq n = (GenContFract.cfDenSeq eCFSeq n : ℤ) := by
  rfl

/-- Initial value `qSeq (-1) = 0`. -/
@[simp, grind =] theorem qSeq_neg_one : qSeq (-1) = 0 := by rfl

/-- Initial value `qSeq 0 = 1`. -/
@[simp, grind =] theorem qSeq_zero : qSeq 0 = 1 := by
  rw [← Nat.cast_zero, qSeq_natCast]
  simp

/-- Two-term recurrence `pₙ = pₙ₋₂ + aₙ pₙ₋₁` for `1 ≤ n`. -/
theorem pSeq_rec {n : ℕ} (hn : 1 ≤ n) :
    pSeq n = pSeq ((n : ℤ) - 2) + (eCFSeq n : ℤ) * pSeq ((n : ℤ) - 1) := by
  rcases n with _ | _ | k
  · omega
  · have h1 : ((1 : ℕ) : ℤ) - 2 = -1 := rfl
    have h2 : ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) := rfl
    rw [h1, h2, pSeq_natCast, pSeq_neg_one, pSeq_natCast]
    simp [GenContFract.cfNumSeq_one]
  · have h1 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℕ) := by omega
    have h2 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [h1, h2, pSeq_natCast, pSeq_natCast, pSeq_natCast, GenContFract.cfNumSeq_add_two]
    push_cast
    ring

/-- Two-term recurrence `qₙ = qₙ₋₂ + aₙ qₙ₋₁` for `1 ≤ n`. -/
theorem qSeq_rec {n : ℕ} (hn : 1 ≤ n) :
    qSeq n = qSeq ((n : ℤ) - 2) + (eCFSeq n : ℤ) * qSeq ((n : ℤ) - 1) := by
  rcases n with _ | _ | k
  · omega
  · have h1 : ((1 : ℕ) : ℤ) - 2 = -1 := rfl
    have h2 : ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) := rfl
    rw [h1, h2, qSeq_natCast, qSeq_neg_one, qSeq_natCast]
    simp [GenContFract.cfDenSeq_one]
  · have h1 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℕ) := by omega
    have h2 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [h1, h2, qSeq_natCast, qSeq_natCast, qSeq_natCast, GenContFract.cfDenSeq_add_two]
    push_cast
    ring

/-- Positivity `0 < qSeq n` for all `n : ℕ`. -/
theorem qSeq_pos (n : ℕ) : 0 < qSeq n := by
  rw [qSeq_natCast]
  exact Int.natCast_pos.mpr (GenContFract.cfDenSeq_pos fun j _ _ ↦ one_le_eCFSeq j)

/-- Positivity `0 < pSeq n` for all `n : ℕ`. -/
theorem pSeq_pos (n : ℕ) : 0 < pSeq n := by
  rw [pSeq_natCast, GenContFract.cfNumSeq_def, eCFSeq_zero]
  have hd := GenContFract.one_le_cfDenSeq (a := eCFSeq) (n := n) fun j _ _ ↦ one_le_eCFSeq j
  omega

/-- Finite convergent evaluation `GenContFract.finEval eCFSeq n = pₙ / qₙ`. -/
theorem finEval_eCFSeq_eq_div (n : ℕ) :
    GenContFract.finEval eCFSeq n = (pSeq n : ℝ) / (qSeq n : ℝ) := by
  rw [GenContFract.finEval_eq_div (fun j _ _ ↦ one_le_eCFSeq j), pSeq_natCast, qSeq_natCast,
    Int.cast_natCast, Int.cast_natCast]

/-- Convergent replacement identity for `1 ≤ n`: substituting `aₙ + 1 / aₙ₊₁` for `aₙ` in the
`n`-th convergent ratio yields the `(n + 1)`-th convergent `pₙ₊₁ / qₙ₊₁`. -/
theorem convergent_replacement_identity {n : ℕ} (hn : 1 ≤ n) :
    ((pSeq ((n : ℤ) - 2) : ℝ) +
        ((eCFSeq n : ℝ) + 1 / (eCFSeq (n + 1) : ℝ)) * (pSeq ((n : ℤ) - 1) : ℝ)) /
      ((qSeq ((n : ℤ) - 2) : ℝ) +
        ((eCFSeq n : ℝ) + 1 / (eCFSeq (n + 1) : ℝ)) * (qSeq ((n : ℤ) - 1) : ℝ)) =
      ((pSeq n : ℝ) + (pSeq ((n : ℤ) - 1) : ℝ) / (eCFSeq (n + 1) : ℝ)) /
        ((qSeq n : ℝ) + (qSeq ((n : ℤ) - 1) : ℝ) / (eCFSeq (n + 1) : ℝ)) ∧
    ((pSeq n : ℝ) + (pSeq ((n : ℤ) - 1) : ℝ) / (eCFSeq (n + 1) : ℝ)) /
      ((qSeq n : ℝ) + (qSeq ((n : ℤ) - 1) : ℝ) / (eCFSeq (n + 1) : ℝ)) =
      ((pSeq ((n : ℤ) - 1) : ℝ) + (eCFSeq (n + 1) : ℝ) * (pSeq n : ℝ)) /
        ((qSeq ((n : ℤ) - 1) : ℝ) + (eCFSeq (n + 1) : ℝ) * (qSeq n : ℝ)) ∧
    ((pSeq ((n : ℤ) - 1) : ℝ) + (eCFSeq (n + 1) : ℝ) * (pSeq n : ℝ)) /
      ((qSeq ((n : ℤ) - 1) : ℝ) + (eCFSeq (n + 1) : ℝ) * (qSeq n : ℝ)) =
      (pSeq (n + 1) : ℝ) / (qSeq (n + 1) : ℝ) := by
  have hp_n : (pSeq n : ℝ) =
      (pSeq ((n : ℤ) - 2) : ℝ) + (eCFSeq n : ℝ) * (pSeq ((n : ℤ) - 1) : ℝ) := by
    exact_mod_cast pSeq_rec hn
  have hq_n : (qSeq n : ℝ) =
      (qSeq ((n : ℤ) - 2) : ℝ) + (eCFSeq n : ℝ) * (qSeq ((n : ℤ) - 1) : ℝ) := by
    exact_mod_cast qSeq_rec hn
  have h1 :
      ((pSeq ((n : ℤ) - 2) : ℝ) +
          ((eCFSeq n : ℝ) + 1 / (eCFSeq (n + 1) : ℝ)) * (pSeq ((n : ℤ) - 1) : ℝ)) /
        ((qSeq ((n : ℤ) - 2) : ℝ) +
          ((eCFSeq n : ℝ) + 1 / (eCFSeq (n + 1) : ℝ)) * (qSeq ((n : ℤ) - 1) : ℝ)) =
        ((pSeq n : ℝ) + (pSeq ((n : ℤ) - 1) : ℝ) / (eCFSeq (n + 1) : ℝ)) /
          ((qSeq n : ℝ) + (qSeq ((n : ℤ) - 1) : ℝ) / (eCFSeq (n + 1) : ℝ)) := by
    rw [hp_n, hq_n]
    congr 1 <;> ring
  have ha1 : (0 : ℝ) < (eCFSeq (n + 1) : ℝ) := Nat.cast_pos.mpr (one_le_eCFSeq (n + 1))
  have hqn : (0 : ℝ) < (qSeq n : ℝ) := Int.cast_pos.mpr (qSeq_pos n)
  have hqn1 : (0 : ℝ) < (qSeq ((n : ℤ) - 1) : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by omega
    rw [hk]
    exact Int.cast_pos.mpr (qSeq_pos k)
  have h2 :
      ((pSeq n : ℝ) + (pSeq ((n : ℤ) - 1) : ℝ) / (eCFSeq (n + 1) : ℝ)) /
        ((qSeq n : ℝ) + (qSeq ((n : ℤ) - 1) : ℝ) / (eCFSeq (n + 1) : ℝ)) =
        ((pSeq ((n : ℤ) - 1) : ℝ) + (eCFSeq (n + 1) : ℝ) * (pSeq n : ℝ)) /
          ((qSeq ((n : ℤ) - 1) : ℝ) + (eCFSeq (n + 1) : ℝ) * (qSeq n : ℝ)) := by
    field_simp [ha1.ne',
      (add_pos hqn (div_pos hqn1 ha1)).ne',
      (add_pos hqn1 (mul_pos ha1 hqn)).ne']
    ring
  have hp_succ : (pSeq (n + 1) : ℝ) =
      (pSeq ((n : ℤ) - 1) : ℝ) + (eCFSeq (n + 1) : ℝ) * (pSeq n : ℝ) := by
    have hrec := pSeq_rec (n := n + 1) (by omega)
    have hs1 : ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 := by omega
    have hs2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    rw [hs1, hs2] at hrec
    exact_mod_cast hrec
  have hq_succ : (qSeq (n + 1) : ℝ) =
      (qSeq ((n : ℤ) - 1) : ℝ) + (eCFSeq (n + 1) : ℝ) * (qSeq n : ℝ) := by
    have hrec := qSeq_rec (n := n + 1) (by omega)
    have hs1 : ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 := by omega
    have hs2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    rw [hs1, hs2] at hrec
    exact_mod_cast hrec
  exact ⟨h1, h2, by rw [hp_succ, hq_succ]⟩

/-! ### Block-3 Sequences and Eliminated Second-Order Recurrence -/

/-- Block-3 sequence `Bᵢ = p_{3i-1}` for `eCFSeq`. -/
def seqB (i : ℕ) : ℤ := pSeq (3 * (i : ℤ) - 1)

/-- Definitional unfolding of `seqB`. -/
theorem seqB_def (i : ℕ) : seqB i = pSeq (3 * (i : ℤ) - 1) := by rfl

/-- Block-3 sequence `Cᵢ = p_{3i}` for `eCFSeq`. -/
def seqC (i : ℕ) : ℤ := pSeq (3 * (i : ℤ))

/-- Definitional unfolding of `seqC`. -/
theorem seqC_def (i : ℕ) : seqC i = pSeq (3 * (i : ℤ)) := by rfl

/-- Block-3 sequence `Aᵢ` for `eCFSeq` (`A₀ = 1`, `A_{i+1} = p_{3i+1}`). -/
def seqA : ℕ → ℤ
  | 0 => 1
  | i + 1 => pSeq (3 * (i : ℤ) + 1)

/-- Definitional unfolding of `seqA`. -/
theorem seqA_def (i : ℕ) :
    seqA i = match i with | 0 => 1 | k + 1 => pSeq (3 * (k : ℤ) + 1) := by
  cases i <;> rfl

/-- Initial value `seqA 0 = 1`. -/
@[simp, grind =] theorem seqA_zero : seqA 0 = 1 := by rfl

/-- Successor value `seqA (i + 1) = pSeq (3 * (i : ℤ) + 1)`. -/
@[simp, grind =] theorem seqA_succ (i : ℕ) : seqA (i + 1) = pSeq (3 * (i : ℤ) + 1) := by rfl

/-- Shifted index formula `seqA i = pSeq (3 * (i : ℤ) - 2)` for `1 ≤ i`. -/
theorem seqA_eq_pSeq {i : ℕ} (hi : 1 ≤ i) : seqA i = pSeq (3 * (i : ℤ) - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 : 3 * ((k + 1 : ℕ) : ℤ) - 2 = 3 * (k : ℤ) + 1 := by omega
  rw [h1, seqA_succ]

/-- Initial value `seqB 0 = 1`. -/
@[simp, grind =] theorem seqB_zero : seqB 0 = 1 := by simp [seqB_def]

/-- Initial value `seqC 0 = 2`. -/
@[simp, grind =] theorem seqC_zero : seqC 0 = 2 := by simp [seqC_def]

/-- Block-3 sequence `B'ᵢ = q_{3i-1}` for `eCFSeq`. -/
def seqB' (i : ℕ) : ℤ := qSeq (3 * (i : ℤ) - 1)

/-- Definitional unfolding of `seqB'`. -/
theorem seqB'_def (i : ℕ) : seqB' i = qSeq (3 * (i : ℤ) - 1) := by rfl

/-- Block-3 sequence `C'ᵢ = q_{3i}` for `eCFSeq`. -/
def seqC' (i : ℕ) : ℤ := qSeq (3 * (i : ℤ))

/-- Definitional unfolding of `seqC'`. -/
theorem seqC'_def (i : ℕ) : seqC' i = qSeq (3 * (i : ℤ)) := by rfl

/-- Block-3 sequence `A'ᵢ` for `eCFSeq` (`A'₀ = 1`, `A'_{i+1} = q_{3i+1}`). -/
def seqA' : ℕ → ℤ
  | 0 => 1
  | i + 1 => qSeq (3 * (i : ℤ) + 1)

/-- Definitional unfolding of `seqA'`. -/
theorem seqA'_def (i : ℕ) :
    seqA' i = match i with | 0 => 1 | k + 1 => qSeq (3 * (k : ℤ) + 1) := by
  cases i <;> rfl

/-- Initial value `seqA' 0 = 1`. -/
@[simp, grind =] theorem seqA'_zero : seqA' 0 = 1 := by rfl

/-- Successor value `seqA' (i + 1) = qSeq (3 * (i : ℤ) + 1)`. -/
@[simp, grind =] theorem seqA'_succ (i : ℕ) : seqA' (i + 1) = qSeq (3 * (i : ℤ) + 1) := by rfl

/-- Shifted index formula `seqA' i = qSeq (3 * (i : ℤ) - 2)` for `1 ≤ i`. -/
theorem seqA'_eq_qSeq {i : ℕ} (hi : 1 ≤ i) : seqA' i = qSeq (3 * (i : ℤ) - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 : 3 * ((k + 1 : ℕ) : ℤ) - 2 = 3 * (k : ℤ) + 1 := by omega
  rw [h1, seqA'_succ]

/-- Initial value `seqB' 0 = 0`. -/
@[simp, grind =] theorem seqB'_zero : seqB' 0 = 0 := by simp [seqB'_def]

/-- Initial value `seqC' 0 = 1`. -/
@[simp, grind =] theorem seqC'_zero : seqC' 0 = 1 := by simp [seqC'_def]

private lemma block_B_step {f : ℤ → ℤ}
    (hf : ∀ n : ℕ, 1 ≤ n → f n = f ((n : ℤ) - 2) + (eCFSeq n : ℤ) * f ((n : ℤ) - 1))
    (k : ℕ) :
    f (3 * ((k + 1 : ℕ) : ℤ) - 1) =
      2 * ((k + 1 : ℕ) : ℤ) * f (3 * (k : ℤ) + 1) + f (3 * (k : ℤ)) := by
  have hrec := hf (3 * (k + 1) - 1) (by omega)
  have h0 : ((3 * (k + 1) - 1 : ℕ) : ℤ) = 3 * ((k + 1 : ℕ) : ℤ) - 1 := by omega
  have h1 : ((3 * (k + 1) - 1 : ℕ) : ℤ) - 2 = 3 * (k : ℤ) := by omega
  have h2 : ((3 * (k + 1) - 1 : ℕ) : ℤ) - 1 = 3 * (k : ℤ) + 1 := by omega
  rw [h1, h2, eCFSeq_three_mul_sub_one (by omega), h0] at hrec
  push_cast at hrec ⊢
  linarith

private lemma block_A_step {f : ℤ → ℤ}
    (hf : ∀ n : ℕ, 1 ≤ n → f n = f ((n : ℤ) - 2) + (eCFSeq n : ℤ) * f ((n : ℤ) - 1))
    (k : ℕ) :
    f (3 * (k : ℤ) + 1) = f (3 * (k : ℤ)) + f (3 * (k : ℤ) - 1) := by
  have hrec := hf (3 * k + 1) (by omega)
  have h0 : ((3 * k + 1 : ℕ) : ℤ) = 3 * (k : ℤ) + 1 := by omega
  have h1 : ((3 * k + 1 : ℕ) : ℤ) - 2 = 3 * (k : ℤ) - 1 := by omega
  have h2 : ((3 * k + 1 : ℕ) : ℤ) - 1 = 3 * (k : ℤ) := by omega
  have ha : eCFSeq (3 * k + 1) = 1 := by
    cases k with
    | zero => exact eCFSeq_one
    | succ m => exact eCFSeq_three_mul_add_one (by omega)
  rw [h1, h2, ha, h0] at hrec
  simp only [Nat.cast_one, one_mul] at hrec
  linarith

private lemma block_C_step {f : ℤ → ℤ}
    (hf : ∀ n : ℕ, 1 ≤ n → f n = f ((n : ℤ) - 2) + (eCFSeq n : ℤ) * f ((n : ℤ) - 1))
    (k : ℕ) :
    f (3 * ((k + 1 : ℕ) : ℤ)) =
      f (3 * (k : ℤ) + 1) + f (3 * ((k + 1 : ℕ) : ℤ) - 1) := by
  have hrec := hf (3 * (k + 1)) (by omega)
  have h0 : ((3 * (k + 1) : ℕ) : ℤ) = 3 * ((k + 1 : ℕ) : ℤ) := by omega
  have h1 : ((3 * (k + 1) : ℕ) : ℤ) - 2 = 3 * (k : ℤ) + 1 := by omega
  have h2 : ((3 * (k + 1) : ℕ) : ℤ) - 1 = 3 * ((k + 1 : ℕ) : ℤ) - 1 := by omega
  rw [h1, h2, eCFSeq_three_mul (by omega), h0] at hrec
  simp only [Nat.cast_one, one_mul] at hrec
  linarith

/-- Linear relation `seqB i = 2 * i * seqA i + seqC (i - 1)` for `1 ≤ i`. -/
theorem seqB_eq {i : ℕ} (hi : 1 ≤ i) :
    seqB i = 2 * (i : ℤ) * seqA i + seqC (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [seqB_def, seqA_succ, Nat.add_sub_cancel, seqC_def]
  exact block_B_step (fun _ hn ↦ pSeq_rec hn) k

/-- Linear relation `seqA i = seqC (i - 1) + seqB (i - 1)` for `1 ≤ i`. -/
theorem seqA_eq {i : ℕ} (hi : 1 ≤ i) :
    seqA i = seqC (i - 1) + seqB (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [seqA_succ, Nat.add_sub_cancel, seqC_def, seqB_def]
  exact block_A_step (fun _ hn ↦ pSeq_rec hn) k

/-- Linear relation `seqC i = seqA i + seqB i` for all `i : ℕ`. -/
theorem seqC_eq (i : ℕ) : seqC i = seqA i + seqB i := by
  cases i with
  | zero => simp
  | succ k =>
    rw [seqC_def, seqA_succ, seqB_def]
    exact block_C_step (fun _ hn ↦ pSeq_rec hn) k

/-- Linear relation `seqB' i = 2 * i * seqA' i + seqC' (i - 1)` for `1 ≤ i`. -/
theorem seqB'_eq {i : ℕ} (hi : 1 ≤ i) :
    seqB' i = 2 * (i : ℤ) * seqA' i + seqC' (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [seqB'_def, seqA'_succ, Nat.add_sub_cancel, seqC'_def]
  exact block_B_step (fun _ hn ↦ qSeq_rec hn) k

/-- Linear relation `seqA' i = seqC' (i - 1) + seqB' (i - 1)` for `1 ≤ i`. -/
theorem seqA'_eq {i : ℕ} (hi : 1 ≤ i) :
    seqA' i = seqC' (i - 1) + seqB' (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [seqA'_succ, Nat.add_sub_cancel, seqC'_def, seqB'_def]
  exact block_A_step (fun _ hn ↦ qSeq_rec hn) k

/-- Linear relation `seqC' i = seqA' i + seqB' i` for all `i : ℕ`. -/
theorem seqC'_eq (i : ℕ) : seqC' i = seqA' i + seqB' i := by
  cases i with
  | zero => simp
  | succ k =>
    rw [seqC'_def, seqA'_succ, seqB'_def]
    exact block_C_step (fun _ hn ↦ qSeq_rec hn) k

/-- Initial value `seqA 1 = 3`. -/
theorem seqA_one : seqA 1 = 3 := by
  rw [seqA_eq le_rfl]
  simp

/-- Initial pair `(seqA 0, seqA 1) = (1, 3)`. -/
theorem seqA_init : (seqA 0, seqA 1) = (1, 3) := by
  rw [seqA_zero, seqA_one]

/-- Initial value `seqA' 1 = 1`. -/
theorem seqA'_one : seqA' 1 = 1 := by
  rw [seqA'_eq le_rfl]
  simp

/-- Initial pair `(seqA' 0, seqA' 1) = (1, 1)`. -/
theorem seqA'_init : (seqA' 0, seqA' 1) = (1, 1) := by
  rw [seqA'_zero, seqA'_one]

private lemma eliminated_rec (A B C : ℕ → ℤ)
    (hA : ∀ i, 1 ≤ i → A i = C (i - 1) + B (i - 1))
    (hB : ∀ i, 1 ≤ i → B i = 2 * (i : ℤ) * A i + C (i - 1))
    (hC : ∀ i, C i = A i + B i)
    (h0 : C 0 - B 0 = A 0) {n : ℕ} (hn : 1 ≤ n) :
    A (n + 1) = 2 * (2 * (n : ℤ) + 1) * A n + A (n - 1) := by
  have hAn1 := hA (n + 1) (by omega)
  rw [Nat.add_sub_cancel] at hAn1
  have hCn := hC n
  have hBn := hB n hn
  have h2C : 2 * C (n - 1) = A n + A (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]
    have hAm1 := hA (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hAm1
    cases m with
    | zero => linarith
    | succ k =>
      have hCk1 := hC (k + 1)
      linarith
  linarith

/-- Eliminated second-order recurrence `seqA (n + 1) = 2 * (2 * n + 1) * seqA n + seqA (n - 1)`
for `1 ≤ n`. -/
theorem seqA_rec {n : ℕ} (hn : 1 ≤ n) :
    seqA (n + 1) = 2 * (2 * (n : ℤ) + 1) * seqA n + seqA (n - 1) :=
  eliminated_rec seqA seqB seqC (fun _ hi ↦ seqA_eq hi) (fun _ hi ↦ seqB_eq hi) seqC_eq
    (by simp) hn

/-- Eliminated second-order recurrence
`seqA' (n + 1) = 2 * (2 * n + 1) * seqA' n + seqA' (n - 1)` for `1 ≤ n`. -/
theorem seqA'_rec {n : ℕ} (hn : 1 ≤ n) :
    seqA' (n + 1) = 2 * (2 * (n : ℤ) + 1) * seqA' n + seqA' (n - 1) :=
  eliminated_rec seqA' seqB' seqC' (fun _ hi ↦ seqA'_eq hi) (fun _ hi ↦ seqB'_eq hi) seqC'_eq
    (by simp) hn

/-! ### Positivity and Factorial Growth Bounds -/

/-- Positivity `0 < seqA n` for all `n : ℕ`. -/
theorem seqA_pos (n : ℕ) : 0 < seqA n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [seqA_succ]
    exact pSeq_pos (3 * k + 1)

/-- Positivity `0 < seqA' n` for all `n : ℕ`. -/
theorem seqA'_pos (n : ℕ) : 0 < seqA' n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [seqA'_succ]
    exact qSeq_pos (3 * k + 1)

private lemma factorial_bound_of_rec (S : ℕ → ℤ) (c : ℤ) (hc : 0 ≤ c)
    (hpos : ∀ k, 0 < S k)
    (hrec : ∀ k, 1 ≤ k → S (k + 1) = 2 * (2 * (k : ℤ) + 1) * S k + S (k - 1))
    (h1 : ((2 * 1)! : ℤ) ≤ c * (1! : ℤ) * S 1) {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n)! : ℤ) ≤ c * (n ! : ℤ) * S n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => exact h1
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have ih' := ih hm1
    have hSrec := hrec (m + 1) hm1
    have hSpos : 0 < S (m + 1 - 1) := hpos (m + 1 - 1)
    have hfac2 : ((2 * (m + 1 + 1))! : ℤ) =
        2 * ((m + 1 + 1 : ℕ) : ℤ) * (2 * ((m + 1 : ℕ) : ℤ) + 1) * ((2 * (m + 1))! : ℤ) := by
      have h2m : 2 * (m + 1 + 1) = (2 * (m + 1) + 1) + 1 := by omega
      rw [h2m, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hfac1 : ((m + 1 + 1)! : ℤ) = ((m + 1 + 1 : ℕ) : ℤ) * ((m + 1)! : ℤ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hcoeff : (0 : ℤ) ≤ 2 * ((m + 1 + 1 : ℕ) : ℤ) * (2 * ((m + 1 : ℕ) : ℤ) + 1) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left ih' hcoeff
    have htail : (0 : ℤ) ≤ c * ((m + 1 + 1)! : ℤ) * S (m + 1 - 1) := by
      have hfp : (0 : ℤ) ≤ ((m + 1 + 1)! : ℤ) := Int.natCast_nonneg _
      exact mul_nonneg (mul_nonneg hc hfp) hSpos.le
    rw [hfac2]
    calc
      2 * ((m + 1 + 1 : ℕ) : ℤ) * (2 * ((m + 1 : ℕ) : ℤ) + 1) * ((2 * (m + 1))! : ℤ)
        ≤ 2 * ((m + 1 + 1 : ℕ) : ℤ) * (2 * ((m + 1 : ℕ) : ℤ) + 1) *
            (c * ((m + 1)! : ℤ) * S (m + 1)) := hmul
      _ ≤ 2 * ((m + 1 + 1 : ℕ) : ℤ) * (2 * ((m + 1 : ℕ) : ℤ) + 1) *
            (c * ((m + 1)! : ℤ) * S (m + 1)) +
            c * ((m + 1 + 1)! : ℤ) * S (m + 1 - 1) := le_add_of_nonneg_right htail
      _ = c * ((m + 1 + 1)! : ℤ) * S (m + 1 + 1) := by
          rw [hSrec, hfac1]
          push_cast
          ring

/-- Factorial growth bound `((2 * n)! : ℤ) ≤ (n ! : ℤ) * seqA n` for `1 ≤ n`. -/
theorem factorial_bound_seqA {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n)! : ℤ) ≤ (n ! : ℤ) * seqA n := by
  have h1 : ((2 * 1)! : ℤ) ≤ 1 * (1! : ℤ) * seqA 1 := by
    rw [seqA_one]
    decide
  simpa using factorial_bound_of_rec seqA 1 zero_le_one seqA_pos (fun _ hk ↦ seqA_rec hk) h1 hn

/-- Factorial growth bound `((2 * n)! : ℤ) ≤ 2 * (n ! : ℤ) * seqA' n` for `1 ≤ n`. -/
theorem factorial_bound_seqA' {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n)! : ℤ) ≤ 2 * (n ! : ℤ) * seqA' n := by
  have h1 : ((2 * 1)! : ℤ) ≤ 2 * (1! : ℤ) * seqA' 1 := by
    rw [seqA'_one]
    decide
  exact factorial_bound_of_rec seqA' 2 (by omega) seqA'_pos (fun _ hk ↦ seqA'_rec hk) h1 hn

/-! ### Source Erratum Counterexample -/

private lemma errata_unshifted_of_block (f : ℤ → ℤ) (A B C : ℕ → ℤ)
    (hB : ∀ i, B i = f (3 * (i : ℤ) - 1))
    (hC : ∀ i, C i = f (3 * (i : ℤ)))
    (hAs : ∀ i, A (i + 1) = f (3 * (i : ℤ) + 1))
    (hA1 : ∀ i, 1 ≤ i → A i = C (i - 1) + B (i - 1))
    (hB1 : ∀ i, 1 ≤ i → B i = 2 * (i : ℤ) * A i + C (i - 1))
    (hC1 : ∀ i, C i = A i + B i)
    (hposA : 0 < A 1) (hposC : 0 < C 0) :
    let B' : ℕ → ℤ := fun i ↦ f (3 * (i : ℤ) - 1)
    let C' : ℕ → ℤ := fun i ↦ f (3 * (i : ℤ))
    let A' : ℕ → ℤ := fun i ↦ f (3 * (i : ℤ) + 1)
    A' 1 ≠ C' 0 + B' 0 ∧ B' 1 ≠ 2 * 1 * A' 1 + C' 0 ∧ A' 2 ≠ 6 * A' 1 + A' 0 := by
  have ha1 : A 1 = C 0 + B 0 := by simpa using hA1 1 le_rfl
  have hb1 : B 1 = 2 * A 1 + C 0 := by simpa using hB1 1 le_rfl
  have hc1 : C 1 = A 1 + B 1 := hC1 1
  have ha2 : A 2 = C 1 + B 1 := by simpa using hA1 2 (by omega)
  have hb2 : B 2 = 4 * A 2 + C 1 := by
    have h := hB1 2 (by omega)
    norm_num at h
    exact h
  have hc2 : C 2 = A 2 + B 2 := hC1 2
  have ha3 : A 3 = C 2 + B 2 := by simpa using hA1 3 (by omega)
  have hAs0 : A 1 = f (3 * (0 : ℤ) + 1) := hAs 0
  have hAs1 : A 2 = f (3 * (1 : ℤ) + 1) := hAs 1
  have hAs2 : A 3 = f (3 * (2 : ℤ) + 1) := hAs 2
  have hC0 : C 0 = f (3 * (0 : ℤ)) := hC 0
  have hB0 : B 0 = f (3 * (0 : ℤ) - 1) := hB 0
  have hB1' : B 1 = f (3 * (1 : ℤ) - 1) := hB 1
  dsimp only
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [← hAs1, ← hC0, ← hB0, ← hB1', ← hAs2, ← hAs0]
  refine ⟨by omega, by omega, by omega⟩

/-- Counterexample to the unshifted block assignment
`(p_{3i-1}, p_{3i}, p_{3i+1}) = (B_i, C_i, A_i)` for convergent numerators: setting
`B i = pSeq (3 * i - 1)`, `C i = pSeq (3 * i)`, and `A i = pSeq (3 * i + 1)` violates
`A 1 = C 0 + B 0`, `B 1 = 2 * 1 * A 1 + C 0`, and `A 2 = 6 * A 1 + A 0`. -/
theorem errata_unshifted_indexing_counterexample :
    let B : ℕ → ℤ := fun i ↦ pSeq (3 * (i : ℤ) - 1)
    let C : ℕ → ℤ := fun i ↦ pSeq (3 * (i : ℤ))
    let A : ℕ → ℤ := fun i ↦ pSeq (3 * (i : ℤ) + 1)
    A 1 ≠ C 0 + B 0 ∧ B 1 ≠ 2 * 1 * A 1 + C 0 ∧ A 2 ≠ 6 * A 1 + A 0 :=
  errata_unshifted_of_block pSeq seqA seqB seqC seqB_def seqC_def seqA_succ
    (fun _ hi ↦ seqA_eq hi) (fun _ hi ↦ seqB_eq hi) seqC_eq (seqA_pos 1) (by simp)

/-- Counterexample to the unshifted block assignment
`(q_{3i-1}, q_{3i}, q_{3i+1}) = (B'_i, C'_i, A'_i)` for convergent denominators: setting
`B' i = qSeq (3 * i - 1)`, `C' i = qSeq (3 * i)`, and `A' i = qSeq (3 * i + 1)` violates
`A' 1 = C' 0 + B' 0`, `B' 1 = 2 * 1 * A' 1 + C' 0`, and `A' 2 = 6 * A' 1 + A' 0`. -/
theorem errata_unshifted_indexing_counterexample_den :
    let B' : ℕ → ℤ := fun i ↦ qSeq (3 * (i : ℤ) - 1)
    let C' : ℕ → ℤ := fun i ↦ qSeq (3 * (i : ℤ))
    let A' : ℕ → ℤ := fun i ↦ qSeq (3 * (i : ℤ) + 1)
    A' 1 ≠ C' 0 + B' 0 ∧ B' 1 ≠ 2 * 1 * A' 1 + C' 0 ∧ A' 2 ≠ 6 * A' 1 + A' 0 :=
  errata_unshifted_of_block qSeq seqA' seqB' seqC' seqB'_def seqC'_def seqA'_succ
    (fun _ hi ↦ seqA'_eq hi) (fun _ hi ↦ seqB'_eq hi) seqC'_eq (seqA'_pos 1) (by simp)

end Papers.arxiv_2607_19418

end
