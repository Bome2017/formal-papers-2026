module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuxing Zhou, "Stable
   evaluation of derivatives for barycentric and continued fraction representations of rational
   functions", arXiv:2601.10667 (v2), https://arxiv.org/abs/2601.10667, DOI:
   https://doi.org/10.1007/s40687-026-00655-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ThieleContinuedFraction
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Thiele Continued Fractions and Exact Arithmetic Equivalence of Evaluators

Formalization of Section 3(a) of Tobin A. Driscoll and Yuxing Zhou,
*Stable evaluation of derivatives for barycentric and continued fraction representations of rational
functions* (`arXiv:2601.10667v2`, `main.tex`, compiled lines
177–230), covering Thiele continued fraction (TCF) representation, iterative weight construction,
tail-ordered and single-division generic continued fraction evaluation, their exact arithmetic
equivalence, the TCF-to-generic embedding, the generic continued fraction display discrepancy, a
concrete 3-node interpolation witness, and bridges to
`PaperLib.NumericalAnalysis.Approximation.ThieleContinuedFraction`.

## Main declarations

- **TCF representation and iterative construction**:
  `Papers.arxiv_2601_10667.tcfTailEval`, `Papers.arxiv_2601_10667.tcfEval`,
  `Papers.arxiv_2601_10667.tcfCoeffsFromValues`, `Papers.arxiv_2601_10667.tcfInnerSeq`,
  `Papers.arxiv_2601_10667.tcfEval_tcfCoeffsFromValues_eq`.
- **Generic continued fraction evaluators and Theorem 1 exact arithmetic**:
  `Papers.arxiv_2601_10667.cfTailSeq`, `Papers.arxiv_2601_10667.cfTailEval`,
  `Papers.arxiv_2601_10667.cfOneDivPair`, `Papers.arxiv_2601_10667.cfOneDivEval`,
  `Papers.arxiv_2601_10667.cfOneDiv_ne_zero_iff_cfTail_ne_zero`,
  `Papers.arxiv_2601_10667.cfOneDivPair_fst_ne_zero`,
  `Papers.arxiv_2601_10667.cfOneDivPair_ratio_eq_cfTailSeq`,
  `Papers.arxiv_2601_10667.cfOneDivPair_fst_eq_mul`,
  `Papers.arxiv_2601_10667.cfOneDivPair_zero_snd_ne_zero`,
  `Papers.arxiv_2601_10667.cfOneDivEval_eq_cfTailEval`.
- **TCF-to-generic continued fraction embedding**:
  `Papers.arxiv_2601_10667.tcfNumVec`, `Papers.arxiv_2601_10667.tcfDenVec`,
  `Papers.arxiv_2601_10667.cfTailEval_tcfNumVec`,
  `Papers.arxiv_2601_10667.cfOneDivEval_tcfNumVec`.
- **Generic continued fraction expression and display discrepancy**:
  `Papers.arxiv_2601_10667.cfGenericBuggyTail`,
  `Papers.arxiv_2601_10667.cfGenericLiteralBuggy`,
  `Papers.arxiv_2601_10667.cfGeneric_literal_erratum_counterexample`,
  `Papers.arxiv_2601_10667.cfGenericTail`, `Papers.arxiv_2601_10667.cfGenericEval`,
  `Papers.arxiv_2601_10667.cfGenericEval_eq_cfTailEval`.
- **Concrete 3-node intended-domain witness**:
  `Papers.arxiv_2601_10667.tcf_three_node_witness`.
- **Canonical `PaperLib` bridges**:
  `Papers.arxiv_2601_10667.tcfExtendSeq`,
  `Papers.arxiv_2601_10667.tcfInnerSeq_eq_thieleFieldInvDiff`,
  `Papers.arxiv_2601_10667.tcfCoeffsFromValues_eq_thieleFieldInvDiff`,
  `Papers.arxiv_2601_10667.tcfEval_eq_thieleConvergentEval`.

## Source correspondence

- `main.tex` (`arXiv:2601.10667v2`), Section 3 (,
  compiled lines 177–230):
  - Eq.  (lines 180–184): `Papers.arxiv_2601_10667.tcfTailEval`,
    `Papers.arxiv_2601_10667.tcfEval`, `Papers.arxiv_2601_10667.tcfEval_fin_one`,
    `Papers.arxiv_2601_10667.tcfEval_fin_two`, `Papers.arxiv_2601_10667.tcfEval_fin_three`.
  - Iterative weight recurrence (lines 185–192): `Papers.arxiv_2601_10667.tcfCoeffsFromValues`,
    `Papers.arxiv_2601_10667.tcfInnerSeq`,
    `Papers.arxiv_2601_10667.tcfEval_tcfCoeffsFromValues_eq`.
  - Eq.  (lines 194–198):
    `Papers.arxiv_2601_10667.cfGenericLiteralBuggy`,
    `Papers.arxiv_2601_10667.cfGeneric_literal_erratum_counterexample`,
    `Papers.arxiv_2601_10667.cfGenericEval`,
    `Papers.arxiv_2601_10667.cfGenericEval_eq_cfTailEval`.
  - Eq.  (lines 199–207): `Papers.arxiv_2601_10667.cfTailSeq`,
    `Papers.arxiv_2601_10667.cfTailEval`.
  - Eq.  (lines 208–217): `Papers.arxiv_2601_10667.cfOneDivPair`,
    `Papers.arxiv_2601_10667.cfOneDivEval`.
  - Theorem 1 exact arithmetic & Eq.  (lines 218–230):
    `Papers.arxiv_2601_10667.cfOneDiv_ne_zero_iff_cfTail_ne_zero`,
    `Papers.arxiv_2601_10667.cfOneDivPair_fst_ne_zero`,
    `Papers.arxiv_2601_10667.cfOneDivPair_ratio_eq_cfTailSeq`,
    `Papers.arxiv_2601_10667.cfOneDivPair_fst_eq_mul`,
    `Papers.arxiv_2601_10667.cfOneDivPair_zero_snd_ne_zero`,
    `Papers.arxiv_2601_10667.cfOneDivEval_eq_cfTailEval`.

## Formalization notes

In `main.tex` (`arXiv:2601.10667v2`, line 196,
), the tail of the continued fraction is printed as
$a_{n-2}/(b_{n-1} + a_{n-1}/b_n)$ instead of $a_{n-1}/(b_{n-1} + a_n/b_n)$. For $n = 4$ with
$a = (0, 1, 2, 3, 4)$ and $b = (0, 1, 1, 1, 1)$ over $\mathbb{Q}$, every denominator in both the
displayed formula and the tail-ordered procedure is nonzero, yet the literal formula yields
$3/7 \neq 4/9$ (`Papers.arxiv_2601_10667.cfGeneric_literal_erratum_counterexample`). Restoring
$a_{n-1}/(b_{n-1} + a_n/b_n)$ (`Papers.arxiv_2601_10667.cfGenericEval`) gives exact agreement
with `Papers.arxiv_2601_10667.cfTailEval`
(`Papers.arxiv_2601_10667.cfGenericEval_eq_cfTailEval`).
-/

public section

namespace Papers.arxiv_2601_10667

section TCF

variable {𝕜 : Type*} [Field 𝕜]

/-- Bottom-up tail evaluation of a Thiele continued fraction with nodes `z` and weights `w`
at `ζ`, starting from index `k` up to `n`. Returns `0` for `k > n`. -/
def tcfTailEval {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (k : ℕ) : 𝕜 :=
  if hk : k < n then
    w ⟨k, Nat.lt_succ_of_lt hk⟩ + (ζ - z ⟨k, Nat.lt_succ_of_lt hk⟩) / tcfTailEval z w ζ (k + 1)
  else if k = n then
    w ⟨n, Nat.lt_succ_self n⟩
  else 0
termination_by n - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfTailEval`. -/
theorem tcfTailEval_def {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) (k : ℕ) :
    tcfTailEval z w ζ k =
      if hk : k < n then
        w ⟨k, Nat.lt_succ_of_lt hk⟩ +
          (ζ - z ⟨k, Nat.lt_succ_of_lt hk⟩) / tcfTailEval z w ζ (k + 1)
      else if k = n then
        w ⟨n, Nat.lt_succ_self n⟩
      else 0 := by
  rw [tcfTailEval]

/-- Recursive step of `Papers.arxiv_2601_10667.tcfTailEval` for `k < n`. -/
theorem tcfTailEval_of_lt {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) {k : ℕ} (hk : k < n) :
    tcfTailEval z w ζ k =
      w ⟨k, Nat.lt_succ_of_lt hk⟩ +
        (ζ - z ⟨k, Nat.lt_succ_of_lt hk⟩) / tcfTailEval z w ζ (k + 1) := by
  rw [tcfTailEval_def]
  split_ifs
  rfl

/-- Terminal value of `Papers.arxiv_2601_10667.tcfTailEval` at the last index `n`. -/
@[simp, grind =] theorem tcfTailEval_last {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    tcfTailEval z w ζ n = w ⟨n, Nat.lt_succ_self n⟩ := by rw [tcfTailEval_def]; simp

/-- Out-of-bounds value of `Papers.arxiv_2601_10667.tcfTailEval` for `n < k`. -/
theorem tcfTailEval_of_gt {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) {k : ℕ} (hk : n < k) :
    tcfTailEval z w ζ k = 0 := by
  rw [tcfTailEval_def]
  split_ifs <;> first | rfl | omega

/-- Thiele continued fraction evaluation `r(ζ)` with `n + 1` nodes `z` and weights `w`. -/
def tcfEval {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) : 𝕜 := tcfTailEval z w ζ 0

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfEval`. -/
theorem tcfEval_def {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    tcfEval z w ζ = tcfTailEval z w ζ 0 := by
  rw [tcfEval]

/-- Single-node evaluation of `Papers.arxiv_2601_10667.tcfEval`. -/
@[simp, grind =] theorem tcfEval_fin_one (z w : Fin 1 → 𝕜) (ζ : 𝕜) : tcfEval z w ζ = w 0 := by
  rw [tcfEval_def, tcfTailEval_last]; rfl

/-- Two-node expansion of `Papers.arxiv_2601_10667.tcfEval`. -/
theorem tcfEval_fin_two (z w : Fin 2 → 𝕜) (ζ : 𝕜) :
    tcfEval z w ζ = w 0 + (ζ - z 0) / w 1 := by
  rw [tcfEval_def, tcfTailEval_of_lt z w ζ (by omega), tcfTailEval_last]; rfl

/-- Three-node expansion of `Papers.arxiv_2601_10667.tcfEval`. -/
theorem tcfEval_fin_three (z w : Fin 3 → 𝕜) (ζ : 𝕜) :
    tcfEval z w ζ = w 0 + (ζ - z 0) / (w 1 + (ζ - z 1) / w 2) := by
  rw [tcfEval_def, tcfTailEval_of_lt z w ζ (by omega), tcfTailEval_of_lt z w ζ (by omega),
    tcfTailEval_last]
  rfl

end TCF

section TCFConstruction

variable {𝕜 : Type*} [Field 𝕜]

mutual
/-- Iterative Thiele continued fraction coefficients `w_k` constructed from nodes `z` and
interpolated values `f`, given by `w_k = t_k` at the end of the `k`-th forward loop. -/
def tcfCoeffsFromValues {n : ℕ} (z f : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) : 𝕜 :=
  tcfInnerSeq z f k k.1
termination_by (k.1, k.1 + 1)

/-- Intermediate forward recurrence sequence `t_i` used to compute the `k`-th Thiele continued
fraction coefficient `w_k` from nodes `z` and values `f`. -/
def tcfInnerSeq {n : ℕ} (z f : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) (i : ℕ) : 𝕜 :=
  match i with
  | 0 => f k
  | i + 1 =>
    if hi : i < k.1 then
      (z k - z ⟨i, Nat.lt_trans hi k.isLt⟩) /
        (-tcfCoeffsFromValues z f ⟨i, Nat.lt_trans hi k.isLt⟩ + tcfInnerSeq z f k i)
    else 0
termination_by (k.1, i)
end

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfCoeffsFromValues`. -/
theorem tcfCoeffsFromValues_def {n : ℕ} (z f : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) :
    tcfCoeffsFromValues z f k = tcfInnerSeq z f k k.1 := by rw [tcfCoeffsFromValues]

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfInnerSeq`. -/
theorem tcfInnerSeq_def {n : ℕ} (z f : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) (i : ℕ) :
    tcfInnerSeq z f k i =
      match i with
      | 0 => f k
      | i + 1 =>
        if hi : i < k.1 then
          (z k - z ⟨i, Nat.lt_trans hi k.isLt⟩) /
            (-tcfCoeffsFromValues z f ⟨i, Nat.lt_trans hi k.isLt⟩ + tcfInnerSeq z f k i)
        else 0 := by cases i <;> rw [tcfInnerSeq]

/-- Initial term `t_0 = f_k` of `Papers.arxiv_2601_10667.tcfInnerSeq`. -/
@[simp, grind =] theorem tcfInnerSeq_zero {n : ℕ} (z f : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) :
    tcfInnerSeq z f k 0 = f k := by rw [tcfInnerSeq_def]

/-- Forward recurrence step of `Papers.arxiv_2601_10667.tcfInnerSeq` for `i < k`. -/
theorem tcfInnerSeq_succ_of_lt {n : ℕ} (z f : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) {i : ℕ}
    (hi : i < k.1) :
    tcfInnerSeq z f k (i + 1) =
      (z k - z ⟨i, Nat.lt_trans hi k.isLt⟩) /
        (-tcfCoeffsFromValues z f ⟨i, Nat.lt_trans hi k.isLt⟩ + tcfInnerSeq z f k i) := by
  rw [tcfInnerSeq_def]; simp [hi]

/-- Out-of-bounds value of `Papers.arxiv_2601_10667.tcfInnerSeq` beyond index `k`. -/
@[simp, grind =] theorem tcfInnerSeq_succ_of_le {n : ℕ} (z f : Fin (n + 1) → 𝕜) (k : Fin (n + 1))
    {i : ℕ} (hi : k.1 ≤ i) : tcfInnerSeq z f k (i + 1) = 0 := by
  rw [tcfInnerSeq_def]; simp [Nat.not_lt.mpr hi]

/-- Base coefficient `w_0 = f_0` produced by `Papers.arxiv_2601_10667.tcfCoeffsFromValues`. -/
@[simp, grind =] theorem tcfCoeffsFromValues_zero {n : ℕ} (z f : Fin (n + 1) → 𝕜) :
    tcfCoeffsFromValues z f 0 = f 0 := by
  rw [tcfCoeffsFromValues_def]; exact tcfInnerSeq_zero z f 0

end TCFConstruction

section GenericCF

variable {𝕜 : Type*} [Field 𝕜]

/-- Tail-ordered continued fraction remainder sequence `u_k` for numerator/denominator tuples
`a b : Fin (n + 1) → 𝕜` (with `a 0` unused): `u_{n+1} = 0` and `u_k = a_k / (b_k + u_{k+1})` for
`1 ≤ k ≤ n`. Returns `0` for `k = 0` or `k > n`. -/
def cfTailSeq {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) : 𝕜 :=
  if hk : 1 ≤ k ∧ k ≤ n then
    a ⟨k, Nat.lt_succ_of_le hk.2⟩ / (b ⟨k, Nat.lt_succ_of_le hk.2⟩ + cfTailSeq a b (k + 1))
  else 0
termination_by n + 1 - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.cfTailSeq`. -/
theorem cfTailSeq_def {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) :
    cfTailSeq a b k =
      if hk : 1 ≤ k ∧ k ≤ n then
        a ⟨k, Nat.lt_succ_of_le hk.2⟩ / (b ⟨k, Nat.lt_succ_of_le hk.2⟩ + cfTailSeq a b (k + 1))
      else 0 := by rw [cfTailSeq]

/-- `cfTailSeq` vanishes at index `0`. -/
@[simp, grind =] theorem cfTailSeq_zero {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfTailSeq a b 0 = 0 := by rw [cfTailSeq_def]; simp

/-- Base case `u_{n+1} = 0` of `Papers.arxiv_2601_10667.cfTailSeq`. -/
@[simp, grind =] theorem cfTailSeq_succ {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfTailSeq a b (n + 1) = 0 := by rw [cfTailSeq_def]; simp

/-- Out-of-bounds vanishing of `Papers.arxiv_2601_10667.cfTailSeq` for `n < k`. -/
theorem cfTailSeq_of_gt {n : ℕ} (a b : Fin (n + 1) → 𝕜) {k : ℕ} (hk : n < k) :
    cfTailSeq a b k = 0 := by rw [cfTailSeq_def]; split_ifs <;> first | rfl | omega

/-- Backward recurrence step of `Papers.arxiv_2601_10667.cfTailSeq` for `1 ≤ k < n + 1`. -/
theorem cfTailSeq_of_lt {n : ℕ} (a b : Fin (n + 1) → 𝕜) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n + 1) :
    cfTailSeq a b k = a ⟨k, hkn⟩ / (b ⟨k, hkn⟩ + cfTailSeq a b (k + 1)) := by
  rw [cfTailSeq_def]; split_ifs <;> first | rfl | omega

/-- Tail-ordered generic continued fraction evaluator `u_0 = b_0 + u_1`. -/
def cfTailEval {n : ℕ} (a b : Fin (n + 1) → 𝕜) : 𝕜 := b 0 + cfTailSeq a b 1

/-- Definitional unfolding of `Papers.arxiv_2601_10667.cfTailEval`. -/
theorem cfTailEval_def {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfTailEval a b = b 0 + cfTailSeq a b 1 := by
  rw [cfTailEval]

/-- Single-term evaluation of `Papers.arxiv_2601_10667.cfTailEval`. -/
@[simp, grind =] theorem cfTailEval_fin_one (a b : Fin 1 → 𝕜) :
    cfTailEval a b = b 0 := by
  rw [cfTailEval_def, cfTailSeq_succ, add_zero]

/-- Single-division continued fraction pair `(p_k, q_k)` for `a b : Fin (n + 1) → 𝕜`,
initialized at `(p_{n+1}, q_{n+1}) = (1, 0)`, stepped by
`(p_k, q_k) = (b_k p_{k+1} + q_{k+1}, a_k p_{k+1})` for `1 ≤ k ≤ n`, and closed by
`(p_0, q_0) = (b_0 p_1 + q_1, p_1)`. Returns `(1, 0)` for `k > n`. -/
def cfOneDivPair {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) : 𝕜 × 𝕜 :=
  if 1 ≤ k then
    if hkn : k ≤ n then
      (b ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair a b (k + 1)).1 +
          (cfOneDivPair a b (k + 1)).2,
        a ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair a b (k + 1)).1)
    else (1, 0)
  else
    (b 0 * (cfOneDivPair a b 1).1 + (cfOneDivPair a b 1).2, (cfOneDivPair a b 1).1)
termination_by n + 1 - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.cfOneDivPair`. -/
theorem cfOneDivPair_def {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) :
    cfOneDivPair a b k =
      if 1 ≤ k then
        if hkn : k ≤ n then
          (b ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair a b (k + 1)).1 +
              (cfOneDivPair a b (k + 1)).2,
            a ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair a b (k + 1)).1)
        else (1, 0)
      else
        (b 0 * (cfOneDivPair a b 1).1 + (cfOneDivPair a b 1).2, (cfOneDivPair a b 1).1) := by
  rw [cfOneDivPair]

/-- Initialization `(p_{n+1}, q_{n+1}) = (1, 0)` of `Papers.arxiv_2601_10667.cfOneDivPair`. -/
@[simp, grind =] theorem cfOneDivPair_succ {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfOneDivPair a b (n + 1) = (1, 0) := by
  rw [cfOneDivPair_def]; split_ifs <;> first | rfl | omega

/-- Out-of-bounds value of `Papers.arxiv_2601_10667.cfOneDivPair` for `n < k`. -/
theorem cfOneDivPair_of_gt {n : ℕ} (a b : Fin (n + 1) → 𝕜) {k : ℕ} (hk : n < k) :
    cfOneDivPair a b k = (1, 0) := by
  rw [cfOneDivPair_def]; split_ifs <;> first | rfl | omega

/-- Backward recurrence step of `Papers.arxiv_2601_10667.cfOneDivPair` for `1 ≤ k ≤ n`. -/
theorem cfOneDivPair_of_one_le {n : ℕ} (a b : Fin (n + 1) → 𝕜) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    cfOneDivPair a b k =
      (b ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair a b (k + 1)).1 +
          (cfOneDivPair a b (k + 1)).2,
        a ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair a b (k + 1)).1) := by
  rw [cfOneDivPair_def]; split_ifs; rfl

/-- Final pair `(p_0, q_0) = (b_0 p_1 + q_1, p_1)` of `Papers.arxiv_2601_10667.cfOneDivPair`. -/
theorem cfOneDivPair_zero {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfOneDivPair a b 0 =
      (b 0 * (cfOneDivPair a b 1).1 + (cfOneDivPair a b 1).2, (cfOneDivPair a b 1).1) := by
  rw [cfOneDivPair_def]; simp

/-- Single-division generic continued fraction evaluator `p_0 / q_0`. -/
def cfOneDivEval {n : ℕ} (a b : Fin (n + 1) → 𝕜) : 𝕜 :=
  (cfOneDivPair a b 0).1 / (cfOneDivPair a b 0).2

/-- Definitional unfolding of `Papers.arxiv_2601_10667.cfOneDivEval`. -/
theorem cfOneDivEval_def {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfOneDivEval a b = (cfOneDivPair a b 0).1 / (cfOneDivPair a b 0).2 := by
  rw [cfOneDivEval]

/-- Single-term evaluation of `Papers.arxiv_2601_10667.cfOneDivEval`. -/
@[simp, grind =] theorem cfOneDivEval_fin_one (a b : Fin 1 → 𝕜) :
    cfOneDivEval a b = b 0 := by
  rw [cfOneDivEval_def, cfOneDivPair_zero, cfOneDivPair_succ]; simp

private lemma cfOneDivPair_fst_step {n : ℕ} (a b : Fin (n + 1) → 𝕜) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hp_next : (cfOneDivPair a b (k + 1)).1 ≠ 0)
    (hratio_next :
      (cfOneDivPair a b (k + 1)).2 / (cfOneDivPair a b (k + 1)).1 = cfTailSeq a b (k + 1)) :
    (cfOneDivPair a b k).1 =
        (b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1)) * (cfOneDivPair a b (k + 1)).1 ∧
      (b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0 →
        (cfOneDivPair a b k).2 / (cfOneDivPair a b k).1 = cfTailSeq a b k) := by
  have hpair := cfOneDivPair_of_one_le a b hk1 hkn
  have hq_next : (cfOneDivPair a b (k + 1)).2 =
      cfTailSeq a b (k + 1) * (cfOneDivPair a b (k + 1)).1 :=
    (div_eq_iff hp_next).mp hratio_next
  have hpk_mul : (cfOneDivPair a b k).1 =
      (b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1)) * (cfOneDivPair a b (k + 1)).1 := by
    rw [hpair, hq_next]
    ring
  refine ⟨hpk_mul, fun _ ↦ ?_⟩
  rw [hpk_mul, hpair, cfTailSeq_of_lt a b hk1 (Nat.lt_succ_of_le hkn)]
  exact mul_div_mul_right _ _ hp_next

private lemma cfOneDiv_to_cfTail_aux {n : ℕ} (a b : Fin (n + 1) → 𝕜)
    (hp : ∀ k : ℕ, 1 ≤ k → k ≤ n → (cfOneDivPair a b k).1 ≠ 0) :
    ∀ d : ℕ, ∀ k : ℕ, k + d = n + 1 → 1 ≤ k → k ≤ n + 1 →
      (cfOneDivPair a b k).1 ≠ 0 ∧
      (cfOneDivPair a b k).2 / (cfOneDivPair a b k).1 = cfTailSeq a b k ∧
      (∀ hkn : k ≤ n, b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0) := by
  intro d
  induction d with
  | zero =>
    intro k hk _ _
    have hk_eq : k = n + 1 := by omega
    subst hk_eq
    refine ⟨by simp, by simp, fun h ↦ by omega⟩
  | succ d ih =>
    intro k hk hk1 hkn1
    have hkn : k ≤ n := by omega
    obtain ⟨hp_next, hratio_next, _⟩ := ih (k + 1) (by omega) (by omega) (by omega)
    obtain ⟨hpk_mul, hratio_fn⟩ := cfOneDivPair_fst_step a b hk1 hkn hp_next hratio_next
    have hpk_ne : (cfOneDivPair a b k).1 ≠ 0 := hp k hk1 hkn
    have hden_k : b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0 := by
      intro h0
      apply hpk_ne
      rw [hpk_mul, h0, zero_mul]
    exact ⟨hpk_ne, hratio_fn hden_k, fun _ ↦ hden_k⟩

private lemma cfTail_to_cfOneDiv_aux {n : ℕ} (a b : Fin (n + 1) → 𝕜)
    (hden : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0) :
    ∀ d : ℕ, ∀ k : ℕ, k + d = n + 1 → 1 ≤ k → k ≤ n + 1 →
      (cfOneDivPair a b k).1 ≠ 0 ∧
      (cfOneDivPair a b k).2 / (cfOneDivPair a b k).1 = cfTailSeq a b k := by
  intro d
  induction d with
  | zero =>
    intro k hk _ _
    have hk_eq : k = n + 1 := by omega
    subst hk_eq
    exact ⟨by simp, by simp⟩
  | succ d ih =>
    intro k hk hk1 hkn1
    have hkn : k ≤ n := by omega
    obtain ⟨hp_next, hratio_next⟩ := ih (k + 1) (by omega) (by omega) (by omega)
    obtain ⟨hpk_mul, hratio_fn⟩ := cfOneDivPair_fst_step a b hk1 hkn hp_next hratio_next
    have hpk_ne : (cfOneDivPair a b k).1 ≠ 0 := by
      rw [hpk_mul]
      exact mul_ne_zero (hden k hk1 hkn) hp_next
    exact ⟨hpk_ne, hratio_fn (hden k hk1 hkn)⟩

/-- Exact nonvanishing equivalence between the single-division denominators `p_k` and the
tail-ordered denominators `b_k + u_{k+1}`. -/
theorem cfOneDiv_ne_zero_iff_cfTail_ne_zero {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → (cfOneDivPair a b k).1 ≠ 0) ↔
      (∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
        b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0) := by
  constructor
  · intro hp k hk1 hkn
    exact (cfOneDiv_to_cfTail_aux a b hp (n + 1 - k) k (by omega) hk1 (by omega)).2.2 hkn
  · intro hden k hk1 hkn
    exact (cfTail_to_cfOneDiv_aux a b hden (n + 1 - k) k (by omega) hk1 (by omega)).1

/-- Nonvanishing of `(cfOneDivPair a b k).1` for all `1 ≤ k ≤ n + 1` when all tail-ordered
denominators `b_k + u_{k+1}` are nonzero. -/
theorem cfOneDivPair_fst_ne_zero {n : ℕ} (a b : Fin (n + 1) → 𝕜)
    (hden : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn1 : k ≤ n + 1) :
    (cfOneDivPair a b k).1 ≠ 0 :=
  (cfTail_to_cfOneDiv_aux a b hden (n + 1 - k) k (by omega) hk1 hkn1).1

/-- Exact ratio identity `q_k / p_k = u_k` for `1 ≤ k ≤ n + 1` when all tail-ordered
denominators `b_k + u_{k+1}` are nonzero. -/
theorem cfOneDivPair_ratio_eq_cfTailSeq {n : ℕ} (a b : Fin (n + 1) → 𝕜)
    (hden : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn1 : k ≤ n + 1) :
    (cfOneDivPair a b k).2 / (cfOneDivPair a b k).1 = cfTailSeq a b k :=
  (cfTail_to_cfOneDiv_aux a b hden (n + 1 - k) k (by omega) hk1 hkn1).2

/-- Scaling identity `p_k = (b_k + u_{k+1}) * p_{k+1}` for `1 ≤ k ≤ n` when all tail-ordered
denominators are nonzero. -/
theorem cfOneDivPair_fst_eq_mul {n : ℕ} (a b : Fin (n + 1) → 𝕜)
    (hden : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (cfOneDivPair a b k).1 =
      (b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1)) * (cfOneDivPair a b (k + 1)).1 := by
  have hp1 : (cfOneDivPair a b (k + 1)).1 ≠ 0 :=
    cfOneDivPair_fst_ne_zero a b hden (by omega) (by omega)
  have hratio : (cfOneDivPair a b (k + 1)).2 / (cfOneDivPair a b (k + 1)).1 =
      cfTailSeq a b (k + 1) :=
    cfOneDivPair_ratio_eq_cfTailSeq a b hden (by omega) (by omega)
  have hq : (cfOneDivPair a b (k + 1)).2 =
      cfTailSeq a b (k + 1) * (cfOneDivPair a b (k + 1)).1 :=
    (div_eq_iff hp1).mp hratio
  rw [cfOneDivPair_of_one_le a b hk1 hkn, hq]
  ring

/-- Nonvanishing of the single-division denominator `q_0 = p_1` when all tail-ordered
denominators are nonzero. -/
theorem cfOneDivPair_zero_snd_ne_zero {n : ℕ} (a b : Fin (n + 1) → 𝕜)
    (hden : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0) :
    (cfOneDivPair a b 0).2 ≠ 0 := by
  rw [cfOneDivPair_zero]
  exact cfOneDivPair_fst_ne_zero a b hden (by omega) (by omega)

/-- Exact arithmetic equivalence of the single-division and tail-ordered continued fraction
evaluators when all tail-ordered denominators `b_k + u_{k+1}` (`1 ≤ k ≤ n`) are nonzero. -/
theorem cfOneDivEval_eq_cfTailEval {n : ℕ} (a b : Fin (n + 1) → 𝕜)
    (hden : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0) :
    cfOneDivEval a b = cfTailEval a b := by
  have hp1 : (cfOneDivPair a b 1).1 ≠ 0 :=
    cfOneDivPair_fst_ne_zero a b hden (by omega) (by omega)
  have hratio1 : (cfOneDivPair a b 1).2 / (cfOneDivPair a b 1).1 = cfTailSeq a b 1 :=
    cfOneDivPair_ratio_eq_cfTailSeq a b hden (by omega) (by omega)
  rw [cfOneDivEval_def, cfOneDivPair_zero, cfTailEval_def, add_div,
    mul_div_cancel_right₀ _ hp1, hratio1]

end GenericCF

section Embedding

section DenVec

variable {𝕜 : Type*}

/-- Denominator vector embedding Thiele continued fraction weights `w` into the generic
continued fraction format (`b k = w k`). -/
def tcfDenVec {n : ℕ} (w : Fin (n + 1) → 𝕜) : Fin (n + 1) → 𝕜 :=
  w

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfDenVec`. -/
theorem tcfDenVec_def {n : ℕ} (w : Fin (n + 1) → 𝕜) : tcfDenVec w = w := by
  rw [tcfDenVec]

/-- Pointwise evaluation of `Papers.arxiv_2601_10667.tcfDenVec`. -/
@[simp, grind =] theorem tcfDenVec_apply {n : ℕ} (w : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) :
    tcfDenVec w k = w k := by
  rw [tcfDenVec]

end DenVec

variable {𝕜 : Type*} [Field 𝕜]

/-- Numerator vector embedding a Thiele continued fraction with nodes `z` evaluated at `ζ`
into the generic continued fraction format (`a 0 = 0`, `a (k + 1) = ζ - z k`). -/
def tcfNumVec {n : ℕ} (z : Fin (n + 1) → 𝕜) (ζ : 𝕜) (k : Fin (n + 1)) : 𝕜 :=
  if k.1 = 0 then 0 else ζ - z ⟨k.1 - 1, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfNumVec`. -/
theorem tcfNumVec_def {n : ℕ} (z : Fin (n + 1) → 𝕜) (ζ : 𝕜) (k : Fin (n + 1)) :
    tcfNumVec z ζ k = if k.1 = 0 then 0 else ζ - z ⟨k.1 - 1, by omega⟩ := by
  rw [tcfNumVec]

/-- Value of `Papers.arxiv_2601_10667.tcfNumVec` at index `0`. -/
@[simp, grind =] theorem tcfNumVec_zero {n : ℕ} (z : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    tcfNumVec z ζ 0 = 0 := by rw [tcfNumVec_def]; simp

/-- Value of `Papers.arxiv_2601_10667.tcfNumVec` at successor index `k.succ`. -/
@[simp, grind =] theorem tcfNumVec_succ {n : ℕ} (z : Fin (n + 2) → 𝕜) (ζ : 𝕜)
    (k : Fin (n + 1)) : tcfNumVec z ζ k.succ = ζ - z k.castSucc := by
  rw [tcfNumVec_def]; simp [Fin.castSucc]; rfl

/-- Value of `Papers.arxiv_2601_10667.tcfNumVec` at a positive index `1 ≤ k ≤ n`. -/
theorem tcfNumVec_of_pos {n : ℕ} (z : Fin (n + 1) → 𝕜) (ζ : 𝕜) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    tcfNumVec z ζ ⟨k, Nat.lt_succ_of_le hkn⟩ = ζ - z ⟨k - 1, by omega⟩ := by
  rw [tcfNumVec_def]; simp [Nat.ne_of_gt hk1]

/-- Tail-index correspondence between `Papers.arxiv_2601_10667.cfTailSeq` under the TCF
embedding and `Papers.arxiv_2601_10667.tcfTailEval`. -/
theorem cfTailSeq_add_eq_tcfTailEval {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    ∀ d : ℕ, ∀ k : ℕ, ∀ hkn : k ≤ n, k + d = n →
      tcfDenVec w ⟨k, Nat.lt_succ_of_le hkn⟩ +
          cfTailSeq (tcfNumVec z ζ) (tcfDenVec w) (k + 1) =
        tcfTailEval z w ζ k := by
  intro d
  induction d with
  | zero =>
    intro k hkn hk
    have hk_eq : k = n := by omega
    subst hk_eq
    rw [tcfDenVec_apply, cfTailSeq_succ, add_zero, tcfTailEval_last]
  | succ d ih =>
    intro k hkn hk
    have hkn_lt : k < n := by omega
    have ih_next := ih (k + 1) hkn_lt (by omega)
    rw [tcfTailEval_of_lt z w ζ hkn_lt,
      cfTailSeq_of_lt _ _ (by omega) (Nat.lt_succ_of_le hkn_lt)]
    rw [tcfDenVec_apply, tcfNumVec_of_pos z ζ (by omega) hkn_lt]
    have hfin : (⟨k + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨k, Nat.lt_succ_of_lt hkn_lt⟩ :=
      Fin.ext (Nat.add_sub_cancel k 1)
    rw [hfin, ih_next]

/-- Exact unconditional identity between the tail-ordered generic continued fraction evaluator
under the TCF embedding and `Papers.arxiv_2601_10667.tcfEval` for all `n : ℕ`. -/
theorem cfTailEval_tcfNumVec {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    cfTailEval (tcfNumVec z ζ) w = tcfEval z w ζ := by
  rw [cfTailEval_def, tcfEval_def]
  exact cfTailSeq_add_eq_tcfTailEval z w ζ n 0 (Nat.zero_le n) (Nat.zero_add n)

/-- Exact equivalence between the single-division generic continued fraction evaluator under the
TCF embedding and `Papers.arxiv_2601_10667.tcfEval` when all TCF tail denominators at
`1 ≤ j ≤ n` are nonzero. -/
theorem cfOneDivEval_tcfNumVec {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    cfOneDivEval (tcfNumVec z ζ) w = tcfEval z w ζ := by
  have hcf : ∀ j : ℕ, 1 ≤ j → ∀ hjn : j ≤ n,
      w ⟨j, Nat.lt_succ_of_le hjn⟩ + cfTailSeq (tcfNumVec z ζ) w (j + 1) ≠ 0 := by
    intro j hj1 hjn
    have htail := cfTailSeq_add_eq_tcfTailEval z w ζ (n - j) j hjn (Nat.add_sub_of_le hjn)
    rw [tcfDenVec_def] at htail
    rw [htail]
    exact hden j hj1 hjn
  rw [cfOneDivEval_eq_cfTailEval (tcfNumVec z ζ) w hcf, cfTailEval_tcfNumVec]

end Embedding

section Interpolation

variable {𝕜 : Type*} [Field 𝕜]

private lemma sub_node_ne_zero_of_lt {n : ℕ} {z : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) {k : Fin (n + 1)} {m : ℕ} (hm : m < k.1)
    (hm_lt : m < n + 1 := Nat.lt_trans hm k.isLt) :
    z k - z ⟨m, hm_lt⟩ ≠ 0 :=
  sub_ne_zero.mpr fun heq ↦ by
    have hfin : k.1 = m := Fin.ext_iff.mp (hz heq)
    omega

private lemma tcfTailEval_self_eq {n : ℕ} (z w : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) :
    tcfTailEval z w (z k) k.1 = w k := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk_lt | hk_eq
  · rw [tcfTailEval_of_lt z w (z k) hk_lt]
    have hfin : (⟨k.1, Nat.lt_succ_of_lt hk_lt⟩ : Fin (n + 1)) = k := Fin.ext rfl
    rw [hfin, sub_self, zero_div, add_zero]
  · have hfin : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext hk_eq.symm
    rw [hk_eq, tcfTailEval_last, hfin]

private lemma tcfInnerSeq_ne_zero_of_pos {n : ℕ} (z f : Fin (n + 1) → 𝕜)
    (hz : Function.Injective z)
    (hdiv : ∀ (k : Fin (n + 1)) (i : Fin k),
      -tcfCoeffsFromValues z f ⟨i.1, Nat.lt_trans i.isLt k.isLt⟩ + tcfInnerSeq z f k i.1 ≠ 0)
    (k : Fin (n + 1)) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k.1) :
    tcfInnerSeq z f k j ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj1)
  have hm_lt : m < k.1 := by omega
  rw [hm, tcfInnerSeq_succ_of_lt z f k hm_lt]
  exact div_ne_zero (sub_node_ne_zero_of_lt hz hm_lt) (hdiv k ⟨m, hm_lt⟩)

private lemma tcfTailEval_eq_tcfInnerSeq_aux {n : ℕ} (z f : Fin (n + 1) → 𝕜)
    (hz : Function.Injective z)
    (hdiv : ∀ (k : Fin (n + 1)) (i : Fin k),
      -tcfCoeffsFromValues z f ⟨i.1, Nat.lt_trans i.isLt k.isLt⟩ + tcfInnerSeq z f k i.1 ≠ 0)
    (k : Fin (n + 1)) :
    ∀ d : ℕ, ∀ j : ℕ, j ≤ k.1 → j + d = k.1 →
      tcfTailEval z (tcfCoeffsFromValues z f) (z k) j = tcfInnerSeq z f k j := by
  let w := tcfCoeffsFromValues z f
  have hk_isLt : k.1 < n + 1 := k.isLt
  intro d
  induction d with
  | zero =>
    intro j _ hj
    have hj_eq : j = k.1 := by omega
    subst hj_eq
    rw [tcfTailEval_self_eq z w k]
    exact tcfCoeffsFromValues_def z f k
  | succ d ih =>
    intro j hjk hj
    have hjk_lt : j < k.1 := by omega
    have ih_next := ih (j + 1) hjk_lt (by omega)
    have hsucc_eq := tcfInnerSeq_succ_of_lt z f k hjk_lt
    have hz_ne : z k - z ⟨j, Nat.lt_trans hjk_lt hk_isLt⟩ ≠ 0 :=
      sub_node_ne_zero_of_lt hz hjk_lt
    have hd_ne : -w ⟨j, Nat.lt_trans hjk_lt hk_isLt⟩ + tcfInnerSeq z f k j ≠ 0 :=
      hdiv k ⟨j, hjk_lt⟩
    have hjn : j < n := Nat.lt_of_lt_of_le hjk_lt (Nat.le_of_lt_succ hk_isLt)
    rw [tcfTailEval_of_lt z w (z k) hjn, ih_next, hsucc_eq]
    field_simp [hz_ne, hd_ne]
    ring

/-- Exact interpolation theorem for iterative Thiele continued fraction weights: if the nodes `z`
are injective, every internal construction divisor `-w_i + t_i` is nonzero, and every upper tail
denominator `tcfTailEval z w (z k) j` (`k < j ≤ n`) is nonzero, then evaluating the TCF at `z k`
recovers `f k`. -/
theorem tcfEval_tcfCoeffsFromValues_eq {n : ℕ} (z f : Fin (n + 1) → 𝕜)
    (hz : Function.Injective z)
    (hdiv : ∀ (k : Fin (n + 1)) (i : Fin k),
      -tcfCoeffsFromValues z f ⟨i.1, Nat.lt_trans i.isLt k.isLt⟩ + tcfInnerSeq z f k i.1 ≠ 0)
    (k : Fin (n + 1))
    (htail : ∀ j : ℕ, (k : ℕ) < j → j ≤ n →
      tcfTailEval z (tcfCoeffsFromValues z f) (z k) j ≠ 0) :
    tcfEval z (tcfCoeffsFromValues z f) (z k) = f k := by
  let w := tcfCoeffsFromValues z f
  have hk_isLt : k.1 < n + 1 := k.isLt
  have hk_le : k.1 ≤ n := Nat.le_of_lt_succ hk_isLt
  have hT : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w (z k) j ≠ 0 := by
    intro j hj1 hjn
    rcases le_or_gt j k.1 with hj_le | hj_gt
    · rw [tcfTailEval_eq_tcfInnerSeq_aux z f hz hdiv k (k.1 - j) j hj_le
        (Nat.add_sub_of_le hj_le)]
      exact tcfInnerSeq_ne_zero_of_pos z f hz hdiv k hj1 hj_le
    · exact htail j hj_gt hjn
  rw [← cfOneDivEval_tcfNumVec z w (z k) hT]
  have hcf_den : ∀ j : ℕ, 1 ≤ j → ∀ hjn : j ≤ n,
      w ⟨j, Nat.lt_succ_of_le hjn⟩ + cfTailSeq (tcfNumVec z (z k)) w (j + 1) ≠ 0 := by
    intro j hj1 hjn
    have htail_eq := cfTailSeq_add_eq_tcfTailEval z w (z k) (n - j) j hjn (Nat.add_sub_of_le hjn)
    rw [tcfDenVec_def] at htail_eq
    rw [htail_eq]
    exact hT j hj1 hjn
  have hp_ne : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
      (cfOneDivPair (tcfNumVec z (z k)) w j).1 ≠ 0 :=
    fun j hj1 hjn1 ↦ cfOneDivPair_fst_ne_zero (tcfNumVec z (z k)) w hcf_den hj1 hjn1
  have hq_k1 : (cfOneDivPair (tcfNumVec z (z k)) w (k.1 + 1)).2 = 0 := by
    rcases Nat.lt_or_eq_of_le hk_le with hk_lt | hk_eq
    · have hpair := cfOneDivPair_of_one_le (tcfNumVec z (z k)) w (k := k.1 + 1) (by omega) hk_lt
      rw [hpair, tcfNumVec_of_pos z (z k) (by omega) hk_lt]
      have hfin : (⟨k.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by simp)
      rw [hfin, sub_self, zero_mul]
    · rw [hk_eq, cfOneDivPair_succ]
  have hback : ∀ d : ℕ, ∀ m : ℕ, ∀ hmk : m ≤ k.1, m + d = k.1 →
      w ⟨m, Nat.lt_of_le_of_lt hmk hk_isLt⟩ +
          (cfOneDivPair (tcfNumVec z (z k)) w (m + 1)).2 /
            (cfOneDivPair (tcfNumVec z (z k)) w (m + 1)).1 =
        tcfInnerSeq z f k m := by
    intro d
    induction d with
    | zero =>
      intro m hmk hm
      have hm_eq : m = k.1 := by omega
      subst hm_eq
      have hfin : (⟨k.1, hk_isLt⟩ : Fin (n + 1)) = k := Fin.ext rfl
      rw [hfin, hq_k1, zero_div, add_zero]
      exact tcfCoeffsFromValues_def z f k
    | succ d ih =>
      intro m hmk hm
      have hmk_lt : m < k.1 := by omega
      have ih_next := ih (m + 1) hmk_lt (by omega)
      have hm1_le : m + 1 ≤ n := by omega
      have hpair :=
        cfOneDivPair_of_one_le (tcfNumVec z (z k)) w (k := m + 1) (by omega) hm1_le
      have hp2 : (cfOneDivPair (tcfNumVec z (z k)) w (m + 2)).1 ≠ 0 :=
        hp_ne (m + 2) (by omega) (by omega)
      have ha : tcfNumVec z (z k) ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ =
          z k - z ⟨m, Nat.lt_trans hmk_lt hk_isLt⟩ := by
        rw [tcfNumVec_of_pos z (z k) (by omega) hm1_le]
        simp
      have hz_ne : z k - z ⟨m, Nat.lt_trans hmk_lt hk_isLt⟩ ≠ 0 :=
        sub_node_ne_zero_of_lt hz hmk_lt
      have hd_ne : -w ⟨m, Nat.lt_trans hmk_lt hk_isLt⟩ + tcfInnerSeq z f k m ≠ 0 :=
        hdiv k ⟨m, hmk_lt⟩
      have hratio_step :
          (cfOneDivPair (tcfNumVec z (z k)) w (m + 1)).2 /
            (cfOneDivPair (tcfNumVec z (z k)) w (m + 1)).1 =
          (z k - z ⟨m, Nat.lt_trans hmk_lt hk_isLt⟩) / tcfInnerSeq z f k (m + 1) := by
        rw [hpair, ha, ← ih_next]
        have hden_ne : w ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ +
            (cfOneDivPair (tcfNumVec z (z k)) w (m + 2)).2 /
              (cfOneDivPair (tcfNumVec z (z k)) w (m + 2)).1 ≠ 0 := by
          rw [ih_next, tcfInnerSeq_succ_of_lt z f k hmk_lt]
          exact div_ne_zero hz_ne hd_ne
        field_simp [hp2, hden_ne]
      rw [hratio_step, tcfInnerSeq_succ_of_lt z f k hmk_lt]
      field_simp [hz_ne, hd_ne]
      ring
  have h0 := hback k.1 0 (Nat.zero_le k.1) (Nat.zero_add k.1)
  have hp1 : (cfOneDivPair (tcfNumVec z (z k)) w 1).1 ≠ 0 := hp_ne 1 (by omega) (by omega)
  rw [cfOneDivEval_def, cfOneDivPair_zero, add_div, mul_div_cancel_right₀ _ hp1]
  simpa using h0.trans (tcfInnerSeq_zero z f k)

end Interpolation

section GenericCFDisplayErratum

variable {𝕜 : Type*} [Field 𝕜]

/-- Tail recurrence for the alternative continued fraction expression whose last two numerators
(`2 ≤ n`) use `a (n - 2)` at `k + 1 = n` and `a (n - 1)` at `k = n` instead of `a (n - 1)` and
`a n`. -/
def cfGenericBuggyTail {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) : 𝕜 :=
  if 1 ≤ k then
    if hkn : k < n then
      (if k + 1 = n ∧ 2 ≤ n then a ⟨n - 2, by omega⟩
        else a ⟨k, Nat.lt_succ_of_lt hkn⟩) /
          (b ⟨k, Nat.lt_succ_of_lt hkn⟩ + cfGenericBuggyTail a b (k + 1))
    else if k = n then
      (if 2 ≤ n then a ⟨n - 1, by omega⟩ else a ⟨n, Nat.lt_succ_self n⟩) /
        b ⟨n, Nat.lt_succ_self n⟩
    else 0
  else 0
termination_by n + 1 - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.cfGenericBuggyTail`. -/
theorem cfGenericBuggyTail_def {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) :
    cfGenericBuggyTail a b k =
      if 1 ≤ k then
        if hkn : k < n then
          (if k + 1 = n ∧ 2 ≤ n then a ⟨n - 2, by omega⟩
            else a ⟨k, Nat.lt_succ_of_lt hkn⟩) /
              (b ⟨k, Nat.lt_succ_of_lt hkn⟩ + cfGenericBuggyTail a b (k + 1))
        else if k = n then
          (if 2 ≤ n then a ⟨n - 1, by omega⟩ else a ⟨n, Nat.lt_succ_self n⟩) /
            b ⟨n, Nat.lt_succ_self n⟩
        else 0
      else 0 := by
  rw [cfGenericBuggyTail]

/-- `cfGenericBuggyTail` vanishes at index `0`. -/
@[simp, grind =] theorem cfGenericBuggyTail_zero {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfGenericBuggyTail a b 0 = 0 := by rw [cfGenericBuggyTail_def]; simp

/-- Terminal value of `Papers.arxiv_2601_10667.cfGenericBuggyTail` at index `n` (`n ≥ 1`). -/
theorem cfGenericBuggyTail_last {n : ℕ} (hn : 1 ≤ n) (a b : Fin (n + 1) → 𝕜) :
    cfGenericBuggyTail a b n =
      (if 2 ≤ n then a ⟨n - 1, by omega⟩ else a ⟨n, Nat.lt_succ_self n⟩) /
        b ⟨n, Nat.lt_succ_self n⟩ := by
  rw [cfGenericBuggyTail_def]; simp [hn]

/-- Out-of-bounds vanishing of `Papers.arxiv_2601_10667.cfGenericBuggyTail` for `n < k`. -/
theorem cfGenericBuggyTail_of_gt {n : ℕ} (a b : Fin (n + 1) → 𝕜) {k : ℕ} (hk : n < k) :
    cfGenericBuggyTail a b k = 0 := by
  rw [cfGenericBuggyTail_def]; split_ifs <;> first | rfl | omega

/-- Continued fraction expression `b_0 + a_1 / (b_1 + ... + a_{n-2} / (b_{n-1} + a_{n-1} /
b_n))` with the shifted last two numerators `a_{n-2}` and `a_{n-1}` (for `2 ≤ n`). -/
def cfGenericLiteralBuggy {n : ℕ} (a b : Fin (n + 1) → 𝕜) : 𝕜 := b 0 + cfGenericBuggyTail a b 1

/-- Definitional unfolding of `Papers.arxiv_2601_10667.cfGenericLiteralBuggy`. -/
theorem cfGenericLiteralBuggy_def {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfGenericLiteralBuggy a b = b 0 + cfGenericBuggyTail a b 1 := by
  rw [cfGenericLiteralBuggy]

/-- Single-term evaluation of `Papers.arxiv_2601_10667.cfGenericLiteralBuggy`. -/
@[simp, grind =] theorem cfGenericLiteralBuggy_fin_one (a b : Fin 1 → 𝕜) :
    cfGenericLiteralBuggy a b = b 0 := by
  rw [cfGenericLiteralBuggy_def, cfGenericBuggyTail_def]; simp

/-- Counterexample showing that using `a_{n-2}/(b_{n-1} + a_{n-1}/b_n)` disagrees with
tail-ordered evaluation: for `n = 4`, `a = ![0, 1, 2, 3, 4]`, and `b = ![0, 1, 1, 1, 1]` over `ℚ`,
every denominator in both evaluators is nonzero, yet
`cfGenericLiteralBuggy a b = 3 / 7 ≠ 4 / 9 = cfTailEval a b`. -/
theorem cfGeneric_literal_erratum_counterexample :
    let a : Fin 5 → ℚ := ![0, 1, 2, 3, 4]
    let b : Fin 5 → ℚ := ![0, 1, 1, 1, 1]
    (b 4 ≠ 0 ∧ b 3 + cfGenericBuggyTail a b 4 ≠ 0 ∧
      b 2 + cfGenericBuggyTail a b 3 ≠ 0 ∧ b 1 + cfGenericBuggyTail a b 2 ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ 4,
        b ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq a b (k + 1) ≠ 0) ∧
      cfGenericLiteralBuggy a b = 3 / 7 ∧ cfTailEval a b = 4 / 9 ∧
      cfGenericLiteralBuggy a b ≠ cfTailEval a b := by
  intro a b
  have hb4 : cfGenericBuggyTail a b 4 = 3 := by rw [cfGenericBuggyTail_def]; norm_num [a, b]
  have hb3 : cfGenericBuggyTail a b 3 = 1 / 2 := by
    rw [cfGenericBuggyTail_def]; norm_num [hb4, a, b]
  have hb2 : cfGenericBuggyTail a b 2 = 4 / 3 := by
    rw [cfGenericBuggyTail_def]; norm_num [hb3, a, b]
  have hb1 : cfGenericBuggyTail a b 1 = 3 / 7 := by
    rw [cfGenericBuggyTail_def]; norm_num [hb2, a, b]
  have ht5 : cfTailSeq a b 5 = 0 := cfTailSeq_succ a b
  have ht4 : cfTailSeq a b 4 = 4 := by
    rw [cfTailSeq_of_lt a b (by omega) (by omega), ht5]; norm_num [a, b]
  have ht3 : cfTailSeq a b 3 = 3 / 5 := by
    rw [cfTailSeq_of_lt a b (by omega) (by omega), ht4]; norm_num [a, b]
  have ht2 : cfTailSeq a b 2 = 5 / 4 := by
    rw [cfTailSeq_of_lt a b (by omega) (by omega), ht3]; norm_num [a, b]
  have ht1 : cfTailSeq a b 1 = 4 / 9 := by
    rw [cfTailSeq_of_lt a b (by omega) (by omega), ht2]; norm_num [a, b]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [hb4, hb3, hb2, a, b]
  · intro k hk1 hkn
    interval_cases k <;> norm_num [ht2, ht3, ht4, ht5, b]
  · rw [cfGenericLiteralBuggy_def, hb1]; norm_num [b]
  · rw [cfTailEval_def, ht1]; norm_num [b]
  · rw [cfGenericLiteralBuggy_def, cfTailEval_def, hb1, ht1]; norm_num [b]

/-- Tail recurrence for the repaired generic continued fraction expression with `a_{n-1}` at the
penultimate numerator. -/
def cfGenericTail {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) : 𝕜 :=
  if 1 ≤ k then
    if hkn : k < n then
      a ⟨k, Nat.lt_succ_of_lt hkn⟩ / (b ⟨k, Nat.lt_succ_of_lt hkn⟩ + cfGenericTail a b (k + 1))
    else if k = n then
      a ⟨n, Nat.lt_succ_self n⟩ / b ⟨n, Nat.lt_succ_self n⟩
    else 0
  else 0
termination_by n + 1 - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.cfGenericTail`. -/
theorem cfGenericTail_def {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) :
    cfGenericTail a b k =
      if 1 ≤ k then
        if hkn : k < n then
          a ⟨k, Nat.lt_succ_of_lt hkn⟩ /
            (b ⟨k, Nat.lt_succ_of_lt hkn⟩ + cfGenericTail a b (k + 1))
        else if k = n then
          a ⟨n, Nat.lt_succ_self n⟩ / b ⟨n, Nat.lt_succ_self n⟩
        else 0
      else 0 := by rw [cfGenericTail]

/-- `cfGenericTail` vanishes at index `0`. -/
@[simp, grind =] theorem cfGenericTail_zero {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfGenericTail a b 0 = 0 := by rw [cfGenericTail_def]; simp

/-- Terminal value of `Papers.arxiv_2601_10667.cfGenericTail` at index `n` (`n ≥ 1`). -/
theorem cfGenericTail_last {n : ℕ} (hn : 1 ≤ n) (a b : Fin (n + 1) → 𝕜) :
    cfGenericTail a b n = a ⟨n, Nat.lt_succ_self n⟩ / b ⟨n, Nat.lt_succ_self n⟩ := by
  rw [cfGenericTail_def]; simp [hn]

/-- Out-of-bounds vanishing of `Papers.arxiv_2601_10667.cfGenericTail` for `n < k`. -/
theorem cfGenericTail_of_gt {n : ℕ} (a b : Fin (n + 1) → 𝕜) {k : ℕ} (hk : n < k) :
    cfGenericTail a b k = 0 := by
  rw [cfGenericTail_def]; split_ifs <;> first | rfl | omega

/-- Repaired generic continued fraction evaluator `b_0 + a_1 / (b_1 + ... + a_{n-1} / (b_{n-1} +
a_n / b_n))`. -/
def cfGenericEval {n : ℕ} (a b : Fin (n + 1) → 𝕜) : 𝕜 := b 0 + cfGenericTail a b 1

/-- Definitional unfolding of `Papers.arxiv_2601_10667.cfGenericEval`. -/
theorem cfGenericEval_def {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfGenericEval a b = b 0 + cfGenericTail a b 1 := by
  rw [cfGenericEval]

/-- Single-term evaluation of `Papers.arxiv_2601_10667.cfGenericEval`. -/
@[simp, grind =] theorem cfGenericEval_fin_one (a b : Fin 1 → 𝕜) :
    cfGenericEval a b = b 0 := by rw [cfGenericEval_def, cfGenericTail_def]; simp

/-- Two-term expansion of `Papers.arxiv_2601_10667.cfGenericEval`. -/
theorem cfGenericEval_fin_two (a b : Fin 2 → 𝕜) :
    cfGenericEval a b = b 0 + a 1 / b 1 := by
  rw [cfGenericEval_def, cfGenericTail_last (n := 1) (by omega)]; rfl

/-- Exact tail agreement between `Papers.arxiv_2601_10667.cfGenericTail` and
`Papers.arxiv_2601_10667.cfTailSeq`. -/
theorem cfGenericTail_eq_cfTailSeq {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    ∀ d : ℕ, ∀ k : ℕ, k + d = n + 1 → cfGenericTail a b k = cfTailSeq a b k := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk_eq : k = n + 1 := by omega
    subst hk_eq
    rw [cfGenericTail_def, cfTailSeq_succ]; simp
  | succ d ih =>
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [cfGenericTail_def, cfTailSeq_zero]; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have ih_next := ih (k + 1) (by omega)
      by_cases hkn : k < n
      · rw [cfGenericTail_def, cfTailSeq_of_lt a b hk1 (Nat.lt_succ_of_lt hkn)]
        split_ifs; rw [ih_next]
      · have hke : k = n := by omega
        subst hke
        rw [cfGenericTail_def, cfTailSeq_of_lt a b hk1 (Nat.lt_succ_self k),
          cfTailSeq_succ, add_zero]
        simp [hk1]

/-- Exact equality between the repaired generic continued fraction evaluator
`Papers.arxiv_2601_10667.cfGenericEval` and the tail-ordered evaluator
`Papers.arxiv_2601_10667.cfTailEval` for all `n ≥ 1` (and `n = 0`). -/
theorem cfGenericEval_eq_cfTailEval {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    cfGenericEval a b = cfTailEval a b := by
  rw [cfGenericEval_def, cfTailEval_def, cfGenericTail_eq_cfTailSeq a b n 1 (Nat.add_comm 1 n)]

end GenericCFDisplayErratum

section Witness

/-- Non-degenerate 3-node intended-domain witness (`z = ![0, 1, 2]`, `f = ![1, 3, 2]` over `ℚ`)
verifying node injectivity, nonvanishing construction divisors and tail denominators, exact
interpolation at all 3 nodes, and agreement of `cfTailEval`, `cfOneDivEval`, and `tcfEval` at
`ζ = 3`. -/
theorem tcf_three_node_witness :
    let z : Fin 3 → ℚ := ![0, 1, 2]
    let f : Fin 3 → ℚ := ![1, 3, 2]
    let w := tcfCoeffsFromValues z f
    Function.Injective z ∧
      (∀ (k : Fin 3) (i : Fin k),
        -w ⟨i.1, Nat.lt_trans i.isLt k.isLt⟩ + tcfInnerSeq z f k i.1 ≠ 0) ∧
      (∀ (k : Fin 3) (j : ℕ), (k : ℕ) < j → j ≤ 2 → tcfTailEval z w (z k) j ≠ 0) ∧
      (∀ k : Fin 3, tcfEval z w (z k) = f k) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w 3 j ≠ 0) ∧
      cfTailEval (tcfNumVec z 3) (tcfDenVec w) = tcfEval z w 3 ∧
      cfOneDivEval (tcfNumVec z 3) (tcfDenVec w) = tcfEval z w 3 ∧
      tcfEval z w 3 = 13 / 7 := by
  intro z f w
  have hz : Function.Injective z := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [z] at hab
  have hw0 : w 0 = 1 := by
    change tcfCoeffsFromValues z f 0 = 1
    rw [tcfCoeffsFromValues_zero]; norm_num [f]
  have ht1_0 : tcfInnerSeq z f 1 0 = 3 := by rw [tcfInnerSeq_zero]; norm_num [f]
  have hw1 : w 1 = 1 / 2 := by
    change tcfCoeffsFromValues z f 1 = 1 / 2
    rw [tcfCoeffsFromValues_def]
    change tcfInnerSeq z f 1 (0 + 1) = 1 / 2
    rw [tcfInnerSeq_succ_of_lt z f 1 (by decide)]
    change (z 1 - z 0) / (-w 0 + tcfInnerSeq z f 1 0) = 1 / 2
    rw [hw0, ht1_0]; norm_num [z]
  have ht2_0 : tcfInnerSeq z f 2 0 = 2 := by rw [tcfInnerSeq_zero]; norm_num [f]
  have ht2_1 : tcfInnerSeq z f 2 1 = 2 := by
    rw [tcfInnerSeq_succ_of_lt z f 2 (by decide)]
    change (z 2 - z 0) / (-w 0 + tcfInnerSeq z f 2 0) = 2
    rw [hw0, ht2_0]; norm_num [z]
  have hw2 : w 2 = 2 / 3 := by
    change tcfCoeffsFromValues z f 2 = 2 / 3
    rw [tcfCoeffsFromValues_def]
    change tcfInnerSeq z f 2 (1 + 1) = 2 / 3
    rw [tcfInnerSeq_succ_of_lt z f 2 (by decide)]
    change (z 2 - z 1) / (-w 1 + tcfInnerSeq z f 2 1) = 2 / 3
    rw [hw1, ht2_1]; norm_num [z]
  have hdiv : ∀ (k : Fin 3) (i : Fin k),
      -w ⟨i.1, Nat.lt_trans i.isLt k.isLt⟩ + tcfInnerSeq z f k i.1 ≠ 0 := by
    intro k i
    fin_cases k <;> dsimp
    · exact absurd i.isLt (Nat.not_lt_zero _)
    · fin_cases i; norm_num [hw0, ht1_0]
    · fin_cases i
      · norm_num [hw0, ht2_0]
      · norm_num [hw1, ht2_1]
  have htail_nodes : ∀ (k : Fin 3) (j : ℕ), (k : ℕ) < j → j ≤ 2 →
      tcfTailEval z w (z k) j ≠ 0 := by
    intro k j hkj hj2
    fin_cases k <;> dsimp at hkj ⊢
    · interval_cases j
      · rw [tcfTailEval_of_lt z w (z 0) (by omega), tcfTailEval_last]; norm_num [hw1, hw2, z]
      · rw [tcfTailEval_last]; norm_num [hw2]
    · interval_cases j; rw [tcfTailEval_last]; norm_num [hw2]
    · omega
  have hinterp : ∀ k : Fin 3, tcfEval z w (z k) = f k :=
    fun k ↦ tcfEval_tcfCoeffsFromValues_eq z f hz hdiv k (htail_nodes k)
  have htail_3 : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w 3 j ≠ 0 := by
    intro j hj1 hj2
    interval_cases j
    · rw [tcfTailEval_of_lt z w 3 (by omega), tcfTailEval_last]; norm_num [hw1, hw2, z]
    · rw [tcfTailEval_last]; norm_num [hw2]
  have heval_3 : tcfEval z w 3 = 13 / 7 := by rw [tcfEval_fin_three]; norm_num [hw0, hw1, hw2, z]
  exact ⟨hz, hdiv, htail_nodes, hinterp, htail_3,
    cfTailEval_tcfNumVec z w 3, cfOneDivEval_tcfNumVec z w 3 htail_3, heval_3⟩

end Witness

section PaperLibBridges

open PaperLib
open scoped Matrix

/-- Zero-padded sequence extension `ℕ → 𝕜` of a finite tuple `v : Fin (n + 1) → 𝕜`, agreeing
with `v` on indices `i < n + 1` and vanishing for `n + 1 ≤ i`. -/
def tcfExtendSeq {𝕜 : Type*} [Zero 𝕜] {n : ℕ} (v : Fin (n + 1) → 𝕜) (i : ℕ) : 𝕜 :=
  if hi : i < n + 1 then v ⟨i, hi⟩ else 0

/-- Definitional unfolding of `Papers.arxiv_2601_10667.tcfExtendSeq`. -/
theorem tcfExtendSeq_def {𝕜 : Type*} [Zero 𝕜] {n : ℕ} (v : Fin (n + 1) → 𝕜) (i : ℕ) :
    tcfExtendSeq v i = if hi : i < n + 1 then v ⟨i, hi⟩ else 0 := by
  rw [tcfExtendSeq]

/-- Evaluation of `Papers.arxiv_2601_10667.tcfExtendSeq` at an in-bounds index `i < n + 1`. -/
@[simp, grind =]
theorem tcfExtendSeq_of_lt {𝕜 : Type*} [Zero 𝕜] {n : ℕ} (v : Fin (n + 1) → 𝕜) {i : ℕ}
    (hi : i < n + 1) : tcfExtendSeq v i = v ⟨i, hi⟩ := by
  rw [tcfExtendSeq_def]
  split_ifs
  rfl

/-- Exact agreement between `Papers.arxiv_2601_10667.tcfInnerSeq` and
`NumericalAnalysis.thieleFieldInvDiff` on zero-padded sequences for `i ≤ k.1`. -/
theorem tcfInnerSeq_eq_thieleFieldInvDiff {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (z f : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) {i : ℕ} (hik : i ≤ k.1) :
    tcfInnerSeq z f k i =
      NumericalAnalysis.thieleFieldInvDiff (tcfExtendSeq z) (tcfExtendSeq f) i k.1 := by
  induction i generalizing k with
  | zero =>
    rw [tcfInnerSeq_zero, NumericalAnalysis.thieleFieldInvDiff_zero, tcfExtendSeq_of_lt f k.isLt]
  | succ i ih =>
    have hi_lt : i < k.1 := hik
    have hi_n : i < n + 1 := Nat.lt_trans hi_lt k.isLt
    have ih_k := ih k (Nat.le_of_lt hi_lt)
    have ih_i := ih ⟨i, hi_n⟩ le_rfl
    rw [tcfInnerSeq_succ_of_lt z f k hi_lt, NumericalAnalysis.thieleFieldInvDiff_succ,
      tcfExtendSeq_of_lt z k.isLt, tcfExtendSeq_of_lt z hi_n, tcfCoeffsFromValues_def,
      ih_k, ih_i, neg_add_eq_sub]

/-- Exact agreement between `Papers.arxiv_2601_10667.tcfCoeffsFromValues` and the diagonal
`NumericalAnalysis.thieleFieldInvDiff` on zero-padded sequences. -/
theorem tcfCoeffsFromValues_eq_thieleFieldInvDiff {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (z f : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) :
    tcfCoeffsFromValues z f k =
      NumericalAnalysis.thieleFieldInvDiff (tcfExtendSeq z) (tcfExtendSeq f) k.1 k.1 := by
  rw [tcfCoeffsFromValues_def]
  exact tcfInnerSeq_eq_thieleFieldInvDiff z f k le_rfl

private def thieleSuffixProd {𝕜 : Type*} [Field 𝕜] (x a : ℕ → 𝕜) (ζ : 𝕜) (m : ℕ) :
    ℕ → Matrix (Fin 2) (Fin 2) 𝕜
  | 0 => 1
  | d + 1 =>
    NumericalAnalysis.thieleStepMatrix (a (m - d)) (x (m - d)) ζ *
      thieleSuffixProd x a ζ m d

private lemma thieleMatrixProd_mul_thieleSuffixProd {𝕜 : Type*} [Field 𝕜]
    (x a : ℕ → 𝕜) (ζ : 𝕜) (m : ℕ) :
    ∀ d : ℕ, d ≤ m + 1 →
      NumericalAnalysis.thieleMatrixProd x a ζ (m + 1 - d) * thieleSuffixProd x a ζ m d =
        NumericalAnalysis.thieleMatrixProd x a ζ (m + 1)
  | 0, _ => by simp [thieleSuffixProd]
  | d + 1, hd => by
    have hsub1 : m + 1 - (d + 1) = m - d := by omega
    have hsub2 : m - d + 1 = m + 1 - d := by omega
    rw [thieleSuffixProd, hsub1, ← Matrix.mul_assoc, ← NumericalAnalysis.thieleMatrixProd_succ,
      hsub2]
    exact thieleMatrixProd_mul_thieleSuffixProd x a ζ m d (Nat.le_of_succ_le hd)

private lemma thieleStepMatrix_mulVec_zero {𝕜 : Type*} [Field 𝕜]
    (α β ζ : 𝕜) (u : Fin 2 → 𝕜) :
    (NumericalAnalysis.thieleStepMatrix α β ζ *ᵥ u) 0 = α * u 0 + (ζ - β) * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma thieleStepMatrix_mulVec_one {𝕜 : Type*} [Field 𝕜]
    (α β ζ : 𝕜) (u : Fin 2 → 𝕜) :
    (NumericalAnalysis.thieleStepMatrix α β ζ *ᵥ u) 1 = u 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma cfOneDivPair_tcfNumVec_zero_eq_eval {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    (cfOneDivPair (tcfNumVec z ζ) w 0).1 =
        (NumericalAnalysis.thieleNumPoly (tcfExtendSeq z) (tcfExtendSeq w) n).eval ζ ∧
      (cfOneDivPair (tcfNumVec z ζ) w 0).2 =
        (NumericalAnalysis.thieleDenPoly (tcfExtendSeq z) (tcfExtendSeq w) n).eval ζ := by
  cases n with
  | zero =>
    rw [cfOneDivPair_zero, cfOneDivPair_succ, NumericalAnalysis.thieleNumPoly_zero,
      NumericalAnalysis.thieleDenPoly_zero, Polynomial.eval_C, Polynomial.eval_one,
      tcfExtendSeq_of_lt w (Nat.zero_lt_one)]
    simp
  | succ m =>
    let x := tcfExtendSeq z
    let a := tcfExtendSeq w
    let v : ℕ → Fin 2 → 𝕜 := fun d ↦ thieleSuffixProd x a ζ m d *ᵥ ![a (m + 1), 1]
    have hv0_0 : v 0 0 = a (m + 1) := by simp [v, thieleSuffixProd]
    have hv0_1 : v 0 1 = 1 := by simp [v, thieleSuffixProd]
    have hv_step0 : ∀ d : ℕ,
        v (d + 1) 0 = a (m - d) * v d 0 + (ζ - x (m - d)) * v d 1 := by
      intro d
      have hmv : v (d + 1) =
          NumericalAnalysis.thieleStepMatrix (a (m - d)) (x (m - d)) ζ *ᵥ v d := by
        simp only [v, thieleSuffixProd, ← Matrix.mulVec_mulVec]
      rw [hmv, thieleStepMatrix_mulVec_zero]
    have hv_step1 : ∀ d : ℕ, v (d + 1) 1 = v d 0 := by
      intro d
      have hmv : v (d + 1) =
          NumericalAnalysis.thieleStepMatrix (a (m - d)) (x (m - d)) ζ *ᵥ v d := by
        simp only [v, thieleSuffixProd, ← Matrix.mulVec_mulVec]
      rw [hmv, thieleStepMatrix_mulVec_one]
    have hcf_step : ∀ d : ℕ, d ≤ m →
        (cfOneDivPair (tcfNumVec z ζ) w (m + 1 - d)).1 = v d 0 ∧
          (cfOneDivPair (tcfNumVec z ζ) w (m + 1 - d)).2 = (ζ - x (m - d)) * v d 1 := by
      intro d
      induction d with
      | zero =>
        intro _
        have hm1 : m + 1 - 0 = m + 1 := rfl
        have hm0 : m - 0 = m := rfl
        rw [hm1, hm0, cfOneDivPair_of_one_le (tcfNumVec z ζ) w (by omega) le_rfl,
          cfOneDivPair_succ, tcfNumVec_of_pos z ζ (by omega) le_rfl, hv0_0, hv0_1]
        have ha : a (m + 1) = w ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
          tcfExtendSeq_of_lt w (Nat.lt_succ_self (m + 1))
        have hx : x m = z ⟨m, by omega⟩ := tcfExtendSeq_of_lt z (by omega)
        rw [ha, hx]
        simp
      | succ d ih =>
        intro hd
        have hd_le : d ≤ m := Nat.le_of_succ_le hd
        obtain ⟨ih1, ih2⟩ := ih hd_le
        let k := m + 1 - (d + 1)
        have hk1 : 1 ≤ k := by omega
        have hkm : k ≤ m + 1 := by omega
        have hk_succ : k + 1 = m + 1 - d := by omega
        have hk_eq : k = m - d := by omega
        have hk_pred : k - 1 = m - (d + 1) := by omega
        change (cfOneDivPair (tcfNumVec z ζ) w k).1 = v (d + 1) 0 ∧
          (cfOneDivPair (tcfNumVec z ζ) w k).2 = (ζ - x (m - (d + 1))) * v (d + 1) 1
        rw [cfOneDivPair_of_one_le (tcfNumVec z ζ) w hk1 hkm, hk_succ, ih1, ih2,
          tcfNumVec_of_pos z ζ hk1 hkm, hv_step0, hv_step1]
        have ha : w ⟨k, Nat.lt_succ_of_le hkm⟩ = a (m - d) := by
          have hfin : (⟨k, Nat.lt_succ_of_le hkm⟩ : Fin (m + 2)) = ⟨m - d, by omega⟩ :=
            Fin.ext hk_eq
          rw [hfin, ← tcfExtendSeq_of_lt w (by omega)]
        have hx : z ⟨k - 1, by omega⟩ = x (m - (d + 1)) := by
          have hfin : (⟨k - 1, by omega⟩ : Fin (m + 2)) = ⟨m - (d + 1), by omega⟩ :=
            Fin.ext hk_pred
          rw [hfin, ← tcfExtendSeq_of_lt z (by omega)]
        rw [ha, hx, ← hk_eq]
        exact ⟨rfl, rfl⟩
    obtain ⟨hm1, hm2⟩ := hcf_step m le_rfl
    have hm_sub1 : m + 1 - m = 1 := by omega
    have hm_sub0 : m - m = 0 := by omega
    rw [hm_sub1] at hm1 hm2
    rw [hm_sub0] at hm2
    have hv_final : v (m + 1) =
        ![(NumericalAnalysis.thieleNumPoly x a (m + 1)).eval ζ,
          (NumericalAnalysis.thieleDenPoly x a (m + 1)).eval ζ] := by
      have hprod := thieleMatrixProd_mul_thieleSuffixProd x a ζ m (m + 1) le_rfl
      have hsub0 : m + 1 - (m + 1) = 0 := by omega
      rw [hsub0, NumericalAnalysis.thieleMatrixProd_zero, Matrix.one_mul] at hprod
      rw [← NumericalAnalysis.thieleMatrixProd_mul_vec_eq_num_den x a ζ m, ← hprod]
    have hv_final0 : v (m + 1) 0 = (NumericalAnalysis.thieleNumPoly x a (m + 1)).eval ζ := by
      rw [hv_final]; rfl
    have hv_final1 : v (m + 1) 1 = (NumericalAnalysis.thieleDenPoly x a (m + 1)).eval ζ := by
      rw [hv_final]; rfl
    have ha0 : w 0 = a 0 := (tcfExtendSeq_of_lt w (Nat.zero_lt_succ (m + 1))).symm
    have hv_m0 : v (m + 1) 0 = a 0 * v m 0 + (ζ - x 0) * v m 1 := by
      simpa [hm_sub0] using hv_step0 m
    have hv_m1 : v (m + 1) 1 = v m 0 := hv_step1 m
    rw [cfOneDivPair_zero, hm1, hm2, ha0, ← hv_m0, ← hv_m1, hv_final0, hv_final1]
    exact ⟨rfl, rfl⟩

/-- Exact agreement between `Papers.arxiv_2601_10667.tcfEval` and
`NumericalAnalysis.thieleConvergentEval` on zero-padded node and weight sequences whenever all
internal tail denominators `tcfTailEval z w ζ j` (`1 ≤ j ≤ n`) are nonzero. -/
theorem tcfEval_eq_thieleConvergentEval {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    (NumericalAnalysis.thieleDenPoly (tcfExtendSeq z) (tcfExtendSeq w) n).eval ζ ≠ 0 ∧
      tcfEval z w ζ =
        NumericalAnalysis.thieleConvergentEval (tcfExtendSeq z) (tcfExtendSeq w) n ζ := by
  have hcf : ∀ j : ℕ, 1 ≤ j → ∀ hjn : j ≤ n,
      w ⟨j, Nat.lt_succ_of_le hjn⟩ + cfTailSeq (tcfNumVec z ζ) w (j + 1) ≠ 0 := by
    intro j hj1 hjn
    have htail := cfTailSeq_add_eq_tcfTailEval z w ζ (n - j) j hjn (Nat.add_sub_of_le hjn)
    rw [tcfDenVec_def] at htail
    rw [htail]
    exact hden j hj1 hjn
  obtain ⟨hnum, hden_eq⟩ := cfOneDivPair_tcfNumVec_zero_eq_eval z w ζ
  refine ⟨?_, ?_⟩
  · rw [← hden_eq]
    exact cfOneDivPair_zero_snd_ne_zero (tcfNumVec z ζ) w hcf
  · rw [← cfOneDivEval_tcfNumVec z w ζ hden, cfOneDivEval_def, hnum, hden_eq,
      ← NumericalAnalysis.thieleConvergentEval_def]

end PaperLibBridges

end Papers.arxiv_2601_10667
