module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "A Rigorous Proof of a Ramanujan
   Machine Identity for $-π/4$ via Exact Recurrence Solving", arXiv:2601.08461 (v2),
   https://arxiv.org/abs/2601.08461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import PaperLib.Data.Nat.DoubleFactorial
import Mathlib.Tactic.NormNum

/-!
# Definitions for the Ramanujan Machine Identity for $-\pi / 4$

This module provides the foundational definitions for Chao Wang, *A Rigorous Proof of a Ramanujan
Machine Identity for $-\pi/4$ via Exact Recurrence Solving* (`arXiv:2601.08461v2`,
`amsart_minus_pi4.tex`):

- `Papers.arxiv_2601_08461.ramanujanPiNum`, `ramanujanPiDen`, `ramanujanPiGCF`: partial
  numerators $a_n$, denominators $b_n = -(3n-2)$, and generalized continued fraction
  $\mathcal{K} = \mathrm{K}_{n=1}^{\infty}(a_n / b_n)$.
- `Papers.arxiv_2601_08461.oddDoubleFactorialZ`: signed odd double factorial matching
  `Int.doubleFactorial` for $k \ge -1$ together with the paper's convention $(-3)!! = -1$.
- `Papers.arxiv_2601_08461.discreteWronskian`, `telescopingTerm`: discrete Wronskian
  $W_n = u_n v_{n-1} - u_{n-1} v_n$ and telescoping convergent differences $D_n$.
- `Papers.arxiv_2601_08461.shiftedQuadSeq`, `abelWeight`, `eulerBetaTerm`, `eulerBetaSeries`:
  partial-fraction sequence $s_k = k^2 + k - 1$, Abel summation weights $u_n$, and the
  Euler Beta series $\mathcal{I}$ backed by Mathlib's `Complex.betaIntegral`.
-/

public section

namespace Papers.arxiv_2601_08461

noncomputable section

/-- Partial numerator sequence $a_n$ ($n \ge 1$) of the Ramanujan Machine continued fraction for
$-\pi / 4$, defined by $a_1 = 1$, $a_2 = 1$, and $a_n = -(n - 1)(2n - 5)$ for $n \ge 3$ (and
$0$ at $n = 0$). -/
def ramanujanPiNum (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n ≤ 2 then 1
  else -(((n : ℝ) - 1) * (2 * (n : ℝ) - 5))

theorem ramanujanPiNum_def (n : ℕ) :
    ramanujanPiNum n =
      if n = 0 then 0
      else if n ≤ 2 then 1
      else -(((n : ℝ) - 1) * (2 * (n : ℝ) - 5)) := by
  unfold ramanujanPiNum; rfl

@[simp]
theorem ramanujanPiNum_zero : ramanujanPiNum 0 = 0 := by simp [ramanujanPiNum]

@[simp]
theorem ramanujanPiNum_one : ramanujanPiNum 1 = 1 := by simp [ramanujanPiNum]

@[simp]
theorem ramanujanPiNum_two : ramanujanPiNum 2 = 1 := by simp [ramanujanPiNum]

@[simp]
theorem ramanujanPiNum_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ramanujanPiNum n = -(((n : ℝ) - 1) * (2 * (n : ℝ) - 5)) := by
  have h0 : n ≠ 0 := by omega
  have h2 : ¬ n ≤ 2 := by omega
  simp [ramanujanPiNum, h0, h2]

/-- Partial denominator sequence $b_n = -(3n - 2)$ ($n \ge 1$) of the Ramanujan Machine
continued fraction for $-\pi / 4$ (and $0$ at $n = 0$). -/
def ramanujanPiDen (n : ℕ) : ℝ :=
  if n = 0 then 0 else -(3 * (n : ℝ) - 2)

theorem ramanujanPiDen_def (n : ℕ) :
    ramanujanPiDen n = if n = 0 then 0 else -(3 * (n : ℝ) - 2) := by
  unfold ramanujanPiDen; rfl

@[simp]
theorem ramanujanPiDen_zero : ramanujanPiDen 0 = 0 := by simp [ramanujanPiDen]

theorem ramanujanPiDen_succ (n : ℕ) :
    ramanujanPiDen (n + 1) = -(3 * ((n : ℝ) + 1) - 2) := by simp [ramanujanPiDen]

theorem ramanujanPiDen_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ramanujanPiDen n = -(3 * (n : ℝ) - 2) := by
  have h0 : n ≠ 0 := by omega
  simp [ramanujanPiDen, h0]

/-- The generalized continued fraction $\mathcal{K} = \mathrm{K}_{n=1}^{\infty}(a_n / b_n)$
with $b_0 = 0$, $a_n = \mathrm{ramanujanPiNum}(n)$, and $b_n = \mathrm{ramanujanPiDen}(n)$. -/
def ramanujanPiGCF : GenContFract ℝ :=
  ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨ramanujanPiNum (k + 1), ramanujanPiDen (k + 1)⟩⟩

theorem ramanujanPiGCF_def :
    ramanujanPiGCF =
      ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨ramanujanPiNum (k + 1), ramanujanPiDen (k + 1)⟩⟩ := by
  unfold ramanujanPiGCF; rfl

@[simp]
theorem ramanujanPiGCF_h : ramanujanPiGCF.h = 0 := by simp [ramanujanPiGCF]

@[simp]
theorem ramanujanPiGCF_s_get? (k : ℕ) :
    ramanujanPiGCF.s.get? k = some ⟨ramanujanPiNum (k + 1), ramanujanPiDen (k + 1)⟩ := by
  unfold ramanujanPiGCF; rfl

/-- Signed double factorial extending `Int.doubleFactorial` with $(-3)!! = -1$ and $(-1)!! = 1$
so that $(k - 2)!! = k!! / k$ holds at $k = 1$ and $k = -1$ as in Section 2. -/
def oddDoubleFactorialZ (k : ℤ) : ℝ :=
  if k = -3 then -1 else (Int.doubleFactorial k : ℝ)

theorem oddDoubleFactorialZ_def (k : ℤ) :
    oddDoubleFactorialZ k = if k = -3 then -1 else (Int.doubleFactorial k : ℝ) := by
  unfold oddDoubleFactorialZ; rfl

@[simp]
theorem oddDoubleFactorialZ_neg_three : oddDoubleFactorialZ (-3) = -1 := by
  simp [oddDoubleFactorialZ]

@[simp]
theorem oddDoubleFactorialZ_neg_one : oddDoubleFactorialZ (-1) = 1 := by
  simp [oddDoubleFactorialZ, Int.doubleFactorial_neg_one]

theorem oddDoubleFactorialZ_of_neg_one_le {k : ℤ} (hk : -1 ≤ k) :
    oddDoubleFactorialZ k = (Int.doubleFactorial k : ℝ) := by
  have hne : k ≠ -3 := by omega
  simp [oddDoubleFactorialZ, hne]

@[simp]
theorem oddDoubleFactorialZ_natCast (n : ℕ) :
    oddDoubleFactorialZ (n : ℤ) = (n.doubleFactorial : ℝ) := by
  rw [oddDoubleFactorialZ_of_neg_one_le (by omega), Int.doubleFactorial_natCast]

/-- Discrete Wronskian $W_n = u_n v_{n-1} - u_{n-1} v_n$ of two sequences $u, v : \mathbb{Z} \to
\mathbb{R}$. -/
def discreteWronskian (u v : ℤ → ℝ) (n : ℤ) : ℝ :=
  u n * v (n - 1) - u (n - 1) * v n

theorem discreteWronskian_def (u v : ℤ → ℝ) (n : ℤ) :
    discreteWronskian u v n = u n * v (n - 1) - u (n - 1) * v n := by
  unfold discreteWronskian; rfl

/-- Telescoping convergent difference
$D_n = \frac{(n - 1)!}{(2n - 3)!! (n^2 + n - 1)(n^2 - n - 1)}$ for $n \ge 1$ (and $0$ at
$n = 0$). -/
def telescopingTerm (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ((n - 1).factorial : ℝ) /
    (oddDoubleFactorialZ (2 * (n : ℤ) - 3) *
      ((n : ℝ) ^ 2 + (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 1))

theorem telescopingTerm_def (n : ℕ) :
    telescopingTerm n =
      if n = 0 then 0
      else ((n - 1).factorial : ℝ) /
        (oddDoubleFactorialZ (2 * (n : ℤ) - 3) *
          ((n : ℝ) ^ 2 + (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 1)) := by
  unfold telescopingTerm; rfl

@[simp]
theorem telescopingTerm_zero : telescopingTerm 0 = 0 := by simp [telescopingTerm]

theorem telescopingTerm_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    telescopingTerm n =
      ((n - 1).factorial : ℝ) /
        (oddDoubleFactorialZ (2 * (n : ℤ) - 3) *
          ((n : ℝ) ^ 2 + (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 1)) := by
  have h0 : n ≠ 0 := by omega
  simp [telescopingTerm, h0]

/-- Quadratic factor sequence $s_k = k^2 + k - 1$ used in partial-fraction reduction and Abel
summation. -/
def shiftedQuadSeq (k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 + (k : ℝ) - 1

theorem shiftedQuadSeq_def (k : ℕ) :
    shiftedQuadSeq k = (k : ℝ) ^ 2 + (k : ℝ) - 1 := by
  unfold shiftedQuadSeq; rfl

@[simp]
theorem shiftedQuadSeq_zero : shiftedQuadSeq 0 = -1 := by norm_num [shiftedQuadSeq]

@[simp]
theorem shiftedQuadSeq_one : shiftedQuadSeq 1 = 1 := by norm_num [shiftedQuadSeq]

/-- Abel summation weights $u_n = \frac{(n - 1)!}{2n \, (2n - 3)!!}$ for $n \ge 1$ (and $0$ at
$n = 0$). -/
def abelWeight (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ((n - 1).factorial : ℝ) / (2 * (n : ℝ) * oddDoubleFactorialZ (2 * (n : ℤ) - 3))

theorem abelWeight_def (n : ℕ) :
    abelWeight n =
      if n = 0 then 0
      else ((n - 1).factorial : ℝ) / (2 * (n : ℝ) * oddDoubleFactorialZ (2 * (n : ℤ) - 3)) := by
  unfold abelWeight; rfl

@[simp]
theorem abelWeight_zero : abelWeight 0 = 0 := by simp [abelWeight]

@[simp]
theorem abelWeight_one : abelWeight 1 = 1 / 2 := by
  norm_num [abelWeight]

theorem abelWeight_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    abelWeight n =
      ((n - 1).factorial : ℝ) / (2 * (n : ℝ) * oddDoubleFactorialZ (2 * (n : ℤ) - 3)) := by
  have h0 : n ≠ 0 := by omega
  simp [abelWeight, h0]

/-- The $m$-th term $\frac{2^m B(m + 1, m + 1)}{(m + 1)(m + 2)}$ of the Euler Beta series
$\mathcal{I}$, backed by Mathlib's `Complex.betaIntegral`. -/
def eulerBetaTerm (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m * (Complex.betaIntegral ((m : ℂ) + 1) ((m : ℂ) + 1)).re /
    (((m : ℝ) + 1) * ((m : ℝ) + 2))

theorem eulerBetaTerm_def (m : ℕ) :
    eulerBetaTerm m =
      (2 : ℝ) ^ m * (Complex.betaIntegral ((m : ℂ) + 1) ((m : ℂ) + 1)).re /
        (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  unfold eulerBetaTerm; rfl

/-- The Euler Beta series $\mathcal{I} = \sum_{m=0}^{\infty} \frac{2^m B(m+1, m+1)}{(m+1)(m+2)}$
appearing in Step 3 of the proof of Theorem 4.1. -/
def eulerBetaSeries : ℝ :=
  ∑' m : ℕ, eulerBetaTerm m

theorem eulerBetaSeries_def : eulerBetaSeries = ∑' m : ℕ, eulerBetaTerm m := by
  unfold eulerBetaSeries; rfl

end

end Papers.arxiv_2601_08461
