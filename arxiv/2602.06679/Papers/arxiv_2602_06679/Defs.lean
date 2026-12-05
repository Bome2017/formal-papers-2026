module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wadim Zudilin, "A supercongruence fantasy on
   Fibonacci and Lucas (after Guillera)", arXiv:2602.06679 (v1),
   https://arxiv.org/abs/2602.06679v1. Original paper copyright (c) 2026 Wadim Zudilin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.ZetaValue.AperyNumbers.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Core Definitions for Zudilin's Fibonacci, Lucas, and Apéry Supercongruence Paper

This module collects the paper-specific algebraic parameter, integer companion sequences,
hypergeometric input sequences, Ramanujan and Chan--Zudilin series summands, and truncated rational
sums $S_1(N), \dots, S_6(N)$ from Wadim Zudilin, *A supercongruence fantasy on Fibonacci and Lucas
(after Guillera)*, `arXiv:2602.06679v1`.

All Fibonacci and Lucas numbers use the canonical shared carriers `Nat.fib` (from `Mathlib`) and
`Nat.lucas` (from `PaperLib.Data.Nat.Zeckendorf`), and Apéry numbers use `Nat.aperyNumber`
(from `PaperLib.NumberTheory.AperyNumbers.Basic`).

## Source correspondence

* `2026-02-05_fibolucas.tex` (`arXiv:2602.06679v1`):
  * Lines 49--60: `ramanujanGoldenPiTerm`,
    `ramanujanGoldenPiLiteralTerm`, `guilleraGoldenConjPiTerm`, `guilleraGoldenConjPiLiteralTerm`.
  * Lines 89--93: `zudilinS1Term`, `zudilinS2Term`, `zudilinS1`, `zudilinS2`.
  * Lines 121--125: `zudilinS3Term`, `zudilinS4Term`, `zudilinS3`, `zudilinS4`.
  * Lines 159--164: `hypergeomInputCube`, `hypergeomInputQuint`.
  * Lines 168--192: `zudilinRho`, `zudilinU`, `zudilinV`, `chanZudilinAperyTerm`,
    `chanZudilinAperyConjTerm`, `zudilinS5Term`, `zudilinS6Term`, `zudilinS5`, `zudilinS6`.

## Formalization notes

See `Papers/arxiv_2602_06679/README.md` (`## Formalization Notes`) for the $45\sqrt{5}$ vs
$42\sqrt{5}$ coefficient discrepancy in `\eqref{eq1}` and `\eqref{eq2}`
(`ramanujanGoldenPiLiteralTerm` vs `ramanujanGoldenPiTerm`, and `guilleraGoldenConjPiLiteralTerm`
vs `guilleraGoldenConjPiTerm`).
-/

public section

namespace Papers.arxiv_2602_06679

open PaperLib

/-! ### 1. Pell--Lucas parameter `ρ = (√3 - √2)²` and companion sequences `U_n, V_n` -/

/-- The algebraic parameter `ρ = (√3 - √2)²` appearing in the Ramanujan--Sato Apéry series. -/
noncomputable def zudilinRho : ℝ := (Real.sqrt 3 - Real.sqrt 2) ^ 2

/-- Definitional unfolding of `zudilinRho`. -/
theorem zudilinRho_def : zudilinRho = (Real.sqrt 3 - Real.sqrt 2) ^ 2 := by rfl

/-- The integer Pell--Lucas sequence `U_n` of the first kind with parameters `(98, 1)`. -/
def zudilinU : ℕ → ℤ := LinearRecurrence.lucasU 98 1

/-- Definitional unfolding of `zudilinU` as `LinearRecurrence.lucasU 98 1`. -/
theorem zudilinU_def : zudilinU = LinearRecurrence.lucasU 98 1 := by rfl

@[simp, grind =] theorem zudilinU_zero : zudilinU 0 = 0 := by rfl
@[simp, grind =] theorem zudilinU_one : zudilinU 1 = 1 := by rfl

@[simp, grind =]
theorem zudilinU_add_two (n : ℕ) : zudilinU (n + 2) = 98 * zudilinU (n + 1) - zudilinU n := by
  rw [zudilinU_def, LinearRecurrence.lucasU_add_two, one_mul]

/-- The integer half-companion Pell--Lucas sequence `V_n` satisfying `V_0 = 1`, `V_1 = 49`, and
`V_{n + 2} = 98 V_{n + 1} - V_n`. -/
def zudilinV : ℕ → ℤ
  | 0 => 1
  | 1 => 49
  | n + 2 => 98 * zudilinV (n + 1) - zudilinV n

/-- Recursive unfolding formula for `zudilinV`. -/
theorem zudilinV_def (n : ℕ) :
    zudilinV n = match n with
      | 0 => 1 | 1 => 49 | n + 2 => 98 * zudilinV (n + 1) - zudilinV n := by
  cases n with | zero => rfl | succ n => cases n <;> rfl

@[simp, grind =] theorem zudilinV_zero : zudilinV 0 = 1 := by rfl
@[simp, grind =] theorem zudilinV_one : zudilinV 1 = 49 := by rfl

@[simp, grind =]
theorem zudilinV_add_two (n : ℕ) : zudilinV (n + 2) = 98 * zudilinV (n + 1) - zudilinV n := by rfl

/-! ### 2. Hypergeometric input sequences -/

/-- The cubic central-binomial hypergeometric input sequence `C(2n, n) ^ 3 / 2 ^ (12 n)` in `ℚ`. -/
def hypergeomInputCube (n : ℕ) : ℚ :=
  ((2 * n).choose n : ℚ) ^ 3 / (2 : ℚ) ^ (12 * n)

/-- Definitional unfolding of `hypergeomInputCube`. -/
theorem hypergeomInputCube_def (n : ℕ) :
    hypergeomInputCube n = ((2 * n).choose n : ℚ) ^ 3 / (2 : ℚ) ^ (12 * n) := by rfl

@[simp, grind =]
theorem hypergeomInputCube_zero : hypergeomInputCube 0 = 1 := by simp [hypergeomInputCube_def]

/-- The quintic alternating binomial hypergeometric input sequence
`(-1) ^ n * C(2n, n) ^ 4 * C(3n, n) / 2 ^ (6 n)` in `ℚ`. -/
def hypergeomInputQuint (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * ((2 * n).choose n : ℚ) ^ 4 * ((3 * n).choose n : ℚ) / (2 : ℚ) ^ (6 * n)

/-- Definitional unfolding of `hypergeomInputQuint`. -/
theorem hypergeomInputQuint_def (n : ℕ) :
    hypergeomInputQuint n =
      (-1 : ℚ) ^ n * ((2 * n).choose n : ℚ) ^ 4 * ((3 * n).choose n : ℚ) / (2 : ℚ) ^ (6 * n) := by
  rfl

@[simp, grind =]
theorem hypergeomInputQuint_zero : hypergeomInputQuint 0 = 1 := by simp [hypergeomInputQuint_def]

/-! ### 3. Truncated hypergeometric and Apéry--Pell sums $S_1(N), \dots, S_6(N)$ -/

/-- Summand of $S_1(N)$:
$\binom{2n}{n}^3 \frac{(-30 F_{8n} + 42 L_{8n}) n + (F_{8n} + 5 L_{8n})}{2^{12n}}$. -/
def zudilinS1Term (n : ℕ) : ℚ :=
  ((2 * n).choose n : ℚ) ^ 3 *
    ((-30 * (Nat.fib (8 * n) : ℚ) + 42 * (Nat.lucas (8 * n) : ℚ)) * (n : ℚ) +
      ((Nat.fib (8 * n) : ℚ) + 5 * (Nat.lucas (8 * n) : ℚ))) /
    (2 : ℚ) ^ (12 * n)

/-- Definitional unfolding of `zudilinS1Term`. -/
theorem zudilinS1Term_def (n : ℕ) :
    zudilinS1Term n =
      ((2 * n).choose n : ℚ) ^ 3 *
        ((-30 * (Nat.fib (8 * n) : ℚ) + 42 * (Nat.lucas (8 * n) : ℚ)) * (n : ℚ) +
          ((Nat.fib (8 * n) : ℚ) + 5 * (Nat.lucas (8 * n) : ℚ))) /
        (2 : ℚ) ^ (12 * n) := by rfl

@[simp, grind =]
theorem zudilinS1Term_zero : zudilinS1Term 0 = 10 := by
  rw [zudilinS1Term_def]; norm_num [Nat.lucas_zero]

/-- Summand of $S_2(N)$:
$\binom{2n}{n}^3 \frac{(210 F_{8n} - 30 L_{8n}) n + (25 F_{8n} + L_{8n})}{2^{12n}}$. -/
def zudilinS2Term (n : ℕ) : ℚ :=
  ((2 * n).choose n : ℚ) ^ 3 *
    ((210 * (Nat.fib (8 * n) : ℚ) - 30 * (Nat.lucas (8 * n) : ℚ)) * (n : ℚ) +
      (25 * (Nat.fib (8 * n) : ℚ) + (Nat.lucas (8 * n) : ℚ))) /
    (2 : ℚ) ^ (12 * n)

/-- Definitional unfolding of `zudilinS2Term`. -/
theorem zudilinS2Term_def (n : ℕ) :
    zudilinS2Term n =
      ((2 * n).choose n : ℚ) ^ 3 *
        ((210 * (Nat.fib (8 * n) : ℚ) - 30 * (Nat.lucas (8 * n) : ℚ)) * (n : ℚ) +
          (25 * (Nat.fib (8 * n) : ℚ) + (Nat.lucas (8 * n) : ℚ))) /
        (2 : ℚ) ^ (12 * n) := by rfl

@[simp, grind =]
theorem zudilinS2Term_zero : zudilinS2Term 0 = 2 := by
  rw [zudilinS2Term_def]; norm_num [Nat.lucas_zero]

/-- Summand of $S_3(N)$ associated with the rationalized Almkvist--Guillera $1/\pi^2$ series. -/
def zudilinS3Term (n : ℕ) : ℚ :=
  ((2 * n).choose n : ℚ) ^ 4 * ((3 * n).choose n : ℚ) * (-1 : ℚ) ^ n *
    ((2440 * (Nat.fib (15 * n) : ℚ) + 1080 * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) ^ 2 +
      (1818 * (Nat.fib (15 * n) : ℚ) + 810 * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) +
      (336 * (Nat.fib (15 * n) : ℚ) + 150 * (Nat.lucas (15 * n) : ℚ))) /
    (2 : ℚ) ^ (6 * n)

/-- Definitional unfolding of `zudilinS3Term`. -/
theorem zudilinS3Term_def (n : ℕ) :
    zudilinS3Term n =
      ((2 * n).choose n : ℚ) ^ 4 * ((3 * n).choose n : ℚ) * (-1 : ℚ) ^ n *
        ((2440 * (Nat.fib (15 * n) : ℚ) + 1080 * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) ^ 2 +
          (1818 * (Nat.fib (15 * n) : ℚ) + 810 * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) +
          (336 * (Nat.fib (15 * n) : ℚ) + 150 * (Nat.lucas (15 * n) : ℚ))) /
        (2 : ℚ) ^ (6 * n) := by rfl

@[simp, grind =]
theorem zudilinS3Term_zero : zudilinS3Term 0 = 300 := by
  rw [zudilinS3Term_def]; norm_num [Nat.lucas_zero]

/-- Summand of $S_4(N)$ associated with the rationalized Almkvist--Guillera $1/\pi^2$ series. -/
def zudilinS4Term (n : ℕ) : ℚ :=
  ((2 * n).choose n : ℚ) ^ 4 * ((3 * n).choose n : ℚ) * (-1 : ℚ) ^ n *
    ((5400 * (Nat.fib (15 * n) : ℚ) + 2440 * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) ^ 2 +
      (4050 * (Nat.fib (15 * n) : ℚ) + 1818 * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) +
      (750 * (Nat.fib (15 * n) : ℚ) + 336 * (Nat.lucas (15 * n) : ℚ))) /
    (2 : ℚ) ^ (6 * n)

/-- Definitional unfolding of `zudilinS4Term`. -/
theorem zudilinS4Term_def (n : ℕ) :
    zudilinS4Term n =
      ((2 * n).choose n : ℚ) ^ 4 * ((3 * n).choose n : ℚ) * (-1 : ℚ) ^ n *
        ((5400 * (Nat.fib (15 * n) : ℚ) + 2440 * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) ^ 2 +
          (4050 * (Nat.fib (15 * n) : ℚ) + 1818 * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) +
          (750 * (Nat.fib (15 * n) : ℚ) + 336 * (Nat.lucas (15 * n) : ℚ))) /
        (2 : ℚ) ^ (6 * n) := by rfl

@[simp, grind =]
theorem zudilinS4Term_zero : zudilinS4Term 0 = 672 := by
  rw [zudilinS4Term_def]; norm_num [Nat.lucas_zero]

/-- Summand of $S_5(N)$: $A_n ((800 U_n + 16 V_n) n + (640 U_n + 13 V_n))$. -/
def zudilinS5Term (n : ℕ) : ℚ :=
  (Nat.aperyNumber n : ℚ) *
    ((800 * (zudilinU n : ℚ) + 16 * (zudilinV n : ℚ)) * (n : ℚ) +
      (640 * (zudilinU n : ℚ) + 13 * (zudilinV n : ℚ)))

/-- Definitional unfolding of `zudilinS5Term`. -/
theorem zudilinS5Term_def (n : ℕ) :
    zudilinS5Term n =
      (Nat.aperyNumber n : ℚ) *
        ((800 * (zudilinU n : ℚ) + 16 * (zudilinV n : ℚ)) * (n : ℚ) +
          (640 * (zudilinU n : ℚ) + 13 * (zudilinV n : ℚ))) := by rfl

@[simp, grind =]
theorem zudilinS5Term_zero : zudilinS5Term 0 = 13 := by
  rw [zudilinS5Term_def]; norm_num [Nat.aperyNumber_zero, zudilinU_zero, zudilinV_zero]

/-- Summand of $S_6(N)$: $A_n ((1920 U_n + 40 V_n) n + (1560 U_n + 32 V_n))$. -/
def zudilinS6Term (n : ℕ) : ℚ :=
  (Nat.aperyNumber n : ℚ) *
    ((1920 * (zudilinU n : ℚ) + 40 * (zudilinV n : ℚ)) * (n : ℚ) +
      (1560 * (zudilinU n : ℚ) + 32 * (zudilinV n : ℚ)))

/-- Definitional unfolding of `zudilinS6Term`. -/
theorem zudilinS6Term_def (n : ℕ) :
    zudilinS6Term n =
      (Nat.aperyNumber n : ℚ) *
        ((1920 * (zudilinU n : ℚ) + 40 * (zudilinV n : ℚ)) * (n : ℚ) +
          (1560 * (zudilinU n : ℚ) + 32 * (zudilinV n : ℚ))) := by rfl

@[simp, grind =]
theorem zudilinS6Term_zero : zudilinS6Term 0 = 32 := by
  rw [zudilinS6Term_def]; norm_num [Nat.aperyNumber_zero, zudilinU_zero, zudilinV_zero]

/-- Truncated Guillera--Zudilin Fibonacci--Lucas sum
$S_1(N) = \sum_{n < N} \text{zudilinS1Term}(n)$. -/
def zudilinS1 (N : ℕ) : ℚ := ∑ n ∈ Finset.range N, zudilinS1Term n

/-- Definitional unfolding of `zudilinS1`. -/
theorem zudilinS1_def (N : ℕ) : zudilinS1 N = ∑ n ∈ Finset.range N, zudilinS1Term n := by rfl

@[simp, grind =] theorem zudilinS1_zero : zudilinS1 0 = 0 := by simp [zudilinS1_def]
@[simp, grind =] theorem zudilinS1_one : zudilinS1 1 = 10 := by simp [zudilinS1_def]

/-- Step formula `S_1(N + 1) = S_1(N) + zudilinS1Term N`. -/
theorem zudilinS1_succ (N : ℕ) : zudilinS1 (N + 1) = zudilinS1 N + zudilinS1Term N := by
  rw [zudilinS1_def, zudilinS1_def, Finset.sum_range_succ]

/-- Truncated Guillera--Zudilin Fibonacci--Lucas sum
$S_2(N) = \sum_{n < N} \text{zudilinS2Term}(n)$. -/
def zudilinS2 (N : ℕ) : ℚ := ∑ n ∈ Finset.range N, zudilinS2Term n

/-- Definitional unfolding of `zudilinS2`. -/
theorem zudilinS2_def (N : ℕ) : zudilinS2 N = ∑ n ∈ Finset.range N, zudilinS2Term n := by rfl

@[simp, grind =] theorem zudilinS2_zero : zudilinS2 0 = 0 := by simp [zudilinS2_def]
@[simp, grind =] theorem zudilinS2_one : zudilinS2 1 = 2 := by simp [zudilinS2_def]

/-- Step formula `S_2(N + 1) = S_2(N) + zudilinS2Term N`. -/
theorem zudilinS2_succ (N : ℕ) : zudilinS2 (N + 1) = zudilinS2 N + zudilinS2Term N := by
  rw [zudilinS2_def, zudilinS2_def, Finset.sum_range_succ]

/-- Truncated Almkvist--Guillera--Zudilin sum $S_3(N) = \sum_{n < N} \text{zudilinS3Term}(n)$. -/
def zudilinS3 (N : ℕ) : ℚ := ∑ n ∈ Finset.range N, zudilinS3Term n

/-- Definitional unfolding of `zudilinS3`. -/
theorem zudilinS3_def (N : ℕ) : zudilinS3 N = ∑ n ∈ Finset.range N, zudilinS3Term n := by rfl

@[simp, grind =] theorem zudilinS3_zero : zudilinS3 0 = 0 := by simp [zudilinS3_def]
@[simp, grind =] theorem zudilinS3_one : zudilinS3 1 = 300 := by simp [zudilinS3_def]

/-- Step formula `S_3(N + 1) = S_3(N) + zudilinS3Term N`. -/
theorem zudilinS3_succ (N : ℕ) : zudilinS3 (N + 1) = zudilinS3 N + zudilinS3Term N := by
  rw [zudilinS3_def, zudilinS3_def, Finset.sum_range_succ]

/-- Truncated Almkvist--Guillera--Zudilin sum $S_4(N) = \sum_{n < N} \text{zudilinS4Term}(n)$. -/
def zudilinS4 (N : ℕ) : ℚ := ∑ n ∈ Finset.range N, zudilinS4Term n

/-- Definitional unfolding of `zudilinS4`. -/
theorem zudilinS4_def (N : ℕ) : zudilinS4 N = ∑ n ∈ Finset.range N, zudilinS4Term n := by rfl

@[simp, grind =] theorem zudilinS4_zero : zudilinS4 0 = 0 := by simp [zudilinS4_def]
@[simp, grind =] theorem zudilinS4_one : zudilinS4 1 = 672 := by simp [zudilinS4_def]

/-- Step formula `S_4(N + 1) = S_4(N) + zudilinS4Term N`. -/
theorem zudilinS4_succ (N : ℕ) : zudilinS4 (N + 1) = zudilinS4 N + zudilinS4Term N := by
  rw [zudilinS4_def, zudilinS4_def, Finset.sum_range_succ]

/-- Truncated Apéry--Pell sum $S_5(N) = \sum_{n < N} \text{zudilinS5Term}(n)$. -/
def zudilinS5 (N : ℕ) : ℚ := ∑ n ∈ Finset.range N, zudilinS5Term n

/-- Definitional unfolding of `zudilinS5`. -/
theorem zudilinS5_def (N : ℕ) : zudilinS5 N = ∑ n ∈ Finset.range N, zudilinS5Term n := by rfl

@[simp, grind =] theorem zudilinS5_zero : zudilinS5 0 = 0 := by simp [zudilinS5_def]
@[simp, grind =] theorem zudilinS5_one : zudilinS5 1 = 13 := by simp [zudilinS5_def]

/-- Step formula `S_5(N + 1) = S_5(N) + zudilinS5Term N`. -/
theorem zudilinS5_succ (N : ℕ) : zudilinS5 (N + 1) = zudilinS5 N + zudilinS5Term N := by
  rw [zudilinS5_def, zudilinS5_def, Finset.sum_range_succ]

/-- Truncated Apéry--Pell sum $S_6(N) = \sum_{n < N} \text{zudilinS6Term}(n)$. -/
def zudilinS6 (N : ℕ) : ℚ := ∑ n ∈ Finset.range N, zudilinS6Term n

/-- Definitional unfolding of `zudilinS6`. -/
theorem zudilinS6_def (N : ℕ) : zudilinS6 N = ∑ n ∈ Finset.range N, zudilinS6Term n := by rfl

@[simp, grind =] theorem zudilinS6_zero : zudilinS6 0 = 0 := by simp [zudilinS6_def]
@[simp, grind =] theorem zudilinS6_one : zudilinS6 1 = 32 := by simp [zudilinS6_def]

/-- Step formula `S_6(N + 1) = S_6(N) + zudilinS6Term N`. -/
theorem zudilinS6_succ (N : ℕ) : zudilinS6 (N + 1) = zudilinS6 N + zudilinS6Term N := by
  rw [zudilinS6_def, zudilinS6_def, Finset.sum_range_succ]

/-! ### 4. Ramanujan, Guillera, and Chan--Zudilin series summands -/

/-- Summand of Ramanujan's 1914 golden-ratio $1/\pi$ series (with linear factor
$(30 + 42\sqrt{5})n + (-1 + 5\sqrt{5})$). -/
noncomputable def ramanujanGoldenPiTerm (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) ^ 3 * ((30 + 42 * Real.sqrt 5) * (n : ℝ) + (-1 + 5 * Real.sqrt 5)) *
    ((-1 / Real.goldenRatio) ^ (8 * n) / (2 : ℝ) ^ (12 * n))

/-- Definitional unfolding of `ramanujanGoldenPiTerm`. -/
theorem ramanujanGoldenPiTerm_def (n : ℕ) :
    ramanujanGoldenPiTerm n =
      ((2 * n).choose n : ℝ) ^ 3 * ((30 + 42 * Real.sqrt 5) * (n : ℝ) + (-1 + 5 * Real.sqrt 5)) *
        ((-1 / Real.goldenRatio) ^ (8 * n) / (2 : ℝ) ^ (12 * n)) := by rfl

@[simp, grind =]
theorem ramanujanGoldenPiTerm_zero : ramanujanGoldenPiTerm 0 = -1 + 5 * Real.sqrt 5 := by
  rw [ramanujanGoldenPiTerm_def]; norm_num

/-- Summand of the literally printed golden-ratio series with coefficient $45\sqrt{5}$. -/
noncomputable def ramanujanGoldenPiLiteralTerm (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) ^ 3 * ((30 + 45 * Real.sqrt 5) * (n : ℝ) + (-1 + 5 * Real.sqrt 5)) *
    ((-1 / Real.goldenRatio) ^ (8 * n) / (2 : ℝ) ^ (12 * n))

/-- Definitional unfolding of `ramanujanGoldenPiLiteralTerm`. -/
theorem ramanujanGoldenPiLiteralTerm_def (n : ℕ) :
    ramanujanGoldenPiLiteralTerm n =
      ((2 * n).choose n : ℝ) ^ 3 * ((30 + 45 * Real.sqrt 5) * (n : ℝ) + (-1 + 5 * Real.sqrt 5)) *
        ((-1 / Real.goldenRatio) ^ (8 * n) / (2 : ℝ) ^ (12 * n)) := by rfl

@[simp, grind =]
theorem ramanujanGoldenPiLiteralTerm_zero :
    ramanujanGoldenPiLiteralTerm 0 = -1 + 5 * Real.sqrt 5 := by
  rw [ramanujanGoldenPiLiteralTerm_def]; norm_num

/-- Summand of Guillera's 2020 algebraic-conjugate companion $1/\pi$ series (with linear factor
$(30 - 42\sqrt{5})n + (-1 - 5\sqrt{5})$). -/
noncomputable def guilleraGoldenConjPiTerm (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) ^ 3 * ((30 - 42 * Real.sqrt 5) * (n : ℝ) + (-1 - 5 * Real.sqrt 5)) *
    (Real.goldenRatio ^ (8 * n) / (2 : ℝ) ^ (12 * n))

/-- Definitional unfolding of `guilleraGoldenConjPiTerm`. -/
theorem guilleraGoldenConjPiTerm_def (n : ℕ) :
    guilleraGoldenConjPiTerm n =
      ((2 * n).choose n : ℝ) ^ 3 * ((30 - 42 * Real.sqrt 5) * (n : ℝ) + (-1 - 5 * Real.sqrt 5)) *
        (Real.goldenRatio ^ (8 * n) / (2 : ℝ) ^ (12 * n)) := by rfl

@[simp, grind =]
theorem guilleraGoldenConjPiTerm_zero : guilleraGoldenConjPiTerm 0 = -1 - 5 * Real.sqrt 5 := by
  rw [guilleraGoldenConjPiTerm_def]; norm_num

/-- Summand of the literally printed conjugate-companion series with coefficient $-45\sqrt{5}$. -/
noncomputable def guilleraGoldenConjPiLiteralTerm (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) ^ 3 * ((30 - 45 * Real.sqrt 5) * (n : ℝ) + (-1 - 5 * Real.sqrt 5)) *
    (Real.goldenRatio ^ (8 * n) / (2 : ℝ) ^ (12 * n))

/-- Definitional unfolding of `guilleraGoldenConjPiLiteralTerm`. -/
theorem guilleraGoldenConjPiLiteralTerm_def (n : ℕ) :
    guilleraGoldenConjPiLiteralTerm n =
      ((2 * n).choose n : ℝ) ^ 3 * ((30 - 45 * Real.sqrt 5) * (n : ℝ) + (-1 - 5 * Real.sqrt 5)) *
        (Real.goldenRatio ^ (8 * n) / (2 : ℝ) ^ (12 * n)) := by rfl

@[simp, grind =]
theorem guilleraGoldenConjPiLiteralTerm_zero :
    guilleraGoldenConjPiLiteralTerm 0 = -1 - 5 * Real.sqrt 5 := by
  rw [guilleraGoldenConjPiLiteralTerm_def]; norm_num

/-- Summand $A_n (8n + 4 - \sqrt{6})\, \rho^{2n+1}$ of Chan and Zudilin's Ramanujan--Sato $1/\pi$
series, where $\rho = (\sqrt{3} - \sqrt{2})^2 = 5 - 2\sqrt{6}$. -/
noncomputable def chanZudilinAperyTerm (n : ℕ) : ℝ :=
  (Nat.aperyNumber n : ℝ) * (8 * (n : ℝ) + 4 - Real.sqrt 6) * zudilinRho ^ (2 * n + 1)

/-- Definitional unfolding of `chanZudilinAperyTerm`. -/
theorem chanZudilinAperyTerm_def (n : ℕ) :
    chanZudilinAperyTerm n =
      (Nat.aperyNumber n : ℝ) * (8 * (n : ℝ) + 4 - Real.sqrt 6) * zudilinRho ^ (2 * n + 1) := by
  rfl

/-- Formal $\mathbb{Q}(\sqrt{6})$-Galois conjugate summand
$A_n (8n + 4 + \sqrt{6})\, (5 + 2\sqrt{6})^{2n+1}$ associated with `chanZudilinAperyTerm`. -/
noncomputable def chanZudilinAperyConjTerm (n : ℕ) : ℝ :=
  (Nat.aperyNumber n : ℝ) * (8 * (n : ℝ) + 4 + Real.sqrt 6) * (5 + 2 * Real.sqrt 6) ^ (2 * n + 1)

/-- Definitional unfolding of `chanZudilinAperyConjTerm`. -/
theorem chanZudilinAperyConjTerm_def (n : ℕ) :
    chanZudilinAperyConjTerm n =
      (Nat.aperyNumber n : ℝ) * (8 * (n : ℝ) + 4 + Real.sqrt 6) *
        (5 + 2 * Real.sqrt 6) ^ (2 * n + 1) := by rfl

end Papers.arxiv_2602_06679
