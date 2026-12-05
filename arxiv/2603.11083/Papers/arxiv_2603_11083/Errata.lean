module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kuznetsov, "Probabilistic
   Disjunctive Normal Forms in Temporal Logic and Automata Theory", arXiv:2603.11083 (v1),
   https://arxiv.org/abs/2603.11083v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11083.Basic
public import Papers.arxiv_2603_11083.Encoder
public import Papers.arxiv_2603_11083.Fusion

/-!
# Source Discrepancy Counterexamples for `arXiv:2603.11083v1`

Provides machine-checked Lean 4 counterexamples on canonical carriers illustrating the three
statement discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2603_11083.softmax_zero_ne_zero`: counterexample showing that the exponential
  softmax family of Theorem 1 evaluates to $1/3 \ne 0$ at $\xi = 0$, violating the zero-weight
  boundary condition $F_1^j(0) = F_{-1}^j(0) = 0$ of Definition 1.
- `Papers.arxiv_2603_11083.rawIntegralFormula_counterexample_neg` and
  `Papers.arxiv_2603_11083.rawIntegralFormula_counterexample_zero`: counterexamples showing that
  the unadjusted piecewise formulas in equations (138)–(154) yield a negative probability at
  $I = -1/2$ and probabilities summing to $0 \ne 1$ at $I = 0$.
- `Papers.arxiv_2603_11083.closedInterval_overlap_counterexample`: counterexample showing that
  the closed cells $\Delta_{11} = [0, 1]$ and $\Delta_{12} = [1, 2]$ overlap at $x = 1$, causing
  the closed-interval indicator sum to double-count at interior grid points.

## Source correspondence

In `author220226.tex` (`arXiv:2603.11083v1`):
- Definition 1 (`\label{def:def01}`, lines 86–94) vs. Theorem 1 (`\label{thm:composition}`,
  lines 353–362): `softmax_zero_ne_zero`.
- Subsection 2.1 (`\label{eq:cont01}`–`\label{eq:cont03}`, lines 137–154):
  `rawIntegralFormula`, `rawIntegralFormula_counterexample_neg`,
  `rawIntegralFormula_counterexample_zero`.
- Subsection 2.1 (line 136) vs. Section 6 (lines 483–503):
  `closedInterval_overlap_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2603_11083

/-! ### 1. Zero-Weight Boundary Condition vs. Exponential Softmax Family -/

/-- For any parameter matrix $\alpha : \mathrm{Literal} \to \mathrm{Fin}\; m \to \mathbb{R}$, the
exponential softmax weight family of Theorem 1 evaluates to $1/3 \ne 0$ at $\xi = 0$, so no
softmax family satisfies the boundary condition $F_1^j(0) = F_{-1}^j(0) = 0$ of Definition 1. -/
theorem softmax_zero_ne_zero {m : ℕ} (α : Literal → Fin m → ℝ) (j : Fin m) :
    (softmaxWeightFamily α).prob .pos j 0 ≠ 0 ∧
      (softmaxWeightFamily α).prob .neg j 0 ≠ 0 := by
  rw [softmaxWeightFamily_prob_zero, softmaxWeightFamily_prob_zero]
  norm_num

/-! ### 2. Unadjusted Piecewise Integral Probability Formulas -/

/-- Literal probability formulas as written in lines 137–154
(`\label{eq:cont01}`–`\label{eq:cont03}`) of `author220226.tex`, before adjustment. -/
noncomputable def rawIntegralFormula (I : ℝ) : Literal → ℝ
  | .pos => if 0 < I ∧ I ≤ 1 then I else if 1 < I then 1 else 0
  | .neg => if -1 ≤ I ∧ I < 0 then I else if I < -1 then 1 else 0
  | .absent =>
      if 0 < I ∧ I ≤ 1 then 1 - I
      else if -1 ≤ I ∧ I < 0 then 1 - I
      else 0

/-- At $I = -1/2$, the unadjusted negative-literal formula assigns value $-1/2 < 0$. -/
theorem rawIntegralFormula_counterexample_neg :
    rawIntegralFormula (-(1 / 2 : ℝ)) .neg < 0 := by
  unfold rawIntegralFormula
  norm_num

/-- At $I = 0$, the unadjusted formulas assign probability $0$ to all three literals, so their
sum equals $0 \ne 1$. -/
theorem rawIntegralFormula_counterexample_zero :
    ∑ ℓ : Literal, rawIntegralFormula 0 ℓ ≠ 1 := by
  rw [Literal.sum_literal]
  unfold rawIntegralFormula
  norm_num

/-! ### 3. Closed Cell Overlap at Interior Grid Points -/

/-- For $m = 2$ variables and $n = 1$ conjunction with unit weights $\xi_{11} = \xi_{12} = 1$,
the closed intervals $[0, 1]$ and $[1, 2]$ overlap at $x = 1$, so the closed-interval indicator sum
evaluates to $2 \ne 1$ at $x = 1$, whereas `piecewiseConstEncoder` on half-open cells evaluates
to $1$. -/
theorem closedInterval_overlap_counterexample :
    let Z : PDNF 2 1 := ⟨fun _ _ ↦ 1⟩
    (∑ j : Fin 2, (Set.Icc (j : ℝ) ((j : ℝ) + 1)).indicator (fun _ ↦ Z.weights 0 j) 1) = 2 ∧
      piecewiseConstEncoder Z 1 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_two]
    have h0 : (1 : ℝ) ∈ Set.Icc ((0 : Fin 2) : ℝ) (((0 : Fin 2) : ℝ) + 1) := by norm_num
    have h1 : (1 : ℝ) ∈ Set.Icc ((1 : Fin 2) : ℝ) (((1 : Fin 2) : ℝ) + 1) := by norm_num
    rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1]
    norm_num
  · have hmem : (1 : ℝ) ∈ subinterval 2 (0 : Fin 1) (1 : Fin 2) := by
      rw [subinterval_def, Set.mem_Ico]
      norm_num
    exact piecewiseConstEncoder_apply_of_mem _ hmem

end Papers.arxiv_2603_11083
