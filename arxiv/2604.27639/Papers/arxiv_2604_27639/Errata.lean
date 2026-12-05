module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Pach, "How large part of a graph can
   be covered by the neighborhoods of k vertices?", arXiv:2604.27639,
   https://arxiv.org/abs/2604.27639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27639.Calculus

/-!
# Formalization Notes Verification (`arXiv:2604.27639`)

This module formalizes compiling witnesses for the two algebraic/notational discrepancies recorded
in `README.md#formalization-notes` for János Pach, *"How large part of a graph can be covered by
the neighborhoods of $k$ vertices?"* (`arXiv:2604.27639`, dated `2026-04-30`):

1. **Line 250 of `GriffithsProblem.tex` (Proof of Lemma 2, Case 1)**:
   The display writes
   $P(x_0) = \frac{F(\sqrt{c}) - G(c)}{1 - c - x_0} = \sqrt{c} - G(c)$ at $x_0 = 1 - \sqrt{c}$,
   omitting the positive denominator $1 - c - x_0 = \sqrt{c} - c$. Since $0 < c < 1$ implies
   $0 < \sqrt{c} - c < 1$, we have $P(1 - \sqrt{c}) = \frac{\sqrt{c} - G(c)}{\sqrt{c} - c}$, which
   differs strictly from $\sqrt{c} - G(c)$ whenever $G(c) < \sqrt{c}$ (for example at $k = 2$,
   $c = 1/4$, where $P(1/2) = 1/4 \neq 1/16 = \sqrt{c} - G(c)$). Because the omitted denominator is
   strictly positive, the sign conclusion $P(x_0) \ge 0$ under $G(c) \le \sqrt{c}$ remains valid.
2. **Line 98 of `GriffithsProblem.tex` (Theorem 1 display)**:
   The display parenthesizes `(1-(1-c))^k n` instead of `(1-(1-c)^k) n` (which appears in the
   abstract, line 196, line 201, and Lemma 2). For $k = 2$ and $c = 1/4$,
   $(1 - (1 - c))^k = 1/16 \neq 7/16 = 1 - (1 - c)^k$.

## Main declarations

- `Papers.arxiv_2604_27639.pachPPoly_eval_one_sub_sqrt_ne_sub_example`:
  concrete witness ($k = 2$, $c = 1/4$) satisfying all hypotheses of Lemma 2 Case 1 where
  $P(1 - \sqrt{c}) = 1/4 \ne 1/16 = \sqrt{c} - G(c)$.
- `Papers.arxiv_2604_27639.pachPPoly_eval_one_sub_sqrt_ne_sub_of_lt`:
  general strict discrepancy $P(1 - \sqrt{c}) \neq \sqrt{c} - G(c)$ whenever $k \ge 2$,
  $0 < c < 1$, and $G(c) < \sqrt{c}$.
- `Papers.arxiv_2604_27639.literal_main_parenthesization_ne_intended`:
  concrete witness ($k = 2$, $c = 1/4$) distinguishing $(1 - (1 - c))^k$ from $1 - (1 - c)^k$.

## Source correspondence

Corresponds to `README.md#formalization-notes` and
`GriffithsProblem.tex` (lines 98 and 250).
-/

public section

namespace Papers.arxiv_2604_27639

open Polynomial

/-- Concrete witness at $k = 2$ and $c = 1/4$ refuting the denominator-omitted equality
$P(1 - \sqrt{c}) = \sqrt{c} - G(c)$: we have $0 < 1/4 < 1$ and $G(1/4) = 7/16 \le 1/2 = \sqrt{1/4}$,
yet `(pachPPoly 2 (1 / 4)).eval (1 - Real.sqrt (1 / 4)) = 1 / 4` whereas
`Real.sqrt (1 / 4) - pachG 2 (1 / 4) = 1 / 16`. -/
theorem pachPPoly_eval_one_sub_sqrt_ne_sub_example :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧
    pachG 2 (1 / 4) ≤ Real.sqrt (1 / 4) ∧
    (pachPPoly 2 (1 / 4)).eval (1 - Real.sqrt (1 / 4)) = 1 / 4 ∧
    Real.sqrt (1 / 4) - pachG 2 (1 / 4) = 1 / 16 ∧
    (pachPPoly 2 (1 / 4)).eval (1 - Real.sqrt (1 / 4)) ≠
      Real.sqrt (1 / 4) - pachG 2 (1 / 4) := by
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hG : pachG 2 (1 / 4) = 7 / 16 := by
    rw [pachG_def]
    norm_num
  have hP : (pachPPoly 2 (1 / 4)).eval (1 - Real.sqrt (1 / 4)) = 1 / 4 := by
    rw [pachPPoly_eval_one_sub_sqrt (by omega) (by norm_num) (by norm_num), hsqrt, hG]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, hP, ?_, ?_⟩
  · rw [hG, hsqrt]; norm_num
  · rw [hsqrt, hG]; norm_num
  · rw [hP, hsqrt, hG]; norm_num

/-- Strict inequality separating `(pachPPoly k c).eval (1 - √c)` from `√c - pachG k c`: for every
$k \ge 2$ and $0 < c < 1$ with `pachG k c < √c`, we have
`√c - pachG k c < (pachPPoly k c).eval (1 - √c)` because $0 < \sqrt{c} - c < 1$. -/
theorem pachPPoly_eval_one_sub_sqrt_ne_sub_of_lt {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hG : pachG k c < Real.sqrt c) :
    Real.sqrt c - pachG k c < (pachPPoly k c).eval (1 - Real.sqrt c) := by
  rw [pachPPoly_eval_one_sub_sqrt hk hc0 hc1]
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsqrt_lt1 : Real.sqrt c < 1 := by
    calc Real.sqrt c < Real.sqrt 1 := Real.sqrt_lt_sqrt hc0.le hc1
      _ = 1 := Real.sqrt_one
  have hden_pos : 0 < Real.sqrt c - c := by
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
    nlinarith
  have hden_lt1 : Real.sqrt c - c < 1 := by linarith
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Concrete distinction between the parenthesizations `(1 - (1 - c)) ^ k` and `1 - (1 - c) ^ k`:
at $k = 2$ and $c = 1/4$, `(1 - (1 - 1 / 4)) ^ 2 = 1 / 16 < 7 / 16 = 1 - (1 - 1 / 4) ^ 2`. -/
theorem literal_main_parenthesization_ne_intended :
    (1 - (1 - (1 / 4 : ℝ))) ^ 2 = 1 / 16 ∧
    1 - (1 - (1 / 4 : ℝ)) ^ 2 = 7 / 16 ∧
    (1 - (1 - (1 / 4 : ℝ))) ^ 2 < 1 - (1 - (1 / 4 : ℝ)) ^ 2 := by
  norm_num

end Papers.arxiv_2604_27639
