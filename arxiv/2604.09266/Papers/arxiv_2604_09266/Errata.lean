module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Shobhit Kumar, "The
   second and third Hankel determinants for starlike MA--Minda subclass associated to quadratic
   polynomials", arXiv:2604.09266, https://arxiv.org/abs/2604.09266. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur
public import Papers.arxiv_2604_09266.BernsteinBounds

import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax

/-!
# Formalization Notes Counterexamples for `arXiv:2604.09266`

This module formalizes compiling counterexamples to the three mathematical/typographical
discrepancies identified in `Gen_Bern_Starlike.tex`, each paired
with its sharp repair in the main formalization modules:

1. **Lemma 1 (`\label{lemma2}`, lines 585–599)**: The unconjugated Kwon–Lecko–Sim /
   Libera–Złotkiewicz coefficient formulas fail for general $p \in \mathcal{P}$ without the
   hypothesis $p_1 \in \mathbb{R}$ (`(deriv p 0).im = 0`).
2. **Lemma 2 (`\label{lemma3}`, lines 601–634, Choi–Kim–Sugawa)**:
   - Lines 619–620 print `C ^ 2 - 1` instead of `C ^ (-2 : ℤ) - 1`, refuting the first branch at
     `(A, B, C) = (1, 1 / 2, -1 / 2)` where `z = 0` exceeds the printed formula.
   - Line 628 prints `|A| + |B| + |C|` instead of `|A| + |B| - |C|` in `R(A, B, C)`, refuting the
     equality claim at `(A, B, C) = (1, 6, -1 / 2)` where the true closed-disc maximum is `13 / 2`
     rather than `15 / 2`.
3. **Proof of Theorem 3.2 (lines 1079, 1105, 1127–1128, 1639)**: Equations `(3.12)`–`(3.13)` omit
   the factor `(1 - p₁ ^ 2)` on `x ^ 3`, and the displayed `R₁`, `R₂` expressions print
   `6(1 - t) + 2 p₁²(1 - t) + t` instead of `6 - 7 t + 3 p₁² - 2 t p₁²`, causing `R₁` and `R₂`
   to fall strictly below the true triangle-inequality bounds `h3BoundR1`, `h3BoundR2` at
   `(p₁, x, t) = (1 / 2, 1 / 2, 0)`.

## Main declarations

- `Papers.arxiv_2604_09266.erratum_lemma1_unconjugated_counterexample`: refutation of unconjugated
  Lemma 1 without `(deriv p 0).im = 0`.
- `Papers.arxiv_2604_09266.erratum_lemma2_sq_vs_inv_sq_counterexample`: refutation of the
  `C ^ 2 - 1` branch of Lemma 2 at `(1, 1 / 2, -1 / 2)`.
- `Papers.arxiv_2604_09266.erratum_lemma2_R_plus_C_counterexample`: refutation of the
  `|A| + |B| + |C|` branch of `R(A, B, C)` in Lemma 2 at `(1, 6, -1 / 2)`.
- `Papers.arxiv_2604_09266.paperH_omits_factor_counterexample`: discrepancy between `(3.12)`
  and `h3UpperPoly` at `(1, 1, 0, 0)`.
- `Papers.arxiv_2604_09266.paperR1_underestimates_h3BoundR1`,
  `Papers.arxiv_2604_09266.paperR2_underestimates_h3BoundR2`: strict underestimation of the
  `(3.11)` triangle-inequality upper bounds by the printed `R₁`, `R₂` at `(1 / 2, 1 / 2, 0)`.

## Source correspondence

In `Gen_Bern_Starlike.tex`:
- Lemma 1 (`\label{lemma2}`, lines 585–599):
  `erratum_lemma1_unconjugated_counterexample`.
- Lemma 2 (`\label{lemma3}`, lines 619–620 and 628):
  `erratum_lemma2_sq_vs_inv_sq_counterexample`, `erratum_lemma2_R_plus_C_counterexample`.
- Theorem 3.2 proof (`(3.12)`, `R₁`, `R₂`, lines 1079, 1127–1128, 1639):
  `paperH_omits_factor_counterexample`, `paperR1_underestimates_h3BoundR1`,
  `paperR2_underestimates_h3BoundR2`.
-/

public section

open Complex Metric

namespace Papers.arxiv_2604_09266

/-! ### Erratum 1: Unconjugated Lemma 1 without `p₁ ∈ ℝ` -/

/-- Counterexample showing that the unconjugated fourth-order Carathéodory coefficient formulas
fail for general `p ∈ Complex.IsNormalizedCaratheodory` without `(deriv p 0).im = 0`. -/
theorem erratum_lemma1_unconjugated_counterexample :
    ¬ ∀ p : ℂ → ℂ, IsNormalizedCaratheodory p →
      ∃ γ η ρ : ℂ, ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
        2 * (iteratedDeriv 2 p 0 / 2) = (deriv p 0) ^ 2 + (4 - (deriv p 0) ^ 2) * γ ∧
        4 * (iteratedDeriv 3 p 0 / 6) =
          (deriv p 0) ^ 3 + 2 * (4 - (deriv p 0) ^ 2) * deriv p 0 * γ -
            deriv p 0 * (4 - (deriv p 0) ^ 2) * γ ^ 2 +
            2 * (4 - (deriv p 0) ^ 2) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * η ∧
        8 * (iteratedDeriv 4 p 0 / 24) =
          (deriv p 0) ^ 4 +
            (4 - (deriv p 0) ^ 2) * γ * ((deriv p 0) ^ 2 * (γ ^ 2 - 3 * γ + 3) + 4 * γ) -
            4 * (4 - (deriv p 0) ^ 2) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) *
              (deriv p 0 * (γ - 1) * η + starRingEnd ℂ γ * η ^ 2 -
                ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) := by
  intro h
  refine not_forall_isNormalizedCaratheodory_unconjugated_liberaZlotkiewicz fun p hp ↦ ?_
  obtain ⟨γ, η, _, hγ, hη, _, h2, h3, -⟩ := h p hp
  exact ⟨γ, η, hγ, hη, h2, h3⟩

/-! ### Erratum 2: Print typos in Lemma 2 (`\label{lemma3}`, Choi–Kim–Sugawa) -/

/-- Counterexample refuting the quadratic disc maximum branch condition with `C ^ 2 - 1` in place
of `C ^ (-2 : ℤ) - 1`: at `(A, B, C) = (1, 1 / 2, -1 / 2)`, `A * C < 0`,
`-4 * A * C * (C ^ 2 - 1) ≤ B ^ 2`, and `|B| < 2 * (1 - |C|)` hold, yet
`1 - |A| + B ^ 2 / (4 * (1 - |C|)) = 1 / 8` is strictly less than the value `2` at
`z = 0 ∈ Metric.closedBall 0 1`. -/
theorem erratum_lemma2_sq_vs_inv_sq_counterexample :
    let A : ℝ := 1
    let B : ℝ := 1 / 2
    let C : ℝ := -1 / 2
    let z : ℂ := 0
    z ∈ Metric.closedBall (0 : ℂ) 1 ∧
      A * C < 0 ∧
      -4 * A * C * (C ^ 2 - 1) ≤ B ^ 2 ∧
      |B| < 2 * (1 - |C|) ∧
      1 - |A| + B ^ 2 / (4 * (1 - |C|)) <
        ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
  norm_num

/-- Counterexample refuting the `|A| + |B| + |C|` formula in the third-case maximum functional
`R(A, B, C)`: at `(A, B, C) = (1, 6, -1 / 2)`, all branch hypotheses hold, yet every
`z ∈ Metric.closedBall 0 1` satisfies
`‖A + B * z + C * z ^ 2‖ + 1 - ‖z‖ ^ 2 < |A| + |B| + |C|`. -/
theorem erratum_lemma2_R_plus_C_counterexample :
    let A : ℝ := 1
    let B : ℝ := 6
    let C : ℝ := -1 / 2
    A * C < 0 ∧
      ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) ∧
      min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2 ∧
      |C| * (|B| + 4 * |A|) ≤ |A * B| ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 < |A| + |B| + |C| := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun z hz ↦ ?_⟩
  have hle := norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY 1 6 (-1 / 2) hz
  have hR : choiKimSugawaY 1 6 (-1 / 2) = 13 / 2 := by
    rw [choiKimSugawaY_of_mul_neg_of_otherwise (by norm_num) (by norm_num) (by norm_num),
      choiKimSugawaR_of_le_first (by norm_num)]
    norm_num
  have hsum : |(1 : ℝ)| + |(6 : ℝ)| + |(-1 / 2 : ℝ)| = 15 / 2 := by norm_num
  linarith

/-! ### Erratum 3: Printed `(3.12)` and `R₁`, `R₂` discrepancies in Theorem 3.2 -/

/-- Alternative four-variable polynomial `H(p, x, y, t)` omitting the factor `(1 - p ^ 2)` on
the `x ^ 3` term relative to `h3UpperPoly`. -/
noncomputable def paperH (p x y t : ℝ) : ℝ :=
  (1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3) * p ^ 6 +
    x * ((3 - 2 * t + 21 * t ^ 2) * p ^ 4 * (1 - p ^ 2)) +
    x ^ 2 *
      (p ^ 2 * (1 - p ^ 2) * (9 - p ^ 2 + 2 * t ^ 2 * (23 - 5 * p ^ 2) - t * (3 + 9 * p ^ 2))) +
    x ^ 3 * (3 * (3 + 2 * p ^ 2 + p ^ 4) + 2 * t * (-9 + 4 * p ^ 2 - 4 * p ^ 4)) +
    x ^ 4 * (2 * p ^ 2 * (1 - p ^ 2) ^ 2) +
    y * (4 * (1 - x ^ 2) * p * (1 - p ^ 2) *
      ((2 - 3 * t + 9 * t ^ 2) * p ^ 2 + x ^ 2 * (1 - p ^ 2) +
        x * (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2))) +
    y ^ 2 * (2 * (1 - x ^ 2) * (1 - p ^ 2) *
      (8 * (1 - x ^ 2) * (1 - p ^ 2) + 9 * (x * (1 - p ^ 2) + (1 - t) * p ^ 2) * x)) +
    18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p ^ 2) * (x * (1 - p ^ 2) + (1 - t) * p ^ 2)

/-- Alternative `y = 1` boundary polynomial replacing `6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2`
with `6 * (1 - t) + 2 * p ^ 2 * (1 - t) + t` relative to `h3BoundR1`. -/
noncomputable def paperR1 (p x t : ℝ) : ℝ :=
  p ^ 6 * (1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3) +
    p ^ 4 * (1 - p ^ 2) * (3 - 2 * t + 21 * t ^ 2) * x +
    p ^ 2 * (1 - p ^ 2) * (9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2) *
      x ^ 2 +
    (1 - p ^ 2) * (3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t) *
      x ^ 3 +
    2 * p ^ 2 * (-1 + p ^ 2) ^ 2 * x ^ 4 +
    4 * p * (1 - p ^ 2) * (1 - x ^ 2) *
      (p ^ 2 * (2 - 3 * t + 9 * t ^ 2) + (6 * (1 - t) + 2 * p ^ 2 * (1 - t) + t) * x +
        (1 - p ^ 2) * x ^ 2) +
    2 * (1 - p ^ 2) * (1 - x ^ 2) *
      (9 * x * (p ^ 2 * (1 - t) + (1 - p ^ 2) * x) + 8 * (1 - p ^ 2) * (1 - x ^ 2))

/-- Alternative `y = 0` boundary polynomial replacing `6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2`
with `6 * (1 - t) + 2 * p ^ 2 * (1 - t) + t` relative to `h3BoundR2`. -/
noncomputable def paperR2 (p x t : ℝ) : ℝ :=
  p ^ 6 * (1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3) +
    p ^ 4 * (1 - p ^ 2) * (3 - 2 * t + 21 * t ^ 2) * x +
    p ^ 2 * (1 - p ^ 2) * (9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2) *
      x ^ 2 +
    (1 - p ^ 2) * (3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t) *
      x ^ 3 +
    2 * p ^ 2 * (-1 + p ^ 2) ^ 2 * x ^ 4 +
    18 * (1 - p ^ 2) * (p ^ 2 * (1 - t) + (1 - p ^ 2) * x) * (1 - x ^ 2) +
    4 * p * (1 - p ^ 2) * (1 - x ^ 2) *
      (p ^ 2 * (2 - 3 * t + 9 * t ^ 2) + (6 * (1 - t) + 2 * p ^ 2 * (1 - t) + t) * x +
        (1 - p ^ 2) * x ^ 2)

/-- Separation witnessing the omitted `(1 - p ^ 2)` factor in `paperH`: evaluating at
`(1, 1, 0, 0)` gives `paperH 1 1 0 0 = 19` whereas `h3UpperPoly 1 1 0 0 = 1`. -/
theorem paperH_omits_factor_counterexample :
    paperH 1 1 0 0 = 19 ∧ h3UpperPoly 1 1 0 0 = 1 := by
  constructor
  · rw [paperH]; norm_num
  · rw [h3UpperPoly_apply]; norm_num

/-- Strict underestimation by `paperR1`: at `(1 / 2, 1 / 2, 0)` in `[0, 1]² × [0, 1/2]`,
`h3BoundR1 (1 / 2) (1 / 2) 0 - paperR1 (1 / 2) (1 / 2) 0 = 9 / 64 > 0`. -/
theorem paperR1_underestimates_h3BoundR1 :
    paperR1 (1 / 2) (1 / 2) 0 < h3BoundR1 (1 / 2) (1 / 2) 0 ∧
      h3BoundR1 (1 / 2) (1 / 2) 0 - paperR1 (1 / 2) (1 / 2) 0 = 9 / 64 := by
  rw [paperR1, h3BoundR1_apply, h3ReducedPoly_apply]
  constructor <;> norm_num

/-- Strict underestimation by `paperR2`: at `(1 / 2, 1 / 2, 0)` in `[0, 1]² × [0, 1/2]`,
`h3BoundR2 (1 / 2) (1 / 2) 0 - paperR2 (1 / 2) (1 / 2) 0 = 9 / 64 > 0`. -/
theorem paperR2_underestimates_h3BoundR2 :
    paperR2 (1 / 2) (1 / 2) 0 < h3BoundR2 (1 / 2) (1 / 2) 0 ∧
      h3BoundR2 (1 / 2) (1 / 2) 0 - paperR2 (1 / 2) (1 / 2) 0 = 9 / 64 := by
  rw [paperR2, h3BoundR2_apply, h3ReducedPoly_apply]
  constructor <;> norm_num

end Papers.arxiv_2604_09266
