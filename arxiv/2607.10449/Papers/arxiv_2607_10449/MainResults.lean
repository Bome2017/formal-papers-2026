module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Schönfelder, "The 1/3-phenomenon of
   placement probabilities of tilings in the semiregular hexagon", arXiv:2607.10449 (v2),
   https://arxiv.org/abs/2607.10449v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10449.BaseCaseRecurrence
public import Papers.arxiv_2607_10449.ParameterReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $1/3$-Phenomenon, the Center Formula, and All Explicit Instances of Example 1.2

Completes the proof of Krattenthaler's conjectured $1/3$-phenomenon for horizontal lozenge
placement probabilities in the semiregular hexagon $H_{a+2n,b+2n,c+2n}$, establishing the exact
Fulmek--Krattenthaler center formula, **Theorem 1.1**, the combined MacMahon
enumeration formula (`main.tex` line 234), and all eight explicit closed-form evaluations in
Example 1.2 (`main.tex` lines 233--242) of Marcus Schönfelder, *The 1/3-phenomenon of placement
probabilities of tilings in the semiregular hexagon* (`arXiv:2607.10449v2`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2607_10449.placementProb_center_eq`,
  `Papers.arxiv_2607_10449.hasOneThirdShape_placementProb_center`: exact Fulmek--Krattenthaler
  center formula $\mathbb{P}(0,0,0,0,0; n) = \frac{1}{3} - \frac{6n+1}{6(3n+1)}
  \binom{2n}{n}^3 / \binom{6n+2}{3n+1}$ for $n \ge 1$ (`main.tex` lines 238, 846).
- `Papers.arxiv_2607_10449.placementProb_hasOneThirdShape`,
  `Papers.arxiv_2607_10449.exists_ratFunc_placementProb`: **Theorem 1.1** (`\label{1/3}`, the
  $1/3$-phenomenon for all $a, b, c, x, y \in \mathbb{Z}$).
- `Papers.arxiv_2607_10449.exists_ratFunc_card_lozengeTiling_hasHorizAt`: combined Theorem 1.1 +
  MacMahon enumeration formula for tilings of $H_{a+2n,b+2n,c+2n}$ with a fixed horizontal lozenge
  (`main.tex` line 234).
- `Papers.arxiv_2607_10449.placementProb_example_neg1_neg1_0`,
  `Papers.arxiv_2607_10449.placementProb_example_neg1_0_0`,
  `Papers.arxiv_2607_10449.placementProb_example_1_2_1`,
  `Papers.arxiv_2607_10449.placementProb_example_1_1_0_neg1`,
  `Papers.arxiv_2607_10449.placementProb_example_1_1_0_0`,
  `Papers.arxiv_2607_10449.placementProb_example_2_0_1`,
  `Papers.arxiv_2607_10449.placementProb_example_2_1_0`: all remaining explicit evaluations in
  Example 1.2 (`main.tex` lines 233--242).

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`):

- Theorem 1.1 `\label{1/3}` (lines 227--231): `placementProb_hasOneThirdShape`,
  `exists_ratFunc_placementProb`.
- Example 1.2 and MacMahon enumeration consequence (lines 233--242, 846):
  `exists_ratFunc_card_lozengeTiling_hasHorizAt`, `placementProb_example_neg1_neg1_0`,
  `placementProb_example_neg1_0_0`, `placementProb_example_1_2_1`,
  `placementProb_example_1_1_0_neg1`, `placementProb_example_1_1_0_0`,
  `placementProb_example_2_0_1`, `placementProb_center_eq`, `placementProb_example_2_1_0`.

## Formalization notes

None (uses the repaired `sumI_top` recurrences from `HypergeometricShape.lean`).
-/

public section

namespace Papers.arxiv_2607_10449

open Finset Polynomial

/-! ### Concrete Recurrence Stepping Wrappers for Closed-Form Evaluations -/

private theorem step_rel3 {S0 S1 S2 sc C0 C1 C2 D0 N0 D1 N1 D2 N2 : ℚ}
    (hrec : C0 * S0 + C1 * S1 + C2 * S2 = 0)
    (h0 : D0 * S0 = N0 * sc) (h1 : D1 * S1 = N1 * sc)
    (hD0 : D0 ≠ 0) (hD1 : D1 ≠ 0) (hC2 : C2 ≠ 0)
    (hpoly : D1 * D2 * C0 * N0 + D0 * D2 * C1 * N1 + D0 * D1 * C2 * N2 = 0) :
    D2 * S2 = N2 * sc := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hD0 hD1) hC2)
  linear_combination D0 * D1 * D2 * hrec - D1 * D2 * C0 * h0 - D0 * D2 * C1 * h1 - sc * hpoly

private theorem step_sub {S0 S1 S2 sc D0 N0 D1 N1 D2 N2 : ℚ}
    (hrel : S2 = S0 - S1)
    (h0 : D0 * S0 = N0 * sc) (h1 : D1 * S1 = N1 * sc)
    (hD0 : D0 ≠ 0) (hD1 : D1 ≠ 0)
    (hpoly : D2 * (D1 * N0 - D0 * N1) = D0 * D1 * N2) :
    D2 * S2 = N2 * sc := by
  apply mul_left_cancel₀ (mul_ne_zero hD0 hD1)
  rw [hrel]
  linear_combination D1 * D2 * h0 - D0 * D2 * h1 + sc * hpoly

private theorem relI_a_up (a b c : ℕ) (a0 a1 a2 b0 c0 x y : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (ha2 : a2 = (a : ℤ) + 2)
    (hb : b0 = b) (hc : c0 = c) (n : ℕ) :
    (((a : ℚ) + b + c + 6 * n) * (a + b + 2 * n - x)) * sumI_top a0 b0 c0 x y n +
      (-1 - 3 * (a : ℚ) - 2 * a ^ 2 - 2 * b - 2 * a * b - c - 2 * a * c - b * c -
        10 * n - 12 * a * n - 4 * b * n - 4 * c * n - 12 * n ^ 2 +
        x + a * x + c * x + 4 * n * x + a * (y + 1) + b * (y + 1) +
        4 * n * (y + 1)) * sumI_top a1 b0 c0 x y n +
      ((1 + (a : ℚ) + 2 * n) * (2 + a + c + 2 * n - (y + 1))) *
        sumI_top a2 b0 c0 x y n = 0 := by
  subst ha0; subst ha1; subst ha2; subst hb; subst hc
  have h := repaired_arec_sumI_top (a := a) (b := b) (c := c) x y n
  push_cast at h ⊢; linear_combination h

private theorem relI_b_up (a b c : ℕ) (a0 a1 b0 b1 c0 x y : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (hb0 : b0 = b) (hb1 : b1 = (b : ℤ) + 1)
    (hc : c0 = c) (n : ℕ) :
    (-(((a : ℚ) + b + c + 6 * n) * (a + b + 2 * n - x))) * sumI_top a0 b0 c0 x y n +
      (((a : ℚ) + 2 * n) * (a + c + 2 * n - y)) * sumI_top a1 b0 c0 x y n +
      (((b : ℚ) + 2 * n) * (b + 2 * n - x + y + 1)) * sumI_top a0 b1 c0 x y n = 0 := by
  subst ha0; subst ha1; subst hb0; subst hb1; subst hc
  have h := recIb_sumI_top (a := a) (b := b) (c := c) x y n
  push_cast at h ⊢; linear_combination -h

private theorem relI_c_up (a b c : ℕ) (a0 a1 b0 b1 c0 c1 x y0 y1 : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (hb0 : b0 = b) (hb1 : b1 = (b : ℤ) + 1)
    (hc0 : c0 = c) (hc1 : c1 = (c : ℤ) + 1) (hy : y1 = y0 + 1) (n : ℕ) :
    ((a : ℚ) + b + c + 6 * n + 1) * sumI_top a0 b1 c0 x y0 n +
      (-((a : ℚ) + c + 4 * n + 1)) * sumI_top a1 b1 c0 x y0 n +
      ((c : ℚ) + 2 * n + 1) * sumI_top a1 b0 c1 x y1 n = 0 := by
  subst ha0; subst ha1; subst hb0; subst hb1; subst hc0; subst hc1; subst hy
  have h := recIc_sumI_top (a := a) (b := b) (c := c) x y0 n
  push_cast at h ⊢; linear_combination h

private theorem relI_x_up (a b c : ℕ) (a0 a1 b0 c0 x0 x1 y : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (hb : b0 = b) (hc : c0 = c)
    (hx : x1 = x0 + 1) (n : ℕ) :
    let A : ℚ := a + 2 * n
    let S : ℚ := a + b + c + 6 * n
    let R : ℚ := a + c + 2 * n - y
    let M : ℚ := a + c + 4 * n + x0 - y
    let L : ℚ := a + c + 4 * n + 1
    let Ku : ℚ := -(a + b + 2 * n - x0 - 1)
    (S * (-M * L + A * S + A * R + S * R + Ku * M)) * sumI_top a0 b0 c0 x0 y n +
      (-(A * S * R)) * sumI_top a1 b0 c0 x0 y n +
      (S * (a + b + 2 * n - x0 - 1) * (x0 + 2 * n)) * sumI_top a0 b0 c0 x1 y n = 0 := by
  subst ha0; subst ha1; subst hb; subst hc; subst hx; dsimp only
  have h := recIx_sumI_top (a := a) (b := b) (c := c) x0 y n
  dsimp only at h
  push_cast at h ⊢; linear_combination h

private theorem relI_x2_up (a b c : ℕ) (a0 b0 c0 x0 x1 x2 y : ℤ)
    (ha : a0 = a) (hb : b0 = b) (hc : c0 = c) (hx1 : x1 = x0 + 1) (hx2 : x2 = x0 + 2)
    (n : ℕ) :
    ((2 * (n : ℚ) + x0) * (1 + c + 2 * n + x0 - (y + 1)) *
        (-1 + b + 2 * n - x0 + (y + 1))) * sumI_top a0 b0 c0 x0 y n +
      ((2 * (n : ℚ) + x0) * (3 - a - 2 * b + c - b * c + 2 * n - 4 * b * n - 4 * n ^ 2 +
        5 * x0 - a * x0 - 2 * b * x0 + c * x0 + 2 * x0 ^ 2 - 2 * (y + 1) + a * (y + 1) +
        b * (y + 1) - 2 * x0 * (y + 1))) * sumI_top a0 b0 c0 x1 y n +
      ((2 * (n : ℚ) + x0) * (-2 + a + b + 2 * n - x0) * (1 + 2 * n + x0)) *
        sumI_top a0 b0 c0 x2 y n = 0 := by
  subst ha; subst hb; subst hc; subst hx1; subst hx2
  have h := recIx2_sumI_top (a := a) (b := b) (c := c) x0 y n
  push_cast at h ⊢; linear_combination h

private theorem relI_y2_down (a b c : ℕ) (a0 b0 c0 x y0 y1 y2 : ℤ)
    (ha : a0 = a) (hb : b0 = b) (hc : c0 = c) (hy1 : y1 = y0 + 1) (hy2 : y2 = y0 + 2)
    (n : ℕ) :
    ((x + 2 * (n : ℚ) - 2) * (-1 + c + 2 * n + x - (y0 + 1)) *
        (1 + b + 2 * n - x + (y0 + 1))) * sumI_top a0 b0 c0 x y2 n +
      ((x + 2 * (n : ℚ) - 2) * (1 - a - c - b * c - 2 * n - 4 * c * n - 4 * n ^ 2 -
        x + a * x + c * x + 2 * (y0 + 1) - a * (y0 + 1) + b * (y0 + 1) - 2 * c * (y0 + 1) -
        2 * x * (y0 + 1) + 2 * (y0 + 1) ^ 2)) * sumI_top a0 b0 c0 x y1 n +
      ((x + 2 * (n : ℚ) - 2) * (a + c + 2 * n - (y0 + 1)) * (2 * n + (y0 + 1))) *
        sumI_top a0 b0 c0 x y0 n = 0 := by
  subst ha; subst hb; subst hc; subst hy1; subst hy2
  have h := recIy2_sumI_top (a := a) (b := b) (c := c) x y0 n
  push_cast at h ⊢; linear_combination h

private theorem relI_y_up (a b c x0 x1 y0 y1 : ℤ) (hx : x0 = x1 - 1) (hy : y0 = y1 - 1)
    (n : ℕ) :
    sumI_top a b c x1 y1 n = sumI_top a b c x1 y0 n - sumI_top a b c x0 y0 n := by
  subst hx; subst hy
  linear_combination -(recIy_sumI_top a b c x1 y1 n)

private theorem relI_x_down (a b c x0 x1 y0 y1 : ℤ) (hx : x0 = x1 - 1) (hy : y0 = y1 - 1)
    (n : ℕ) :
    sumI_top a b c x0 y0 n = sumI_top a b c x1 y0 n - sumI_top a b c x1 y1 n := by
  subst hx; subst hy
  exact (recIy_sumI_top a b c x1 y1 n).symm

private theorem relF_a_up (a b c : ℕ) (a0 a1 a2 b0 c0 x y : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (ha2 : a2 = (a : ℤ) + 2)
    (hb : b0 = b) (hc : c0 = c) (n : ℕ) :
    (((a : ℚ) + 2 * n) * (-1 + a + c + 2 * n - y)) * sumF_top a0 b0 c0 x y n +
      (-(a : ℚ) - 2 * a ^ 2 - 2 * a * b - c - 2 * a * c - b * c - 2 * n - 12 * a * n -
        4 * b * n - 4 * c * n - 12 * n ^ 2 + a * x + c * x + 4 * n * x +
        y + a * y + b * y + 4 * n * y) * sumF_top a1 b0 c0 x y n +
      ((1 + (a : ℚ) + b + c + 6 * n) * (1 + a + b + 2 * n - x)) *
        sumF_top a2 b0 c0 x y n = 0 := by
  subst ha0; subst ha1; subst ha2; subst hb; subst hc
  have h := recFa_sumF_top (a := a) (b := b) (c := c) x y n
  push_cast at h ⊢; linear_combination h

private theorem relF_a_down (a b c : ℕ) (a0 a1 a2 b0 c0 x y : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (ha2 : a2 = (a : ℤ) + 2)
    (hb : b0 = b) (hc : c0 = c) (n : ℕ) :
    ((1 + (a : ℚ) + b + c + 6 * n) * (1 + a + b + 2 * n - x)) *
        sumF_top a2 b0 c0 x y n +
      (-(a : ℚ) - 2 * a ^ 2 - 2 * a * b - c - 2 * a * c - b * c - 2 * n - 12 * a * n -
        4 * b * n - 4 * c * n - 12 * n ^ 2 + a * x + c * x + 4 * n * x +
        y + a * y + b * y + 4 * n * y) * sumF_top a1 b0 c0 x y n +
      (((a : ℚ) + 2 * n) * (-1 + a + c + 2 * n - y)) * sumF_top a0 b0 c0 x y n = 0 := by
  subst ha0; subst ha1; subst ha2; subst hb; subst hc
  have h := recFa_sumF_top (a := a) (b := b) (c := c) x y n
  push_cast at h ⊢; linear_combination h

private theorem relF_b_up (a b c : ℕ) (a0 a1 b0 b1 c0 c1 x0 x1 y : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (hb0 : b0 = b) (hb1 : b1 = (b : ℤ) + 1)
    (hc0 : c0 = c) (hc1 : c1 = (c : ℤ) + 1) (hx : x1 = x0 + 1) (n : ℕ) :
    ((a : ℚ) + 2 * n) * sumF_top a0 b0 c1 x0 y n +
      (-((a : ℚ) + b + 4 * n + 1)) * sumF_top a1 b0 c1 x0 y n +
      ((b : ℚ) + 2 * n + 1) * sumF_top a1 b1 c0 x1 y n = 0 := by
  subst ha0; subst ha1; subst hb0; subst hb1; subst hc0; subst hc1; subst hx
  have h := recFb_sumF_top (a := a) (b := b) (c := c) x0 y n
  push_cast at h ⊢; linear_combination h

private theorem relF_c_up (a b c : ℕ) (a0 a1 b0 c0 c1 x y : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (hb : b0 = b)
    (hc0 : c0 = c) (hc1 : c1 = (c : ℤ) + 1) (n : ℕ) :
    (-(((a : ℚ) + 2 * n) * (b + c + 4 * n + 1) * (a + c + 2 * n - y - 1))) *
        sumF_top a0 b0 c0 x y n +
      (((b : ℚ) + c + 4 * n + 1) * (a + 2 * n) * (a + b + 2 * n - x)) *
        sumF_top a1 b0 c0 x y n +
      (((a : ℚ) + 2 * n) * (c + 2 * n) * (c + 2 * n + x - y)) *
        sumF_top a0 b0 c1 x y n = 0 := by
  subst ha0; subst ha1; subst hb; subst hc0; subst hc1
  have h := recFc_sumF_top (a := a) (b := b) (c := c) x y n
  push_cast at h ⊢; linear_combination -h

private theorem relF_y_up (a b c : ℕ) (a0 a1 b0 c0 x y0 y1 : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (hb : b0 = b) (hc : c0 = c)
    (hy : y1 = y0 + 1) (n : ℕ) :
    let A : ℚ := a + 2 * n
    let M : ℚ := a + b + 4 * n + 1 - x + y0
    let L : ℚ := a + b + 4 * n + 1
    let R : ℚ := a + b + 2 * n - x
    let S : ℚ := a + b + c + 6 * n
    let Ku : ℚ := -(a + c + 2 * n - y0 - 2)
    (A * (-M * L + A * R + A * S + R * S + Ku * M)) * sumF_top a0 b0 c0 x y0 n +
      (-(A * R * S)) * sumF_top a1 b0 c0 x y0 n +
      (A * (a + c + 2 * n - y0 - 2) * (2 * n + y0 + 1)) *
        sumF_top a0 b0 c0 x y1 n = 0 := by
  subst ha0; subst ha1; subst hb; subst hc; subst hy; dsimp only
  have h := recFy_sumF_top (a := a) (b := b) (c := c) x y0 n
  dsimp only at h
  push_cast at h ⊢; linear_combination h

private theorem relF_x2_down (a b c : ℕ) (a0 b0 c0 x0 x1 x2 y : ℤ)
    (ha : a0 = a) (hb : b0 = b) (hc : c0 = c) (hx1 : x1 = x0 + 1) (hx2 : x2 = x0 + 2)
    (n : ℕ) :
    ((2 * (n : ℚ) + y - 1) * (1 + c + 2 * n + x0 - y) * (-1 + b + 2 * n - x0 + y)) *
        sumF_top a0 b0 c0 x2 y n +
      ((2 * (n : ℚ) + y - 1) * (2 - a - 2 * b + c - b * c - 2 * n - 4 * b * n -
        4 * n ^ 2 + 4 * x0 - a * x0 - 2 * b * x0 + c * x0 + 2 * x0 ^ 2 - 3 * y +
        a * y + b * y - 2 * x0 * y)) * sumF_top a0 b0 c0 x1 y n +
      ((2 * (n : ℚ) + y - 1) * (-1 + a + b + 2 * n - x0) * (1 + 2 * n + x0)) *
        sumF_top a0 b0 c0 x0 y n = 0 := by
  subst ha; subst hb; subst hc; subst hx1; subst hx2
  have h := recFx2_sumF_top (a := a) (b := b) (c := c) x0 y n
  push_cast at h ⊢; linear_combination h

private theorem relF_y2_down (a b c : ℕ) (a0 b0 c0 x y0 y1 y2 : ℤ)
    (ha : a0 = a) (hb : b0 = b) (hc : c0 = c) (hy1 : y1 = y0 + 1) (hy2 : y2 = y0 + 2)
    (n : ℕ) :
    ((1 + 2 * (n : ℚ) + y0) * (-3 + a + c + 2 * n - y0) * (2 + 2 * n + y0)) *
        sumF_top a0 b0 c0 x y2 n +
      ((1 + 2 * (n : ℚ) + y0) * (6 - a + 2 * b - 3 * c - b * c + 2 * n - 4 * c * n -
        4 * n ^ 2 - 4 * x + a * x + c * x + 7 * y0 - a * y0 + b * y0 - 2 * c * y0 -
        2 * x * y0 + 2 * y0 ^ 2)) * sumF_top a0 b0 c0 x y1 n +
      ((1 + 2 * (n : ℚ) + y0) * (-1 + c + 2 * n + x - y0) * (1 + b + 2 * n - x + y0)) *
        sumF_top a0 b0 c0 x y0 n = 0 := by
  subst ha; subst hb; subst hc; subst hy1; subst hy2
  have h := recFy2_sumF_top (a := a) (b := b) (c := c) x y0 n
  push_cast at h ⊢; linear_combination h

private theorem relF_x_up (a b c : ℕ) (a0 b0 c0 x0 x1 y0 y1 : ℤ)
    (ha : a0 = a) (hb : b0 = b) (hc : c0 = c) (hx : x1 = x0 + 1) (hy : y1 = y0 + 1)
    (n : ℕ) :
    sumF_top a0 b0 c0 x1 y1 n = sumF_top a0 b0 c0 x0 y1 n - sumF_top a0 b0 c0 x0 y0 n := by
  subst ha; subst hb; subst hc; subst hx; subst hy
  linear_combination -(recFx_sumF_top (a := a) (b := b) (c := c) x0 y0 n)

private theorem relF_y_down (a b c : ℕ) (a0 b0 c0 x0 x1 y0 y1 : ℤ)
    (ha : a0 = a) (hb : b0 = b) (hc : c0 = c) (hx : x1 = x0 + 1) (hy : y1 = y0 + 1)
    (n : ℕ) :
    sumF_top a0 b0 c0 x0 y0 n = sumF_top a0 b0 c0 x0 y1 n - sumF_top a0 b0 c0 x1 y1 n := by
  subst ha; subst hb; subst hc; subst hx; subst hy
  linear_combination -(recFx_sumF_top (a := a) (b := b) (c := c) x0 y0 n)

/-! ### Prefactor Scaling and Product-Step Clearing Lemmas -/

private noncomputable def pref0 (n : ℕ) : ℚ :=
  (Nat.factorial (2 * n) : ℚ) / pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (2 * n)

private theorem pref0_mul_scaleI_mul_scaleF (n : ℕ) :
    pref0 n * scaleI n * scaleF n = binomScale n := by
  dsimp only [pref0]
  have hp : pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (2 * n) =
      (Nat.factorial (4 * n) : ℚ) / (Nat.factorial (2 * n) : ℚ) := by
    rw [show ((2 * (n : ℤ) + 1 : ℤ) : ℚ) = ((2 * n + 1 : ℕ) : ℚ) by push_cast; ring,
      pochhammerQ_natCast_eq_div_factorial (by omega),
      show 2 * n + 1 - 1 = 2 * n by omega, show 2 * n + 1 + 2 * n - 1 = 4 * n by omega]
  rw [hp, scaleI_def, scaleF_def, binomScale_eq_factorials]
  have hf2 : (Nat.factorial (2 * n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : (Nat.factorial (4 * n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf6 : (Nat.factorial (6 * n + 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf2, hf4, hfn, hf6]
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private theorem prefactor_b1_c0_rel (n : ℕ) :
    (4 * (n : ℚ) + 1) *
        ((Nat.factorial (2 * n) : ℚ) / pochhammerQ ((1 + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (2 * n)) =
      (2 * (n : ℚ) + 1) * pref0 n := by
  dsimp only [pref0]
  have hp := pochhammerQ_succ_left ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (2 * n)
  rw [show ((2 * (n : ℤ) + 1 : ℤ) : ℚ) + 1 = ((1 + 2 * (n : ℤ) + 1 : ℤ) : ℚ) by push_cast; ring,
    show ((2 * (n : ℤ) + 1 : ℤ) : ℚ) + ((2 * n : ℕ) : ℚ) = 4 * (n : ℚ) + 1 by push_cast; ring]
    at hp
  have h1 : pochhammerQ ((1 + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (2 * n) ≠ 0 :=
    pochhammerQ_ne_zero_of_pos (by positivity) _
  have h2 : pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (2 * n) ≠ 0 :=
    pochhammerQ_ne_zero_of_pos (by positivity) _
  field_simp [h1, h2]
  push_cast at hp ⊢
  linear_combination -hp

private theorem prefactor_b0_c1_rel (n : ℕ) :
    (4 * (n : ℚ) + 1) *
        ((Nat.factorial (1 + 2 * n) : ℚ) / pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (1 + 2 * n)) =
      (2 * (n : ℚ) + 1) * pref0 n := by
  dsimp only [pref0]
  rw [show 1 + 2 * n = 2 * n + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
    pochhammerQ_succ_right, show ((2 * (n : ℤ) + 1 : ℤ) : ℚ) + ((2 * n : ℕ) : ℚ) =
      4 * (n : ℚ) + 1 by push_cast; ring,
    show ((2 * n + 1 : ℕ) : ℚ) = 2 * (n : ℚ) + 1 by push_cast; ring]
  have h2 : pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (2 * n) ≠ 0 :=
    pochhammerQ_ne_zero_of_pos (by positivity) _
  have h3 : (4 * (n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [h2, h3]

private theorem eval_prod_step {P1 P0 raw p sI sF scI scF B cp cr DI NI DF NF : ℚ}
    (hstep : P1 - P0 = raw * sI * sF)
    (hraw : cp * raw = cr * p)
    (hI : DI * sI = NI * scI)
    (hF : DF * sF = NF * scF)
    (hB : p * scI * scF = B) :
    (cp * DI * DF) * (P1 - P0) = (cr * NI * NF) * B := by
  linear_combination
    cp * DI * DF * hstep +
    DI * DF * sI * sF * hraw +
    cr * p * DF * sF * hI +
    cr * p * NI * scI * hF +
    cr * NI * NF * hB

private theorem six_mul_third_add_div {Q num B : ℚ} (hQ : Q ≠ 0) :
    (6 * Q) * (1 / 3 + (num / (6 * Q)) * B) = 2 * Q + num * B := by
  have h6 : (6 * Q) ≠ 0 := mul_ne_zero (by norm_num) hQ
  field_simp [h6]; ring

/-! ### Closed-Form Tables of `sumI_top` and `sumF_top` for All Examples -/

private theorem sumI_examples_m1 (m : ℕ) :
    (24 + 18 * (m : ℚ)) * sumI_top 0 0 0 0 (-1) (m + 1) = (1 : ℚ) * scaleI (m + 1) ∧
    sumI_top 1 0 0 0 (-1) (m + 1) = 0 ∧
    (8 + 6 * (m : ℚ)) * sumI_top 1 1 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) ∧
    (24 + 34 * (m : ℚ) + 12 * (m : ℚ) ^ 2) * sumI_top 1 0 1 0 1 (m + 1) =
      (-5 - 4 * (m : ℚ)) * scaleI (m + 1) ∧
    sumI_top 1 0 0 1 1 (m + 1) = 0 ∧
    (8 + 6 * (m : ℚ)) * sumI_top 1 0 0 1 (-1) (m + 1) = (-1 : ℚ) * scaleI (m + 1) ∧
    sumI_top 2 1 0 3 (-1) (m + 1) = 0 ∧
    (8 + 6 * (m : ℚ)) * sumI_top 1 1 0 1 (-1) (m + 1) = (-1 : ℚ) * scaleI (m + 1) ∧
    (16 + 52 * (m : ℚ) + 46 * (m : ℚ) ^ 2 + 12 * (m : ℚ) ^ 3) *
      sumI_top 1 1 0 1 (-2) (m + 1) =
      (4 + 5 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * scaleI (m + 1) := by
  have h0 : (24 + 18 * (m : ℚ)) * sumI_top 0 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) := by
    have h := sumI_top_zero_eq (n := m + 1) (by omega)
    have hne : (6 * (3 * ((m + 1 : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
    field_simp [hne] at h; push_cast at h ⊢; linear_combination h
  have h1 : (8 + 6 * (m : ℚ)) * sumI_top 1 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) := by
    have h := sumI_top_one_eq (n := m + 1) (by omega)
    have hne : (2 * (3 * ((m + 1 : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
    field_simp [hne] at h; push_cast at h ⊢; linear_combination h
  have h2 : (24 + 34 * (m : ℚ) + 12 * (m : ℚ) ^ 2) * sumI_top 2 0 0 0 0 (m + 1) =
      (-5 - 4 * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_a_up 0 0 0 0 1 2 0 0 0 0 rfl rfl rfl rfl rfl (m + 1)) h0 h1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h3 : (24 + 40 * (m : ℚ) + 22 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) *
      sumI_top 3 0 0 0 0 (m + 1) = (-7 - 8 * (m : ℚ) - 2 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_a_up 1 0 0 1 2 3 0 0 0 0 rfl rfl rfl rfl rfl (m + 1)) h1 h2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have hb0 : (1 : ℚ) * sumI_top 0 1 0 0 0 (m + 1) = (0 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_b_up 0 0 0 0 1 0 1 0 0 0 rfl rfl rfl rfl rfl (m + 1)) h0 h1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have hb1 : (8 + 6 * (m : ℚ)) * sumI_top 1 1 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_b_up 1 0 0 1 2 0 1 0 0 0 rfl rfl rfl rfl rfl (m + 1)) h1 h2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have hb2 : (3 + 2 * (m : ℚ)) * sumI_top 2 1 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_b_up 2 0 0 2 3 0 1 0 0 0 rfl rfl rfl rfl rfl (m + 1)) h2 h3
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have hb3 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 3 1 0 0 0 (m + 1) =
      (-5 - 2 * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_a_up 1 1 0 1 2 3 1 0 0 0 rfl rfl rfl rfl rfl (m + 1)) hb1 hb2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have hc1 : (24 + 34 * (m : ℚ) + 12 * (m : ℚ) ^ 2) * sumI_top 1 0 1 0 1 (m + 1) =
      (-5 - 4 * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_c_up 0 0 0 0 1 0 1 0 1 0 0 1 rfl rfl rfl rfl rfl rfl rfl (m + 1)) hb0 hb1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have hx0 : (12 + 33 * (m : ℚ) + 18 * (m : ℚ) ^ 2) * sumI_top 0 0 0 1 0 (m + 1) =
      (-2 - 2 * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_x_up 0 0 0 0 1 0 0 0 1 0 rfl rfl rfl rfl rfl (m + 1)) h0 h1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have hx1 : (8 + 6 * (m : ℚ)) * sumI_top 1 0 0 1 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_x_up 1 0 0 1 2 0 0 0 1 0 rfl rfl rfl rfl rfl (m + 1)) h1 h2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have hy1_0 : (24 + 66 * (m : ℚ) + 36 * (m : ℚ) ^ 2) * sumI_top 0 0 0 1 1 (m + 1) =
      (-3 - 2 * (m : ℚ)) * scaleI (m + 1) :=
    step_sub (relI_y_up 0 0 0 0 1 0 1 rfl rfl (m + 1)) hx0 h0
      (by positivity) (by positivity) (by ring)
  have hy1_1 : (1 : ℚ) * sumI_top 1 0 0 1 1 (m + 1) = (0 : ℚ) * scaleI (m + 1) :=
    step_sub (relI_y_up 1 0 0 0 1 0 1 rfl rfl (m + 1)) hx1 h1
      (by positivity) (by positivity) (by ring)
  have hyn1_0 : (24 + 66 * (m : ℚ) + 36 * (m : ℚ) ^ 2) * sumI_top 0 0 0 1 (-1) (m + 1) =
      (-3 - 2 * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_y2_down 0 0 0 0 0 0 1 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) hy1_0 hx0
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have hyn1_1 : (8 + 6 * (m : ℚ)) * sumI_top 1 0 0 1 (-1) (m + 1) =
      (-1 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_y2_down 1 0 0 1 0 0 1 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) hy1_1 hx1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h0_yn1 : (24 + 18 * (m : ℚ)) * sumI_top 0 0 0 0 (-1) (m + 1) =
      (1 : ℚ) * scaleI (m + 1) :=
    step_sub (relI_x_down 0 0 0 0 1 (-1) 0 rfl rfl (m + 1)) hyn1_0 hx0
      (by positivity) (by positivity) (by ring)
  have h1_yn1 : (1 : ℚ) * sumI_top 1 0 0 0 (-1) (m + 1) = (0 : ℚ) * scaleI (m + 1) :=
    step_sub (relI_x_down 1 0 0 0 1 (-1) 0 rfl rfl (m + 1)) hyn1_1 hx1
      (by positivity) (by positivity) (by ring)
  have h11_x1 : (4 + 3 * (m : ℚ)) * sumI_top 1 1 0 1 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_x_up 1 1 0 1 2 1 0 0 1 0 rfl rfl rfl rfl rfl (m + 1)) hb1 hb2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h11_11 : (8 + 6 * (m : ℚ)) * sumI_top 1 1 0 1 1 (m + 1) = (-1 : ℚ) * scaleI (m + 1) :=
    step_sub (relI_y_up 1 1 0 0 1 0 1 rfl rfl (m + 1)) h11_x1 hb1
      (by positivity) (by positivity) (by ring)
  have h11_1n1 : (8 + 6 * (m : ℚ)) * sumI_top 1 1 0 1 (-1) (m + 1) =
      (-1 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_y2_down 1 1 0 1 1 0 1 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) h11_11 h11_x1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h11_1n2 : (16 + 52 * (m : ℚ) + 46 * (m : ℚ) ^ 2 + 12 * (m : ℚ) ^ 3) *
      sumI_top 1 1 0 1 (-2) (m + 1) =
      (4 + 5 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_y2_down 1 1 0 1 1 0 1 (-2) (-1) 0 rfl rfl rfl rfl rfl (m + 1))
      h11_x1 h11_1n1 (by positivity) (by positivity) (by push_cast; ring_nf; positivity)
      (by push_cast; ring)
  have h21_x1 : (3 + 2 * (m : ℚ)) * sumI_top 2 1 0 1 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_x_up 2 1 0 2 3 1 0 0 1 0 rfl rfl rfl rfl rfl (m + 1)) hb2 hb3
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h21_x2 : (1 : ℚ) * sumI_top 2 1 0 2 0 (m + 1) = (0 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_x2_up 2 1 0 2 1 0 0 1 2 0 rfl rfl rfl rfl rfl (m + 1)) hb2 h21_x1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h21_x3 : (4 + 2 * (m : ℚ)) * sumI_top 2 1 0 3 0 (m + 1) = (1 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_x2_up 2 1 0 2 1 0 1 2 3 0 rfl rfl rfl rfl rfl (m + 1)) h21_x1 h21_x2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h21_x4 : (2 + 5 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 2 1 0 4 0 (m + 1) =
      (m : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_x2_up 2 1 0 2 1 0 2 3 4 0 rfl rfl rfl rfl rfl (m + 1)) h21_x2 h21_x3
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h21_41 : (4 + 10 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * sumI_top 2 1 0 4 1 (m + 1) =
      (-1 : ℚ) * scaleI (m + 1) :=
    step_sub (relI_y_up 2 1 0 3 4 0 1 rfl rfl (m + 1)) h21_x4 h21_x3
      (by positivity) (by positivity) (by ring)
  have h21_4n1 : (2 + 5 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 2 1 0 4 (-1) (m + 1) =
      (m : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_y2_down 2 1 0 2 1 0 4 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) h21_41 h21_x4
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h21_3n1 : (1 : ℚ) * sumI_top 2 1 0 3 (-1) (m + 1) = (0 : ℚ) * scaleI (m + 1) :=
    step_sub (relI_x_down 2 1 0 3 4 (-1) 0 rfl rfl (m + 1)) h21_4n1 h21_x4
      (by positivity) (by positivity) (by ring)
  exact ⟨h0_yn1, by simpa using h1_yn1, hb1, hc1, by simpa using hy1_1, hyn1_1,
    by simpa using h21_3n1, h11_1n1, h11_1n2⟩

private theorem sumI_ex8_m2 (m : ℕ) :
    (126 + 180 * (m : ℚ) + 82 * (m : ℚ) ^ 2 + 12 * (m : ℚ) ^ 3) *
      sumI_top 1 1 0 (-1) (-3) (m + 2) =
      (-10 - 9 * (m : ℚ) - 2 * (m : ℚ) ^ 2) * scaleI (m + 2) := by
  have h_1n1 : (14 + 6 * (m : ℚ)) * sumI_top 1 1 0 1 (-1) (m + 2) =
      (-1 : ℚ) * scaleI (m + 2) := by
    have h := (sumI_examples_m1 (m + 1)).2.2.2.2.2.2.2.1; push_cast at h ⊢; linear_combination h
  have h_1n2 : (126 + 180 * (m : ℚ) + 82 * (m : ℚ) ^ 2 + 12 * (m : ℚ) ^ 3) *
      sumI_top 1 1 0 1 (-2) (m + 2) =
      (11 + 9 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * scaleI (m + 2) := by
    have h := (sumI_examples_m1 (m + 1)).2.2.2.2.2.2.2.2; push_cast at h ⊢; linear_combination h
  have h_1n3 : (126 + 180 * (m : ℚ) + 82 * (m : ℚ) ^ 2 + 12 * (m : ℚ) ^ 3) *
      sumI_top 1 1 0 1 (-3) (m + 2) =
      (21 + 18 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * scaleI (m + 2) :=
    step_rel3 (relI_y2_down 1 1 0 1 1 0 1 (-3) (-2) (-1) rfl rfl rfl rfl rfl (m + 2)) h_1n1 h_1n2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have h_0n2 : (63 + 90 * (m : ℚ) + 41 * (m : ℚ) ^ 2 + 6 * (m : ℚ) ^ 3) *
      sumI_top 1 1 0 0 (-2) (m + 2) =
      (10 + 9 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * scaleI (m + 2) :=
    step_sub (relI_x_down 1 1 0 0 1 (-2) (-1) rfl rfl (m + 2)) h_1n2 h_1n1
      (by positivity) (by positivity) (by ring)
  have h_0n3 : (126 + 180 * (m : ℚ) + 82 * (m : ℚ) ^ 2 + 12 * (m : ℚ) ^ 3) *
      sumI_top 1 1 0 0 (-3) (m + 2) =
      (10 + 9 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * scaleI (m + 2) :=
    step_sub (relI_x_down 1 1 0 0 1 (-3) (-2) rfl rfl (m + 2)) h_1n3 h_1n2
      (by positivity) (by positivity) (by ring)
  exact step_sub (relI_x_down 1 1 0 (-1) 0 (-3) (-2) rfl rfl (m + 2)) h_0n3 h_0n2
    (by positivity) (by positivity) (by ring)

private theorem sumF_part1_m1 (m : ℕ) :
    (1 + 2 * (m : ℚ)) * sumF_top 0 0 0 0 0 (m + 1) =
      (-28 - 52 * (m : ℚ) - 24 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 1 0 0 0 0 (m + 1) = (-7 - 6 * (m : ℚ)) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 2 0 0 0 0 (m + 1) = (-2 - 2 * (m : ℚ)) * scaleF (m + 1) ∧
    (2 + (m : ℚ)) * sumF_top 3 0 0 0 0 (m + 1) = (-1 - (m : ℚ)) * scaleF (m + 1) ∧
    (6 + 3 * (m : ℚ)) * sumF_top 4 0 0 0 0 (m + 1) =
      (2 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    sumF_top 1 0 0 1 0 (m + 1) = 0 ∧
    (1 : ℚ) * sumF_top 0 0 0 0 (-1) (m + 1) = (-7 - 6 * (m : ℚ)) * scaleF (m + 1) ∧
    sumF_top 1 0 0 (-1) (-1) (m + 1) = 0 ∧
    (1 + 2 * (m : ℚ)) * sumF_top 1 0 0 1 (-1) (m + 1) =
      (-14 - 26 * (m : ℚ) - 12 * (m : ℚ) ^ 2) * scaleF (m + 1) := by
  have f0 : (1 + 2 * (m : ℚ)) * sumF_top 0 0 0 0 0 (m + 1) =
      (-28 - 52 * (m : ℚ) - 24 * (m : ℚ) ^ 2) * scaleF (m + 1) := by
    rw [sumF_top_zero_eq (by omega)]
    have hne : (2 * ((m + 1 : ℕ) : ℚ) - 1) ≠ 0 := by push_cast; linarith
    field_simp [hne]; push_cast; ring
  have f1 : (1 : ℚ) * sumF_top 1 0 0 0 0 (m + 1) = (-7 - 6 * (m : ℚ)) * scaleF (m + 1) := by
    have h := sumF_top_one_eq (n := m + 1) (by omega); push_cast at h ⊢; linear_combination h
  have f2 : (1 : ℚ) * sumF_top 2 0 0 0 0 (m + 1) = (-2 - 2 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_a_up 0 0 0 0 1 2 0 0 0 0 rfl rfl rfl rfl rfl (m + 1)) f0 f1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f3 : (2 + (m : ℚ)) * sumF_top 3 0 0 0 0 (m + 1) = (-1 - (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_a_up 1 0 0 1 2 3 0 0 0 0 rfl rfl rfl rfl rfl (m + 1)) f1 f2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f4 : (6 + 3 * (m : ℚ)) * sumF_top 4 0 0 0 0 (m + 1) =
      (2 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_a_up 2 0 0 2 3 4 0 0 0 0 rfl rfl rfl rfl rfl (m + 1)) f2 f3
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f1_y1 : (1 + 2 * (m : ℚ)) * sumF_top 1 0 0 0 1 (m + 1) =
      (7 + 6 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_y_up 1 0 0 1 2 0 0 0 0 1 rfl rfl rfl rfl rfl (m + 1)) f1 f2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f2_y1 : (1 : ℚ) * sumF_top 2 0 0 0 1 (m + 1) = (3 + 2 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_y_up 2 0 0 2 3 0 0 0 0 1 rfl rfl rfl rfl rfl (m + 1)) f2 f3
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f1_yn1 : (1 : ℚ) * sumF_top 1 0 0 0 (-1) (m + 1) = (-7 - 6 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_y2_down 1 0 0 1 0 0 0 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) f1_y1 f1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f2_yn1 : (1 : ℚ) * sumF_top 2 0 0 0 (-1) (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_y2_down 2 0 0 2 0 0 0 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) f2_y1 f2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f0_yn1 : (1 : ℚ) * sumF_top 0 0 0 0 (-1) (m + 1) = (-7 - 6 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_a_down 0 0 0 0 1 2 0 0 0 (-1) rfl rfl rfl rfl rfl (m + 1)) f2_yn1 f1_yn1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f1_x1_0 : (1 : ℚ) * sumF_top 1 0 0 1 0 (m + 1) = (0 : ℚ) * scaleF (m + 1) :=
    step_sub (relF_x_up 1 0 0 1 0 0 0 1 (-1) 0 rfl rfl rfl rfl rfl (m + 1)) f1 f1_yn1
      (by positivity) (by positivity) (by ring)
  have f1_xn1_0 : (1 : ℚ) * sumF_top 1 0 0 (-1) 0 (m + 1) =
      (-7 - 6 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_x2_down 1 0 0 1 0 0 (-1) 0 1 0 rfl rfl rfl rfl rfl (m + 1)) f1_x1_0 f1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f1_xn1_yn1 : (1 : ℚ) * sumF_top 1 0 0 (-1) (-1) (m + 1) = (0 : ℚ) * scaleF (m + 1) :=
    step_sub (relF_y_down 1 0 0 1 0 0 (-1) 0 (-1) 0 rfl rfl rfl rfl rfl (m + 1)) f1_xn1_0 f1
      (by positivity) (by positivity) (by ring)
  have f1_11 : (1 + 2 * (m : ℚ)) * sumF_top 1 0 0 1 1 (m + 1) =
      (14 + 26 * (m : ℚ) + 12 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_sub (relF_x_up 1 0 0 1 0 0 0 1 0 1 rfl rfl rfl rfl rfl (m + 1)) f1_y1 f1
      (by positivity) (by positivity) (by ring)
  have f1_1_yn1 : (1 + 2 * (m : ℚ)) * sumF_top 1 0 0 1 (-1) (m + 1) =
      (-14 - 26 * (m : ℚ) - 12 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y2_down 1 0 0 1 0 0 1 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) f1_11 f1_x1_0
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  exact ⟨f0, f1, f2, f3, f4, by simpa using f1_x1_0, f0_yn1, by simpa using f1_xn1_yn1, f1_1_yn1⟩

private theorem sumF_part2_m1 (m : ℕ) :
    (2 + 2 * (m : ℚ)) * sumF_top 0 0 1 0 0 (m + 1) =
      (-35 - 58 * (m : ℚ) - 24 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 1 0 1 0 0 (m + 1) = (-10 - 8 * (m : ℚ)) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 2 0 1 0 0 (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m + 1) ∧
    (6 + 3 * (m : ℚ)) * sumF_top 3 0 1 0 0 (m + 1) =
      (-15 - 17 * (m : ℚ) - 4 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 1 0 1 0 1 (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m + 1) ∧
    sumF_top 2 0 1 1 0 (m + 1) = 0 ∧
    sumF_top 2 1 2 1 1 (m + 1) = 0 := by
  obtain ⟨f0, f1, f2, f3, f4, _⟩ := sumF_part1_m1 m
  have fc0 : (2 + 2 * (m : ℚ)) * sumF_top 0 0 1 0 0 (m + 1) =
      (-35 - 58 * (m : ℚ) - 24 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_c_up 0 0 0 0 1 0 0 1 0 0 rfl rfl rfl rfl rfl (m + 1)) f0 f1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc1 : (1 : ℚ) * sumF_top 1 0 1 0 0 (m + 1) = (-10 - 8 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_c_up 1 0 0 1 2 0 0 1 0 0 rfl rfl rfl rfl rfl (m + 1)) f1 f2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc2 : (1 : ℚ) * sumF_top 2 0 1 0 0 (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_c_up 2 0 0 2 3 0 0 1 0 0 rfl rfl rfl rfl rfl (m + 1)) f2 f3
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc3 : (6 + 3 * (m : ℚ)) * sumF_top 3 0 1 0 0 (m + 1) =
      (-15 - 17 * (m : ℚ) - 4 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_c_up 3 0 0 3 4 0 0 1 0 0 rfl rfl rfl rfl rfl (m + 1)) f3 f4
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc0_y1 : (1 + 2 * (m : ℚ)) * sumF_top 0 0 1 0 1 (m + 1) =
      (-35 - 58 * (m : ℚ) - 24 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y_up 0 0 1 0 1 0 1 0 0 1 rfl rfl rfl rfl rfl (m + 1)) fc0 fc1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc1_y1 : (1 : ℚ) * sumF_top 1 0 1 0 1 (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_y_up 1 0 1 1 2 0 1 0 0 1 rfl rfl rfl rfl rfl (m + 1)) fc1 fc2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc2_y1 : (1 : ℚ) * sumF_top 2 0 1 0 1 (m + 1) = (0 : ℚ) * scaleF (m + 1) :=
    step_rel3 (relF_y_up 2 0 1 2 3 0 1 0 0 1 rfl rfl rfl rfl rfl (m + 1)) fc2 fc3
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f_20110 : (1 : ℚ) * sumF_top 2 0 1 1 0 (m + 1) = (0 : ℚ) * scaleF (m + 1) := by
    have fc2_yn1 : (1 : ℚ) * sumF_top 2 0 1 0 (-1) (m + 1) =
        (-5 - 4 * (m : ℚ)) * scaleF (m + 1) :=
      step_rel3 (relF_y2_down 2 0 1 2 0 1 0 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) fc2_y1 fc2
        (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
    exact step_sub (relF_x_up 2 0 1 2 0 1 0 1 (-1) 0 rfl rfl rfl rfl rfl (m + 1)) fc2 fc2_yn1
      (by positivity) (by positivity) (by ring)
  have fc0_c2 : (1 + (m : ℚ)) * sumF_top 0 0 2 0 1 (m + 1) =
      (-25 - 40 * (m : ℚ) - 16 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_c_up 0 0 1 0 1 0 1 2 0 1 rfl rfl rfl rfl rfl (m + 1)) fc0_y1 fc1_y1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc1_c2 : (1 : ℚ) * sumF_top 1 0 2 0 1 (m + 1) = (-10 - 8 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_c_up 1 0 1 1 2 0 1 2 0 1 rfl rfl rfl rfl rfl (m + 1)) fc1_y1 fc2_y1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc2_c2 : (3 : ℚ) * sumF_top 2 0 2 0 1 (m + 1) = (-10 - 8 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_a_up 0 0 2 0 1 2 0 2 0 1 rfl rfl rfl rfl rfl (m + 1)) fc0_c2 fc1_c2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc1_c3 : (6 + 3 * (m : ℚ)) * sumF_top 1 0 3 0 1 (m + 1) =
      (-70 - 96 * (m : ℚ) - 32 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_c_up 1 0 2 1 2 0 2 3 0 1 rfl rfl rfl rfl rfl (m + 1)) fc1_c2 fc2_c2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fc2_c3 : (6 + 3 * (m : ℚ)) * sumF_top 2 0 3 0 1 (m + 1) =
      (-35 - 48 * (m : ℚ) - 16 * (m : ℚ) ^ 2) * scaleF (m + 1) := by
    have fc0_c3 : (2 + (m : ℚ)) * sumF_top 0 0 3 0 1 (m + 1) =
        (-35 - 48 * (m : ℚ) - 16 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
      step_rel3 (relF_c_up 0 0 2 0 1 0 2 3 0 1 rfl rfl rfl rfl rfl (m + 1)) fc0_c2 fc1_c2
        (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
    exact step_rel3 (relF_a_up 0 0 3 0 1 2 0 3 0 1 rfl rfl rfl rfl rfl (m + 1)) fc0_c3 fc1_c3
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have f_21211 : (1 : ℚ) * sumF_top 2 1 2 1 1 (m + 1) = (0 : ℚ) * scaleF (m + 1) :=
    step_rel3 (relF_b_up 1 0 2 1 2 0 1 2 3 0 1 1 rfl rfl rfl rfl rfl rfl rfl (m + 1))
      fc1_c3 fc2_c3 (by positivity) (by positivity) (by push_cast; ring_nf; positivity)
      (by push_cast; ring)
  exact ⟨fc0, fc1, fc2, fc3, fc1_y1, by simpa using f_20110, by simpa using f_21211⟩

private theorem sumF_part3a_m1 (m : ℕ) :
    (1 : ℚ) * sumF_top 1 1 0 1 0 (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 2 1 0 1 0 (m + 1) = (0 : ℚ) * scaleF (m + 1) ∧
    (1 + 2 * (m : ℚ)) * sumF_top 1 1 0 1 1 (m + 1) =
      (15 + 22 * (m : ℚ) + 8 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 2 1 0 1 1 (m + 1) = (5 + 4 * (m : ℚ)) * scaleF (m + 1) ∧
    (3 + 2 * (m : ℚ)) * sumF_top 1 1 0 1 (-1) (m + 1) =
      (-25 - 40 * (m : ℚ) - 16 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 2 1 0 1 (-1) (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m + 1) ∧
    (3 + 2 * (m : ℚ)) * sumF_top 1 1 0 0 0 (m + 1) =
      (-25 - 40 * (m : ℚ) - 16 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    (2 + (m : ℚ)) * sumF_top 2 1 0 0 0 (m + 1) =
      (-5 - 9 * (m : ℚ) - 4 * (m : ℚ) ^ 2) * scaleF (m + 1) := by
  obtain ⟨fc0, fc1, fc2, fc3, _⟩ := sumF_part2_m1 m
  have fb1_10 : (1 : ℚ) * sumF_top 1 1 0 1 0 (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_b_up 0 0 0 0 1 0 1 0 1 0 1 0 rfl rfl rfl rfl rfl rfl rfl (m + 1)) fc0 fc1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb2_10 : (1 : ℚ) * sumF_top 2 1 0 1 0 (m + 1) = (0 : ℚ) * scaleF (m + 1) :=
    step_rel3 (relF_b_up 1 0 0 1 2 0 1 0 1 0 1 0 rfl rfl rfl rfl rfl rfl rfl (m + 1)) fc1 fc2
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb3_10 : (6 + 3 * (m : ℚ)) * sumF_top 3 1 0 1 0 (m + 1) =
      (5 + 9 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_b_up 2 0 0 2 3 0 1 0 1 0 1 0 rfl rfl rfl rfl rfl rfl rfl (m + 1)) fc2 fc3
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb1_11 : (1 + 2 * (m : ℚ)) * sumF_top 1 1 0 1 1 (m + 1) =
      (15 + 22 * (m : ℚ) + 8 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y_up 1 1 0 1 2 1 0 1 0 1 rfl rfl rfl rfl rfl (m + 1)) fb1_10 fb2_10
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb2_11 : (1 : ℚ) * sumF_top 2 1 0 1 1 (m + 1) = (5 + 4 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_y_up 2 1 0 2 3 1 0 1 0 1 rfl rfl rfl rfl rfl (m + 1)) fb2_10 fb3_10
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb1_1n1 : (3 + 2 * (m : ℚ)) * sumF_top 1 1 0 1 (-1) (m + 1) =
      (-25 - 40 * (m : ℚ) - 16 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y2_down 1 1 0 1 1 0 1 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) fb1_11 fb1_10
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb2_1n1 : (1 : ℚ) * sumF_top 2 1 0 1 (-1) (m + 1) =
      (-5 - 4 * (m : ℚ)) * scaleF (m + 1) :=
    step_rel3 (relF_y2_down 2 1 0 2 1 0 1 (-1) 0 1 rfl rfl rfl rfl rfl (m + 1)) fb2_11 fb2_10
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb1_20 : (3 + 2 * (m : ℚ)) * sumF_top 1 1 0 2 0 (m + 1) =
      (10 + 18 * (m : ℚ) + 8 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_sub (relF_x_up 1 1 0 1 1 0 1 2 (-1) 0 rfl rfl rfl rfl rfl (m + 1)) fb1_10 fb1_1n1
      (by positivity) (by positivity) (by ring)
  have fb2_20 : (1 : ℚ) * sumF_top 2 1 0 2 0 (m + 1) = (5 + 4 * (m : ℚ)) * scaleF (m + 1) :=
    step_sub (relF_x_up 2 1 0 2 1 0 1 2 (-1) 0 rfl rfl rfl rfl rfl (m + 1)) fb2_10 fb2_1n1
      (by positivity) (by positivity) (by ring)
  have fb1_00 : (3 + 2 * (m : ℚ)) * sumF_top 1 1 0 0 0 (m + 1) =
      (-25 - 40 * (m : ℚ) - 16 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_x2_down 1 1 0 1 1 0 0 1 2 0 rfl rfl rfl rfl rfl (m + 1)) fb1_20 fb1_10
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb2_00 : (2 + (m : ℚ)) * sumF_top 2 1 0 0 0 (m + 1) =
      (-5 - 9 * (m : ℚ) - 4 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_x2_down 2 1 0 2 1 0 0 1 2 0 rfl rfl rfl rfl rfl (m + 1)) fb2_20 fb2_10
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  exact ⟨fb1_10, fb2_10, fb1_11, fb2_11, fb1_1n1, fb2_1n1, fb1_00, fb2_00⟩

private theorem sumF_part3b_m1 (m : ℕ) :
    (2 + (m : ℚ)) * sumF_top 1 1 0 (-1) (-3) (m + 1) =
      (5 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    sumF_top 0 1 0 (-1) (-3) (m + 1) = 0 := by
  obtain ⟨fb1_10, fb2_10, _, _, fb1_1n1, fb2_1n1, fb1_00, fb2_00⟩ := sumF_part3a_m1 m
  have fb1_n10 : (6 + 7 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumF_top 1 1 0 (-1) 0 (m + 1) =
      (-40 - 77 * (m : ℚ) - 46 * (m : ℚ) ^ 2 - 8 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_x2_down 1 1 0 1 1 0 (-1) 0 1 0 rfl rfl rfl rfl rfl (m + 1)) fb1_10 fb1_00
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb2_n10 : (2 + (m : ℚ)) * sumF_top 2 1 0 (-1) 0 (m + 1) =
      (-5 - 9 * (m : ℚ) - 4 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_x2_down 2 1 0 2 1 0 (-1) 0 1 0 rfl rfl rfl rfl rfl (m + 1)) fb2_10 fb2_00
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  have fb1_0n1 : (3 + 2 * (m : ℚ)) * sumF_top 1 1 0 0 (-1) (m + 1) =
      (-10 - 18 * (m : ℚ) - 8 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_sub (relF_y_down 1 1 0 1 1 0 0 1 (-1) 0 rfl rfl rfl rfl rfl (m + 1)) fb1_00 fb1_10
      (by positivity) (by positivity) (by ring)
  have fb1_0n2 : (1 : ℚ) * sumF_top 1 1 0 0 (-2) (m + 1) =
      (5 + 4 * (m : ℚ)) * scaleF (m + 1) :=
    step_sub (relF_y_down 1 1 0 1 1 0 0 1 (-2) (-1) rfl rfl rfl rfl rfl (m + 1)) fb1_0n1 fb1_1n1
      (by positivity) (by positivity) (by ring)
  have fb2_0n1 : (2 + (m : ℚ)) * sumF_top 2 1 0 0 (-1) (m + 1) =
      (-5 - 9 * (m : ℚ) - 4 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_sub (relF_y_down 2 1 0 2 1 0 0 1 (-1) 0 rfl rfl rfl rfl rfl (m + 1)) fb2_00 fb2_10
      (by positivity) (by positivity) (by ring)
  have fb2_0n2 : (2 + (m : ℚ)) * sumF_top 2 1 0 0 (-2) (m + 1) =
      (5 + 4 * (m : ℚ)) * scaleF (m + 1) :=
    step_sub (relF_y_down 2 1 0 2 1 0 0 1 (-2) (-1) rfl rfl rfl rfl rfl (m + 1)) fb2_0n1 fb2_1n1
      (by positivity) (by positivity) (by ring)
  have fb1_n1n1 : (6 + 7 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumF_top 1 1 0 (-1) (-1) (m + 1) =
      (10 + 28 * (m : ℚ) + 26 * (m : ℚ) ^ 2 + 8 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_sub (relF_y_down 1 1 0 1 1 0 (-1) 0 (-1) 0 rfl rfl rfl rfl rfl (m + 1)) fb1_n10 fb1_00
      (by positivity) (by positivity) (by ring)
  have fb1_n1n2 : (2 + (m : ℚ)) * sumF_top 1 1 0 (-1) (-2) (m + 1) =
      (10 + 18 * (m : ℚ) + 8 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_sub (relF_y_down 1 1 0 1 1 0 (-1) 0 (-2) (-1) rfl rfl rfl rfl rfl (m + 1))
      fb1_n1n1 fb1_0n1 (by positivity) (by positivity) (by ring)
  have fb1_n1n3 : (2 + (m : ℚ)) * sumF_top 1 1 0 (-1) (-3) (m + 1) =
      (5 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_sub (relF_y_down 1 1 0 1 1 0 (-1) 0 (-3) (-2) rfl rfl rfl rfl rfl (m + 1))
      fb1_n1n2 fb1_0n2 (by positivity) (by positivity) (by ring)
  have fb2_n1n1 : (1 : ℚ) * sumF_top 2 1 0 (-1) (-1) (m + 1) = (0 : ℚ) * scaleF (m + 1) :=
    step_sub (relF_y_down 2 1 0 2 1 0 (-1) 0 (-1) 0 rfl rfl rfl rfl rfl (m + 1)) fb2_n10 fb2_00
      (by positivity) (by positivity) (by ring)
  have fb2_n1n2 : (2 + (m : ℚ)) * sumF_top 2 1 0 (-1) (-2) (m + 1) =
      (5 + 9 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_sub (relF_y_down 2 1 0 2 1 0 (-1) 0 (-2) (-1) rfl rfl rfl rfl rfl (m + 1))
      fb2_n1n1 fb2_0n1 (by positivity) (by positivity) (by ring)
  have fb2_n1n3 : (2 + (m : ℚ)) * sumF_top 2 1 0 (-1) (-3) (m + 1) =
      (5 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_sub (relF_y_down 2 1 0 2 1 0 (-1) 0 (-3) (-2) rfl rfl rfl rfl rfl (m + 1))
      fb2_n1n2 fb2_0n2 (by positivity) (by positivity) (by ring)
  have fb0_n1n3 : (1 : ℚ) * sumF_top 0 1 0 (-1) (-3) (m + 1) = (0 : ℚ) * scaleF (m + 1) :=
    step_rel3 (relF_a_down 0 1 0 0 1 2 1 0 (-1) (-3) rfl rfl rfl rfl rfl (m + 1))
      fb2_n1n3 fb1_n1n3 (by positivity) (by positivity) (by push_cast; ring_nf; positivity)
      (by push_cast; ring)
  exact ⟨fb1_n1n3, by simpa using fb0_n1n3⟩

private theorem sumF_examples_m1 (m : ℕ) :
    sumF_top 1 0 0 1 0 (m + 1) = 0 ∧
    (1 : ℚ) * sumF_top 0 0 0 0 (-1) (m + 1) = (-7 - 6 * (m : ℚ)) * scaleF (m + 1) ∧
    sumF_top 2 1 2 1 1 (m + 1) = 0 ∧
    (3 + 2 * (m : ℚ)) * sumF_top 1 1 0 0 0 (m + 1) =
      (-25 - 40 * (m : ℚ) - 16 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    sumF_top 1 0 0 (-1) (-1) (m + 1) = 0 ∧
    (1 : ℚ) * sumF_top 1 0 1 0 1 (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m + 1) ∧
    sumF_top 2 0 1 1 0 (m + 1) = 0 ∧
    (1 + 2 * (m : ℚ)) * sumF_top 1 0 0 1 (-1) (m + 1) =
      (-14 - 26 * (m : ℚ) - 12 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    (2 + (m : ℚ)) * sumF_top 1 1 0 (-1) (-3) (m + 1) =
      (5 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    sumF_top 0 1 0 (-1) (-3) (m + 1) = 0 ∧
    (1 + 2 * (m : ℚ)) * sumF_top 1 1 0 1 1 (m + 1) =
      (15 + 22 * (m : ℚ) + 8 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 2 1 0 1 1 (m + 1) = (5 + 4 * (m : ℚ)) * scaleF (m + 1) := by
  obtain ⟨_, _, _, _, _, f1_x1_0, f0_yn1, f1_xn1_yn1, f1_1_yn1⟩ := sumF_part1_m1 m
  obtain ⟨_, _, _, _, fc1_y1, f_20110, f_21211⟩ := sumF_part2_m1 m
  obtain ⟨_, _, fb1_11, fb2_11, _, _, fb1_00, _⟩ := sumF_part3a_m1 m
  obtain ⟨fb1_n1n3, fb0_n1n3⟩ := sumF_part3b_m1 m
  exact ⟨f1_x1_0, f0_yn1, f_21211, fb1_00, f1_xn1_yn1, fc1_y1, f_20110, f1_1_yn1, fb1_n1n3,
    fb0_n1n3, fb1_11, fb2_11⟩

private theorem sumF_010_11_m2 (m : ℕ) : sumF_top 0 1 0 1 1 (m + 2) = 0 := by
  have h1 : (3 + 2 * (m : ℚ)) * sumF_top 1 1 0 1 1 (m + 2) =
      (45 + 38 * (m : ℚ) + 8 * (m : ℚ) ^ 2) * scaleF (m + 2) := by
    have h := (sumF_examples_m1 (m + 1)).2.2.2.2.2.2.2.2.2.2.1
    push_cast at h ⊢; linear_combination h
  have h2 : (1 : ℚ) * sumF_top 2 1 0 1 1 (m + 2) = (9 + 4 * (m : ℚ)) * scaleF (m + 2) := by
    have h := (sumF_examples_m1 (m + 1)).2.2.2.2.2.2.2.2.2.2.2
    push_cast at h ⊢; linear_combination h
  have hs : (1 : ℚ) * sumF_top 0 1 0 1 1 (m + 2) = (0 : ℚ) * scaleF (m + 2) :=
    step_rel3 (relF_a_down 0 1 0 0 1 2 1 0 1 1 rfl rfl rfl rfl rfl (m + 2)) h2 h1
      (by positivity) (by positivity) (by push_cast; ring_nf; positivity) (by push_cast; ring)
  simpa using hs

/-! ### Center Evaluation and Theorem 1.1 -/

private theorem placementProb_center_rel (m : ℕ) :
    (24 + 18 * (m : ℚ)) * placementProb 0 0 0 0 0 (m + 1) =
      (8 + 6 * (m : ℚ)) - (7 + 6 * (m : ℚ)) * binomScale (m + 1) := by
  have hrot := placementProb_rot120_sum_eq_one (c := 0) (x := 0) (y := 0) (n := m + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [sub_zero, zero_sub, zero_add, neg_zero] at hrot
  have h_yn1 : placementProb 0 0 0 0 (-1) (m + 1) = placementProb 0 0 0 0 0 (m + 1) := by
    simpa using (placementProb_rot180 0 0 0 0 0 (m + 1)).symm
  have h_nn1 : placementProb 0 0 0 (-1) (-1) (m + 1) = placementProb 0 0 0 1 0 (m + 1) := by
    simpa using placementProb_reflect 0 0 0 (-1) (-1) (m + 1)
  have hstep_10 := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := 1)
    (y := 0) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (1 : ℤ) - 1 = 0 by rfl, ← sumI_top_def, ← sumF_top_def,
    (sumF_examples_m1 m).1, mul_zero] at hstep_10
  have h_100 : placementProb 1 0 0 1 0 (m + 1) = placementProb 1 0 0 0 0 (m + 1) := by
    simpa using placementProb_rot180 1 0 0 1 0 (m + 1)
  have hstep_00 := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := 0)
    (y := 0) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (1 : ℤ) - 1 = 0 by rfl, show ((0 : ℤ) + 2 * ((m + 1 : ℕ) : ℤ)).toNat = 2 * (m + 1) by
      omega, zero_add, ← sumI_top_def, ← sumF_top_def] at hstep_00
  have hI1 : (8 + 6 * (m : ℚ)) * sumI_top 1 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) := by
    have h := sumI_top_one_eq (n := m + 1) (by omega)
    have hne : (2 * (3 * ((m + 1 : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
    field_simp [hne] at h; push_cast at h ⊢; linear_combination h
  have hF1 : (1 : ℚ) * sumF_top 1 0 0 0 0 (m + 1) = (-7 - 6 * (m : ℚ)) * scaleF (m + 1) := by
    have h := sumF_top_one_eq (n := m + 1) (by omega); push_cast at h ⊢; linear_combination h
  have he00 := eval_prod_step hstep_00 (cp := 1) (cr := 1) (p := pref0 (m + 1)) rfl hI1 hF1
    (pref0_mul_scaleI_mul_scaleF (m + 1))
  linear_combination (8 + 6 * (m : ℚ)) * (hrot - h_yn1 - h_nn1 + hstep_10 - h_100) - he00

/-- **Fulmek--Krattenthaler Center Formula** (`main.tex` line 238 & line 846): for all $n \ge 1$,
$$\mathbb{P}(0,0,0,0,0; n) = \frac{1}{3} - \frac{6n+1}{6(3n+1)} \cdot
  \binom{2n}{n}^3 \Big/ \binom{6n+2}{3n+1}.$$ -/
theorem placementProb_center_eq {n : ℕ} (hn : 1 ≤ n) :
    placementProb 0 0 0 0 0 n =
      1 / 3 - ((6 * (n : ℚ) + 1) / (6 * (3 * (n : ℚ) + 1))) * binomScale n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hc := placementProb_center_rel m
  have hQ : (3 * ((m + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  have hrhs := six_mul_third_add_div (num := -(6 * ((m + 1 : ℕ) : ℚ) + 1))
    (B := binomScale (m + 1)) hQ
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℚ) ≠ 0) hQ)
  push_cast at hrhs ⊢
  linear_combination hc - hrhs

/-- The origin placement probability $\mathbb{P}(0, 0, 0, 0, 0; n)$ satisfies
`HasOneThirdShape`. -/
theorem hasOneThirdShape_placementProb_center :
    HasOneThirdShape (placementProb 0 0 0 0 0) := by
  let numP : Polynomial ℚ := -(C 6 * X + C 1)
  let denP : Polynomial ℚ := C 18 * X + C 6
  let f : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) numP /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) denP
  rw [hasOneThirdShape_def]
  refine ⟨1, f, fun n hn _ ↦ ?_⟩
  have hden_eval : denP.eval (n : ℚ) = 6 * (3 * (n : ℚ) + 1) := by simp [denP]; ring
  have hnum_eval : numP.eval (n : ℚ) = -(6 * (n : ℚ) + 1) := by simp [numP]
  have hden_ne : denP.eval (n : ℚ) ≠ 0 := by rw [hden_eval]; positivity
  have hdenom_ne : f.denom.eval (n : ℚ) ≠ 0 := by
    obtain ⟨q, hq⟩ := RatFunc.denom_div_dvd numP denP
    intro h0; apply hden_ne; rw [hq, Polynomial.eval_mul, h0, zero_mul]
  refine ⟨hdenom_ne, ?_⟩
  rw [placementProb_center_eq hn, ratEval_div (by simp) (by simp) (by simpa using hden_ne),
    ratEval_algebraMap, ratEval_algebraMap, hnum_eval, hden_eval]
  ring

/-- **Theorem 1.1** (`main.tex` lines 227--231): **The $1/3$-phenomenon** for
lozenge tilings of the semiregular hexagon. For all integer parameters
$a, b, c, x, y \in \mathbb{Z}$, $\mathbb{P}(a, b, c, x, y; n)$ satisfies `HasOneThirdShape`. -/
theorem placementProb_hasOneThirdShape (a b c x y : ℤ) :
    HasOneThirdShape (placementProb a b c x y) :=
  hasOneThirdShape_placementProb_of_regular
    (hasOneThirdShape_placementProb_zero_of_origin hasOneThirdShape_placementProb_center) a b c x y

/-- Explicit unfolded form of **Theorem 1.1**: for all
$a, b, c, x, y \in \mathbb{Z}$, there exist a threshold $N \in \mathbb{N}$ and a rational function
$f \in \mathbb{Q}(X)$ such that for all $n \ge N$ with $n > 0$, the denominator of $f$ does not
vanish at $n$ and
$$\mathbb{P}(a,b,c,x,y; n) = \frac{1}{3} + f(n) \cdot
  \binom{2n}{n}^3 \Big/ \binom{6n+2}{3n+1}.$$ -/
theorem exists_ratFunc_placementProb (a b c x y : ℤ) :
    ∃ (N : ℕ) (f : RatFunc ℚ), ∀ n ≥ N, 0 < n →
      f.denom.eval (n : ℚ) ≠ 0 ∧
      placementProb a b c x y n =
        1 / 3 + ratEval f n *
          ((Nat.choose (2 * n) n : ℚ) ^ 3 / (Nat.choose (6 * n + 2) (3 * n + 1) : ℚ)) := by
  simpa only [hasOneThirdShape_def, binomScale_def] using placementProb_hasOneThirdShape a b c x y

/-- Combined enumeration formula (`main.tex` line 234) from **Theorem 1.1** and **MacMahon's Box
Formula**: for all $a, b, c, x, y \in \mathbb{Z}$, there exist $N \in \mathbb{N}$ and
$f \in \mathbb{Q}(X)$ such that for all $n \ge N$ with $n > 0$, $a + 2n, b + 2n, c + 2n \ge 0$, and
the count of lozenge tilings of $H_{a+2n,b+2n,c+2n}$ containing a horizontal lozenge at
$(x + 2n, y + 2n)$ equals $\bigl(\frac{1}{3} + f(n) \binom{2n}{n}^3 / \binom{6n+2}{3n+1}\bigr)$
times MacMahon's box product. -/
theorem exists_ratFunc_card_lozengeTiling_hasHorizAt (a b c x y : ℤ) :
    ∃ (N : ℕ) (f : RatFunc ℚ), ∀ n ≥ N, 0 < n →
      let an := (a + 2 * (n : ℤ)).toNat
      let bn := (b + 2 * (n : ℤ)).toNat
      let cn := (c + 2 * (n : ℤ)).toNat
      0 ≤ a + 2 * (n : ℤ) ∧ 0 ≤ b + 2 * (n : ℤ) ∧ 0 ≤ c + 2 * (n : ℤ) ∧
      f.denom.eval (n : ℚ) ≠ 0 ∧
      ((((Finset.univ : Finset (LozengeTiling an bn cn)).filter fun T ↦
          T.HasHorizAt (x + 2 * (n : ℤ)) (y + 2 * (n : ℤ))).card : ℚ) =
        (1 / 3 + ratEval f n * binomScale n) *
          ∏ i ∈ Finset.range an, ∏ j ∈ Finset.range bn, ∏ k ∈ Finset.range cn,
            ((i + j + k + 2 : ℚ) / (i + j + k + 1 : ℚ))) := by
  obtain ⟨N₁, f, hf⟩ := (hasOneThirdShape_def _).mp (placementProb_hasOneThirdShape a b c x y)
  refine ⟨max N₁ (max 0 (max (-a) (max (-b) (-c)))).toNat, f, fun n hn hn_pos ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : (max 0 (max (-a) (max (-b) (-c)))).toNat ≤ n := le_trans (le_max_right _ _) hn
  have ha : 0 ≤ a + 2 * (n : ℤ) := by omega
  have hb : 0 ≤ b + 2 * (n : ℤ) := by omega
  have hc : 0 ≤ c + 2 * (n : ℤ) := by omega
  obtain ⟨hf_ne, hprob⟩ := hf n hn₁ hn_pos
  refine ⟨ha, hb, hc, hf_ne, ?_⟩
  rw [placementProb_def, ite_eq_left ⟨ha, hb, hc⟩, hexHorizProb_def] at hprob
  have hcard_ne : (Fintype.card (LozengeTiling (a + 2 * (n : ℤ)).toNat
      (b + 2 * (n : ℤ)).toNat (c + 2 * (n : ℤ)).toNat) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (card_lozengeTiling_pos _ _ _))
  rw [(div_eq_iff hcard_ne).mp hprob, card_lozengeTiling_eq_macMahon]

/-! ### Explicit Evaluations of All Eight Instances in Example 1.2 (`main.tex` lines 233--242) -/

/-- **Example 1.2 (2)** (`main.tex` line 236): $f_{-1,0,0,0,-1}(n) = 0$, i.e.
$\mathbb{P}(-1, 0, 0, 0, -1; n) = 1/3$ for all $n \ge 1$. -/
theorem placementProb_example_neg1_0_0 {n : ℕ} (hn : 1 ≤ n) :
    placementProb (-1) 0 0 0 (-1) n = 1 / 3 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hstep := placementProb_sub_sub_one_a_of_bounds (a := 0) (b := 0) (c := 0) (x := 0)
    (y := -1) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (0 : ℤ) - 1 = -1 by rfl, ← sumI_top_def, ← sumF_top_def,
    show ((0 : ℤ) + 2 * ((m + 1 : ℕ) : ℤ)).toNat = 2 * (m + 1) by omega, zero_add] at hstep
  have he := eval_prod_step hstep (cp := 1) (cr := 1) (p := pref0 (m + 1)) rfl
    (sumI_examples_m1 m).1 (sumF_examples_m1 m).2.1 (pref0_mul_scaleI_mul_scaleF (m + 1))
  have hrot : placementProb 0 0 0 0 (-1) (m + 1) = placementProb 0 0 0 0 0 (m + 1) := by
    simpa using (placementProb_rot180 0 0 0 0 0 (m + 1)).symm
  have hc := placementProb_center_rel m
  have hd : (24 + 18 * (m : ℚ)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hd
  linear_combination -he + (24 + 18 * (m : ℚ)) * hrot + hc

/-- **Example 1.2 (1)** (`main.tex` line 236): $f_{-1,-1,0,-1,-1}(n) = 0$, i.e.
$\mathbb{P}(-1, -1, 0, -1, -1; n) = 1/3$ for all $n \ge 1$. -/
theorem placementProb_example_neg1_neg1_0 {n : ℕ} (hn : 1 ≤ n) :
    placementProb (-1) (-1) 0 (-1) (-1) n = 1 / 3 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have href : placementProb 0 (-1) 0 (-1) (-1) (m + 1) =
      placementProb (-1) 0 0 0 (-1) (m + 1) := by
    simpa using placementProb_reflect 0 (-1) 0 (-1) (-1) (m + 1)
  rw [placementProb_example_neg1_0_0 (by omega)] at href
  have hs1 : placementProb 0 (-1) 0 (-1) (-1) (m + 1) = placementProb 2 1 2 1 1 m := by
    simpa using placementProb_add_shift 0 (-1) 0 (-1) (-1) m 1
  have hs2 : placementProb (-1) (-1) 0 (-1) (-1) (m + 1) = placementProb 1 1 2 1 1 m := by
    simpa using placementProb_add_shift (-1) (-1) 0 (-1) (-1) m 1
  have hstep := placementProb_sub_sub_one_a_of_bounds (a := 2) (b := 1) (c := 2) (x := 1)
    (y := 1) (n := m) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf0 : sumF_top 2 1 2 1 1 m = 0 := by
    rcases m with _ | k
    · rw [sumF_top_eq_sum_Icc, show Icc (1 : ℤ) (2 + 2 * ((0 : ℕ) : ℤ)) = {1, 2} by
        ext s; simp only [mem_Icc, mem_insert, mem_singleton]; omega, sum_pair (by decide)]
      simp only [termF_top_def, termF_def]
      norm_num [intBinom_one_right, pochhammerQ_def, prod_range_succ]
    · exact (sumF_examples_m1 k).2.2.1
  rw [show (2 : ℤ) - 1 = 1 by rfl, ← sumF_top_def, hf0, mul_zero] at hstep
  linear_combination hs2 - hstep - hs1 + href

/-- **Example 1.2 (3)** (`main.tex` line 236): $f_{1,2,1,1,0}(n) = 0$, i.e.
$\mathbb{P}(1, 2, 1, 1, 0; n) = 1/3$ for all $n \ge 0$ (in particular all $n \ge 1$). -/
theorem placementProb_example_1_2_1 (n : ℕ) :
    placementProb 1 2 1 1 0 n = 1 / 3 := by
  have hrot := placementProb_rot120_general (a := 1) (b := 2) (c := 1) (x := 1) (y := 0) (n := n)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have heq1 : placementProb 2 1 1 1 1 n = placementProb 1 2 1 1 0 n := by
    have hr1 : placementProb 2 1 1 1 1 n = placementProb 1 2 1 2 1 n := by
      simpa using placementProb_reflect 2 1 1 1 1 n
    have hr2 : placementProb 1 2 1 2 1 n = placementProb 1 2 1 1 0 n := by
      simpa using placementProb_rot180 1 2 1 2 1 n
    exact hr1.trans hr2
  have heq2 : placementProb 1 1 2 1 1 n = 1 / 3 := by
    have hs : placementProb (-1) (-1) 0 (-1) (-1) (n + 1) = placementProb 1 1 2 1 1 n := by
      simpa using placementProb_add_shift (-1) (-1) 0 (-1) (-1) n 1
    exact hs.symm.trans (placementProb_example_neg1_neg1_0 (by omega))
  simp only [show (2 : ℤ) - 1 + 0 = 1 by rfl, show (1 : ℤ) + 2 - 1 - 1 = 1 by rfl,
    show (1 : ℤ) + 1 - 1 - 0 = 1 by rfl] at hrot
  linear_combination (hrot - heq1 - heq2) / 2

/-- **Example 1.2 (5)** (`main.tex` line 237): $f_{1,1,0,0,0}(n) = 1/3$, i.e.
$\mathbb{P}(1, 1, 0, 0, 0; n) = \frac{1}{3} + \frac{1}{3} \binom{2n}{n}^3 / \binom{6n+2}{3n+1}$
for all $n \ge 1$. -/
theorem placementProb_example_1_1_0_0 {n : ℕ} (hn : 1 ≤ n) :
    placementProb 1 1 0 0 0 n = 1 / 3 + (1 / 3) * binomScale n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hbase : placementProb 0 1 0 0 0 (m + 1) = placementProb 0 0 0 0 0 (m + 1) := by
    have hr1 : placementProb 0 1 0 0 0 (m + 1) = placementProb 1 0 0 1 1 (m + 1) := by
      simpa using placementProb_reflect 0 1 0 0 0 (m + 1)
    have hr2 : placementProb 1 0 0 1 1 (m + 1) = placementProb 1 0 0 0 (-1) (m + 1) := by
      simpa using placementProb_rot180 1 0 0 1 1 (m + 1)
    have hstep0 := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := 0)
      (y := -1) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show (1 : ℤ) - 1 = 0 by rfl, ← sumI_top_def, (sumI_examples_m1 m).2.1, mul_zero, zero_mul]
      at hstep0
    have hr3 : placementProb 0 0 0 0 (-1) (m + 1) = placementProb 0 0 0 0 0 (m + 1) := by
      simpa using (placementProb_rot180 0 0 0 0 0 (m + 1)).symm
    linear_combination hr1 + hr2 + hstep0 + hr3
  have hstep := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 1) (c := 0) (x := 0)
    (y := 0) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (1 : ℤ) - 1 = 0 by rfl, show ((0 : ℤ) + 2 * ((m + 1 : ℕ) : ℤ)).toNat = 2 * (m + 1) by
      omega, hbase, ← sumI_top_def, ← sumF_top_def] at hstep
  have hraw : (5 + 4 * (m : ℚ)) * ((Nat.factorial (2 * (m + 1)) : ℚ) /
      pochhammerQ ((1 + 2 * ((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℚ) (2 * (m + 1))) =
      (3 + 2 * (m : ℚ)) * pref0 (m + 1) := by
    have h := prefactor_b1_c0_rel (m + 1); push_cast at h ⊢; linear_combination h
  have he5 := eval_prod_step hstep hraw (sumI_examples_m1 m).2.2.1 (sumF_examples_m1 m).2.2.2.1
    (pref0_mul_scaleI_mul_scaleF (m + 1))
  have hc := placementProb_center_rel m
  have hd : 3 * (5 + 4 * (m : ℚ)) * (8 + 6 * (m : ℚ)) * (3 + 2 * (m : ℚ)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hd
  linear_combination 3 * he5 + (5 + 4 * (m : ℚ)) * (3 + 2 * (m : ℚ)) * hc

/-- **Example 1.2 (4)** (`main.tex` line 237): $f_{1,1,0,0,-1}(n) = 1/3$, i.e.
$\mathbb{P}(1, 1, 0, 0, -1; n) = \frac{1}{3} + \frac{1}{3} \binom{2n}{n}^3 / \binom{6n+2}{3n+1}$
for all $n \ge 1$. -/
theorem placementProb_example_1_1_0_neg1 {n : ℕ} (hn : 1 ≤ n) :
    placementProb 1 1 0 0 (-1) n = 1 / 3 + (1 / 3) * binomScale n := by
  have hr1 : placementProb 1 1 0 0 (-1) n = placementProb 1 1 0 2 1 n := by
    simpa using placementProb_rot180 1 1 0 0 (-1) n
  have hr2 : placementProb 1 1 0 2 1 n = placementProb 1 1 0 0 0 n := by
    simpa using placementProb_reflect 1 1 0 2 1 n
  rw [hr1, hr2, placementProb_example_1_1_0_0 hn]

/-- **Example 1.2 (6)** (`main.tex` line 237): $f_{2,0,1,1,0}(n) = 1/3$, i.e.
$\mathbb{P}(2, 0, 1, 1, 0; n) = \frac{1}{3} + \frac{1}{3} \binom{2n}{n}^3 / \binom{6n+2}{3n+1}$
for all $n \ge 1$. -/
theorem placementProb_example_2_0_1 {n : ℕ} (hn : 1 ≤ n) :
    placementProb 2 0 1 1 0 n = 1 / 3 + (1 / 3) * binomScale n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hstep2 := placementProb_sub_sub_one_a_of_bounds (a := 2) (b := 0) (c := 1) (x := 1)
    (y := 0) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (2 : ℤ) - 1 = 1 by rfl, ← sumF_top_def, (sumF_examples_m1 m).2.2.2.2.2.2.1,
    mul_zero] at hstep2
  have hrot180 : placementProb 1 0 1 1 0 (m + 1) = placementProb 1 0 1 0 1 (m + 1) := by
    simpa using placementProb_rot180 1 0 1 1 0 (m + 1)
  have hrot120 := placementProb_rot120_sum_eq_one (c := 1) (x := 0) (y := 1) (n := m + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [sub_zero, zero_sub, add_zero, sub_self, neg_zero] at hrot120
  have ht1 : placementProb 0 1 0 1 (-1) (m + 1) = placementProb 0 0 0 0 0 (m + 1) := by
    have hr1 : placementProb 0 1 0 1 (-1) (m + 1) = placementProb 1 0 0 0 (-1) (m + 1) := by
      simpa using placementProb_reflect 0 1 0 1 (-1) (m + 1)
    have hs := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := 0) (y := -1)
      (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show (1 : ℤ) - 1 = 0 by rfl, ← sumI_top_def, (sumI_examples_m1 m).2.1, mul_zero,
      zero_mul] at hs
    have hr2 : placementProb 0 0 0 0 (-1) (m + 1) = placementProb 0 0 0 0 0 (m + 1) := by
      simpa using (placementProb_rot180 0 0 0 0 0 (m + 1)).symm
    linear_combination hr1 + hs + hr2
  have ht2 : placementProb 1 0 0 (-1) (-1) (m + 1) = placementProb 1 0 0 0 0 (m + 1) := by
    have hs1 := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := -1)
      (y := -1) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show (1 : ℤ) - 1 = 0 by rfl, ← sumF_top_def, (sumF_examples_m1 m).2.2.2.2.1,
      mul_zero] at hs1
    have hr1 : placementProb 0 0 0 (-1) (-1) (m + 1) = placementProb 0 0 0 1 0 (m + 1) := by
      simpa using placementProb_reflect 0 0 0 (-1) (-1) (m + 1)
    have hs2 := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := 1)
      (y := 0) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show (1 : ℤ) - 1 = 0 by rfl, ← sumF_top_def, (sumF_examples_m1 m).1, mul_zero] at hs2
    have hr2 : placementProb 1 0 0 1 0 (m + 1) = placementProb 1 0 0 0 0 (m + 1) := by
      simpa using placementProb_rot180 1 0 0 1 0 (m + 1)
    linear_combination hs1 + hr1 - hs2 + hr2
  have hs00 := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := 0)
    (y := 0) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (1 : ℤ) - 1 = 0 by rfl, show ((0 : ℤ) + 2 * ((m + 1 : ℕ) : ℤ)).toNat = 2 * (m + 1) by
      omega, zero_add, ← sumI_top_def, ← sumF_top_def] at hs00
  have hI1 : (8 + 6 * (m : ℚ)) * sumI_top 1 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) := by
    have h := sumI_top_one_eq (n := m + 1) (by omega)
    have hne : (2 * (3 * ((m + 1 : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
    field_simp [hne] at h; push_cast at h ⊢; linear_combination h
  have hF1 : (1 : ℚ) * sumF_top 1 0 0 0 0 (m + 1) = (-7 - 6 * (m : ℚ)) * scaleF (m + 1) := by
    have h := sumF_top_one_eq (n := m + 1) (by omega); push_cast at h ⊢; linear_combination h
  have he00 := eval_prod_step hs00 (cp := 1) (cr := 1) (p := pref0 (m + 1)) rfl hI1 hF1
    (pref0_mul_scaleI_mul_scaleF (m + 1))
  have hstep1 := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 1) (x := 0)
    (y := 1) (n := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (1 : ℤ) - 1 = 0 by rfl, show ((1 : ℤ) + 2 * ((m + 1 : ℕ) : ℤ)).toNat =
      1 + 2 * (m + 1) by omega, zero_add, ← sumI_top_def, ← sumF_top_def] at hstep1
  have hraw1 : (5 + 4 * (m : ℚ)) * ((Nat.factorial (1 + 2 * (m + 1)) : ℚ) /
      pochhammerQ ((2 * ((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℚ) (1 + 2 * (m + 1))) =
      (3 + 2 * (m : ℚ)) * pref0 (m + 1) := by
    have h := prefactor_b0_c1_rel (m + 1); push_cast at h ⊢; linear_combination h
  have he101 := eval_prod_step hstep1 hraw1 (sumI_examples_m1 m).2.2.2.1
    (sumF_examples_m1 m).2.2.2.2.2.1 (pref0_mul_scaleI_mul_scaleF (m + 1))
  have hc := placementProb_center_rel m
  let D6 : ℚ := 3 * (5 + 4 * (m : ℚ)) * (24 + 34 * (m : ℚ) + 12 * (m : ℚ) ^ 2)
  have hd : D6 ≠ 0 := by dsimp [D6]; positivity
  apply mul_left_cancel₀ hd
  dsimp only [D6]
  linear_combination
    3 * (5 + 4 * (m : ℚ)) * (24 + 34 * (m : ℚ) + 12 * (m : ℚ) ^ 2) *
      (hstep2 + hrot180 + hrot120 - ht1 - ht2) +
    3 * he101 - 3 * (5 + 4 * (m : ℚ)) * (3 + 2 * (m : ℚ)) * he00 -
    2 * (5 + 4 * (m : ℚ)) * (3 + 2 * (m : ℚ)) * hc

/-- **Example 1.2 (8)** (`main.tex` lines 239--240):
$$f_{2,1,0,3,-1}(n) = \frac{4n^3 + 18n^2 + 12n + 1}{6(n + 1)^2 (2n - 1)} \qquad (n \ge 2).$$ -/
theorem placementProb_example_2_1_0 {n : ℕ} (hn : 2 ≤ n) :
    placementProb 2 1 0 3 (-1) n =
      1 / 3 +
        ((4 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 12 * (n : ℚ) + 1) /
          (6 * ((n : ℚ) + 1) ^ 2 * (2 * (n : ℚ) - 1))) * binomScale n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have h_chain0 : placementProb 0 0 0 1 (-1) (m + 2) = placementProb 0 0 0 0 0 (m + 2) := by
    have hr0 : placementProb 0 0 0 0 0 (m + 2) = placementProb 0 0 0 0 (-1) (m + 2) := by
      simpa using placementProb_rot180 0 0 0 0 0 (m + 2)
    have hs1 := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := 0)
      (y := -1) (n := m + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show (1 : ℤ) - 1 = 0 by rfl, ← sumI_top_def, (sumI_examples_m1 (m + 1)).2.1, mul_zero,
      zero_mul] at hs1
    have hr1 : placementProb 1 0 0 0 (-1) (m + 2) = placementProb 1 0 0 1 1 (m + 2) := by
      simpa using placementProb_rot180 1 0 0 0 (-1) (m + 2)
    have hs2 := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := 1)
      (y := 1) (n := m + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show (1 : ℤ) - 1 = 0 by rfl, ← sumI_top_def, (sumI_examples_m1 (m + 1)).2.2.2.2.1,
      mul_zero, zero_mul] at hs2
    have hr2 : placementProb 0 0 0 1 1 (m + 2) = placementProb 0 0 0 (-1) (-2) (m + 2) := by
      simpa using placementProb_rot180 0 0 0 1 1 (m + 2)
    have hr3 : placementProb 0 0 0 (-1) (-2) (m + 2) = placementProb 0 0 0 1 (-1) (m + 2) := by
      simpa using placementProb_reflect 0 0 0 (-1) (-2) (m + 2)
    linear_combination -hr0 + hs1 - hr1 - hs2 - hr2 - hr3
  have h_mid : placementProb 0 1 0 (-1) (-3) (m + 2) = placementProb 1 0 0 1 (-1) (m + 2) := by
    have hr1 : placementProb 1 0 0 1 (-1) (m + 2) = placementProb 1 0 0 0 1 (m + 2) := by
      simpa using placementProb_rot180 1 0 0 1 (-1) (m + 2)
    have hr2 : placementProb 1 0 0 0 1 (m + 2) = placementProb 0 1 0 1 1 (m + 2) := by
      simpa using placementProb_reflect 1 0 0 0 1 (m + 2)
    have hs1 := placementProb_sub_sub_one_a_of_bounds (a := 0) (b := 1) (c := 0) (x := 1)
      (y := 1) (n := m + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show (0 : ℤ) - 1 = -1 by rfl, ← sumF_top_def, sumF_010_11_m2 m, mul_zero] at hs1
    have hr3 : placementProb (-1) 1 0 1 1 (m + 2) = placementProb (-1) 1 0 (-1) (-3) (m + 2) := by
      simpa using placementProb_rot180 (-1) 1 0 1 1 (m + 2)
    have hs2 := placementProb_sub_sub_one_a_of_bounds (a := 0) (b := 1) (c := 0) (x := -1)
      (y := -3) (n := m + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show (0 : ℤ) - 1 = -1 by rfl, ← sumF_top_def,
      (sumF_examples_m1 (m + 1)).2.2.2.2.2.2.2.2.2.1, mul_zero] at hs2
    linear_combination hs2 - hr3 - hs1 - hr2 - hr1
  have h_top : placementProb 2 1 0 3 (-1) (m + 2) = placementProb 1 1 0 (-1) (-3) (m + 2) := by
    have hs := placementProb_sub_sub_one_a_of_bounds (a := 2) (b := 1) (c := 0) (x := 3)
      (y := -1) (n := m + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show (2 : ℤ) - 1 = 1 by rfl, ← sumI_top_def,
      (sumI_examples_m1 (m + 1)).2.2.2.2.2.2.1, mul_zero, zero_mul] at hs
    have hr : placementProb 1 1 0 3 (-1) (m + 2) = placementProb 1 1 0 (-1) (-3) (m + 2) := by
      simpa using placementProb_reflect 1 1 0 3 (-1) (m + 2)
    linear_combination hs + hr
  have hstep_a := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 0) (c := 0) (x := 1)
    (y := -1) (n := m + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (1 : ℤ) - 1 = 0 by rfl, show ((0 : ℤ) + 2 * ((m + 2 : ℕ) : ℤ)).toNat = 2 * (m + 2) by
      omega, zero_add, h_chain0, ← sumI_top_def, ← sumF_top_def] at hstep_a
  have hstep_b := placementProb_sub_sub_one_a_of_bounds (a := 1) (b := 1) (c := 0) (x := -1)
    (y := -3) (n := m + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (1 : ℤ) - 1 = 0 by rfl, show ((0 : ℤ) + 2 * ((m + 2 : ℕ) : ℤ)).toNat = 2 * (m + 2) by
      omega, h_mid, ← sumI_top_def, ← sumF_top_def] at hstep_b
  have hIa : (14 + 6 * (m : ℚ)) * sumI_top 1 0 0 1 (-1) (m + 2) = (-1 : ℚ) * scaleI (m + 2) := by
    have h := (sumI_examples_m1 (m + 1)).2.2.2.2.2.1; push_cast at h ⊢; linear_combination h
  have hFa : (3 + 2 * (m : ℚ)) * sumF_top 1 0 0 1 (-1) (m + 2) =
      (-52 - 50 * (m : ℚ) - 12 * (m : ℚ) ^ 2) * scaleF (m + 2) := by
    have h := (sumF_examples_m1 (m + 1)).2.2.2.2.2.2.2.1; push_cast at h ⊢; linear_combination h
  have hFb : (3 + (m : ℚ)) * sumF_top 1 1 0 (-1) (-3) (m + 2) =
      (9 + 13 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * scaleF (m + 2) := by
    have h := (sumF_examples_m1 (m + 1)).2.2.2.2.2.2.2.2.1; push_cast at h ⊢; linear_combination h
  have hea := eval_prod_step hstep_a (cp := 1) (cr := 1) (p := pref0 (m + 2)) rfl hIa hFa
    (pref0_mul_scaleI_mul_scaleF (m + 2))
  have hraw_b : (9 + 4 * (m : ℚ)) * ((Nat.factorial (2 * (m + 2)) : ℚ) /
      pochhammerQ ((1 + 2 * ((m + 2 : ℕ) : ℤ) + 1 : ℤ) : ℚ) (2 * (m + 2))) =
      (5 + 2 * (m : ℚ)) * pref0 (m + 2) := by
    have h := prefactor_b1_c0_rel (m + 2); push_cast at h ⊢; linear_combination h
  have heb := eval_prod_step hstep_b hraw_b (sumI_ex8_m2 m) hFb
    (pref0_mul_scaleI_mul_scaleF (m + 2))
  have hc : (42 + 18 * (m : ℚ)) * placementProb 0 0 0 0 0 (m + 2) =
      (14 + 6 * (m : ℚ)) - (13 + 6 * (m : ℚ)) * binomScale (m + 2) := by
    have h := placementProb_center_rel (m + 1); push_cast at h ⊢; linear_combination h
  let Q : ℚ := (((m + 2 : ℕ) : ℚ) + 1) ^ 2 * (2 * ((m + 2 : ℕ) : ℚ) - 1)
  have hQ : Q ≠ 0 := by dsimp [Q]; push_cast; ring_nf; positivity
  have hrhs := six_mul_third_add_div
    (num := 4 * ((m + 2 : ℕ) : ℚ) ^ 3 + 18 * ((m + 2 : ℕ) : ℚ) ^ 2 +
      12 * ((m + 2 : ℕ) : ℚ) + 1) (B := binomScale (m + 2)) hQ
  rw [show 6 * Q = 6 * (((m + 2 : ℕ) : ℚ) + 1) ^ 2 * (2 * ((m + 2 : ℕ) : ℚ) - 1) by
    dsimp [Q]; ring] at hrhs
  let M8 : ℚ := 3 * (9 + 4 * (m : ℚ)) * (3 + (m : ℚ)) *
    (126 + 180 * (m : ℚ) + 82 * (m : ℚ) ^ 2 + 12 * (m : ℚ) ^ 3)
  have hM8 : M8 ≠ 0 := by dsimp [M8]; positivity
  apply mul_left_cancel₀ hM8
  dsimp only [M8, Q] at hrhs ⊢
  push_cast at hrhs ⊢
  linear_combination
    3 * (9 + 4 * (m : ℚ)) * (3 + (m : ℚ)) *
      (126 + 180 * (m : ℚ) + 82 * (m : ℚ) ^ 2 + 12 * (m : ℚ) ^ 3) * h_top +
    3 * heb +
    3 * (9 + 4 * (m : ℚ)) * (3 + (m : ℚ)) ^ 2 * hea +
    (9 + 4 * (m : ℚ)) * (3 + (m : ℚ)) ^ 2 * (3 + 2 * (m : ℚ)) * hc -
    (9 + 4 * (m : ℚ)) * (7 + 3 * (m : ℚ)) * hrhs

end Papers.arxiv_2607_10449
