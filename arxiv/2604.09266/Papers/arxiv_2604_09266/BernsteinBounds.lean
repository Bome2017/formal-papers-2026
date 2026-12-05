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

public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Polynomial.MultivariateBernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein Polynomial Enclosures and Subbox Bounds for the Third Hankel Determinant

This module formalizes the trivariate polynomial optimization bounds used in the proof of Theorem
3.2 of Allu and Kumar (`arXiv:2604.09266`). Using the division-free 3D integer Bernstein box
checker `Polynomial.checkBoxNonneg3Int` from
`PaperLib.Analysis.Polynomial.MultivariateBernstein` together with the explicit quadratic
estimate on $Q_{00} = [0, 1/8] \times [0, 1/8] \times [0, 1/2]$, it proves that the upper
bound polynomial $H_1(p_1, x, y, t) \le \max(R_1^*(p_1, x, t), R_2^*(p_1, x, t))$ satisfies
$R_1^* \le 16$ and $R_2^* \le 16$ throughout $[0, 1] \times [0, 1] \times [0, 1/2]$.

## Main declarations

- `Papers.arxiv_2604_09266.h3UpperPoly`, `Papers.arxiv_2604_09266.h3ReducedPoly`,
  `Papers.arxiv_2604_09266.h3BoundR1`, `Papers.arxiv_2604_09266.h3BoundR2`: the corrected
  bounding functionals $H$, $H_1$, $R_1^*$, and $R_2^*$ arising from equation (3.11) after
  triangle inequality and variable reduction.
- `Papers.arxiv_2604_09266.h3BoundR2_le_16`: Bernstein verification $R_2^*(p, x, t) \le 16$ on
  $[0, 1]^2 \times [0, 1/2]$ via the four subboxes $Q_{11}, Q_{12}, Q_{21}, Q_{22}$.
- `Papers.arxiv_2604_09266.h3BoundR1_le_16_on_Q00`, `Papers.arxiv_2604_09266.h3BoundR1_le_16`:
  explicit quadratic estimate on $Q_{00}$ and Bernstein enclosure outside $Q_{00}$ proving
  $R_1^*(p, x, t) \le 16$ on $[0, 1]^2 \times [0, 1/2]$.
- `Papers.arxiv_2604_09266.h3UpperPoly_le_16`: the combined bound
  `h3UpperPoly p x y t ≤ 16` on $[0, 1]^3 \times [0, 1/2]$.

## Source correspondence

In `Gen_Bern_Starlike.tex` (proof of Theorem 3.2):
- Equations (3.12)–(3.13) (lines 1072–1132, 1629–1641): `h3UpperPoly`, `h3ReducedPoly`,
  `h3BoundR1`, `h3BoundR2`.
- Bernstein enclosure for $R_2$ on $Q_{11}, Q_{12}, Q_{21}, Q_{22}$ (lines 1646–2050):
  `h3BoundR2_le_16`.
- Bernstein enclosure for $R_1$ outside $Q_{00}$ and quadratic estimate on $Q_{00}$ (lines
  1135–1618): `h3BoundR1_le_16_on_Q00`, `h3BoundR1_le_16`.
- Combination `y ∈ [0, 1]` (lines 1092–1120, 2053–2060): `h3UpperPoly_le_16`.

## Formalization notes

Equations (3.12)–(3.13) omit the factor `(1 - p₁ ^ 2)` in the `x ^ 3` term, and the displayed
expressions for `R₁` and `R₂` (lines 1127–1128 and 1639) write `6(1 - t) + 2 p₁² (1 - t) + t`
instead of `6 - 7 t + 3 p₁² - 2 t p₁²` in the linear-in-`x` coefficient from (3.11). This module
uses the exact corrected bounds `h3BoundR1` (`R₁^*`) and `h3BoundR2` (`R₂^*`) derived from
(3.11); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_09266

open Polynomial

/-! ### Polynomial bounds `H`, `H₁`, `R₁^*`, `R₂^*` -/

/-- Four-variable upper-bound polynomial `H(p, x, y, t)` dominating `144 * ‖H₃(1)‖` on
`[0, 1]^3 × [0, 1/2]` after applying the triangle inequality to the fourth-order Schwarz
expansion. -/
noncomputable def h3UpperPoly (p x y t : ℝ) : ℝ :=
  p ^ 6 * (1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3) +
    p ^ 4 * (1 - p ^ 2) * (3 - 2 * t + 21 * t ^ 2) * x +
    p ^ 2 * (1 - p ^ 2) * (9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2) *
      x ^ 2 +
    (1 - p ^ 2) * (3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t) *
      x ^ 3 +
    2 * p ^ 2 * (1 - p ^ 2) ^ 2 * x ^ 4 +
    y * (4 * (1 - x ^ 2) * p * (1 - p ^ 2) *
      ((2 - 3 * t + 9 * t ^ 2) * p ^ 2 + (1 - p ^ 2) * x ^ 2 +
        (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2) * x)) +
    y ^ 2 * (2 * (1 - x ^ 2) * (1 - p ^ 2) *
      (8 * (1 - x ^ 2) * (1 - p ^ 2) + 9 * x * ((1 - p ^ 2) * x + (1 - t) * p ^ 2))) +
    18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p ^ 2) * ((1 - p ^ 2) * x + (1 - t) * p ^ 2)

/-- Reduced polynomial `H₁(p, x, y, t)` obtained from `h3UpperPoly` by replacing the linear `y`
factor by `1`. -/
noncomputable def h3ReducedPoly (p x y t : ℝ) : ℝ :=
  p ^ 6 * (1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3) +
    p ^ 4 * (1 - p ^ 2) * (3 - 2 * t + 21 * t ^ 2) * x +
    p ^ 2 * (1 - p ^ 2) * (9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2) *
      x ^ 2 +
    (1 - p ^ 2) * (3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t) *
      x ^ 3 +
    2 * p ^ 2 * (1 - p ^ 2) ^ 2 * x ^ 4 +
    4 * (1 - x ^ 2) * p * (1 - p ^ 2) *
      ((2 - 3 * t + 9 * t ^ 2) * p ^ 2 + (1 - p ^ 2) * x ^ 2 +
        (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2) * x) +
    y ^ 2 * (2 * (1 - x ^ 2) * (1 - p ^ 2) *
      (8 * (1 - x ^ 2) * (1 - p ^ 2) + 9 * x * ((1 - p ^ 2) * x + (1 - t) * p ^ 2))) +
    18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p ^ 2) * ((1 - p ^ 2) * x + (1 - t) * p ^ 2)

/-- Boundary slice `R₁^*(p, x, t) = h3ReducedPoly p x 1 t` at `y = 1`. -/
noncomputable def h3BoundR1 (p x t : ℝ) : ℝ :=
  h3ReducedPoly p x 1 t

/-- Boundary slice `R₂^*(p, x, t) = h3ReducedPoly p x 0 t` at `y = 0`. -/
noncomputable def h3BoundR2 (p x t : ℝ) : ℝ :=
  h3ReducedPoly p x 0 t

/-- Definitional formula for `h3BoundR1`. -/
theorem h3BoundR1_def (p x t : ℝ) : h3BoundR1 p x t = h3ReducedPoly p x 1 t := by
  rw [h3BoundR1]

/-- Pointwise evaluation formula for `h3BoundR1`. -/
theorem h3BoundR1_apply (p x t : ℝ) : h3BoundR1 p x t = h3ReducedPoly p x 1 t := by
  rw [h3BoundR1]

/-- Definitional formula for `h3BoundR2`. -/
theorem h3BoundR2_def (p x t : ℝ) : h3BoundR2 p x t = h3ReducedPoly p x 0 t := by
  rw [h3BoundR2]

/-- Pointwise evaluation formula for `h3BoundR2`. -/
theorem h3BoundR2_apply (p x t : ℝ) : h3BoundR2 p x t = h3ReducedPoly p x 0 t := by
  rw [h3BoundR2]

/-- Pointwise evaluation formula for `h3UpperPoly`. -/
theorem h3UpperPoly_apply (p x y t : ℝ) :
    h3UpperPoly p x y t =
      p ^ 6 * (1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3) +
        p ^ 4 * (1 - p ^ 2) * (3 - 2 * t + 21 * t ^ 2) * x +
        p ^ 2 * (1 - p ^ 2) *
          (9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2) * x ^ 2 +
        (1 - p ^ 2) *
          (3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t) * x ^ 3 +
        2 * p ^ 2 * (1 - p ^ 2) ^ 2 * x ^ 4 +
        y * (4 * (1 - x ^ 2) * p * (1 - p ^ 2) *
          ((2 - 3 * t + 9 * t ^ 2) * p ^ 2 + (1 - p ^ 2) * x ^ 2 +
            (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2) * x)) +
        y ^ 2 * (2 * (1 - x ^ 2) * (1 - p ^ 2) *
          (8 * (1 - x ^ 2) * (1 - p ^ 2) +
            9 * x * ((1 - p ^ 2) * x + (1 - t) * p ^ 2))) +
        18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p ^ 2) * ((1 - p ^ 2) * x + (1 - t) * p ^ 2) := by
  rw [h3UpperPoly]

/-- Pointwise evaluation formula for `h3ReducedPoly`. -/
theorem h3ReducedPoly_apply (p x y t : ℝ) :
    h3ReducedPoly p x y t =
      p ^ 6 * (1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3) +
        p ^ 4 * (1 - p ^ 2) * (3 - 2 * t + 21 * t ^ 2) * x +
        p ^ 2 * (1 - p ^ 2) *
          (9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2) * x ^ 2 +
        (1 - p ^ 2) *
          (3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t) * x ^ 3 +
        2 * p ^ 2 * (1 - p ^ 2) ^ 2 * x ^ 4 +
        4 * (1 - x ^ 2) * p * (1 - p ^ 2) *
          ((2 - 3 * t + 9 * t ^ 2) * p ^ 2 + (1 - p ^ 2) * x ^ 2 +
            (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2) * x) +
        y ^ 2 * (2 * (1 - x ^ 2) * (1 - p ^ 2) *
          (8 * (1 - x ^ 2) * (1 - p ^ 2) +
            9 * x * ((1 - p ^ 2) * x + (1 - t) * p ^ 2))) +
        18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p ^ 2) * ((1 - p ^ 2) * x + (1 - t) * p ^ 2) := by
  rw [h3ReducedPoly]

/-- On `[0, 1] × [0, 1] × (-∞, 1] × (-∞, 1/2]`, `h3UpperPoly p x y t ≤ h3ReducedPoly p x y t`.
-/
theorem h3UpperPoly_le_h3ReducedPoly {p x y t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : y ≤ 1) (ht1 : t ≤ 1 / 2) :
    h3UpperPoly p x y t ≤ h3ReducedPoly p x y t := by
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hp2 : 0 ≤ 1 - p ^ 2 := by nlinarith
  have hq1 : 0 ≤ 2 - 3 * t + 9 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 6)]
  have hq2 : 0 ≤ 6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2 := by
    have h1 : 0 ≤ 6 - 7 * t := by linarith
    have h2 : 0 ≤ (3 - 2 * t) * p ^ 2 := mul_nonneg (by linarith) (sq_nonneg p)
    linarith
  have hcoef : 0 ≤ 4 * (1 - x ^ 2) * p * (1 - p ^ 2) *
      ((2 - 3 * t + 9 * t ^ 2) * p ^ 2 + (1 - p ^ 2) * x ^ 2 +
        (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2) * x) := by
    have hmul : 0 ≤ (2 - 3 * t + 9 * t ^ 2) * p ^ 2 + (1 - p ^ 2) * x ^ 2 +
        (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2) * x := by
      positivity
    positivity
  have hdiff : h3ReducedPoly p x y t - h3UpperPoly p x y t =
      (1 - y) * (4 * (1 - x ^ 2) * p * (1 - p ^ 2) *
        ((2 - 3 * t + 9 * t ^ 2) * p ^ 2 + (1 - p ^ 2) * x ^ 2 +
          (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2) * x)) := by
    simp only [h3UpperPoly, h3ReducedPoly]
    ring
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  linarith [mul_nonneg h1y hcoef]

/-- Convex combination reduction in `y^2`: `h3ReducedPoly p x y t ≤ max (h3BoundR1 p x t)
(h3BoundR2 p x t)` for `y ∈ [0, 1]`. -/
theorem h3ReducedPoly_le_max (p x : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (t : ℝ) :
    h3ReducedPoly p x y t ≤ max (h3BoundR1 p x t) (h3BoundR2 p x t) := by
  have hid : h3ReducedPoly p x y t =
      y ^ 2 * h3BoundR1 p x t + (1 - y ^ 2) * h3BoundR2 p x t := by
    simp only [h3BoundR1_def, h3BoundR2_def, h3ReducedPoly]
    ring
  have hy2_0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy2_1 : 0 ≤ 1 - y ^ 2 := by nlinarith
  rw [hid]
  calc
    y ^ 2 * h3BoundR1 p x t + (1 - y ^ 2) * h3BoundR2 p x t
        ≤ y ^ 2 * max (h3BoundR1 p x t) (h3BoundR2 p x t) +
            (1 - y ^ 2) * max (h3BoundR1 p x t) (h3BoundR2 p x t) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hy2_0)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hy2_1)
    _ = max (h3BoundR1 p x t) (h3BoundR2 p x t) := by ring

/-! ### Exact 3D integer tensor representations of `8 * (16 - R₁^*(p, x, u/2))` and
`8 * (16 - R₂^*(p, x, u/2))` -/

private def r1ComplementPolyInt : List (List (List ℤ)) :=
  [ [[], [], [112], [-72, 72], [16]],
    [[], [-192, 112], [-32], [192, -112], [32]],
    [[256], [-144, 72], [-296, 12, -92], [168, -176], [-48]],
    [[-64, 48, -72], [96, -80], [128, -48, 72], [-96, 80], [-64]],
    [[-128], [120, -64, -42], [192, 24, 112], [-120, 136], [48]],
    [[64, -48, 72], [96, -32], [-96, 48, -72], [-96, 32], [32]],
    [[-8, 12, -18, -9], [24, -8, 42], [-8, -36, -20], [24, -32], [-16]] ]

private def r2ComplementPolyInt : List (List (List ℤ)) :=
  [ [[128], [-144], [], [72, 72], []],
    [[], [-192, 112], [-32], [192, -112], [32]],
    [[-144, 72], [288], [72, -60, -92], [-264, -104], [-16]],
    [[-64, 48, -72], [96, -80], [128, -48, 72], [-96, 80], [-64]],
    [[144, -72], [-168, 8, -42], [-64, 96, 112], [168, 64], [32]],
    [[64, -48, 72], [96, -32], [-96, 48, -72], [-96, 32], [32]],
    [[-8, 12, -18, -9], [24, -8, 42], [-8, -36, -20], [24, -32], [-16]] ]

private lemma evalPoly3Int_r1Complement (p x u : ℝ) :
    evalPoly3Int r1ComplementPolyInt p x u = 8 * (16 - h3BoundR1 p x (u / 2)) := by
  simp only [r1ComplementPolyInt, evalPoly3Int_cons, evalPoly3Int_nil, evalPoly2Int_cons,
    evalPoly2Int_nil, evalPoly1Int_cons, evalPoly1Int_nil, h3BoundR1_def, h3ReducedPoly]
  norm_num
  ring

private lemma evalPoly3Int_r2Complement (p x u : ℝ) :
    evalPoly3Int r2ComplementPolyInt p x u = 8 * (16 - h3BoundR2 p x (u / 2)) := by
  simp only [r2ComplementPolyInt, evalPoly3Int_cons, evalPoly3Int_nil, evalPoly2Int_cons,
    evalPoly2Int_nil, evalPoly1Int_cons, evalPoly1Int_nil, h3BoundR2_def, h3ReducedPoly]
  norm_num
  ring

/-! ### Bernstein box certifications for `R₂^*` and `R₁^*` -/

private lemma cert_r2_Q11 :
    checkBoxNonneg3Int 2 0 1 2 0 1 1 0 1 r2ComplementPolyInt = true := by decide
private lemma cert_r2_Q12 :
    checkBoxNonneg3Int 2 0 1 2 1 2 1 0 1 r2ComplementPolyInt = true := by decide
private lemma cert_r2_Q21 :
    checkBoxNonneg3Int 2 1 2 2 0 1 1 0 1 r2ComplementPolyInt = true := by decide
private lemma cert_r2_Q22 :
    checkBoxNonneg3Int 2 1 2 2 1 2 1 0 1 r2ComplementPolyInt = true := by decide

/-- Bernstein enclosure bound on $R_2^*$: for all $0 \le p \le 1$, $0 \le x \le 1$, and
$0 \le t \le 1 / 2$, `h3BoundR2 p x t ≤ 16`. -/
theorem h3BoundR2_le_16 {p x t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : h3BoundR2 p x t ≤ 16 := by
  have hu0 : ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ 2 * t := by norm_num; linarith
  have hu1 : 2 * t ≤ ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := by norm_num; linarith
  have hnonneg_from_cert : ∀ (Lp Hp Lx Hx : ℤ), Lp ≤ Hp → Lx ≤ Hx →
      checkBoxNonneg3Int 2 Lp Hp 2 Lx Hx 1 0 1 r2ComplementPolyInt = true →
      (Lp : ℝ) / ((2 : ℕ) : ℝ) ≤ p → p ≤ (Hp : ℝ) / ((2 : ℕ) : ℝ) →
      (Lx : ℝ) / ((2 : ℕ) : ℝ) ≤ x → x ≤ (Hx : ℝ) / ((2 : ℕ) : ℝ) →
      0 ≤ 8 * (16 - h3BoundR2 p x t) := by
    intro Lp Hp Lx Hx hLHp hLHx hcert hpL hpH hxL hxH
    have hev := evalPoly3Int_nonneg_of_checkBoxNonneg3Int (by norm_num) (by norm_num) (by norm_num)
      hLHp hLHx (by norm_num) hcert hpL hpH hxL hxH hu0 hu1
    rw [evalPoly3Int_r2Complement, show 2 * t / 2 = t by ring] at hev
    exact hev
  have h8 : 0 ≤ 8 * (16 - h3BoundR2 p x t) := by
    rcases le_or_gt p (1 / 2) with hp_lo | hp_hi
    · rcases le_or_gt x (1 / 2) with hx_lo | hx_hi
      · exact hnonneg_from_cert 0 1 0 1 (by norm_num) (by norm_num) cert_r2_Q11
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
      · exact hnonneg_from_cert 0 1 1 2 (by norm_num) (by norm_num) cert_r2_Q12
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
    · rcases le_or_gt x (1 / 2) with hx_lo | hx_hi
      · exact hnonneg_from_cert 1 2 0 1 (by norm_num) (by norm_num) cert_r2_Q21
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
      · exact hnonneg_from_cert 1 2 1 2 (by norm_num) (by norm_num) cert_r2_Q22
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
  linarith

private lemma cert_r1_B1 :
    checkBoxNonneg3Int 2 1 2 1 0 1 1 0 1 r1ComplementPolyInt = true := by decide
private lemma cert_r1_B2 :
    checkBoxNonneg3Int 4 1 2 2 1 2 1 0 1 r1ComplementPolyInt = true := by decide
private lemma cert_r1_B3 :
    checkBoxNonneg3Int 8 3 4 2 0 1 1 0 1 r1ComplementPolyInt = true := by decide
private lemma cert_r1_B4 :
    checkBoxNonneg3Int 8 2 3 2 0 1 1 0 1 r1ComplementPolyInt = true := by decide
private lemma cert_r1_B5 :
    checkBoxNonneg3Int 4 0 1 2 1 2 1 0 1 r1ComplementPolyInt = true := by decide
private lemma cert_r1_B6 :
    checkBoxNonneg3Int 4 0 1 4 1 2 1 0 1 r1ComplementPolyInt = true := by decide
private lemma cert_r1_B7 :
    checkBoxNonneg3Int 4 0 1 8 1 2 1 0 1 r1ComplementPolyInt = true := by decide
private lemma cert_r1_B8 :
    checkBoxNonneg3Int 8 1 2 8 0 1 1 0 1 r1ComplementPolyInt = true := by decide

private lemma h3BoundR1_le_16_outside_Q00 {p x t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (hout : 1 / 8 ≤ p ∨ 1 / 8 ≤ x) : h3BoundR1 p x t ≤ 16 := by
  have hu0 : ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ 2 * t := by norm_num; linarith
  have hu1 : 2 * t ≤ ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := by norm_num; linarith
  have hbox : ∀ (Dp : ℕ) (Lp Hp : ℤ) (Dx : ℕ) (Lx Hx : ℤ), 0 < Dp → 0 < Dx →
      Lp ≤ Hp → Lx ≤ Hx →
      checkBoxNonneg3Int Dp Lp Hp Dx Lx Hx 1 0 1 r1ComplementPolyInt = true →
      (Lp : ℝ) / (Dp : ℝ) ≤ p → p ≤ (Hp : ℝ) / (Dp : ℝ) →
      (Lx : ℝ) / (Dx : ℝ) ≤ x → x ≤ (Hx : ℝ) / (Dx : ℝ) →
      0 ≤ 8 * (16 - h3BoundR1 p x t) := by
    intro Dp Lp Hp Dx Lx Hx hDp hDx hLHp hLHx hcert hpL hpH hxL hxH
    have hev := evalPoly3Int_nonneg_of_checkBoxNonneg3Int hDp hDx (by norm_num)
      hLHp hLHx (by norm_num) hcert hpL hpH hxL hxH hu0 hu1
    rw [evalPoly3Int_r1Complement, show 2 * t / 2 = t by ring] at hev
    exact hev
  have h8 : 0 ≤ 8 * (16 - h3BoundR1 p x t) := by
    rcases le_or_gt (1 / 2 : ℝ) p with hp12 | hp12
    · exact hbox 2 1 2 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert_r1_B1
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
    · rcases le_or_gt (1 / 4 : ℝ) p with hp14 | hp14
      · rcases le_or_gt (1 / 2 : ℝ) x with hx12 | hx12
        · exact hbox 4 1 2 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert_r1_B2
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
        · rcases le_or_gt (3 / 8 : ℝ) p with hp38 | hp38
          · exact hbox 8 3 4 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              cert_r1_B3 (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith)
          · exact hbox 8 2 3 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              cert_r1_B4 (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith)
      · rcases le_or_gt (1 / 2 : ℝ) x with hx12 | hx12
        · exact hbox 4 0 1 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert_r1_B5
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
        · rcases le_or_gt (1 / 4 : ℝ) x with hx14 | hx14
          · exact hbox 4 0 1 4 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              cert_r1_B6 (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith)
          · rcases le_or_gt (1 / 8 : ℝ) x with hx18 | hx18
            · exact hbox 4 0 1 8 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                cert_r1_B7 (by norm_num; linarith) (by norm_num; linarith)
                (by norm_num; linarith) (by norm_num; linarith)
            · have hp18 : 1 / 8 ≤ p := hout.resolve_right (not_le_of_gt hx18)
              exact hbox 8 1 2 8 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                cert_r1_B8 (by norm_num; linarith) (by norm_num; linarith)
                (by norm_num; linarith) (by norm_num; linarith)
  linarith

/-! ### Explicit quadratic bound on $Q_{00} = [0, 1/8] \times [0, 1/8] \times [0, 1/2]$ -/

private noncomputable def q00Coeff0 (p u : ℝ) : ℝ :=
  (p ^ 2 / 8) *
    (256 - 64 * p - 128 * p ^ 2 + 64 * p ^ 3 - 8 * p ^ 4 + 48 * p * u - 48 * p ^ 3 * u +
      12 * p ^ 4 * u - 72 * p * u ^ 2 + 72 * p ^ 3 * u ^ 2 - 18 * p ^ 4 * u ^ 2 - 9 * p ^ 4 * u ^ 3)

private noncomputable def q00Coeff1 (p u : ℝ) : ℝ :=
  -(p * (1 - p ^ 2) / 4) *
    (96 - 56 * u + 72 * p - 36 * p * u + 48 * p ^ 2 - 16 * p ^ 2 * u + 12 * p ^ 3 -
      4 * p ^ 3 * u + 21 * p ^ 3 * u ^ 2)

private noncomputable def q00Coeff2 (p u : ℝ) : ℝ :=
  14 - 4 * p - 37 * p ^ 2 + (3 / 2 * u - 23 / 2 * u ^ 2) * p ^ 2 +
    (16 - 6 * u + 9 * u ^ 2) * p ^ 3 + (24 + 3 * u + 14 * u ^ 2) * p ^ 4 +
    (-12 + 6 * u - 9 * u ^ 2) * p ^ 5 + (-1 - 9 / 2 * u - 5 / 2 * u ^ 2) * p ^ 6

private noncomputable def q00Coeff3 (p u : ℝ) : ℝ :=
  -9 + 9 * u + (24 - 10 * u) * p + (21 - 22 * u) * p ^ 2 +
    (-16 + 6 * u) * p ^ 3 + (-15 + 17 * u) * p ^ 4 + (-8 + 4 * u) * p ^ 5 + (3 - 4 * u) * p ^ 6 +
    4 * p * (1 - p ^ 2) * (p ^ 2 - u)

private noncomputable def q00Coeff4 (p : ℝ) : ℝ :=
  2 + 4 * p - 6 * p ^ 2 - 8 * p ^ 3 + 6 * p ^ 4 + 4 * p ^ 5 - 2 * p ^ 6

private lemma q00Coeff0_ge {p u : ℝ} (hp0 : 0 ≤ p) (hp8 : p ≤ 1 / 8) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : 30 * p ^ 2 ≤ q00Coeff0 p u := by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 := by nlinarith
  have h1 : -88 ≤ -64 + 48 * u - 72 * u ^ 2 := by nlinarith
  have h2 : 56 ≤ 64 - 48 * u + 72 * u ^ 2 := by linarith [sq_nonneg (6 * u - 2)]
  have h3 : -23 ≤ -8 + 12 * u - 18 * u ^ 2 - 9 * u ^ 3 := by linarith
  have hp2 : p ^ 2 ≤ 1 / 64 := by nlinarith
  have hp3 : p ^ 3 ≤ 1 / 512 := by nlinarith
  have hp4 : p ^ 4 ≤ 1 / 4096 := by nlinarith
  have hp_lo : -88 * p ≤ (-64 + 48 * u - 72 * u ^ 2) * p :=
    mul_le_mul_of_nonneg_right h1 hp0
  have hp3_lo : 56 * p ^ 3 ≤ (64 - 48 * u + 72 * u ^ 2) * p ^ 3 :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have hp4_lo : -23 * p ^ 4 ≤ (-8 + 12 * u - 18 * u ^ 2 - 9 * u ^ 3) * p ^ 4 :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have hpoly : 240 ≤ 256 - 88 * p - 128 * p ^ 2 + 56 * p ^ 3 - 23 * p ^ 4 := by
    have : 0 ≤ p ^ 3 := by positivity
    linarith
  have hA_lo : 240 ≤ 256 - 64 * p - 128 * p ^ 2 + 64 * p ^ 3 - 8 * p ^ 4 + 48 * p * u -
      48 * p ^ 3 * u + 12 * p ^ 4 * u - 72 * p * u ^ 2 + 72 * p ^ 3 * u ^ 2 -
      18 * p ^ 4 * u ^ 2 - 9 * p ^ 4 * u ^ 3 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hA_lo (show 0 ≤ p ^ 2 / 8 by positivity)
  rw [q00Coeff0]
  linarith

private lemma q00Coeff1_ge {p u : ℝ} (hp0 : 0 ≤ p) (hp8 : p ≤ 1 / 8) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : -27 * p ≤ q00Coeff1 p u := by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hp2 : p ^ 2 ≤ 1 / 64 := by nlinarith
  have hp3 : p ^ 3 ≤ 1 / 512 := by nlinarith
  have hp3_nonneg : 0 ≤ p ^ 3 := by positivity
  have hB_hi : 96 - 56 * u + 72 * p - 36 * p * u + 48 * p ^ 2 - 16 * p ^ 2 * u + 12 * p ^ 3 -
      4 * p ^ 3 * u + 21 * p ^ 3 * u ^ 2 ≤ 108 := by
    have hpu : 0 ≤ p * u := by positivity
    have hp2u : 0 ≤ p ^ 2 * u := by positivity
    have hp3u : 0 ≤ p ^ 3 * u := by positivity
    have h21 : 21 * p ^ 3 * u ^ 2 ≤ 21 * p ^ 3 := by nlinarith
    linarith
  have hB_nonneg : 0 ≤ 96 - 56 * u + 72 * p - 36 * p * u + 48 * p ^ 2 - 16 * p ^ 2 * u +
      12 * p ^ 3 - 4 * p ^ 3 * u + 21 * p ^ 3 * u ^ 2 := by
    have hp2_nonneg : 0 ≤ p ^ 2 := by positivity
    have h1 : 36 * p * u ≤ 36 * p := by nlinarith
    have h2 : 16 * p ^ 2 * u ≤ 16 * p ^ 2 := by nlinarith
    have h3 : 4 * p ^ 3 * u ≤ 4 * p ^ 3 := by nlinarith
    have h4 : 0 ≤ 21 * p ^ 3 * u ^ 2 := by positivity
    linarith
  have hp12 : p * (1 - p ^ 2) / 4 ≤ p / 4 := by
    have : 0 ≤ p ^ 3 / 4 := by positivity
    linarith
  have hmul : (p * (1 - p ^ 2) / 4) *
      (96 - 56 * u + 72 * p - 36 * p * u + 48 * p ^ 2 - 16 * p ^ 2 * u + 12 * p ^ 3 -
        4 * p ^ 3 * u + 21 * p ^ 3 * u ^ 2) ≤ (p / 4) * 108 :=
    mul_le_mul hp12 hB_hi hB_nonneg (by positivity)
  rw [q00Coeff1]
  linarith

private lemma q00Coeff2_ge {p u : ℝ} (hp0 : 0 ≤ p) (hp8 : p ≤ 1 / 8) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : 25 / 2 ≤ q00Coeff2 p u := by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hp2 : p ^ 2 ≤ 1 / 64 := by nlinarith
  have hp5 : p ^ 5 ≤ 1 / 32768 := by
    calc p ^ 5 ≤ (1 / 8 : ℝ) ^ 5 := pow_le_pow_left₀ hp0 hp8 5
      _ = 1 / 32768 := by norm_num
  have hp6 : p ^ 6 ≤ 1 / 262144 := by
    calc p ^ 6 ≤ (1 / 8 : ℝ) ^ 6 := pow_le_pow_left₀ hp0 hp8 6
      _ = 1 / 262144 := by norm_num
  have h1 : -23 / 2 ≤ 3 / 2 * u - 23 / 2 * u ^ 2 := by nlinarith
  have h2 : 15 ≤ 16 - 6 * u + 9 * u ^ 2 := by linarith [sq_nonneg (3 * u - 1)]
  have h3 : 24 ≤ 24 + 3 * u + 14 * u ^ 2 := by nlinarith
  have h4 : -15 ≤ -12 + 6 * u - 9 * u ^ 2 := by
    have hnp : (u - 1) * (3 * u + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu1) (by linarith)
    linarith
  have h5 : -8 ≤ -1 - 9 / 2 * u - 5 / 2 * u ^ 2 := by nlinarith
  have hm1 : (-23 / 2) * p ^ 2 ≤ (3 / 2 * u - 23 / 2 * u ^ 2) * p ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have hm2 : 15 * p ^ 3 ≤ (16 - 6 * u + 9 * u ^ 2) * p ^ 3 :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have hm3 : 24 * p ^ 4 ≤ (24 + 3 * u + 14 * u ^ 2) * p ^ 4 :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have hm4 : -15 * p ^ 5 ≤ (-12 + 6 * u - 9 * u ^ 2) * p ^ 5 :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  have hm5 : -8 * p ^ 6 ≤ (-1 - 9 / 2 * u - 5 / 2 * u ^ 2) * p ^ 6 :=
    mul_le_mul_of_nonneg_right h5 (by positivity)
  have hp3_nonneg : 0 ≤ p ^ 3 := by positivity
  have hp4_nonneg : 0 ≤ p ^ 4 := by positivity
  rw [q00Coeff2]
  linarith

private lemma q00Coeff3_ge {p u : ℝ} (hp0 : 0 ≤ p) (hp8 : p ≤ 1 / 8) (hu0 : 0 ≤ u) :
    -9 ≤ q00Coeff3 p u := by
  have hp2 : p ^ 2 ≤ 1 / 64 := by nlinarith
  have hp3 : p ^ 3 ≤ 1 / 512 := by nlinarith
  have hp4 : p ^ 4 ≤ 1 / 4096 := by nlinarith
  have hp5 : p ^ 5 ≤ 1 / 32768 := by nlinarith
  have hp6 : p ^ 6 ≤ 1 / 262144 := by nlinarith
  have ha3_eq : q00Coeff3 p u + 9 =
      p * (3 * p ^ 5 - 12 * p ^ 4 - 15 * p ^ 3 - 12 * p ^ 2 + 21 * p + 24) +
        u * (-4 * p ^ 6 + 4 * p ^ 5 + 17 * p ^ 4 + 10 * p ^ 3 - 22 * p ^ 2 - 14 * p + 9) := by
    rw [q00Coeff3]; ring
  have hc0_fac : 0 ≤ 3 * p ^ 5 - 12 * p ^ 4 - 15 * p ^ 3 - 12 * p ^ 2 + 21 * p + 24 := by
    have : 0 ≤ p ^ 5 := by positivity
    linarith
  have hc0 : 0 ≤ p * (3 * p ^ 5 - 12 * p ^ 4 - 15 * p ^ 3 - 12 * p ^ 2 + 21 * p + 24) :=
    mul_nonneg hp0 hc0_fac
  have hc1 : 0 ≤ -4 * p ^ 6 + 4 * p ^ 5 + 17 * p ^ 4 + 10 * p ^ 3 - 22 * p ^ 2 - 14 * p + 9 := by
    have : 0 ≤ p ^ 3 := by positivity
    have : 0 ≤ p ^ 4 := by positivity
    have : 0 ≤ p ^ 5 := by positivity
    linarith
  linarith [mul_nonneg hu0 hc1]

private lemma q00Coeff4_ge {p : ℝ} (hp0 : 0 ≤ p) (hp8 : p ≤ 1 / 8) :
    2 ≤ q00Coeff4 p := by
  have hid : q00Coeff4 p =
      2 + 2 * p * (2 - 3 * p - 4 * p ^ 2) + 2 * p ^ 4 * (3 + 2 * p - p ^ 2) := by
    rw [q00Coeff4]; ring
  have h1 : 0 ≤ 2 * p * (2 - 3 * p - 4 * p ^ 2) := by nlinarith
  have h2 : 0 ≤ 2 * p ^ 4 * (3 + 2 * p - p ^ 2) := by
    have hp4_pos : 0 ≤ p ^ 4 := by positivity
    nlinarith
  linarith

/-- Explicit quadratic-in-`p` estimate on $Q_{00} = [0, 1/8] \times [0, 1/8] \times [0, 1/2]$:
`h3BoundR1 p x t ≤ 16` for `0 ≤ p ≤ 1/8`, `0 ≤ x ≤ 1/8`, `0 ≤ t ≤ 1/2`. -/
theorem h3BoundR1_le_16_on_Q00 {p x t : ℝ} (hp0 : 0 ≤ p) (hp8 : p ≤ 1 / 8) (hx0 : 0 ≤ x)
    (hx8 : x ≤ 1 / 8) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : h3BoundR1 p x t ≤ 16 := by
  let u : ℝ := 2 * t
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hdecomp : 16 - h3BoundR1 p x t =
      q00Coeff0 p u + q00Coeff1 p u * x + q00Coeff2 p u * x ^ 2 +
        q00Coeff3 p u * x ^ 3 + q00Coeff4 p * x ^ 4 := by
    simp only [h3BoundR1_def, h3ReducedPoly, q00Coeff0, q00Coeff1, q00Coeff2, q00Coeff3,
      q00Coeff4, u]
    ring
  have ha₀ := q00Coeff0_ge hp0 hp8 hu0 hu1
  have ha₁ := q00Coeff1_ge hp0 hp8 hu0 hu1
  have ha₂ := q00Coeff2_ge hp0 hp8 hu0 hu1
  have ha₃ := q00Coeff3_ge hp0 hp8 hu0
  have ha₄ := q00Coeff4_ge hp0 hp8
  have hF_quad : 30 * p ^ 2 - 27 * p * x + 91 / 8 * x ^ 2 ≤ 16 - h3BoundR1 p x t := by
    rw [hdecomp]
    have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
    have hx3_nonneg : 0 ≤ x ^ 3 := by positivity
    have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
    have ht1' : -27 * p * x ≤ q00Coeff1 p u * x := by nlinarith
    have ht2' : 25 / 2 * x ^ 2 ≤ q00Coeff2 p u * x ^ 2 := by nlinarith
    have ht3' : -9 * x ^ 3 ≤ q00Coeff3 p u * x ^ 3 := by nlinarith
    have ht3_bound : -9 / 8 * x ^ 2 ≤ -9 * x ^ 3 := by nlinarith
    have ht4' : 0 ≤ q00Coeff4 p * x ^ 4 := by nlinarith
    linarith
  have hsq : 0 ≤ 30 * (p - 9 / 20 * x) ^ 2 + 53 / 10 * x ^ 2 := by positivity
  have hsq_eq : 30 * (p - 9 / 20 * x) ^ 2 + 53 / 10 * x ^ 2 =
      30 * p ^ 2 - 27 * p * x + 91 / 8 * x ^ 2 := by ring
  linarith

/-- Complete bound on $R_1^*$: for all $0 \le p \le 1$, $0 \le x \le 1$, and $0 \le t \le 1 / 2$,
`h3BoundR1 p x t ≤ 16`. -/
theorem h3BoundR1_le_16 {p x t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : h3BoundR1 p x t ≤ 16 := by
  by_cases hQ : p ≤ 1 / 8 ∧ x ≤ 1 / 8
  · exact h3BoundR1_le_16_on_Q00 hp0 hQ.1 hx0 hQ.2 ht0 ht1
  · have hout : 1 / 8 ≤ p ∨ 1 / 8 ≤ x := by
      by_contra hnot
      push Not at hnot
      exact hQ ⟨hnot.1.le, hnot.2.le⟩
    exact h3BoundR1_le_16_outside_Q00 hp0 hp1 hx0 hx1 ht0 ht1 hout

/-- Master upper bound on `h3UpperPoly`: for all `p, x, y ∈ [0, 1]` and `t ∈ [0, 1/2]`,
`h3UpperPoly p x y t ≤ 16`. -/
theorem h3UpperPoly_le_16 {p x y t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    h3UpperPoly p x y t ≤ 16 := by
  calc
    h3UpperPoly p x y t ≤ h3ReducedPoly p x y t :=
      h3UpperPoly_le_h3ReducedPoly hp0 hp1 hx0 hx1 hy1 ht1
    _ ≤ max (h3BoundR1 p x t) (h3BoundR2 p x t) := h3ReducedPoly_le_max p x hy0 hy1 t
    _ ≤ 16 := max_le (h3BoundR1_le_16 hp0 hp1 hx0 hx1 ht0 ht1)
        (h3BoundR2_le_16 hp0 hp1 hx0 hx1 ht0 ht1)

end Papers.arxiv_2604_09266
