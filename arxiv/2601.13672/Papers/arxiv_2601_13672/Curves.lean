/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Liu Tian, Hasi Wulan, "The
   norm of the Hilbert matrix operator on Bergman spaces", arXiv:2601.13672,
   https://arxiv.org/abs/2601.13672, DOI: https://doi.org/10.4153/S0008439526101751. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter Curves and Quadratic Polynomial Bounds

Parameter curves `alphaLow`, `alphaUp`, `pCurve`, `pCurveMid`, `pCurveK1Lower`, `pCurveK1Upper`,
`pCurveDK`, `pCurveCritical`, `alphaCurveProp2`, `alphaCurveK1`, `alphaCurveDK`, the intersection
point `(alphaIntersectE, pIntersectE)`, the quadratic polynomial `kPoly` arising in the derivative
of the auxiliary integral `F_{p,\alpha}`, and all algebraic equivalences, nonnegativity bounds,
curve comparisons, and Remark 1 domain counterexamples from Bao, Tian, and Wulan.

## Main declarations

* `alphaDiscriminant`, `alphaLow`, `alphaUp`, `alphaQuad`, `kPoly`, `kPolyDeriv`, `kDisc`:
  the $\alpha(p)$-curves and quadratic discriminant governing `F_{p,\alpha} \le 0`.
* `kPoly_nonneg_of_alphaLow_le_le_alphaUp`, `kPoly_nonneg_of_pCurve_le`:
  nonnegativity of `kPoly p \alpha r` on $[0, 1]$ under both the $\alpha(p)$-band and the
  $p(\alpha)$-curve condition.
* `pos_of_zero_le_alphaUp`, `alphaUp_lt_sub_two_iff`, `add_two_lt_of_le_alphaUp`,
  `errata_remark1_counterexample_one_half`, `errata_remark1_counterexample_four_elevenths`:
  Remark 1 range implications and counterexamples showing that $p > 1/2$ is needed alongside
  $p > 0$, $p \neq 1/3$, and $6 p^2 - 11 p + 4 \ge 0$.
* `pCurve_lt_pCurveDK`, `pCurveK1Lower_lt_pCurveK1Upper`, `pCurve_le_pCurveK1Lower_iff`,
  `alphaLow_lt_alphaCurveProp2`, `max_prev_curves_le_alphaUp`:
  curve comparison inequalities from Remarks 3 and 4 and Section 4.

## Source correspondence

* `BTW2026arXiv.tex` (`arXiv:2601.13672v1`):
  - Introduction (i)--(vi) & `\eqref{Z::main inequ}`: `alphaLow`, `alphaUp`, `pCurveK1Lower`,
    `pCurveK1Upper`, `pCurveDK`, `pCurveDK_eq`.
  - Remark 1: `pos_of_zero_le_alphaUp`, `alphaUp_lt_sub_two_iff`,
    `four_thirds_le_of_half_lt`, `add_two_lt_of_le_alphaUp`,
    `add_two_lt_of_one_le_alphaUp`, `errata_remark1_counterexample_one_half`,
    `errata_remark1_counterexample_four_elevenths`.
  - Proof of Lemma `\ref{auxiliary}`: `kPoly`, `kPolyDeriv`, `kDisc`, `alphaQuad`,
    `kPoly_one`, `kPoly_deriv_eq_linear`, `alphaQuad_eq_sq_mul_kDisc`,
    `kDisc_nonpos_iff_alphaLow_le_and_le_alphaUp`, `kPoly_nonneg_of_alphaLow_le_le_alphaUp`.
  - Section 3 (`\label{YY1}`--`\label{YY4}`, Remarks 3--4, Figure 1): `pCurve`, `pCurveMid`,
    `pCurveCritical`, `alphaIntersectE`, `pIntersectE`, `pCurve_lt_pCurveMid`,
    `pCurveMid_le_iff_kPolyDeriv_one_nonpos`, `pCurve_le_and_lt_pCurveMid_iff`,
    `kPoly_nonneg_of_pCurve_le`, `remark3_witness_17`, `remark3_witness_20`,
    `pCurve_lt_pCurveDK`, `pCurveK1Lower_lt_pCurveK1Upper`, `pCurve_le_pCurveK1Lower_iff`,
    `pCurve_eq_pCurveK1Lower_at_E`.
  - Section 4 (`\label{ZZZZ:::1}`, Figure 2): `alphaCurveProp2`, `alphaCurveK1`,
    `alphaCurveDK`, `pCurve_le_iff_le_alphaCurveProp2`, `pCurveK1Upper_le_iff_le_alphaCurveK1`,
    `pCurveDK_le_iff_le_alphaCurveDK`, `alphaLow_lt_alphaCurveProp2`, `max_prev_curves_le_alphaUp`.

## Formalization Notes

* Remark 1 (`BTW2026arXiv.tex`, lines 196--197, 225--233) claims
  that $0 \le \alpha \le \alpha_{\mathrm{up}}(p)$ together with $6p^2 - 11p + 4 \ge 0$ and
  $p \neq 1/3$ implies $p > 0$ and $\alpha_{\mathrm{up}}(p) < p - 2$. While $p > 0$ does follow,
  `alphaUp p < p - 2` fails on $(0, 1/2] \setminus \{1/3\}$, as witnessed by
  `errata_remark1_counterexample_one_half` ($p = 1/2$, $\alpha = 0$) and
  `errata_remark1_counterexample_four_elevenths` ($p = 4/11$, $\alpha = 0$); the sharp necessary
  and sufficient condition is $1/2 < p$ (`alphaUp_lt_sub_two_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_13672

/-! ### Curve and Polynomial Definitions -/

/-- Discriminant polynomial $6 p^2 - 11 p + 4$ inside $\alpha_{\mathrm{low}}(p)$ and
$\alpha_{\mathrm{up}}(p)$. -/
def alphaDiscriminant (p : ℝ) : ℝ := 6 * p ^ 2 - 11 * p + 4

/-- Definitional expansion of `alphaDiscriminant`. -/
theorem alphaDiscriminant_def (p : ℝ) :
    alphaDiscriminant p = 6 * p ^ 2 - 11 * p + 4 := by
  rfl

/-- Lower boundary curve $\alpha_{\mathrm{low}}(p)$ in Proposition 2.1. -/
def alphaLow (p : ℝ) : ℝ :=
  (6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 -
    2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4)) / (3 * p - 1) ^ 2

/-- Definitional expansion of `alphaLow`. -/
theorem alphaLow_def (p : ℝ) :
    alphaLow p = (6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 -
      2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4)) / (3 * p - 1) ^ 2 := by
  rfl

/-- Upper boundary curve $\alpha_{\mathrm{up}}(p)$ in Theorem 4.1. -/
def alphaUp (p : ℝ) : ℝ :=
  (6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 +
    2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4)) / (3 * p - 1) ^ 2

/-- Definitional expansion of `alphaUp`. -/
theorem alphaUp_def (p : ℝ) :
    alphaUp p = (6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 +
      2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4)) / (3 * p - 1) ^ 2 := by
  rfl

/-- Parameter curve $p_3(\alpha) = (9 + 3\alpha + \sqrt{9\alpha^2 + 30\alpha + 33})/4$. -/
def pCurve (α : ℝ) : ℝ :=
  (9 + 3 * α + Real.sqrt (9 * α ^ 2 + 30 * α + 33)) / 4

/-- Definitional expansion of `pCurve`. -/
theorem pCurve_def (α : ℝ) :
    pCurve α = (9 + 3 * α + Real.sqrt (9 * α ^ 2 + 30 * α + 33)) / 4 := by
  rfl

/-- Mid-threshold curve $(9 + 3\alpha + \sqrt{9\alpha^2 + 62\alpha + 97})/4$ separating
Cases 1 and 2 of Proposition 3.1. -/
def pCurveMid (α : ℝ) : ℝ :=
  (9 + 3 * α + Real.sqrt (9 * α ^ 2 + 62 * α + 97)) / 4

/-- Definitional expansion of `pCurveMid`. -/
theorem pCurveMid_def (α : ℝ) :
    pCurveMid α = (9 + 3 * α + Real.sqrt (9 * α ^ 2 + 62 * α + 97)) / 4 := by
  rfl

/-- Lower Karapetrović curve $p_1(\alpha) = \alpha + 2 + \sqrt{(\alpha + 2)^2 - (\alpha + 2)}$. -/
def pCurveK1Lower (α : ℝ) : ℝ :=
  α + 2 + Real.sqrt ((α + 2) ^ 2 - (α + 2))

/-- Definitional expansion of `pCurveK1Lower`. -/
theorem pCurveK1Lower_def (α : ℝ) :
    pCurveK1Lower α = α + 2 + Real.sqrt ((α + 2) ^ 2 - (α + 2)) := by
  rfl

/-- Upper Karapetrović curve
$\alpha + 2 + \sqrt{(\alpha + 2)^2 - (\sqrt{2} - 1/2)(\alpha + 2)}$. -/
def pCurveK1Upper (α : ℝ) : ℝ :=
  α + 2 + Real.sqrt ((α + 2) ^ 2 - (Real.sqrt 2 - 1 / 2) * (α + 2))

/-- Definitional expansion of `pCurveK1Upper`. -/
theorem pCurveK1Upper_def (α : ℝ) :
    pCurveK1Upper α = α + 2 + Real.sqrt ((α + 2) ^ 2 - (Real.sqrt 2 - 1 / 2) * (α + 2)) := by
  rfl

/-- Dmitrović--Karapetrović and Dai curve
$p_2(\alpha) = 2 + 3\alpha/4 + \sqrt{9\alpha^2 + 40\alpha + 48}/4$. -/
def pCurveDK (α : ℝ) : ℝ :=
  2 + 3 * α / 4 + Real.sqrt (9 * α ^ 2 + 40 * α + 48) / 4

/-- Definitional expansion of `pCurveDK`. -/
theorem pCurveDK_def (α : ℝ) :
    pCurveDK α = 2 + 3 * α / 4 + Real.sqrt (9 * α ^ 2 + 40 * α + 48) / 4 := by
  rfl

/-- Critical boundedness line $p_4(\alpha) = \alpha + 2$. -/
def pCurveCritical (α : ℝ) : ℝ := α + 2

/-- Definitional expansion of `pCurveCritical`. -/
theorem pCurveCritical_def (α : ℝ) :
    pCurveCritical α = α + 2 := by
  rfl

/-- Inverse parameter curve $\alpha_3(p) = (2 p^2 - 9 p + 6)/(3 p - 3)$. -/
def alphaCurveProp2 (p : ℝ) : ℝ := (2 * p ^ 2 - 9 * p + 6) / (3 * p - 3)

/-- Definitional expansion of `alphaCurveProp2`. -/
theorem alphaCurveProp2_def (p : ℝ) :
    alphaCurveProp2 p = (2 * p ^ 2 - 9 * p + 6) / (3 * p - 3) := by
  rfl

/-- Inverse Karapetrović curve
$\alpha_1(p) = (p^2 - 4 p + 2\sqrt{2} - 1)/(2 p + 1/2 - \sqrt{2})$. -/
def alphaCurveK1 (p : ℝ) : ℝ :=
  (p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1) / (2 * p + 1 / 2 - Real.sqrt 2)

/-- Definitional expansion of `alphaCurveK1`. -/
theorem alphaCurveK1_def (p : ℝ) :
    alphaCurveK1 p =
      (p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1) / (2 * p + 1 / 2 - Real.sqrt 2) := by
  rfl

/-- Inverse Dmitrović--Karapetrović / Dai curve $\alpha_2(p) = (2 p^2 - 8 p + 2)/(3 p - 1)$. -/
def alphaCurveDK (p : ℝ) : ℝ := (2 * p ^ 2 - 8 * p + 2) / (3 * p - 1)

/-- Definitional expansion of `alphaCurveDK`. -/
theorem alphaCurveDK_def (p : ℝ) :
    alphaCurveDK p = (2 * p ^ 2 - 8 * p + 2) / (3 * p - 1) := by
  rfl

/-- $\alpha$-coordinate $(-1 + \sqrt{13})/6$ of the intersection point $E$ in Figure 1. -/
def alphaIntersectE : ℝ := (-1 + Real.sqrt 13) / 6

/-- Definitional expansion of `alphaIntersectE`. -/
theorem alphaIntersectE_def :
    alphaIntersectE = (-1 + Real.sqrt 13) / 6 := by
  rfl

/-- $p$-coordinate of the intersection point $E$ in Figure 1. -/
def pIntersectE : ℝ := pCurve alphaIntersectE

/-- Definitional expansion of `pIntersectE`. -/
theorem pIntersectE_def :
    pIntersectE = pCurve alphaIntersectE := by
  rfl

/-- Quadratic polynomial $k(r)$ appearing in $g'(r)$. -/
def kPoly (p α r : ℝ) : ℝ :=
  (3 * α / 2 + 5 - p) * r ^ 2 + ((α + 2) / p - 1) * r + ((α + 2) / p + p - 3 * α / 2 - 4)

/-- Definitional expansion of `kPoly`. -/
theorem kPoly_def (p α r : ℝ) :
    kPoly p α r =
      (3 * α / 2 + 5 - p) * r ^ 2 + ((α + 2) / p - 1) * r +
        ((α + 2) / p + p - 3 * α / 2 - 4) := by
  rfl

/-- Derivative $k'(r)$ of `kPoly p α r` with respect to $r$. -/
def kPolyDeriv (p α r : ℝ) : ℝ :=
  (3 * α + 10 - 2 * p) * r + ((α + 2) / p - 1)

/-- Definitional expansion of `kPolyDeriv`. -/
theorem kPolyDeriv_def (p α r : ℝ) :
    kPolyDeriv p α r = (3 * α + 10 - 2 * p) * r + ((α + 2) / p - 1) := by
  rfl

/-- Discriminant $\Delta_k$ of the quadratic polynomial $k(r)$. -/
def kDisc (p α : ℝ) : ℝ :=
  ((α + 2) / p - 1) ^ 2 - 4 * (3 * α / 2 + 5 - p) * ((α + 2) / p + p - 3 * α / 2 - 4)

/-- Definitional expansion of `kDisc`. -/
theorem kDisc_def (p α : ℝ) :
    kDisc p α =
      ((α + 2) / p - 1) ^ 2 - 4 * (3 * α / 2 + 5 - p) * ((α + 2) / p + p - 3 * α / 2 - 4) := by
  rfl

/-- Quadratic polynomial in $\alpha$ equal to $p^2 \Delta_k$. -/
def alphaQuad (p α : ℝ) : ℝ :=
  (3 * p - 1) ^ 2 * α ^ 2 + (-12 * p ^ 3 + 58 * p ^ 2 - 34 * p + 4) * α +
    (4 * p ^ 4 - 36 * p ^ 3 + 89 * p ^ 2 - 44 * p + 4)

/-- Definitional expansion of `alphaQuad`. -/
theorem alphaQuad_def (p α : ℝ) :
    alphaQuad p α =
      (3 * p - 1) ^ 2 * α ^ 2 + (-12 * p ^ 3 + 58 * p ^ 2 - 34 * p + 4) * α +
        (4 * p ^ 4 - 36 * p ^ 3 + 89 * p ^ 2 - 44 * p + 4) := by
  rfl

/-! ### Key Identities & Quadratic Nonnegativity -/

/-- Factorization of `alphaDiscriminant p` as `(2 * p - 1) * (3 * p - 4)`. -/
theorem alphaDiscriminant_factor (p : ℝ) :
    alphaDiscriminant p = (2 * p - 1) * (3 * p - 4) := by
  rw [alphaDiscriminant_def]
  ring

/-- Equivalence between the two closed forms of the Dmitrović--Karapetrović / Dai curve. -/
theorem pCurveDK_eq (α : ℝ) :
    pCurveDK α = 3 * α / 4 + 2 + Real.sqrt ((3 * α / 4 + 2) ^ 2 - (α + 2) / 2) := by
  rw [pCurveDK_def]
  have h16 : 9 * α ^ 2 + 40 * α + 48 = 4 ^ 2 * ((3 * α / 4 + 2) ^ 2 - (α + 2) / 2) := by ring
  rw [h16, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- Evaluation of `kPoly` at $r = 1$. -/
theorem kPoly_one {p α : ℝ} (hp : p ≠ 0) : kPoly p α 1 = 2 * (α + 2) / p := by
  rw [kPoly_def]
  field_simp [hp]
  ring

/-- Linear reduction of `kPoly` when `3 * α + 10 - 2 * p = 0`. -/
theorem kPoly_deriv_eq_linear {p α r : ℝ} (h : 3 * α + 10 - 2 * p = 0) :
    kPoly p α r = ((α + 2) / p - 1) * r + ((α + 2) / p + p - 3 * α / 2 - 4) := by
  rw [kPoly_def]
  have h0 : 3 * α / 2 + 5 - p = 0 := by linarith
  rw [h0, zero_mul, zero_add]

/-- Identity `alphaQuad p α = p ^ 2 * kDisc p α` for nonzero $p$. -/
theorem alphaQuad_eq_sq_mul_kDisc {p α : ℝ} (hp : p ≠ 0) :
    alphaQuad p α = p ^ 2 * kDisc p α := by
  rw [alphaQuad_def, kDisc_def]
  field_simp [hp]
  ring

private lemma alphaQuad_factor_roots {p α : ℝ} (hdisc : 0 ≤ alphaDiscriminant p) (hp : p ≠ 1 / 3) :
    alphaQuad p α = (3 * p - 1) ^ 2 * (α - alphaLow p) * (α - alphaUp p) := by
  have hd : 0 ≤ 6 * p ^ 2 - 11 * p + 4 := by
    rw [← alphaDiscriminant_def]
    exact hdisc
  have hsq : Real.sqrt (6 * p ^ 2 - 11 * p + 4) ^ 2 = 6 * p ^ 2 - 11 * p + 4 :=
    Real.sq_sqrt hd
  have h3p : 3 * p - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hp (by linarith))
  rw [alphaQuad_def, alphaLow_def, alphaUp_def]
  have hden : (3 * p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h3p
  have hrhs :
      (3 * p - 1) ^ 2 *
        (α - (6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 -
          2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4)) / (3 * p - 1) ^ 2) *
        (α - (6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 +
          2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4)) / (3 * p - 1) ^ 2) =
      ((3 * p - 1) ^ 2 * α - (6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 -
          2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4))) *
        ((3 * p - 1) ^ 2 * α - (6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 +
          2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4))) / (3 * p - 1) ^ 2 := by
    field_simp [hden]
  rw [hrhs, eq_div_iff hden]
  linear_combination 4 * p ^ 2 * hsq

private lemma alphaLow_le_alphaUp_of_nonneg {p : ℝ} (hp0 : 0 ≤ p)
    (hp13 : p ≠ 1 / 3) : alphaLow p ≤ alphaUp p := by
  rw [alphaLow_def, alphaUp_def]
  have h3p : 0 < (3 * p - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h ↦ hp13 (by linarith)))
  apply div_le_div_of_nonneg_right _ h3p.le
  have hsqrt : 0 ≤ 2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4) := by positivity
  linarith

/-- Equivalence `(alphaLow p ≤ α ∧ α ≤ alphaUp p) ↔ alphaQuad p α ≤ 0` when
`0 ≤ alphaDiscriminant p`, `0 ≤ p`, and `p ≠ 1 / 3`. -/
theorem alphaLow_le_and_le_alphaUp_iff_alphaQuad_nonpos {p α : ℝ}
    (hdisc : 0 ≤ alphaDiscriminant p) (hp0 : 0 ≤ p) (hp : p ≠ 1 / 3) :
    (alphaLow p ≤ α ∧ α ≤ alphaUp p) ↔ alphaQuad p α ≤ 0 := by
  rw [alphaQuad_factor_roots hdisc hp]
  have h3p : 0 < (3 * p - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h ↦ hp (by linarith)))
  have hmul :
      (3 * p - 1) ^ 2 * (α - alphaLow p) * (α - alphaUp p) ≤ 0 ↔
        (α - alphaLow p) * (α - alphaUp p) ≤ 0 := by
    rw [mul_assoc]
    constructor
    · intro h
      by_contra hgt
      push Not at hgt
      have : 0 < (3 * p - 1) ^ 2 * ((α - alphaLow p) * (α - alphaUp p)) := mul_pos h3p hgt
      linarith
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos h3p.le h
  rw [hmul, mul_nonpos_iff]
  have hlu : alphaLow p ≤ alphaUp p := alphaLow_le_alphaUp_of_nonneg hp0 hp
  constructor
  · rintro ⟨h1, h2⟩
    left
    exact ⟨sub_nonneg.mpr h1, sub_nonpos.mpr h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨sub_nonneg.mp h1, sub_nonpos.mp h2⟩
    · have h1' : α ≤ alphaLow p := sub_nonpos.mp h1
      have h2' : alphaUp p ≤ α := sub_nonneg.mp h2
      exact ⟨by linarith, by linarith⟩

private lemma alphaLow_lt_and_lt_alphaUp_of_alphaQuad_neg {p α : ℝ}
    (hdisc : 0 ≤ alphaDiscriminant p) (hp0 : 0 ≤ p) (hp : p ≠ 1 / 3)
    (hneg : alphaQuad p α < 0) :
    alphaLow p < α ∧ α < alphaUp p := by
  have hle : alphaLow p ≤ α ∧ α ≤ alphaUp p :=
    (alphaLow_le_and_le_alphaUp_iff_alphaQuad_nonpos hdisc hp0 hp).mpr hneg.le
  have hfac := alphaQuad_factor_roots hdisc hp (α := α)
  have hne1 : α ≠ alphaLow p := by
    intro heq
    rw [hfac, heq, sub_self, mul_zero, zero_mul] at hneg
    exact lt_irrefl _ hneg
  have hne2 : α ≠ alphaUp p := by
    intro heq
    rw [hfac, heq, sub_self, mul_zero] at hneg
    exact lt_irrefl _ hneg
  exact ⟨lt_of_le_of_ne hle.1 hne1.symm, lt_of_le_of_ne hle.2 hne2⟩

/-- Equivalence `kDisc p α ≤ 0 ↔ alphaLow p ≤ α ∧ α ≤ alphaUp p` for `0 < p`, `p ≠ 1/3`, and
`0 ≤ alphaDiscriminant p`. -/
theorem kDisc_nonpos_iff_alphaLow_le_and_le_alphaUp {p α : ℝ}
    (hdisc : 0 ≤ alphaDiscriminant p) (hp0 : 0 < p) (hp13 : p ≠ 1 / 3) :
    kDisc p α ≤ 0 ↔ alphaLow p ≤ α ∧ α ≤ alphaUp p := by
  rw [alphaLow_le_and_le_alphaUp_iff_alphaQuad_nonpos hdisc hp0.le hp13,
    alphaQuad_eq_sq_mul_kDisc hp0.ne']
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp0.ne'
  constructor
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hp2.le h
  · intro h
    by_contra hgt
    push Not at hgt
    have : 0 < p ^ 2 * kDisc p α := mul_pos hp2 hgt
    linarith

private lemma kPoly_complete_square (p α r : ℝ) :
    4 * (3 * α / 2 + 5 - p) * kPoly p α r = kPolyDeriv p α r ^ 2 - kDisc p α := by
  rw [kPoly_def, kPolyDeriv_def, kDisc_def]
  ring

private lemma kPoly_sub_one (p α r : ℝ) :
    kPoly p α r - kPoly p α 1 =
      (r - 1) * (kPolyDeriv p α r + kPolyDeriv p α 1) / 2 := by
  rw [kPoly_def, kPoly_def, kPolyDeriv_def, kPolyDeriv_def]
  ring

/-- Nonnegativity of `kPoly p α r` on `[0, 1]` under the $\alpha(p)$-band condition
(Lemma 2.3). -/
theorem kPoly_nonneg_of_alphaLow_le_le_alphaUp {p α : ℝ} (hα2 : 0 < α + 2) (hpα : α + 2 < p)
    (hdisc : 0 ≤ alphaDiscriminant p) (hp13 : p ≠ 1 / 3) (hlow : alphaLow p ≤ α)
    (hup : α ≤ alphaUp p) : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ kPoly p α r := by
  have hp0 : 0 < p := by linarith
  have hkdisc : kDisc p α ≤ 0 :=
    (kDisc_nonpos_iff_alphaLow_le_and_le_alphaUp hdisc hp0 hp13).mpr ⟨hlow, hup⟩
  have hk1 : 0 < kPoly p α 1 := by
    rw [kPoly_one hp0.ne']
    positivity
  have hcs1 := kPoly_complete_square p α 1
  have hA_nonneg : 0 ≤ 3 * α / 2 + 5 - p := by
    have h4Ak1 : 0 ≤ 4 * (3 * α / 2 + 5 - p) * kPoly p α 1 := by
      rw [hcs1]
      nlinarith [sq_nonneg (kPolyDeriv p α 1)]
    by_contra hlt
    push Not at hlt
    have : 4 * (3 * α / 2 + 5 - p) * kPoly p α 1 < 0 := by nlinarith
    linarith
  intro r hr
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hApos
  · have hlin : 3 * α + 10 - 2 * p = 0 := by linarith
    rw [kPoly_deriv_eq_linear hlin]
    have hB : (α + 2) / p - 1 < 0 := by
      rw [sub_neg, div_lt_one hp0]
      exact hpα
    have hk1_lin : ((α + 2) / p - 1) * 1 + ((α + 2) / p + p - 3 * α / 2 - 4) =
        kPoly p α 1 := by
      rw [← kPoly_deriv_eq_linear hlin]
    nlinarith [hr.2]
  · have hcs := kPoly_complete_square p α r
    have hrhs : 0 ≤ kPolyDeriv p α r ^ 2 - kDisc p α := by nlinarith [sq_nonneg (kPolyDeriv p α r)]
    have hmul : 0 ≤ 4 * (3 * α / 2 + 5 - p) * kPoly p α r := hcs ▸ hrhs
    exact nonneg_of_mul_nonneg_right hmul (by linarith)

/-! ### Remark 1 Range Implications & Errata Counterexamples -/

/-- From `0 ≤ alphaUp p` and `p ≠ 1 / 3`, Remark 1 deduces `0 < p` (note that `p ≤ 0`
automatically gives `0 < 6 * p ^ 2 - 11 * p + 4 = alphaDiscriminant p`). -/
theorem pos_of_zero_le_alphaUp {p : ℝ} (hp13 : p ≠ 1 / 3) (h0 : 0 ≤ alphaUp p) : 0 < p := by
  by_contra hp
  push Not at hp
  rw [alphaUp_def] at h0
  have hden : 0 < (3 * p - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h ↦ hp13 (by linarith)))
  have hnum : 0 ≤ 6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 +
      2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4) := by
    have hmul := (le_div_iff₀ hden).mp h0
    linarith
  have hp3 : p ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hp
  have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
  have hsqrt : 2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

private lemma alphaQuad_sub_two (p : ℝ) : alphaQuad p (p - 2) = p ^ 3 * (p + 4) := by
  rw [alphaQuad_def]
  ring

private lemma sub_two_sub_alphaMid (p : ℝ) :
    (p - 2) * (3 * p - 1) ^ 2 - (6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2) =
      p * (3 * p ^ 2 + 5 * p - 4) := by
  ring

/-- Sharp equivalence for Remark 1: under `0 < p`, `0 ≤ alphaDiscriminant p`, and `p ≠ 1 / 3`,
`alphaUp p < p - 2` holds if and only if `1 / 2 < p`. -/
theorem alphaUp_lt_sub_two_iff {p : ℝ} (hp : 0 < p) (hdisc : 0 ≤ alphaDiscriminant p)
    (hp13 : p ≠ 1 / 3) : alphaUp p < p - 2 ↔ 1 / 2 < p := by
  have hden : 0 < (3 * p - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h ↦ hp13 (by linarith)))
  have hqpos : 0 < alphaQuad p (p - 2) := by
    rw [alphaQuad_sub_two]
    positivity
  have hnotmem : ¬ (alphaLow p ≤ p - 2 ∧ p - 2 ≤ alphaUp p) := by
    rw [alphaLow_le_and_le_alphaUp_iff_alphaQuad_nonpos hdisc hp.le hp13]
    linarith
  constructor
  · intro hlt
    by_contra hhalf
    push Not at hhalf
    have hpoly : 3 * p ^ 2 + 5 * p - 4 < 0 := by nlinarith
    have hmid_diff := sub_two_sub_alphaMid p
    have hmid_lt : (p - 2) * (3 * p - 1) ^ 2 < 6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 := by
      have : p * (3 * p ^ 2 + 5 * p - 4) < 0 := mul_neg_of_pos_of_neg hp hpoly
      linarith
    have hsqrt_nn : 0 ≤ 2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4) := by positivity
    have hlt_num : (p - 2) * (3 * p - 1) ^ 2 <
        6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 + 2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4) := by
      linarith
    have : p - 2 < alphaUp p := by
      rw [alphaUp_def, lt_div_iff₀ hden]
      exact hlt_num
    linarith
  · intro hhalf
    have hfac := alphaDiscriminant_factor p
    have h43 : 4 / 3 ≤ p := by nlinarith
    have hpoly : 0 < 3 * p ^ 2 + 5 * p - 4 := by nlinarith
    have hmid_diff := sub_two_sub_alphaMid p
    have hmid_lt : 6 * p ^ 3 - 29 * p ^ 2 + 17 * p - 2 < (p - 2) * (3 * p - 1) ^ 2 := by
      have : 0 < p * (3 * p ^ 2 + 5 * p - 4) := mul_pos hp hpoly
      linarith
    have hlow_lt : alphaLow p < p - 2 := by
      rw [alphaLow_def, div_lt_iff₀ hden]
      have hsqrt_nn : 0 ≤ 2 * p * Real.sqrt (6 * p ^ 2 - 11 * p + 4) := by positivity
      linarith
    by_contra hge
    push Not at hge
    exact hnotmem ⟨hlow_lt.le, hge⟩

/-- Under `1 / 2 < p` and `0 ≤ alphaDiscriminant p`, the second root gives `4 / 3 ≤ p`. -/
theorem four_thirds_le_of_half_lt {p : ℝ} (hp : 1 / 2 < p) (hdisc : 0 ≤ alphaDiscriminant p) :
    4 / 3 ≤ p := by
  have hfac := alphaDiscriminant_factor p
  nlinarith

/-- Corrected Remark 1 domain deduction: `1 / 2 < p` together with `0 ≤ alphaDiscriminant p`,
`p ≠ 1 / 3`, and `α ≤ alphaUp p` yields `α + 2 < p`. -/
theorem add_two_lt_of_le_alphaUp {p α : ℝ} (hp : 1 / 2 < p)
    (hdisc : 0 ≤ alphaDiscriminant p) (hp13 : p ≠ 1 / 3) (hαu : α ≤ alphaUp p) : α + 2 < p := by
  have hup := (alphaUp_lt_sub_two_iff (by linarith) hdisc hp13).mpr hp
  linarith

/-- Variant of `add_two_lt_of_le_alphaUp` with the hypothesis `1 ≤ p`. -/
theorem add_two_lt_of_one_le_alphaUp {p α : ℝ} (hp : 1 ≤ p)
    (hdisc : 0 ≤ alphaDiscriminant p) (hp13 : p ≠ 1 / 3) (hαu : α ≤ alphaUp p) : α + 2 < p :=
  add_two_lt_of_le_alphaUp (by linarith) hdisc hp13 hαu

/-- Errata counterexample for Remark 1 at $p = 1/2$, $\alpha = 0$: all stated conditions hold
while `alphaUp (1 / 2) = 0`, `¬ (0 + 2 < 1 / 2)`, and `¬ (alphaUp (1 / 2) < 1 / 2 - 2)`. -/
theorem errata_remark1_counterexample_one_half :
    (0 : ℝ) < 1 / 2 ∧ 0 ≤ alphaDiscriminant (1 / 2) ∧ (1 / 2 : ℝ) ≠ 1 / 3 ∧
      max (alphaLow (1 / 2)) 0 ≤ 0 ∧ (0 : ℝ) ≤ alphaUp (1 / 2) ∧
      ¬ ((0 : ℝ) + 2 < 1 / 2) ∧ ¬ (alphaUp (1 / 2) < 1 / 2 - 2) := by
  have hdisc : alphaDiscriminant (1 / 2) = 0 := by rw [alphaDiscriminant_def]; norm_num
  have hlow : alphaLow (1 / 2) = 0 := by rw [alphaLow_def]; norm_num
  have hup : alphaUp (1 / 2) = 0 := by rw [alphaUp_def]; norm_num
  refine ⟨by norm_num, by linarith, by norm_num, ?_, ?_, by norm_num, ?_⟩
  · rw [hlow]; norm_num
  · rw [hup]
  · rw [hup]; norm_num

/-- Errata counterexample for Remark 1 at $p = 4/11$, $\alpha = 0$: all stated conditions hold
while `¬ (0 + 2 < 4 / 11)`, `¬ (alphaUp (4 / 11) < 4 / 11 - 2)`, and additionally
`Real.pi / Real.sin ((0 + 2) * Real.pi / (4 / 11)) < 0`. -/
theorem errata_remark1_counterexample_four_elevenths :
    (0 : ℝ) < 4 / 11 ∧ 0 ≤ alphaDiscriminant (4 / 11) ∧ (4 / 11 : ℝ) ≠ 1 / 3 ∧
      max (alphaLow (4 / 11)) 0 ≤ 0 ∧ (0 : ℝ) ≤ alphaUp (4 / 11) ∧
      ¬ ((0 : ℝ) + 2 < 4 / 11) ∧ ¬ (alphaUp (4 / 11) < 4 / 11 - 2) ∧
      Real.pi / Real.sin ((0 + 2) * Real.pi / (4 / 11 : ℝ)) < 0 := by
  have hdisc : 0 ≤ alphaDiscriminant (4 / 11) := by rw [alphaDiscriminant_def]; norm_num
  have hq : alphaQuad (4 / 11) 0 ≤ 0 := by rw [alphaQuad_def]; norm_num
  have hband : alphaLow (4 / 11) ≤ 0 ∧ 0 ≤ alphaUp (4 / 11) :=
    (alphaLow_le_and_le_alphaUp_iff_alphaQuad_nonpos hdisc (by norm_num) (by norm_num)).mpr hq
  have hnot : ¬ (alphaUp (4 / 11) < 4 / 11 - 2) := by
    rw [alphaUp_lt_sub_two_iff (by norm_num) hdisc (by norm_num)]
    norm_num
  have hsin : Real.sin ((0 + 2) * Real.pi / (4 / 11 : ℝ)) = -1 := by
    have harg :
        (0 + 2) * Real.pi / (4 / 11 : ℝ) = -(Real.pi / 2) + (3 : ℕ) * (2 * Real.pi) := by
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  refine ⟨by norm_num, hdisc, by norm_num, max_le hband.1 le_rfl, hband.2, by norm_num, hnot, ?_⟩
  rw [hsin, div_neg, div_one]
  exact neg_lt_zero.mpr Real.pi_pos

/-! ### Proposition 3.1 Curve Lemmas -/

/-- For `0 ≤ α`, `pCurveCritical α < pCurve α`, i.e. `α + 2 < pCurve α`. -/
theorem pCurveCritical_lt_pCurve {α : ℝ} (hα : 0 ≤ α) : pCurveCritical α < pCurve α := by
  rw [pCurveCritical_def, pCurve_def]
  have hsq : (α - 1) ^ 2 < 9 * α ^ 2 + 30 * α + 33 := by nlinarith [sq_nonneg (α + 2)]
  have hlt : α - 1 < Real.sqrt (9 * α ^ 2 + 30 * α + 33) := by
    rcases le_or_gt (α - 1) 0 with hle | hpos
    · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (by nlinarith))
    · exact (Real.lt_sqrt hpos.le).mpr hsq
  linarith

/-- For `0 ≤ α`, `3 * α / 2 + 3 ≤ pCurve α`. -/
theorem three_halves_add_three_le_pCurve {α : ℝ} (hα : 0 ≤ α) :
    3 * α / 2 + 3 ≤ pCurve α := by
  rw [pCurve_def]
  have hsq : (3 * α + 3) ^ 2 ≤ 9 * α ^ 2 + 30 * α + 33 := by linarith
  have hle : 3 * α + 3 ≤ Real.sqrt (9 * α ^ 2 + 30 * α + 33) :=
    (Real.le_sqrt (by linarith) (by nlinarith)).mpr hsq
  linarith

/-- For `0 ≤ α`, `pCurve α < pCurveMid α`. -/
theorem pCurve_lt_pCurveMid {α : ℝ} (hα : 0 ≤ α) : pCurve α < pCurveMid α := by
  rw [pCurve_def, pCurveMid_def]
  have hlt : Real.sqrt (9 * α ^ 2 + 30 * α + 33) < Real.sqrt (9 * α ^ 2 + 62 * α + 97) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
  linarith

/-- Equivalence `pCurveMid α ≤ p ↔ kPolyDeriv p α 1 ≤ 0` for `0 ≤ α` and
`0 < p`. -/
theorem pCurveMid_le_iff_kPolyDeriv_one_nonpos {p α : ℝ} (hα : 0 ≤ α) (hp : 0 < p) :
    pCurveMid α ≤ p ↔ kPolyDeriv p α 1 ≤ 0 := by
  rw [pCurveMid_def, kPolyDeriv_def]
  have hclear : (3 * α + 10 - 2 * p) * 1 + ((α + 2) / p - 1) ≤ 0 ↔
      0 ≤ 2 * p ^ 2 - (3 * α + 9) * p - (α + 2) := by
    have hmul : (3 * α + 10 - 2 * p) * 1 + ((α + 2) / p - 1) =
        -(2 * p ^ 2 - (3 * α + 9) * p - (α + 2)) / p := by
      field_simp [hp.ne']
      ring
    rw [hmul, div_nonpos_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · linarith
      · linarith
    · intro h
      right
      exact ⟨by linarith, hp.le⟩
  rw [hclear]
  have hquad : 2 * p ^ 2 - (3 * α + 9) * p - (α + 2) =
      (1 / 8) * ((4 * p - (9 + 3 * α)) ^ 2 - (9 * α ^ 2 + 62 * α + 97)) := by ring
  rw [hquad]
  have hdiff : 0 ≤ (1 / 8 : ℝ) * ((4 * p - (9 + 3 * α)) ^ 2 - (9 * α ^ 2 + 62 * α + 97)) ↔
      9 * α ^ 2 + 62 * α + 97 ≤ (4 * p - (9 + 3 * α)) ^ 2 := by
    constructor <;> intro h <;> linarith
  rw [hdiff]
  have hrad : 0 ≤ 9 * α ^ 2 + 62 * α + 97 := by nlinarith
  have hsq : Real.sqrt (9 * α ^ 2 + 62 * α + 97) ^ 2 = 9 * α ^ 2 + 62 * α + 97 :=
    Real.sq_sqrt hrad
  constructor
  · intro hle
    have h4 : Real.sqrt (9 * α ^ 2 + 62 * α + 97) ≤ 4 * p - (9 + 3 * α) := by linarith
    have hsq_le := sq_le_sq' (by linarith [Real.sqrt_nonneg (9 * α ^ 2 + 62 * α + 97)]) h4
    linarith [hsq]
  · intro hsq_le
    have hneg : 9 + 3 * α < Real.sqrt (9 * α ^ 2 + 62 * α + 97) := by
      have h1 : (9 + 3 * α) ^ 2 < 9 * α ^ 2 + 62 * α + 97 := by linarith
      exact (Real.lt_sqrt (by linarith)).mpr h1
    have habs : Real.sqrt (9 * α ^ 2 + 62 * α + 97) ≤ |4 * p - (9 + 3 * α)| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    rcases le_or_gt (9 + 3 * α) (4 * p) with hge | hlt
    · rw [abs_of_nonneg (by linarith)] at habs
      linarith
    · exfalso
      rw [abs_of_neg (by linarith)] at habs
      linarith

/-- Equivalence characterizing `pCurve α ≤ p ∧ p < pCurveMid α`
for `0 ≤ α` and `α + 2 < p`. -/
theorem pCurve_le_and_lt_pCurveMid_iff {p α : ℝ} (hα : 0 ≤ α) (hp : α + 2 < p) :
    (pCurve α ≤ p ∧ p < pCurveMid α) ↔
      (0 ≤ (α + 2) / p + 2 * p / 3 - α - 3 ∧ 0 < kPolyDeriv p α 1) := by
  have hp0 : 0 < p := by linarith
  have hsecond : p < pCurveMid α ↔ 0 < kPolyDeriv p α 1 := by
    rw [← not_le, ← not_le]
    exact not_congr (pCurveMid_le_iff_kPolyDeriv_one_nonpos hα hp0)
  rw [hsecond]
  refine and_congr_left' ?_
  rw [pCurve_def]
  have hclear : 0 ≤ (α + 2) / p + 2 * p / 3 - α - 3 ↔
      0 ≤ 2 * p ^ 2 - (3 * α + 9) * p + (3 * α + 6) := by
    have hmul : (α + 2) / p + 2 * p / 3 - α - 3 =
        (2 * p ^ 2 - (3 * α + 9) * p + (3 * α + 6)) / (3 * p) := by
      field_simp [hp0.ne']
      ring
    rw [hmul, div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact h1
      · linarith
    · intro h1
      left
      exact ⟨h1, by linarith⟩
  rw [hclear]
  have hquad : 2 * p ^ 2 - (3 * α + 9) * p + (3 * α + 6) =
      (1 / 8) * ((4 * p - (9 + 3 * α)) ^ 2 - (9 * α ^ 2 + 30 * α + 33)) := by ring
  rw [hquad]
  have hdiff : 0 ≤ (1 / 8 : ℝ) * ((4 * p - (9 + 3 * α)) ^ 2 - (9 * α ^ 2 + 30 * α + 33)) ↔
      9 * α ^ 2 + 30 * α + 33 ≤ (4 * p - (9 + 3 * α)) ^ 2 := by
    constructor <;> intro h <;> linarith
  rw [hdiff]
  have hrad : 0 ≤ 9 * α ^ 2 + 30 * α + 33 := by nlinarith
  have hsq : Real.sqrt (9 * α ^ 2 + 30 * α + 33) ^ 2 = 9 * α ^ 2 + 30 * α + 33 :=
    Real.sq_sqrt hrad
  constructor
  · intro hle
    have h4 : Real.sqrt (9 * α ^ 2 + 30 * α + 33) ≤ 4 * p - (9 + 3 * α) := by linarith
    have hsq_le := sq_le_sq' (by linarith [Real.sqrt_nonneg (9 * α ^ 2 + 30 * α + 33)]) h4
    linarith [hsq]
  · intro hsq_le
    have habs : Real.sqrt (9 * α ^ 2 + 30 * α + 33) ≤ |4 * p - (9 + 3 * α)| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    rcases le_or_gt (9 + 3 * α) (4 * p) with hge | hlt
    · rw [abs_of_nonneg (by linarith)] at habs
      linarith
    · exfalso
      have hcrit : (4 * p - (9 + 3 * α)) ^ 2 < 9 * α ^ 2 + 30 * α + 33 := by
        have hlo : 4 * (α + 2) < 4 * p := by linarith
        nlinarith [sq_nonneg (α + 2)]
      linarith

/-- Nonnegativity of `kPoly p α r` on `[0, 1]` for `0 ≤ α` and `pCurve α ≤ p`
(Proposition 3.1, `\label{YY1}`--`\label{YY4}`). -/
theorem kPoly_nonneg_of_pCurve_le {p α : ℝ} (hα : 0 ≤ α) (hp : pCurve α ≤ p) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ kPoly p α r := by
  have hcrit : α + 2 < p := by
    have h1 := pCurveCritical_lt_pCurve hα
    rw [pCurveCritical_def] at h1
    linarith
  have hp0 : 0 < p := by linarith
  have h32 : 3 * α / 2 + 3 ≤ p := le_trans (three_halves_add_three_le_pCurve hα) hp
  have hk1 : 0 < kPoly p α 1 := by
    rw [kPoly_one hp0.ne']
    positivity
  have hB : (α + 2) / p - 1 < 0 := by
    rw [sub_neg, div_lt_one hp0]
    exact hcrit
  rcases eq_or_ne (3 * α + 10 - 2 * p) 0 with hlin | hne
  · intro r hr
    rw [kPoly_deriv_eq_linear hlin]
    have hk1_lin : ((α + 2) / p - 1) * 1 + ((α + 2) / p + p - 3 * α / 2 - 4) =
        kPoly p α 1 := by
      rw [← kPoly_deriv_eq_linear hlin]
    nlinarith [hr.2]
  · rcases le_or_gt (pCurveMid α) p with hmid | hlt_mid
    · have hk'1 : kPolyDeriv p α 1 ≤ 0 :=
        (pCurveMid_le_iff_kPolyDeriv_one_nonpos hα hp0).mp hmid
      have hk'0 : kPolyDeriv p α 0 < 0 := by
        rw [kPolyDeriv_def, mul_zero, zero_add]
        exact hB
      intro r hr
      have hk'r : kPolyDeriv p α r ≤ 0 := by
        have hlin_r : kPolyDeriv p α r =
            (1 - r) * kPolyDeriv p α 0 + r * kPolyDeriv p α 1 := by
          rw [kPolyDeriv_def, kPolyDeriv_def, kPolyDeriv_def]
          ring
        rw [hlin_r]
        have h1 : (1 - r) * kPolyDeriv p α 0 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.2]) hk'0.le
        have h2 : r * kPolyDeriv p α 1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hr.1 hk'1
        linarith
      have hsub := kPoly_sub_one p α r
      have hprod : 0 ≤ (r - 1) * (kPolyDeriv p α r + kPolyDeriv p α 1) / 2 :=
        div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [hr.2]) (by linarith))
          (by norm_num)
      linarith
    · obtain ⟨hyy3, hk'1⟩ := (pCurve_le_and_lt_pCurveMid_iff hα hcrit).mp ⟨hp, hlt_mid⟩
      have hk0 : 0 ≤ (α + 2) / p + p - 3 * α / 2 - 4 := by linarith
      have hA_pos : 0 < 3 * α / 2 + 5 - p := by
        rw [kPolyDeriv_def] at hk'1
        linarith
      have hkdisc_le : kDisc p α ≤ 0 := by
        have hk'1_val : 0 < (3 * α + 10 - 2 * p) * 1 + ((α + 2) / p - 1) := by
          rwa [← kPolyDeriv_def]
        have h2 : -((α + 2) / p - 1) ≤ 3 * α + 10 - 2 * p := by linarith
        have h1 : 2 * (-((α + 2) / p - 1)) * ((α + 2) / p + p - 3 * α / 2 - 4) ≤
            2 * (3 * α + 10 - 2 * p) * ((α + 2) / p + p - 3 * α / 2 - 4) := by
          nlinarith
        have hfac : ((α + 2) / p - 1) ^ 2 +
            2 * ((α + 2) / p - 1) * ((α + 2) / p + p - 3 * α / 2 - 4) =
            3 * ((α + 2) / p - 1) * ((α + 2) / p + 2 * p / 3 - α - 3) := by ring
        have hprod_le :
            3 * ((α + 2) / p - 1) * ((α + 2) / p + 2 * p / 3 - α - 3) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hyy3
        rw [kDisc_def]
        linarith
      intro r _hr
      have hcs := kPoly_complete_square p α r
      have hrhs : 0 ≤ kPolyDeriv p α r ^ 2 - kDisc p α := by
        nlinarith [sq_nonneg (kPolyDeriv p α r)]
      exact nonneg_of_mul_nonneg_right (hcs ▸ hrhs) (by linarith)

/-! ### Remarks 3 & 4 and Section 4 Curve Comparisons -/

/-- Remark 3 witness at `p = 17, α = 9`: `p = 17` lies in the Proposition 2.1 band for `α = 9`
while `17 < pCurve 9`. -/
theorem remark3_witness_17 :
    0 ≤ alphaDiscriminant 17 ∧ (17 : ℝ) ≠ 1 / 3 ∧
      max (alphaLow 17) 0 ≤ 9 ∧ 9 ≤ alphaUp 17 ∧ (17 : ℝ) < pCurve 9 := by
  have hdisc : 0 ≤ alphaDiscriminant 17 := by rw [alphaDiscriminant_def]; norm_num
  have hq : alphaQuad 17 9 ≤ 0 := by rw [alphaQuad_def]; norm_num
  have hband : alphaLow 17 ≤ 9 ∧ 9 ≤ alphaUp 17 :=
    (alphaLow_le_and_le_alphaUp_iff_alphaQuad_nonpos hdisc (by norm_num) (by norm_num)).mpr hq
  have hp : (17 : ℝ) < pCurve 9 := by
    rw [pCurve_def, show (9 : ℝ) * 9 ^ 2 + 30 * 9 + 33 = 1032 by norm_num]
    have hsq : (32 : ℝ) < Real.sqrt 1032 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  exact ⟨hdisc, by norm_num, max_le hband.1 (by norm_num), hband.2, hp⟩

/-- Remark 3 witness at `p = 20, α = 9`: `pCurve 9 ≤ 20` while `9 < alphaLow 20`. -/
theorem remark3_witness_20 :
    0 ≤ alphaDiscriminant 20 ∧ (20 : ℝ) ≠ 1 / 3 ∧
      pCurve 9 ≤ 20 ∧ (9 : ℝ) < alphaLow 20 := by
  have hdisc : 0 ≤ alphaDiscriminant 20 := by rw [alphaDiscriminant_def]; norm_num
  have hp : pCurve 9 ≤ 20 := by
    rw [pCurve_def, show (9 : ℝ) * 9 ^ 2 + 30 * 9 + 33 = 1032 by norm_num]
    have hsq : Real.sqrt 1032 ≤ 44 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith
  have hlow : (9 : ℝ) < alphaLow 20 := by
    rw [alphaLow_def, show (6 : ℝ) * 20 ^ 2 - 11 * 20 + 4 = 2184 by norm_num]
    have h1 : Real.sqrt 2184 < 5409 / 40 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsq : 2 * 20 * Real.sqrt 2184 < 5409 := by linarith
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  exact ⟨hdisc, by norm_num, hp, hlow⟩

/-- For `0 ≤ α`, `pCurve α < pCurveDK α` (Remark 4). -/
theorem pCurve_lt_pCurveDK {α : ℝ} (hα : 0 ≤ α) : pCurve α < pCurveDK α := by
  rw [pCurve_def, pCurveDK_def]
  have hsq : (9 * α ^ 2 + 30 * α + 33) < (5 * α + 7) ^ 2 := by nlinarith
  have hsqrt1 : Real.sqrt (9 * α ^ 2 + 30 * α + 33) < 5 * α + 7 :=
    (Real.sqrt_lt (by nlinarith) (by linarith)).mpr hsq
  have hsqrt2 : (1 + Real.sqrt (9 * α ^ 2 + 30 * α + 33)) ^ 2 < 9 * α ^ 2 + 40 * α + 48 := by
    have hsq1 : Real.sqrt (9 * α ^ 2 + 30 * α + 33) ^ 2 = 9 * α ^ 2 + 30 * α + 33 :=
      Real.sq_sqrt (by nlinarith)
    nlinarith
  have hlt : 1 + Real.sqrt (9 * α ^ 2 + 30 * α + 33) < Real.sqrt (9 * α ^ 2 + 40 * α + 48) :=
    (Real.lt_sqrt (by positivity)).mpr hsqrt2
  linarith

/-- For `0 < α`, `pCurveK1Lower α < pCurveK1Upper α` (Eq. (iv) / Remark 4). -/
theorem pCurveK1Lower_lt_pCurveK1Upper {α : ℝ} (hα : 0 < α) :
    pCurveK1Lower α < pCurveK1Upper α := by
  rw [pCurveK1Lower_def, pCurveK1Upper_def]
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_two_lt_three_halves
  have hlt : (α + 2) ^ 2 - (α + 2) < (α + 2) ^ 2 - (Real.sqrt 2 - 1 / 2) * (α + 2) := by
    nlinarith
  have hnn : 0 ≤ (α + 2) ^ 2 - (α + 2) := by nlinarith
  linarith [Real.sqrt_lt_sqrt hnn hlt]

private lemma alphaIntersectE_sq_eq :
    3 * alphaIntersectE ^ 2 + alphaIntersectE - 1 = 0 := by
  rw [alphaIntersectE_def]
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 12 : ℝ) * hsq

private lemma three_sq_add_sub_one_nonneg_iff {α : ℝ} (hα : 0 < α) :
    0 ≤ 3 * α ^ 2 + α - 1 ↔ alphaIntersectE ≤ α := by
  have hfac : 36 * (3 * α ^ 2 + α - 1) = 3 * ((6 * α + 1) ^ 2 - 13) := by ring
  rw [alphaIntersectE_def]
  have hle : 0 ≤ 3 * α ^ 2 + α - 1 ↔ 13 ≤ (6 * α + 1) ^ 2 := by
    constructor <;> intro h <;> linarith
  rw [hle]
  have hpos : 0 < 6 * α + 1 := by linarith
  constructor
  · intro h13
    have hsqrt : Real.sqrt 13 ≤ Real.sqrt ((6 * α + 1) ^ 2) := Real.sqrt_le_sqrt h13
    rw [Real.sqrt_sq hpos.le] at hsqrt
    linarith
  · intro hE
    have hsqrt : Real.sqrt 13 ≤ 6 * α + 1 := by linarith
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg 13]) hsqrt
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    linarith

/-- For `0 < α`, `pCurve α ≤ pCurveK1Lower α` holds if and only if `alphaIntersectE ≤ α`
(Remark 4, `\label{GG-1}`--`\label{GG-2}`). -/
theorem pCurve_le_pCurveK1Lower_iff {α : ℝ} (hα : 0 < α) :
    pCurve α ≤ pCurveK1Lower α ↔ alphaIntersectE ≤ α := by
  rw [pCurve_def, pCurveK1Lower_def]
  have hrad1 : 0 ≤ 9 * α ^ 2 + 30 * α + 33 := by nlinarith
  have hrad2 : 0 ≤ (α + 2) ^ 2 - (α + 2) := by nlinarith
  have hsq1 : Real.sqrt (9 * α ^ 2 + 30 * α + 33) ^ 2 = 9 * α ^ 2 + 30 * α + 33 :=
    Real.sq_sqrt hrad1
  have hsq2 : Real.sqrt ((α + 2) ^ 2 - (α + 2)) ^ 2 = (α + 2) ^ 2 - (α + 2) :=
    Real.sq_sqrt hrad2
  have heq : ((9 + 3 * α + Real.sqrt (9 * α ^ 2 + 30 * α + 33)) / 4 ≤
      α + 2 + Real.sqrt ((α + 2) ^ 2 - (α + 2))) ↔
      1 - α + Real.sqrt (9 * α ^ 2 + 30 * α + 33) ≤ 4 * Real.sqrt ((α + 2) ^ 2 - (α + 2)) := by
    constructor <;> intro h <;> linarith
  rw [heq, ← three_sq_add_sub_one_nonneg_iff hα]
  rcases le_or_gt 1 α with hge1 | hlt1
  · constructor
    · intro _
      nlinarith
    · intro _
      have hsq : 9 * α ^ 2 + 30 * α + 33 ≤ 16 * ((α + 2) ^ 2 - (α + 2)) := by nlinarith
      have hrt : Real.sqrt (9 * α ^ 2 + 30 * α + 33) ≤ 4 * Real.sqrt ((α + 2) ^ 2 - (α + 2)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
  · have hpos1 : 0 < 1 - α := by linarith
    have hposL : 0 < 1 - α + Real.sqrt (9 * α ^ 2 + 30 * α + 33) := by positivity
    have hsq_equiv :
        1 - α + Real.sqrt (9 * α ^ 2 + 30 * α + 33) ≤ 4 * Real.sqrt ((α + 2) ^ 2 - (α + 2)) ↔
          (1 - α) * Real.sqrt (9 * α ^ 2 + 30 * α + 33) ≤ 3 * α ^ 2 + 10 * α - 1 := by
      have hsq_le :
          (1 - α + Real.sqrt (9 * α ^ 2 + 30 * α + 33)) ^ 2 ≤
            (4 * Real.sqrt ((α + 2) ^ 2 - (α + 2))) ^ 2 ↔
          (1 - α) * Real.sqrt (9 * α ^ 2 + 30 * α + 33) ≤ 3 * α ^ 2 + 10 * α - 1 := by
        have hid : (1 - α + Real.sqrt (9 * α ^ 2 + 30 * α + 33)) ^ 2 -
            (4 * Real.sqrt ((α + 2) ^ 2 - (α + 2))) ^ 2 =
            2 * ((1 - α) * Real.sqrt (9 * α ^ 2 + 30 * α + 33) - (3 * α ^ 2 + 10 * α - 1)) := by
          linear_combination hsq1 - 16 * hsq2
        constructor <;> intro h <;> linarith
      rw [← hsq_le]
      constructor
      · intro h
        exact sq_le_sq' (by linarith) h
      · intro h
        exact le_of_sq_le_sq h (by positivity)
    rw [hsq_equiv]
    rcases lt_or_ge (3 * α ^ 2 + 10 * α - 1) 0 with hneg | hnonneg
    · constructor
      · intro h
        exfalso
        have hposP : 0 ≤ (1 - α) * Real.sqrt (9 * α ^ 2 + 30 * α + 33) := by positivity
        linarith
      · intro h
        exfalso
        linarith
    · have hid : (3 * α ^ 2 + 10 * α - 1) ^ 2 -
          ((1 - α) * Real.sqrt (9 * α ^ 2 + 30 * α + 33)) ^ 2 =
          16 * (α + 2) * (3 * α ^ 2 + α - 1) := by
        linear_combination -(1 - α) ^ 2 * hsq1
      constructor
      · intro h
        have hposP : 0 ≤ (1 - α) * Real.sqrt (9 * α ^ 2 + 30 * α + 33) := by positivity
        have hsq := sq_le_sq' (by linarith) h
        have hmul : 0 ≤ 16 * (α + 2) * (3 * α ^ 2 + α - 1) := by linarith
        exact nonneg_of_mul_nonneg_right hmul (by linarith)
      · intro h
        have hmul : 0 ≤ 16 * (α + 2) * (3 * α ^ 2 + α - 1) :=
          mul_nonneg (by positivity) h
        have hsq : ((1 - α) * Real.sqrt (9 * α ^ 2 + 30 * α + 33)) ^ 2 ≤
            (3 * α ^ 2 + 10 * α - 1) ^ 2 := by linarith
        exact le_of_sq_le_sq hsq hnonneg

/-- Exact intersection identity at `E`: `pCurve alphaIntersectE = pCurveK1Lower alphaIntersectE`. -/
theorem pCurve_eq_pCurveK1Lower_at_E :
    pCurve alphaIntersectE = pCurveK1Lower alphaIntersectE := by
  have hEpos : 0 < alphaIntersectE := by
    rw [alphaIntersectE_def]
    have h1 : (1 : ℝ) < Real.sqrt 13 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hE1 : alphaIntersectE < 1 := by
    rw [alphaIntersectE_def]
    have h7 : Real.sqrt 13 < 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hsqE := alphaIntersectE_sq_eq
  rw [pCurve_def, pCurveK1Lower_def]
  have hrad1 : 0 ≤ 9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33 := by nlinarith
  have hrad2 : 0 ≤ (alphaIntersectE + 2) ^ 2 - (alphaIntersectE + 2) := by nlinarith
  have hsq1 : Real.sqrt (9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33) ^ 2 =
      9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33 := Real.sq_sqrt hrad1
  have hsq2 : Real.sqrt ((alphaIntersectE + 2) ^ 2 - (alphaIntersectE + 2)) ^ 2 =
      (alphaIntersectE + 2) ^ 2 - (alphaIntersectE + 2) := Real.sq_sqrt hrad2
  have hid : ((1 - alphaIntersectE) * Real.sqrt (9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE +
      33)) ^ 2 = (3 * alphaIntersectE ^ 2 + 10 * alphaIntersectE - 1) ^ 2 := by
    linear_combination (1 - alphaIntersectE) ^ 2 * hsq1 - 16 * (alphaIntersectE + 2) * hsqE
  have h310 : 0 ≤ 3 * alphaIntersectE ^ 2 + 10 * alphaIntersectE - 1 := by linarith
  have hprod_eq : (1 - alphaIntersectE) *
      Real.sqrt (9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33) =
      3 * alphaIntersectE ^ 2 + 10 * alphaIntersectE - 1 := by
    have hle1 : (1 - alphaIntersectE) *
        Real.sqrt (9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33) ≤
        3 * alphaIntersectE ^ 2 + 10 * alphaIntersectE - 1 :=
      le_of_sq_le_sq hid.le h310
    have hle2 : 3 * alphaIntersectE ^ 2 + 10 * alphaIntersectE - 1 ≤
        (1 - alphaIntersectE) *
          Real.sqrt (9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33) :=
      le_of_sq_le_sq hid.symm.le (by positivity)
    linarith
  have hsq_final : (1 - alphaIntersectE +
      Real.sqrt (9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33)) ^ 2 =
      (4 * Real.sqrt ((alphaIntersectE + 2) ^ 2 - (alphaIntersectE + 2))) ^ 2 := by
    linear_combination hsq1 - 16 * hsq2 + 2 * hprod_eq
  have heq_final : 1 - alphaIntersectE +
      Real.sqrt (9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33) =
      4 * Real.sqrt ((alphaIntersectE + 2) ^ 2 - (alphaIntersectE + 2)) := by
    have hle1 : 1 - alphaIntersectE +
        Real.sqrt (9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33) ≤
        4 * Real.sqrt ((alphaIntersectE + 2) ^ 2 - (alphaIntersectE + 2)) :=
      le_of_sq_le_sq hsq_final.le (by positivity)
    have hle2 : 4 * Real.sqrt ((alphaIntersectE + 2) ^ 2 - (alphaIntersectE + 2)) ≤
        1 - alphaIntersectE +
          Real.sqrt (9 * alphaIntersectE ^ 2 + 30 * alphaIntersectE + 33) :=
      le_of_sq_le_sq hsq_final.symm.le (by positivity)
    linarith
  linarith

/-- Section 4 curve inversion: for `0 ≤ α` and `α + 2 < p`, `pCurve α ≤ p` iff
`α ≤ alphaCurveProp2 p`. -/
theorem pCurve_le_iff_le_alphaCurveProp2 {p α : ℝ} (hα : 0 ≤ α) (hp : α + 2 < p) :
    pCurve α ≤ p ↔ α ≤ alphaCurveProp2 p := by
  have hp0 : 0 < p := by linarith
  have h2lt : 2 < p := by linarith
  have hden : 0 < 3 * p - 3 := by linarith
  rw [pCurve_def, alphaCurveProp2_def]
  have hrad : 0 ≤ 9 * α ^ 2 + 30 * α + 33 := by nlinarith
  have hsq : Real.sqrt (9 * α ^ 2 + 30 * α + 33) ^ 2 = 9 * α ^ 2 + 30 * α + 33 :=
    Real.sq_sqrt hrad
  have hquad : 0 ≤ 2 * p ^ 2 - (3 * α + 9) * p + (3 * α + 6) ↔
      α ≤ (2 * p ^ 2 - 9 * p + 6) / (3 * p - 3) := by
    rw [le_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  rw [← hquad]
  have hdiff : 2 * p ^ 2 - (3 * α + 9) * p + (3 * α + 6) =
      (1 / 8) * ((4 * p - (9 + 3 * α)) ^ 2 - (9 * α ^ 2 + 30 * α + 33)) := by ring
  rw [hdiff]
  have hsq_equiv :
      0 ≤ (1 / 8 : ℝ) * ((4 * p - (9 + 3 * α)) ^ 2 - (9 * α ^ 2 + 30 * α + 33)) ↔
        9 * α ^ 2 + 30 * α + 33 ≤ (4 * p - (9 + 3 * α)) ^ 2 := by
    constructor <;> intro h <;> linarith
  rw [hsq_equiv]
  constructor
  · intro hle
    have h4 : Real.sqrt (9 * α ^ 2 + 30 * α + 33) ≤ 4 * p - (9 + 3 * α) := by linarith
    have hsq_le := sq_le_sq' (by linarith [Real.sqrt_nonneg (9 * α ^ 2 + 30 * α + 33)]) h4
    linarith [hsq]
  · intro hsq_le
    have habs : Real.sqrt (9 * α ^ 2 + 30 * α + 33) ≤ |4 * p - (9 + 3 * α)| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    rcases le_or_gt (9 + 3 * α) (4 * p) with hge | hlt
    · rw [abs_of_nonneg (by linarith)] at habs
      linarith
    · exfalso
      have hcrit : (4 * p - (9 + 3 * α)) ^ 2 < 9 * α ^ 2 + 30 * α + 33 := by
        have hlo : 4 * (α + 2) < 4 * p := by linarith
        nlinarith [sq_nonneg (α + 2)]
      linarith

/-- Section 4 curve inversion: for `0 ≤ α` and `α + 2 < p`, `pCurveK1Upper α ≤ p` iff
`α ≤ alphaCurveK1 p`. -/
theorem pCurveK1Upper_le_iff_le_alphaCurveK1 {p α : ℝ} (hα : 0 ≤ α) (hp : α + 2 < p) :
    pCurveK1Upper α ≤ p ↔ α ≤ alphaCurveK1 p := by
  have h2lt : 2 < p := by linarith
  have hs2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_two_lt_three_halves
  have hden : 0 < 2 * p + 1 / 2 - Real.sqrt 2 := by linarith
  rw [pCurveK1Upper_def, alphaCurveK1_def]
  have hrad : 0 ≤ (α + 2) ^ 2 - (Real.sqrt 2 - 1 / 2) * (α + 2) := by
    have hpos : Real.sqrt 2 - 1 / 2 ≤ 1 := by linarith
    nlinarith
  have hsub_pos : 0 < p - (α + 2) := by linarith
  have hsq_equiv :
      α + 2 + Real.sqrt ((α + 2) ^ 2 - (Real.sqrt 2 - 1 / 2) * (α + 2)) ≤ p ↔
        (α + 2) ^ 2 - (Real.sqrt 2 - 1 / 2) * (α + 2) ≤ (p - (α + 2)) ^ 2 := by
    constructor
    · intro h
      have hrt : Real.sqrt ((α + 2) ^ 2 - (Real.sqrt 2 - 1 / 2) * (α + 2)) ≤ p - (α + 2) := by
        linarith
      exact (Real.sqrt_le_left hsub_pos.le).mp hrt
    · intro h
      have hrt : Real.sqrt ((α + 2) ^ 2 - (Real.sqrt 2 - 1 / 2) * (α + 2)) ≤ p - (α + 2) :=
        (Real.sqrt_le_left hsub_pos.le).mpr h
      linarith
  rw [hsq_equiv, le_div_iff₀ hden]
  have hid : (p - (α + 2)) ^ 2 - ((α + 2) ^ 2 - (Real.sqrt 2 - 1 / 2) * (α + 2)) =
      (p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1) - α * (2 * p + 1 / 2 - Real.sqrt 2) := by ring
  constructor <;> intro h <;> linarith

/-- Section 4 curve inversion: for `0 ≤ α` and `α + 2 < p`, `pCurveDK α ≤ p` iff
`α ≤ alphaCurveDK p`. -/
theorem pCurveDK_le_iff_le_alphaCurveDK {p α : ℝ} (hα : 0 ≤ α) (hp : α + 2 < p) :
    pCurveDK α ≤ p ↔ α ≤ alphaCurveDK p := by
  have h2lt : 2 < p := by linarith
  have hden : 0 < 3 * p - 1 := by linarith
  rw [pCurveDK_def, alphaCurveDK_def]
  have h4pos : 0 < 4 * p - 3 * α - 8 := by linarith
  have hsq_equiv :
      2 + 3 * α / 4 + Real.sqrt (9 * α ^ 2 + 40 * α + 48) / 4 ≤ p ↔
        9 * α ^ 2 + 40 * α + 48 ≤ (4 * p - 3 * α - 8) ^ 2 := by
    constructor
    · intro h
      have hrt : Real.sqrt (9 * α ^ 2 + 40 * α + 48) ≤ 4 * p - 3 * α - 8 := by linarith
      exact (Real.sqrt_le_left h4pos.le).mp hrt
    · intro h
      have hrt : Real.sqrt (9 * α ^ 2 + 40 * α + 48) ≤ 4 * p - 3 * α - 8 :=
        (Real.sqrt_le_left h4pos.le).mpr h
      linarith
  rw [hsq_equiv, le_div_iff₀ hden]
  have hid : (4 * p - 3 * α - 8) ^ 2 - (9 * α ^ 2 + 40 * α + 48) =
      8 * (2 * p ^ 2 - 8 * p + 2 - α * (3 * p - 1)) := by ring
  constructor <;> intro h <;> linarith

private lemma alphaQuad_at_alphaCurveProp2 {p : ℝ} (hp1 : p ≠ 1) :
    alphaQuad p (alphaCurveProp2 p) = -4 * p ^ 3 * (2 * p - 3) / (9 * (p - 1) ^ 2) := by
  rw [alphaQuad_def, alphaCurveProp2_def]
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  field_simp [hp1']
  ring

private lemma alphaQuad_at_alphaCurveDK {p : ℝ} (hp13 : p ≠ 1 / 3) :
    alphaQuad p (alphaCurveDK p) = -p ^ 2 * (5 * p - 7) / (3 * p - 1) := by
  rw [alphaQuad_def, alphaCurveDK_def]
  have h3p : 3 * p - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hp13 (by linarith))
  field_simp [h3p]
  ring

private lemma alphaDiscriminant_pos_of_two_lt {p : ℝ} (hp : 2 < p) : 0 < alphaDiscriminant p := by
  rw [alphaDiscriminant_factor]
  nlinarith

/-- Lower comparison for `2 < p`: `alphaLow p < alphaCurveProp2 p`. -/
theorem alphaLow_lt_alphaCurveProp2 {p : ℝ} (hp : 2 < p) :
    alphaLow p < alphaCurveProp2 p := by
  have hdisc := (alphaDiscriminant_pos_of_two_lt hp).le
  have hq : alphaQuad p (alphaCurveProp2 p) < 0 := by
    rw [alphaQuad_at_alphaCurveProp2 (by linarith)]
    apply div_neg_of_neg_of_pos
    · have hp3 : 0 < p ^ 3 := by positivity
      have h23 : 0 < 2 * p - 3 := by linarith
      nlinarith
    · exact mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))
  exact (alphaLow_lt_and_lt_alphaUp_of_alphaQuad_neg hdisc (by linarith) (by linarith) hq).1

private lemma alphaCurveProp2_le_alphaUp_of_two_lt {p : ℝ} (hp : 2 < p) :
    alphaCurveProp2 p ≤ alphaUp p := by
  have hdisc := (alphaDiscriminant_pos_of_two_lt hp).le
  have hq : alphaQuad p (alphaCurveProp2 p) < 0 := by
    rw [alphaQuad_at_alphaCurveProp2 (by linarith)]
    apply div_neg_of_neg_of_pos
    · have hp3 : 0 < p ^ 3 := by positivity
      have h23 : 0 < 2 * p - 3 := by linarith
      nlinarith
    · exact mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))
  exact (alphaLow_lt_and_lt_alphaUp_of_alphaQuad_neg hdisc (by linarith) (by linarith) hq).2.le

private lemma alphaCurveDK_le_alphaUp_of_two_lt {p : ℝ} (hp : 2 < p) :
    alphaCurveDK p ≤ alphaUp p := by
  have hdisc := (alphaDiscriminant_pos_of_two_lt hp).le
  have hq : alphaQuad p (alphaCurveDK p) < 0 := by
    rw [alphaQuad_at_alphaCurveDK (by linarith)]
    apply div_neg_of_neg_of_pos
    · have hp2 : 0 < p ^ 2 := by positivity
      have h57 : 0 < 5 * p - 7 := by linarith
      nlinarith
    · linarith
  exact (alphaLow_lt_and_lt_alphaUp_of_alphaQuad_neg hdisc (by linarith) (by linarith) hq).2.le

private lemma sqrt_two_bounds : (141 / 100 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 71 / 50 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma alphaQuad_at_alphaCurveK1 {p : ℝ} (hp : 2 < p) :
    alphaQuad p (alphaCurveK1 p) * (2 * p + 1 / 2 - Real.sqrt 2) ^ 2 =
      p ^ 2 * ((p ^ 4 - 8 * p ^ 3 + 13 * p ^ 2 - 14 * p + 81 / 4) +
        Real.sqrt 2 * (-4 * p ^ 3 + 22 * p ^ 2 - 14 * p - 9)) := by
  have hs2 := sqrt_two_bounds
  have hden : 2 * p + 1 / 2 - Real.sqrt 2 ≠ 0 := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [alphaQuad_def, alphaCurveK1_def]
  have h1 :
      ((3 * p - 1) ^ 2 * ((p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1) /
          (2 * p + 1 / 2 - Real.sqrt 2)) ^ 2 +
        (-12 * p ^ 3 + 58 * p ^ 2 - 34 * p + 4) *
          ((p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1) / (2 * p + 1 / 2 - Real.sqrt 2)) +
        (4 * p ^ 4 - 36 * p ^ 3 + 89 * p ^ 2 - 44 * p + 4)) *
        (2 * p + 1 / 2 - Real.sqrt 2) ^ 2 =
      (3 * p - 1) ^ 2 * (p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1) ^ 2 +
        (-12 * p ^ 3 + 58 * p ^ 2 - 34 * p + 4) *
          (p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1) * (2 * p + 1 / 2 - Real.sqrt 2) +
        (4 * p ^ 4 - 36 * p ^ 3 + 89 * p ^ 2 - 44 * p + 4) *
          (2 * p + 1 / 2 - Real.sqrt 2) ^ 2 := by
    set d := 2 * p + 1 / 2 - Real.sqrt 2
    set n := p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hden
    rw [div_pow]
    calc ((3 * p - 1) ^ 2 * (n ^ 2 / d ^ 2) +
          (-12 * p ^ 3 + 58 * p ^ 2 - 34 * p + 4) * (n / d) +
          (4 * p ^ 4 - 36 * p ^ 3 + 89 * p ^ 2 - 44 * p + 4)) * d ^ 2
        = (3 * p - 1) ^ 2 * ((n ^ 2 / d ^ 2) * d ^ 2) +
          (-12 * p ^ 3 + 58 * p ^ 2 - 34 * p + 4) * ((n / d) * d) * d +
          (4 * p ^ 4 - 36 * p ^ 3 + 89 * p ^ 2 - 44 * p + 4) * d ^ 2 := by ring
      _ = (3 * p - 1) ^ 2 * n ^ 2 +
          (-12 * p ^ 3 + 58 * p ^ 2 - 34 * p + 4) * n * d +
          (4 * p ^ 4 - 36 * p ^ 3 + 89 * p ^ 2 - 44 * p + 4) * d ^ 2 := by
          rw [div_mul_cancel₀ _ hd2, div_mul_cancel₀ _ hden]
  rw [h1]
  linear_combination (4 * p ^ 4 - 12 * p ^ 3 + 9 * p ^ 2) * hsq2

private lemma alphaCurveK1_le_alphaUp_of_nonneg {p : ℝ} (hp : 2 < p) (hk1 : 0 ≤ alphaCurveK1 p) :
    alphaCurveK1 p ≤ alphaUp p := by
  have hs2 := sqrt_two_bounds
  have hden : 0 < 2 * p + 1 / 2 - Real.sqrt 2 := by linarith
  have hnum : 0 ≤ p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1 := by
    rw [alphaCurveK1_def] at hk1
    exact (div_nonneg_iff.mp hk1).elim And.left (fun h ↦ by linarith)
  have hp34 : 17 / 5 ≤ p := by
    have hsq : (7 / 5 : ℝ) ^ 2 < (p - 2) ^ 2 := by
      have : 5 - 2 * Real.sqrt 2 ≤ (p - 2) ^ 2 := by linarith
      linarith
    have hlt : 7 / 5 < p - 2 := by
      by_contra hle
      push Not at hle
      have : (p - 2) ^ 2 ≤ (7 / 5 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
      linarith
    linarith
  rcases le_or_gt p (9 / 2) with hle92 | hgt92
  · have hdisc := (alphaDiscriminant_pos_of_two_lt hp).le
    have hq : alphaQuad p (alphaCurveK1 p) ≤ 0 := by
      have hid := alphaQuad_at_alphaCurveK1 hp
      have hnegB : 0 ≤ -4 * p ^ 3 + 22 * p ^ 2 - 14 * p - 9 := by
        let t := p - 17 / 5
        have ht0 : 0 ≤ t := by dsimp [t]; linarith
        have ht1 : t ≤ 11 / 10 := by dsimp [t]; linarith
        have hpoly : -4 * p ^ 3 + 22 * p ^ 2 - 14 * p - 9 =
            -4 * t ^ 3 - 94 / 5 * t ^ 2 - 78 / 25 * t + 5063 / 125 := by
          dsimp [t]; ring
        rw [hpoly]
        nlinarith [sq_nonneg t]
      have hcombo :
          (p ^ 4 - 8 * p ^ 3 + 13 * p ^ 2 - 14 * p + 81 / 4) +
            Real.sqrt 2 * (-4 * p ^ 3 + 22 * p ^ 2 - 14 * p - 9) ≤ 0 := by
        have h1 : Real.sqrt 2 * (-4 * p ^ 3 + 22 * p ^ 2 - 14 * p - 9) ≤
            (71 / 50) * (-4 * p ^ 3 + 22 * p ^ 2 - 14 * p - 9) :=
          mul_le_mul_of_nonneg_right hs2.2.le hnegB
        let t := p - 17 / 5
        have ht0 : 0 ≤ t := by dsimp [t]; linarith
        have ht1 : t ≤ 11 / 10 := by dsimp [t]; linarith
        have hpoly :
            (p ^ 4 - 8 * p ^ 3 + 13 * p ^ 2 - 14 * p + 81 / 4) +
              (71 / 50) * (-4 * p ^ 3 + 22 * p ^ 2 - 14 * p - 9) =
              t ^ 4 - 2 / 25 * t ^ 3 - 3242 / 125 * t ^ 2 - 31409 / 625 * t - 4409 / 12500 := by
          dsimp [t]; ring
        have hle0 : t ^ 4 - 2 / 25 * t ^ 3 - 3242 / 125 * t ^ 2 - 31409 / 625 * t -
            4409 / 12500 ≤ 0 := by
          have ht2 : t ^ 2 ≤ (11 / 10) ^ 2 := by nlinarith
          have ht4 : t ^ 4 ≤ (11 / 10) ^ 2 * t ^ 2 := by
            have hpow : t ^ 4 = t ^ 2 * t ^ 2 := by ring
            rw [hpow]
            exact mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
          have ht3 : 0 ≤ 2 / 25 * t ^ 3 := by positivity
          linarith [sq_nonneg t]
        linarith
      have hrhs : p ^ 2 * ((p ^ 4 - 8 * p ^ 3 + 13 * p ^ 2 - 14 * p + 81 / 4) +
          Real.sqrt 2 * (-4 * p ^ 3 + 22 * p ^ 2 - 14 * p - 9)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) hcombo
      have hmul : alphaQuad p (alphaCurveK1 p) * (2 * p + 1 / 2 - Real.sqrt 2) ^ 2 ≤ 0 := by
        linarith
      exact nonpos_of_mul_nonpos_left hmul (sq_pos_of_ne_zero hden.ne')
    exact ((alphaLow_le_and_le_alphaUp_iff_alphaQuad_nonpos hdisc (by linarith)
      (by linarith)).mpr hq).2
  · have hle_p2 : alphaCurveK1 p ≤ alphaCurveProp2 p := by
      rw [alphaCurveK1_def, alphaCurveProp2_def]
      have hden2 : 0 < 3 * p - 3 := by linarith
      rw [div_le_div_iff₀ hden hden2]
      let t := p - 9 / 2
      have ht0 : 0 < t := by dsimp [t]; linarith
      have hdiff : (2 * p ^ 2 - 9 * p + 6) * (2 * p + 1 / 2 - Real.sqrt 2) -
          (p ^ 2 - 4 * p + 2 * Real.sqrt 2 - 1) * (3 * p - 3) =
          p / 2 * (2 * t ^ 2 + (14 - 4 * Real.sqrt 2) * t + (39 / 2 - 12 * Real.sqrt 2)) := by
        dsimp [t]; ring
      have hpoly_nn :
          0 ≤ 2 * t ^ 2 + (14 - 4 * Real.sqrt 2) * t + (39 / 2 - 12 * Real.sqrt 2) := by
        have h1 : 0 < 14 - 4 * Real.sqrt 2 := by linarith
        have h2 : 0 < 39 / 2 - 12 * Real.sqrt 2 := by linarith
        nlinarith [sq_nonneg t]
      have hprod_nn : 0 ≤ p / 2 *
          (2 * t ^ 2 + (14 - 4 * Real.sqrt 2) * t + (39 / 2 - 12 * Real.sqrt 2)) := by
        positivity
      linarith
    exact le_trans hle_p2 (alphaCurveProp2_le_alphaUp_of_two_lt hp)

/-- Section 4 comparison: for `2 < p`, when the maximum of the three
previously known upper bounds on $\alpha$ is nonnegative, it is bounded above by `alphaUp p`. -/
theorem max_prev_curves_le_alphaUp {p : ℝ} (hp : 2 < p)
    (hnonneg : 0 ≤ max (alphaCurveProp2 p) (max (alphaCurveK1 p) (alphaCurveDK p))) :
    max (alphaCurveProp2 p) (max (alphaCurveK1 p) (alphaCurveDK p)) ≤ alphaUp p := by
  have hp2 := alphaCurveProp2_le_alphaUp_of_two_lt hp
  have hdk := alphaCurveDK_le_alphaUp_of_two_lt hp
  rcases le_or_gt 0 (alphaCurveK1 p) with hk1 | hk1_neg
  · exact max_le hp2 (max_le (alphaCurveK1_le_alphaUp_of_nonneg hp hk1) hdk)
  · have hk1_le : alphaCurveK1 p ≤ max (alphaCurveProp2 p) (alphaCurveDK p) := by
      rcases max_choice (alphaCurveProp2 p) (max (alphaCurveK1 p) (alphaCurveDK p)) with
          h1 | h2
      · rw [h1] at hnonneg
        exact le_trans hk1_neg.le (le_trans hnonneg (le_max_left _ _))
      · rw [h2] at hnonneg
        rcases max_choice (alphaCurveK1 p) (alphaCurveDK p) with h3 | h4
        · exfalso; linarith
        · rw [h4] at hnonneg
          exact le_trans hk1_neg.le (le_trans hnonneg (le_max_right _ _))
    exact max_le hp2 (max_le (le_trans hk1_le (max_le hp2 hdk)) hdk)

end Papers.arxiv_2601_13672

end
