module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Hoffmann, Miklos Rasonyi,
   "Exponential investors with weakly mean-reverting prices", arXiv:2610.08631 (v1),
   https://arxiv.org/abs/2610.08631v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Basic.Real.Sign

/-!
# Construction of the Smoothed Power and Its Primitive

This module formalizes Section 5 (Lemma 5.1, equations (5.1)–(5.11)) of
Balázs Hoffmann and Miklós Rásonyi, *"Exponential investors with weakly mean-reverting prices"*
(`arXiv:2610.08631v1`).

For $0 < \beta < 1$, the signed power function $x \mapsto \mathrm{sgn}(x)|x|^\beta$ is not
$C^2$ at the origin. On $[-\varepsilon, \varepsilon]$ ($\varepsilon > 0$), we replace it by the
odd quintic polynomial
$$\varphi_\varepsilon(x) = A x + B x^3 + C x^5$$
whose coefficients $A, B, C$ are uniquely determined by $C^2$ matching at $x = \pm \varepsilon$.
Its primitive $F_\varepsilon(x) = \int_0^x \varphi_\varepsilon(u)\,du$ is an even $C^3(\mathbb{R})$
function satisfying the global bounds (5.6).

## Main Definitions

* `Papers.arxiv_2610_08631.signedPower`: the signed power $\mathrm{sgn}(x)|x|^\beta$.
* `Papers.arxiv_2610_08631.smoothCoeffA`, `smoothCoeffB`, `smoothCoeffC`, `smoothConstD`:
  the quintic spline coefficients (5.2) and primitive integration constant $D_\varepsilon$ (5.5).
* `Papers.arxiv_2610_08631.smoothedPower`: the $C^2(\mathbb{R})$ smoothed power function
  $\varphi_\varepsilon$ (5.1).
* `Papers.arxiv_2610_08631.smoothedPrimitive`: the $C^3(\mathbb{R})$ primitive
  $F_\varepsilon(x) = \int_0^x \varphi_\varepsilon(u)\,du$ (5.3).
* `Papers.arxiv_2610_08631.smoothBoundK`, `smoothBoundM`: explicit finite constants
  $K_\varepsilon$ and $M_\varepsilon$ for the global bounds (5.6).

## Main Results

* `Papers.arxiv_2610_08631.contDiff_smoothedPower`: $\varphi_\varepsilon \in C^2(\mathbb{R})$.
* `Papers.arxiv_2610_08631.contDiff_smoothedPrimitive`: $F_\varepsilon \in C^3(\mathbb{R})$.
* `Papers.arxiv_2610_08631.lem_5_1_smoothedPower_and_primitive`: Lemma 5.1,
  establishing all properties (5.1)–(5.6) of $\varphi_\varepsilon$ and $F_\varepsilon$.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

namespace Papers.arxiv_2610_08631

/-! ### Signed power function $\mathrm{sgn}(x)|x|^\beta$ -/

/-- The signed power function $x \mapsto \mathrm{sgn}(x)|x|^\beta$ appearing in the weak
mean-reversion drift (2.2) and outer branch (5.1). -/
noncomputable def signedPower (β x : ℝ) : ℝ :=
  Real.sign x * |x| ^ β

/-- Definitional unfolding lemma for `signedPower`. -/
theorem signedPower_def (β x : ℝ) : signedPower β x = Real.sign x * |x| ^ β := rfl

@[simp]
theorem signedPower_zero (β : ℝ) : signedPower β 0 = 0 := by
  simp [signedPower]

@[simp]
theorem signedPower_neg (β x : ℝ) : signedPower β (-x) = -signedPower β x := by
  simp [signedPower, Real.sign_neg]

theorem odd_signedPower (β : ℝ) : Function.Odd (signedPower β) :=
  signedPower_neg β

theorem signedPower_of_pos (β : ℝ) {x : ℝ} (hx : 0 < x) :
    signedPower β x = x ^ β := by
  simp [signedPower, Real.sign_of_pos hx, abs_of_pos hx]

theorem signedPower_of_nonneg {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    signedPower β x = x ^ β := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [Real.zero_rpow hβ.ne']
  · exact signedPower_of_pos β hx'

theorem signedPower_of_neg (β : ℝ) {x : ℝ} (hx : x < 0) :
    signedPower β x = -(-x) ^ β := by
  simp [signedPower, Real.sign_of_neg hx, abs_of_neg hx]

theorem signedPower_nonneg {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ signedPower β x := by
  rw [signedPower_of_nonneg hβ hx]
  exact Real.rpow_nonneg hx β

theorem abs_signedPower {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    |signedPower β x| = |x| ^ β := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPower_of_neg β hx, abs_neg, abs_of_neg hx,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx.le) β)]
  · simp [Real.zero_rpow hβ.ne']
  · rw [signedPower_of_pos β hx, abs_of_pos hx,
      abs_of_nonneg (Real.rpow_nonneg hx.le β)]

theorem sq_signedPower {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    signedPower β x ^ 2 = |x| ^ (2 * β) := by
  have h1 : signedPower β x ^ 2 = |signedPower β x| ^ 2 := (sq_abs _).symm
  rw [h1, abs_signedPower hβ, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  ring_nf

theorem signedPower_mul_self {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    signedPower β x * x = |x| ^ (β + 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    calc
      signedPower β x * x = (-(-x) ^ β) * x := by rw [signedPower_of_neg β hx]
      _ = (-x) ^ β * (-x) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ = |x| ^ (β + 1) := by
        rw [abs_of_neg hx, ← Real.rpow_add hpos]
  · have hne : β + 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hne]
  · calc
      signedPower β x * x = x ^ β * x ^ (1 : ℝ) := by
        rw [signedPower_of_pos β hx, Real.rpow_one]
      _ = |x| ^ (β + 1) := by
        rw [abs_of_pos hx, ← Real.rpow_add hx]

theorem monotone_signedPower {β : ℝ} (hβ : 0 < β) : Monotone (signedPower β) := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [signedPower_of_neg β hx, signedPower_of_neg β hy, neg_le_neg_iff]
      exact Real.rpow_le_rpow (neg_nonneg.mpr hy.le) (neg_le_neg hxy) hβ.le
    · rw [signedPower_of_neg β hx, signedPower_zero]
      exact neg_nonpos.mpr (Real.rpow_nonneg (neg_nonneg.mpr hx.le) β)
    · rw [signedPower_of_neg β hx, signedPower_of_pos β hy]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (neg_nonneg.mpr hx.le) β)).trans
        (Real.rpow_nonneg hy.le β)
  · rw [signedPower_zero]
    exact signedPower_nonneg hβ hxy
  · have hy : 0 < y := hx.trans_le hxy
    rw [signedPower_of_pos β hx, signedPower_of_pos β hy]
    exact Real.rpow_le_rpow hx.le hxy hβ.le

theorem continuous_signedPower {β : ℝ} (hβ : 0 < β) : Continuous (signedPower β) := by
  have h_eq : signedPower β = fun x ↦ if x ≤ 0 then -(-x) ^ β else x ^ β := by
    ext x
    split_ifs with hx
    · rcases eq_or_lt_of_le hx with rfl | hx'
      · simp [Real.zero_rpow hβ.ne']
      · exact signedPower_of_neg β hx'
    · push Not at hx
      exact signedPower_of_pos β hx
  rw [h_eq]
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · fun_prop
  · fun_prop
  · intro x hx
    simp [hx, Real.zero_rpow hβ.ne']

/-! ### Spline coefficients $A, B, C$ and primitive constant $D_\varepsilon$ -/

/-- Coefficient $A = \frac{15 - 8\beta + \beta^2}{8}\varepsilon^{\beta-1}$ from (5.2). -/
noncomputable def smoothCoeffA (β ε : ℝ) : ℝ :=
  (15 - 8 * β + β ^ 2) / 8 * ε ^ (β - 1)

/-- Definitional unfolding lemma for `smoothCoeffA`. -/
theorem smoothCoeffA_def (β ε : ℝ) :
    smoothCoeffA β ε = (15 - 8 * β + β ^ 2) / 8 * ε ^ (β - 1) := rfl

/-- Coefficient $B = \frac{(\beta-1)(5-\beta)}{4}\varepsilon^{\beta-3}$ from (5.2). -/
noncomputable def smoothCoeffB (β ε : ℝ) : ℝ :=
  (β - 1) * (5 - β) / 4 * ε ^ (β - 3)

/-- Definitional unfolding lemma for `smoothCoeffB`. -/
theorem smoothCoeffB_def (β ε : ℝ) :
    smoothCoeffB β ε = (β - 1) * (5 - β) / 4 * ε ^ (β - 3) := rfl

/-- Coefficient $C = \frac{(\beta-1)(\beta-3)}{8}\varepsilon^{\beta-5}$ from (5.2). -/
noncomputable def smoothCoeffC (β ε : ℝ) : ℝ :=
  (β - 1) * (β - 3) / 8 * ε ^ (β - 5)

/-- Definitional unfolding lemma for `smoothCoeffC`. -/
theorem smoothCoeffC_def (β ε : ℝ) :
    smoothCoeffC β ε = (β - 1) * (β - 3) / 8 * ε ^ (β - 5) := rfl

/-- Integration constant $D_\varepsilon = \varepsilon^{\beta+1}
\frac{(\beta-5)(\beta-3)(\beta-1)}{48(\beta+1)}$ from (5.5). -/
noncomputable def smoothConstD (β ε : ℝ) : ℝ :=
  ε ^ (β + 1) * ((β - 5) * (β - 3) * (β - 1)) / (48 * (β + 1))

/-- Definitional unfolding lemma for `smoothConstD`. -/
theorem smoothConstD_def (β ε : ℝ) :
    smoothConstD β ε =
      ε ^ (β + 1) * ((β - 5) * (β - 3) * (β - 1)) / (48 * (β + 1)) := rfl

theorem smoothConstD_lt_zero {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) :
    smoothConstD β ε < 0 := by
  unfold smoothConstD
  have h1 : 0 < ε ^ (β + 1) := Real.rpow_pos_of_pos hε (β + 1)
  have h2 : (β - 5) * (β - 3) * (β - 1) < 0 := by
    have : 0 < (β - 5) * (β - 3) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_neg_of_pos_of_neg this (by linarith)
  have h3 : 0 < 48 * (β + 1) := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3

/-- $C^0$ matching equation (5.7):
$A\varepsilon + B\varepsilon^3 + C\varepsilon^5 = \varepsilon^\beta$. -/
theorem smoothCoeff_match_val (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    smoothCoeffA β ε * ε + smoothCoeffB β ε * ε ^ 3 + smoothCoeffC β ε * ε ^ 5 = ε ^ β := by
  unfold smoothCoeffA smoothCoeffB smoothCoeffC
  have h1 : ε ^ (β - 1) * ε = ε ^ β := by
    rw [← Real.rpow_add_one hε.ne' (β - 1)]; ring_nf
  have h3 : ε ^ (β - 3) * ε ^ 3 = ε ^ β := by
    rw [← Real.rpow_natCast ε 3, ← Real.rpow_add hε (β - 3)]; ring_nf
  have h5 : ε ^ (β - 5) * ε ^ 5 = ε ^ β := by
    rw [← Real.rpow_natCast ε 5, ← Real.rpow_add hε (β - 5)]; ring_nf
  calc
    (15 - 8 * β + β ^ 2) / 8 * ε ^ (β - 1) * ε +
        (β - 1) * (5 - β) / 4 * ε ^ (β - 3) * ε ^ 3 +
        (β - 1) * (β - 3) / 8 * ε ^ (β - 5) * ε ^ 5
      = (15 - 8 * β + β ^ 2) / 8 * (ε ^ (β - 1) * ε) +
        (β - 1) * (5 - β) / 4 * (ε ^ (β - 3) * ε ^ 3) +
        (β - 1) * (β - 3) / 8 * (ε ^ (β - 5) * ε ^ 5) := by ring
    _ = ((15 - 8 * β + β ^ 2) / 8 + (β - 1) * (5 - β) / 4 + (β - 1) * (β - 3) / 8) * ε ^ β := by
        rw [h1, h3, h5]; ring
    _ = ε ^ β := by ring

/-- $C^1$ matching equation (5.8):
$A + 3B\varepsilon^2 + 5C\varepsilon^4 = \beta\varepsilon^{\beta-1}$. -/
theorem smoothCoeff_match_deriv (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    smoothCoeffA β ε + 3 * smoothCoeffB β ε * ε ^ 2 + 5 * smoothCoeffC β ε * ε ^ 4 =
      β * ε ^ (β - 1) := by
  unfold smoothCoeffA smoothCoeffB smoothCoeffC
  have h2 : ε ^ (β - 3) * ε ^ 2 = ε ^ (β - 1) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε (β - 3)]; ring_nf
  have h4 : ε ^ (β - 5) * ε ^ 4 = ε ^ (β - 1) := by
    rw [← Real.rpow_natCast ε 4, ← Real.rpow_add hε (β - 5)]; ring_nf
  calc
    (15 - 8 * β + β ^ 2) / 8 * ε ^ (β - 1) +
        3 * ((β - 1) * (5 - β) / 4 * ε ^ (β - 3)) * ε ^ 2 +
        5 * ((β - 1) * (β - 3) / 8 * ε ^ (β - 5)) * ε ^ 4
      = (15 - 8 * β + β ^ 2) / 8 * ε ^ (β - 1) +
        3 * ((β - 1) * (5 - β) / 4) * (ε ^ (β - 3) * ε ^ 2) +
        5 * ((β - 1) * (β - 3) / 8) * (ε ^ (β - 5) * ε ^ 4) := by ring
    _ = ((15 - 8 * β + β ^ 2) / 8 + 3 * ((β - 1) * (5 - β) / 4) +
          5 * ((β - 1) * (β - 3) / 8)) * ε ^ (β - 1) := by
        rw [h2, h4]; ring
    _ = β * ε ^ (β - 1) := by ring

/-- $C^2$ matching equation (5.9):
$6B\varepsilon + 20C\varepsilon^3 = \beta(\beta-1)\varepsilon^{\beta-2}$. -/
theorem smoothCoeff_match_deriv2 (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    6 * smoothCoeffB β ε * ε + 20 * smoothCoeffC β ε * ε ^ 3 =
      β * (β - 1) * ε ^ (β - 2) := by
  unfold smoothCoeffB smoothCoeffC
  have h1 : ε ^ (β - 3) * ε = ε ^ (β - 2) := by
    rw [← Real.rpow_add_one hε.ne' (β - 3)]; ring_nf
  have h3 : ε ^ (β - 5) * ε ^ 3 = ε ^ (β - 2) := by
    rw [← Real.rpow_natCast ε 3, ← Real.rpow_add hε (β - 5)]; ring_nf
  calc
    6 * ((β - 1) * (5 - β) / 4 * ε ^ (β - 3)) * ε +
        20 * ((β - 1) * (β - 3) / 8 * ε ^ (β - 5)) * ε ^ 3
      = 6 * ((β - 1) * (5 - β) / 4) * (ε ^ (β - 3) * ε) +
        20 * ((β - 1) * (β - 3) / 8) * (ε ^ (β - 5) * ε ^ 3) := by ring
    _ = (6 * ((β - 1) * (5 - β) / 4) + 20 * ((β - 1) * (β - 3) / 8)) * ε ^ (β - 2) := by
        rw [h1, h3]; ring
    _ = β * (β - 1) * ε ^ (β - 2) := by ring

/-- Primitive matching at $x = \varepsilon$:
$\frac{A}{2}\varepsilon^2 + \frac{B}{4}\varepsilon^4 + \frac{C}{6}\varepsilon^6 =
\frac{\varepsilon^{\beta+1}}{\beta+1} + D_\varepsilon$. -/
theorem smoothCoeff_match_primitive {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    smoothCoeffA β ε / 2 * ε ^ 2 + smoothCoeffB β ε / 4 * ε ^ 4 + smoothCoeffC β ε / 6 * ε ^ 6 =
      ε ^ (β + 1) / (β + 1) + smoothConstD β ε := by
  unfold smoothCoeffA smoothCoeffB smoothCoeffC smoothConstD
  have h2 : ε ^ (β - 1) * ε ^ 2 = ε ^ (β + 1) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε (β - 1)]; ring_nf
  have h4 : ε ^ (β - 3) * ε ^ 4 = ε ^ (β + 1) := by
    rw [← Real.rpow_natCast ε 4, ← Real.rpow_add hε (β - 3)]; ring_nf
  have h6 : ε ^ (β - 5) * ε ^ 6 = ε ^ (β + 1) := by
    rw [← Real.rpow_natCast ε 6, ← Real.rpow_add hε (β - 5)]; ring_nf
  have hβ1 : β + 1 ≠ 0 := by linarith
  calc
    (15 - 8 * β + β ^ 2) / 8 * ε ^ (β - 1) / 2 * ε ^ 2 +
        (β - 1) * (5 - β) / 4 * ε ^ (β - 3) / 4 * ε ^ 4 +
        (β - 1) * (β - 3) / 8 * ε ^ (β - 5) / 6 * ε ^ 6
      = (15 - 8 * β + β ^ 2) / 16 * (ε ^ (β - 1) * ε ^ 2) +
        (β - 1) * (5 - β) / 16 * (ε ^ (β - 3) * ε ^ 4) +
        (β - 1) * (β - 3) / 48 * (ε ^ (β - 5) * ε ^ 6) := by ring
    _ = ((15 - 8 * β + β ^ 2) / 16 + (β - 1) * (5 - β) / 16 + (β - 1) * (β - 3) / 48) *
          ε ^ (β + 1) := by
        rw [h2, h4, h6]; ring
    _ = ε ^ (β + 1) / (β + 1) +
          ε ^ (β + 1) * ((β - 5) * (β - 3) * (β - 1)) / (48 * (β + 1)) := by
        field_simp [hβ1]
        ring

/-! ### The smoothed power function $\varphi_\varepsilon$ (5.1) -/

/-- The $C^2(\mathbb{R})$ smoothed power function $\varphi_\varepsilon$ defined in (5.1):
$$\varphi_\varepsilon(x) = \begin{cases}
A x + B x^3 + C x^5, & |x| \le \varepsilon,\\
\mathrm{sgn}(x)|x|^\beta, & |x| \ge \varepsilon.
\end{cases}$$ -/
noncomputable def smoothedPower (β ε x : ℝ) : ℝ :=
  if |x| ≤ ε then
    smoothCoeffA β ε * x + smoothCoeffB β ε * x ^ 3 + smoothCoeffC β ε * x ^ 5
  else
    signedPower β x

/-- First derivative $\varphi_\varepsilon'$ of the smoothed power function. -/
noncomputable def smoothedPowerDeriv (β ε x : ℝ) : ℝ :=
  if |x| ≤ ε then
    smoothCoeffA β ε + 3 * smoothCoeffB β ε * x ^ 2 + 5 * smoothCoeffC β ε * x ^ 4
  else
    β * |x| ^ (β - 1)

/-- Second derivative $\varphi_\varepsilon''$ of the smoothed power function. -/
noncomputable def smoothedPowerDeriv2 (β ε x : ℝ) : ℝ :=
  if |x| ≤ ε then
    6 * smoothCoeffB β ε * x + 20 * smoothCoeffC β ε * x ^ 3
  else
    β * (β - 1) * Real.sign x * |x| ^ (β - 2)

/-- Definitional unfolding lemma for `smoothedPowerDeriv2`. -/
theorem smoothedPowerDeriv2_def (β ε x : ℝ) :
    smoothedPowerDeriv2 β ε x =
      if |x| ≤ ε then
        6 * smoothCoeffB β ε * x + 20 * smoothCoeffC β ε * x ^ 3
      else
        β * (β - 1) * Real.sign x * |x| ^ (β - 2) := rfl

theorem smoothedPower_of_abs_le {β ε x : ℝ} (hx : |x| ≤ ε) :
    smoothedPower β ε x =
      smoothCoeffA β ε * x + smoothCoeffB β ε * x ^ 3 + smoothCoeffC β ε * x ^ 5 := by
  simp [smoothedPower, hx]

@[simp]
theorem smoothedPower_zero {β ε : ℝ} (hε : 0 ≤ ε) : smoothedPower β ε 0 = 0 := by
  rw [smoothedPower_of_abs_le (by simpa using hε)]
  ring

@[simp]
theorem smoothedPower_neg (β ε x : ℝ) :
    smoothedPower β ε (-x) = -smoothedPower β ε x := by
  unfold smoothedPower
  rw [abs_neg]
  split_ifs with hx
  · ring
  · exact signedPower_neg β x

theorem odd_smoothedPower (β ε : ℝ) : Function.Odd (smoothedPower β ε) :=
  smoothedPower_neg β ε

theorem smoothedPower_of_ge {β ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    smoothedPower β ε x = signedPower β x := by
  unfold smoothedPower
  split_ifs with h
  · have h_eq : |x| = ε := le_antisymm h hx
    rcases abs_eq hε.le |>.mp h_eq with rfl | rfl
    · rw [smoothCoeff_match_val β hε, signedPower_of_pos β hε]
    · have : smoothCoeffA β ε * (-ε) + smoothCoeffB β ε * (-ε) ^ 3 +
          smoothCoeffC β ε * (-ε) ^ 5 =
          -(smoothCoeffA β ε * ε + smoothCoeffB β ε * ε ^ 3 + smoothCoeffC β ε * ε ^ 5) := by
        ring
      rw [this, smoothCoeff_match_val β hε, signedPower_of_neg β (neg_lt_zero.mpr hε), neg_neg]
  · rfl

theorem smoothedPowerDeriv_of_abs_le {β ε x : ℝ} (hx : |x| ≤ ε) :
    smoothedPowerDeriv β ε x =
      smoothCoeffA β ε + 3 * smoothCoeffB β ε * x ^ 2 + 5 * smoothCoeffC β ε * x ^ 4 := by
  simp [smoothedPowerDeriv, hx]

theorem smoothedPowerDeriv_of_ge {β ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    smoothedPowerDeriv β ε x = β * |x| ^ (β - 1) := by
  unfold smoothedPowerDeriv
  split_ifs with h
  · have h_eq : |x| = ε := le_antisymm h hx
    rw [h_eq]
    rcases abs_eq hε.le |>.mp h_eq with rfl | rfl
    · exact smoothCoeff_match_deriv β hε
    · convert smoothCoeff_match_deriv β hε using 1; ring
  · rfl

theorem smoothedPowerDeriv2_of_abs_le {β ε x : ℝ} (hx : |x| ≤ ε) :
    smoothedPowerDeriv2 β ε x =
      6 * smoothCoeffB β ε * x + 20 * smoothCoeffC β ε * x ^ 3 := by
  simp [smoothedPowerDeriv2, hx]

theorem smoothedPowerDeriv2_of_ge {β ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    smoothedPowerDeriv2 β ε x = β * (β - 1) * Real.sign x * |x| ^ (β - 2) := by
  unfold smoothedPowerDeriv2
  split_ifs with h
  · have h_eq : |x| = ε := le_antisymm h hx
    rcases abs_eq hε.le |>.mp h_eq with rfl | rfl
    · rw [abs_of_pos hε, Real.sign_of_pos hε, mul_one, smoothCoeff_match_deriv2 β hε]
    · have : 6 * smoothCoeffB β ε * (-ε) + 20 * smoothCoeffC β ε * (-ε) ^ 3 =
          -(6 * smoothCoeffB β ε * ε + 20 * smoothCoeffC β ε * ε ^ 3) := by ring
      rw [this, smoothCoeff_match_deriv2 β hε, abs_of_neg (neg_lt_zero.mpr hε),
        Real.sign_of_neg (neg_lt_zero.mpr hε), neg_neg]
      ring
  · rfl

/-! ### Positivity and auxiliary quadratic $q(y)$ (5.10) -/

/-- Auxiliary quadratic $q(y) = \frac{15-8\beta+\beta^2}{8} + \frac{(\beta-1)(5-\beta)}{4}y +
\frac{(\beta-1)(\beta-3)}{8}y^2$ from the proof of Lemma 5.1. -/
noncomputable def smoothAuxQuad (β y : ℝ) : ℝ :=
  (15 - 8 * β + β ^ 2) / 8 + (β - 1) * (5 - β) / 4 * y + (β - 1) * (β - 3) / 8 * y ^ 2

theorem smoothAuxQuad_one (β : ℝ) : smoothAuxQuad β 1 = 1 := by
  unfold smoothAuxQuad; ring

/-- By (5.10), $q(y) \ge 1$ for $0 \le y \le 1$ and $0 < \beta < 1$. -/
theorem one_le_smoothAuxQuad {β y : ℝ} (hβ1 : β < 1) (hy1 : y ≤ 1) :
    1 ≤ smoothAuxQuad β y := by
  have h_id : smoothAuxQuad β y - 1 =
      (1 - β) * (1 - y) * ((7 - β) - (3 - β) * y) / 8 := by
    unfold smoothAuxQuad; ring
  have h1 : 0 ≤ 1 - β := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  have h3 : 0 ≤ (7 - β) - (3 - β) * y := by
    have : (3 - β) * y ≤ 3 - β := mul_le_of_le_one_right (by linarith) hy1
    linarith
  have hdiff : 0 ≤ smoothAuxQuad β y - 1 := by
    rw [h_id]
    positivity
  linarith

theorem smoothedPower_eq_mul_smoothAuxQuad {β ε x : ℝ} (hε : 0 < ε) (hx : |x| ≤ ε) :
    smoothedPower β ε x = x * ε ^ (β - 1) * smoothAuxQuad β ((x / ε) ^ 2) := by
  rw [smoothedPower_of_abs_le hx]
  unfold smoothCoeffA smoothCoeffB smoothCoeffC smoothAuxQuad
  have h3 : ε ^ (β - 3) = ε ^ (β - 1) / ε ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hε.ne'), ← Real.rpow_natCast ε 2,
      ← Real.rpow_add hε (β - 3)]
    ring_nf
  have h5 : ε ^ (β - 5) = ε ^ (β - 1) / ε ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hε.ne'), ← Real.rpow_natCast ε 4,
      ← Real.rpow_add hε (β - 5)]
    ring_nf
  rw [h3, h5]
  field_simp [hε.ne']

theorem smoothedPower_nonneg {β ε x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hx : 0 ≤ x) : 0 ≤ smoothedPower β ε x := by
  by_cases hle : |x| ≤ ε
  · rw [smoothedPower_eq_mul_smoothAuxQuad hε hle]
    have hy1 : (x / ε) ^ 2 ≤ 1 := by
      have hxε : x ≤ ε := (le_abs_self x).trans hle
      have hdiv : x / ε ≤ 1 := (div_le_one hε).mpr hxε
      have hdiv0 : 0 ≤ x / ε := div_nonneg hx hε.le
      nlinarith
    have hq : 1 ≤ smoothAuxQuad β ((x / ε) ^ 2) := one_le_smoothAuxQuad hβ1 hy1
    have hpow : 0 ≤ ε ^ (β - 1) := Real.rpow_nonneg hε.le (β - 1)
    positivity
  · push Not at hle
    rw [smoothedPower_of_ge hε hle.le]
    exact signedPower_nonneg hβ0 hx

theorem smoothedPower_nonpos {β ε x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hx : x ≤ 0) : smoothedPower β ε x ≤ 0 := by
  have h : 0 ≤ smoothedPower β ε (-x) := smoothedPower_nonneg hβ0 hβ1 hε (neg_nonneg.mpr hx)
  rw [smoothedPower_neg] at h
  linarith

theorem smoothedPower_mul_signedPower_nonneg {β ε x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε : 0 < ε) : 0 ≤ smoothedPower β ε x * signedPower β x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg (smoothedPower_nonneg hβ0 hβ1 hε hx) (signedPower_nonneg hβ0 hx)
  · have h1 : smoothedPower β ε x ≤ 0 := smoothedPower_nonpos hβ0 hβ1 hε hx
    have h2 : signedPower β x ≤ 0 := by
      have := signedPower_nonneg hβ0 (neg_nonneg.mpr hx)
      rw [signedPower_neg] at this
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

/-! ### Differentiability and $C^2(\mathbb{R})$ regularity of $\varphi_\varepsilon$ -/

/-- General 3-piece gluing lemma for first derivatives across $-\varepsilon$ and $\varepsilon$. -/
private theorem hasDerivAt_three_piece {f f' f_left f_mid f_right f'_left f'_mid f'_right : ℝ → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (h_left_eq : EqOn f f_left (Iic (-ε)))
    (h_mid_eq : EqOn f f_mid (Icc (-ε) ε))
    (h_right_eq : EqOn f f_right (Ici ε))
    (h'_left_eq : EqOn f' f'_left (Iic (-ε)))
    (h'_mid_eq : EqOn f' f'_mid (Icc (-ε) ε))
    (h'_right_eq : EqOn f' f'_right (Ici ε))
    (hd_left : ∀ x ≤ -ε, HasDerivAt f_left (f'_left x) x)
    (hd_mid : ∀ x ∈ Icc (-ε) ε, HasDerivAt f_mid (f'_mid x) x)
    (hd_right : ∀ x ≥ ε, HasDerivAt f_right (f'_right x) x)
    (x : ℝ) : HasDerivAt f (f' x) x := by
  have hw_left : ∀ y ∈ Iic (-ε), HasDerivWithinAt f (f' y) (Iic (-ε)) y := by
    intro y hy
    rw [h'_left_eq hy]
    exact (hd_left y hy).hasDerivWithinAt.congr h_left_eq (h_left_eq hy)
  have hw_mid : ∀ y ∈ Icc (-ε) ε, HasDerivWithinAt f (f' y) (Icc (-ε) ε) y := by
    intro y hy
    rw [h'_mid_eq hy]
    exact (hd_mid y hy).hasDerivWithinAt.congr h_mid_eq (h_mid_eq hy)
  have hw_right : ∀ y ∈ Ici ε, HasDerivWithinAt f (f' y) (Ici ε) y := by
    intro y hy
    rw [h'_right_eq hy]
    exact (hd_right y hy).hasDerivWithinAt.congr h_right_eq (h_right_eq hy)
  rcases lt_trichotomy x (-ε) with hx_lt | hx_eq | hx_gt
  · exact (hw_left x hx_lt.le).hasDerivAt (Iic_mem_nhds hx_lt)
  · rw [hx_eq]
    have h_union := (hw_left (-ε) le_rfl).union (hw_mid (-ε) ⟨le_rfl, by linarith⟩)
    have h_set : Iic (-ε) ∪ Icc (-ε) ε = Iic ε := by
      ext z
      simp only [mem_union, mem_Iic, mem_Icc]
      constructor
      · intro hz
        rcases hz with hz | ⟨_, hz⟩
        · linarith
        · exact hz
      · intro hz
        rcases le_total z (-ε) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hz⟩
    rw [h_set] at h_union
    exact h_union.hasDerivAt (Iic_mem_nhds (by linarith))
  · rcases lt_trichotomy x ε with hx_mid | hx_eq | hx_right
    · exact (hw_mid x ⟨hx_gt.le, hx_mid.le⟩).hasDerivAt (Icc_mem_nhds hx_gt hx_mid)
    · rw [hx_eq]
      have h_union := (hw_mid ε ⟨by linarith, le_rfl⟩).union (hw_right ε le_rfl)
      have h_set : Icc (-ε) ε ∪ Ici ε = Ici (-ε) := by
        ext z
        simp only [mem_union, mem_Icc, mem_Ici]
        constructor
        · intro hz
          rcases hz with ⟨hz, _⟩ | hz
          · exact hz
          · linarith
        · intro hz
          rcases le_total z ε with h | h
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr h
      rw [h_set] at h_union
      exact h_union.hasDerivAt (Ici_mem_nhds (by linarith))
    · exact (hw_right x hx_right.le).hasDerivAt (Ici_mem_nhds hx_right)

theorem hasDerivAt_smoothedPower {β ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothedPower β ε) (smoothedPowerDeriv β ε x) x := by
  refine hasDerivAt_three_piece hε
    (f_left := fun y ↦ -(-y) ^ β)
    (f_mid := fun y ↦ smoothCoeffA β ε * y + smoothCoeffB β ε * y ^ 3 + smoothCoeffC β ε * y ^ 5)
    (f_right := fun y ↦ y ^ β)
    (f'_left := fun y ↦ β * (-y) ^ (β - 1))
    (f'_mid := fun y ↦ smoothCoeffA β ε + 3 * smoothCoeffB β ε * y ^ 2 +
      5 * smoothCoeffC β ε * y ^ 4)
    (f'_right := fun y ↦ β * y ^ (β - 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro y hy
    have hy' : y ≤ -ε := hy
    have hy_neg : y < 0 := lt_of_le_of_lt hy' (neg_lt_zero.mpr hε)
    have habs : ε ≤ |y| := by rw [abs_of_neg hy_neg]; linarith
    rw [smoothedPower_of_ge hε habs, signedPower_of_neg β hy_neg]
  · intro y hy
    exact smoothedPower_of_abs_le (abs_le.mpr hy)
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy
    have habs : ε ≤ |y| := by rw [abs_of_pos hy_pos]; exact hy
    rw [smoothedPower_of_ge hε habs, signedPower_of_pos β hy_pos]
  · intro y hy
    have hy' : y ≤ -ε := hy
    have hy_neg : y < 0 := lt_of_le_of_lt hy' (neg_lt_zero.mpr hε)
    have habs : ε ≤ |y| := by rw [abs_of_neg hy_neg]; linarith
    rw [smoothedPowerDeriv_of_ge hε habs, abs_of_neg hy_neg]
  · intro y hy
    exact smoothedPowerDeriv_of_abs_le (abs_le.mpr hy)
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy
    have habs : ε ≤ |y| := by rw [abs_of_pos hy_pos]; exact hy
    rw [smoothedPowerDeriv_of_ge hε habs, abs_of_pos hy_pos]
  · intro y hy
    have hy_pos : 0 < -y := by linarith
    have hd := ((hasDerivAt_neg y).rpow_const (p := β) (Or.inl hy_pos.ne')).neg
    exact hd.congr_deriv (by ring)
  · intro y _
    have h1 : HasDerivAt (fun z : ℝ ↦ smoothCoeffA β ε * z) (smoothCoeffA β ε) y := by
      simpa using (hasDerivAt_id' y).const_mul (smoothCoeffA β ε)
    have h2 : HasDerivAt (fun z : ℝ ↦ smoothCoeffB β ε * z ^ 3)
        (3 * smoothCoeffB β ε * y ^ 2) y := by
      convert (hasDerivAt_pow 3 y).const_mul (smoothCoeffB β ε) using 1; ring
    have h3 : HasDerivAt (fun z : ℝ ↦ smoothCoeffC β ε * z ^ 5)
        (5 * smoothCoeffC β ε * y ^ 4) y := by
      convert (hasDerivAt_pow 5 y).const_mul (smoothCoeffC β ε) using 1; ring
    exact (h1.add h2).add h3
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy
    exact Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')

@[simp]
theorem deriv_smoothedPower {β ε : ℝ} (hε : 0 < ε) :
    deriv (smoothedPower β ε) = smoothedPowerDeriv β ε := by
  ext x
  exact (hasDerivAt_smoothedPower hε x).deriv

theorem hasDerivAt_smoothedPowerDeriv {β ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothedPowerDeriv β ε) (smoothedPowerDeriv2 β ε x) x := by
  refine hasDerivAt_three_piece hε
    (f_left := fun y ↦ β * (-y) ^ (β - 1))
    (f_mid := fun y ↦ smoothCoeffA β ε + 3 * smoothCoeffB β ε * y ^ 2 +
      5 * smoothCoeffC β ε * y ^ 4)
    (f_right := fun y ↦ β * y ^ (β - 1))
    (f'_left := fun y ↦ -β * (β - 1) * (-y) ^ (β - 2))
    (f'_mid := fun y ↦ 6 * smoothCoeffB β ε * y + 20 * smoothCoeffC β ε * y ^ 3)
    (f'_right := fun y ↦ β * (β - 1) * y ^ (β - 2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro y hy
    have hy' : y ≤ -ε := hy
    have hy_neg : y < 0 := lt_of_le_of_lt hy' (neg_lt_zero.mpr hε)
    have habs : ε ≤ |y| := by rw [abs_of_neg hy_neg]; linarith
    rw [smoothedPowerDeriv_of_ge hε habs, abs_of_neg hy_neg]
  · intro y hy
    exact smoothedPowerDeriv_of_abs_le (abs_le.mpr hy)
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy
    have habs : ε ≤ |y| := by rw [abs_of_pos hy_pos]; exact hy
    rw [smoothedPowerDeriv_of_ge hε habs, abs_of_pos hy_pos]
  · intro y hy
    have hy' : y ≤ -ε := hy
    have hy_neg : y < 0 := lt_of_le_of_lt hy' (neg_lt_zero.mpr hε)
    have habs : ε ≤ |y| := by rw [abs_of_neg hy_neg]; linarith
    rw [smoothedPowerDeriv2_of_ge hε habs, abs_of_neg hy_neg, Real.sign_of_neg hy_neg]
    ring
  · intro y hy
    exact smoothedPowerDeriv2_of_abs_le (abs_le.mpr hy)
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy
    have habs : ε ≤ |y| := by rw [abs_of_pos hy_pos]; exact hy
    rw [smoothedPowerDeriv2_of_ge hε habs, abs_of_pos hy_pos, Real.sign_of_pos hy_pos]
    ring
  · intro y hy
    have hy_pos : 0 < -y := by linarith
    have hd := ((hasDerivAt_neg y).rpow_const (p := β - 1)
      (Or.inl hy_pos.ne')).const_mul β
    refine hd.congr_deriv ?_
    have hexp : β - 1 - 1 = β - 2 := by ring
    rw [hexp]
    ring
  · intro y _
    have h1 : HasDerivAt (fun _ : ℝ ↦ smoothCoeffA β ε) 0 y := hasDerivAt_const y _
    have h2 : HasDerivAt (fun z : ℝ ↦ 3 * smoothCoeffB β ε * z ^ 2)
        (6 * smoothCoeffB β ε * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul (3 * smoothCoeffB β ε) using 1; ring
    have h3 : HasDerivAt (fun z : ℝ ↦ 5 * smoothCoeffC β ε * z ^ 4)
        (20 * smoothCoeffC β ε * y ^ 3) y := by
      convert (hasDerivAt_pow 4 y).const_mul (5 * smoothCoeffC β ε) using 1; ring
    convert (h1.add h2).add h3 using 1
    ring
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy
    have hd := (Real.hasDerivAt_rpow_const (x := y) (p := β - 1) (Or.inl hy_pos.ne')).const_mul β
    refine hd.congr_deriv ?_
    have hexp : β - 1 - 1 = β - 2 := by ring
    rw [hexp]
    ring

@[simp]
theorem deriv_smoothedPowerDeriv {β ε : ℝ} (hε : 0 < ε) :
    deriv (smoothedPowerDeriv β ε) = smoothedPowerDeriv2 β ε := by
  ext x
  exact (hasDerivAt_smoothedPowerDeriv hε x).deriv

theorem continuous_smoothedPowerDeriv2 {β ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothedPowerDeriv2 β ε) := by
  unfold smoothedPowerDeriv2
  refine continuous_if_le continuous_abs continuous_const ?_ ?_ ?_
  · fun_prop
  · intro x hx
    have hx_ne : x ≠ 0 := by
      intro h0
      simp [h0] at hx
      linarith
    have h_sign : ContinuousAt Real.sign x := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · exact (continuousAt_const (y := (-1 : ℝ))).congr
          (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦ (Real.sign_of_neg hy).symm)
      · exact (continuousAt_const (y := (1 : ℝ))).congr
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ (Real.sign_of_pos hy).symm)
    have h_rpow : ContinuousAt (fun y : ℝ ↦ |y| ^ (β - 2)) x :=
      continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hx_ne))
    exact (((continuousAt_const.mul h_sign).mul h_rpow).continuousWithinAt)
  · intro x hx
    have hge : ε ≤ |x| := hx.ge
    have h := smoothedPowerDeriv2_of_ge (β := β) hε hge
    rwa [smoothedPowerDeriv2_of_abs_le hx.le] at h

theorem contDiff_smoothedPowerDeriv {β ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothedPowerDeriv β ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothedPowerDeriv hε x).differentiableAt, ?_⟩
  rw [deriv_smoothedPowerDeriv hε]
  exact continuous_smoothedPowerDeriv2 hε

/-- Lemma 5.1: $\varphi_\varepsilon \in C^2(\mathbb{R})$. -/
theorem contDiff_smoothedPower {β ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (smoothedPower β ε) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothedPower hε x).differentiableAt, by simp, ?_⟩
  rw [deriv_smoothedPower hε]
  exact contDiff_smoothedPowerDeriv hε

/-! ### The primitive $F_\varepsilon(x) = \int_0^x \varphi_\varepsilon(u)\,du$ (5.3)–(5.5) -/

/-- The primitive $F_\varepsilon(x) = \int_0^x \varphi_\varepsilon(u)\,du$ defined in (5.3). -/
noncomputable def smoothedPrimitive (β ε x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, smoothedPower β ε u

@[simp]
theorem smoothedPrimitive_zero (β ε : ℝ) : smoothedPrimitive β ε 0 = 0 :=
  intervalIntegral.integral_same

theorem hasDerivAt_smoothedPrimitive {β ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothedPrimitive β ε) (smoothedPower β ε x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_smoothedPower hε).continuous.intervalIntegrable 0 x)
    ((contDiff_smoothedPower hε).continuous.stronglyMeasurableAtFilter volume (𝓝 x))
    (contDiff_smoothedPower hε).continuous.continuousAt

@[simp]
theorem deriv_smoothedPrimitive {β ε : ℝ} (hε : 0 < ε) :
    deriv (smoothedPrimitive β ε) = smoothedPower β ε := by
  ext x
  exact (hasDerivAt_smoothedPrimitive hε x).deriv

theorem deriv2_smoothedPrimitive {β ε : ℝ} (hε : 0 < ε) :
    deriv (deriv (smoothedPrimitive β ε)) = smoothedPowerDeriv β ε := by
  rw [deriv_smoothedPrimitive hε, deriv_smoothedPower hε]

/-- Lemma 5.1: $F_\varepsilon \in C^3(\mathbb{R})$. -/
theorem contDiff_smoothedPrimitive {β ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 3 (smoothedPrimitive β ε) := by
  rw [show (3 : ℕ∞ω) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothedPrimitive hε x).differentiableAt, by simp, ?_⟩
  rw [deriv_smoothedPrimitive hε]
  exact contDiff_smoothedPower hε

/-- Explicit closed-form expression for $F_\varepsilon$ on $|x| \le \varepsilon$ and
$|x| \ge \varepsilon$ matching (5.4) and (5.5). -/
noncomputable def smoothedPrimitiveFormula (β ε x : ℝ) : ℝ :=
  if |x| ≤ ε then
    smoothCoeffA β ε / 2 * x ^ 2 + smoothCoeffB β ε / 4 * x ^ 4 + smoothCoeffC β ε / 6 * x ^ 6
  else
    |x| ^ (β + 1) / (β + 1) + smoothConstD β ε

theorem smoothedPrimitiveFormula_of_abs_le {β ε x : ℝ} (hx : |x| ≤ ε) :
    smoothedPrimitiveFormula β ε x =
      smoothCoeffA β ε / 2 * x ^ 2 + smoothCoeffB β ε / 4 * x ^ 4 +
        smoothCoeffC β ε / 6 * x ^ 6 := by
  simp [smoothedPrimitiveFormula, hx]

theorem smoothedPrimitiveFormula_of_ge {β ε x : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hx : ε ≤ |x|) :
    smoothedPrimitiveFormula β ε x = |x| ^ (β + 1) / (β + 1) + smoothConstD β ε := by
  unfold smoothedPrimitiveFormula
  split_ifs with h
  · have h_eq : |x| = ε := le_antisymm h hx
    rw [h_eq]
    rcases abs_eq hε.le |>.mp h_eq with rfl | rfl
    · exact smoothCoeff_match_primitive hβ hε
    · convert smoothCoeff_match_primitive hβ hε using 1; ring
  · rfl

theorem hasDerivAt_smoothedPrimitiveFormula {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothedPrimitiveFormula β ε) (smoothedPower β ε x) x := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  refine hasDerivAt_three_piece hε
    (f_left := fun y ↦ (-y) ^ (β + 1) / (β + 1) + smoothConstD β ε)
    (f_mid := fun y ↦ smoothCoeffA β ε / 2 * y ^ 2 + smoothCoeffB β ε / 4 * y ^ 4 +
      smoothCoeffC β ε / 6 * y ^ 6)
    (f_right := fun y ↦ y ^ (β + 1) / (β + 1) + smoothConstD β ε)
    (f'_left := fun y ↦ -(-y) ^ β)
    (f'_mid := fun y ↦ smoothCoeffA β ε * y + smoothCoeffB β ε * y ^ 3 +
      smoothCoeffC β ε * y ^ 5)
    (f'_right := fun y ↦ y ^ β)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro y hy
    have hy' : y ≤ -ε := hy
    have hy_neg : y < 0 := lt_of_le_of_lt hy' (neg_lt_zero.mpr hε)
    have habs : ε ≤ |y| := by rw [abs_of_neg hy_neg]; linarith
    rw [smoothedPrimitiveFormula_of_ge hβ hε habs, abs_of_neg hy_neg]
  · intro y hy
    exact smoothedPrimitiveFormula_of_abs_le (abs_le.mpr hy)
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy
    have habs : ε ≤ |y| := by rw [abs_of_pos hy_pos]; exact hy
    rw [smoothedPrimitiveFormula_of_ge hβ hε habs, abs_of_pos hy_pos]
  · intro y hy
    have hy' : y ≤ -ε := hy
    have hy_neg : y < 0 := lt_of_le_of_lt hy' (neg_lt_zero.mpr hε)
    have habs : ε ≤ |y| := by rw [abs_of_neg hy_neg]; linarith
    rw [smoothedPower_of_ge hε habs, signedPower_of_neg β hy_neg]
  · intro y hy
    exact smoothedPower_of_abs_le (abs_le.mpr hy)
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy
    have habs : ε ≤ |y| := by rw [abs_of_pos hy_pos]; exact hy
    rw [smoothedPower_of_ge hε habs, signedPower_of_pos β hy_pos]
  · intro y hy
    have hy_pos : 0 < -y := by linarith
    have hd := (((hasDerivAt_neg y).rpow_const (p := β + 1)
      (Or.inl hy_pos.ne')).div_const (β + 1)).add_const (smoothConstD β ε)
    refine hd.congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp [hβ1]
  · intro y _
    have h1 : HasDerivAt (fun z : ℝ ↦ smoothCoeffA β ε / 2 * z ^ 2)
        (smoothCoeffA β ε * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul (smoothCoeffA β ε / 2) using 1; ring
    have h2 : HasDerivAt (fun z : ℝ ↦ smoothCoeffB β ε / 4 * z ^ 4)
        (smoothCoeffB β ε * y ^ 3) y := by
      convert (hasDerivAt_pow 4 y).const_mul (smoothCoeffB β ε / 4) using 1; ring
    have h3 : HasDerivAt (fun z : ℝ ↦ smoothCoeffC β ε / 6 * z ^ 6)
        (smoothCoeffC β ε * y ^ 5) y := by
      convert (hasDerivAt_pow 6 y).const_mul (smoothCoeffC β ε / 6) using 1; ring
    exact (h1.add h2).add h3
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy
    have hd := ((Real.hasDerivAt_rpow_const (x := y) (p := β + 1) (Or.inl hy_pos.ne')).div_const
      (β + 1)).add_const (smoothConstD β ε)
    refine hd.congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp [hβ1]

theorem smoothedPrimitive_eq_formula {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (x : ℝ) :
    smoothedPrimitive β ε x = smoothedPrimitiveFormula β ε x := by
  unfold smoothedPrimitive
  have h0 : smoothedPrimitiveFormula β ε 0 = 0 := by
    rw [smoothedPrimitiveFormula_of_abs_le (by simpa using hε.le)]
    ring
  have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_smoothedPrimitiveFormula hβ hε y)
    ((contDiff_smoothedPower hε).continuous.intervalIntegrable 0 x)
  rw [h_int, h0, sub_zero]

/-- Formula (5.4): for $|x| \le \varepsilon$,
$F_\varepsilon(x) = \frac{A}{2}x^2 + \frac{B}{4}x^4 + \frac{C}{6}x^6$. -/
theorem smoothedPrimitive_of_abs_le {β ε x : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hx : |x| ≤ ε) :
    smoothedPrimitive β ε x =
      smoothCoeffA β ε / 2 * x ^ 2 + smoothCoeffB β ε / 4 * x ^ 4 +
        smoothCoeffC β ε / 6 * x ^ 6 := by
  rw [smoothedPrimitive_eq_formula hβ hε x, smoothedPrimitiveFormula_of_abs_le hx]

/-- Formula (5.5): for $|x| \ge \varepsilon$,
$F_\varepsilon(x) = \frac{|x|^{\beta+1}}{\beta+1} + D_\varepsilon$. -/
theorem smoothedPrimitive_of_ge {β ε x : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hx : ε ≤ |x|) :
    smoothedPrimitive β ε x = |x| ^ (β + 1) / (β + 1) + smoothConstD β ε := by
  rw [smoothedPrimitive_eq_formula hβ hε x, smoothedPrimitiveFormula_of_ge hβ hε hx]

/-- Lemma 5.1: $F_\varepsilon$ is an even function. -/
@[simp]
theorem smoothedPrimitive_neg {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (x : ℝ) :
    smoothedPrimitive β ε (-x) = smoothedPrimitive β ε x := by
  rw [smoothedPrimitive_eq_formula hβ hε (-x), smoothedPrimitive_eq_formula hβ hε x]
  unfold smoothedPrimitiveFormula
  rw [abs_neg]
  split_ifs <;> ring

theorem even_smoothedPrimitive {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    Function.Even (smoothedPrimitive β ε) :=
  smoothedPrimitive_neg hβ hε

/-! ### Global bounds (5.6) and (5.11) on $F_\varepsilon$ and $F_\varepsilon''$ -/

/-- Explicit additive constant $K_\varepsilon := \frac{\varepsilon^{\beta+1}}{\beta+1} > 0$ for the
global lower bound $F_\varepsilon(x) \ge \frac{|x|^{\beta+1}}{\beta+1} - K_\varepsilon$ in (5.6). -/
noncomputable def smoothBoundK (β ε : ℝ) : ℝ :=
  ε ^ (β + 1) / (β + 1)

/-- Explicit uniform upper bound $M_\varepsilon$ for $\|F_\varepsilon''\|_\infty \le M_\varepsilon$
in (5.6) and (5.11). -/
noncomputable def smoothBoundM (β ε : ℝ) : ℝ :=
  max (|smoothCoeffA β ε| + 3 * |smoothCoeffB β ε| * ε ^ 2 + 5 * |smoothCoeffC β ε| * ε ^ 4)
    (β * ε ^ (β - 1))

theorem smoothBoundK_pos {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    0 < smoothBoundK β ε := by
  unfold smoothBoundK
  exact div_pos (Real.rpow_pos_of_pos hε (β + 1)) (by linarith)

theorem smoothBoundM_pos {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    0 < smoothBoundM β ε := by
  unfold smoothBoundM
  exact lt_max_of_lt_right (mul_pos hβ (Real.rpow_pos_of_pos hε (β - 1)))

/-- First inequality of (5.6): $F_\varepsilon(x) \ge 0$ for all $x \in \mathbb{R}$. -/
theorem smoothedPrimitive_nonneg {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) (x : ℝ) :
    0 ≤ smoothedPrimitive β ε x := by
  rcases le_total 0 x with hx | hx
  · unfold smoothedPrimitive
    exact intervalIntegral.integral_nonneg hx fun u hu ↦
      smoothedPower_nonneg hβ0 hβ1 hε hu.1
  · rw [← smoothedPrimitive_neg hβ0 hε x]
    unfold smoothedPrimitive
    exact intervalIntegral.integral_nonneg (neg_nonneg.mpr hx) fun u hu ↦
      smoothedPower_nonneg hβ0 hβ1 hε hu.1

/-- Second inequality of (5.6):
$F_\varepsilon(x) \ge \frac{|x|^{\beta+1}}{\beta+1} - K_\varepsilon$ for all $x \in \mathbb{R}$. -/
theorem smoothedPrimitive_ge_rpow_sub {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (x : ℝ) : |x| ^ (β + 1) / (β + 1) - smoothBoundK β ε ≤ smoothedPrimitive β ε x := by
  have hβ_pos : 0 < β + 1 := by linarith
  by_cases hle : |x| ≤ ε
  · have h1 : |x| ^ (β + 1) / (β + 1) ≤ smoothBoundK β ε := by
      unfold smoothBoundK
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg x) hle hβ_pos.le) hβ_pos.le
    have h2 : 0 ≤ smoothedPrimitive β ε x := smoothedPrimitive_nonneg hβ0 hβ1 hε x
    linarith
  · push Not at hle
    rw [smoothedPrimitive_of_ge hβ0 hε hle.le]
    have h_prod : 0 ≤ 48 + (β - 5) * (β - 3) * (β - 1) := by
      have : 48 + (β - 5) * (β - 3) * (β - 1) =
          33 + β * (23 - 9 * β + β ^ 2) := by ring
      have h_quad : 0 < 23 - 9 * β + β ^ 2 := by nlinarith
      nlinarith
    have h_const : -smoothBoundK β ε ≤ smoothConstD β ε := by
      unfold smoothBoundK smoothConstD
      have h_epos : 0 ≤ ε ^ (β + 1) := Real.rpow_nonneg hε.le (β + 1)
      have h_num : -ε ^ (β + 1) * (48 * (β + 1)) ≤
          ε ^ (β + 1) * ((β - 5) * (β - 3) * (β - 1)) * (β + 1) := by
        have : 0 ≤ ε ^ (β + 1) * (48 + (β - 5) * (β - 3) * (β - 1)) * (β + 1) :=
          mul_nonneg (mul_nonneg h_epos h_prod) hβ_pos.le
        linarith
      rwa [← neg_div, div_le_div_iff₀ hβ_pos (by positivity)]
    linarith

/-- Equation (5.11): for $|x| \ge \varepsilon$,
$|F_\varepsilon''(x)| = \beta |x|^{\beta-1} \le \beta \varepsilon^{\beta-1}$. -/
theorem abs_smoothedPowerDeriv_of_ge {β ε x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hx : ε ≤ |x|) :
    |smoothedPowerDeriv β ε x| = β * |x| ^ (β - 1) ∧
      β * |x| ^ (β - 1) ≤ β * ε ^ (β - 1) := by
  rw [smoothedPowerDeriv_of_ge hε hx]
  have h_pos : 0 ≤ β * |x| ^ (β - 1) :=
    mul_nonneg hβ0.le (Real.rpow_nonneg (abs_nonneg x) (β - 1))
  refine ⟨abs_of_nonneg h_pos, mul_le_mul_of_nonneg_left ?_ hβ0.le⟩
  exact Real.rpow_le_rpow_of_nonpos hε hx (by linarith)

/-- Third inequality of (5.6):
$|F_\varepsilon''(x)| \le M_\varepsilon$ for all $x \in \mathbb{R}$. -/
theorem abs_deriv2_smoothedPrimitive_le {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (x : ℝ) : |deriv (deriv (smoothedPrimitive β ε)) x| ≤ smoothBoundM β ε := by
  rw [deriv2_smoothedPrimitive hε]
  by_cases hle : |x| ≤ ε
  · rw [smoothedPowerDeriv_of_abs_le hle]
    have hx2 : x ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hε])
    have hx4 : x ^ 4 ≤ ε ^ 4 := by
      have : (x ^ 2) ^ 2 ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) hx2 2
      linarith
    have h_tri : |smoothCoeffA β ε + 3 * smoothCoeffB β ε * x ^ 2 +
        5 * smoothCoeffC β ε * x ^ 4| ≤
        |smoothCoeffA β ε| + 3 * |smoothCoeffB β ε| * ε ^ 2 +
          5 * |smoothCoeffC β ε| * ε ^ 4 := by
      calc
        |smoothCoeffA β ε + 3 * smoothCoeffB β ε * x ^ 2 + 5 * smoothCoeffC β ε * x ^ 4|
          ≤ |smoothCoeffA β ε + 3 * smoothCoeffB β ε * x ^ 2| +
              |5 * smoothCoeffC β ε * x ^ 4| := abs_add_le _ _
        _ ≤ |smoothCoeffA β ε| + |3 * smoothCoeffB β ε * x ^ 2| +
              |5 * smoothCoeffC β ε * x ^ 4| := by
            linarith [abs_add_le (smoothCoeffA β ε) (3 * smoothCoeffB β ε * x ^ 2)]
        _ = |smoothCoeffA β ε| + 3 * |smoothCoeffB β ε| * x ^ 2 +
              5 * |smoothCoeffC β ε| * x ^ 4 := by
            have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
            simp [abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg hx4_nonneg]
        _ ≤ |smoothCoeffA β ε| + 3 * |smoothCoeffB β ε| * ε ^ 2 +
              5 * |smoothCoeffC β ε| * ε ^ 4 := by
            gcongr
    exact h_tri.trans (le_max_left _ _)
  · push Not at hle
    obtain ⟨heq, hbound⟩ := abs_smoothedPowerDeriv_of_ge hβ0 hβ1 hε hle.le
    rw [heq]
    exact hbound.trans (le_max_right _ _)

theorem bddAbove_range_abs_deriv2_smoothedPrimitive {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε : 0 < ε) :
    BddAbove (range fun x ↦ |deriv (deriv (smoothedPrimitive β ε)) x|) :=
  ⟨smoothBoundM β ε, by rintro _ ⟨x, rfl⟩; exact abs_deriv2_smoothedPrimitive_le hβ0 hβ1 hε x⟩

theorem sSup_abs_deriv2_smoothedPrimitive_le {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) :
    sSup (range fun x ↦ |deriv (deriv (smoothedPrimitive β ε)) x|) ≤ smoothBoundM β ε :=
  csSup_le (range_nonempty _)
    (by rintro _ ⟨x, rfl⟩; exact abs_deriv2_smoothedPrimitive_le hβ0 hβ1 hε x)

/-! ### Uniform derivative, Lipschitz, and signed-power approximation bounds -/

/-- Definitional unfolding lemma for `smoothedPower`. -/
theorem smoothedPower_def (β ε x : ℝ) :
    smoothedPower β ε x =
      if |x| ≤ ε then
        smoothCoeffA β ε * x + smoothCoeffB β ε * x ^ 3 + smoothCoeffC β ε * x ^ 5
      else
        signedPower β x := rfl

/-- Definitional unfolding lemma for `smoothedPowerDeriv`. -/
theorem smoothedPowerDeriv_def (β ε x : ℝ) :
    smoothedPowerDeriv β ε x =
      if |x| ≤ ε then
        smoothCoeffA β ε + 3 * smoothCoeffB β ε * x ^ 2 + 5 * smoothCoeffC β ε * x ^ 4
      else
        β * |x| ^ (β - 1) := rfl

/-- Definitional unfolding lemma for `smoothedPrimitive`. -/
theorem smoothedPrimitive_def (β ε x : ℝ) :
    smoothedPrimitive β ε x = ∫ u in (0 : ℝ)..x, smoothedPower β ε u := rfl

/-- Definitional unfolding lemma for `smoothBoundK`. -/
theorem smoothBoundK_def (β ε : ℝ) : smoothBoundK β ε = ε ^ (β + 1) / (β + 1) := rfl

/-- Definitional unfolding lemma for `smoothBoundM`. -/
theorem smoothBoundM_def (β ε : ℝ) :
    smoothBoundM β ε =
      max (|smoothCoeffA β ε| + 3 * |smoothCoeffB β ε| * ε ^ 2 +
          5 * |smoothCoeffC β ε| * ε ^ 4)
        (β * ε ^ (β - 1)) := rfl

/-- Uniform derivative bound $|\varphi_\varepsilon'(x)| \le M_\varepsilon$ for all
$x \in \mathbb{R}$. -/
theorem abs_smoothedPowerDeriv_le {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) (x : ℝ) :
    |smoothedPowerDeriv β ε x| ≤ smoothBoundM β ε := by
  simpa only [deriv2_smoothedPrimitive hε] using abs_deriv2_smoothedPrimitive_le hβ0 hβ1 hε x

/-- Global Lipschitz estimate $|\varphi_\varepsilon(x) - \varphi_\varepsilon(y)| \le
M_\varepsilon |x - y|$ for all $x, y \in \mathbb{R}$. -/
theorem abs_smoothedPower_sub_le {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (x y : ℝ) : |smoothedPower β ε x - smoothedPower β ε y| ≤ smoothBoundM β ε * |x - y| := by
  have hM0 : 0 ≤ smoothBoundM β ε := (smoothBoundM_pos hβ0 hε).le
  have hlip := convex_univ.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f := smoothedPower β ε)
    (C := (smoothBoundM β ε).toNNReal)
    (fun z _ ↦ (hasDerivAt_smoothedPower hε z).hasDerivWithinAt)
    (fun z _ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hM0]
      exact abs_smoothedPowerDeriv_le hβ0 hβ1 hε z)
  simpa only [Real.dist_eq, Real.coe_toNNReal _ hM0] using hlip.dist_le_mul x trivial y trivial

/-- Uniform approximation error $|\varphi_\varepsilon(x) - \mathrm{sgn}(x)|x|^\beta| \le
(M_\varepsilon \varepsilon + \varepsilon^\beta)$ for all $x \in \mathbb{R}$, vanishing outside
$(-\varepsilon, \varepsilon)$. -/
theorem abs_smoothedPower_sub_signedPower_le {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (x : ℝ) : |smoothedPower β ε x - signedPower β x| ≤ smoothBoundM β ε * ε + ε ^ β := by
  by_cases hle : |x| ≤ ε
  · have h1 : |smoothedPower β ε x| ≤ smoothBoundM β ε * ε := by
      have := abs_smoothedPower_sub_le hβ0 hβ1 hε x 0
      rw [smoothedPower_zero hε.le, sub_zero, sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left hle (smoothBoundM_pos hβ0 hε).le)
    have h2 : |signedPower β x| ≤ ε ^ β := by
      rw [abs_signedPower hβ0]
      exact Real.rpow_le_rpow (abs_nonneg x) hle hβ0.le
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · push Not at hle
    rw [smoothedPower_of_ge hε hle.le, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (smoothBoundM_pos hβ0 hε).le hε.le)
      (Real.rpow_nonneg hε.le β)

/-! ### Complete statement of Lemma 5.1 -/

/-- **Lemma 5.1 (Smoothed power and primitive)** (`\label{lem:5.1}`, equations (5.1)–(5.6)):
For $0 < \beta < 1$ and $\varepsilon > 0$, the odd function $\varphi_\varepsilon$ defined by
(5.1)–(5.2) lies in $C^2(\mathbb{R})$, and its primitive
$F_\varepsilon(x) = \int_0^x \varphi_\varepsilon(u)\,du$ lies in $C^3(\mathbb{R})$, is even,
satisfies the explicit formulas (5.4)–(5.5) with $D_\varepsilon < 0$, and obeys the global
bounds (5.6). -/
theorem lem_5_1_smoothedPower_and_primitive {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) :
    Function.Odd (smoothedPower β ε) ∧
    ContDiff ℝ 2 (smoothedPower β ε) ∧
    ContDiff ℝ 3 (smoothedPrimitive β ε) ∧
    Function.Even (smoothedPrimitive β ε) ∧
    (∀ x, |x| ≤ ε →
      smoothedPrimitive β ε x =
        smoothCoeffA β ε / 2 * x ^ 2 + smoothCoeffB β ε / 4 * x ^ 4 +
          smoothCoeffC β ε / 6 * x ^ 6) ∧
    (∀ x, ε ≤ |x| →
      smoothedPrimitive β ε x = |x| ^ (β + 1) / (β + 1) + smoothConstD β ε) ∧
    smoothConstD β ε < 0 ∧
    (∃ K M : ℝ, ∀ x : ℝ,
      0 ≤ smoothedPrimitive β ε x ∧
      |x| ^ (β + 1) / (β + 1) - K ≤ smoothedPrimitive β ε x ∧
      |deriv (deriv (smoothedPrimitive β ε)) x| ≤ M) :=
  ⟨odd_smoothedPower β ε,
   contDiff_smoothedPower hε,
   contDiff_smoothedPrimitive hε,
   even_smoothedPrimitive hβ0 hε,
   fun _ hx ↦ smoothedPrimitive_of_abs_le hβ0 hε hx,
   fun _ hx ↦ smoothedPrimitive_of_ge hβ0 hε hx,
   smoothConstD_lt_zero hβ0 hβ1 hε,
   ⟨smoothBoundK β ε, smoothBoundM β ε, fun x ↦
     ⟨smoothedPrimitive_nonneg hβ0 hβ1 hε x,
      smoothedPrimitive_ge_rpow_sub hβ0 hβ1 hε x,
      abs_deriv2_smoothedPrimitive_le hβ0 hβ1 hε x⟩⟩⟩

end Papers.arxiv_2610_08631
