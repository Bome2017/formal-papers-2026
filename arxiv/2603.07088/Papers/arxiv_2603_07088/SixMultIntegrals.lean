module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.SixMultRegimes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuum Integrands and Exact Double Integrals for Regimes 1--3

This module defines the continuum integrands `sixMultH1`, `sixMultH2`, `sixMultH3` and the
asymptotic constants `sixMultC1`, `sixMultC2`, `sixMultC3`, `sixMultLimit` from Section 4 and
Appendix C of `arXiv:2603.07088`,
proves boundedness and continuity properties on $[0, \pi/6]^2$, and evaluates the exact double
integrals in `lem:2ndregime`, `lem:3rdregime`, and `lem:4thregime` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_07088.sixMultH1`, `Papers.arxiv_2603_07088.sixMultH2`,
  `Papers.arxiv_2603_07088.sixMultH3`: Regime 1--3 continuum integrands on $[0, \pi/6]^2$
- `Papers.arxiv_2603_07088.sixMultC1`, `Papers.arxiv_2603_07088.sixMultC2`,
  `Papers.arxiv_2603_07088.sixMultC3`, `Papers.arxiv_2603_07088.sixMultLimit`: limiting
  constants $C_1, C_2, C_3, C_*$
- `Papers.arxiv_2603_07088.integral_sixMultH1`,
  `Papers.arxiv_2603_07088.integral_sixMultH2`,
  `Papers.arxiv_2603_07088.integral_sixMultH3`: exact double integrals for Appendix C and
  Section 4
- `Papers.arxiv_2603_07088.sixMultLimit_eq_prod`,
  `Papers.arxiv_2603_07088.one_lt_sixMultLimit_rpow_ninth`: algebraic assembly of $C_*$ and
  $C_*^{1/9} > 1$

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 1 / Section 4 (`\label{thr:6mult}`, `lem:2ndregime`, `lem:3rdregime`, `lem:4thregime`):
    constants and integrands
  - Appendix C (`\label{app:AnIntegral}`, `subsec:integral_v1`--`subsec:integral_v3`): exact
    closed-form double integrals

## Formalization Notes

None.
-/

public section

open Filter Set Finset MeasureTheory Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Continuum Integrands and Constants -/

/-- Regime 1 continuum integrand (`lem:2ndregime`, `subsec:integral_v1`). -/
noncomputable def sixMultH1 (x y : ℝ) : ℝ :=
  (2 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) +
    4 * Real.sin x ^ 2 * Real.sin y ^ 2) / Real.sin (x + y) ^ 4

/-- Definitional unfolding of `sixMultH1`. -/
theorem sixMultH1_def (x y : ℝ) :
    sixMultH1 x y =
      (2 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) +
        4 * Real.sin x ^ 2 * Real.sin y ^ 2) / Real.sin (x + y) ^ 4 := by rfl

/-- Auxiliary cosine projection sum $K_0(x, y)$ in the Regime 2 expansion. -/
noncomputable def sixMultK0 (x y : ℝ) : ℝ :=
  Real.cos (Real.pi / 6 + x) * Real.sin x + Real.cos (Real.pi / 6 + y) * Real.sin y

/-- Definitional unfolding of `sixMultK0`. -/
theorem sixMultK0_def (x y : ℝ) :
    sixMultK0 x y =
      Real.cos (Real.pi / 6 + x) * Real.sin x + Real.cos (Real.pi / 6 + y) * Real.sin y := by
  rfl

/-- Auxiliary sine projection difference $L_0(x, y)$ in the Regime 2 expansion. -/
noncomputable def sixMultL0 (x y : ℝ) : ℝ :=
  Real.sin (Real.pi / 6 + x) * Real.sin x - Real.sin (Real.pi / 6 + y) * Real.sin y

/-- Definitional unfolding of `sixMultL0`. -/
theorem sixMultL0_def (x y : ℝ) :
    sixMultL0 x y =
      Real.sin (Real.pi / 6 + x) * Real.sin x - Real.sin (Real.pi / 6 + y) * Real.sin y := by
  rfl

/-- Regime 2 continuum integrand (`lem:3rdregime`, `subsec:integral_v2`). -/
noncomputable def sixMultH2 (x y : ℝ) : ℝ :=
  (Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y + sixMultL0 x y ^ 2) /
    Real.sin (x + y + Real.pi / 6) ^ 4

/-- Definitional unfolding of `sixMultH2`. -/
theorem sixMultH2_def (x y : ℝ) :
    sixMultH2 x y =
      (Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y + sixMultL0 x y ^ 2) /
        Real.sin (x + y + Real.pi / 6) ^ 4 := by rfl

/-- Regime 3 continuum integrand $\sec^2(x - y)$ (`lem:4thregime`, `subsec:integral_v3`). -/
noncomputable def sixMultH3 (x y : ℝ) : ℝ := 1 / Real.cos (x - y) ^ 2

/-- Definitional unfolding of `sixMultH3`. -/
theorem sixMultH3_def (x y : ℝ) : sixMultH3 x y = 1 / Real.cos (x - y) ^ 2 := by rfl

/-- Limiting constant $C_1$ for Regime 1 (`lem:2ndregime`). -/
noncomputable def sixMultC1 : ℝ :=
  Real.exp (1 / 4 - Real.pi * Real.sqrt 3 / 24 - Real.log 3 / 8)

/-- Limiting constant $C_2$ for Regime 2 (`lem:3rdregime`). -/
noncomputable def sixMultC2 : ℝ :=
  Real.exp (-1 / 4 - Real.log 2 / 2 - Real.pi * Real.sqrt 3 / 24 + 5 * Real.log 3 / 8)

/-- Limiting constant $C_3 = \sqrt{3}/2$ for Regime 3 (`lem:4thregime`). -/
noncomputable def sixMultC3 : ℝ := Real.sqrt 3 / 2

/-- Limiting constant $C_* = \frac{3^{9/4}}{2^3} \exp\bigl(\frac{\pi^2 - 2\sqrt{3}\pi}{8}\bigr)$
(`thr:6mult`). -/
noncomputable def sixMultLimit : ℝ :=
  (3 : ℝ) ^ ((9 : ℝ) / 4) / 8 * Real.exp ((Real.pi ^ 2 - 2 * Real.sqrt 3 * Real.pi) / 8)

theorem sixMultC1_def :
    sixMultC1 = Real.exp (1 / 4 - Real.pi * Real.sqrt 3 / 24 - Real.log 3 / 8) := by rfl

theorem sixMultC2_def :
    sixMultC2 =
      Real.exp (-1 / 4 - Real.log 2 / 2 - Real.pi * Real.sqrt 3 / 24 + 5 * Real.log 3 / 8) := by
  rfl

theorem sixMultC3_def : sixMultC3 = Real.sqrt 3 / 2 := by rfl

theorem sixMultLimit_def :
    sixMultLimit =
      (3 : ℝ) ^ ((9 : ℝ) / 4) / 8 * Real.exp ((Real.pi ^ 2 - 2 * Real.sqrt 3 * Real.pi) / 8) := by
  rfl

theorem sixMultC1_pos : 0 < sixMultC1 := Real.exp_pos _
theorem sixMultC2_pos : 0 < sixMultC2 := Real.exp_pos _
theorem sixMultC3_pos : 0 < sixMultC3 := by rw [sixMultC3_def]; positivity
theorem sixMultLimit_pos : 0 < sixMultLimit := by rw [sixMultLimit_def]; positivity

/-- Product identity combining $e^{\pi^2/8}$ and $C_1^3 C_2^3 C_3^{3/2}$ into $C_*$. -/
theorem sixMultLimit_eq_prod :
    Real.exp (Real.pi ^ 2 / 8) * sixMultC1 ^ 3 * sixMultC2 ^ 3 * sixMultC3 ^ ((3 : ℝ) / 2) =
      sixMultLimit := by
  have hc1 : sixMultC1 ^ 3 =
      Real.exp (3 / 4 - Real.pi * Real.sqrt 3 / 8 - 3 * Real.log 3 / 8) := by
    rw [sixMultC1_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc2 : sixMultC2 ^ 3 =
      Real.exp (-3 / 4 - 3 * Real.log 2 / 2 - Real.pi * Real.sqrt 3 / 8 +
        15 * Real.log 3 / 8) := by
    rw [sixMultC2_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc3 : sixMultC3 ^ ((3 : ℝ) / 2) =
      Real.exp (3 / 4 * Real.log 3 - 3 / 2 * Real.log 2) := by
    have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    rw [sixMultC3_def, Real.div_rpow h3.le (by norm_num),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub]
    congr 1; ring
  have hpow3 : (3 : ℝ) ^ ((9 : ℝ) / 4) / 8 =
      Real.exp (9 / 4 * Real.log 3 - 3 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      show (8 : ℝ) = Real.exp (3 * Real.log 2) by
        rw [mul_comm (3 : ℝ), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
      ← Real.exp_sub]
    congr 1; ring
  rw [hc1, hc2, hc3, sixMultLimit_def, hpow3]
  simp only [← Real.exp_add]
  congr 1; ring

/-- Strict lower bound $C_*^{1/9} > 1$ appearing in `thr:6mult`. -/
theorem one_lt_sixMultLimit_rpow_ninth : 1 < sixMultLimit ^ ((1 : ℝ) / 9) := by
  refine Real.one_lt_rpow ?_ (by norm_num)
  rw [sixMultLimit_def]
  have hpow4_lo : (13 / 10 : ℝ) ^ 4 < 3 := by norm_num
  have h3_rpow_lo : (13 / 10 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast (13 / 10 : ℝ) 4] at hpow4_lo
    have h1 := Real.rpow_lt_rpow (by positivity) hpow4_lo (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h1
  have h94_lo : (117 / 80 : ℝ) < (3 : ℝ) ^ ((9 : ℝ) / 4) / 8 := by
    have hsplit : (3 : ℝ) ^ ((9 : ℝ) / 4) = 9 * (3 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (9 : ℝ) / 4 = 2 + 1 / 4 by norm_num, Real.rpow_add (by norm_num),
        show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num]
    rw [hsplit]; linarith
  have hsq3_hi : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_sq : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
  have h3pi : 2 * Real.sqrt 3 * Real.pi ≤ 2 * (7 / 4) * 3.15 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2, hsq3_hi, show (0 : ℝ) ≤ Real.sqrt 3 by positivity]
  have hexp_arg : (-15 / 100 : ℝ) ≤ (Real.pi ^ 2 - 2 * Real.sqrt 3 * Real.pi) / 8 := by linarith
  have hexp_lo : (85 / 100 : ℝ) ≤ Real.exp ((Real.pi ^ 2 - 2 * Real.sqrt 3 * Real.pi) / 8) := by
    linarith [Real.add_one_le_exp ((Real.pi ^ 2 - 2 * Real.sqrt 3 * Real.pi) / 8)]
  calc (1 : ℝ) < (117 / 80) * (85 / 100) := by norm_num
    _ ≤ (117 / 80) * Real.exp ((Real.pi ^ 2 - 2 * Real.sqrt 3 * Real.pi) / 8) :=
        mul_le_mul_of_nonneg_left hexp_lo (by norm_num)
    _ < (3 : ℝ) ^ ((9 : ℝ) / 4) / 8 *
          Real.exp ((Real.pi ^ 2 - 2 * Real.sqrt 3 * Real.pi) / 8) :=
        mul_lt_mul_of_pos_right h94_lo (Real.exp_pos _)

/-! ### 2. Positivity, Boundedness, and Continuity on `[0, π/6]^2` -/

theorem sixMultH1_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) : 0 ≤ sixMultH1 x y := by
  rw [sixMultH1_def]
  have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
  have hcxy : 0 ≤ Real.cos (x + y) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact div_nonneg (by positivity) (by positivity)

theorem sixMultH1_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) : sixMultH1 x y ≤ 13 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [sixMultH1_def]
  · have hsxy_pos : 0 < Real.sin (x + y) := Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [Real.pi_pos])
    have hsxy_lo : 2 / Real.pi * (x + y) ≤ Real.sin (x + y) :=
      Real.mul_le_sin (by linarith) (by linarith [Real.pi_pos])
    have hsxy4_lo : (2 / Real.pi * (x + y)) ^ 4 ≤ Real.sin (x + y) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hsxy_lo 4
    have hsx_nn : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_pos])
    have hsy_nn : 0 ≤ Real.sin y :=
      Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
    have hsx_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
    have hsy_le : Real.sin y ≤ y := Real.sin_le hy0
    have hnum_le :
        2 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) +
          4 * Real.sin x ^ 2 * Real.sin y ^ 2 ≤
        2 * (x ^ 2 + y ^ 2) * x * y * 1 + 4 * x ^ 2 * y ^ 2 := by
      have hcos_le : Real.cos (x + y) ≤ 1 := Real.cos_le_one _
      have hcos_nn : 0 ≤ Real.cos (x + y) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h1 : Real.sin x ^ 2 + Real.sin y ^ 2 ≤ x ^ 2 + y ^ 2 :=
        add_le_add (pow_le_pow_left₀ hsx_nn hsx_le 2) (pow_le_pow_left₀ hsy_nn hsy_le 2)
      have h2 : Real.sin x * Real.sin y ≤ x * y := mul_le_mul hsx_le hsy_le hsy_nn hx_pos.le
      have h3 : Real.sin x ^ 2 * Real.sin y ^ 2 ≤ x ^ 2 * y ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hsx_nn hsx_le 2) (pow_le_pow_left₀ hsy_nn hsy_le 2)
          (by positivity) (by positivity)
      have hprod1 : (Real.sin x ^ 2 + Real.sin y ^ 2) * (Real.sin x * Real.sin y) *
            Real.cos (x + y) ≤ (x ^ 2 + y ^ 2) * (x * y) * 1 :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hcos_le hcos_nn
          (by positivity)
      linarith
    have hpoly_le : 2 * (x ^ 2 + y ^ 2) * x * y * 1 + 4 * x ^ 2 * y ^ 2 ≤ (x + y) ^ 4 := by
      have hdiff : (x + y) ^ 4 - (2 * (x ^ 2 + y ^ 2) * x * y * 1 + 4 * x ^ 2 * y ^ 2) =
          x ^ 4 + y ^ 4 + 2 * x ^ 3 * y + 2 * x * y ^ 3 + 2 * x ^ 2 * y ^ 2 := by ring
      have hnn : 0 ≤ x ^ 4 + y ^ 4 + 2 * x ^ 3 * y + 2 * x * y ^ 3 + 2 * x ^ 2 * y ^ 2 := by
        positivity
      linarith
    have hpi_le : (Real.pi / 2) ^ 4 ≤ 13 := by
      have := Real.pi_lt_d2
      have h1 : Real.pi / 2 ≤ 1.575 := by linarith
      calc (Real.pi / 2) ^ 4 ≤ 1.575 ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ ≤ 13 := by norm_num
    rw [sixMultH1_def, div_le_iff₀ (pow_pos hsxy_pos 4)]
    calc 2 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) +
          4 * Real.sin x ^ 2 * Real.sin y ^ 2
        ≤ (x + y) ^ 4 := hnum_le.trans hpoly_le
      _ = (Real.pi / 2) ^ 4 * (2 / Real.pi * (x + y)) ^ 4 := by
          field_simp [Real.pi_ne_zero]
      _ ≤ 13 * Real.sin (x + y) ^ 4 := mul_le_mul hpi_le hsxy4_lo (by positivity) (by positivity)

theorem continuousOn_sixMultH1_off_zero :
    ContinuousOn (fun p : ℝ × ℝ ↦ sixMultH1 p.1 p.2)
      ((Set.Icc 0 (Real.pi / 6) ×ˢ Set.Icc 0 (Real.pi / 6)) \ {(0, 0)}) := by
  intro p hp
  rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hp0⟩
  have hxy_pos : 0 < p.1 + p.2 := by
    by_contra hle
    exact hp0 (Prod.ext (by linarith) (by linarith))
  have hsin_ne : Real.sin (p.1 + p.2) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (Real.sin_pos_of_pos_of_lt_pi hxy_pos (by linarith [Real.pi_pos])).ne'
  have hc : ContinuousAt (fun q : ℝ × ℝ ↦ sixMultH1 q.1 q.2) p := by
    unfold sixMultH1
    fun_prop (disch := exact hsin_ne)
  exact hc.continuousWithinAt

theorem sin_add_pi_div_six_ge_half {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) : 1 / 2 ≤ Real.sin (x + y + Real.pi / 6) := by
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith) (by linarith)

theorem continuousOn_sixMultH2 :
    ContinuousOn (fun p : ℝ × ℝ ↦ sixMultH2 p.1 p.2)
      (Set.Icc 0 (Real.pi / 6) ×ˢ Set.Icc 0 (Real.pi / 6)) := by
  intro p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hsin_ne : Real.sin (p.1 + p.2 + Real.pi / 6) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (by linarith [sin_add_pi_div_six_ge_half hx0 hx1 hy0 hy1])
  have hc : ContinuousAt (fun q : ℝ × ℝ ↦ sixMultH2 q.1 q.2) p := by
    unfold sixMultH2 sixMultK0 sixMultL0
    fun_prop (disch := exact hsin_ne)
  exact hc.continuousWithinAt

theorem abs_sixMultH2_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) : |sixMultH2 x y| ≤ 96 := by
  have hsin_lo : 1 / 2 ≤ Real.sin (x + y + Real.pi / 6) :=
    sin_add_pi_div_six_ge_half hx0 hx1 hy0 hy1
  have hsin4_lo : (1 / 16 : ℝ) ≤ Real.sin (x + y + Real.pi / 6) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num) hsin_lo 4
    linarith
  have hk0 : |sixMultK0 x y| ≤ 2 := by
    rw [sixMultK0_def]
    calc |Real.cos (Real.pi / 6 + x) * Real.sin x + Real.cos (Real.pi / 6 + y) * Real.sin y|
        ≤ |Real.cos (Real.pi / 6 + x) * Real.sin x| +
            |Real.cos (Real.pi / 6 + y) * Real.sin y| := abs_add_le _ _
      _ = |Real.cos (Real.pi / 6 + x)| * |Real.sin x| +
            |Real.cos (Real.pi / 6 + y)| * |Real.sin y| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 := by
          gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _;
            exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
      _ = 2 := by norm_num
  have hl0 : |sixMultL0 x y| ≤ 2 := by
    rw [sixMultL0_def]
    calc |Real.sin (Real.pi / 6 + x) * Real.sin x - Real.sin (Real.pi / 6 + y) * Real.sin y|
        ≤ |Real.sin (Real.pi / 6 + x) * Real.sin x| +
            |Real.sin (Real.pi / 6 + y) * Real.sin y| := abs_sub _ _
      _ = |Real.sin (Real.pi / 6 + x)| * |Real.sin x| +
            |Real.sin (Real.pi / 6 + y)| * |Real.sin y| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 := by
          gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_sin_le_one _;
            exact Real.abs_sin_le_one _; exact Real.abs_sin_le_one _]
      _ = 2 := by norm_num
  have hnum : |Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y + sixMultL0 x y ^ 2| ≤ 6 := by
    calc |Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y + sixMultL0 x y ^ 2|
        ≤ |Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y| + |sixMultL0 x y ^ 2| :=
          abs_add_le _ _
      _ = |Real.sin (x + y + Real.pi / 6)| ^ 2 * |sixMultK0 x y| + |sixMultL0 x y| ^ 2 := by
          rw [abs_mul, abs_pow, abs_pow]
      _ ≤ 1 ^ 2 * 2 + 2 ^ 2 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = 6 := by norm_num
  rw [sixMultH2_def, abs_div,
    abs_of_pos (pow_pos (by linarith : 0 < Real.sin (x + y + Real.pi / 6)) 4)]
  calc |Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y + sixMultL0 x y ^ 2| /
        Real.sin (x + y + Real.pi / 6) ^ 4
      ≤ 6 / (1 / 16) := div_le_div₀ (by norm_num) hnum (by positivity) hsin4_lo
    _ = 96 := by norm_num

theorem cos_sub_ge_sqrt_three_div_two {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) : Real.sqrt 3 / 2 ≤ Real.cos (x - y) := by
  rw [← Real.cos_pi_div_six, ← Real.cos_abs (x - y)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem continuousOn_sixMultH3 :
    ContinuousOn (fun p : ℝ × ℝ ↦ sixMultH3 p.1 p.2)
      (Set.Icc 0 (Real.pi / 6) ×ˢ Set.Icc 0 (Real.pi / 6)) := by
  intro p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hcos_ne : Real.cos (p.1 - p.2) ^ 2 ≠ 0 := by
    have := cos_sub_ge_sqrt_three_div_two hx0 hx1 hy0 hy1
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    exact pow_ne_zero 2 (by linarith)
  have hc : ContinuousAt (fun q : ℝ × ℝ ↦ sixMultH3 q.1 q.2) p := by
    unfold sixMultH3
    fun_prop (disch := exact hcos_ne)
  exact hc.continuousWithinAt

theorem abs_sixMultH3_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) : |sixMultH3 x y| ≤ 4 / 3 := by
  have hc := cos_sub_ge_sqrt_three_div_two hx0 hx1 hy0 hy1
  have hc2 : 3 / 4 ≤ Real.cos (x - y) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hc 2
    rw [div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num] at h
    exact h
  rw [sixMultH3_def, abs_div, abs_one, abs_of_pos (by linarith)]
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hc2).trans_eq (by norm_num)

/-! ### 3. Arctan Substitution Identities -/

private noncomputable def aLim : ℝ := 1 / Real.sqrt 3

private lemma aLim_pos : 0 < aLim := by rw [aLim]; positivity

private lemma aLim_sq : aLim ^ 2 = 1 / 3 := by
  rw [aLim, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma arctan_aLim : Real.arctan aLim = Real.pi / 6 := by
  rw [aLim, ← Real.tan_pi_div_six]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma image_arctan_Ioc :
    Real.arctan '' Set.Ioc 0 aLim = Set.Ioc 0 (Real.pi / 6) := by
  ext y; constructor
  · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
    exact ⟨Real.arctan_zero ▸ Real.arctan_strictMono hv0,
      arctan_aLim ▸ Real.arctan_strictMono.monotone hv1⟩
  · intro ⟨hy0, hy1⟩
    refine ⟨Real.tan y, ⟨?_, ?_⟩, Real.arctan_tan (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])⟩
    · exact Real.tan_pos_of_pos_of_lt_pi_div_two hy0 (by linarith [Real.pi_pos])
    · rw [aLim, ← Real.tan_pi_div_six]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hy1

private lemma integral_arctan_comp {g : ℝ → ℝ} :
    (∫ x in (0 : ℝ)..(Real.pi / 6), g x) =
      ∫ u in (0 : ℝ)..aLim, g (Real.arctan u) / (1 + u ^ 2) := by
  rw [intervalIntegral.integral_of_le (by positivity [Real.pi_pos]),
    intervalIntegral.integral_of_le aLim_pos.le,
    ← image_arctan_Ioc, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioc (fun u _ ↦ (Real.hasDerivAt_arctan u).hasDerivWithinAt)
      Real.arctan_strictMono.injective.injOn g]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  have hp : 0 < 1 / (1 + u ^ 2) := by positivity
  rw [smul_eq_mul, abs_of_pos hp, one_div, mul_comm, ← div_eq_mul_inv]

private lemma sixMultH1_arctan_eq {u v : ℝ} (huv : u + v ≠ 0) :
    sixMultH1 (Real.arctan u) (Real.arctan v) = 2 * u * v * (1 + u * v) / (u + v) ^ 2 := by
  have hu2 : 0 < 1 + u ^ 2 := by positivity
  have hv2 : 0 < 1 + v ^ 2 := by positivity
  have r1 : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu2).ne'
  have r2 : Real.sqrt (1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv2).ne'
  have hr1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hu2.le
  have hr2 : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt hv2.le
  rw [sixMultH1_def, Real.sin_add, Real.cos_add, Real.sin_arctan, Real.sin_arctan,
    Real.cos_arctan, Real.cos_arctan]
  field_simp [r1, r2, huv]
  rw [hr1, hr2]
  ring

private lemma sixMultH2_arctan_eq {u v : ℝ}
    (hS : (Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1) ≠ 0) :
    sixMultH2 (Real.arctan u) (Real.arctan v) =
      -2 * (2 * u ^ 2 * v ^ 2 - Real.sqrt 3 * u ^ 2 * v - u ^ 2 - Real.sqrt 3 * u * v ^ 2 +
        4 * u * v - Real.sqrt 3 * u - v ^ 2 - Real.sqrt 3 * v) /
        ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)) ^ 2 := by
  have hu2 : 0 < 1 + u ^ 2 := by positivity
  have hv2 : 0 < 1 + v ^ 2 := by positivity
  have r1 : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu2).ne'
  have r2 : Real.sqrt (1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv2).ne'
  have hr1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hu2.le
  have hr2 : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt hv2.le
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin_sum : Real.sin (Real.arctan u + Real.arctan v + Real.pi / 6) =
      ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)) /
        (2 * Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) := by
    rw [Real.sin_add (Real.arctan u + Real.arctan v) (Real.pi / 6),
      Real.sin_add (Real.arctan u) (Real.arctan v),
      Real.cos_add (Real.arctan u) (Real.arctan v),
      Real.sin_pi_div_six, Real.cos_pi_div_six,
      Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
    field_simp [r1, r2]; ring
  have hsin2 : Real.sin (Real.arctan u + Real.arctan v + Real.pi / 6) ^ 2 =
      ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)) ^ 2 /
        (4 * (1 + u ^ 2) * (1 + v ^ 2)) := by
    rw [hsin_sum, div_pow, mul_pow, mul_pow, hr1, hr2]; ring
  have hsin4 : Real.sin (Real.arctan u + Real.arctan v + Real.pi / 6) ^ 4 =
      ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)) ^ 4 /
        (16 * (1 + u ^ 2) ^ 2 * (1 + v ^ 2) ^ 2) := by
    rw [show Real.sin (Real.arctan u + Real.arctan v + Real.pi / 6) ^ 4 =
        (Real.sin (Real.arctan u + Real.arctan v + Real.pi / 6) ^ 2) ^ 2 by ring, hsin2, div_pow]
    congr 1 <;> ring
  have hK0 : sixMultK0 (Real.arctan u) (Real.arctan v) =
      (Real.sqrt 3 * u - u ^ 2) / (2 * (1 + u ^ 2)) +
        (Real.sqrt 3 * v - v ^ 2) / (2 * (1 + v ^ 2)) := by
    rw [sixMultK0_def, Real.cos_add (Real.pi / 6) (Real.arctan u),
      Real.cos_add (Real.pi / 6) (Real.arctan v), Real.sin_pi_div_six, Real.cos_pi_div_six,
      Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
    field_simp [r1, r2, hu2.ne', hv2.ne']
    ring_nf; rw [hr1, hr2]; ring
  have hL0 : sixMultL0 (Real.arctan u) (Real.arctan v) =
      (u + Real.sqrt 3 * u ^ 2) / (2 * (1 + u ^ 2)) -
        (v + Real.sqrt 3 * v ^ 2) / (2 * (1 + v ^ 2)) := by
    rw [sixMultL0_def, Real.sin_add (Real.pi / 6) (Real.arctan u),
      Real.sin_add (Real.pi / 6) (Real.arctan v), Real.sin_pi_div_six, Real.cos_pi_div_six,
      Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
    field_simp [r1, r2, hu2.ne', hv2.ne']
    ring_nf; rw [hr1, hr2]; ring
  rw [sixMultH2_def, hsin2, hsin4, hK0, hL0]
  field_simp [hu2.ne', hv2.ne', hS]
  ring_nf

/-! ### 4. Regime 1 Double Integral (`lem:2ndregime`) -/

private noncomputable def U1 (v u : ℝ) : ℝ :=
  -2 * v ^ 2 * (v ^ 2 - 1) / ((v ^ 2 + 1) ^ 2 * (u + v)) +
    v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3 * Real.log (1 + u ^ 2) +
    2 * v * (3 * v - v ^ 3) / (v ^ 2 + 1) ^ 3 * Real.arctan u -
    2 * v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3 * Real.log (u + v)

private noncomputable def F1 (v : ℝ) : ℝ :=
  2 * aLim * v * (v ^ 2 - 1) / ((v ^ 2 + 1) ^ 2 * (aLim + v)) +
    v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3 * Real.log (4 / 3) +
    Real.pi / 6 * (2 * v * (3 * v - v ^ 3) / (v ^ 2 + 1) ^ 3) -
    2 * v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3 * Real.log (aLim + v) +
    2 * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3 * (v * Real.log v)

private lemma hasDerivAt_U1 {v u : ℝ} (hv : 0 < v) (hu : 0 ≤ u) :
    HasDerivAt (U1 v)
      (2 * u * v * (1 + u * v) / ((u + v) ^ 2 * (1 + u ^ 2) * (v ^ 2 + 1))) u := by
  have huv_pos : 0 < u + v := by linarith
  have hu2_pos : 0 < 1 + u ^ 2 := by positivity
  have hv1_ne : v ^ 2 + 1 ≠ 0 := by positivity
  have d1 : HasDerivAt (fun t : ℝ ↦ -2 * v ^ 2 * (v ^ 2 - 1) / ((v ^ 2 + 1) ^ 2 * (t + v)))
      ((0 * ((v ^ 2 + 1) ^ 2 * (u + v)) - (-2 * v ^ 2 * (v ^ 2 - 1)) * ((v ^ 2 + 1) ^ 2 * 1)) /
        ((v ^ 2 + 1) ^ 2 * (u + v)) ^ 2) u := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (v ^ 2 + 1) ^ 2 * (t + v)) ((v ^ 2 + 1) ^ 2 * 1) u :=
      ((hasDerivAt_id u).add_const v).const_mul _
    exact (hasDerivAt_const u (-2 * v ^ 2 * (v ^ 2 - 1))).div hmul (by positivity)
  have d2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2)) (2 * u / (1 + u ^ 2)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
    simpa [div_eq_mul_inv, mul_comm] using h1.log hu2_pos.ne'
  have d3 : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := Real.hasDerivAt_arctan u
  have d4 : HasDerivAt (fun t : ℝ ↦ Real.log (t + v)) (1 / (u + v)) u := by
    simpa [one_div] using ((hasDerivAt_id u).add_const v).log huv_pos.ne'
  have hsum := ((d1.add (d2.const_mul (v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3))).add
    (d3.const_mul (2 * v * (3 * v - v ^ 3) / (v ^ 2 + 1) ^ 3))).sub
    (d4.const_mul (2 * v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3))
  refine hsum.congr_deriv ?_
  field_simp [hv1_ne, huv_pos.ne', hu2_pos.ne']; ring

private lemma U1_sub_eq_F1 {v : ℝ} (hv : 0 < v) : U1 v aLim - U1 v 0 = F1 v := by
  have ha_pos : 0 < aLim := aLim_pos
  have hva_pos : 0 < aLim + v := by linarith
  have hv1_ne : v ^ 2 + 1 ≠ 0 := by positivity
  have h1a : 1 + aLim ^ 2 = 4 / 3 := by rw [aLim_sq]; norm_num
  rw [U1, U1, F1, h1a, arctan_aLim, Real.arctan_zero, zero_pow (by norm_num : 2 ≠ 0),
    add_zero, Real.log_one, zero_add]
  field_simp [hv1_ne, hva_pos.ne', hv.ne']; ring

private lemma inner_integral_sixMultH1 {v : ℝ} (hv0 : 0 < v) :
    (∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x (Real.arctan v)) / (1 + v ^ 2) = F1 v := by
  rw [integral_arctan_comp]
  have hcongr : (∫ u in (0 : ℝ)..aLim, sixMultH1 (Real.arctan u) (Real.arctan v) / (1 + u ^ 2)) =
      ∫ u in (0 : ℝ)..aLim,
        2 * u * v * (1 + u * v) / ((u + v) ^ 2 * (1 + u ^ 2) * (v ^ 2 + 1)) * (v ^ 2 + 1) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le aLim_pos.le] at hu
    rw [sixMultH1_arctan_eq (by linarith [hu.1])]
    have hv1_ne : v ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hv1_ne]
  rw [hcongr, intervalIntegral.integral_mul_const]
  have hderiv : ∀ u ∈ uIcc 0 aLim, HasDerivAt (U1 v)
      (2 * u * v * (1 + u * v) / ((u + v) ^ 2 * (1 + u ^ 2) * (v ^ 2 + 1))) u := by
    intro u hu
    rw [Set.uIcc_of_le aLim_pos.le] at hu
    exact hasDerivAt_U1 hv0 hu.1
  have hint : IntervalIntegrable
      (fun u ↦ 2 * u * v * (1 + u * v) / ((u + v) ^ 2 * (1 + u ^ 2) * (v ^ 2 + 1)))
      volume 0 aLim := by
    refine ContinuousOn.intervalIntegrable_of_Icc aLim_pos.le fun u hu ↦ ?_
    have hden : (u + v) ^ 2 * (1 + u ^ 2) * (v ^ 2 + 1) ≠ 0 := by
      have : 0 < u + v := by linarith [hu.1]
      positivity
    exact (ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hden)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, U1_sub_eq_F1 hv0]
  have hv2_ne : 1 + v ^ 2 ≠ 0 := by positivity
  field_simp [hv2_ne]; ring

private noncomputable def G1 (v : ℝ) : ℝ := v ^ 2 * (v ^ 2 - 1) / (v ^ 2 + 1) ^ 2

private noncomputable def Irem1 (v : ℝ) : ℝ :=
  (-4 * Real.sqrt 3 * v + 4) / (16 * (v ^ 2 + 1)) +
    Real.log ((3 * v + Real.sqrt 3) ^ 2 / (v ^ 2 + 1)) / 16 +
    Real.sqrt 3 / 8 * Real.arctan v

private noncomputable def T1 (v : ℝ) : ℝ :=
  -G1 v * Real.log (aLim + v) + v * (v ^ 2 - 1) / (v ^ 2 + 1) ^ 2 * (v * Real.log v) +
    1 / 2 * G1 v * Real.log (4 / 3) + Irem1 v +
    Real.pi / 6 * (2 * v ^ 3 / (v ^ 2 + 1) ^ 2)

private lemma continuousOn_F1 : ContinuousOn F1 (Set.Icc 0 aLim) := by
  intro v ⟨hv0, _⟩
  have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
  have hva : aLim + v ≠ 0 := by linarith [aLim_pos]
  unfold F1
  have h1 : ContinuousAt (fun t : ℝ ↦
      2 * aLim * t * (t ^ 2 - 1) / ((t ^ 2 + 1) ^ 2 * (aLim + t)) +
        t * (3 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 3 * Real.log (4 / 3) +
        Real.pi / 6 * (2 * t * (3 * t - t ^ 3) / (t ^ 2 + 1) ^ 3) -
        2 * t * (3 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 3 * Real.log (aLim + t)) v := by
    fun_prop (disch := first | exact hv1 | exact hva | positivity)
  have h2a : ContinuousAt (fun t : ℝ ↦ 2 * (3 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 3) v := by
    fun_prop (disch := first | exact hv1 | positivity)
  have h2 : ContinuousAt
      (fun t : ℝ ↦ 2 * (3 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 3 * (t * Real.log t)) v :=
    h2a.mul Real.continuous_mul_log.continuousAt
  exact (ContinuousAt.add h1 h2).continuousWithinAt

private lemma continuousOn_T1 : ContinuousOn T1 (Set.Icc 0 aLim) := by
  intro v ⟨hv0, _⟩
  have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
  have hva : aLim + v ≠ 0 := by linarith [aLim_pos]
  have h3v : (3 * v + Real.sqrt 3) ^ 2 / (v ^ 2 + 1) ≠ 0 := by
    have : 0 < 3 * v + Real.sqrt 3 := by positivity
    positivity
  unfold T1 G1 Irem1
  have h1 : ContinuousAt (fun t : ℝ ↦
      -(t ^ 2 * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) * Real.log (aLim + t)) v := by
    fun_prop (disch := first | exact hv1 | exact hva | positivity)
  have h2a : ContinuousAt (fun t : ℝ ↦ t * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) v := by
    fun_prop (disch := first | exact hv1 | positivity)
  have h2 : ContinuousAt
      (fun t : ℝ ↦ t * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 * (t * Real.log t)) v :=
    h2a.mul Real.continuous_mul_log.continuousAt
  have h3a : ContinuousAt (fun t : ℝ ↦
      1 / 2 * (t ^ 2 * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) * Real.log (4 / 3)) v := by
    fun_prop (disch := first | exact hv1 | positivity)
  have h3b : ContinuousAt (fun t : ℝ ↦
      (-4 * Real.sqrt 3 * t + 4) / (16 * (t ^ 2 + 1)) +
        Real.log ((3 * t + Real.sqrt 3) ^ 2 / (t ^ 2 + 1)) / 16 +
        Real.sqrt 3 / 8 * Real.arctan t) v := by
    fun_prop (disch := first | exact hv1 | exact h3v | positivity)
  have h3c : ContinuousAt (fun t : ℝ ↦ Real.pi / 6 * (2 * t ^ 3 / (t ^ 2 + 1) ^ 2)) v := by
    fun_prop (disch := first | exact hv1 | positivity)
  exact ((((h1.add h2).add h3a).add h3b).add h3c).continuousWithinAt

private lemma hasDerivAt_G1 (v : ℝ) :
    HasDerivAt G1 (2 * v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3) v := by
  have ha : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * v) v := by
    simpa using hasDerivAt_pow 2 v
  have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).sub_const 1
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (t ^ 2 - 1))
      ((2 * v) * (v ^ 2 - 1) + v ^ 2 * (2 * v)) v := ha.mul hb
  have hc : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).add_const 1
  have hden : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) ^ 2) (2 * (v ^ 2 + 1) ^ 1 * (2 * v)) v :=
    hc.pow 2
  refine (hnum.div hden (by positivity)).congr_deriv ?_
  have hv0 : v ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hv0]; ring

private lemma hasDerivAt_Irem1 {v : ℝ} (hv : 0 < v) :
    HasDerivAt Irem1
      (G1 v * (1 / (aLim + v) - 1 / v) +
        2 * aLim * v * (v ^ 2 - 1) / ((v ^ 2 + 1) ^ 2 * (aLim + v))) v := by
  have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
  have hva : aLim + v ≠ 0 := by linarith [aLim_pos]
  have h3v : 0 < 3 * v + Real.sqrt 3 := by positivity
  have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have dq1 : HasDerivAt (fun t : ℝ ↦ (-4 * Real.sqrt 3 * t + 4) / (16 * (t ^ 2 + 1)))
      ((-4 * Real.sqrt 3 * (16 * (v ^ 2 + 1)) - (-4 * Real.sqrt 3 * v + 4) * (16 * (2 * v))) /
        (16 * (v ^ 2 + 1)) ^ 2) v := by
    have hn : HasDerivAt (fun t : ℝ ↦ -4 * Real.sqrt 3 * t + 4) (-4 * Real.sqrt 3) v := by
      simpa using ((hasDerivAt_id v).const_mul (-4 * Real.sqrt 3)).add_const 4
    have hd : HasDerivAt (fun t : ℝ ↦ 16 * (t ^ 2 + 1)) (16 * (2 * v)) v := by
      simpa using ((hasDerivAt_pow 2 v).add_const 1).const_mul 16
    exact hn.div hd (by positivity)
  have dLog : HasDerivAt
      (fun t : ℝ ↦ Real.log ((3 * t + Real.sqrt 3) ^ 2 / (t ^ 2 + 1)) / 16)
      (((2 * (3 * v + Real.sqrt 3) * 3 * (v ^ 2 + 1) -
          (3 * v + Real.sqrt 3) ^ 2 * (2 * v)) / (v ^ 2 + 1) ^ 2 /
        ((3 * v + Real.sqrt 3) ^ 2 / (v ^ 2 + 1))) / 16) v := by
    have hl : HasDerivAt (fun t : ℝ ↦ 3 * t + Real.sqrt 3) 3 v := by
      simpa using ((hasDerivAt_id v).const_mul 3).add_const (Real.sqrt 3)
    have hn : HasDerivAt (fun t : ℝ ↦ (3 * t + Real.sqrt 3) ^ 2)
        (2 * (3 * v + Real.sqrt 3) ^ 1 * 3) v := hl.pow 2
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).add_const 1
    have hq_ne : (3 * v + Real.sqrt 3) ^ 2 / (v ^ 2 + 1) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 h3v.ne') hv1
    simpa [pow_one] using ((hn.div hd hv1).log hq_ne).div_const 16
  have dAtan : HasDerivAt (fun t : ℝ ↦ Real.sqrt 3 / 8 * Real.arctan t)
      (Real.sqrt 3 / 8 * (1 / (1 + v ^ 2))) v :=
    (Real.hasDerivAt_arctan v).const_mul _
  refine ((dq1.add dLog).add dAtan).congr_deriv ?_
  dsimp [G1, aLim]
  rw [show 1 / Real.sqrt 3 + v = (1 + Real.sqrt 3 * v) / Real.sqrt 3 by field_simp [h3_ne]]
  have h1v3 : 1 + Real.sqrt 3 * v ≠ 0 := by positivity
  have h3v3 : 3 * v + Real.sqrt 3 = Real.sqrt 3 * (1 + Real.sqrt 3 * v) := by
    calc 3 * v + Real.sqrt 3 = Real.sqrt 3 ^ 2 * v + Real.sqrt 3 := by rw [hsq3]
      _ = Real.sqrt 3 * (1 + Real.sqrt 3 * v) := by ring
  rw [h3v3]
  field_simp [hv.ne', hv1, h3_ne, h1v3]
  ring_nf
  rw [show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ, hsq3], hsq3]
  ring

private lemma hasDerivAt_T1 {v : ℝ} (hv0 : 0 < v) : HasDerivAt T1 (F1 v) v := by
  have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
  have hva : 0 < aLim + v := by linarith [aLim_pos]
  have dG := hasDerivAt_G1 v
  have dloga : HasDerivAt (fun t : ℝ ↦ Real.log (aLim + t)) (1 / (aLim + v)) v := by
    simpa [one_div] using ((hasDerivAt_id v).const_add aLim).log hva.ne'
  have dlogv : HasDerivAt Real.log v⁻¹ v := Real.hasDerivAt_log hv0.ne'
  have dP1 : HasDerivAt
      (fun t : ℝ ↦ -G1 t * Real.log (aLim + t) +
        t * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 * (t * Real.log t))
      ((- (2 * v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3) * Real.log (aLim + v) +
          -G1 v * (1 / (aLim + v))) +
        ((2 * v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3) * Real.log v + G1 v * v⁻¹)) v :=
    ((dG.neg.mul dloga).add (dG.mul dlogv)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp [G1]; ring)
  have dP2 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * G1 t * Real.log (4 / 3))
      ((1 / 2 * (2 * v * (3 * v ^ 2 - 1) / (v ^ 2 + 1) ^ 3)) * Real.log (4 / 3)) v :=
    (dG.const_mul (1 / 2)).mul_const _
  have dRem := hasDerivAt_Irem1 hv0
  have dRat : HasDerivAt (fun t : ℝ ↦ Real.pi / 6 * (2 * t ^ 3 / (t ^ 2 + 1) ^ 2))
      (Real.pi / 6 * (2 * v * (3 * v - v ^ 3) / (v ^ 2 + 1) ^ 3)) v := by
    have hn : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (2 * (3 * v ^ 2)) v :=
      (hasDerivAt_pow 3 v).const_mul 2
    have hc : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).add_const 1
    have hd : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) ^ 2) (2 * (v ^ 2 + 1) ^ 1 * (2 * v)) v :=
      hc.pow 2
    refine ((hn.div hd (by positivity)).const_mul (Real.pi / 6)).congr_deriv ?_
    field_simp [hv1]; ring
  refine (((dP1.add dP2).add dRem).add dRat).congr_deriv ?_
  dsimp [F1, G1]
  field_simp [hv0.ne', hv1, hva.ne']; ring

/-- Exact closed-form double integral for Regime 1 (`lem:2ndregime`, `subsec:integral_v1`). -/
theorem integral_sixMultH1 :
    (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y) =
      -1 / 4 + Real.pi * Real.sqrt 3 / 24 + Real.log 3 / 8 := by
  rw [integral_arctan_comp]
  have hcongr : (∫ v in (0 : ℝ)..aLim,
        (∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x (Real.arctan v)) / (1 + v ^ 2)) =
      ∫ v in (0 : ℝ)..aLim, F1 v := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv ↦ ?_)
    rw [uIoc_of_le aLim_pos.le] at hv
    exact inner_integral_sixMultH1 hv.1
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le aLim_pos.le continuousOn_T1
    (fun v hv ↦ hasDerivAt_T1 hv.1) (continuousOn_F1.intervalIntegrable_of_Icc aLim_pos.le)]
  have h3_pos : 0 < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hG1a : G1 aLim = -1 / 8 := by
    rw [G1, aLim_sq]; norm_num
  have hcoef_a : aLim * (aLim ^ 2 - 1) / (aLim ^ 2 + 1) ^ 2 * (aLim * Real.log aLim) =
      -(1 / 8) * Real.log aLim := by
    have h1 : aLim * (aLim ^ 2 - 1) / (aLim ^ 2 + 1) ^ 2 * aLim = G1 aLim := by rw [G1]; ring
    rw [← mul_assoc, h1, hG1a]; ring
  have hG10 : G1 0 = 0 := by simp [G1]
  have ha_2 : aLim + aLim = 2 * aLim := by ring
  have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog9 : Real.log ((3 * aLim + Real.sqrt 3) ^ 2 / (aLim ^ 2 + 1)) = 2 * Real.log 3 := by
    have hnum : 3 * aLim + Real.sqrt 3 = 2 * Real.sqrt 3 := by
      rw [aLim]; field_simp [h3_pos.ne']; rw [hsq3]; ring
    have h9 : (2 * Real.sqrt 3) ^ 2 / (1 / 3 + 1) = (3 : ℝ) ^ 2 := by
      rw [mul_pow, hsq3]; norm_num
    rw [hnum, aLim_sq, h9, Real.log_pow]; push_cast; ring
  have hlog3 : Real.log ((3 * (0 : ℝ) + Real.sqrt 3) ^ 2 / ((0 : ℝ) ^ 2 + 1)) = Real.log 3 := by
    simp [hsq3]
  have hIrem1a : Irem1 aLim = Real.log 3 / 8 + Real.pi * Real.sqrt 3 / 48 := by
    rw [Irem1, hlog9, arctan_aLim, aLim_sq]
    have h3a : -4 * Real.sqrt 3 * aLim + 4 = 0 := by
      rw [aLim]; field_simp [h3_pos.ne']; ring
    rw [h3a]; ring
  have hIrem10 : Irem1 0 = 1 / 4 + Real.log 3 / 16 := by
    rw [Irem1, hlog3, Real.arctan_zero]; ring
  have hrat_a : 2 * aLim ^ 3 / (aLim ^ 2 + 1) ^ 2 = Real.sqrt 3 / 8 := by
    rw [show aLim ^ 3 = aLim * aLim ^ 2 by ring, aLim_sq, aLim]
    field_simp [h3_pos.ne']; rw [hsq3]; ring
  have hlog2a : Real.log (2 * aLim) = Real.log 2 + Real.log aLim :=
    Real.log_mul (by norm_num) aLim_pos.ne'
  rw [T1, T1, hcoef_a, hG1a, hG10, ha_2, hIrem1a, hIrem10, hrat_a, hlog2a, h43]
  simp [zero_pow (by norm_num : 3 ≠ 0)]
  ring

/-! ### 5. Regime 2 Double Integral (`lem:3rdregime`) -/

private noncomputable def p0 (v : ℝ) : ℝ :=
  (3 * v ^ 2 - 1) * (Real.sqrt 3 * v - 1) / (v ^ 2 + 1) ^ 2

private noncomputable def p1 (v : ℝ) : ℝ :=
  v * (v ^ 2 - 3) * (Real.sqrt 3 * v - 1) / (v ^ 2 + 1) ^ 2

private noncomputable def q2 (v : ℝ) : ℝ :=
  -(4 * Real.sqrt 3 * v * (v ^ 2 - 1) + v ^ 4 - 6 * v ^ 2 + 1) / (v ^ 2 + 1)

private noncomputable def U2 (v u : ℝ) : ℝ :=
  (p0 v * Real.arctan u + p1 v / 2 * Real.log (1 + u ^ 2) -
    p1 v * Real.log ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)) -
    q2 v / ((Real.sqrt 3 - v) * ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)))) / (v ^ 2 + 1)

private noncomputable def F2 (v : ℝ) : ℝ :=
  q2 v / (2 * (Real.sqrt 3 * v + 1) * (Real.sqrt 3 + v) * (v ^ 2 + 1)) +
    Real.pi / 6 * (p0 v / (v ^ 2 + 1)) +
    p1 v / (v ^ 2 + 1) *
      (1 / 2 * Real.log (4 / 3) -
        Real.log (2 * (Real.sqrt 3 + v) / (Real.sqrt 3 * (Real.sqrt 3 * v + 1))))

private lemma sqrt3_sub_pos {v : ℝ} (hv1 : v ≤ aLim) : 0 < Real.sqrt 3 - v := by
  have h1 : aLim < Real.sqrt 3 := by
    rw [aLim, div_lt_iff₀ (by positivity), ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

private lemma hasDerivAt_U2 {v u : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ aLim) (hu0 : 0 ≤ u) :
    HasDerivAt (U2 v)
      ((-2 * (2 * u ^ 2 * v ^ 2 - Real.sqrt 3 * u ^ 2 * v - u ^ 2 - Real.sqrt 3 * u * v ^ 2 +
          4 * u * v - Real.sqrt 3 * u - v ^ 2 - Real.sqrt 3 * v) /
          ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)) ^ 2) /
          ((1 + u ^ 2) * (v ^ 2 + 1))) u := by
  set A := Real.sqrt 3 - v
  set B := Real.sqrt 3 * v + 1
  have hA : 0 < A := sqrt3_sub_pos hv1
  have hB : 0 < B := by positivity
  have hS : 0 < A * u + B := by positivity
  have hA' : Real.sqrt 3 - v ≠ 0 := hA.ne'
  have hS' : (Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1) ≠ 0 := hS.ne'
  have hu2 : 0 < 1 + u ^ 2 := by positivity
  have hv2 : 0 < v ^ 2 + 1 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have d1 : HasDerivAt (fun t : ℝ ↦ p0 v * Real.arctan t) (p0 v * (1 / (1 + u ^ 2))) u :=
    (Real.hasDerivAt_arctan u).const_mul _
  have d2 : HasDerivAt (fun t : ℝ ↦ p1 v / 2 * Real.log (1 + t ^ 2))
      (p1 v / 2 * (2 * u / (1 + u ^ 2))) u := by
    have hl : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2)) (2 * u / (1 + u ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
      simpa [div_eq_mul_inv, mul_comm] using h1.log hu2.ne'
    exact hl.const_mul _
  have d3 : HasDerivAt (fun t : ℝ ↦ p1 v * Real.log (A * t + B))
      (p1 v * (A / (A * u + B))) u := by
    have hl : HasDerivAt (fun t : ℝ ↦ Real.log (A * t + B)) (A / (A * u + B)) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ A * t + B) A u := by
        simpa using ((hasDerivAt_id u).const_mul A).add_const B
      simpa [div_eq_mul_inv, mul_comm] using hlin.log hS.ne'
    exact hl.const_mul _
  have d4 : HasDerivAt (fun t : ℝ ↦ q2 v / (A * (A * t + B)))
      ((0 * (A * (A * u + B)) - q2 v * (A * A)) / (A * (A * u + B)) ^ 2) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ A * (A * t + B)) (A * A) u := by
      simpa using (((hasDerivAt_id u).const_mul A).add_const B).const_mul A
    exact (hasDerivAt_const u (q2 v)).div hlin (by positivity)
  have hnum := ((d1.add d2).sub d3).sub d4
  refine (hnum.div_const (v ^ 2 + 1)).congr_deriv ?_
  rw [show (Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1) = A * u + B from rfl]
  field_simp [hA.ne', hS.ne', hu2.ne', hv2.ne']
  dsimp [p0, p1, q2, A, B]
  field_simp [hv2.ne']
  ring_nf
  rw [show Real.sqrt 3 ^ 4 = 9 by linear_combination (Real.sqrt 3 ^ 2 + 3) * hsq3,
    show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ, hsq3], hsq3]
  ring

private lemma U2_sub_eq_F2 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ aLim) :
    U2 v aLim - U2 v 0 = F2 v := by
  set A := Real.sqrt 3 - v
  set B := Real.sqrt 3 * v + 1
  have hA : 0 < A := sqrt3_sub_pos hv1
  have hB : 0 < B := by positivity
  have hA' : Real.sqrt 3 - v ≠ 0 := hA.ne'
  have hB' : Real.sqrt 3 * v + 1 ≠ 0 := hB.ne'
  have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv3 : 0 < Real.sqrt 3 + v := by positivity
  have hSa : A * aLim + B = 2 * (Real.sqrt 3 + v) / Real.sqrt 3 := by
    dsimp [A, B, aLim]
    field_simp [h3_ne]
    ring_nf
    rw [hsq3]
    ring
  have hSa_pos : 0 < A * aLim + B := by rw [hSa]; positivity
  have h1a : 1 + aLim ^ 2 = 4 / 3 := by rw [aLim_sq]; norm_num
  have hlog : Real.log (A * aLim + B) - Real.log B =
      Real.log (2 * (Real.sqrt 3 + v) / (Real.sqrt 3 * (Real.sqrt 3 * v + 1))) := by
    rw [← Real.log_div hSa_pos.ne' hB.ne', hSa, div_div]
  have hv2 : v ^ 2 + 1 ≠ 0 := by positivity
  have hrat : -q2 v / (A * (A * aLim + B)) - (-q2 v / (A * B)) =
      q2 v / (2 * (Real.sqrt 3 * v + 1) * (Real.sqrt 3 + v)) := by
    rw [hSa]
    dsimp [A, B]
    field_simp [h3_ne, hA', hB', hv3.ne']
    ring_nf
    rw [hsq3]
    ring
  have hU2_a : U2 v aLim = (p0 v * (Real.pi / 6) + p1 v / 2 * Real.log (4 / 3) -
      p1 v * Real.log (A * aLim + B) - q2 v / (A * (A * aLim + B))) / (v ^ 2 + 1) := by
    rw [U2, arctan_aLim, h1a]
  have hU2_0 : U2 v 0 = (-p1 v * Real.log B - q2 v / (A * B)) / (v ^ 2 + 1) := by
    rw [U2, Real.arctan_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.log_one,
      show A * (0 : ℝ) + B = B by ring]
    ring
  rw [hU2_a, hU2_0, F2]
  calc ((p0 v * (Real.pi / 6) + p1 v / 2 * Real.log (4 / 3) - p1 v * Real.log (A * aLim + B) -
          q2 v / (A * (A * aLim + B))) / (v ^ 2 + 1) -
        (-p1 v * Real.log B - q2 v / (A * B)) / (v ^ 2 + 1))
      = ((q2 v / (A * B) - q2 v / (A * (A * aLim + B))) + Real.pi / 6 * p0 v +
          p1 v * (1 / 2 * Real.log (4 / 3) - (Real.log (A * aLim + B) - Real.log B))) /
          (v ^ 2 + 1) := by ring
    _ = _ := by
        rw [show q2 v / (A * B) - q2 v / (A * (A * aLim + B)) =
            -q2 v / (A * (A * aLim + B)) - (-q2 v / (A * B)) by ring, hrat, hlog]
        field_simp [hv2]

private lemma inner_integral_sixMultH2 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ aLim) :
    (∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH2 x (Real.arctan v)) / (1 + v ^ 2) = F2 v := by
  rw [integral_arctan_comp]
  have hA := sqrt3_sub_pos hv1
  have hcongr :
      (∫ u in (0 : ℝ)..aLim, sixMultH2 (Real.arctan u) (Real.arctan v) / (1 + u ^ 2)) =
      ∫ u in (0 : ℝ)..aLim,
        ((-2 * (2 * u ^ 2 * v ^ 2 - Real.sqrt 3 * u ^ 2 * v - u ^ 2 - Real.sqrt 3 * u * v ^ 2 +
            4 * u * v - Real.sqrt 3 * u - v ^ 2 - Real.sqrt 3 * v) /
            ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)) ^ 2) / ((1 + u ^ 2) * (v ^ 2 + 1))) *
          (v ^ 2 + 1) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le aLim_pos.le] at hu
    have hS : (Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1) ≠ 0 := by
      have : 0 < (Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1) := by nlinarith [hu.1]
      exact this.ne'
    rw [sixMultH2_arctan_eq hS]
    have hv1_ne : v ^ 2 + 1 ≠ 0 := by positivity
    have hu1_ne : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [hv1_ne, hu1_ne]
  rw [hcongr, intervalIntegral.integral_mul_const]
  have hderiv : ∀ u ∈ uIcc 0 aLim, HasDerivAt (U2 v)
      ((-2 * (2 * u ^ 2 * v ^ 2 - Real.sqrt 3 * u ^ 2 * v - u ^ 2 - Real.sqrt 3 * u * v ^ 2 +
          4 * u * v - Real.sqrt 3 * u - v ^ 2 - Real.sqrt 3 * v) /
          ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)) ^ 2) /
        ((1 + u ^ 2) * (v ^ 2 + 1))) u := by
    intro u hu
    rw [Set.uIcc_of_le aLim_pos.le] at hu
    exact hasDerivAt_U2 hv0 hv1 hu.1
  have hint : IntervalIntegrable (fun u ↦
      (-2 * (2 * u ^ 2 * v ^ 2 - Real.sqrt 3 * u ^ 2 * v - u ^ 2 - Real.sqrt 3 * u * v ^ 2 +
          4 * u * v - Real.sqrt 3 * u - v ^ 2 - Real.sqrt 3 * v) /
          ((Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1)) ^ 2) / ((1 + u ^ 2) * (v ^ 2 + 1)))
      volume 0 aLim := by
    refine ContinuousOn.intervalIntegrable_of_Icc aLim_pos.le fun u hu ↦ ?_
    have hS : (Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1) ≠ 0 := by
      have : 0 < (Real.sqrt 3 - v) * u + (Real.sqrt 3 * v + 1) := by nlinarith [hu.1]
      exact this.ne'
    have hden : (1 + u ^ 2) * (v ^ 2 + 1) ≠ 0 := by positivity
    exact (ContinuousAt.continuousWithinAt
      (by fun_prop (disch := first | exact pow_ne_zero 2 hS | exact hden)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, U2_sub_eq_F2 hv0 hv1]
  have hv2_ne : 1 + v ^ 2 ≠ 0 := by positivity
  field_simp [hv2_ne]; ring

private noncomputable def G2 (v : ℝ) : ℝ :=
  -(2 * Real.sqrt 3 * v ^ 3 - v ^ 2 + 1) / (2 * (v ^ 2 + 1) ^ 2)

private noncomputable def L2 (v : ℝ) : ℝ :=
  2 * (Real.sqrt 3 + v) / (Real.sqrt 3 * (Real.sqrt 3 * v + 1))

private noncomputable def Irem2 (v : ℝ) : ℝ :=
  (4 * Real.sqrt 3 * v - 4) / (16 * (v ^ 2 + 1)) +
    Real.log ((v + Real.sqrt 3) ^ 2 * (v ^ 2 + 1) / (3 * v + Real.sqrt 3) ^ 4) / 16 +
    Real.sqrt 3 / 8 * Real.arctan v

private noncomputable def T2 (v : ℝ) : ℝ :=
  -G2 v * Real.log (L2 v) + 1 / 2 * G2 v * Real.log (4 / 3) + Irem2 v -
    Real.pi / 6 * ((3 * Real.sqrt 3 * v ^ 2 - 2 * v + Real.sqrt 3) / (2 * (v ^ 2 + 1) ^ 2))

private lemma continuousOn_F2 : ContinuousOn F2 (Set.Icc 0 aLim) := by
  intro v ⟨hv0, _⟩
  have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
  have hL : 2 * (Real.sqrt 3 + v) / (Real.sqrt 3 * (Real.sqrt 3 * v + 1)) ≠ 0 := by positivity
  have hd : 2 * (Real.sqrt 3 * v + 1) * (Real.sqrt 3 + v) * (v ^ 2 + 1) ≠ 0 := by positivity
  unfold F2 p0 p1 q2
  exact (ContinuousAt.continuousWithinAt
    (by fun_prop (disch := first | exact hv1 | exact hL | exact hd | positivity)))

private lemma continuousOn_T2 : ContinuousOn T2 (Set.Icc 0 aLim) := by
  intro v ⟨hv0, _⟩
  have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
  have hL : L2 v ≠ 0 := by rw [L2]; positivity
  have h3v : (v + Real.sqrt 3) ^ 2 * (v ^ 2 + 1) / (3 * v + Real.sqrt 3) ^ 4 ≠ 0 := by
    have : 0 < 3 * v + Real.sqrt 3 := by positivity
    positivity
  unfold T2 G2 L2 Irem2
  exact (ContinuousAt.continuousWithinAt
    (by fun_prop (disch := first | exact hv1 | exact hL | exact h3v | positivity)))

private lemma hasDerivAt_G2 (v : ℝ) : HasDerivAt G2 (p1 v / (v ^ 2 + 1)) v := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt 3 * t ^ 3 - t ^ 2 + 1)
      (2 * Real.sqrt 3 * (3 * v ^ 2) - 2 * v) v := by
    have d1 := ((hasDerivAt_pow 3 v).const_mul (2 * Real.sqrt 3)).sub (hasDerivAt_pow 2 v)
    simpa using d1.add_const 1
  have hn : HasDerivAt (fun t : ℝ ↦ -(2 * Real.sqrt 3 * t ^ 3 - t ^ 2 + 1))
      (-(2 * Real.sqrt 3 * (3 * v ^ 2) - 2 * v)) v := hd0.neg
  have hc : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).add_const 1
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * (t ^ 2 + 1) ^ 2)
      (2 * (2 * (v ^ 2 + 1) ^ 1 * (2 * v))) v := (hc.pow 2).const_mul 2
  refine (hn.div hd (by positivity)).congr_deriv ?_
  have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
  dsimp [p1]; field_simp [hv1]; ring

private lemma hasDerivAt_Rat2_pi (v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(Real.pi / 6 *
        ((3 * Real.sqrt 3 * t ^ 2 - 2 * t + Real.sqrt 3) / (2 * (t ^ 2 + 1) ^ 2))))
      (Real.pi / 6 * (p0 v / (v ^ 2 + 1))) v := by
  have hn : HasDerivAt (fun t : ℝ ↦ 3 * Real.sqrt 3 * t ^ 2 - 2 * t + Real.sqrt 3)
      (3 * Real.sqrt 3 * (2 * v) - 2) v := by
    have d1 := ((hasDerivAt_pow 2 v).const_mul (3 * Real.sqrt 3)).sub
      ((hasDerivAt_id v).const_mul 2)
    simpa using d1.add_const (Real.sqrt 3)
  have hc : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).add_const 1
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * (t ^ 2 + 1) ^ 2)
      (2 * (2 * (v ^ 2 + 1) ^ 1 * (2 * v))) v := (hc.pow 2).const_mul 2
  refine ((hn.div hd (by positivity)).const_mul (Real.pi / 6)).neg.congr_deriv ?_
  have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
  dsimp [p0]; field_simp [hv1]; ring

private lemma hasDerivAt_log_L2 {v : ℝ} (hv0 : 0 ≤ v) :
    HasDerivAt (fun t : ℝ ↦ Real.log (L2 t))
      (-2 / ((Real.sqrt 3 + v) * (Real.sqrt 3 * v + 1))) v := by
  have hn : HasDerivAt (fun t : ℝ ↦ 2 * (Real.sqrt 3 + t)) 2 v := by
    simpa using ((hasDerivAt_id v).const_add (Real.sqrt 3)).const_mul 2
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sqrt 3 * (Real.sqrt 3 * t + 1))
      (Real.sqrt 3 * Real.sqrt 3) v := by
    simpa using (((hasDerivAt_id v).const_mul (Real.sqrt 3)).add_const 1).const_mul (Real.sqrt 3)
  have hL : 0 < L2 v := by rw [L2]; positivity
  refine ((hn.div hd (by positivity)).log hL.ne').congr_deriv ?_
  rw [Pi.div_apply]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3, show Real.sqrt 3 + v ≠ 0 by positivity,
    show Real.sqrt 3 * v + 1 ≠ 0 by positivity]
  ring_nf; rw [hsq3]; ring

private lemma hasDerivAt_Irem2 {v : ℝ} (hv0 : 0 ≤ v) :
    HasDerivAt Irem2
      (G2 v * (-2 / ((Real.sqrt 3 + v) * (Real.sqrt 3 * v + 1))) +
        q2 v / (2 * (Real.sqrt 3 * v + 1) * (Real.sqrt 3 + v) * (v ^ 2 + 1))) v := by
  have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
  have h3v : 0 < 3 * v + Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have dq : HasDerivAt (fun t : ℝ ↦ (4 * Real.sqrt 3 * t - 4) / (16 * (t ^ 2 + 1)))
      ((4 * Real.sqrt 3 * (16 * (v ^ 2 + 1)) - (4 * Real.sqrt 3 * v - 4) * (16 * (2 * v))) /
        (16 * (v ^ 2 + 1)) ^ 2) v := by
    have hn : HasDerivAt (fun t : ℝ ↦ 4 * Real.sqrt 3 * t - 4) (4 * Real.sqrt 3) v := by
      simpa using ((hasDerivAt_id v).const_mul (4 * Real.sqrt 3)).sub_const 4
    have hd : HasDerivAt (fun t : ℝ ↦ 16 * (t ^ 2 + 1)) (16 * (2 * v)) v := by
      simpa using ((hasDerivAt_pow 2 v).add_const 1).const_mul 16
    exact hn.div hd (by positivity)
  have dLog : HasDerivAt
      (fun t : ℝ ↦ Real.log ((t + Real.sqrt 3) ^ 2 * (t ^ 2 + 1) / (3 * t + Real.sqrt 3) ^ 4) / 16)
      ((((2 * (v + Real.sqrt 3) * (v ^ 2 + 1) + (v + Real.sqrt 3) ^ 2 * (2 * v)) *
            (3 * v + Real.sqrt 3) ^ 4 -
          (v + Real.sqrt 3) ^ 2 * (v ^ 2 + 1) * (4 * (3 * v + Real.sqrt 3) ^ 3 * 3)) /
          ((3 * v + Real.sqrt 3) ^ 4) ^ 2 /
        ((v + Real.sqrt 3) ^ 2 * (v ^ 2 + 1) / (3 * v + Real.sqrt 3) ^ 4)) / 16) v := by
    have d1 : HasDerivAt (fun t : ℝ ↦ (t + Real.sqrt 3) ^ 2) (2 * (v + Real.sqrt 3) ^ 1 * 1) v :=
      ((hasDerivAt_id v).add_const (Real.sqrt 3)).pow 2
    have d2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).add_const 1
    have dnum := (d1.mul d2)
    have dden : HasDerivAt (fun t : ℝ ↦ (3 * t + Real.sqrt 3) ^ 4)
        (4 * (3 * v + Real.sqrt 3) ^ 3 * 3) v := by
      have dl : HasDerivAt (fun t : ℝ ↦ 3 * t + Real.sqrt 3) 3 v := by
        simpa using ((hasDerivAt_id v).const_mul 3).add_const (Real.sqrt 3)
      exact dl.pow 4
    have harg_ne : (v + Real.sqrt 3) ^ 2 * (v ^ 2 + 1) / (3 * v + Real.sqrt 3) ^ 4 ≠ 0 := by
      have h1 : 0 < v + Real.sqrt 3 := by positivity
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1.ne') hv1) (pow_ne_zero 4 h3v.ne')
    simpa [pow_one, mul_one] using
      ((dnum.div dden (pow_ne_zero 4 h3v.ne')).log harg_ne).div_const 16
  have dAtan : HasDerivAt (fun t : ℝ ↦ Real.sqrt 3 / 8 * Real.arctan t)
      (Real.sqrt 3 / 8 * (1 / (1 + v ^ 2))) v :=
    (Real.hasDerivAt_arctan v).const_mul _
  refine ((dq.add dLog).add dAtan).congr_deriv ?_
  dsimp [G2, q2]
  have h1 : Real.sqrt 3 + v ≠ 0 := by positivity
  have h2 : Real.sqrt 3 * v + 1 ≠ 0 := by positivity
  have h3v3 : 3 * v + Real.sqrt 3 = Real.sqrt 3 * (Real.sqrt 3 * v + 1) := by
    calc 3 * v + Real.sqrt 3 = Real.sqrt 3 ^ 2 * v + Real.sqrt 3 := by rw [hsq3]
      _ = Real.sqrt 3 * (Real.sqrt 3 * v + 1) := by ring
  rw [h3v3]
  field_simp [hv1, h1, h2, h3]
  ring_nf
  rw [show Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 by
      rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_add, pow_mul, hsq3, pow_one]; norm_num,
    show Real.sqrt 3 ^ 4 = 9 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3]; norm_num,
    show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ, hsq3],
    hsq3]
  ring

private lemma hasDerivAt_T2 {v : ℝ} (hv0 : 0 ≤ v) : HasDerivAt T2 (F2 v) v := by
  have dG := hasDerivAt_G2 v
  have dL := hasDerivAt_log_L2 hv0
  have dP1 := dG.neg.mul dL
  have dP2 := (dG.const_mul (1 / 2)).mul_const (Real.log (4 / 3))
  have dRem := hasDerivAt_Irem2 hv0
  have dRat := hasDerivAt_Rat2_pi v
  refine ((((dP1.add dP2).add dRem).add dRat).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp [T2]; ring
  · dsimp [F2, L2]; ring

/-- Exact closed-form double integral for Regime 2 (`lem:3rdregime`, `subsec:integral_v2`). -/
theorem integral_sixMultH2 :
    (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH2 x y) =
      1 / 4 + Real.log 2 / 2 + Real.pi * Real.sqrt 3 / 24 - 5 * Real.log 3 / 8 := by
  rw [integral_arctan_comp]
  have hcongr : (∫ v in (0 : ℝ)..aLim,
        (∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH2 x (Real.arctan v)) / (1 + v ^ 2)) =
      ∫ v in (0 : ℝ)..aLim, F2 v := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv ↦ ?_)
    rw [uIoc_of_le aLim_pos.le] at hv
    exact inner_integral_sixMultH2 hv.1.le hv.2
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le aLim_pos.le continuousOn_T2
    (fun v hv ↦ hasDerivAt_T2 hv.1.le) (continuousOn_F2.intervalIntegrable_of_Icc aLim_pos.le)]
  have h3_pos : 0 < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hG2a : G2 aLim = -3 / 8 := by
    rw [G2, show aLim ^ 3 = aLim * aLim ^ 2 by ring, aLim_sq, aLim]
    field_simp [h3_pos.ne']; norm_num
  have hG20 : G2 0 = -1 / 2 := by simp [G2]
  have hL2a : L2 aLim = 4 / 3 := by
    rw [L2, aLim]; field_simp [h3_pos.ne']; rw [hsq3]; ring
  have hL20 : L2 0 = 2 := by
    rw [L2]; field_simp [h3_pos.ne']; ring
  have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog_a :
      Real.log ((aLim + Real.sqrt 3) ^ 2 * (aLim ^ 2 + 1) / (3 * aLim + Real.sqrt 3) ^ 4) =
        2 * Real.log 2 - 4 * Real.log 3 := by
    have hnum : aLim + Real.sqrt 3 = 4 / Real.sqrt 3 := by
      rw [aLim]; field_simp [h3_pos.ne']; rw [hsq3]; ring
    have hden : 3 * aLim + Real.sqrt 3 = 2 * Real.sqrt 3 := by
      rw [aLim]; field_simp [h3_pos.ne']; rw [hsq3]; ring
    have hval : (4 / Real.sqrt 3) ^ 2 * (1 / 3 + 1) / (2 * Real.sqrt 3) ^ 4 = 4 / 81 := by
      rw [div_pow, mul_pow,
        show Real.sqrt 3 ^ 4 = 9 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3]; norm_num,
        hsq3]
      norm_num
    rw [hnum, hden, aLim_sq, hval, Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, show (81 : ℝ) = 3 ^ 4 by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_0 :
      Real.log (((0 : ℝ) + Real.sqrt 3) ^ 2 * ((0 : ℝ) ^ 2 + 1) / (3 * 0 + Real.sqrt 3) ^ 4) =
        -Real.log 3 := by
    simp only [zero_add, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero]
    rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3,
      show (3 : ℝ) / 3 ^ 2 = 3⁻¹ by norm_num, Real.log_inv]
  have hIrem2a : Irem2 aLim = Real.log 2 / 8 - Real.log 3 / 4 + Real.pi * Real.sqrt 3 / 48 := by
    rw [Irem2, hlog_a, arctan_aLim]
    have h4a : 4 * Real.sqrt 3 * aLim - 4 = 0 := by rw [aLim]; field_simp [h3_pos.ne']; ring
    rw [h4a]; ring
  have hIrem20 : Irem2 0 = -1 / 4 - Real.log 3 / 16 := by
    rw [Irem2, hlog_0, Real.arctan_zero]; ring
  have hrat_a :
      (3 * Real.sqrt 3 * aLim ^ 2 - 2 * aLim + Real.sqrt 3) / (2 * (aLim ^ 2 + 1) ^ 2) =
        3 * Real.sqrt 3 / 8 := by
    rw [aLim_sq, aLim]; field_simp [h3_pos.ne']; rw [hsq3]; ring
  have hrat_0 :
      (3 * Real.sqrt 3 * (0 : ℝ) ^ 2 - 2 * 0 + Real.sqrt 3) / (2 * ((0 : ℝ) ^ 2 + 1) ^ 2) =
        Real.sqrt 3 / 2 := by norm_num
  rw [T2, T2, hG2a, hG20, hL2a, hL20, h43, hIrem2a, hIrem20, hrat_a, hrat_0]
  ring

/-! ### 6. Regime 3 Double Integral (`lem:4thregime`) -/

private lemma cos_sub_pos_of_mem {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) : 0 < Real.cos (x - y) := by
  have h := cos_sub_ge_sqrt_three_div_two hx0 hx1 hy0 hy1
  have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  linarith

private lemma inner_integral_sixMultH3 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) :
    (∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH3 x y) =
      Real.tan (Real.pi / 6 - y) + Real.tan y := by
  have hderiv : ∀ x ∈ uIcc 0 (Real.pi / 6),
      HasDerivAt (fun t : ℝ ↦ Real.tan (t - y)) (sixMultH3 x y) x := by
    intro x hx
    rw [Set.uIcc_of_le (by positivity [Real.pi_pos])] at hx
    have hc : Real.cos (x - y) ≠ 0 := (cos_sub_pos_of_mem hx.1 hx.2 hy0 hy1).ne'
    have htan := (Real.hasDerivAt_tan hc).comp x ((hasDerivAt_id x).sub_const y)
    refine (htan.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [sixMultH3_def, mul_one]
  have hint : IntervalIntegrable (fun x ↦ sixMultH3 x y) volume 0 (Real.pi / 6) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos]) fun x hx ↦ ?_
    exact (continuousOn_sixMultH3.comp (Continuous.continuousOn (Continuous.prodMk_left y))
      fun t ht ↦ ⟨ht, hy0, hy1⟩).continuousWithinAt (by simp [hx])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, zero_sub, Real.tan_neg]
  ring

/-- Exact closed-form double integral for Regime 3 (`lem:4thregime`, `subsec:integral_v3`). -/
theorem integral_sixMultH3 :
    (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH3 x y) =
      Real.log (4 / 3) := by
  have hcongr : (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH3 x y) =
      ∫ y in (0 : ℝ)..(Real.pi / 6), Real.tan (Real.pi / 6 - y) + Real.tan y := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le (by positivity [Real.pi_pos])] at hy
    exact inner_integral_sixMultH3 hy.1.le hy.2
  rw [hcongr]
  have hderiv : ∀ y ∈ uIcc 0 (Real.pi / 6),
      HasDerivAt (fun t : ℝ ↦ Real.log (Real.cos (Real.pi / 6 - t)) - Real.log (Real.cos t))
        (Real.tan (Real.pi / 6 - y) + Real.tan y) y := by
    intro y hy
    rw [Set.uIcc_of_le (by positivity [Real.pi_pos])] at hy
    have hc1 : 0 < Real.cos (Real.pi / 6 - y) := by
      rw [← Real.cos_neg, neg_sub]
      exact cos_sub_pos_of_mem hy.1 hy.2 (by positivity [Real.pi_pos]) (le_refl _)
    have hc2 : 0 < Real.cos y := by
      simpa using cos_sub_pos_of_mem hy.1 hy.2 (le_refl 0) (by positivity [Real.pi_pos])
    have d1 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi / 6 - t))
        (Real.sin (Real.pi / 6 - y)) y := by
      have hd := (Real.hasDerivAt_cos (Real.pi / 6 - y)).comp y
        ((hasDerivAt_const y (Real.pi / 6)).sub (hasDerivAt_id y))
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have dl1 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.cos (Real.pi / 6 - t)))
        (Real.tan (Real.pi / 6 - y)) y := by
      refine (d1.log hc1.ne').congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    have dl2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.cos t)) (-Real.tan y) y := by
      refine ((Real.hasDerivAt_cos y).log hc2.ne').congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, neg_div, div_eq_mul_inv]
    refine ((dl1.sub dl2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun y ↦ Real.tan (Real.pi / 6 - y) + Real.tan y)
      volume 0 (Real.pi / 6) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos]) fun y hy ↦ ?_
    have hc1' : 0 < Real.cos (Real.pi / 6 - y) := by
      rw [← Real.cos_neg, neg_sub]
      exact cos_sub_pos_of_mem hy.1 hy.2 (by positivity [Real.pi_pos]) (le_refl _)
    have hc2' : 0 < Real.cos y := by
      simpa using cos_sub_pos_of_mem hy.1 hy.2 (le_refl 0) (by positivity [Real.pi_pos])
    have hc1 : Real.cos (Real.pi / 6 - y) ≠ 0 := hc1'.ne'
    have hc2 : Real.cos y ≠ 0 := hc2'.ne'
    simp only [Real.tan_eq_sin_div_cos]
    exact ContinuousAt.continuousWithinAt (by
      have c1 :
          ContinuousAt (fun t ↦ Real.sin (Real.pi / 6 - t) / Real.cos (Real.pi / 6 - t)) y :=
        (Real.continuous_sin.comp (continuous_const.sub continuous_id)).continuousAt.div
          (Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousAt hc1
      have c2 : ContinuousAt (fun t ↦ Real.sin t / Real.cos t) y :=
        Real.continuous_sin.continuousAt.div Real.continuous_cos.continuousAt hc2
      exact c1.add c2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_self, sub_zero,
    Real.cos_zero, Real.log_one, zero_sub, sub_zero, Real.cos_pi_div_six,
    show Real.log (Real.sqrt 3 / 2) = Real.log (Real.sqrt 3) - Real.log 2 by
      exact Real.log_div (by positivity) (by norm_num),
    Real.log_sqrt (by norm_num),
    Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

end Papers.arxiv_2603_07088
