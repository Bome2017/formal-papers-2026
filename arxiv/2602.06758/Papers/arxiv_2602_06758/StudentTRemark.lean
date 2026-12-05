module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang,
   Mu-Xuan Li, "The infimum values of three probability functions for the Laplace distribution
   and the student's $t$ distribution", arXiv:2602.06758v1, https://arxiv.org/abs/2602.06758v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06758.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2602_06758.Laplace
import Papers.arxiv_2602_06758.StudentTKernel
import Papers.arxiv_2602_06758.StudentTTheorem
import TauCeti.Probability.Distributions.StudentT.Cdf

/-!
# Remark 1.4: Explicit Specializations of Theorem 1.3 for $y = 1, 2, 3$

Formalizes Remark 1.4 (`Hu-Hu-Huang-Li-2026-2-6.tex:204-269`) of `arXiv:2602.06758v1`:
- **`y = 1`** (`remark_1_4_one`): evaluates `studentTJ 3 1 = 1 / 2 + 1 / π` and
  `studentTJ 4 1 = 4 / (3 * √3)` via closed-form antiderivatives, proving
  `studentTT 1 = 2 * Φ(1) - 1` and `studentTH 1 = 2 - 2 * F_3(√3) = 1 / 2 - 1 / π`.
- **`y = 2`** (`remark_1_4_two`): proves exact parameter values `cOne 2 = 140`,
  `vOne 2 = vTwo 2 = vThree 2 = 100`, `4648 ≤ vZero 2 < 4649`, and hence reduces `studentTT 2`
  and `studentTH 2` to exact finite minima over `3 ≤ v ≤ 4651`.
- **`y = 3`** (`remark_1_4_three`): proves exact parameter values `cOne 3 = 1518.75`,
  `vOne 3 = 100`, `vTwo 3 = vThree 3 = 121.5`, `12372 ≤ vZero 3 < 12373`, and hence reduces
  `studentTT 3` and `studentTH 3` to exact finite minima over `3 ≤ v ≤ 12375`.

## Source correspondence

- Remark 1.4 (`Hu-Hu-Huang-Li-2026-2-6.tex:204-269`):
  - Part (i) (`208-215`): `studentTJ_three_one`, `studentTJ_four_one`, `remark_1_4_one`.
  - Part (ii) (`217-241`): `remark_1_4_two`.
  - Part (iii) (`243-267`): `remark_1_4_three`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace Papers.arxiv_2602_06758

private lemma cube_lt_rpow_of_lt {x q : ℝ} (hq : 0 ≤ q) (h : q ^ 3 < x) :
    q < x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := le_trans (pow_nonneg hq 3) h.le
  refine lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg hx0 _) ?_
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hx0,
    show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact h

private lemma rpow_lt_of_lt_cube {x q : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (h : x < q ^ 3) :
    x ^ ((1 : ℝ) / 3) < q := by
  refine lt_of_pow_lt_pow_left₀ 3 hq ?_
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hx,
    show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact h

/-- Closed-form value `studentTJ 3 1 = 1 / 2 + 1 / π` (`Hu-Hu-Huang-Li-2026-2-6.tex:212`). -/
theorem studentTJ_three_one : studentTJ 3 1 = 1 / 2 + 1 / Real.pi := by
  have hpdf : ∀ t : ℝ, studentTPDFReal 3 t = 6 * √3 / (Real.pi * (3 + t ^ 2) ^ 2) := by
    intro t
    rw [studentTPDFReal_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hG2 : Real.Gamma ((3 + 1 : ℝ) / 2) = 1 := by
      rw [show (3 + 1 : ℝ) / 2 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hG32 : Real.Gamma ((3 : ℝ) / 2) = √Real.pi / 2 := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hrpow : (1 + t ^ 2 / 3) ^ (-((3 + 1 : ℝ) / 2)) = 9 / (3 + t ^ 2) ^ 2 := by
      have hpos : 0 < 1 + t ^ 2 / 3 := by positivity
      rw [show -((3 + 1 : ℝ) / 2) = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg,
        show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
      have hne : 3 + t ^ 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [hG2, hG32, hrpow, Real.sqrt_mul (by norm_num)]
    have hs3 : √3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hden : 3 + t ^ 2 ≠ 0 := by positivity
    calc 1 / (√3 * √Real.pi * (√Real.pi / 2)) * (9 / (3 + t ^ 2) ^ 2)
        = 18 / (√3 * (√Real.pi ^ 2) * (3 + t ^ 2) ^ 2) := by
          field_simp [hs3, hspi, hden]
          ring
      _ = 18 / (√3 * Real.pi * (3 + t ^ 2) ^ 2) := by rw [hsqpi]
      _ = (6 * (√3 ^ 2)) / (√3 * Real.pi * (3 + t ^ 2) ^ 2) := by rw [hsq3]; ring
      _ = 6 * √3 / (Real.pi * (3 + t ^ 2) ^ 2) := by field_simp [hs3, hden, Real.pi_ne_zero]
  let F : ℝ → ℝ := fun t ↦ (1 / Real.pi) * (Real.arctan (t / √3) + √3 * t / (3 + t ^ 2))
  have hF : ∀ t ∈ uIcc (0 : ℝ) √3, HasDerivAt F (studentTPDFReal 3 t) t := by
    intro t _
    have hs3 : √3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hden : 3 + t ^ 2 ≠ 0 := by positivity
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / √3) (1 / √3) t :=
      ((hasDerivAt_id t).div_const √3).congr_deriv (by ring)
    have harctan : HasDerivAt (fun s : ℝ ↦ Real.arctan (s / √3))
        (1 / (1 + (t / √3) ^ 2) * (1 / √3)) t := by
      have h0 := (Real.hasDerivAt_arctan (t / √3)).comp t hdiv
      simpa only [Function.comp_def, one_div] using h0
    have hnum : HasDerivAt (fun s : ℝ ↦ √3 * s) √3 t :=
      ((hasDerivAt_id t).const_mul √3).congr_deriv (by ring)
    have hqden : HasDerivAt (fun s : ℝ ↦ 3 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_const t (3 : ℝ)).add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hrat := hnum.div hqden hden
    have hsum := (harctan.add hrat).const_mul (1 / Real.pi)
    rw [hpdf t]
    refine hsum.congr_deriv ?_
    have h12 : 1 + (t / √3) ^ 2 = (3 + t ^ 2) / 3 := by
      rw [div_pow, hsq3]
      ring
    rw [h12]
    have h2 : (3 + t ^ 2) / 3 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hs3, hden, h2]
    nlinarith [hsq3]
  have hint : ∫ t in (0 : ℝ)..√3, studentTPDFReal 3 t = 1 / 4 + 1 / (2 * Real.pi) := by
    have hc : Continuous (studentTPDFReal 3) := by
      have heq : studentTPDFReal 3 = fun t ↦ 6 * √3 / (Real.pi * (3 + t ^ 2) ^ 2) := funext hpdf
      rw [heq]
      exact Continuous.div continuous_const
        (continuous_const.mul ((continuous_const.add (continuous_pow 2)).pow 2))
        fun t ↦ by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 √3)]
    dsimp only [F]
    rw [zero_div, Real.arctan_zero, mul_zero, zero_div, add_zero, mul_zero, sub_zero,
      div_self (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.arctan_one,
      show √3 * √3 = 3 by rw [← sq, Real.sq_sqrt (by norm_num)],
      show 3 + (√3) ^ 2 = 6 by rw [Real.sq_sqrt (by norm_num)]; norm_num]
    field_simp [Real.pi_ne_zero]
    ring
  have hcdf := cdf_studentTMeasure_sub_half_eq_integral (by norm_num : (0 : ℝ) < 3)
    (Real.sqrt_nonneg 3)
  rw [hint] at hcdf
  rw [studentTJ_def, show (3 : ℝ) / (3 - 2) = 3 by norm_num, one_mul]
  field_simp [Real.pi_ne_zero] at hcdf ⊢
  linarith

/-- Closed-form value `studentTJ 4 1 = 4 / (3 * √3)` (`Hu-Hu-Huang-Li-2026-2-6.tex:212`). -/
theorem studentTJ_four_one : studentTJ 4 1 = 4 / (3 * √3) := by
  have hpdf : ∀ t : ℝ, studentTPDFReal 4 t = 12 / (4 + t ^ 2) ^ (5 / 2 : ℝ) := by
    intro t
    rw [studentTPDFReal_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hG2 : Real.Gamma ((4 : ℝ) / 2) = 1 := by
      rw [show (4 : ℝ) / 2 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hG52 : Real.Gamma ((4 + 1 : ℝ) / 2) = 3 / 4 * √Real.pi := by
      rw [show (4 + 1 : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hsq4 : √(4 * Real.pi) = 2 * √Real.pi := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrpow : (1 + t ^ 2 / 4) ^ (-((4 + 1 : ℝ) / 2)) = 32 / (4 + t ^ 2) ^ (5 / 2 : ℝ) := by
      have hpos : 0 < 1 + t ^ 2 / 4 := by positivity
      have heq : 1 + t ^ 2 / 4 = (4 + t ^ 2) / 4 := by ring
      rw [show -((4 + 1 : ℝ) / 2) = -(5 / 2 : ℝ) by norm_num, heq,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
        Real.div_rpow (by positivity) (by positivity)]
      have h4 : (4 : ℝ) ^ (5 / 2 : ℝ) = 32 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
          ← Real.rpow_mul (by norm_num), show (2 : ℕ) * (5 / 2 : ℝ) = (5 : ℕ) by norm_num,
          Real.rpow_natCast]
        norm_num
      rw [h4]
    have hspi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [hG2, hG52, hsq4, hrpow]
    field_simp [hspi]
    ring
  let F : ℝ → ℝ := fun t ↦ (3 * t + t ^ 3 / 2) * (4 + t ^ 2) ^ (-(3 / 2 : ℝ))
  have hF : ∀ t ∈ uIcc (0 : ℝ) √2, HasDerivAt F (studentTPDFReal 4 t) t := by
    intro t _
    have hpos : 0 < 4 + t ^ 2 := by positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s + s ^ 3 / 2) (3 + 3 / 2 * t ^ 2) t := by
      have ha := (hasDerivAt_id t).const_mul 3
      have hb := (hasDerivAt_pow 3 t).div_const 2
      exact (ha.add hb).congr_deriv (by ring)
    have hbase : HasDerivAt (fun s : ℝ ↦ 4 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_const t (4 : ℝ)).add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (4 + s ^ 2) ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * (4 + t ^ 2) ^ (-(5 / 2 : ℝ)) * (2 * t)) t := by
      have h := hbase.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hpos.ne')
      exact h.congr_deriv (by rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)
    have hprod := h1.mul h2
    rw [hpdf t]
    refine hprod.congr_deriv ?_
    have hsplit : (4 + t ^ 2) ^ (-(3 / 2 : ℝ)) = (4 + t ^ 2) * (4 + t ^ 2) ^ (-(5 / 2 : ℝ)) := by
      rw [show -(3 / 2 : ℝ) = 1 + (-(5 / 2 : ℝ)) by norm_num, Real.rpow_add hpos, Real.rpow_one]
    have hneg : (4 + t ^ 2) ^ (-(5 / 2 : ℝ)) = 1 / (4 + t ^ 2) ^ (5 / 2 : ℝ) := by
      rw [Real.rpow_neg hpos.le, one_div]
    rw [hsplit, hneg]
    ring
  have hint : ∫ t in (0 : ℝ)..√2, studentTPDFReal 4 t = 2 / (3 * √3) := by
    have hc : Continuous (studentTPDFReal 4) := by
      have heq : studentTPDFReal 4 = fun t ↦ 12 / (4 + t ^ 2) ^ (5 / 2 : ℝ) := funext hpdf
      rw [heq]
      exact Continuous.div continuous_const
        ((continuous_const.add (continuous_pow 2)).rpow continuous_const fun t ↦
          Or.inl (by positivity : 0 < 4 + t ^ 2).ne')
        fun t ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 √2)]
    dsimp only [F]
    have h6 : (4 + (√2) ^ 2) = 6 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hr6 : (6 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (6 * √6) := by
      rw [Real.rpow_neg (by norm_num), one_div, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 6), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have h2 : (√2) ^ 3 = 2 * √2 := by
      rw [show (√2 : ℝ) ^ 3 = (√2) ^ 2 * √2 by ring, Real.sq_sqrt (by norm_num)]
    have h6sqrt : √6 = √2 * √3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [zero_pow (by norm_num), mul_zero, zero_div, add_zero, zero_mul, sub_zero, h6, hr6, h2,
      h6sqrt]
    have hs2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hs3 : √3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hs2, hs3]
    ring
  have hcdf := cdf_studentTMeasure_sub_half_eq_integral (by norm_num : (0 : ℝ) < 4)
    (Real.sqrt_nonneg 2)
  rw [hint] at hcdf
  rw [studentTJ_def, show (4 : ℝ) / (4 - 2) = 2 by norm_num, one_mul]
  linear_combination 2 * hcdf

/-- **Remark 1.4(i)** (`Hu-Hu-Huang-Li-2026-2-6.tex:208-215`):
exact values for `y = 1`. -/
theorem remark_1_4_one :
    studentTT 1 = 2 * cdf (gaussianReal 0 1) 1 - 1 ∧
      studentTJ 3 1 = 1 / 2 + 1 / Real.pi ∧
      studentTJ 4 1 = 4 / (3 * √3) ∧
      studentTH 1 = 2 - 2 * cdf (studentTMeasure (3 : ℝ)) √3 ∧
      studentTH 1 = 1 / 2 - 1 / Real.pi := by
  have hT := studentTT_of_Ioc one_pos le_rfl
  have hH := studentTH_of_Ioc one_pos le_rfl
  have h3 := studentTJ_three_one
  have h4 := studentTJ_four_one
  have hlt : studentTJ 4 1 < studentTJ 3 1 := by
    have hpi : 103 / 126 < 1 / 2 + 1 / Real.pi := by
      have h := Real.pi_lt_d2
      have hinv : 1 / (315 / 100 : ℝ) < 1 / Real.pi :=
        one_div_lt_one_div_of_lt Real.pi_pos (by linarith)
      linarith
    have h4_lt : 4 / (3 * √3) < 103 / 126 := by
      have hsq : (4 / (3 * √3)) ^ 2 < (103 / 126 : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    linarith
  have h3_eq : 2 - 2 * cdf (studentTMeasure (3 : ℝ)) (1 * √((3 : ℝ) / ((3 : ℝ) - 2))) =
      1 - studentTJ 3 1 := by
    rw [studentTJ_def]
    ring
  have h4_eq : 2 - 2 * cdf (studentTMeasure (4 : ℝ)) (1 * √((4 : ℝ) / ((4 : ℝ) - 2))) =
      1 - studentTJ 4 1 := by
    rw [studentTJ_def]
    ring
  have hmin : min (1 - studentTJ 3 1) (1 - studentTJ 4 1) = 1 - studentTJ 3 1 :=
    min_eq_left (by linarith)
  rw [h3_eq, h4_eq, hmin] at hH
  have hF3 : 1 - studentTJ 3 1 = 2 - 2 * cdf (studentTMeasure (3 : ℝ)) √3 := by
    rw [studentTJ_def, show (3 : ℝ) / (3 - 2) = 3 by norm_num, one_mul]
    ring
  exact ⟨hT, h3, h4, hH.trans hF3, by rw [hH, h3]; ring⟩

/-- **Remark 1.4(ii)** (`Hu-Hu-Huang-Li-2026-2-6.tex:217-241`):
exact constants and finite-minimum reduction over `3 ≤ v ≤ 4651` for `y = 2`. -/
theorem remark_1_4_two :
    cOne 2 = 140 ∧ vOne 2 = 100 ∧ vTwo 2 = 100 ∧ vThree 2 = 100 ∧
      4648 ≤ vZero 2 ∧ vZero 2 < 4649 ∧ Nat.floor (vZero 2) + 3 = 4651 ∧
      studentTT 2 =
        (Finset.Icc 3 4651).inf' (Finset.nonempty_Icc.mpr (by omega))
          (fun v : ℕ ↦ 2 * cdf (studentTMeasure (v : ℝ)) (2 * √((v : ℝ) / ((v : ℝ) - 2))) - 1) ∧
      studentTH 2 =
        min ((Finset.Icc 3 4651).inf' (Finset.nonempty_Icc.mpr (by omega))
              (fun v : ℕ ↦
                2 - 2 * cdf (studentTMeasure (v : ℝ)) (2 * √((v : ℝ) / ((v : ℝ) - 2)))))
            (2 - 2 * cdf (gaussianReal 0 1) 2) := by
  have hc1 : cOne 2 = 140 := by rw [cOne_def]; norm_num
  have hv1 : vOne 2 = 100 := by rw [vOne_def]; norm_num
  have hv2 : vTwo 2 = 100 := by
    rw [vTwo_def, hv1, hc1]
    have hs : √(2 * (140 : ℝ)) ≤ 100 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact max_eq_left (max_le (by norm_num) hs)
  have hv3 : vThree 2 = 100 := by
    rw [vThree_def, hv2]
    norm_num
  let a : ℝ := (140 : ℝ) ^ ((1 : ℝ) / 3)
  let b : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have ha_lo : 5192494 / 1000000 < a := by
    dsimp only [a]
    exact cube_lt_rpow_of_lt (by norm_num) (by norm_num)
  have ha_hi : a < 5192495 / 1000000 := by
    dsimp only [a]
    exact rpow_lt_of_lt_cube (by norm_num) (by norm_num) (by norm_num)
  have hb_lo : 1259921 / 1000000 < b := by
    dsimp only [b]
    exact cube_lt_rpow_of_lt (by norm_num) (by norm_num)
  have hb_hi : b < 1259922 / 1000000 := by
    dsimp only [b]
    exact rpow_lt_of_lt_cube (by norm_num) (by norm_num) (by norm_num)
  have hc2_eq : cTwo 2 = 315 + 200 + 3 / 2 * (a ^ 2 * (4 * b ^ 2) + a * (32 * b)) := by
    rw [cTwo_def, hc1]
    have ha1 : (140 : ℝ) ^ ((1 : ℝ) / 3) = a := rfl
    have h140 : (140 : ℝ) ^ ((2 : ℝ) / 3) = a ^ 2 := by
      dsimp only [a]
      rw [← Real.rpow_natCast ((140 : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h28 : (2 : ℝ) ^ ((8 : ℝ) / 3) = 4 * b ^ 2 := by
      dsimp only [b]
      rw [show (8 : ℝ) / 3 = 2 + 2 / 3 by norm_num, Real.rpow_add (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h216 : (2 : ℝ) ^ ((16 : ℝ) / 3) = 32 * b := by
      dsimp only [b]
      rw [show (16 : ℝ) / 3 = 5 + 1 / 3 by norm_num, Real.rpow_add (by norm_num)]
      norm_num
    rw [h140, ha1, h28, h216]
    norm_num
  have hc2_lo : 108581 / 100 ≤ cTwo 2 := by
    rw [hc2_eq]
    have ha2 : (5192494 / 1000000 : ℝ) ^ 2 ≤ a ^ 2 := by nlinarith
    have hb2 : (1259921 / 1000000 : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith
    have hprod1 : (5192494 / 1000000 : ℝ) ^ 2 * (4 * (1259921 / 1000000) ^ 2) ≤
        a ^ 2 * (4 * b ^ 2) := by
      nlinarith
    have hprod2 : (5192494 / 1000000 : ℝ) * (32 * (1259921 / 1000000)) ≤ a * (32 * b) := by
      nlinarith
    linarith
  have hc2_hi : cTwo 2 < 108583 / 100 := by
    rw [hc2_eq]
    have ha2 : a ^ 2 < (5192495 / 1000000 : ℝ) ^ 2 := by nlinarith
    have hb2 : b ^ 2 < (1259922 / 1000000 : ℝ) ^ 2 := by nlinarith
    have hprod1 : a ^ 2 * (4 * b ^ 2) <
        (5192495 / 1000000 : ℝ) ^ 2 * (4 * (1259922 / 1000000) ^ 2) := by
      nlinarith
    have hprod2 : a * (32 * b) < (5192495 / 1000000 : ℝ) * (32 * (1259922 / 1000000)) := by
      nlinarith
    linarith
  have hv0_eq : vZero 2 = 2 * cThree 2 + 1 := by
    rw [vZero_def, hv3]
    have h : 100 ≤ 2 * cThree 2 + 1 := by
      rw [cThree_def]
      linarith
    rw [show |(2 : ℝ) ^ 2 - 3| = 1 by norm_num, div_one, max_eq_right h]
  have hc3_lo : 4648 ≤ vZero 2 := by
    rw [hv0_eq, cThree_def]
    linarith
  have hc3_hi : vZero 2 < 4649 := by
    rw [hv0_eq, cThree_def]
    linarith
  have hfl : Nat.floor (vZero 2) = 4648 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨hc3_lo, by norm_num; exact hc3_hi⟩
  have hgt : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hT := studentTT_of_gt_sqrt_three hgt
  have hH := studentTH_of_gt_sqrt_three hgt
  simp only [hfl] at hT hH
  exact ⟨hc1, hv1, hv2, hv3, hc3_lo, hc3_hi, by rw [hfl], hT, hH⟩

/-- **Remark 1.4(iii)** (`Hu-Hu-Huang-Li-2026-2-6.tex:243-267`):
exact constants and finite-minimum reduction over `3 ≤ v ≤ 12375` for `y = 3`. -/
theorem remark_1_4_three :
    cOne 3 = 6075 / 4 ∧ vOne 3 = 100 ∧ vTwo 3 = 243 / 2 ∧ vThree 3 = 243 / 2 ∧
      12372 ≤ vZero 3 ∧ vZero 3 < 12373 ∧ Nat.floor (vZero 3) + 3 = 12375 ∧
      studentTT 3 =
        (Finset.Icc 3 12375).inf' (Finset.nonempty_Icc.mpr (by omega))
          (fun v : ℕ ↦ 2 * cdf (studentTMeasure (v : ℝ)) (3 * √((v : ℝ) / ((v : ℝ) - 2))) - 1) ∧
      studentTH 3 =
        min ((Finset.Icc 3 12375).inf' (Finset.nonempty_Icc.mpr (by omega))
              (fun v : ℕ ↦
                2 - 2 * cdf (studentTMeasure (v : ℝ)) (3 * √((v : ℝ) / ((v : ℝ) - 2)))))
            (2 - 2 * cdf (gaussianReal 0 1) 3) := by
  have hc1 : cOne 3 = 6075 / 4 := by rw [cOne_def]; norm_num
  have hv1 : vOne 3 = 100 := by rw [vOne_def]; norm_num
  have hv2 : vTwo 3 = 243 / 2 := by
    rw [vTwo_def, hv1, hc1]
    have hs : √(2 * (6075 / 4 : ℝ)) < 243 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hmax : max (3 * (3 : ℝ) ^ 4 / 2) √(2 * (6075 / 4 : ℝ)) = 243 / 2 := by
      rw [show (3 * (3 : ℝ) ^ 4 / 2) = 243 / 2 by norm_num]
      exact max_eq_left hs.le
    rw [hmax]
    exact max_eq_right (by norm_num)
  have hv3 : vThree 3 = 243 / 2 := by
    rw [vThree_def, hv2]
    norm_num
  let p : ℝ := (18225 / 4 : ℝ) ^ ((1 : ℝ) / 3)
  have hp_lo : 165781 / 10000 < p := by
    dsimp only [p]
    exact cube_lt_rpow_of_lt (by norm_num) (by norm_num)
  have hp_hi : p < 331563 / 20000 := by
    dsimp only [p]
    exact rpow_lt_of_lt_cube (by norm_num) (by norm_num) (by norm_num)
  have hc2_eq : cTwo 3 =
      9 / 4 * (6075 / 4) + 25 / 32 * 6561 + 3 / 2 * (9 * p ^ 2 + 243 * p) := by
    rw [cTwo_def, hc1]
    have hp1 : (6075 / 4 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) = p := by
      dsimp only [p]
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have hp2 : (6075 / 4 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) = p ^ 2 := by
      dsimp only [p]
      rw [← Real.mul_rpow (by norm_num) (by norm_num),
        show (6075 / 4 : ℝ) * 3 = 18225 / 4 by norm_num,
        ← Real.rpow_natCast ((18225 / 4 : ℝ) ^ ((1 : ℝ) / 3)) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h38 : (3 : ℝ) ^ ((8 : ℝ) / 3) = 9 * (3 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [show (8 : ℝ) / 3 = 2 + 2 / 3 by norm_num, Real.rpow_add (by norm_num)]
      norm_num
    have h316 : (3 : ℝ) ^ ((16 : ℝ) / 3) = 243 * (3 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (16 : ℝ) / 3 = 5 + 1 / 3 by norm_num, Real.rpow_add (by norm_num)]
      norm_num
    have hterm1 : (6075 / 4 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((8 : ℝ) / 3) = 9 * p ^ 2 := by
      rw [h38, ← hp2]
      ring
    have hterm2 : (6075 / 4 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((16 : ℝ) / 3) = 243 * p := by
      rw [h316, ← hp1]
      ring
    rw [hterm1, hterm2]
    norm_num
  have hc2_lo : 1829585 / 100 ≤ cTwo 3 := by
    rw [hc2_eq]
    have hp2 : (165781 / 10000 : ℝ) ^ 2 ≤ p ^ 2 := by nlinarith
    linarith
  have hc2_hi : cTwo 3 < 1829599 / 100 := by
    rw [hc2_eq]
    have hp2 : p ^ 2 < (331563 / 20000 : ℝ) ^ 2 := by nlinarith
    linarith
  have hv0_eq : vZero 3 = cThree 3 / 3 + 1 := by
    rw [vZero_def, hv3, show |(3 : ℝ) ^ 2 - 3| = 6 by norm_num]
    have h : 243 / 2 ≤ 2 * cThree 3 / 6 + 1 := by
      rw [cThree_def]
      linarith
    rw [max_eq_right h]
    ring
  have hv0_lo : 12372 ≤ vZero 3 := by
    rw [hv0_eq, cThree_def]
    linarith
  have hv0_hi : vZero 3 < 12373 := by
    rw [hv0_eq, cThree_def]
    linarith
  have hfl : Nat.floor (vZero 3) = 12372 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨hv0_lo, by norm_num; exact hv0_hi⟩
  have hgt : √3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hT := studentTT_of_gt_sqrt_three hgt
  have hH := studentTH_of_gt_sqrt_three hgt
  simp only [hfl] at hT hH
  exact ⟨hc1, hv1, hv2, hv3, hv0_lo, hv0_hi, by rw [hfl], hT, hH⟩

/-- **Remark 1.2** (`Hu-Hu-Huang-Li-2026-2-6.tex:142-144`): for all `y > 0`, the Laplace
distribution satisfies both concentration (`0 < laplaceT y`) and anti-concentration
(`0 < laplaceH y`). -/
theorem remark_1_2 {y : ℝ} (hy : 0 < y) : 0 < laplaceT y ∧ 0 < laplaceH y := by
  rw [laplaceT_eq_one_sub_exp hy, laplaceH_eq_exp hy]
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hneg : -√2 * y < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hy
  exact ⟨by linarith [Real.exp_lt_one_iff.mpr hneg], Real.exp_pos _⟩

/-- **Remark 1.5** (`Hu-Hu-Huang-Li-2026-2-6.tex:271-273`): for all `y > 0`, Student's $t$
distribution satisfies both concentration (`0 < studentTT y`) and anti-concentration
(`0 < studentTH y`). -/
theorem remark_1_5 {y : ℝ} (hy : 0 < y) : 0 < studentTT y ∧ 0 < studentTH y := by
  have hphi_hi : 0 < 2 * cdf (gaussianReal 0 1) y - 1 := by
    have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
      have hneg := cdf_gaussianReal_zero_one_neg 0
      rw [neg_zero] at hneg
      linarith
    have hlt := strictMono_cdf_gaussianReal 0 one_ne_zero hy
    linarith
  have hphi_tail : 0 < 2 - 2 * cdf (gaussianReal 0 1) y := by
    have hlt := strictMono_cdf_gaussianReal 0 one_ne_zero (lt_add_one y)
    have hle := cdf_le_one (gaussianReal 0 1) (y + 1)
    linarith
  have hjt_pos : ∀ v : ℕ, 3 ≤ v →
      0 < 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))) - 1 := by
    intro v hv
    have hv2 : (2 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 2 < v)
    simpa only [studentTJ_def] using studentTJ_pos hv2 hy
  have hjt_tail : ∀ v : ℕ, 3 ≤ v →
      0 < 2 - 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))) := by
    intro v hv
    have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hlt := strictMono_cdf_studentTMeasure hv0
      (lt_add_one (y * √((v : ℝ) / ((v : ℝ) - 2))))
    have hle := cdf_le_one (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2)) + 1)
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [studentTT_of_Ioc hy hy1]
      exact hphi_hi
    · rcases lt_trichotomy y √3 with hy3 | rfl | hy3
      · rw [studentTT_of_Ioo hy1 hy3]
        refine lt_min ((Finset.lt_inf'_iff _).mpr fun v hv ↦ hjt_pos v ?_) hphi_hi
        exact (Finset.mem_Icc.mp hv).1
      · rw [studentTT_sqrt_three]
        refine lt_min ((Finset.lt_inf'_iff _).mpr fun v hv ↦ hjt_pos v ?_) hphi_hi
        exact (Finset.mem_Icc.mp hv).1
      · rw [studentTT_of_gt_sqrt_three hy3]
        exact (Finset.lt_inf'_iff _).mpr fun v hv ↦ hjt_pos v (Finset.mem_Icc.mp hv).1
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [studentTH_of_Ioc hy hy1]
      exact lt_min (hjt_tail 3 le_rfl) (hjt_tail 4 (by omega))
    · rcases lt_trichotomy y √3 with hy3 | rfl | hy3
      · rw [studentTH_of_Ioo hy1 hy3]
        exact (Finset.lt_inf'_iff _).mpr fun v hv ↦ hjt_tail v (Finset.mem_Icc.mp hv).1
      · rw [studentTH_sqrt_three]
        exact (Finset.lt_inf'_iff _).mpr fun v hv ↦ hjt_tail v (Finset.mem_Icc.mp hv).1
      · rw [studentTH_of_gt_sqrt_three hy3]
        refine lt_min ((Finset.lt_inf'_iff _).mpr fun v hv ↦ hjt_tail v ?_) hphi_tail
        exact (Finset.mem_Icc.mp hv).1

end Papers.arxiv_2602_06758
