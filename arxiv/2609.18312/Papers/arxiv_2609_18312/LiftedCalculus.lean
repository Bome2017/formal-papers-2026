module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "RDT based upper bounds on
the largest average submatrix values", arXiv:2609.18312 (v1), https://arxiv.org/abs/2609.18312.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Lifted Random Duality Calculus: Moment Identities and Stationary Characterization

This module develops the lifted Gaussian moment $I^{(2)}(c_3, \nu; \beta)$, the general
rectangular lifted RDT bound, and the square-case stationary characterization from
`arXiv:2609.18312v1` (Section 4.1). Lifting optimality, counterexamples, and small-$\beta$
asymptotics continue in `Papers.arxiv-2609.18312.LiftedAsymptotics`.

## Main declarations

- `liftedDualIntegral`, `liftedDualIntegral_eq_millsRatio`,
  `integral_exp_neg_min_gaussianReal`,
  `hasDerivAt_liftedDualIntegral_nu`,
  `hasDerivAt_liftedDualIntegral_c₃`: closed-form lifted Gaussian moment,
  Mills' ratio factorization, exact standard-normal expectation identity, and partial derivatives.
- `liftedDualObjective`, `liftedRdtBound`,
  `bddBelow_image_liftedDualObjective`: general rectangular lifted RDT
  objective, infimum bound over $(0, \infty) \times \mathbb{R}^2$, and uniform lower boundedness.
- `liftedSquareObjective`, `liftedRdtSquareBound`,
  `liftedRdtBound_one_self`, `IsLiftedStationaryPt`,
  `liftedOptNu`, `liftedSquareCoeffB`,
  `liftedSquareOptC₃`,
  `liftedSquareObjective_eq_of_stationary`,
  `stationary_and_liftedRdtSquareBound_eq_of_isMinOn`: square-case lifted
  objective, unique global $\nu$-minimizer, and stationary characterization.

## Source correspondence

`submatub.tex` (`arXiv:2609.18312v1`, lines 1735–2020):
- `\label{eq:hlrd6}`, `\label{eq:prcor2eq6}`: `liftedDualIntegral`,
  `integral_exp_neg_min_gaussianReal`, `hasDerivAt_liftedDualIntegral_nu`,
  `hasDerivAt_liftedDualIntegral_c₃`, `deriv_liftedDualIntegral_c₃_of_isLiftedStationaryPt`.
- `\label{eq:hlrd7}`, `\label{eq:thm6eq1}`: `liftedDualObjective`, `liftedRdtBound`,
  `bddBelow_image_liftedDualObjective`.
- `\label{cor:cor2}`, `\label{eq:prcor2eq1}`–`\label{eq:prcor2eq9}`: `liftedSquareObjective`,
  `liftedRdtSquareBound`, `liftedRdtBound_one_self`, `IsLiftedStationaryPt`, `liftedOptNu`,
  `liftedSquareCoeffB`, `liftedSquareOptC₃`, `liftedSquareObjective_eq_of_stationary`,
  `stationary_and_liftedRdtSquareBound_eq_of_isMinOn`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology NNReal

namespace Papers.arxiv_2609_18312

open ProbabilityTheory

/-! ### Part 1: Lifted Dual Integral -/

/-- Closed-form lifted dual Gaussian integral $I^{(2)}(c_3, \nu; \beta)$. -/
def liftedDualIntegral (c₃ ν β : ℝ) : ℝ :=
  TauCeti.Real.erfc (-√2 * ν / 2) / 2 +
    Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
      TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) / 2

/-- Defining formula for `liftedDualIntegral`. -/
theorem liftedDualIntegral_def (c₃ ν β : ℝ) :
    liftedDualIntegral c₃ ν β =
      TauCeti.Real.erfc (-√2 * ν / 2) / 2 +
        Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) / 2 := by rfl

private lemma sqrt_two_mul_div_two (x : ℝ) : √2 * x / 2 = x / √2 := by
  rw [div_eq_div_iff two_ne_zero (Real.sqrt_pos.mpr two_pos).ne']
  linear_combination x * Real.sq_sqrt zero_le_two

lemma erfc_sqrt_two_mul_div_two (x : ℝ) :
    TauCeti.Real.erfc (√2 * x / 2) / 2 = gaussianQ x := by
  rw [TauCeti.Real.erfc_div_two_eq_gaussianQ]; congr 1
  linear_combination (x / 2) * Real.sq_sqrt zero_le_two

lemma erfc_neg_sqrt_two_mul_div_two (x : ℝ) :
    TauCeti.Real.erfc (-√2 * x / 2) / 2 = gaussianQ (-x) := by
  rw [show -√2 * x / 2 = √2 * (-x) / 2 by ring, erfc_sqrt_two_mul_div_two]

/-- Representation of `liftedDualIntegral` in terms of `ProbabilityTheory.gaussianQ`. -/
theorem liftedDualIntegral_eq_gaussianQ (c₃ ν β : ℝ) :
    liftedDualIntegral c₃ ν β =
      gaussianQ (-ν) +
        Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) * gaussianQ (ν - c₃ / √β) := by
  rw [liftedDualIntegral_def, erfc_neg_sqrt_two_mul_div_two, mul_div_assoc,
    erfc_sqrt_two_mul_div_two]

/-- `liftedDualIntegral c₃ ν β` is strictly positive for all real parameters. -/
theorem liftedDualIntegral_pos (c₃ ν β : ℝ) : 0 < liftedDualIntegral c₃ ν β := by
  rw [liftedDualIntegral_eq_gaussianQ]
  have h1 := gaussianQ_pos (-ν); have h2 := gaussianQ_pos (ν - c₃ / √β); positivity

/-- `liftedDualIntegral c₃ ν β` is nonzero for all real parameters. -/
theorem liftedDualIntegral_ne_zero (c₃ ν β : ℝ) : liftedDualIntegral c₃ ν β ≠ 0 :=
  (liftedDualIntegral_pos c₃ ν β).ne'

/-- At $c_3 = 0$, `liftedDualIntegral 0 ν β` evaluates to $1$. -/
@[simp, grind =]
theorem liftedDualIntegral_zero_left (ν β : ℝ) : liftedDualIntegral 0 ν β = 1 := by
  rw [liftedDualIntegral_eq_gaussianQ]
  simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, one_mul, sub_zero]
  rw [add_comm]; exact gaussianQ_add_gaussianQ_neg ν

lemma exp_lifted_mul_pdf_eq {β : ℝ} (hβ : 0 < β) (c₃ ν : ℝ) :
    Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) * gaussianPDFReal 0 1 (ν - c₃ / √β) =
      gaussianPDFReal 0 1 ν := by
  have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    ← mul_left_comm, ← Real.exp_add]
  congr 2; field_simp [hsβ]; ring

/-- Mills' ratio factorization
$I^{(2)}(c_3, \nu; \beta) = \phi(\nu)(R(-\nu) + R(\nu - c_3/\sqrt{\beta}))$ for $\beta > 0$. -/
theorem liftedDualIntegral_eq_millsRatio {β : ℝ} (hβ : 0 < β) (c₃ ν : ℝ) :
    liftedDualIntegral c₃ ν β =
      gaussianPDFReal 0 1 ν * (millsRatio (-ν) + millsRatio (ν - c₃ / √β)) := by
  rw [liftedDualIntegral_eq_gaussianQ, gaussianQ_eq_millsRatio_mul_gaussianPDFReal (-ν),
    TauCeti.Probability.gaussianPDFReal_zero_neg,
    gaussianQ_eq_millsRatio_mul_gaussianPDFReal (ν - c₃ / √β),
    ← mul_left_comm (millsRatio (ν - c₃ / √β)), exp_lifted_mul_pdf_eq hβ]
  ring

/-- For $c_3 \ge 0$ and $\beta > 0$, $1 \le I^{(2)}(c_3, \nu; \beta)$. -/
theorem one_le_liftedDualIntegral {c₃ β : ℝ} (hc₃ : 0 ≤ c₃) (hβ : 0 < β) (ν : ℝ) :
    1 ≤ liftedDualIntegral c₃ ν β := by
  rw [← liftedDualIntegral_zero_left ν β, liftedDualIntegral_eq_millsRatio hβ,
    liftedDualIntegral_eq_millsRatio hβ]
  simp only [zero_div, sub_zero]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (antitone_millsRatio (sub_le_self ν (div_nonneg hc₃ (Real.sqrt_nonneg β)))) _)
    (gaussianPDFReal_nonneg 0 1 ν)

/-- For $c_3 > 0$ and $\beta > 0$, $1 < I^{(2)}(c_3, \nu; \beta)$. -/
theorem one_lt_liftedDualIntegral {c₃ β : ℝ} (hc₃ : 0 < c₃) (hβ : 0 < β) (ν : ℝ) :
    1 < liftedDualIntegral c₃ ν β := by
  rw [← liftedDualIntegral_zero_left ν β, liftedDualIntegral_eq_millsRatio hβ,
    liftedDualIntegral_eq_millsRatio hβ]
  simp only [zero_div, sub_zero]
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (strictAnti_millsRatio (sub_lt_self ν (div_pos hc₃ (Real.sqrt_pos.mpr hβ)))) _)
    (gaussianPDFReal_pos 0 1 ν one_ne_zero)

private lemma shifted_pdf_eq_lifted_kernel {β : ℝ} (hβ : 0 < β) (c₃ ν z : ℝ) :
    gaussianPDFReal 0 1 z * Real.exp (c₃ * (-(1 / √β) * (z + ν))) =
      Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) * gaussianPDFReal (-(c₃ / √β)) 1 z := by
  have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    NNReal.coe_one, Real.sqrt_one, div_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp _), ← Real.exp_add]
  congr 2; field_simp [hsβ]; ring

/-- Integrability of $\exp(c_3 \cdot (-(1/\sqrt{\beta}) \min(z + \nu, 0)))$ under `gaussianReal 0 1`
for $\beta > 0$. -/
theorem integrable_exp_neg_min_gaussianReal {β : ℝ} (hβ : 0 < β) (c₃ ν : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c₃ * (-(1 / √β) * min (z + ν) 0))) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hdom : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z +
      Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) * gaussianPDFReal (-(c₃ / √β)) 1 z) :=
    (integrable_gaussianPDFReal 0 1).add ((integrable_gaussianPDFReal _ 1).const_mul _)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦ ?_)
  simp only [smul_eq_mul]
  rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 z) (Real.exp_nonneg _))]
  rcases le_total (z + ν) 0 with hle | hge
  · rw [min_eq_left hle, shifted_pdf_eq_lifted_kernel hβ]; linarith [gaussianPDFReal_nonneg 0 1 z]
  · rw [min_eq_right hge, mul_zero, mul_zero, Real.exp_zero, mul_one]
    linarith [mul_nonneg (Real.exp_nonneg (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)))
      (gaussianPDFReal_nonneg (-(c₃ / √β)) 1 z)]

/-- Exact Gaussian expectation identity
$\mathbb{E}[e^{-c_3 \min(Z + \nu, 0) / \sqrt{\beta}}] = I^{(2)}(c_3, \nu; \beta)$ for $\beta > 0$
and $Z \sim \mathcal{N}(0, 1)$. -/
theorem integral_exp_neg_min_gaussianReal {β : ℝ} (hβ : 0 < β) (c₃ ν : ℝ) :
    ∫ z, Real.exp (c₃ * (-(1 / √β) * min (z + ν) 0)) ∂(gaussianReal 0 1) =
      liftedDualIntegral c₃ ν β := by
  have hint : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z *
      Real.exp (c₃ * (-(1 / √β) * min (z + ν) 0))) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp (integrable_exp_neg_min_gaussianReal hβ c₃ ν)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [← integral_add_compl measurableSet_Iic hint, Set.compl_Iic]
  · have hleft : (∫ z in Set.Iic (-ν), gaussianPDFReal 0 1 z *
        Real.exp (c₃ * (-(1 / √β) * min (z + ν) 0))) =
        Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) / 2 := by
      have hcongr : Set.EqOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z *
          Real.exp (c₃ * (-(1 / √β) * min (z + ν) 0)))
          (fun z : ℝ ↦ Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
            gaussianPDFReal (-(c₃ / √β)) 1 z) (Set.Iic (-ν)) := fun z hz ↦ by
        dsimp only
        rw [min_eq_left (by linarith [Set.mem_Iic.mp hz]), shifted_pdf_eq_lifted_kernel hβ]
      rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
        TauCeti.Probability.integral_Iic_gaussianPDFReal _ one_ne_zero (-ν)]
      simp only [NNReal.coe_one, mul_one]
      rw [show (-ν - -(c₃ / √β)) / √2 = -(√2 * (ν - c₃ / √β) / 2) by
          rw [sqrt_two_mul_div_two]; ring,
        TauCeti.Real.erf_neg, ← sub_eq_add_neg, ← TauCeti.Real.erfc_def]; ring
    have hright : (∫ z in Set.Ioi (-ν), gaussianPDFReal 0 1 z *
        Real.exp (c₃ * (-(1 / √β) * min (z + ν) 0))) = TauCeti.Real.erfc (-√2 * ν / 2) / 2 := by
      have hcongr : Set.EqOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z *
          Real.exp (c₃ * (-(1 / √β) * min (z + ν) 0)))
          (fun z : ℝ ↦ gaussianPDFReal 0 1 z) (Set.Ioi (-ν)) := fun z hz ↦ by
        dsimp only; rw [min_eq_right (by linarith [Set.mem_Ioi.mp hz]), mul_zero, mul_zero,
          Real.exp_zero, mul_one]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, ← gaussianQ_eq_integral_gaussianPDFReal,
        erfc_neg_sqrt_two_mul_div_two]
    rw [hleft, hright, liftedDualIntegral_def, add_comm]

/-- Partial derivative of `liftedDualIntegral` with respect to $\nu$ for $\beta > 0$. -/
theorem hasDerivAt_liftedDualIntegral_nu {β : ℝ} (hβ : 0 < β) (c₃ ν : ℝ) :
    HasDerivAt (fun u ↦ liftedDualIntegral c₃ u β)
      (-c₃ * Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
        TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) / (2 * √β)) ν := by
  have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  rw [funext (liftedDualIntegral_eq_gaussianQ c₃ · β)]
  have hd1 : HasDerivAt (fun u ↦ gaussianQ (-u)) (gaussianPDFReal 0 1 ν) ν := by
    refine ((hasDerivAt_gaussianQ (-ν)).comp ν (hasDerivAt_id' ν).fun_neg).congr_deriv ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_neg]; ring
  have hexp_d : HasDerivAt (fun u ↦ -c₃ * (2 * u - c₃ / √β) / (2 * √β)) (-c₃ / √β) ν := by
    refine (((((hasDerivAt_id' ν).const_mul 2).sub_const (c₃ / √β)).const_mul (-c₃)).div_const
      (2 * √β)).congr_deriv ?_
    field_simp [hsβ]
  have hq_d : HasDerivAt (fun u ↦ gaussianQ (u - c₃ / √β))
      (-gaussianPDFReal 0 1 (ν - c₃ / √β)) ν :=
    ((hasDerivAt_gaussianQ (ν - c₃ / √β)).comp ν
      ((hasDerivAt_id' ν).sub_const (c₃ / √β))).congr_deriv (by ring)
  have hd2 : HasDerivAt
      (fun u ↦ Real.exp (-c₃ * (2 * u - c₃ / √β) / (2 * √β)) * gaussianQ (u - c₃ / √β))
      ((-c₃ / √β) * Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) * gaussianQ (ν - c₃ / √β) -
        gaussianPDFReal 0 1 ν) ν := by
    refine (hexp_d.exp.fun_mul hq_d).congr_deriv ?_
    rw [mul_neg, ← sub_eq_add_neg, exp_lifted_mul_pdf_eq hβ]; ring
  refine (hd1.fun_add hd2).congr_deriv ?_
  rw [← erfc_sqrt_two_mul_div_two]; ring

/-- Pointwise `deriv` formula for `u ↦ liftedDualIntegral c₃ u β` when $\beta > 0$. -/
theorem deriv_liftedDualIntegral_nu {β : ℝ} (hβ : 0 < β) (c₃ ν : ℝ) :
    deriv (fun u ↦ liftedDualIntegral c₃ u β) ν =
      -c₃ * Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
        TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) / (2 * √β) :=
  (hasDerivAt_liftedDualIntegral_nu hβ c₃ ν).deriv

/-- Partial derivative of `liftedDualIntegral` with respect to $c_3$ for $\beta > 0$. -/
theorem hasDerivAt_liftedDualIntegral_c₃ {β : ℝ} (hβ : 0 < β) (c₃ ν : ℝ) :
    HasDerivAt (fun c ↦ liftedDualIntegral c ν β)
      (Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) * (c₃ / β - ν / √β) / 2 +
        Real.exp (-ν ^ 2 / 2) / √(2 * β * Real.pi)) c₃ := by
  have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  rw [funext (liftedDualIntegral_eq_gaussianQ · ν β)]
  have hexp_eq : (fun c : ℝ ↦ -c * (2 * ν - c / √β) / (2 * √β)) =
      fun c ↦ -(ν / √β) * c + c ^ 2 / (2 * β) := by
    ext c
    field_simp [hsβ, hβ.ne']
    linear_combination c ^ 2 * (Real.sq_sqrt hβ.le).symm
  have hexp_d : HasDerivAt (fun c ↦ -c * (2 * ν - c / √β) / (2 * √β))
      (c₃ / β - ν / √β) c₃ := by
    rw [hexp_eq]
    refine (((hasDerivAt_id' c₃).const_mul (-(ν / √β))).fun_add
      ((hasDerivAt_pow 2 c₃).div_const (2 * β))).congr_deriv ?_
    field_simp [hβ.ne']; ring
  have hq_d : HasDerivAt (fun c ↦ gaussianQ (ν - c / √β))
      (gaussianPDFReal 0 1 (ν - c₃ / √β) / √β) c₃ :=
    ((hasDerivAt_gaussianQ (ν - c₃ / √β)).comp c₃
      ((hasDerivAt_const c₃ ν).fun_sub ((hasDerivAt_id' c₃).div_const √β))).congr_deriv (by ring)
  refine ((hasDerivAt_const c₃ (gaussianQ (-ν))).fun_add
    (hexp_d.exp.fun_mul hq_d)).congr_deriv ?_
  rw [zero_add, ← mul_div_assoc (Real.exp _), exp_lifted_mul_pdf_eq hβ,
    TauCeti.Probability.gaussianPDFReal_zero_one, ← erfc_sqrt_two_mul_div_two]
  have hrad : √(2 * β * Real.pi) = √β * √(2 * Real.pi) := by
    rw [show 2 * β * Real.pi = β * (2 * Real.pi) by ring, Real.sqrt_mul hβ.le]
  rw [hrad, show -(ν ^ 2 / 2) = -ν ^ 2 / 2 by ring]
  field_simp [hsβ, (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']

/-- Pointwise `deriv` formula for `c ↦ liftedDualIntegral c ν β` when $\beta > 0$. -/
theorem deriv_liftedDualIntegral_c₃ {β : ℝ} (hβ : 0 < β) (c₃ ν : ℝ) :
    deriv (fun c ↦ liftedDualIntegral c ν β) c₃ =
      Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) * (c₃ / β - ν / √β) / 2 +
        Real.exp (-ν ^ 2 / 2) / √(2 * β * Real.pi) :=
  (hasDerivAt_liftedDualIntegral_c₃ hβ c₃ ν).deriv

/-! ### Part 2: Lifted Dual Objective and General Rectangular Bound -/

/-- General lifted dual objective
$-\frac{c_3}{2} + \frac{\alpha}{c_3}\log I^{(2)}(c_3, \nu_1; \beta_1) + \nu_1\sqrt{\beta_1} +
\frac{1}{c_3}\log I^{(2)}(c_3, \nu_2; \beta_2) + \nu_2\sqrt{\beta_2}$. -/
def liftedDualObjective (α β₁ β₂ c₃ ν₁ ν₂ : ℝ) : ℝ :=
  -c₃ / 2 + (α / c₃) * Real.log (liftedDualIntegral c₃ ν₁ β₁) + ν₁ * √β₁ +
    (1 / c₃) * Real.log (liftedDualIntegral c₃ ν₂ β₂) + ν₂ * √β₂

/-- Defining formula for `liftedDualObjective`. -/
theorem liftedDualObjective_def (α β₁ β₂ c₃ ν₁ ν₂ : ℝ) :
    liftedDualObjective α β₁ β₂ c₃ ν₁ ν₂ =
      -c₃ / 2 + (α / c₃) * Real.log (liftedDualIntegral c₃ ν₁ β₁) + ν₁ * √β₁ +
        (1 / c₃) * Real.log (liftedDualIntegral c₃ ν₂ β₂) + ν₂ * √β₂ := by rfl

/-- Asymptotic lifted RDT upper bound over $(c_3, \nu_1, \nu_2) \in (0, \infty) \times
\mathbb{R}^2$. -/
def liftedRdtBound (α β₁ β₂ : ℝ) : ℝ :=
  (1 / √(β₁ * β₂)) *
    sInf ((fun p : ℝ × ℝ × ℝ ↦ liftedDualObjective α β₁ β₂ p.1 p.2.1 p.2.2) ''
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ ×ˢ Set.univ))

/-- Defining formula for `liftedRdtBound`. -/
theorem liftedRdtBound_def (α β₁ β₂ : ℝ) :
    liftedRdtBound α β₁ β₂ =
      (1 / √(β₁ * β₂)) *
        sInf ((fun p : ℝ × ℝ × ℝ ↦ liftedDualObjective α β₁ β₂ p.1 p.2.1 p.2.2) ''
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ ×ˢ Set.univ)) := by rfl

private lemma exp_quad_le_liftedDualIntegral {c₃ β : ℝ} (hc₃ : 0 ≤ c₃) (hβ : 0 < β) (ν : ℝ) :
    Real.exp (c₃ ^ 2 / (2 * β) - c₃ * ν / √β) ≤ liftedDualIntegral c₃ ν β := by
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
  rw [← integral_exp_neg_min_gaussianReal hβ c₃ ν]
  have hint_lhs : Integrable (fun z : ℝ ↦ Real.exp (-c₃ * ν / √β) * Real.exp ((-c₃ / √β) * z))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal (-c₃ / √β)).const_mul _
  have hmono : ∫ z, Real.exp (-c₃ * ν / √β) * Real.exp ((-c₃ / √β) * z) ∂(gaussianReal 0 1) ≤
      ∫ z, Real.exp (c₃ * (-(1 / √β) * min (z + ν) 0)) ∂(gaussianReal 0 1) := by
    refine integral_mono hint_lhs (integrable_exp_neg_min_gaussianReal hβ c₃ ν) fun z ↦ ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left (min_le_left (z + ν) 0) (div_nonneg hc₃ hsβ.le)
    linarith [show -c₃ * ν / √β + -c₃ / √β * z = -((c₃ / √β) * (z + ν)) by ring,
      show c₃ * (-(1 / √β) * min (z + ν) 0) = -((c₃ / √β) * min (z + ν) 0) by ring]
  refine le_trans ?_ hmono
  rw [integral_const_mul, TauCeti.Probability.gaussian_exp_integral (-c₃ / √β), ← Real.exp_add]
  apply le_of_eq; congr 1; rw [div_pow, Real.sq_sqrt hβ.le]; ring

private lemma half_c₃_le_channel_term {α β c₃ : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hc₃ : 0 < c₃)
    (ν : ℝ) : c₃ / 2 ≤ (α / c₃) * Real.log (liftedDualIntegral c₃ ν β) + ν * √β := by
  have hα : 0 < α := hβ.trans_le hβα
  have hlog0 := Real.log_nonneg (one_le_liftedDualIntegral hc₃.le hβ ν)
  have hlog1 : c₃ ^ 2 / (2 * β) - c₃ * ν / √β ≤ Real.log (liftedDualIntegral c₃ ν β) := by
    rw [← Real.log_exp (c₃ ^ 2 / (2 * β) - c₃ * ν / √β)]
    exact Real.log_le_log (Real.exp_pos _) (exp_quad_le_liftedDualIntegral hc₃.le hβ ν)
  have hcomb : (β / α) * (c₃ ^ 2 / (2 * β) - c₃ * ν / √β) ≤
      Real.log (liftedDualIntegral c₃ ν β) := by
    linarith [mul_le_mul_of_nonneg_left hlog1 (div_nonneg hβ.le hα.le),
      mul_nonneg (sub_nonneg.mpr ((div_le_one hα).mpr hβα)) hlog0]
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hα.le hc₃.le)
  have hsimp : (α / c₃) * ((β / α) * (c₃ ^ 2 / (2 * β) - c₃ * ν / √β)) = c₃ / 2 - ν * √β := by
    rw [show (α / c₃) * ((β / α) * (c₃ ^ 2 / (2 * β) - c₃ * ν / √β)) =
      (α / α) * ((c₃ / c₃) * (c₃ / 2 * (β / β) - ν * (β / √β))) by ring,
      div_self hα.ne', div_self hc₃.ne', div_self hβ.ne', Real.div_sqrt]
    ring
  linarith

/-- Uniform linear coercivity lower bound $c_3 / 2 \le \text{liftedDualObjective}$ for
$0 < \beta_1 \le \alpha$, $0 < \beta_2 \le 1$, and $c_3 > 0$. -/
theorem half_c₃_le_liftedDualObjective {α β₁ β₂ c₃ : ℝ} (hβ₁ : 0 < β₁) (hβα : β₁ ≤ α)
    (hβ₂ : 0 < β₂) (hβ₂₁ : β₂ ≤ 1) (hc₃ : 0 < c₃) (ν₁ ν₂ : ℝ) :
    c₃ / 2 ≤ liftedDualObjective α β₁ β₂ c₃ ν₁ ν₂ := by
  rw [liftedDualObjective_def]
  linarith [half_c₃_le_channel_term hβ₁ hβα hc₃ ν₁, half_c₃_le_channel_term hβ₂ hβ₂₁ hc₃ ν₂]

/-- The image of `liftedDualObjective α β₁ β₂` over $(0, \infty) \times \mathbb{R}^2$ is bounded
below whenever $0 < \beta_1 < \alpha$ and $0 < \beta_2 < 1$. -/
theorem bddBelow_image_liftedDualObjective {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβα : β₁ < α)
    (hβ₂ : 0 < β₂) (hβ₂₁ : β₂ < 1) :
    BddBelow ((fun p : ℝ × ℝ × ℝ ↦ liftedDualObjective α β₁ β₂ p.1 p.2.1 p.2.2) ''
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ ×ˢ Set.univ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨c₃, ν₁, ν₂⟩, ⟨hc₃, -, -⟩, rfl⟩
  exact (half_pos hc₃).le.trans (half_c₃_le_liftedDualObjective hβ₁ hβα.le hβ₂ hβ₂₁.le hc₃ ν₁ ν₂)

/-- Pointwise upper bound on `liftedRdtBound` from any feasible triple $(c_3, \nu_1, \nu_2)$ with
$c_3 > 0$. -/
theorem liftedRdtBound_le_of_pos {α β₁ β₂ c₃ : ℝ} (hβ₁ : 0 < β₁) (hβα : β₁ < α) (hβ₂ : 0 < β₂)
    (hβ₂₁ : β₂ < 1) (hc₃ : 0 < c₃) (ν₁ ν₂ : ℝ) :
    liftedRdtBound α β₁ β₂ ≤ (1 / √(β₁ * β₂)) * liftedDualObjective α β₁ β₂ c₃ ν₁ ν₂ := by
  rw [liftedRdtBound_def]
  refine mul_le_mul_of_nonneg_left (csInf_le (bddBelow_image_liftedDualObjective hβ₁ hβα hβ₂ hβ₂₁)
    ⟨(c₃, ν₁, ν₂), ⟨hc₃, trivial, trivial⟩, rfl⟩) (by positivity)

/-- Nonnegativity of `liftedRdtBound α β₁ β₂` for $0 < \beta_1 < \alpha$ and $0 < \beta_2 < 1$. -/
theorem liftedRdtBound_nonneg {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβα : β₁ < α) (hβ₂ : 0 < β₂)
    (hβ₂₁ : β₂ < 1) : 0 ≤ liftedRdtBound α β₁ β₂ := by
  rw [liftedRdtBound_def]
  refine mul_nonneg (by positivity)
    (le_csInf ⟨_, ⟨(1, 0, 0), ⟨one_pos, trivial, trivial⟩, rfl⟩⟩ ?_)
  rintro _ ⟨⟨c₃, ν₁, ν₂⟩, ⟨hc₃, -, -⟩, rfl⟩
  exact (half_pos hc₃).le.trans (half_c₃_le_liftedDualObjective hβ₁ hβα.le hβ₂ hβ₂₁.le hc₃ ν₁ ν₂)

/-! ### Part 3: Square Case & Stationary Characterization -/

/-- Square-case lifted dual objective
$f^{(2)}(c_3, \nu; \beta) = -\frac{c_3}{2} + \frac{2}{c_3}\log I^{(2)}(c_3, \nu; \beta) +
2\nu\sqrt{\beta}$. -/
def liftedSquareObjective (c₃ ν β : ℝ) : ℝ :=
  -c₃ / 2 + (2 / c₃) * Real.log (liftedDualIntegral c₃ ν β) + 2 * ν * √β

/-- Defining formula for `liftedSquareObjective`. -/
theorem liftedSquareObjective_def (c₃ ν β : ℝ) :
    liftedSquareObjective c₃ ν β =
      -c₃ / 2 + (2 / c₃) * Real.log (liftedDualIntegral c₃ ν β) + 2 * ν * √β := by rfl

/-- Square-case asymptotic lifted RDT bound
$\frac{1}{\beta} \inf_{c_3 > 0, \nu \in \mathbb{R}} f^{(2)}(c_3, \nu; \beta)$. -/
def liftedRdtSquareBound (β : ℝ) : ℝ :=
  (1 / β) *
    sInf ((fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 β) ''
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ))

/-- Defining formula for `liftedRdtSquareBound`. -/
theorem liftedRdtSquareBound_def (β : ℝ) :
    liftedRdtSquareBound β =
      (1 / β) *
        sInf ((fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 β) ''
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by rfl

/-- At $\alpha = 1$ and $\beta_1 = \beta_2 = \beta$, `liftedDualObjective` is the arithmetic mean
of two copies of `liftedSquareObjective`. -/
theorem liftedDualObjective_one_self (β c₃ ν₁ ν₂ : ℝ) :
    liftedDualObjective 1 β β c₃ ν₁ ν₂ =
      (liftedSquareObjective c₃ ν₁ β + liftedSquareObjective c₃ ν₂ β) / 2 := by
  rw [liftedDualObjective_def, liftedSquareObjective_def, liftedSquareObjective_def]; ring

/-- Uniform linear coercivity lower bound $c_3 / 2 \le f^{(2)}(c_3, \nu; \beta)$ for
$0 < \beta \le 1$ and $c_3 > 0$. -/
theorem half_c₃_le_liftedSquareObjective {β c₃ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hc₃ : 0 < c₃)
    (ν : ℝ) : c₃ / 2 ≤ liftedSquareObjective c₃ ν β := by
  have h := half_c₃_le_liftedDualObjective hβ₀ hβ₁ hβ₀ hβ₁ hc₃ ν ν
  rw [liftedDualObjective_one_self] at h; linarith

/-- The image of `liftedSquareObjective · · β` over $(0, \infty) \times \mathbb{R}$ is bounded below
for $0 < \beta < 1$. -/
theorem bddBelow_image_liftedSquareObjective {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    BddBelow ((fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 β) ''
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨c₃, ν⟩, ⟨hc₃, -⟩, rfl⟩
  exact (half_pos hc₃).le.trans (half_c₃_le_liftedSquareObjective hβ₀ hβ₁.le hc₃ ν)

/-- In the square regime $\alpha = 1$ and $\beta_1 = \beta_2 = \beta \in (0, 1)$,
`liftedRdtBound 1 β β` equals `liftedRdtSquareBound β`. -/
theorem liftedRdtBound_one_self {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    liftedRdtBound 1 β β = liftedRdtSquareBound β := by
  rw [liftedRdtBound_def, liftedRdtSquareBound_def, Real.sqrt_mul_self hβ₀.le]
  congr 1
  have hb3 := bddBelow_image_liftedDualObjective hβ₀ hβ₁ hβ₀ hβ₁
  have hb2 := bddBelow_image_liftedSquareObjective hβ₀ hβ₁
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨(1, 0), ⟨one_pos, trivial⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨c₃, ν⟩, ⟨hc₃, -⟩, rfl⟩
    have hmem : liftedDualObjective 1 β β c₃ ν ν ∈
        (fun p : ℝ × ℝ × ℝ ↦ liftedDualObjective 1 β β p.1 p.2.1 p.2.2) ''
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ ×ˢ Set.univ) :=
      ⟨(c₃, ν, ν), ⟨hc₃, trivial, trivial⟩, rfl⟩
    linarith [csInf_le hb3 hmem, liftedDualObjective_one_self β c₃ ν ν]
  · refine le_csInf ⟨_, ⟨(1, 0, 0), ⟨one_pos, trivial, trivial⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨c₃, ν₁, ν₂⟩, ⟨hc₃, -, -⟩, rfl⟩
    have h1 := csInf_le hb2 ⟨(c₃, ν₁), ⟨hc₃, trivial⟩, rfl⟩
    have h2 := csInf_le hb2 ⟨(c₃, ν₂), ⟨hc₃, trivial⟩, rfl⟩
    linarith [liftedDualObjective_one_self β c₃ ν₁ ν₂]

/-- First-order stationary equation in $\nu$ for the square-case lifted dual objective. -/
def IsLiftedStationaryPt (β ν c₃ : ℝ) : Prop :=
  Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
      TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) =
    β * TauCeti.Real.erfc (-√2 * ν / 2) / (1 - β)

/-- Defining formula for `IsLiftedStationaryPt`. -/
theorem isLiftedStationaryPt_def (β ν c₃ : ℝ) :
    IsLiftedStationaryPt β ν c₃ ↔
      Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) =
        β * TauCeti.Real.erfc (-√2 * ν / 2) / (1 - β) := by rfl

/-- Equivalence unfolding `IsLiftedStationaryPt`. -/
@[simp, grind =]
theorem isLiftedStationaryPt_iff (β ν c₃ : ℝ) :
    IsLiftedStationaryPt β ν c₃ ↔
      Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) =
        β * TauCeti.Real.erfc (-√2 * ν / 2) / (1 - β) := by rfl

/-- Mills' ratio reformulation of `IsLiftedStationaryPt` for $0 < \beta < 1$. -/
theorem isLiftedStationaryPt_iff_millsRatio {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (ν c₃ : ℝ) :
    IsLiftedStationaryPt β ν c₃ ↔
      millsRatio (ν - c₃ / √β) / millsRatio (-ν) = β / (1 - β) := by
  have hφ : 0 < gaussianPDFReal 0 1 ν := gaussianPDFReal_pos 0 1 ν one_ne_zero
  have hr : 0 < millsRatio (-ν) := millsRatio_pos (-ν)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hlhs : Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
      TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) =
      2 * gaussianPDFReal 0 1 ν * millsRatio (ν - c₃ / √β) := by
    have hq := erfc_sqrt_two_mul_div_two (ν - c₃ / √β)
    rw [show TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) = 2 * gaussianQ (ν - c₃ / √β) by linarith,
      gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
      show Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          (2 * (millsRatio (ν - c₃ / √β) * gaussianPDFReal 0 1 (ν - c₃ / √β))) =
        2 * (Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          gaussianPDFReal 0 1 (ν - c₃ / √β)) * millsRatio (ν - c₃ / √β) by ring,
      exp_lifted_mul_pdf_eq hβ₀]
  have hrhs : TauCeti.Real.erfc (-√2 * ν / 2) = 2 * gaussianPDFReal 0 1 ν * millsRatio (-ν) := by
    have hq := erfc_neg_sqrt_two_mul_div_two ν
    rw [show TauCeti.Real.erfc (-√2 * ν / 2) = 2 * gaussianQ (-ν) by linarith,
      gaussianQ_eq_millsRatio_mul_gaussianPDFReal (-ν),
      TauCeti.Probability.gaussianPDFReal_zero_neg]; ring
  rw [isLiftedStationaryPt_def, hlhs, hrhs, div_eq_div_iff hr.ne' h1β.ne',
    eq_div_iff h1β.ne']
  constructor <;> intro h
  · nlinarith
  · linear_combination 2 * gaussianPDFReal 0 1 ν * h

/-- At any solution of `IsLiftedStationaryPt β ν c₃` with $\beta < 1$,
$I^{(2)}(c_3, \nu; \beta) = \mathrm{erfc}(-\sqrt{2}\nu / 2) / (2(1 - \beta))$. -/
theorem liftedDualIntegral_eq_of_isLiftedStationaryPt {β ν c₃ : ℝ} (hβ₁ : β < 1)
    (hstat : IsLiftedStationaryPt β ν c₃) :
    liftedDualIntegral c₃ ν β = TauCeti.Real.erfc (-√2 * ν / 2) / (2 * (1 - β)) := by
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  rw [liftedDualIntegral_def, (isLiftedStationaryPt_def β ν c₃).mp hstat]
  field_simp [h1β]; ring

/-- Simplified $c_3$-derivative of `liftedDualIntegral` at a stationary point satisfying
`IsLiftedStationaryPt β ν c₃`. -/
theorem deriv_liftedDualIntegral_c₃_of_isLiftedStationaryPt {β ν c₃ : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hstat : IsLiftedStationaryPt β ν c₃) :
    deriv (fun c ↦ liftedDualIntegral c ν β) c₃ =
      liftedDualIntegral c₃ ν β * (c₃ - ν * √β) + Real.exp (-ν ^ 2 / 2) / √(2 * β * Real.pi) := by
  have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ₀).ne'
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  rw [deriv_liftedDualIntegral_c₃ hβ₀ c₃ ν, (isLiftedStationaryPt_def β ν c₃).mp hstat,
    liftedDualIntegral_eq_of_isLiftedStationaryPt hβ₁ hstat]
  congr 1
  rw [show c₃ / β - ν / √β = (c₃ - ν * √β) / β by
    field_simp [hβ₀.ne', hsβ]; linear_combination ν * Real.sq_sqrt hβ₀.le]
  field_simp [hβ₀.ne', h1β]

private def liftedMillsQuot (a ν : ℝ) : ℝ :=
  millsRatio (ν - a) / millsRatio (-ν)

private lemma strictAnti_liftedMillsQuot (a : ℝ) : StrictAnti (liftedMillsQuot a) := by
  intro u v huv
  exact (div_lt_div_of_pos_right (strictAnti_millsRatio (by linarith)) (millsRatio_pos (-v))).trans
    (div_lt_div_of_pos_left (millsRatio_pos (u - a)) (millsRatio_pos (-u))
      (strictAnti_millsRatio (by linarith)))

private lemma continuous_liftedMillsQuot (a : ℝ) : Continuous (liftedMillsQuot a) :=
  (continuous_millsRatio.comp (continuous_id.sub continuous_const)).div
    (continuous_millsRatio.comp continuous_neg) fun x ↦ millsRatio_ne_zero (-x)

private lemma tendsto_liftedMillsQuot_atTop (a : ℝ) :
    Tendsto (liftedMillsQuot a) atTop (𝓝 0) := by
  have hshift : Tendsto (fun ν : ℝ ↦ millsRatio (ν - a) / millsRatio 0) atTop (𝓝 0) := by
    have hlim := (tendsto_millsRatio_atTop.comp
      (tendsto_atTop_add_const_right atTop (-a) tendsto_id)).div_const (millsRatio 0)
    simpa only [zero_div, Function.comp_def, id_eq, ← sub_eq_add_neg] using hlim
  refine squeeze_zero' (Eventually.of_forall fun ν ↦
    div_nonneg (millsRatio_nonneg _) (millsRatio_nonneg _)) ?_ hshift
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ν hν
  exact div_le_div_of_nonneg_left (millsRatio_nonneg _) (millsRatio_pos 0)
    (antitone_millsRatio (by linarith))

private lemma exists_liftedMillsQuot_eq (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ν : ℝ, liftedMillsQuot a ν = r := by
  obtain ⟨u₁, hu₁_lt, hu₁_ge⟩ :=
    ((tendsto_millsRatio_atTop.eventually (gt_mem_nhds (div_pos (millsRatio_pos 0) hr))).and
      (eventually_ge_atTop (max (0 : ℝ) (-a)))).exists
  have hν₁_gt : r < liftedMillsQuot a (-u₁) := by
    dsimp only [liftedMillsQuot]; rw [neg_neg]
    have hnum := antitone_millsRatio (by linarith [le_max_right (0 : ℝ) (-a)] : -u₁ - a ≤ 0)
    have hr_lt : r < millsRatio 0 / millsRatio u₁ :=
      (lt_div_iff₀ (millsRatio_pos u₁)).mpr ((mul_comm r _).trans_lt ((lt_div_iff₀ hr).mp hu₁_lt))
    exact hr_lt.trans_le (div_le_div_of_nonneg_right hnum (millsRatio_nonneg u₁))
  obtain ⟨ν₂, hν₂_lt, hν₂_ge⟩ :=
    (((tendsto_liftedMillsQuot_atTop a).eventually (gt_mem_nhds hr)).and
      (eventually_ge_atTop (-u₁))).exists
  obtain ⟨ν, -, hν_eq⟩ := intermediate_value_Icc' hν₂_ge
    (continuous_liftedMillsQuot a).continuousOn ⟨hν₂_lt.le, hν₁_gt.le⟩
  exact ⟨ν, hν_eq⟩

theorem exists_liftedOptNu_witness (c₃ β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ ν : ℝ, millsRatio (ν - c₃ / √β) / millsRatio (-ν) = β / (1 - β) :=
  exists_liftedMillsQuot_eq (c₃ / √β) (div_pos hβ₀ (sub_pos.mpr hβ₁))

/-- Unique $\nu$-minimizer of `liftedSquareObjective c₃ · β` for $0 < \beta < 1$ (totalized by $0$
outside $\beta \in (0, 1)$). -/
def liftedOptNu (c₃ β : ℝ) : ℝ :=
  if h : 0 < β ∧ β < 1 then
    Classical.choose (exists_liftedOptNu_witness c₃ β h.1 h.2)
  else 0

/-- Defining formula for `liftedOptNu`. -/
theorem liftedOptNu_def (c₃ β : ℝ) :
    liftedOptNu c₃ β =
      if h : 0 < β ∧ β < 1 then
        Classical.choose (exists_liftedOptNu_witness c₃ β h.1 h.2)
      else 0 := by rfl

private lemma liftedMillsQuot_liftedOptNu {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (c₃ : ℝ) :
    liftedMillsQuot (c₃ / √β) (liftedOptNu c₃ β) = β / (1 - β) := by
  have h : 0 < β ∧ β < 1 := ⟨hβ₀, hβ₁⟩
  have heq : liftedOptNu c₃ β = Classical.choose (exists_liftedOptNu_witness c₃ β h.1 h.2) := by
    rw [liftedOptNu_def]; split_ifs; rfl
  rw [heq]
  exact Classical.choose_spec (exists_liftedOptNu_witness c₃ β h.1 h.2)

/-- `liftedOptNu c₃ β` satisfies `IsLiftedStationaryPt β (liftedOptNu c₃ β) c₃` for
$0 < \beta < 1$. -/
theorem isLiftedStationaryPt_liftedOptNu {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (c₃ : ℝ) :
    IsLiftedStationaryPt β (liftedOptNu c₃ β) c₃ :=
  (isLiftedStationaryPt_iff_millsRatio hβ₀ hβ₁ _ c₃).mpr
    (liftedMillsQuot_liftedOptNu hβ₀ hβ₁ c₃)

/-- For $0 < \beta < 1$, `IsLiftedStationaryPt β ν c₃` holds if and only if
$\nu = \text{liftedOptNu } c_3\ \beta$. -/
theorem isLiftedStationaryPt_iff_eq_liftedOptNu {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (c₃ ν : ℝ) :
    IsLiftedStationaryPt β ν c₃ ↔ ν = liftedOptNu c₃ β := by
  rw [isLiftedStationaryPt_iff_millsRatio hβ₀ hβ₁]
  change liftedMillsQuot (c₃ / √β) ν = β / (1 - β) ↔ ν = liftedOptNu c₃ β
  rw [← liftedMillsQuot_liftedOptNu hβ₀ hβ₁ c₃]
  exact (strictAnti_liftedMillsQuot (c₃ / √β)).injective.eq_iff

/-- Closed-form value of `liftedDualIntegral` at `ν = liftedOptNu c₃ β` for $0 < \beta < 1$. -/
theorem liftedDualIntegral_liftedOptNu {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (c₃ : ℝ) :
    liftedDualIntegral c₃ (liftedOptNu c₃ β) β =
      TauCeti.Real.erfc (-√2 * liftedOptNu c₃ β / 2) / (2 * (1 - β)) :=
  liftedDualIntegral_eq_of_isLiftedStationaryPt hβ₁
    (isLiftedStationaryPt_liftedOptNu hβ₀ hβ₁ c₃)

/-- `c₃ ↦ liftedOptNu c₃ β` is strictly increasing on $\mathbb{R}$ for $0 < \beta < 1$. -/
theorem strictMono_liftedOptNu_left {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    StrictMono (fun c₃ ↦ liftedOptNu c₃ β) := by
  intro c₁ c₂ hc
  have hlt :=
    sub_lt_sub_left (div_lt_div_of_pos_right hc (Real.sqrt_pos.mpr hβ₀)) (liftedOptNu c₁ β)
  have hq : liftedMillsQuot (c₂ / √β) (liftedOptNu c₂ β) <
      liftedMillsQuot (c₂ / √β) (liftedOptNu c₁ β) := by
    rw [liftedMillsQuot_liftedOptNu hβ₀ hβ₁ c₂, ← liftedMillsQuot_liftedOptNu hβ₀ hβ₁ c₁]
    exact div_lt_div_of_pos_right (strictAnti_millsRatio hlt) (millsRatio_pos _)
  by_contra hge
  exact hq.not_ge ((strictAnti_liftedMillsQuot (c₂ / √β)).antitone (not_lt.mp hge))

theorem erfc_sqrt_two_mul_erfInv {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    TauCeti.Real.erfc (√2 * (√2 * Real.erfInv (1 - 2 * β)) / 2) = 2 * β ∧
      TauCeti.Real.erfc (-√2 * (√2 * Real.erfInv (1 - 2 * β)) / 2) = 2 * (1 - β) ∧
      gaussianQ (√2 * Real.erfInv (1 - 2 * β)) = β := by
  have hmem : 1 - 2 * β ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have harg : √2 * (√2 * Real.erfInv (1 - 2 * β)) / 2 = Real.erfInv (1 - 2 * β) := by
    linear_combination (Real.erfInv (1 - 2 * β) / 2) * Real.sq_sqrt zero_le_two
  have herfc1 : TauCeti.Real.erfc (√2 * (√2 * Real.erfInv (1 - 2 * β)) / 2) = 2 * β := by
    rw [harg, TauCeti.Real.erfc_def, Real.erf_erfInv hmem]; ring
  have herfc2 : TauCeti.Real.erfc (-√2 * (√2 * Real.erfInv (1 - 2 * β)) / 2) = 2 * (1 - β) := by
    rw [show -√2 * (√2 * Real.erfInv (1 - 2 * β)) / 2 =
      -(√2 * (√2 * Real.erfInv (1 - 2 * β)) / 2) by ring, TauCeti.Real.erfc_neg, herfc1]; ring
  refine ⟨herfc1, herfc2, ?_⟩
  rw [← erfc_sqrt_two_mul_div_two, herfc1]; ring

/-- At $c_3 = 0$, `liftedOptNu 0 β` coincides with the plain quantile
$\sqrt{2}\,\mathrm{erfinv}(1 - 2\beta)$ for $0 < \beta < 1$. -/
theorem liftedOptNu_zero_left {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    liftedOptNu 0 β = √2 * Real.erfInv (1 - 2 * β) := by
  symm
  rw [← isLiftedStationaryPt_iff_eq_liftedOptNu hβ₀ hβ₁ 0, isLiftedStationaryPt_def]
  obtain ⟨h1, h2, -⟩ := erfc_sqrt_two_mul_erfInv hβ₀ hβ₁
  simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, one_mul, sub_zero, h1, h2]
  field_simp [(sub_pos.mpr hβ₁).ne']

/-- For $c_3 > 0$ and $0 < \beta < 1$, `liftedOptNu c₃ β` strictly exceeds the plain quantile
$\sqrt{2}\,\mathrm{erfinv}(1 - 2\beta)$. -/
theorem sqrt_two_mul_erfInv_lt_liftedOptNu {c₃ β : ℝ} (hc₃ : 0 < c₃) (hβ₀ : 0 < β)
    (hβ₁ : β < 1) : √2 * Real.erfInv (1 - 2 * β) < liftedOptNu c₃ β := by
  rw [← liftedOptNu_zero_left hβ₀ hβ₁]
  exact strictMono_liftedOptNu_left hβ₀ hβ₁ hc₃

/-- Partial derivative of `liftedSquareObjective` with respect to $\nu$ for $c_3 \in \mathbb{R}$
and $\beta > 0$. -/
theorem hasDerivAt_liftedSquareObjective_nu (c₃ : ℝ) {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    HasDerivAt (fun u ↦ liftedSquareObjective c₃ u β)
      ((2 / (c₃ * liftedDualIntegral c₃ ν β)) *
        deriv (fun u ↦ liftedDualIntegral c₃ u β) ν + 2 * √β) ν := by
  rw [funext (liftedSquareObjective_def c₃ · β), deriv_liftedDualIntegral_nu hβ c₃ ν]
  have hdlog := ((hasDerivAt_liftedDualIntegral_nu hβ c₃ ν).log
    (liftedDualIntegral_ne_zero c₃ ν β)).const_mul (2 / c₃)
  exact (((hasDerivAt_const ν (-c₃ / 2)).fun_add hdlog).fun_add
    (((hasDerivAt_id' ν).const_mul 2).mul_const √β)).congr_deriv (by ring)

private lemma deriv_liftedSquareObjective_nu_eq_quot {c₃ β : ℝ} (hc₃ : 0 < c₃) (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ν : ℝ) :
    deriv (fun u ↦ liftedSquareObjective c₃ u β) ν =
      2 * (1 - β) * millsRatio (-ν) /
        (√β * (millsRatio (-ν) + millsRatio (ν - c₃ / √β))) *
        (β / (1 - β) - liftedMillsQuot (c₃ / √β) ν) := by
  have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ₀).ne'
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  have hφ : gaussianPDFReal 0 1 ν ≠ 0 := (gaussianPDFReal_pos 0 1 ν one_ne_zero).ne'
  have hr : millsRatio (-ν) ≠ 0 := millsRatio_ne_zero (-ν)
  have hsum : millsRatio (-ν) + millsRatio (ν - c₃ / √β) ≠ 0 :=
    (add_pos (millsRatio_pos (-ν)) (millsRatio_pos _)).ne'
  rw [(hasDerivAt_liftedSquareObjective_nu c₃ hβ₀ ν).deriv,
    deriv_liftedDualIntegral_nu hβ₀ c₃ ν, liftedDualIntegral_eq_millsRatio hβ₀ c₃ ν]
  have herfc : Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
      TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) =
      2 * gaussianPDFReal 0 1 ν * millsRatio (ν - c₃ / √β) := by
    have hq := erfc_sqrt_two_mul_div_two (ν - c₃ / √β)
    rw [show TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) = 2 * gaussianQ (ν - c₃ / √β) by linarith,
      gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
      show Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          (2 * (millsRatio (ν - c₃ / √β) * gaussianPDFReal 0 1 (ν - c₃ / √β))) =
        2 * (Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
          gaussianPDFReal 0 1 (ν - c₃ / √β)) * millsRatio (ν - c₃ / √β) by ring,
      exp_lifted_mul_pdf_eq hβ₀]
  rw [show -c₃ * Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
      TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2) =
      -c₃ * (Real.exp (-c₃ * (2 * ν - c₃ / √β) / (2 * √β)) *
        TauCeti.Real.erfc (√2 * (ν - c₃ / √β) / 2)) by ring, herfc]
  dsimp only [liftedMillsQuot]
  set r₁ := millsRatio (ν - c₃ / √β)
  set r₂ := millsRatio (-ν)
  have hr₂ : r₂ ≠ 0 := hr
  have hrs : r₂ + r₁ ≠ 0 := hsum
  have hβ_eq : √β * √β = β := Real.mul_self_sqrt hβ₀.le
  calc (2 / (c₃ * (gaussianPDFReal 0 1 ν * (r₂ + r₁))) *
          (-c₃ * (2 * gaussianPDFReal 0 1 ν * r₁) / (2 * √β)) +
        2 * √β)
      = (-2 * r₁ / (√β * (r₂ + r₁)) + 2 * √β) := by
          field_simp [hc₃.ne', hφ, hrs, hsβ]
    _ = 2 * (1 - β) * r₂ / (√β * (r₂ + r₁)) * (β / (1 - β) - r₁ / r₂) := by
          field_simp [hsβ, h1β, hr₂, hrs]
          rw [Real.sq_sqrt hβ₀.le]
          ring

/-- Strict global optimality of `liftedOptNu c₃ β` for `ν ↦ liftedSquareObjective c₃ ν β` when
$c_3 > 0$ and $0 < \beta < 1$. -/
theorem liftedSquareObjective_liftedOptNu_lt {c₃ β ν : ℝ} (hc₃ : 0 < c₃) (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hν : ν ≠ liftedOptNu c₃ β) :
    liftedSquareObjective c₃ (liftedOptNu c₃ β) β < liftedSquareObjective c₃ ν β := by
  have hcont : Continuous (fun u ↦ liftedSquareObjective c₃ u β) :=
    Differentiable.continuous fun u ↦
      (hasDerivAt_liftedSquareObjective_nu c₃ hβ₀ u).differentiableAt
  have hpre : ∀ u : ℝ, 0 < 2 * (1 - β) * millsRatio (-u) /
      (√β * (millsRatio (-u) + millsRatio (u - c₃ / √β))) := fun u ↦ by
    have := sub_pos.mpr hβ₁; have := millsRatio_pos (-u)
    have := millsRatio_pos (u - c₃ / √β); positivity
  rcases lt_or_gt_of_ne hν with hlt | hgt
  · refine (strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn fun u hu ↦ ?_)
      hlt.le le_rfl hlt
    rw [interior_Iic, Set.mem_Iio] at hu
    rw [deriv_liftedSquareObjective_nu_eq_quot hc₃ hβ₀ hβ₁ u]
    exact mul_neg_of_pos_of_neg (hpre u) (sub_neg.mpr (by
      rw [← liftedMillsQuot_liftedOptNu hβ₀ hβ₁ c₃]; exact strictAnti_liftedMillsQuot _ hu))
  · refine (strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun u hu ↦ ?_)
      le_rfl hgt.le hgt
    rw [interior_Ici, Set.mem_Ioi] at hu
    rw [deriv_liftedSquareObjective_nu_eq_quot hc₃ hβ₀ hβ₁ u]
    exact mul_pos (hpre u) (sub_pos.mpr (by
      rw [← liftedMillsQuot_liftedOptNu hβ₀ hβ₁ c₃]; exact strictAnti_liftedMillsQuot _ hu))

/-- `liftedOptNu c₃ β` is a global minimizer of `ν ↦ liftedSquareObjective c₃ ν β` on $\mathbb{R}$
for $c_3 > 0$ and $0 < \beta < 1$. -/
theorem isMinOn_liftedSquareObjective_liftedOptNu {c₃ β : ℝ} (hc₃ : 0 < c₃) (hβ₀ : 0 < β)
    (hβ₁ : β < 1) :
    IsMinOn (fun ν ↦ liftedSquareObjective c₃ ν β) Set.univ (liftedOptNu c₃ β) := by
  intro ν _
  rcases eq_or_ne ν (liftedOptNu c₃ β) with rfl | hne
  · exact le_rfl
  · exact (liftedSquareObjective_liftedOptNu_lt hc₃ hβ₀ hβ₁ hne).le

/-- Auxiliary stationary coefficient $b(\beta, \nu)$ in the square-case lifted RDT system. -/
def liftedSquareCoeffB (β ν : ℝ) : ℝ :=
  4 * (1 - β) * Real.exp (-ν ^ 2 / 2) / (√(2 * β * Real.pi) * TauCeti.Real.erfc (-ν / √2)) -
    2 * √β * ν

/-- Defining formula for `liftedSquareCoeffB`. -/
theorem liftedSquareCoeffB_def (β ν : ℝ) :
    liftedSquareCoeffB β ν =
      4 * (1 - β) * Real.exp (-ν ^ 2 / 2) / (√(2 * β * Real.pi) * TauCeti.Real.erfc (-ν / √2)) -
        2 * √β * ν := by rfl

/-- Candidate optimal lifting parameter $\hat{c}_3(\beta, \nu)$ from solving the quadratic
$c_3$-stationarity condition. -/
def liftedSquareOptC₃ (β ν : ℝ) : ℝ :=
  (-liftedSquareCoeffB β ν +
      √((liftedSquareCoeffB β ν) ^ 2 +
        12 * Real.log (TauCeti.Real.erfc (-√2 * ν / 2) / (2 * (1 - β))))) / 3

/-- Defining formula for `liftedSquareOptC₃`. -/
theorem liftedSquareOptC₃_def (β ν : ℝ) :
    liftedSquareOptC₃ β ν =
      (-liftedSquareCoeffB β ν +
          √((liftedSquareCoeffB β ν) ^ 2 +
            12 * Real.log (TauCeti.Real.erfc (-√2 * ν / 2) / (2 * (1 - β))))) / 3 := by rfl

/-- Partial derivative of `liftedSquareObjective` with respect to $c_3$ at a $\nu$-stationary point
for $c_3 > 0$ and $0 < \beta < 1$. -/
theorem hasDerivAt_liftedSquareObjective_c₃_of_stationary {β ν c₃ : ℝ} (hc₃ : 0 < c₃)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hstat : IsLiftedStationaryPt β ν c₃) :
    HasDerivAt (fun c ↦ liftedSquareObjective c ν β)
      (3 / 2 -
        (2 / c₃ ^ 2) * Real.log (TauCeti.Real.erfc (-√2 * ν / 2) / (2 * (1 - β))) +
        liftedSquareCoeffB β ν / c₃) c₃ := by
  rw [funext (liftedSquareObjective_def · ν β)]
  have hI_eq := liftedDualIntegral_eq_of_isLiftedStationaryPt hβ₁ hstat
  have hdI := (hasDerivAt_liftedDualIntegral_c₃ hβ₀ c₃ ν).congr_deriv
    (by rw [← deriv_liftedDualIntegral_c₃ hβ₀ c₃ ν,
      deriv_liftedDualIntegral_c₃_of_isLiftedStationaryPt hβ₀ hβ₁ hstat])
  have hquot_d := ((hasDerivAt_const c₃ (2 : ℝ)).fun_div (hasDerivAt_id' c₃) hc₃.ne').fun_mul
    (hdI.log (liftedDualIntegral_ne_zero c₃ ν β))
  refine (((((hasDerivAt_id' c₃).fun_neg).div_const 2).fun_add hquot_d).fun_add
    (hasDerivAt_const c₃ (2 * ν * √β))).congr_deriv ?_
  rw [hI_eq, liftedSquareCoeffB_def, ← show -√2 * ν / 2 = -ν / √2 by
    rw [show -√2 * ν / 2 = -(√2 * ν / 2) by ring, sqrt_two_mul_div_two, neg_div]]
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  have herfc : TauCeti.Real.erfc (-√2 * ν / 2) ≠ 0 := (TauCeti.Real.erfc_pos _).ne'
  have hsp : √(2 * β * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  set E : ℝ := TauCeti.Real.erfc (-√2 * ν / 2)
  have hE : E ≠ 0 := herfc
  set L : ℝ := Real.log (E / (2 * (1 - β)))
  set R : ℝ := Real.exp (-ν ^ 2 / 2) / √(2 * β * Real.pi)
  have hcalc : (-(1 : ℝ) / 2 + ((0 * c₃ - 2 * 1) / c₃ ^ 2 * L +
      2 / c₃ * ((E / (2 * (1 - β)) * (c₃ - ν * √β) + R) / (E / (2 * (1 - β))))) + 0) =
      3 / 2 - 2 / c₃ ^ 2 * L + (4 * (1 - β) * Real.exp (-ν ^ 2 / 2) /
        (√(2 * β * Real.pi) * E) - 2 * √β * ν) / c₃ := by
    dsimp only [R]
    field_simp [hc₃.ne', h1β, hE, hsp]
    ring
  exact hcalc

/-- **Repaired Stationary Evaluation (Part (a))**: at any $c_3 > 0$, $0 < \beta < 1$, and $\nu$
satisfying `IsLiftedStationaryPt β ν c₃` and `c₃ = liftedSquareOptC₃ β ν`, the objective
simplifies to $c_3 + b + 2\nu\sqrt{\beta}$ and upper-bounds `liftedRdtSquareBound β`. -/
theorem liftedSquareObjective_eq_of_stationary {β ν c₃ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hc₃ : 0 < c₃) (hstat : IsLiftedStationaryPt β ν c₃)
    (hc₃_eq : c₃ = liftedSquareOptC₃ β ν) :
    liftedSquareObjective c₃ ν β = c₃ + liftedSquareCoeffB β ν + 2 * ν * √β ∧
      liftedRdtSquareBound β ≤ (1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β) := by
  set L : ℝ := Real.log (TauCeti.Real.erfc (-√2 * ν / 2) / (2 * (1 - β)))
  set b : ℝ := liftedSquareCoeffB β ν
  have hI_eq := liftedDualIntegral_eq_of_isLiftedStationaryPt hβ₁ hstat
  have hL_pos : 0 < L := by
    dsimp only [L]; rw [← hI_eq]; exact Real.log_pos (one_lt_liftedDualIntegral hc₃ hβ₀ ν)
  have hrad_eq : √(b ^ 2 + 12 * L) = 3 * c₃ + b := by
    rw [hc₃_eq, liftedSquareOptC₃_def]; dsimp only [b, L]; ring
  have hsq : (3 * c₃ + b) ^ 2 = b ^ 2 + 12 * L := by rw [← hrad_eq, Real.sq_sqrt (by positivity)]
  have h2L : (2 / c₃) * L = 3 * c₃ / 2 + b := by
    rw [div_mul_eq_mul_div, div_eq_iff hc₃.ne']; linarith
  have hobj : liftedSquareObjective c₃ ν β = c₃ + b + 2 * ν * √β := by
    rw [liftedSquareObjective_def, hI_eq]; dsimp only [L] at h2L; linarith
  refine ⟨hobj, ?_⟩
  rw [liftedRdtSquareBound_def, ← hobj]
  exact mul_le_mul_of_nonneg_left (csInf_le (bddBelow_image_liftedSquareObjective hβ₀ hβ₁)
    ⟨(c₃, ν), ⟨hc₃, trivial⟩, rfl⟩) (by positivity)

/-- **Necessary Conditions at an Interior Global Minimizer (Part (b))**: if $(c_3, \nu)$ with
$c_3 > 0$ minimizes `liftedSquareObjective · · β` on $(0, \infty) \times \mathbb{R}$
($0 < \beta < 1$), then `IsLiftedStationaryPt β ν c₃`, `c₃ = liftedSquareOptC₃ β ν`, and
`liftedRdtSquareBound β = (1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β)`. -/
theorem stationary_and_liftedRdtSquareBound_eq_of_isMinOn {β c₃ ν : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hc₃ : 0 < c₃)
    (hmin : IsMinOn (fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 β)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (c₃, ν)) :
    IsLiftedStationaryPt β ν c₃ ∧
      c₃ = liftedSquareOptC₃ β ν ∧
      liftedRdtSquareBound β = (1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β) := by
  have hstat : IsLiftedStationaryPt β ν c₃ := by
    rw [isLiftedStationaryPt_iff_eq_liftedOptNu hβ₀ hβ₁]
    by_contra hne
    have hlt := liftedSquareObjective_liftedOptNu_lt hc₃ hβ₀ hβ₁ hne
    have hmem : (c₃, liftedOptNu c₃ β) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ := ⟨hc₃, trivial⟩
    exact hlt.not_ge (hmin hmem)
  have hloc_c : IsLocalMin (fun c ↦ liftedSquareObjective c ν β) c₃ := by
    filter_upwards [Ioi_mem_nhds hc₃] with c hc
    have hmem : (c, ν) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ := ⟨hc, trivial⟩
    exact hmin hmem
  have hd0 : deriv (fun c ↦ liftedSquareObjective c ν β) c₃ = 0 := hloc_c.deriv_eq_zero
  rw [(hasDerivAt_liftedSquareObjective_c₃_of_stationary hc₃ hβ₀ hβ₁ hstat).deriv] at hd0
  set L : ℝ := Real.log (TauCeti.Real.erfc (-√2 * ν / 2) / (2 * (1 - β)))
  set b : ℝ := liftedSquareCoeffB β ν
  have hL_pos : 0 < L := by
    change 0 < Real.log (TauCeti.Real.erfc (-√2 * ν / 2) / (2 * (1 - β)))
    rw [← liftedDualIntegral_eq_of_isLiftedStationaryPt hβ₁ hstat]
    exact Real.log_pos (one_lt_liftedDualIntegral hc₃ hβ₀ ν)
  have hquad : 3 * c₃ ^ 2 + 2 * b * c₃ - 4 * L = 0 := by
    have hmul := congrArg (fun x ↦ 2 * c₃ ^ 2 * x) hd0
    rw [mul_zero] at hmul; field_simp [hc₃.ne'] at hmul; linarith
  have h3cb_pos : 0 < 3 * c₃ + b := by
    have hpos2 : 0 < c₃ * (3 * c₃ + 2 * b) := by linarith
    linarith [(mul_pos_iff_of_pos_left hc₃).mp hpos2]
  have hc₃_eq : c₃ = liftedSquareOptC₃ β ν := by
    rw [liftedSquareOptC₃_def]
    rw [show (liftedSquareCoeffB β ν) ^ 2 +
        12 * Real.log (TauCeti.Real.erfc (-√2 * ν / 2) / (2 * (1 - β))) = (3 * c₃ + b) ^ 2 by
      change b ^ 2 + 12 * L = (3 * c₃ + b) ^ 2; linarith, Real.sqrt_sq h3cb_pos.le]
    change c₃ = (-b + (3 * c₃ + b)) / 3
    ring
  obtain ⟨hobj, hbound_le⟩ := liftedSquareObjective_eq_of_stationary hβ₀ hβ₁ hc₃ hstat hc₃_eq
  refine ⟨hstat, hc₃_eq, le_antisymm hbound_le ?_⟩
  rw [liftedRdtSquareBound_def, ← hobj]
  refine mul_le_mul_of_nonneg_left
    (le_csInf ⟨_, ⟨(c₃, ν), ⟨hc₃, trivial⟩, rfl⟩⟩ fun _ ⟨⟨c', ν'⟩, hp, hr⟩ ↦ by
      rw [← hr]; exact hmin hp)
    (by positivity)

private lemma tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have hneg2 : Tendsto (fun z : ℝ ↦ z ^ 2) atBot atTop :=
    ((tendsto_pow_atTop (n := 2) two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun z ↦ by
      simp
  have hlim : Tendsto (fun z : ℝ ↦ -z ^ 2 / 2) atBot atBot :=
    (tendsto_neg_atTop_atBot.comp (hneg2.atTop_div_const two_pos)).congr fun z ↦ by
      simp only [Function.comp_def]; ring
  have h1 := (Real.tendsto_exp_atBot.comp hlim).const_mul (√(2 * Real.pi))⁻¹
  rw [mul_zero] at h1
  exact h1.congr fun z ↦ by
    simp only [Function.comp_def]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(z ^ 2 / 2) = -z ^ 2 / 2 by ring]

private lemma integral_neg_min_gaussianReal (ν : ℝ) :
    ∫ z, -min (z + ν) 0 ∂(gaussianReal 0 1) = gaussianPDFReal 0 1 ν - ν * gaussianQ ν := by
  have hint_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) := by
    simpa using TauCeti.Probability.gaussian_x_exp_integrable 0
  have hint : Integrable (fun z : ℝ ↦ -min (z + ν) 0) (gaussianReal 0 1) := by
    refine (hint_id.norm.add (integrable_const |ν|)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_total (z + ν) 0 with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]; linarith [neg_abs_le z, neg_abs_le ν]
    · rw [min_eq_right h, neg_zero, abs_zero]; positivity
  have hint_leb : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (-min (z + ν) 0)) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp hint
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [← integral_add_compl measurableSet_Iic hint_leb, Set.compl_Iic]
  · have hright : (∫ z in Set.Ioi (-ν), gaussianPDFReal 0 1 z * (-min (z + ν) 0)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
        rw [min_eq_right (by linarith [Set.mem_Ioi.mp hz]), neg_zero, mul_zero]
    rw [hright, add_zero]
    let F : ℝ → ℝ := fun z ↦ gaussianPDFReal 0 1 z - ν * cdf (gaussianReal 0 1) z
    have hdF : ∀ z ∈ Set.Iic (-ν), HasDerivAt F (gaussianPDFReal 0 1 z * (-z - ν)) z :=
      fun z _ ↦ by
        have hc := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).const_mul ν
        refine ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).fun_sub hc).congr_deriv ?_
        simp only [sub_zero, NNReal.coe_one, div_one]; ring
    have hbot : Tendsto F atBot (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using tendsto_gaussianPDFReal_zero_one_atBot.sub
        ((tendsto_cdf_atBot (gaussianReal 0 1)).const_mul ν)
    have hint_on : IntegrableOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (-z - ν)) (Set.Iic (-ν)) :=
      hint_leb.integrableOn.congr_fun (fun z hz ↦ by
        dsimp only; rw [min_eq_left (by linarith [Set.mem_Iic.mp hz])]; ring) measurableSet_Iic
    have hIic := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hdF hint_on hbot
    have hcongr : Set.EqOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (-min (z + ν) 0))
        (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (-z - ν)) (Set.Iic (-ν)) := fun z hz ↦ by
      dsimp only; rw [min_eq_left (by linarith [Set.mem_Iic.mp hz])]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, hIic]
    dsimp only [F]
    rw [TauCeti.Probability.gaussianPDFReal_zero_neg, ← gaussianQ_eq_cdf_neg]
    simp only [sub_zero]

lemma plain_dual_formula {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    let ν₀ := √2 * Real.erfInv (1 - 2 * β)
    (2 / √β) * (gaussianPDFReal 0 1 ν₀ - ν₀ * gaussianQ ν₀) + 2 * ν₀ * √β =
      √(2 / (Real.pi * β)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by
  intro ν₀
  obtain ⟨-, -, hq⟩ := erfc_sqrt_two_mul_erfInv hβ₀ hβ₁
  rw [hq, TauCeti.Probability.gaussianPDFReal_zero_one,
    show ν₀ ^ 2 / 2 = (Real.erfInv (1 - 2 * β)) ^ 2 by
      dsimp only [ν₀]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring,
    show (2 / √β) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) -
        ν₀ * β) + 2 * ν₀ * √β =
      2 / (√β * √(2 * Real.pi)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) +
        2 * ν₀ * (√β - β / √β) by ring,
    Real.div_sqrt, sub_self, mul_zero, add_zero]
  congr 1
  rw [← Real.sqrt_mul hβ₀.le, show β * (2 * Real.pi) = 2 * (Real.pi * β) by ring,
    Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsπ : √(Real.pi * β) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hβ₀)).ne'
  rw [div_eq_div_iff (mul_ne_zero hs2 hsπ) hsπ]
  linear_combination (Real.sq_sqrt zero_le_two).symm * √(Real.pi * β)

lemma plain_dual_div_beta_eq {β : ℝ} (hβ : 0 < β) :
    (1 / β) * (√(2 / (Real.pi * β)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2)) =
      √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by
  rw [← mul_assoc]; congr 1
  rw [one_div_mul_eq_div, Real.sqrt_div zero_le_two, Real.sqrt_div zero_le_two,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
    show β ^ 3 = β ^ 2 * β by ring, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
  field_simp [hβ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hβ).ne']

private lemma tendsto_liftedSquareObjective_atZero {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    let ν₀ := √2 * Real.erfInv (1 - 2 * β)
    Tendsto (fun c ↦ liftedSquareObjective c ν₀ β) (𝓝[>] 0)
      (𝓝 (√(2 / (Real.pi * β)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2))) := by
  intro ν₀
  have hd_I : HasDerivAt (fun c ↦ liftedDualIntegral c ν₀ β)
      ((gaussianPDFReal 0 1 ν₀ - ν₀ * gaussianQ ν₀) / √β) 0 := by
    refine (hasDerivAt_liftedDualIntegral_c₃ hβ₀ 0 ν₀).congr_deriv ?_
    simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, one_mul, sub_zero, zero_sub]
    rw [show TauCeti.Real.erfc (√2 * ν₀ / 2) * -(ν₀ / √β) / 2 =
        -(ν₀ / √β) * (TauCeti.Real.erfc (√2 * ν₀ / 2) / 2) by ring,
      erfc_sqrt_two_mul_div_two, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hrad : √(2 * β * Real.pi) = √β * √(2 * Real.pi) := by
      rw [show 2 * β * Real.pi = β * (2 * Real.pi) by ring, Real.sqrt_mul hβ₀.le]
    rw [hrad, show -(ν₀ ^ 2 / 2) = -ν₀ ^ 2 / 2 by ring]
    field_simp [(Real.sqrt_pos.mpr hβ₀).ne',
      (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']; ring
  have hd_log : HasDerivAt (fun c ↦ Real.log (liftedDualIntegral c ν₀ β))
      ((gaussianPDFReal 0 1 ν₀ - ν₀ * gaussianQ ν₀) / √β) 0 := by
    simpa only [liftedDualIntegral_zero_left, div_one] using
      hd_I.log (liftedDualIntegral_ne_zero 0 ν₀ β)
  have hlim : Tendsto (fun c ↦ Real.log (liftedDualIntegral c ν₀ β) / c) (𝓝[>] 0)
      (𝓝 ((gaussianPDFReal 0 1 ν₀ - ν₀ * gaussianQ ν₀) / √β)) := by
    refine (hd_log.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun x hx ↦
      (Set.mem_Ioi.mp hx).ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c _
    simp only [liftedDualIntegral_zero_left, Real.log_one, zero_add, sub_zero, smul_eq_mul,
      div_eq_inv_mul]
  have h1 : Tendsto (fun c : ℝ ↦ -c / 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (-0 / 2 : ℝ) = 0 := by ring
    exact ((continuous_id.neg.div_const 2).tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds
  have hsum := ((h1.add (hlim.const_mul 2)).add (tendsto_const_nhds (x := 2 * ν₀ * √β)))
  rw [zero_add, ← mul_div_assoc 2] at hsum
  have hsum2 : Tendsto (fun c ↦ -c / 2 + 2 * (Real.log (liftedDualIntegral c ν₀ β) / c) +
      2 * ν₀ * √β) (𝓝[>] 0)
      (𝓝 (√(2 / (Real.pi * β)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2))) := by
    rw [← plain_dual_formula hβ₀ hβ₁]
    convert hsum using 2
    ring
  exact hsum2.congr fun c ↦ by rw [liftedSquareObjective_def]; ring

private lemma plain_dual_le_liftedSquareObjective_zero {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (ν : ℝ) :
    √(2 / (Real.pi * β)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) ≤
      (2 / √β) * (gaussianPDFReal 0 1 ν - ν * gaussianQ ν) + 2 * ν * √β := by
  set P : ℝ → ℝ := fun u ↦ (2 / √β) * (gaussianPDFReal 0 1 u - u * gaussianQ u) + 2 * u * √β
  have hcont : Continuous P := by dsimp only [P]; fun_prop
  have hd : ∀ u : ℝ, HasDerivAt P ((2 / √β) * (β - gaussianQ u)) u := fun u ↦ by
    have hpdf : HasDerivAt (fun x ↦ gaussianPDFReal 0 1 x) (-u * gaussianPDFReal 0 1 u) u := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 u
    have hq := (hasDerivAt_id' u).fun_mul (hasDerivAt_gaussianQ u)
    refine (((hpdf.fun_sub hq).const_mul (2 / √β)).fun_add
      (((hasDerivAt_id' u).const_mul 2).mul_const √β)).congr_deriv ?_
    have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ₀).ne'
    have h2b : 2 * √β = (2 / √β) * β := by
      rw [div_mul_eq_mul_div, eq_div_iff hsβ]
      linear_combination 2 * Real.sq_sqrt hβ₀.le
    rw [show 2 / √β * (-u * gaussianPDFReal 0 1 u -
        (1 * gaussianQ u + u * -gaussianPDFReal 0 1 u)) + 2 * 1 * √β =
      -(2 / √β) * gaussianQ u + 2 * √β by ring, h2b]
    ring
  set ν₀ := √2 * Real.erfInv (1 - 2 * β)
  obtain ⟨-, -, hq0⟩ := erfc_sqrt_two_mul_erfInv hβ₀ hβ₁
  rw [← plain_dual_formula hβ₀ hβ₁]
  rcases le_total ν ν₀ with hle | hge
  · refine (antitoneOn_of_deriv_nonpos (convex_Iic ν₀) hcont.continuousOn
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_) hle le_rfl hle
    rw [interior_Iic, Set.mem_Iio] at hu; rw [(hd u).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by rw [← hq0]; exact (strictAnti_gaussianQ hu).le))
  · refine (monotoneOn_of_deriv_nonneg (convex_Ici ν₀) hcont.continuousOn
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_) le_rfl hge hge
    rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hd u).deriv]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (by rw [← hq0]; exact (strictAnti_gaussianQ hu).le))

lemma plain_dual_sub_half_c₃_le_liftedSquareObjective {β c₃ : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hc₃ : 0 < c₃) (ν : ℝ) :
    √(2 / (Real.pi * β)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) - c₃ / 2 ≤
      liftedSquareObjective c₃ ν β := by
  have hlin : (2 / √β) * (gaussianPDFReal 0 1 ν - ν * gaussianQ ν) ≤
      (2 / c₃) * Real.log (liftedDualIntegral c₃ ν β) := by
    rw [← integral_neg_min_gaussianReal ν, ← integral_exp_neg_min_gaussianReal hβ₀ c₃ ν]
    have hint1 : Integrable (fun z : ℝ ↦ c₃ * (-(1 / √β) * min (z + ν) 0)) (gaussianReal 0 1) := by
      have hint_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) := by
        simpa using TauCeti.Probability.gaussian_x_exp_integrable 0
      refine (((hint_id.norm.add (integrable_const |ν|))).const_mul (c₃ / √β)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs,
        show c₃ * (-(1 / √β) * min (z + ν) 0) = (c₃ / √β) * (-min (z + ν) 0) by ring,
        abs_mul, abs_of_nonneg (div_nonneg hc₃.le (Real.sqrt_nonneg β))]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hc₃.le (Real.sqrt_nonneg β))
      simp only [Pi.add_apply, norm_eq_abs]
      rcases le_total (z + ν) 0 with h | h
      · rw [min_eq_left h, abs_of_nonneg (by linarith)]; linarith [neg_abs_le z, neg_abs_le ν]
      · rw [min_eq_right h, neg_zero, abs_zero]; positivity
    have hjensen := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ trivial) hint1
      (by simpa [Function.comp_def] using integrable_exp_neg_min_gaussianReal hβ₀ c₃ ν)
    have hlog := Real.log_le_log (Real.exp_pos _) hjensen
    rw [Real.log_exp, show ∫ z, c₃ * (-(1 / √β) * min (z + ν) 0) ∂(gaussianReal 0 1) =
      (c₃ / √β) * ∫ z, -min (z + ν) 0 ∂(gaussianReal 0 1) by
        rw [← integral_const_mul]; congr 1; ext z; ring] at hlog
    refine le_trans (le_of_eq (by field_simp [hc₃.ne']))
      (mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_two hc₃.le))
  rw [liftedSquareObjective_def]; linarith [plain_dual_le_liftedSquareObjective_zero hβ₀ hβ₁ ν]

/-- Pointwise Jensen lower bound: for any $0 < \beta < 1$, `liftedRdtSquareBound β` is at most the
plain RDT bound $\sqrt{2 / (\pi \beta^3)} \exp(-(\mathrm{erfinv}(1 - 2\beta))^2)$ via
$c_3 \to 0^+$. -/
theorem liftedRdtSquareBound_le_plain {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    liftedRdtSquareBound β ≤
      √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by
  rw [← plain_dual_div_beta_eq hβ₀, liftedRdtSquareBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set ν₀ := √2 * Real.erfInv (1 - 2 * β)
  refine ge_of_tendsto (tendsto_liftedSquareObjective_atZero hβ₀ hβ₁) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact csInf_le (bddBelow_image_liftedSquareObjective hβ₀ hβ₁) ⟨(c, ν₀), ⟨hc, trivial⟩, rfl⟩

end Papers.arxiv_2609_18312

end
