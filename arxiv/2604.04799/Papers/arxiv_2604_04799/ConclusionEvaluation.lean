module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a
   $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper", arXiv:2604.04799,
   https://arxiv.org/abs/2604.04799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ClassicalValues
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ModularTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Transform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2604_04799.GosperTheorem
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Joyce–Zucker Special Values, Campbell–Levrie's Identity, and Conclusion Evaluation

This module formalizes the special-value hypergeometric identities from Section 2 and the new
evaluation at $z = -1/3$ from Section 4 of Hakimoglu-Brown (`arXiv:2604.04799v2`) under standard
Lean axioms:

1. **Cyclotomic Beta evaluation and Joyce–Zucker values**: proves
   ${}_2F_1(1/2, 1/3; 5/6; 1/4) = 2^{5/3} / 3$
   (`hypergeometric_half_one_third_five_sixths_quarter`) and deduces `joyce_zucker_125_div_128`
   and `joyce_zucker_25_div_27`.
2. **Campbell–Levrie's closed form**: proves
   ${}_2F_1(1/2, 2/3; 1/6; 1/4) = \frac{4}{3} 2^{1/3}$ (`campbell_levrie_hypergeometric_quarter`)
   via a regularized hypergeometric Wronskian identity on $(-1, 1)$ and `theorem_gosper_real`.
3. **Section 4 evaluation**: proves `conclusion_hypergeometric_neg_one_third` (along with the
   companion strict disequality `conclusion_printed_formula_ne`).

## Main declarations

* `Papers.«arxiv-2604.04799».hypergeometric_half_one_third_five_sixths_quarter`
* `Papers.«arxiv-2604.04799».joyce_zucker_125_div_128`
* `Papers.«arxiv-2604.04799».joyce_zucker_25_div_27`
* `Papers.«arxiv-2604.04799».campbell_levrie_hypergeometric_quarter`
* `Papers.«arxiv-2604.04799».conclusion_hypergeometric_neg_one_third`
* `Papers.«arxiv-2604.04799».conclusion_printed_formula_ne`

## Source correspondence

* `main.tex` (`arXiv:2604.04799v2`, Sections 2 and 4):
  - Eq. (12) (`\label{CLclosed}`, L217–223): `campbell_levrie_hypergeometric_quarter`.
  - Subsection 2.1 (`\label{subsecJZ}`, L243–252): `joyce_zucker_25_div_27`,
    `joyce_zucker_125_div_128`, `hypergeometric_half_one_third_five_sixths_quarter`.
  - Section 4 Conclusion display (L421–427): `conclusion_hypergeometric_neg_one_third`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04799

open Filter Finset MeasureTheory Polynomial Set
open scoped Interval Nat Topology

/-! ### 1. Cyclotomic Beta Evaluation of ${}_2F_1(1/2, 1/3; 5/6; 1/4)$ -/

private lemma hasDerivAt_subst_four_mul {u : ℝ} (hu : u ≠ -1) :
    HasDerivAt (fun x : ℝ ↦ 4 * x / (1 + x) ^ 2) (4 * (1 - u) / (1 + u) ^ 3) u := by
  have h1u : 1 + u ≠ 0 := fun h ↦ hu (by linarith)
  have hnum : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 u := by
    simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + u)) u := by
    simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).fun_pow 2
  refine (hnum.fun_div hden (pow_ne_zero 2 h1u)).congr_deriv ?_
  field_simp [h1u]; ring

private lemma subst_integrand_half_one_third {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let t := 4 * u / (1 + u) ^ 2
    (t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-2 / 3 : ℝ) * (1 - t / 4) ^ (-1 / 3 : ℝ)) *
        (4 * (1 - u) / (1 + u) ^ 3) =
      2 * (u ^ (-1 / 2 : ℝ) * (1 - u ^ 3) ^ (-1 / 3 : ℝ)) := by
  intro t
  have h1u : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hcyc : 0 < 1 + u + u ^ 2 := by nlinarith
  have h4_inv : (4 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have ht_rpow : t ^ (-1 / 2 : ℝ) = (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) * (1 + u) := by
    dsimp [t]; rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hu0.le, h4_inv, ← Real.rpow_natCast (1 + u) 2,
      ← Real.rpow_mul h1u.le, show (2 : ℕ) * (-1 / 2 : ℝ) = -1 by push_cast; ring,
      Real.rpow_neg_one, div_inv_eq_mul]
  have h1mt_rpow : (1 - t) ^ (-2 / 3 : ℝ) = (1 - u) ^ (-4 / 3 : ℝ) * (1 + u) ^ (4 / 3 : ℝ) := by
    rw [show 1 - t = (1 - u) ^ 2 / (1 + u) ^ 2 by dsimp [t]; field_simp [h1u.ne']; ring,
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (1 - u) 2,
      ← Real.rpow_mul h1mu.le, ← Real.rpow_natCast (1 + u) 2, ← Real.rpow_mul h1u.le,
      show (2 : ℕ) * (-2 / 3 : ℝ) = -(4 / 3 : ℝ) by push_cast; ring, Real.rpow_neg h1u.le,
      div_inv_eq_mul, show -(4 / 3 : ℝ) = -4 / 3 by ring]
  have h1mt4_rpow :
      (1 - t / 4) ^ (-1 / 3 : ℝ) = (1 + u + u ^ 2) ^ (-1 / 3 : ℝ) * (1 + u) ^ (2 / 3 : ℝ) := by
    rw [show 1 - t / 4 = (1 + u + u ^ 2) / (1 + u) ^ 2 by dsimp [t]; field_simp [h1u.ne']; ring,
      Real.div_rpow hcyc.le (by positivity), ← Real.rpow_natCast (1 + u) 2,
      ← Real.rpow_mul h1u.le, show (2 : ℕ) * (-1 / 3 : ℝ) = -(2 / 3 : ℝ) by push_cast; ring,
      Real.rpow_neg h1u.le, div_inv_eq_mul]
  have hpow1u : (1 + u) * (1 + u) ^ (4 / 3 : ℝ) * (1 + u) ^ (2 / 3 : ℝ) = (1 + u) ^ 3 := by
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (1 + u)]
    rw [← Real.rpow_add h1u, ← Real.rpow_add h1u,
      show (1 : ℝ) + 4 / 3 + 2 / 3 = (3 : ℕ) by push_cast; ring, Real.rpow_natCast]
  have hpow_cyc : (1 - u) ^ (-4 / 3 : ℝ) * (1 - u) * (1 + u + u ^ 2) ^ (-1 / 3 : ℝ) =
      (1 - u ^ 3) ^ (-1 / 3 : ℝ) := by
    have h1 : (1 - u) ^ (-4 / 3 : ℝ) * (1 - u) = (1 - u) ^ (-1 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 - u)]
      rw [← Real.rpow_add h1mu]; congr 1; ring
    rw [h1, ← Real.mul_rpow h1mu.le hcyc.le, show (1 - u) * (1 + u + u ^ 2) = 1 - u ^ 3 by ring]
  rw [ht_rpow, h1mt_rpow, h1mt4_rpow]
  calc
    (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) * (1 + u) *
        ((1 - u) ^ (-4 / 3 : ℝ) * (1 + u) ^ (4 / 3 : ℝ)) *
        ((1 + u + u ^ 2) ^ (-1 / 3 : ℝ) * (1 + u) ^ (2 / 3 : ℝ)) * (4 * (1 - u) / (1 + u) ^ 3)
      = 2 * u ^ (-1 / 2 : ℝ) *
          ((1 - u) ^ (-4 / 3 : ℝ) * (1 - u) * (1 + u + u ^ 2) ^ (-1 / 3 : ℝ)) *
          ((1 + u) * (1 + u) ^ (4 / 3 : ℝ) * (1 + u) ^ (2 / 3 : ℝ)) / (1 + u) ^ 3 := by ring
    _ = 2 * (u ^ (-1 / 2 : ℝ) * (1 - u ^ 3) ^ (-1 / 3 : ℝ)) := by
        rw [hpow_cyc, hpow1u, mul_div_cancel_right₀ _ (pow_ne_zero 3 h1u.ne')]; ring

private lemma integral_half_one_third_euler :
    ∫ t in (0 : ℝ)..1,
        t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-2 / 3 : ℝ) * (1 - t / 4) ^ (-1 / 3 : ℝ) =
      (2 / 3 : ℝ) * ProbabilityTheory.beta (1 / 6) (2 / 3) := by
  let f : ℝ → ℝ := fun u ↦ 4 * u / (1 + u) ^ 2
  let f' : ℝ → ℝ := fun u ↦ 4 * (1 - u) / (1 + u) ^ 3
  let g : ℝ → ℝ := fun t ↦
    t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-2 / 3 : ℝ) * (1 - t / 4) ^ (-1 / 3 : ℝ)
  have hf_cont : ContinuousOn f [[0, 1]] :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; exact pow_ne_zero 2 (by linarith [hu.1])
  have hf_deriv : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt f (f' u) u := fun u hu ↦ by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    exact hasDerivAt_subst_four_mul (fun h ↦ by linarith [hu.1])
  have hf_nonneg : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max 0 1), 0 ≤ f' u := fun u hu ↦ by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    exact div_nonneg (by linarith [hu.2]) (pow_nonneg (by linarith [hu.1]) 3)
  have hcov1 :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hf_cont hf_deriv hf_nonneg
  rw [show f 0 = 0 by simp [f], show f 1 = 1 by norm_num [f] ] at hcov1
  have hcompl : ({1} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 1
  have hstep1 : ∫ t in (0 : ℝ)..1, g t =
      2 * ∫ u in (0 : ℝ)..1, u ^ (-1 / 2 : ℝ) * (1 - u ^ 3) ^ (-1 / 3 : ℝ) := by
    rw [← hcov1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hcompl] with u hu1 huIoc
    rw [Set.uIoc_of_le zero_le_one] at huIoc
    exact subst_integrand_half_one_third huIoc.1 (lt_of_le_of_ne huIoc.2 hu1)
  let k : ℝ → ℝ := fun v ↦ (1 / 3 : ℝ) * (v ^ (1 / 6 - 1 : ℝ) * (1 - v) ^ (2 / 3 - 1 : ℝ))
  have hk_int : ∫ v in (0 : ℝ)..1, k v =
      (1 / 3 : ℝ) * ProbabilityTheory.beta (1 / 6) (2 / 3) := by
    dsimp [k]; rw [intervalIntegral.integral_const_mul,
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)]
  have hcov2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (g := k)
    (f := fun u : ℝ ↦ u ^ 3) (f' := fun u : ℝ ↦ 3 * u ^ 2) (by fun_prop)
    (fun u _ ↦ by simpa using hasDerivAt_pow 3 u) (fun u _ ↦ by positivity)
  simp only [zero_pow (by decide : 3 ≠ 0), one_pow] at hcov2
  have hstep2 : ∫ u in (0 : ℝ)..1, u ^ (-1 / 2 : ℝ) * (1 - u ^ 3) ^ (-1 / 3 : ℝ) =
      (1 / 3 : ℝ) * ProbabilityTheory.beta (1 / 6) (2 / 3) := by
    rw [← hk_int, ← hcov2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hcompl] with u _ huIoc
    rw [Set.uIoc_of_le zero_le_one] at huIoc
    have hp : (u ^ 3) ^ (1 / 6 - 1 : ℝ) * u ^ 2 = u ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul huIoc.1.le, ← Real.rpow_natCast u 2,
        ← Real.rpow_add huIoc.1]; congr 1; push_cast; ring
    dsimp [k]; rw [show (2 / 3 - 1 : ℝ) = -1 / 3 by ring]
    linear_combination -(1 - u ^ 3) ^ (-1 / 3 : ℝ) * hp
  dsimp [g] at hstep1; rw [hstep1, hstep2]; ring

/-- Algebraic evaluation of `₂F₁(1/2, 1/3; 5/6; 1/4)` via Euler's integral and cyclotomic
Beta reduction. -/
theorem hypergeometric_half_one_third_five_sixths_quarter :
    ₂F₁ (1 / 2 : ℝ) (1 / 3) (5 / 6) (1 / 4) = (2 : ℝ) ^ (5 / 3 : ℝ) / 3 := by
  rw [ordinaryHypergeometric_symm (1 / 2 : ℝ) (1 / 3),
    Real.ordinaryHypergeometric_eq_euler_integral_right
      (a := 1 / 3) (b := 1 / 2) (c := 5 / 6) (x := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)]
  have hint_eq :
      (∫ t in (0 : ℝ)..1, t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((5 / 6 : ℝ) - 1 / 2 - 1) *
          (1 - (1 / 4 : ℝ) * t) ^ (-(1 / 3 : ℝ))) =
        ∫ t in (0 : ℝ)..1,
          t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-2 / 3 : ℝ) * (1 - t / 4) ^ (-1 / 3 : ℝ) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring, show (5 / 6 : ℝ) - 1 / 2 - 1 = -2 / 3 by ring,
        show -(1 / 3 : ℝ) = -1 / 3 by ring, show (1 / 4 : ℝ) * t = t / 4 by ring]
  rw [hint_eq, show (5 / 6 : ℝ) - 1 / 2 = 1 / 3 by ring, integral_half_one_third_euler,
    ProbabilityTheory.beta, show (1 / 6 : ℝ) + 2 / 3 = 5 / 6 by ring, Real.Gamma_one_half_eq]
  have hdupl := Real.Gamma_mul_Gamma_add_half (1 / 6 : ℝ)
  rw [show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by ring, show 2 * (1 / 6 : ℝ) = 1 / 3 by ring,
    show 1 - (1 / 3 : ℝ) = 2 / 3 by ring] at hdupl
  have hpow2 : 2 * (2 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (5 / 3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [hdupl, ← hpow2]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 6)).ne',
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-! ### 2. Joyce and Zucker's Algebraic Special Values -/

/-- Joyce–Zucker algebraic evaluation `₂F₁(1/6, 1/2; 2/3; 125/128) = (4/3) * 2^(1/6)`. -/
theorem joyce_zucker_125_div_128 :
    ₂F₁ (1 / 6 : ℝ) (1 / 2) (2 / 3) (125 / 128) = 4 / 3 * (2 : ℝ) ^ (1 / 6 : ℝ) := by
  have h := Real.ordinaryHypergeometric_one_sixth_half_two_thirds_quartic
    (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show (1 / 2 : ℝ) * (2 + 1 / 2) ^ 3 / (1 + 2 * (1 / 2)) ^ 3 = 125 / 128 by norm_num,
    show 1 + 2 * (1 / 2 : ℝ) = 2 by norm_num, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
    hypergeometric_half_one_third_five_sixths_quarter, Real.sqrt_eq_rpow] at h
  rw [h]
  have hp1 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ) = (2 : ℝ) ^ (13 / 6 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hp2 : 4 * (2 : ℝ) ^ (1 / 6 : ℝ) = (2 : ℝ) ^ (13 / 6 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  linear_combination (1 / 3 : ℝ) * hp1 - (1 / 3 : ℝ) * hp2

/-- Joyce–Zucker algebraic evaluation `₂F₁(1/6, 1/3; 1/2; 25/27) = (3/4) * √3`. -/
theorem joyce_zucker_25_div_27 :
    ₂F₁ (1 / 6 : ℝ) (1 / 3) (1 / 2) (25 / 27) = 3 / 4 * Real.sqrt 3 := by
  set s := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_gt1 : 1 < s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_lt2 : s < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt (25 / 27) = 5 / (3 * s) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 5 / (3 * s))]
    congr 1; field_simp [hs_pos.ne']; linear_combination 225 * hs_sq
  have hzj := Real.ordinaryHypergeometric_zucker_joyce (1 / 6 : ℝ) (1 / 3)
    (fun n ↦ by positivity) (by norm_num : (0 : ℝ) ≤ 25 / 27) (by norm_num : (25 / 27 : ℝ) < 1)
  rw [show (1 / 6 : ℝ) + 1 / 3 + 1 / 2 = 1 by ring, show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by ring,
    show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by ring, show 2 * (1 / 6 : ℝ) = 1 / 3 by ring,
    show 2 * (1 / 3 : ℝ) = 2 / 3 by ring, hsqrt] at hzj
  have hdeg1 := Real.ordinaryHypergeometric_one_third_two_thirds_one_deg2
    (q := 2 - s) ⟨by linarith, by linarith⟩
  have hq1_l : (2 - s) * (3 - (2 - s)) ^ 2 / 4 = 1 / 2 := by linear_combination -(s / 4) * hs_sq
  have hq1_r : (2 - s) ^ 2 * (3 - (2 - s)) / (2 * (2 - (2 - s)) ^ 3) = (1 - 5 / (3 * s)) / 2 := by
    rw [show 2 - (2 - s) = s by ring]; field_simp [hs_pos.ne']; linear_combination -4 * hs_sq
  rw [hq1_l, hq1_r, show 2 - (2 - s) = s by ring] at hdeg1
  have hval1 : ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 ((1 - 5 / (3 * s)) / 2) =
      (s / 2) * ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 (1 / 2) := by
    calc ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 ((1 - 5 / (3 * s)) / 2)
      _ = (s / 2) * ((2 / s) * ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 ((1 - 5 / (3 * s)) / 2)) := by
            field_simp [hs_pos.ne']
      _ = (s / 2) * ₂F₁ (1 / 3 : ℝ) (2 / 3) 1 (1 / 2) := by rw [← hdeg1]
  have hdeg2 := Real.ordinaryHypergeometric_one_third_two_thirds_one_deg2 (q := 2 - 2 / s)
    ⟨by linarith [(div_lt_iff₀ hs_pos).mpr (by linarith : (2 : ℝ) < 2 * s)],
      by linarith [(one_lt_div hs_pos).mpr hs_lt2]⟩
  have hq2_l : (2 - 2 / s) * (3 - (2 - 2 / s)) ^ 2 / 4 = (1 + 5 / (3 * s)) / 2 := by
    field_simp [hs_pos.ne']; linear_combination 16 * hs_sq
  have hq2_r : (2 - 2 / s) ^ 2 * (3 - (2 - 2 / s)) / (2 * (2 - (2 - 2 / s)) ^ 3) = 1 / 2 := by
    rw [show 2 - (2 - 2 / s) = 2 / s by ring]
    field_simp [hs_pos.ne']; linear_combination s * hs_sq
  rw [hq2_l, hq2_r, show 2 / (2 - (2 - 2 / s)) = s by field_simp [hs_pos.ne']; ring] at hdeg2
  have hg2 := Real.ordinaryHypergeometric_gauss_second (1 / 3 : ℝ) (2 / 3) (fun n ↦ by positivity)
  rw [show ((1 / 3 : ℝ) + 2 / 3 + 1) / 2 = 1 by ring, show ((1 / 3 : ℝ) + 1) / 2 = 2 / 3 by ring,
    show ((2 / 3 : ℝ) + 1) / 2 = 5 / 6 by ring] at hg2
  rw [hval1, hdeg2, hg2] at hzj
  set C := Real.Gamma (1 / 2) * Real.Gamma 1 / (Real.Gamma (2 / 3) * Real.Gamma (5 / 6))
  have hC_ne : C ≠ 0 := div_ne_zero
    (mul_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
      (Real.Gamma_pos_of_pos (by norm_num)).ne')
    (mul_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
      (Real.Gamma_pos_of_pos (by norm_num)).ne')
  rw [show 2 * Real.Gamma (1 / 2) * Real.Gamma 1 /
      (Real.Gamma (2 / 3) * Real.Gamma (5 / 6)) = 2 * C by dsimp [C]; ring] at hzj
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hC_ne)
  linear_combination hzj

/-! ### 3. Regularized Wronskian Proof of Campbell–Levrie's Closed Form -/

private abbrev clY1 : ℝ → ℝ := ₂F₁ (-1 / 2 : ℝ) (-1 / 3) (1 / 6)
private abbrev clY1' : ℝ → ℝ := ₂F₁ (1 / 2 : ℝ) (2 / 3) (7 / 6)
private abbrev clG : ℝ → ℝ := ₂F₁ (1 / 3 : ℝ) (1 / 2) (11 / 6)
private abbrev clH : ℝ → ℝ := ₂F₁ (1 / 3 : ℝ) (1 / 2) (5 / 6)
private def clW (x : ℝ) : ℝ := (5 / 6 : ℝ) * clY1 x * clH x - x * clY1' x * clG x

private lemma hasDerivAt_clY1 {x : ℝ} (hx : ‖x‖ < 1) : HasDerivAt clY1 (clY1' x) x := by
  have h := hasDerivAt_ordinaryHypergeometric (-1 / 2 : ℝ) (-1 / 3) (c := 1 / 6)
    (fun n ↦ by positivity) hx
  rw [show (-1 / 2 : ℝ) * (-1 / 3) / (1 / 6) = 1 by ring,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, show (-1 / 3 : ℝ) + 1 = 2 / 3 by ring,
    show (1 / 6 : ℝ) + 1 = 7 / 6 by ring, one_mul] at h
  exact h

private lemma clY1_ode {x : ℝ} (hx : ‖x‖ < 1) :
    x * (1 - x) * deriv clY1' x + (1 / 6) * (1 - x) * clY1' x - (1 / 6) * clY1 x = 0 := by
  have heq : deriv clY1 =ᶠ[𝓝 x] clY1' :=
    eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1,
      Metric.isOpen_ball.mem_nhds (by simpa using hx),
      fun z hz ↦ (hasDerivAt_clY1 (by simpa using hz)).deriv⟩
  have hode := ordinaryHypergeometric_ode (-1 / 2 : ℝ) (-1 / 3) (c := 1 / 6)
    (fun n ↦ by positivity) hx
  rw [heq.deriv_eq, (hasDerivAt_clY1 hx).deriv] at hode
  linear_combination hode

private lemma clH_deriv_eq {x : ℝ} (hx : ‖x‖ < 1) :
    (1 - x) * (5 / 6) * deriv clH x = (1 / 6) * clG x := by
  have hx_abs : |x| < 1 := by simpa [Real.norm_eq_abs] using hx
  have h1mx : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx_abs).2]
  rw [deriv_ordinaryHypergeometric (1 / 3 : ℝ) (1 / 2) (c := 5 / 6) (fun n ↦ by positivity) hx,
    show (1 / 3 : ℝ) + 1 = 4 / 3 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring,
    show (5 / 6 : ℝ) + 1 = 11 / 6 by ring,
    Real.ordinaryHypergeometric_euler_transform (4 / 3 : ℝ) (3 / 2) (c := 11 / 6)
      (fun n ↦ by positivity) hx_abs,
    show (11 / 6 : ℝ) - 4 / 3 - 3 / 2 = -1 by ring,
    show (11 / 6 : ℝ) - 4 / 3 = 1 / 2 by ring,
    show (11 / 6 : ℝ) - 3 / 2 = 1 / 3 by ring,
    Real.rpow_neg_one, ordinaryHypergeometric_symm (1 / 2 : ℝ) (1 / 3)]
  field_simp [h1mx]; ring

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_pos_ne_zero (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (ascPochhammer ℝ n).eval a ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hka⟩; linarith [show 0 < a + (k : ℝ) by positivity]

private lemma clG_deriv_eq {x : ℝ} (hx : ‖x‖ < 1) :
    x * deriv clG x + (5 / 6) * clG x = (5 / 6) * clH x := by
  have hsg := hasSum_ordinaryHypergeometric (1 / 3 : ℝ) (1 / 2) (11 / 6) hx
  have hsh := hasSum_ordinaryHypergeometric (1 / 3 : ℝ) (1 / 2) (5 / 6) hx
  have hsg' := hasSum_ordinaryHypergeometric (4 / 3 : ℝ) (3 / 2) (17 / 6) hx
  have hdg : deriv clG x = (1 / 11 : ℝ) * ₂F₁ (4 / 3 : ℝ) (3 / 2) (17 / 6) x := by
    rw [deriv_ordinaryHypergeometric (1 / 3 : ℝ) (1 / 2) (c := 11 / 6)
      (fun n ↦ by positivity) hx, show (1 / 3 : ℝ) + 1 = 4 / 3 by ring,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by ring, show (11 / 6 : ℝ) + 1 = 17 / 6 by ring]; ring
  have hshift : HasSum
      (fun n : ℕ ↦ if n = 0 then 0 else
        (1 / 11 : ℝ) * ordinaryHypergeometricCoefficient (4 / 3 : ℝ) (3 / 2) (17 / 6) (n - 1) *
          x ^ n)
      (x * deriv clG x) := by
    rw [hdg, ← mul_assoc, ← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact (hsg'.mul_left (x * (1 / 11 : ℝ))).congr_fun fun m ↦ by rw [pow_succ]; ring
  refine (hshift.add (hsg.mul_left (5 / 6 : ℝ))).unique
    ((hsh.mul_left (5 / 6 : ℝ)).congr_fun fun n ↦ ?_)
  rcases n with _ | m
  · simp [ordinaryHypergeometricCoefficient]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      ordinaryHypergeometricCoefficient]
    have ha := eval_ascPochhammer_succ_left_real m (1 / 3)
    have hb := eval_ascPochhammer_succ_left_real m (1 / 2)
    have hc1 := eval_ascPochhammer_succ_left_real m (11 / 6)
    rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by ring] at ha
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by ring] at hb
    rw [show (11 / 6 : ℝ) + 1 = 17 / 6 by ring] at hc1
    have hc2 : (5 / 6 : ℝ) * (ascPochhammer ℝ (m + 1)).eval (11 / 6) =
        (ascPochhammer ℝ (m + 1)).eval (5 / 6) * (5 / 6 + (m + 1 : ℝ)) := by
      have hl := eval_ascPochhammer_succ_left_real (m + 1) (5 / 6)
      rw [show (5 / 6 : ℝ) + 1 = 11 / 6 by ring] at hl
      rw [← hl, ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast,
        Nat.cast_add, Nat.cast_one]
    have hfac : ((m + 1)! : ℝ) = (m + 1 : ℝ) * (m ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
    have hp17 : (ascPochhammer ℝ m).eval (17 / 6) ≠ 0 :=
      ascPochhammer_pos_ne_zero m (by norm_num)
    have hp5 : (ascPochhammer ℝ (m + 1)).eval (5 / 6) ≠ 0 :=
      ascPochhammer_pos_ne_zero (m + 1) (by norm_num)
    rw [hc1] at hc2 ⊢
    have hp5_inv : ((ascPochhammer ℝ (m + 1)).eval (5 / 6))⁻¹ =
        (6 * ((m : ℝ) + 1) + 5) / (55 / 6) * ((ascPochhammer ℝ m).eval (17 / 6))⁻¹ := by
      field_simp [hp17, hp5]; linear_combination 36 * hc2
    rw [ha, hb, hfac, hp5_inv]
    field_simp [hm_ne, hm1_ne, hp17]; ring

private lemma hasDerivAt_clW {x : ℝ} (hx : ‖x‖ < 1) : HasDerivAt clW 0 x := by
  have hx_abs : |x| < 1 := by simpa [Real.norm_eq_abs] using hx
  have h1mx : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx_abs).2]
  have hy1 := hasDerivAt_clY1 hx
  have hy1' := (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (2 / 3) (c := 7 / 6)
    (fun n ↦ by positivity) hx).differentiableAt.hasDerivAt
  have hg := (hasDerivAt_ordinaryHypergeometric (1 / 3 : ℝ) (1 / 2) (c := 11 / 6)
    (fun n ↦ by positivity) hx).differentiableAt.hasDerivAt
  have hh := (hasDerivAt_ordinaryHypergeometric (1 / 3 : ℝ) (1 / 2) (c := 5 / 6)
    (fun n ↦ by positivity) hx).differentiableAt.hasDerivAt
  refine (((hy1.const_mul (5 / 6 : ℝ)).mul hh).sub
    (((hasDerivAt_id x).mul hy1').mul hg)).congr_deriv ?_
  simp only [id_eq, Pi.mul_apply]
  apply mul_left_cancel₀ h1mx
  rw [mul_zero]
  linear_combination
    clY1 x * clH_deriv_eq hx - (1 - x) * clY1' x * clG_deriv_eq hx - clG x * clY1_ode hx

private lemma gamma_one_sixth_mul_five_sixths :
    Real.Gamma (1 / 6) * Real.Gamma (5 / 6) = 2 * Real.pi := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by ring, show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring,
    Real.sin_pi_div_six] at href
  linear_combination href

/-- Campbell–Levrie's closed form `₂F₁(1/2, 2/3; 1/6; 1/4) = (4/3) * 2^(1/3)`. -/
theorem campbell_levrie_hypergeometric_quarter :
    ₂F₁ (1 / 2 : ℝ) (2 / 3) (1 / 6) (1 / 4) = 4 / 3 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
  have hW_const : clW (1 / 4) = clW 0 := by
    have hcont : ContinuousOn clW (Icc 0 (1 / 4)) := fun x hx ↦
      have hx1 : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; linarith [hx.2]
      (hasDerivAt_clW hx1).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) (1 / 4), HasDerivAt clW 0 x := fun x hx ↦
      hasDerivAt_clW (by rw [Real.norm_eq_abs, abs_of_nonneg hx.1.le]; linarith [hx.2])
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope clW (fun _ ↦ 0) (by norm_num) hcont hderiv
    field_simp at hc; linarith
  have hW0 : clW 0 = 5 / 6 := by simp [clW]
  have hgos23 := theorem_gosper_real (b := 2 / 3) (fun n ↦ by positivity)
  rw [show (5 / 2 : ℝ) - 2 * (2 / 3) = 7 / 6 by ring, show 2 * (2 / 3 : ℝ) = 4 / 3 by ring,
    show (3 / 2 : ℝ) - 2 / 3 = 5 / 6 by ring] at hgos23
  have hgos13 := theorem_gosper_real (b := 1 / 3) (fun n ↦ by positivity)
  rw [show (5 / 2 : ℝ) - 2 * (1 / 3) = 11 / 6 by ring, show 2 * (1 / 3 : ℝ) = 2 / 3 by ring,
    show (3 / 2 : ℝ) - 1 / 3 = 7 / 6 by ring] at hgos13
  have hprod : clY1' (1 / 4) * clG (1 / 4) = 10 / 9 := by
    dsimp [clY1', clG]; rw [ordinaryHypergeometric_symm (1 / 3 : ℝ) (1 / 2), hgos23, hgos13]
    have hG116 : Real.Gamma (11 / 6) = (5 / 6 : ℝ) * Real.Gamma (5 / 6) := by
      rw [show (11 / 6 : ℝ) = 5 / 6 + 1 by ring, Real.Gamma_add_one (by norm_num)]
    have hG76 : Real.Gamma (7 / 6) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
      rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by ring, Real.Gamma_add_one (by norm_num)]
    have hp2 : (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (4 / 3 : ℝ) + 2 / 3 = 2 by ring, Real.rpow_two]; norm_num
    have hsp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hG16_ne : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG56_ne : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have href' := gamma_one_sixth_mul_five_sixths
    rw [hG116, hG76]
    set G16 := Real.Gamma (1 / 6); set G56 := Real.Gamma (5 / 6)
    set p2a := (2 : ℝ) ^ (4 / 3 : ℝ); set p2b := (2 : ℝ) ^ (2 / 3 : ℝ)
    field_simp [hG16_ne, hG56_ne]
    linear_combination 45 * p2a * p2b * hsp + 45 * Real.pi * hp2 - 90 * href'
  have hh14 : clH (1 / 4) = (2 : ℝ) ^ (5 / 3 : ℝ) / 3 := by
    dsimp [clH]; rw [ordinaryHypergeometric_symm (1 / 3 : ℝ) (1 / 2),
      hypergeometric_half_one_third_five_sixths_quarter]
  have hy1_val : clY1 (1 / 4) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hW0] at hW_const; dsimp [clW] at hW_const
    rw [mul_assoc (1 / 4 : ℝ), hprod, hh14] at hW_const
    have hp : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ) = 4 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (1 / 3 : ℝ) + 5 / 3 = 2 by ring, Real.rpow_two]; norm_num
    apply mul_right_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (5 / 3)).ne'
    linear_combination (18 / 5 : ℝ) * hW_const - hp
  dsimp [clY1] at hy1_val
  have heul := Real.ordinaryHypergeometric_euler_transform (1 / 2 : ℝ) (2 / 3) (c := 1 / 6)
    (fun n ↦ by positivity) (by norm_num : |(1 / 4 : ℝ)| < 1)
  rw [show (1 / 6 : ℝ) - 1 / 2 - 2 / 3 = -1 by ring, show (1 / 6 : ℝ) - 1 / 2 = -1 / 3 by ring,
    show (1 / 6 : ℝ) - 2 / 3 = -1 / 2 by ring, show (1 : ℝ) - 1 / 4 = 3 / 4 by ring,
    Real.rpow_neg_one, ordinaryHypergeometric_symm (-1 / 3 : ℝ) (-1 / 2), hy1_val] at heul
  rw [heul]; ring

/-! ### 4. Hypergeometric Evaluation at $z = -1/3$ and Disproof of Printed Coefficient -/

/-- Exact evaluation of `₂F₁(1/2, 3/2; 13/6; -1/3)` via Pfaff's transformation, Gauss's contiguous
relation, Campbell–Levrie's closed form, and Gosper's identity at `b = 2/3`. -/
theorem conclusion_hypergeometric_neg_one_third :
    ₂F₁ (1 / 2 : ℝ) (3 / 2) (13 / 6) (-1 / 3) =
      7 / ((2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt 3) -
        7 * Real.Gamma (1 / 6) ^ 3 /
          ((2 : ℝ) ^ (14 / 3 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ) * Real.pi ^ (3 / 2 : ℝ)) := by
  have hpfaff := Real.ordinaryHypergeometric_pfaff_Ioo (1 / 2 : ℝ) (3 / 2) (c := 13 / 6)
    (fun n ↦ by positivity) (by norm_num : -1 < (-1 / 3 : ℝ)) (by norm_num : (-1 / 3 : ℝ) < 1 / 2)
  rw [show (1 : ℝ) - (-1 / 3) = 4 / 3 by ring, show (13 / 6 : ℝ) - 3 / 2 = 2 / 3 by ring,
    show (-1 / 3 : ℝ) / (-1 / 3 - 1) = 1 / 4 by ring] at hpfaff
  have h43 : (4 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  have hcontig := Hypergeometric.ordinaryHypergeometric_contiguous_lower (1 / 2 : ℝ) (2 / 3)
    (c := 7 / 6) (fun n ↦ by rw [show (7 / 6 : ℝ) - 1 = 1 / 6 by ring]; positivity)
    (z := 1 / 4) (by norm_num)
  rw [show (7 / 6 : ℝ) - 1 = 1 / 6 by ring, show (7 / 6 : ℝ) + 1 = 13 / 6 by ring] at hcontig
  have hf136 : ₂F₁ (1 / 2 : ℝ) (2 / 3) (13 / 6) (1 / 4) =
      (7 / 4 : ℝ) * (₂F₁ (1 / 2 : ℝ) (2 / 3) (1 / 6) (1 / 4) -
        ₂F₁ (1 / 2 : ℝ) (2 / 3) (7 / 6) (1 / 4)) := by linear_combination 12 * hcontig
  have hgos23 := theorem_gosper_real (b := 2 / 3) (fun n ↦ by positivity)
  rw [show (5 / 2 : ℝ) - 2 * (2 / 3) = 7 / 6 by ring, show 2 * (2 / 3 : ℝ) = 4 / 3 by ring,
    show (3 / 2 : ℝ) - 2 / 3 = 5 / 6 by ring] at hgos23
  rw [hpfaff, h43, hf136, campbell_levrie_hypergeometric_quarter, hgos23]
  have hterm1 : (Real.sqrt 3 / 2) * ((7 / 4 : ℝ) * (4 / 3 * (2 : ℝ) ^ (1 / 3 : ℝ))) =
      7 / ((2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt 3) := by
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hp2 : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (1 / 3 : ℝ) + 2 / 3 = 1 by ring, Real.rpow_one]
    have hp2_ne : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    set p2a := (2 : ℝ) ^ (1 / 3 : ℝ); set p2b := (2 : ℝ) ^ (2 / 3 : ℝ)
    field_simp [hs3_ne, hp2_ne]
    linear_combination p2a * p2b * hs3_sq + 3 * hp2
  have hterm2 : (Real.sqrt 3 / 2) * ((7 / 4 : ℝ) *
        (((2 : ℝ) ^ (4 / 3 : ℝ) * Real.sqrt Real.pi / 3) *
          (Real.Gamma (7 / 6) / Real.Gamma (5 / 6) ^ 2))) =
      7 * Real.Gamma (1 / 6) ^ 3 /
        ((2 : ℝ) ^ (14 / 3 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ) * Real.pi ^ (3 / 2 : ℝ)) := by
    have hG76 : Real.Gamma (7 / 6) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
      rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by ring, Real.Gamma_add_one (by norm_num)]
    have hp2 : (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (14 / 3 : ℝ) = 64 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (4 / 3 : ℝ) + 14 / 3 = (6 : ℕ) by push_cast; ring, Real.rpow_natCast]; norm_num
    have hp3 : Real.sqrt 3 * (3 : ℝ) ^ (3 / 2 : ℝ) = 9 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        show (1 / 2 : ℝ) + 3 / 2 = 2 by ring, Real.rpow_two]; norm_num
    have hppi : Real.sqrt Real.pi * Real.pi ^ (3 / 2 : ℝ) = Real.pi ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos,
        show (1 / 2 : ℝ) + 3 / 2 = 2 by ring, Real.rpow_two]
    have hG56_ne : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hp2_ne : (2 : ℝ) ^ (14 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hp3_ne : (3 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hppi_ne : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have href_sq : (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) ^ 2 = 4 * Real.pi ^ 2 := by
      rw [gamma_one_sixth_mul_five_sixths]; ring
    rw [hG76]
    set G16 := Real.Gamma (1 / 6); set G56 := Real.Gamma (5 / 6)
    set p2a := (2 : ℝ) ^ (4 / 3 : ℝ); set p2b := (2 : ℝ) ^ (14 / 3 : ℝ)
    set p3 := (3 : ℝ) ^ (3 / 2 : ℝ); set ppi := Real.pi ^ (3 / 2 : ℝ)
    field_simp [hG56_ne, hp2_ne, hp3_ne, hppi_ne]
    linear_combination
      G16 * Real.sqrt 3 * p3 * p2a * p2b * hppi + G16 * p2a * p2b * Real.pi ^ 2 * hp3 +
        9 * G16 * Real.pi ^ 2 * hp2 - 144 * G16 * href_sq
  linarith [hterm1, hterm2]

/-- Strict disequality showing `₂F₁(1/2, 3/2; 13/6; -1/3)` differs from the expression with
leading numerator `6`. -/
theorem conclusion_printed_formula_ne :
    ₂F₁ (1 / 2 : ℝ) (3 / 2) (13 / 6) (-1 / 3) ≠
      6 / ((2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt 3) -
        7 * Real.Gamma (1 / 6) ^ 3 /
          ((2 : ℝ) ^ (14 / 3 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ) * Real.pi ^ (3 / 2 : ℝ)) := by
  rw [conclusion_hypergeometric_neg_one_third]
  intro h
  have hd_ne : (2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt 3 ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr (by norm_num))).ne'
  have hsub : 7 / ((2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt 3) =
      6 / ((2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt 3) := by linarith
  field_simp [hd_ne] at hsub
  linarith

end Papers.arxiv_2604_04799

end
