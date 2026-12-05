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

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ClassicalValues
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ModularTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Transform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Joyce–Zucker `2400/2401` Evaluation and Symmetric Hypergeometric Wronskian

This module formalizes the Joyce–Zucker algebraic evaluation at $2400/2401$ quoted in Section 2
of Hakimoglu-Brown (`arXiv:2604.04799v2`, lines 238–242) together with the Abel Wronskian
identity for ${}_2F_1(a, 1 - a; 1; x)$ on $(0, 1)$, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2604.04799».joyce_zucker_2400_div_2401`
* `Papers.«arxiv-2604.04799».wronskian_hypergeometric_symm_eq`

## Source correspondence

* `main.tex` (`arXiv:2604.04799v2`, Subsection 2.1, `\label{subsecJZ}`):
  - Display at L238–242: `joyce_zucker_2400_div_2401`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04799

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### 1. Algebraic Evaluation of ${}_2F_1(1/8, 3/8; 1/2; 2400/2401)$ -/

/-- Joyce–Zucker algebraic evaluation `₂F₁(1/8, 3/8; 1/2; 2400/2401) = (2/3) * √7`. -/
theorem joyce_zucker_2400_div_2401 :
    ₂F₁ (1 / 8 : ℝ) (3 / 8) (1 / 2) (2400 / 2401) = 2 / 3 * Real.sqrt 7 := by
  set s2 : ℝ := Real.sqrt 2
  set s3 : ℝ := Real.sqrt 3
  set s6 : ℝ := Real.sqrt 6
  set s7 : ℝ := Real.sqrt 7
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_pos : 0 < s6 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_pos : 0 < s7 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs7_sq : s7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs6_eq : s6 = s2 * s3 := by
    rw [show s6 = Real.sqrt (2 * 3) by norm_num [s6], Real.sqrt_mul (by norm_num)]
  have hs2_3 : s2 ^ 3 = 2 * s2 := by linear_combination s2 * hs2_sq
  have hs2_4 : s2 ^ 4 = 4 := by linear_combination (s2 ^ 2 + 2) * hs2_sq
  have hs2_5 : s2 ^ 5 = 4 * s2 := by linear_combination s2 * hs2_4
  have hs3_3 : s3 ^ 3 = 3 * s3 := by linear_combination s3 * hs3_sq
  have hs3_4 : s3 ^ 4 = 9 := by linear_combination (s3 ^ 2 + 3) * hs3_sq
  have hs3_5 : s3 ^ 5 = 9 * s3 := by linear_combination s3 * hs3_4
  have hs2_gt1 : 1 < s2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_gt1 : 1 < s3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h20s6_lt : 20 * s6 < 49 := by nlinarith
  have h2s6_lt : 2 * s6 < 5 := by nlinarith
  have hsqrt_z : Real.sqrt (2400 / 2401) = 20 * s6 / 49 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 20 * s6 / 49)]
    congr 1; field_simp; rw [hs6_sq]; norm_num
  have hzj := Real.ordinaryHypergeometric_zucker_joyce (1 / 8 : ℝ) (3 / 8)
    (fun n ↦ by positivity) (by norm_num : (0 : ℝ) ≤ 2400 / 2401) (by norm_num)
  rw [show (1 / 8 : ℝ) + 3 / 8 + 1 / 2 = 1 by ring, show (1 / 8 : ℝ) + 1 / 2 = 5 / 8 by ring,
    show (3 / 8 : ℝ) + 1 / 2 = 7 / 8 by ring, show 2 * (1 / 8 : ℝ) = 1 / 4 by ring,
    show 2 * (3 / 8 : ℝ) = 3 / 4 by ring, hsqrt_z] at hzj
  have hbail := Real.ordinaryHypergeometric_bailey (1 / 4 : ℝ) (c := 1) (fun n ↦ by positivity)
  rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by ring, show ((1 : ℝ) + 1) / 2 = 1 by ring,
    show ((1 : ℝ) + 1 / 4) / 2 = 5 / 8 by ring,
    show (3 / 4 + 1 : ℝ) / 2 = 7 / 8 by ring] at hbail
  have hF4_pos : 0 < ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 / 2 : ℝ) := by
    rw [hbail]
    have h1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1)
    have h3 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 8)
    have h4 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 7 / 8)
    positivity
  set u1 : ℝ := (1 - 20 * s6 / 49) / 2
  set u2 : ℝ := (1 + 20 * s6 / 49) / 2
  have hu1_mem : u1 ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp [u1]; exact ⟨by linarith, by linarith⟩
  have hu2_mem : u2 ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp [u2]; exact ⟨by positivity, by linarith⟩
  have hu0_mem : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq0 := Real.ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half hu0_mem
  have hq1 := Real.ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half hu1_mem
  have hq2 := Real.ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half hu2_mem
  have hs_u0 : Real.sqrt (1 - 1 / 2) = 1 / s2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / s2)]
    congr 1; field_simp [hs2_pos.ne']; linear_combination hs2_sq
  have hs_u1 : Real.sqrt (1 - u1) = (5 + 2 * s6) / (7 * s2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (5 + 2 * s6) / (7 * s2))]
    congr 1; dsimp [u1]; field_simp [hs2_pos.ne']
    ring_nf; rw [hs2_sq, hs6_sq]; ring
  have hs_u2 : Real.sqrt (1 - u2) = (5 - 2 * s6) / (7 * s2) := by
    rw [← Real.sqrt_sq (div_nonneg (by linarith [h2s6_lt]) (by positivity))]
    congr 1; dsimp [u2]; field_simp [hs2_pos.ne']
    ring_nf; rw [hs2_sq, hs6_sq]; ring
  set k0 : ℝ := (s2 - 1) ^ 2
  set k1 : ℝ := (7 * s2 - 5 - 2 * s6) / (7 * s2 + 5 + 2 * s6)
  set k2 : ℝ := (7 * s2 - 5 + 2 * s6) / (7 * s2 + 5 - 2 * s6)
  set A0 : ℝ := 2 / (1 + 1 / s2)
  set A1 : ℝ := 2 / (1 + (5 + 2 * s6) / (7 * s2))
  set A2 : ℝ := 2 / (1 + (5 - 2 * s6) / (7 * s2))
  have hden1_ne : 7 * s2 + 5 + 2 * s6 ≠ 0 := by positivity
  have hden2_ne : 7 * s2 + 5 - 2 * s6 ≠ 0 := by linarith
  have hk0_eq : (1 - Real.sqrt (1 - 1 / 2)) / (1 + Real.sqrt (1 - 1 / 2)) = k0 := by
    rw [hs_u0]; dsimp [k0]; field_simp [hs2_pos.ne']; linear_combination -hs2_sq
  have hk1_eq : (1 - Real.sqrt (1 - u1)) / (1 + Real.sqrt (1 - u1)) = k1 := by
    rw [hs_u1]; dsimp [k1]; field_simp [hs2_pos.ne', hden1_ne]; ring
  have hk2_eq : (1 - Real.sqrt (1 - u2)) / (1 + Real.sqrt (1 - u2)) = k2 := by
    rw [hs_u2]; dsimp [k2]; field_simp [hs2_pos.ne', hden2_ne]; ring
  rw [hk0_eq, hs_u0] at hq0
  rw [hk1_eq, hs_u1] at hq1
  rw [hk2_eq, hs_u2] at hq2
  set p1 : ℝ := (20 + 9 * s6 - 15 * s2 - 12 * s3) / 2
  have hsq_p1a : (15 * s2 + 12 * s3) ^ 2 = 882 + 360 * s6 := by
    rw [hs6_eq]; ring_nf; rw [hs2_sq, hs3_sq]; ring
  have hsq_p1b : (20 + 9 * s6) ^ 2 = 886 + 360 * s6 := by
    ring_nf; rw [hs6_sq]; ring
  have hsq_p1c : (18 + 9 * s6) ^ 2 = 810 + 324 * s6 := by
    ring_nf; rw [hs6_sq]; ring
  have hp1_pos : 0 < p1 := by
    have hsq : (15 * s2 + 12 * s3) ^ 2 < (20 + 9 * s6) ^ 2 := by linarith
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    dsimp [p1]; linarith
  have hp1_lt : p1 < 1 := by
    have hsq : (18 + 9 * s6) ^ 2 < (15 * s2 + 12 * s3) ^ 2 := by linarith
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    dsimp [p1]; linarith
  have hcub1 := Real.ordinaryHypergeometric_half_half_one_cubic_legendre
    ⟨hp1_pos.le, hp1_lt⟩
  have h1p1_ne : 1 + 2 * p1 ≠ 0 := by linarith
  have hcub1_l : p1 * (2 + p1) ^ 3 / (1 + 2 * p1) ^ 3 = k0 := by
    rw [div_eq_iff (pow_ne_zero 3 h1p1_ne)]; dsimp [p1, k0]; rw [hs6_eq]; ring_nf
    rw [hs2_5, hs2_4, hs2_3, hs2_sq, hs3_4, hs3_3, hs3_sq]; ring
  have hcub1_r : p1 ^ 3 * (2 + p1) / (1 + 2 * p1) = k1 := by
    dsimp [k1]; rw [div_eq_div_iff h1p1_ne hden1_ne]; dsimp [p1]; rw [hs6_eq]; ring_nf
    rw [hs2_5, hs2_4, hs2_3, hs2_sq, hs3_5, hs3_4, hs3_3, hs3_sq]; ring
  rw [hcub1_l, hcub1_r] at hcub1
  set p2 : ℝ := (s6 - s2) / 2
  have hp2_pos : 0 < p2 := by
    dsimp [p2]; rw [hs6_eq]; nlinarith only [hs3_gt1, hs2_pos]
  have hp2_lt : p2 < 1 := by
    have hs6_lt : s6 < 2 + s2 := by nlinarith only [hs6_sq, hs2_sq, hs2_pos]
    dsimp [p2]; linarith
  have hcub2 := Real.ordinaryHypergeometric_half_half_one_cubic_legendre
    ⟨hp2_pos.le, hp2_lt⟩
  have h1p2_ne : 1 + 2 * p2 ≠ 0 := by linarith
  have hcub2_l : p2 * (2 + p2) ^ 3 / (1 + 2 * p2) ^ 3 = k2 := by
    dsimp [k2]; rw [div_eq_div_iff (pow_ne_zero 3 h1p2_ne) hden2_ne]; dsimp [p2]; rw [hs6_eq]
    ring_nf
    rw [hs2_5, hs2_4, hs2_3, hs2_sq, hs3_5, hs3_4, hs3_3, hs3_sq]; ring
  have hcub2_r : p2 ^ 3 * (2 + p2) / (1 + 2 * p2) = k0 := by
    rw [div_eq_iff h1p2_ne]; dsimp [p2, k0]; rw [hs6_eq]; ring_nf
    rw [hs2_4, hs2_3, hs2_sq, hs3_4, hs3_3, hs3_sq]; ring
  rw [hcub2_l, hcub2_r] at hcub2
  have hA0_pos : 0 < A0 := by dsimp [A0]; positivity
  have hA1_pos : 0 < A1 := by dsimp [A1]; positivity
  have hA2_pos : 0 < A2 := by dsimp [A2]; positivity
  have hA1_rel : 9 * A1 = 7 * (1 + 2 * p1) ^ 2 * A0 := by
    dsimp [A0, A1, p1]; field_simp [hs2_pos.ne', hden1_ne]; rw [hs6_eq]; ring_nf
    rw [hs2_3, hs2_sq, hs3_3, hs3_sq]; ring
  have hA2_rel : A2 * (1 + 2 * p2) ^ 2 = 7 * A0 := by
    dsimp [A0, A2, p2]; field_simp [hs2_pos.ne', hden2_ne]; rw [hs6_eq]; ring_nf
    rw [hs2_3, hs2_sq, hs3_sq]; ring
  have hsq1 : 3 * Real.sqrt A1 = s7 * (1 + 2 * p1) * Real.sqrt A0 := by
    have hL : 0 ≤ 3 * Real.sqrt A1 := by positivity
    have hR : 0 ≤ s7 * (1 + 2 * p1) * Real.sqrt A0 := by positivity
    rw [← Real.sqrt_sq hL, ← Real.sqrt_sq hR]
    congr 1; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA1_pos.le, Real.sq_sqrt hA0_pos.le,
      show s7 ^ 2 = 7 from hs7_sq]; linear_combination hA1_rel
  have hsq2 : Real.sqrt A2 * (1 + 2 * p2) = s7 * Real.sqrt A0 := by
    have hL : 0 ≤ Real.sqrt A2 * (1 + 2 * p2) := by positivity
    have hR : 0 ≤ s7 * Real.sqrt A0 := by positivity
    rw [← Real.sqrt_sq hL, ← Real.sqrt_sq hR]
    congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt hA2_pos.le, Real.sq_sqrt hA0_pos.le,
      show s7 ^ 2 = 7 from hs7_sq]; linear_combination hA2_rel
  have hu1_val : ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 u1 =
      (s7 / 3) * ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 / 2) := by
    rw [hq1, hq0, hcub1]
    have hsq : Real.sqrt A1 = s7 / 3 * (1 + 2 * p1) * Real.sqrt A0 := by linarith
    change Real.sqrt A1 * _ = _
    rw [hsq]; ring
  have hu2_val : ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 u2 = s7 * ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 / 2) := by
    rw [hq2, hq0, hcub2]
    change Real.sqrt A2 * ((1 + 2 * p2) * _) = s7 * (Real.sqrt A0 * _)
    rw [← mul_assoc, hsq2]; ring
  have hL_eq : 2 * Real.Gamma (1 / 2) * Real.Gamma 1 /
        (Real.Gamma (5 / 8) * Real.Gamma (7 / 8)) *
        ₂F₁ (1 / 8 : ℝ) (3 / 8) (1 / 2) (2400 / 2401) =
      2 * ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 / 2 : ℝ) *
        ₂F₁ (1 / 8 : ℝ) (3 / 8) (1 / 2) (2400 / 2401) := by
    rw [hbail]; ring
  rw [hzj, hu1_val, hu2_val] at hL_eq
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hF4_pos.ne')
  linear_combination -hL_eq

/-! ### 2. General Wronskian Identity for ${}_2F_1(a, 1 - a; 1; x)$ on $(0, 1)$ -/

private def hgSymWronskian (a x : ℝ) : ℝ :=
  let F := ₂F₁ a (1 - a) 1
  x * (1 - x) * (F x * (-deriv F (1 - x)) - deriv F x * F (1 - x))

private lemma hasDerivAt_hgSymWronskian_zero (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (hgSymWronskian a) 0 x := by
  let F : ℝ → ℝ := ₂F₁ a (1 - a) 1
  let G : ℝ → ℝ := fun t ↦ a * (1 - a) * ₂F₁ (a + 1) (2 - a) 2 t
  have hc1 : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hc2 : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have h1x_norm : ‖1 - x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]
  have hev : ∀ {y : ℝ}, ‖y‖ < 1 → deriv F =ᶠ[𝓝 y] G := fun {y} hy ↦ by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [deriv_ordinaryHypergeometric a (1 - a) hc1 hz, div_one]
    simp [G, show 1 - a + 1 = 2 - a by ring, show (1 : ℝ) + 1 = 2 by ring]
  have hF_d1 : HasDerivAt F (deriv F x) x := by
    rw [(hasDerivAt_ordinaryHypergeometric a (1 - a) hc1 hx_norm).deriv]
    exact hasDerivAt_ordinaryHypergeometric a (1 - a) hc1 hx_norm
  have hG_d : ∀ {y : ℝ}, ‖y‖ < 1 → HasDerivAt G (deriv (deriv F) y) y := fun {y} hy ↦ by
    have hd : HasDerivAt G
        (a * (1 - a) * ((a + 1) * (2 - a) / 2 * ₂F₁ (a + 1 + 1) (2 - a + 1) (2 + 1) y)) y :=
      (hasDerivAt_ordinaryHypergeometric (a + 1) (2 - a) hc2 hy).const_mul (a * (1 - a))
    rw [(hev hy).deriv_eq, hd.deriv]
    exact hd
  have hF_d2 : HasDerivAt (deriv F) (deriv (deriv F) x) x :=
    (hG_d hx_norm).congr_of_eventuallyEq (hev hx_norm)
  have hF1_d1 : HasDerivAt (fun t ↦ F (1 - t)) (-deriv F (1 - x)) x := by
    have h := (hasDerivAt_ordinaryHypergeometric a (1 - a) hc1 h1x_norm).comp x
      ((hasDerivAt_id x).const_sub 1)
    rw [← (hasDerivAt_ordinaryHypergeometric a (1 - a) hc1 h1x_norm).deriv] at h
    change HasDerivAt (fun t ↦ F (1 - t)) (deriv F (1 - x) * (-1)) x at h
    simpa only [mul_neg_one] using h
  have hF1_d2 : HasDerivAt (fun t ↦ deriv F (1 - t)) (-deriv (deriv F) (1 - x)) x := by
    have h := ((hG_d h1x_norm).congr_of_eventuallyEq (hev h1x_norm)).comp x
      ((hasDerivAt_id x).const_sub 1)
    change HasDerivAt (fun t ↦ deriv F (1 - t)) (deriv (deriv F) (1 - x) * (-1)) x at h
    simpa only [mul_neg_one] using h
  have hode1 := ordinaryHypergeometric_ode a (1 - a) hc1 hx_norm
  have hode2 := ordinaryHypergeometric_ode a (1 - a) hc1 h1x_norm
  rw [show a + (1 - a) + 1 = 2 by ring] at hode1 hode2
  have hprod : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * x) x := by
    refine ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).congr_deriv ?_
    simp only [id_eq]; ring
  have hbr := (hF_d1.mul hF1_d2.neg).sub (hF_d2.mul hF1_d1)
  refine (hprod.mul hbr).congr_deriv ?_
  change (1 - 2 * x) * (F x * -deriv F (1 - x) - deriv F x * F (1 - x)) +
    x * (1 - x) * ((deriv F x * -deriv F (1 - x) + F x * -(-deriv (deriv F) (1 - x))) -
      (deriv (deriv F) x * F (1 - x) + deriv F x * -deriv F (1 - x))) = 0
  linear_combination F x * hode2 - F (1 - x) * hode1

private lemma tendsto_mul_hypergeometric_one_sub_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun x : ℝ ↦ x * ₂F₁ a (1 - a) 1 (1 - x)) (𝓝[>] 0) (𝓝 0) := by
  have hbd : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      0 ≤ x * ₂F₁ a (1 - a) 1 (1 - x) ∧ x * ₂F₁ a (1 - a) 1 (1 - x) ≤ x ^ (1 - a) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx_pos : 0 < x := hx.1
    have h1mx_abs : |1 - x| < 1 := by rw [abs_of_pos (by linarith [hx.2])]; linarith [hx.1]
    have heul := Real.ordinaryHypergeometric_eq_euler_integral_right
      (a := a) (b := 1 - a) (c := 1) (x := 1 - x) (by linarith) (by linarith) h1mx_abs
    rw [show (1 : ℝ) - (1 - a) = a by ring, show (1 - a) - 1 = -a by ring] at heul
    have hpref_pos : 0 < Real.Gamma 1 / (Real.Gamma (1 - a) * Real.Gamma a) :=
      div_pos (Real.Gamma_pos_of_pos (by norm_num))
        (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos ha0))
    have hint_beta :
        IntervalIntegrable (fun t : ℝ ↦ t ^ (-a) * (1 - t) ^ (a - 1)) volume 0 1 := by
      simpa [show (1 - a) - 1 = -a by ring] using
        TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 - a) (b := a)
          (by linarith) ha0 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hcont_ker : ContinuousOn (fun t : ℝ ↦ (1 - (1 - x) * t) ^ (-a)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
      have h1 : (1 - x) * t ≤ 1 - x := mul_le_of_le_one_right (by linarith [hx.2]) ht.2
      linarith
    have hint_full : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (-a) * (1 - t) ^ (a - 1) * (1 - (1 - x) * t) ^ (-a)) volume 0 1 :=
      hint_beta.mul_continuousOn hcont_ker
    have hle_beta :
        ∫ t in (0 : ℝ)..1, t ^ (-a) * (1 - t) ^ (a - 1) * (1 - (1 - x) * t) ^ (-a) ≤
          ∫ t in (0 : ℝ)..1, x ^ (-a) * (t ^ (-a) * (1 - t) ^ (a - 1)) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_full (hint_beta.const_mul _)
        fun t ht ↦ ?_
      have hbase : x ≤ 1 - (1 - x) * t := by nlinarith [ht.1, ht.2, hx.2]
      have hrpow : (1 - (1 - x) * t) ^ (-a) ≤ x ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hx_pos hbase (by linarith)
      have hnonneg : 0 ≤ t ^ (-a) * (1 - t) ^ (a - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _)
      nlinarith
    have hnonneg_int :
        0 ≤ ∫ t in (0 : ℝ)..1, t ^ (-a) * (1 - t) ^ (a - 1) * (1 - (1 - x) * t) ^ (-a) :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        mul_nonneg
          (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _))
          (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hx.1, hx.2]) _)
    have hbeta_val : ∫ t in (0 : ℝ)..1, t ^ (-a) * (1 - t) ^ (a - 1) =
        Real.Gamma (1 - a) * Real.Gamma a / Real.Gamma 1 := by
      rw [show (-a : ℝ) = (1 - a) - 1 by ring,
        TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) ha0,
        ProbabilityTheory.beta_eq_betaIntegralReal _ _ (by linarith) ha0,
        Complex.betaIntegral_eq_Gamma_mul_div ((1 - a : ℝ) : ℂ) (a : ℂ)
          (by simpa using (by linarith : 0 < 1 - a)) (by simpa using ha0),
        ← Complex.ofReal_add, show (1 - a : ℝ) + a = 1 by ring,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    have hF_nonneg : 0 ≤ ₂F₁ a (1 - a) 1 (1 - x) := by
      rw [heul]; exact mul_nonneg hpref_pos.le hnonneg_int
    have hF_le : ₂F₁ a (1 - a) 1 (1 - x) ≤ x ^ (-a) := by
      rw [heul]
      calc Real.Gamma 1 / (Real.Gamma (1 - a) * Real.Gamma a) *
              ∫ t in (0 : ℝ)..1, t ^ (-a) * (1 - t) ^ (a - 1) * (1 - (1 - x) * t) ^ (-a)
          ≤ Real.Gamma 1 / (Real.Gamma (1 - a) * Real.Gamma a) *
              (x ^ (-a) * ∫ t in (0 : ℝ)..1, t ^ (-a) * (1 - t) ^ (a - 1)) := by
            gcongr; rwa [← intervalIntegral.integral_const_mul]
        _ = x ^ (-a) := by
            rw [hbeta_val]
            have hG1 : Real.Gamma 1 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
            have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
            have hG1a : Real.Gamma (1 - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
            field_simp [hG1, hGa, hG1a]
    refine ⟨mul_nonneg hx_pos.le hF_nonneg, ?_⟩
    calc x * ₂F₁ a (1 - a) 1 (1 - x) ≤ x * x ^ (-a) := by gcongr
      _ = x ^ (1 : ℝ) * x ^ (-a) := by rw [Real.rpow_one]
      _ = x ^ (1 - a) := by rw [← Real.rpow_add hx_pos, show (1 : ℝ) + -a = 1 - a by ring]
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (1 - a)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ (1 - a)) :=
      Real.continuous_rpow_const (by linarith)
    have h0 : (0 : ℝ) ^ (1 - a) = 0 := Real.zero_rpow (by linarith)
    exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 h0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)

private lemma tendsto_mul_deriv_hypergeometric_one_sub_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun x : ℝ ↦ x * deriv (₂F₁ a (1 - a) 1) (1 - x)) (𝓝[>] 0)
      (𝓝 (Real.sin (Real.pi * a) / Real.pi)) := by
  have heq : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      x * deriv (₂F₁ a (1 - a) 1) (1 - x) = a * (1 - a) * ₂F₁ (1 - a) a 2 (1 - x) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    have h1x_abs : |1 - x| < 1 := by rw [abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]
    have h1x_norm : ‖1 - x‖ < 1 := by simpa [Real.norm_eq_abs] using h1x_abs
    rw [deriv_ordinaryHypergeometric a (1 - a) (c := 1) (fun n ↦ by positivity) h1x_norm,
      div_one, show (1 : ℝ) + 1 = 2 by ring,
      Real.ordinaryHypergeometric_euler_transform (a + 1) (1 - a + 1) (c := 2)
        (fun n ↦ by positivity) h1x_abs,
      show (2 : ℝ) - (a + 1) - (1 - a + 1) = -1 by ring,
      show (2 : ℝ) - (a + 1) = 1 - a by ring,
      show (2 : ℝ) - (1 - a + 1) = a by ring,
      show 1 - (1 - x) = x by ring, Real.rpow_neg_one]
    have hx_ne : x ≠ 0 := hx.1.ne'
    field_simp [hx_ne]
  have h1mx_lim : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by simp)
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
      change (0 : ℝ) < x at hx; change 1 - x < 1; linarith
  have hhyp_lim := (Real.tendsto_ordinaryHypergeometric_one_left (a := 1 - a) (b := a) (c := 2)
    (fun n ↦ by positivity) (by ring_nf; norm_num)).comp h1mx_lim
  have hgam_eq : a * (1 - a) * (Real.Gamma 2 * Real.Gamma (2 - (1 - a) - a) /
        (Real.Gamma (2 - (1 - a)) * Real.Gamma (2 - a))) =
      Real.sin (Real.pi * a) / Real.pi := by
    rw [show (2 : ℝ) - (1 - a) - a = 1 by ring,
      show (2 : ℝ) - (1 - a) = a + 1 by ring,
      show (2 : ℝ) - a = (1 - a) + 1 by ring,
      Real.Gamma_two, Real.Gamma_one, Real.Gamma_add_one ha0.ne',
      Real.Gamma_add_one (by linarith : 1 - a ≠ 0)]
    have href := Real.Gamma_mul_Gamma_one_sub a
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
    have hG1a : Real.Gamma (1 - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsin : Real.sin (Real.pi * a) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha0)
        (by nlinarith [Real.pi_pos])).ne'
    calc a * (1 - a) * (1 * 1 / (a * Real.Gamma a * ((1 - a) * Real.Gamma (1 - a))))
        = 1 / (Real.Gamma a * Real.Gamma (1 - a)) := by
          field_simp [ha0.ne', (by linarith : 1 - a ≠ 0), hGa, hG1a]
      _ = Real.sin (Real.pi * a) / Real.pi := by rw [href, one_div_div]
  exact (hhyp_lim.const_mul (a * (1 - a))).congr' (heq.mono fun _ h ↦ h.symm) |>.trans_eq
    (congrArg 𝓝 hgam_eq)

/-- Abel's Wronskian identity for `${}_2F_1(a, 1 - a; 1; x)` and `${}_2F_1(a, 1 - a; 1; 1 - x)`
on `(0, 1)` for `0 < a < 1`. -/
theorem wronskian_hypergeometric_symm_eq {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x * (1 - x) *
        (₂F₁ a (1 - a) 1 x * (-deriv (₂F₁ a (1 - a) 1) (1 - x)) -
          deriv (₂F₁ a (1 - a) 1) x * ₂F₁ a (1 - a) 1 (1 - x)) =
      -Real.sin (Real.pi * a) / Real.pi := by
  change hgSymWronskian a x = -Real.sin (Real.pi * a) / Real.pi
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (isPreconnected_Ioo : IsPreconnected (Set.Ioo (0 : ℝ) 1))
    (fun t ht ↦ (hasDerivAt_hgSymWronskian_zero a ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hasDerivAt_hgSymWronskian_zero a ht).deriv)
  have hF0 : Tendsto (₂F₁ a (1 - a) (1 : ℝ) : ℝ → ℝ) (𝓝[>] 0) (𝓝 1) := by
    have hc := (hasDerivAt_ordinaryHypergeometric a (1 - a) (c := (1 : ℝ))
      (fun n ↦ by positivity) (by simp : ‖(0 : ℝ)‖ < 1)).continuousAt
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg 𝓝 (ordinaryHypergeometric_zero a (1 - a) 1))
  have hF'0 : Tendsto (deriv (₂F₁ a (1 - a) 1)) (𝓝[>] 0) (𝓝 (a * (1 - a))) := by
    have heq : deriv (₂F₁ a (1 - a) 1) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t ↦ a * (1 - a) * ₂F₁ (a + 1) (2 - a) 2 t := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      have ht_norm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
      rw [deriv_ordinaryHypergeometric a (1 - a) (c := 1) (fun n ↦ by positivity) ht_norm,
        div_one]
      simp [show 1 - a + 1 = 2 - a by ring, show (1 : ℝ) + 1 = 2 by ring]
    have hc := (hasDerivAt_ordinaryHypergeometric (a + 1) (2 - a) (c := 2)
      (fun n ↦ by positivity) (by simp : ‖(0 : ℝ)‖ < 1)).continuousAt
    have hl : Tendsto (fun t ↦ a * (1 - a) * ₂F₁ (a + 1) (2 - a) 2 t) (𝓝[>] 0)
        (𝓝 (a * (1 - a))) := by
      simpa using (hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul (a * (1 - a))
    exact hl.congr' (heq.mono fun _ h ↦ h.symm)
  have h1mx : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp)
  have hW_lim : Tendsto (hgSymWronskian a) (𝓝[>] 0) (𝓝 (-Real.sin (Real.pi * a) / Real.pi)) := by
    have h1 := ((hF0.const_mul (-1 : ℝ)).mul (h1mx.mul
      (tendsto_mul_deriv_hypergeometric_one_sub_zero ha0 ha1))).sub
      ((h1mx.mul hF'0).mul (tendsto_mul_hypergeometric_one_sub_zero ha0 ha1))
    have hval : (-1 : ℝ) * 1 * (1 * (Real.sin (Real.pi * a) / Real.pi)) - 1 * (a * (1 - a)) * 0 =
        -Real.sin (Real.pi * a) / Real.pi := by ring
    rw [hval] at h1
    exact h1.congr fun t ↦ by simp only [hgSymWronskian]; ring
  have hC_lim : Tendsto (hgSymWronskian a) (𝓝[>] 0) (𝓝 C) :=
    tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ (hC t ht).symm)
  rw [hC x hx]
  exact tendsto_nhds_unique hC_lim hW_lim

end Papers.arxiv_2604_04799

end
