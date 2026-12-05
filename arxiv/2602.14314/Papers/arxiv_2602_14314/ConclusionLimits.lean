module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGamma
public import Papers.arxiv_2602_14314.Foundations

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 2 `q → 1` Limit Bridges and Section 5 Classical `2π / √3` Formula

This module formalizes under standard Lean axioms the `q → 1` limit bridges from Section 2 and the
classical `2π / √3` series from Section 5 of John M. Campbell's paper *"The construction of
$q$-analogues via $_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`):

1. **Section 2 `q → 1` limit bridges**:
   `tendsto_qBracket_one`, `tendsto_qPochhammer_cpow_div_one_sub_pow`, `tendsto_qGamma_limit`, and
   `tendsto_qGamma_real` (bridging to `QCalculus.tendsto_qGamma`).
2. **Section 5 classical `2π / √3` series**:
   `hasSum_two_pi_div_sqrt_three`, `two_pi_div_sqrt_three_eq_tsum`, and zero-padded `ℕ`-indexed
   variants `hasSum_two_pi_div_sqrt_three_ite` and `two_pi_div_sqrt_three_eq_tsum_ite`.

## Main declarations

* `Papers.arxiv_2602_14314.tendsto_qBracket_one`,
  `Papers.arxiv_2602_14314.tendsto_qPochhammer_cpow_div_one_sub_pow`,
  `Papers.arxiv_2602_14314.tendsto_qGamma_limit`,
  `Papers.arxiv_2602_14314.tendsto_qGamma_real`.
* `Papers.arxiv_2602_14314.hasSum_two_pi_div_sqrt_three`,
  `Papers.arxiv_2602_14314.two_pi_div_sqrt_three_eq_tsum`,
  `Papers.arxiv_2602_14314.hasSum_two_pi_div_sqrt_three_ite`,
  `Papers.arxiv_2602_14314.two_pi_div_sqrt_three_eq_tsum_ite`.

## Source correspondence

* `qaccelerateV238.tex`:
  - Section 2 (lines 145--157): `tendsto_qPochhammer_cpow_div_one_sub_pow`,
    `tendsto_qGamma_limit`, `tendsto_qGamma_real`, `tendsto_qBracket_one`.
  - Section 5 (lines 1616--1617): `hasSum_two_pi_div_sqrt_three`,
    `two_pi_div_sqrt_three_eq_tsum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Part 1: Section 2 `q → 1` Limit Bridges -/

section QToOneLimits

/-- Section 2 `q`-bracket limit `lim_{q → 1} (1 - q ^ n) / (1 - q) = n` for `n : ℕ`. -/
theorem tendsto_qBracket_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ (1 - q ^ n) / (1 - q)) (𝓝[≠] 1) (𝓝 (n : ℝ)) := by
  have hcont : Continuous (fun q : ℝ ↦ ∑ k ∈ range n, q ^ k) := by fun_prop
  have hlim : Tendsto (fun q : ℝ ↦ ∑ k ∈ range n, q ^ k) (𝓝[≠] 1) (𝓝 (n : ℝ)) := by
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : q ≠ 1 := hq
  have h1q : q - 1 ≠ 0 := sub_ne_zero.mpr hq'
  rw [geom_sum_eq hq']
  have h1q' : 1 - q ≠ 0 := sub_ne_zero.mpr hq'.symm
  field_simp [h1q, h1q']
  ring

/-- Section 2 `q`-Pochhammer limit `lim_{q → 1⁻} (q ^ a; q)_n / (1 - q) ^ n = (a)_n` for
`a : ℝ` and `n : ℕ`. -/
theorem tendsto_qPochhammer_cpow_div_one_sub_pow (a : ℝ) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (q ^ a) q n / (1 - q) ^ n)
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (pochhammer a n)) := by
  rw [pochhammer_eq_prod_range]
  have hfactor : ∀ k : ℕ,
      Tendsto (fun q : ℝ ↦ (1 - q ^ (a + k)) / (1 - q)) (𝓝[Set.Ioo 0 1] 1) (𝓝 (a + k)) := by
    intro k
    have hd : HasDerivAt (fun q : ℝ ↦ 1 - q ^ (a + k)) (-(a + k)) 1 := by
      have hr := (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero) (p := a + k)).const_sub 1
      simpa using hr
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    have hneg : Tendsto (fun q : ℝ ↦ -slope (fun q : ℝ ↦ 1 - q ^ (a + k)) 1 q)
        (𝓝[≠] 1) (𝓝 (a + k)) := by
      simpa using hslope.neg
    refine (hneg.mono_left (nhdsWithin_mono 1 fun q (hq : q ∈ Set.Ioo (0 : ℝ) 1) ↦
        hq.2.ne)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.2.ne
    simp only [slope_def_field, Real.one_rpow, sub_self, sub_zero]
    field_simp [h1q, hq1]
    ring
  have hprod : Tendsto (fun q : ℝ ↦ ∏ k ∈ range n, (1 - q ^ (a + k)) / (1 - q))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (∏ k ∈ range n, (a + k))) := by
    induction n with
    | zero => simp
    | succ m ih =>
      simp_rw [prod_range_succ]
      exact ih.mul (hfactor m)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : q ∈ Set.Ioo (0 : ℝ) 1)
  rw [TauCeti.qPochhammer_def, prod_div_distrib, prod_const, card_range]
  refine congrArg (· / (1 - q) ^ n) (prod_congr rfl fun k _ ↦ ?_)
  rw [Real.rpow_add hq.1, Real.rpow_natCast]

/-- Section 2 `q`-Gamma limit `lim_{q → 1⁻} Γ_q(z) = Γ(z)` for `0 < z.re` (bridging to
`QCalculus.tendsto_qGamma`). -/
theorem tendsto_qGamma_limit {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun q : ℝ ↦ QCalculus.qGamma q z) (𝓝[<] (1 : ℝ)) (𝓝 (Complex.Gamma z)) :=
  QCalculus.tendsto_qGamma hz

/-- Section 2 `q`-Gamma limit `lim_{q → 1⁻} Γ_q(x) = Γ(x)` for positive real `x : ℝ` along
`q ∈ (0, 1)`. -/
theorem tendsto_qGamma_real {x : ℝ} (hx : 0 < x) :
    Tendsto (fun q : ℝ ↦ QCalculus.qGamma q (x : ℂ)) (𝓝[Set.Ioo 0 1] 1)
      (𝓝 ((Real.Gamma x : ℝ) : ℂ)) := by
  have h := (QCalculus.tendsto_qGamma (z := (x : ℂ)) (by simpa using hx)).mono_left
    (nhdsWithin_mono 1 fun q (hq : q ∈ Set.Ioo (0 : ℝ) 1) ↦ hq.2)
  simpa only [Complex.Gamma_ofReal] using h

end QToOneLimits

/-! ### Part 2: Section 5 Classical `2π / √3` Formula -/

section ClassicalTwoPiDivSqrtThree

private lemma succ_mul_choose_two_succ (n : ℕ) :
    (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
      2 * (2 * n + 1) * Nat.choose (2 * n) n := by
  have h1 : (2 * n + 2) * Nat.choose (2 * n + 1) n =
      Nat.choose (2 * n + 2) (n + 1) * (n + 1) :=
    Nat.add_one_mul_choose_eq (2 * n + 1) n
  have h2 : (2 * n + 1) * Nat.choose (2 * n) n =
      Nat.choose (2 * n + 1) (n + 1) * (n + 1) :=
    Nat.add_one_mul_choose_eq (2 * n) n
  have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
    rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1)]
    congr 1
    omega
  rw [hsym] at h2
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  have hmul : Nat.choose (2 * n + 2) (n + 1) = 2 * Nat.choose (2 * n + 1) n := by
    apply Nat.mul_left_cancel hn1
    linarith
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, hmul]
  linarith

private lemma prod_even_div_odd_eq (n : ℕ) :
    (∏ i ∈ range n, (2 * (i : ℝ) + 2) / (2 * i + 3)) =
      (4 : ℝ) ^ n / (((2 * n + 1 : ℕ) : ℝ) * (Nat.choose (2 * n) n : ℝ)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_range_succ, ih]
    have hch_ne : (Nat.choose (2 * n) n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch1_ne : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hrel : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
      exact_mod_cast succ_mul_choose_two_succ n
    push_cast
    have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2n3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have hnum : (2 * (n : ℝ) + 2) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
        4 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
      linear_combination 2 * hrel
    field_simp [hch_ne, hch1_ne, h2n1, h2n3]
    rw [pow_succ]
    linear_combination (4 : ℝ) ^ n * (2 * (n : ℝ) + 3) * hnum

private lemma integral_sin_pow_odd_half_pi (n : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi / 2, Real.sin x ^ (2 * n + 1)) =
      (4 : ℝ) ^ n / (((2 * n + 1 : ℕ) : ℝ) * (Nat.choose (2 * n) n : ℝ)) := by
  have hint : Continuous fun x : ℝ ↦ Real.sin x ^ (2 * n + 1) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
    (hint.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) Real.pi)
  have hsym : (∫ x in Real.pi / 2..Real.pi, Real.sin x ^ (2 * n + 1)) =
      ∫ x in (0 : ℝ)..Real.pi / 2, Real.sin x ^ (2 * n + 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ Real.sin x ^ (2 * n + 1)) Real.pi (a := Real.pi / 2) (b := Real.pi)
    have heq : (fun x : ℝ ↦ Real.sin (Real.pi - x) ^ (2 * n + 1)) =
        fun x ↦ Real.sin x ^ (2 * n + 1) := by
      ext x; rw [Real.sin_pi_sub]
    rw [heq, sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    exact hcomp
  have htot := integral_sin_pow_odd (n := n)
  rw [← hsplit, hsym, ← two_mul] at htot
  rw [← prod_even_div_odd_eq]
  linarith

private lemma integral_sin_div_one_sub_three_quarters_sin_sq :
    (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ / (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2)) =
      4 * Real.pi / (3 * Real.sqrt 3) := by
  have hf : Continuous fun u : ℝ ↦ 4 / (1 + 3 * u ^ 2) :=
    continuous_const.div (by fun_prop) fun u ↦ by positivity
  have hcomp := intervalIntegral.integral_comp_mul_deriv
    (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := fun u ↦ 4 / (1 + 3 * u ^ 2))
    (a := Real.pi / 2) (b := 0)
    (fun θ _ ↦ Real.hasDerivAt_cos θ) (Real.continuous_sin.neg.continuousOn) hf
  rw [Real.cos_pi_div_two, Real.cos_zero] at hcomp
  have hrewrite : (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ / (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2)) =
      ∫ u in (0 : ℝ)..1, 4 / (1 + 3 * u ^ 2) := by
    have heq : ∀ θ : ℝ, -(Real.sin θ / (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2)) =
        (4 / (1 + 3 * Real.cos θ ^ 2)) * (-Real.sin θ) := fun θ ↦ by
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hden2 : 1 + 3 * Real.cos θ ^ 2 ≠ 0 := by positivity
      have h4' : 1 - (3 / 4 : ℝ) * Real.sin θ ^ 2 = (1 + 3 * Real.cos θ ^ 2) / 4 := by
        linear_combination -(3 / 4 : ℝ) * hsc
      rw [h4']
      field_simp [hden2]
    have hcomp' : (∫ θ in Real.pi / 2..0, 4 / (1 + 3 * Real.cos θ ^ 2) * -Real.sin θ) =
        ∫ u in (0 : ℝ)..1, 4 / (1 + 3 * u ^ 2) := by
      simpa [Function.comp_def] using hcomp
    calc
      (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ / (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2))
          = -∫ θ in Real.pi / 2..0, Real.sin θ / (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2) := by
            rw [intervalIntegral.integral_symm]
      _ = ∫ θ in Real.pi / 2..0, -(Real.sin θ / (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2)) := by
            rw [intervalIntegral.integral_neg]
      _ = ∫ θ in Real.pi / 2..0, 4 / (1 + 3 * Real.cos θ ^ 2) * -Real.sin θ :=
            intervalIntegral.integral_congr fun θ _ ↦ heq θ
      _ = ∫ u in (0 : ℝ)..1, 4 / (1 + 3 * u ^ 2) := hcomp'
  rw [hrewrite]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ (4 / Real.sqrt 3) * Real.arctan (Real.sqrt 3 * y))
        (4 / (1 + 3 * u ^ 2)) u := fun u _ ↦ by
    have hd := ((Real.hasDerivAt_arctan (Real.sqrt 3 * u)).comp u
      ((hasDerivAt_id u).const_mul (Real.sqrt 3))).const_mul (4 / Real.sqrt 3)
    refine hd.congr_deriv ?_
    have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hden2 : 1 + 3 * u ^ 2 ≠ 0 := by positivity
    have hsq : 1 + (Real.sqrt 3 * u) ^ 2 = 1 + 3 * u ^ 2 := by
      rw [mul_pow, hs3sq]
    rw [hsq]
    field_simp [hs3, hden2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf.intervalIntegrable 0 1)]
  have harctan : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
    rw [← Real.tan_pi_div_three, Real.arctan_tan (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  simp only [mul_one, mul_zero, Real.arctan_zero, sub_zero, harctan]
  ring

/-- Section 5 classical `2π / √3` series (`HasSum` form over `n : ℕ` shifted to `n + 1`):
`HasSum (fun n ↦ 3 ^ (n + 1) / ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1))) (2 * π / √3)`. -/
theorem hasSum_two_pi_div_sqrt_three :
    HasSum (fun n : ℕ ↦
        (3 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ)))
      (2 * Real.pi / Real.sqrt 3) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (Real.pi / 2))
  have hfin : MeasureTheory.IsFiniteMeasure μ := by
    rw [MeasureTheory.isFiniteMeasure_iff]
    simp [μ, Real.volume_Ioc]
  let F : ℕ → ℝ → ℝ := fun n θ ↦ (3 / 4 : ℝ) ^ n * Real.sin θ ^ (2 * n + 1)
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (F n) μ := fun n ↦
    (show Continuous (F n) by fun_prop).integrableOn_Ioc
  have hF_bound : ∀ n : ℕ, ∫ θ, ‖F n θ‖ ∂μ ≤ (Real.pi / 2) * (3 / 4 : ℝ) ^ n := by
    intro n
    have hle : ∀ᵐ θ ∂μ, ‖F n θ‖ ≤ (3 / 4 : ℝ) ^ n := by
      refine MeasureTheory.ae_of_all _ fun θ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ))
    have hconst : MeasureTheory.Integrable (fun _ : ℝ ↦ (3 / 4 : ℝ) ^ n) μ :=
      MeasureTheory.integrable_const ((3 / 4 : ℝ) ^ n)
    calc
      ∫ θ, ‖F n θ‖ ∂μ ≤ ∫ _ : ℝ, (3 / 4 : ℝ) ^ n ∂μ :=
        MeasureTheory.integral_mono_ae (hF_int n).norm hconst hle
      _ = (Real.pi / 2) * (3 / 4 : ℝ) ^ n := by
        rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real_def]
        simp [μ, Real.volume_Ioc, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi / 2)]
  have hsum_norm : Summable fun n : ℕ ↦ ∫ θ, ‖F n θ‖ ∂μ :=
    Summable.of_nonneg_of_le (fun n ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      hF_bound ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hpt : ∀ θ : ℝ, (∑' n : ℕ, F n θ) = Real.sin θ / (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2) := by
    intro θ
    have hr0 : 0 ≤ (3 / 4 : ℝ) * Real.sin θ ^ 2 := by positivity
    have hr1 : (3 / 4 : ℝ) * Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_le_one θ]
    have hgeom : (∑' n : ℕ, ((3 / 4 : ℝ) * Real.sin θ ^ 2) ^ n) =
        (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
    have hrew : (fun n : ℕ ↦ F n θ) = fun n ↦
        Real.sin θ * ((3 / 4 : ℝ) * Real.sin θ ^ 2) ^ n := by
      ext n
      dsimp only [F]
      rw [mul_pow, ← pow_mul, pow_succ']
      ring
    rw [hrew, tsum_mul_left, hgeom, ← div_eq_mul_inv]
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2, F n θ)
      (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ / (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2)) := by
    have hsum_on : Summable fun n : ℕ ↦ ∫ θ, F n θ ∂μ :=
      Summable.of_norm_bounded hsum_norm fun n ↦ MeasureTheory.norm_integral_le_integral_norm _
    have hs := hsum_on.hasSum
    rw [htsum_eq] at hs
    have hhs : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2, F n θ)
        (∫ θ in (0 : ℝ)..Real.pi / 2, ∑' n : ℕ, F n θ) := by
      simpa [μ, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] using hs
    have heq : (∫ θ in (0 : ℝ)..Real.pi / 2, ∑' n : ℕ, F n θ) =
        ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ / (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2) :=
      intervalIntegral.integral_congr fun θ _ ↦ hpt θ
    exact heq ▸ hhs
  have hterm : ∀ n : ℕ, (∫ θ in (0 : ℝ)..Real.pi / 2, F n θ) =
      (3 : ℝ) ^ n / (((2 * n + 1 : ℕ) : ℝ) * (Nat.choose (2 * n) n : ℝ)) := fun n ↦ by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_sin_pow_odd_half_pi, div_pow,
      div_mul_div_cancel₀ (by positivity)]
  have hsum1 : HasSum
      (fun n : ℕ ↦ (3 : ℝ) ^ n / (((2 * n + 1 : ℕ) : ℝ) * (Nat.choose (2 * n) n : ℝ)))
      (4 * Real.pi / (3 * Real.sqrt 3)) := by
    rw [← integral_sin_div_one_sub_three_quarters_sin_sq]
    exact hsum_int.congr_fun fun n ↦ (hterm n).symm
  have hsum2 := hsum1.mul_left (3 / 2 : ℝ)
  have hval : (3 / 2 : ℝ) * (4 * Real.pi / (3 * Real.sqrt 3)) = 2 * Real.pi / Real.sqrt 3 := by
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hs3]
    ring
  rw [hval] at hsum2
  refine hsum2.congr_fun fun n ↦ ?_
  have hrel : ((n + 1 : ℕ) : ℝ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
      2 * ((2 * n + 1 : ℕ) : ℝ) * (Nat.choose (2 * n) n : ℝ) := by
    exact_mod_cast succ_mul_choose_two_succ n
  have hch_ne : (Nat.choose (2 * n) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch1_ne : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hch_ne, hch1_ne, hn1, h2n1]
  rw [pow_succ']
  linear_combination -(3 : ℝ) ^ (n + 1) * hrel

/-- Section 5 classical `2π / √3` series (`tsum` form). -/
theorem two_pi_div_sqrt_three_eq_tsum :
    2 * Real.pi / Real.sqrt 3 =
      ∑' n : ℕ,
        (3 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ)) :=
  hasSum_two_pi_div_sqrt_three.tsum_eq.symm

/-- Zero-padded `n ≥ 1` `HasSum` variant of `hasSum_two_pi_div_sqrt_three`. -/
theorem hasSum_two_pi_div_sqrt_three_ite :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else
        (3 : ℝ) ^ n / ((n : ℝ) * (Nat.choose (2 * n) n : ℝ)))
      (2 * Real.pi / Real.sqrt 3) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa using hasSum_two_pi_div_sqrt_three

/-- Zero-padded `n ≥ 1` `tsum` variant of `two_pi_div_sqrt_three_eq_tsum`. -/
theorem two_pi_div_sqrt_three_eq_tsum_ite :
    2 * Real.pi / Real.sqrt 3 =
      ∑' n : ℕ, if n = 0 then 0 else
        (3 : ℝ) ^ n / ((n : ℝ) * (Nat.choose (2 * n) n : ℝ)) :=
  hasSum_two_pi_div_sqrt_three_ite.tsum_eq.symm

end ClassicalTwoPiDivSqrtThree

end Papers.arxiv_2602_14314
