module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a conjecture of
   Goldmakher", arXiv:2605.29111, https://arxiv.org/abs/2605.29111. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29111.Construction
public import PaperLib.NumberTheory.Pretentious.EulerProductBridge
public import PaperLib.NumberTheory.Pretentious.BoundedVariationAveraging

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Large Peak Estimate for $L(s, f)\zeta(s)$

Proof of the large peak lower bound for $|L(\sigma + i\xi, f)\zeta(\sigma + i\xi)|$ from
Section 3.2 of Alexander P. Mangerel, *"On a conjecture of Goldmakher"* (`arXiv:2605.29111`),
together with the prime-perturbation comparison estimates used in Section 5, all proved under
standard Lean axioms:

* `Papers.arxiv_2605_29111.phaseGain`: the pointwise phase gain
  $\Delta_f(p) = \mathrm{Re}((1 + f(p))(p^{-i\xi} - 1))$, with nonnegativity and an exact
  quadratic-free lower bound $\Delta_{f_{\xi, \delta}}(p) \ge \delta \gamma_p (1 - \gamma_p)$
  whenever $\gamma_p = \cos(\xi \log p) \ge 0$.
* `Papers.arxiv_2605_29111.exists_sum_phaseGain_counterFunc_ge`: uniform lower bound
  $\sum_{p \le x} \Delta_{f_{\xi, \delta}}(p) / p \ge c \delta \log \log x - C_1$ via
  periodic bounded-variation prime averaging on the sector $[\pi/4, \pi/3] \pmod{2\pi}$.
* `Papers.arxiv_2605_29111.exists_LSeries_mul_riemannZeta_ratio_bounds` and
  `Papers.arxiv_2605_29111.exists_LSeries_mul_riemannZeta_peak`: Euler-product ratio bounds
  and the large peak lower bound
  $|L(\sigma + i\xi, f)\zeta(\sigma + i\xi)| \gg (\sigma - 1)^{-c\delta}
  |L(\sigma, f)\zeta(\sigma)|$.
* `Papers.arxiv_2605_29111.abs_sum_phaseGain_sub_le_of_eq_on_primes_gt`,
  `Papers.arxiv_2605_29111.abs_primeReSum_sub_le_of_eq_on_primes_gt`,
  `Papers.arxiv_2605_29111.exists_sum_primesInRange_one_div_le`, and
  `Papers.arxiv_2605_29111.exists_LSeries_mul_riemannZeta_peak_perturbed`: perturbation bounds
  for functions agreeing with $f_{\xi, \delta}$ on primes $p > P_0$ with $P_0 \le \log x$.

## Main declarations

* `Papers.arxiv_2605_29111.phaseGain`, `Papers.arxiv_2605_29111.phaseGain_def`,
  `Papers.arxiv_2605_29111.phaseGain_counterFunc_nonneg`,
  `Papers.arxiv_2605_29111.phaseGain_counterFunc_ge_of_cos_nonneg`
* `Papers.arxiv_2605_29111.exists_sum_phaseGain_counterFunc_ge`
* `Papers.arxiv_2605_29111.exists_LSeries_mul_riemannZeta_ratio_bounds`,
  `Papers.arxiv_2605_29111.exists_LSeries_mul_riemannZeta_peak`
* `Papers.arxiv_2605_29111.abs_sum_phaseGain_sub_le_of_eq_on_primes_gt`,
  `Papers.arxiv_2605_29111.abs_primeReSum_sub_le_of_eq_on_primes_gt`,
  `Papers.arxiv_2605_29111.exists_sum_primesInRange_one_div_le`,
  `Papers.arxiv_2605_29111.exists_LSeries_mul_riemannZeta_peak_perturbed`

## Source correspondence

Corresponds to Section 3.2 and Section 5 of `GoldConjV3.tex`:
* `eq:toDelta`: `Papers.arxiv_2605_29111.exists_LSeries_mul_riemannZeta_ratio_bounds`
* `prop:xiPeak`: `Papers.arxiv_2605_29111.exists_LSeries_mul_riemannZeta_peak`
* `eq:xiPeakK`: `Papers.arxiv_2605_29111.abs_sum_phaseGain_sub_le_of_eq_on_primes_gt`,
  `Papers.arxiv_2605_29111.exists_LSeries_mul_riemannZeta_peak_perturbed`
* `eq:fKtofxiK`: `Papers.arxiv_2605_29111.abs_primeReSum_sub_le_of_eq_on_primes_gt`,
  `Papers.arxiv_2605_29111.exists_sum_primesInRange_one_div_le`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_29111

open Complex Finset
open scoped BigOperators

/-! ### Pointwise Phase Gain -/

/-- The pointwise phase gain $\Delta_f(p) = \mathrm{Re}((1 + f(p))(p^{-i\xi} - 1))$ at $p$. -/
noncomputable def phaseGain (f : ArithmeticFunction ℂ) (ξ : ℝ) (p : ℕ) : ℝ :=
  ((1 + f p) * ((p : ℂ) ^ (-(Complex.I * ξ)) - 1)).re

/-- Definitional unfolding of `phaseGain`. -/
theorem phaseGain_def (f : ArithmeticFunction ℂ) (ξ : ℝ) (p : ℕ) :
    phaseGain f ξ p = ((1 + f p) * ((p : ℂ) ^ (-(Complex.I * ξ)) - 1)).re :=
  rfl

/-- For $\delta \in (0, 1/2)$, $\xi \in \mathbb{R}$, and every prime $p$, the pointwise phase gain
$\Delta_{f_{\xi, \delta}}(p)$ is nonnegative. -/
theorem phaseGain_counterFunc_nonneg (ξ : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {p : ℕ} (hp : p.Prime) : 0 ≤ phaseGain (counterFunc ξ δ) ξ p := by
  have hneg :
      phaseGain (counterFunc ξ δ) ξ p =
        -((1 - (p : ℂ) ^ (-(Complex.I * ξ))) * (1 + counterFunc ξ δ p)).re := by
    rw [phaseGain_def, ← Complex.neg_re]; congr 1; ring
  rw [hneg, neg_nonneg]
  exact re_one_sub_cpow_mul_one_add_counterPrimeVal_nonpos ξ hδ hp

/-- Explicit trigonometric expansion of `phaseGain (counterFunc ξ δ) ξ p` at a prime `p`. -/
private lemma phaseGain_counterFunc_eq (ξ δ : ℝ) {p : ℕ} (hp : p.Prime) :
    phaseGain (counterFunc ξ δ) ξ p =
      counterImagPart ξ δ p * Real.sin (ξ * Real.log (p : ℝ)) -
        (1 - Real.cos (ξ * Real.log (p : ℝ))) * (1 + counterRealPart ξ δ p) := by
  rw [phaseGain_def, counterFunc_prime ξ δ hp]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcpow : (p : ℂ) ^ (-(Complex.I * (ξ : ℂ))) =
      (Real.cos (ξ * Real.log (p : ℝ)) : ℂ) -
        (Real.sin (ξ * Real.log (p : ℝ)) : ℂ) * Complex.I := by
    rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg p)]
    have hexp : ((Real.log (p : ℝ) : ℂ) * -(Complex.I * (ξ : ℂ))) =
        ((-(ξ * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hcpow]
  simp only [counterPrimeVal_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Whenever $\delta \in (0, 1/2)$, $p$ is prime, and $\gamma_p = \cos(\xi \log p) \ge 0$, the
pointwise phase gain satisfies $\Delta_{f_{\xi, \delta}}(p) \ge \delta \gamma_p (1 - \gamma_p)$. -/
theorem phaseGain_counterFunc_ge_of_cos_nonneg {ξ δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {p : ℕ} (hp : p.Prime)
    (hγ : 0 ≤ Real.cos (ξ * Real.log (p : ℝ))) :
    δ * Real.cos (ξ * Real.log (p : ℝ)) * (1 - Real.cos (ξ * Real.log (p : ℝ))) ≤
      phaseGain (counterFunc ξ δ) ξ p := by
  have hnn : 0 ≤ phaseGain (counterFunc ξ δ) ξ p := phaseGain_counterFunc_nonneg ξ hδ hp
  rw [phaseGain_counterFunc_eq ξ δ hp] at hnn ⊢
  set γ : ℝ := Real.cos (ξ * Real.log (p : ℝ))
  set σ : ℝ := Real.sin (ξ * Real.log (p : ℝ))
  set R : ℝ := counterRealPart ξ δ p
  set A : ℝ := (1 - γ) * (1 + R)
  set B : ℝ := counterImagPart ξ δ p * σ
  have hR_eq : R = (1 - δ) * γ := by
    dsimp only [R]; rw [counterRealPart_def]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hγ)
  have hγ_le : γ ≤ 1 := Real.cos_le_one _
  have hR_nn : 0 ≤ R := by rw [hR_eq]; exact mul_nonneg (by linarith [hδ.2]) hγ
  have hR_le : R ≤ 1 := by rw [hR_eq]; nlinarith [hδ.1, hδ.2]
  have h1R2_nn : 0 ≤ 1 - R ^ 2 := by nlinarith
  have hB_eq : B = |σ| * Real.sqrt (1 - R ^ 2) := by
    dsimp only [B]; rw [counterImagPart_def, ← unimodularSign_mul_eq_abs σ]; ring
  have hB_le : B ≤ 1 := by
    rw [hB_eq]
    have h1 := mul_le_mul (Real.abs_sin_le_one (ξ * Real.log (p : ℝ)))
      (Real.sqrt_le_one.mpr (by nlinarith : 1 - R ^ 2 ≤ 1)) (Real.sqrt_nonneg _) zero_le_one
    linarith
  have hB_sq : B ^ 2 = (1 - R ^ 2) * (1 - γ ^ 2) := by
    rw [hB_eq, mul_pow, sq_abs, Real.sq_sqrt h1R2_nn, Real.sin_sq]; ring
  have hsq_diff : B ^ 2 - A ^ 2 = 2 * (1 - γ) * (1 + R) * (δ * γ) := by
    rw [hB_sq]; dsimp only [A]; rw [hR_eq]; ring
  have h2_ge : 2 * (δ * γ * (1 - γ)) ≤ B ^ 2 - A ^ 2 := by
    rw [hsq_diff]
    have hfac_nn : 0 ≤ 2 * (1 - γ) * (δ * γ) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hγ_le)) (mul_nonneg hδ.1.le hγ)
    nlinarith
  have hsq_le : B ^ 2 - A ^ 2 ≤ 2 * (B - A) := by
    have : B ^ 2 - A ^ 2 = (B + A) * (B - A) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hnn
  linarith

/-! ### Periodic Sector Indicator and Prime-Sum Phase Gain Lower Bound -/

/-- The `2π`-periodic indicator function of the angular sector `[π / 4, π / 3]` modulo `2π`. -/
private noncomputable def sectorIndicator (u : ℝ) : ℝ :=
  Set.indicator (Set.Icc (Real.pi / 4) (Real.pi / 3)) (fun _ ↦ (1 : ℝ))
    (u - (⌊u / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi))

private lemma sectorIndicator_periodic (u : ℝ) :
    sectorIndicator (u + 2 * Real.pi) = sectorIndicator u := by
  dsimp only [sectorIndicator]
  have hT : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show (u + 2 * Real.pi) / (2 * Real.pi) = u / (2 * Real.pi) + 1 by rw [add_div, div_self hT],
    Int.floor_add_one]
  congr 1; push_cast; ring

private lemma abs_sectorIndicator_le_one (u : ℝ) : |sectorIndicator u| ≤ 1 := by
  dsimp only [sectorIndicator]
  by_cases h : u - (⌊u / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ∈ Set.Icc (Real.pi / 4) (Real.pi / 3)
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

private lemma sectorIndicator_eqOn_Icc :
    Set.EqOn sectorIndicator
      (Set.indicator (Set.Icc (Real.pi / 4) (Real.pi / 3)) (fun _ ↦ (1 : ℝ)))
      (Set.Icc 0 (2 * Real.pi)) := by
  intro u hu
  dsimp only [sectorIndicator]
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hfl : ⌊(2 * Real.pi) / (2 * Real.pi)⌋ = 1 := by rw [div_self hT.ne']; exact Int.floor_one
    rw [hfl, Int.cast_one, one_mul, sub_self]
    have h0 : (0 : ℝ) ∉ Set.Icc (Real.pi / 4) (Real.pi / 3) := fun h ↦ by
      linarith [h.1, Real.pi_pos]
    have h2 : (2 * Real.pi : ℝ) ∉ Set.Icc (Real.pi / 4) (Real.pi / 3) := fun h ↦ by
      linarith [h.2, Real.pi_pos]
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h2]
  · have hfl : ⌊u / (2 * Real.pi)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg hu.1 hT.le, (div_lt_one hT).mpr hlt⟩
    rw [hfl, Int.cast_zero, zero_mul, sub_zero]

private lemma eVariationOn_sectorIndicator_eq :
    eVariationOn sectorIndicator (Set.Icc 0 (2 * Real.pi)) =
      eVariationOn (Set.indicator (Set.Icc (Real.pi / 4) (Real.pi / 3)) (fun _ ↦ (1 : ℝ)))
        (Set.Icc 0 (2 * Real.pi)) :=
  eVariationOn.eq_of_eqOn sectorIndicator_eqOn_Icc

private lemma integral_sectorIndicator :
    ∫ u in (0 : ℝ)..(2 * Real.pi), sectorIndicator u = Real.pi / 12 := by
  have h0_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcongr :
      ∫ u in (0 : ℝ)..(2 * Real.pi), sectorIndicator u =
        ∫ u in (0 : ℝ)..(2 * Real.pi),
          Set.indicator (Set.Icc (Real.pi / 4) (Real.pi / 3)) (fun _ ↦ (1 : ℝ)) u :=
    intervalIntegral.integral_congr fun u hu ↦
      sectorIndicator_eqOn_Icc (Set.uIcc_of_le h0_le ▸ hu)
  rw [hcongr, intervalIntegral.integral_of_le h0_le,
    MeasureTheory.setIntegral_indicator measurableSet_Icc]
  have hinter :
      Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ Set.Icc (Real.pi / 4) (Real.pi / 3) =
        Set.Icc (Real.pi / 4) (Real.pi / 3) :=
    Set.inter_eq_right.mpr fun _ hu ↦
      ⟨by linarith [Real.pi_pos, hu.1], by linarith [Real.pi_pos, hu.2]⟩
  rw [hinter, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    MeasureTheory.Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

private lemma phaseGain_counterFunc_ge_sectorIndicator (ξ : ℝ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {p : ℕ} (hp : p.Prime) :
    (δ / 8) * sectorIndicator (ξ * Real.log (p : ℝ)) ≤ phaseGain (counterFunc ξ δ) ξ p := by
  set u : ℝ := ξ * Real.log (p : ℝ)
  set v : ℝ := u - (⌊u / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  dsimp only [sectorIndicator]
  by_cases hv : v ∈ Set.Icc (Real.pi / 4) (Real.pi / 3)
  · rw [Set.indicator_of_mem hv, mul_one]
    have hcos_eq : Real.cos u = Real.cos v := by
      rw [show u = v + (⌊u / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by dsimp only [v]; ring]
      exact Real.cos_add_int_mul_two_pi v ⌊u / (2 * Real.pi)⌋
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos u := by
      rw [hcos_eq, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hv.1, Real.pi_pos])
        (by linarith [Real.pi_pos]) hv.2
    have hcos_le : Real.cos u ≤ 3 / 4 := by
      have h1 : Real.cos u ≤ Real.cos (Real.pi / 4) := by
        rw [hcos_eq]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [hv.2, Real.pi_pos]) hv.1
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [Real.cos_pi_div_four] at h1; linarith
    have hquad : (1 / 8 : ℝ) ≤ Real.cos u * (1 - Real.cos u) := by nlinarith
    have hprod : δ / 8 ≤ δ * Real.cos u * (1 - Real.cos u) := by
      have hmul := mul_le_mul_of_nonneg_left hquad hδ.1.le; linarith
    exact hprod.trans (phaseGain_counterFunc_ge_of_cos_nonneg hδ hp (by linarith))
  · rw [Set.indicator_of_notMem hv, mul_zero]
    exact phaseGain_counterFunc_nonneg ξ hδ hp

/-- Uniform lower bound on the prime sum of the pointwise phase gain $\Delta_{f_{\xi, \delta}}(p)$:
there exist absolute constants $c, C_1 > 0$ and $x_0 \ge 3$ such that for all $x \ge x_0$,
$\alpha \in (0, 1/2)$, and $\delta \in (0, 1/2)$, with $\xi = (\log x)^{-\alpha}$,
$c \delta \log \log x - C_1 \le \sum_{p \le x} \Delta_{f_{\xi, \delta}}(p) / p$. -/
theorem exists_sum_phaseGain_counterFunc_ge :
    ∃ c C₁ x₀ : ℝ, 0 < c ∧ 0 < C₁ ∧ 3 ≤ x₀ ∧
      ∀ {x α δ : ℝ}, x₀ ≤ x → α ∈ Set.Ioo (0 : ℝ) (1 / 2) → δ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        let ξ : ℝ := (Real.log x) ^ (-α)
        c * δ * Real.log (Real.log x) - C₁ ≤
          ∑ p ∈ Pretentious.primesInRange 0 x, phaseGain (counterFunc ξ δ) ξ p / (p : ℝ) := by
  obtain ⟨c_bv, C_bv, hc_bv, hC_bv, hbv_est⟩ :=
    Pretentious.exists_abs_sum_primesInRange_periodic_bv_div_sub_le
  let L₀ : ℝ := max 1 (c_bv * (Real.log 3) ^ 2)
  have hL₀_ge1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀_ge1
  have hlogL₀_nn : 0 ≤ Real.log L₀ := Real.log_nonneg hL₀_ge1
  let C₁ : ℝ := (Real.log L₀ / 24 + 3 * C_bv) / 16
  let x₀ : ℝ := Real.exp (max 2 L₀)
  have hx₀_ge3 : 3 ≤ x₀ :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2).trans
      (Real.exp_le_exp.mpr (le_max_left _ _))
  refine ⟨1 / 384, C₁, x₀, by norm_num, by positivity, hx₀_ge3, fun {x α δ} hx hα hδ ↦ ?_⟩
  dsimp only
  set ξ : ℝ := (Real.log x) ^ (-α)
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : max 2 L₀ ≤ Real.log x := by
    rw [← Real.log_exp (max 2 L₀)]; exact Real.log_le_log (Real.exp_pos _) hx
  have hlogx_ge2 : 2 ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
  have hlogx_geL₀ : L₀ ≤ Real.log x := (le_max_right _ _).trans hlogx_ge
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx_ge1
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos hlogx_pos (-α)
  have hξ_le1 : ξ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlogx_ge1 (by linarith [hα.1])
  let W₀ : ℝ := Real.exp L₀
  let w : ℝ := max W₀ (Real.exp ((Real.log x) ^ α))
  have hw2 : 2 ≤ w :=
    ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr hL₀_ge1)).trans (le_max_left _ _)
  have hwx : w ≤ x := max_le
    ((Real.exp_le_exp.mpr hlogx_geL₀).trans (Real.exp_log hx_pos).le)
    ((Real.exp_le_exp.mpr ((Real.rpow_le_rpow_of_exponent_le hlogx_ge1
      (by linarith [hα.2])).trans (Real.rpow_one _).le)).trans (Real.exp_log hx_pos).le)
  have hlogw_ge_L₀ : L₀ ≤ Real.log w := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) (le_max_left _ _)
  have hlogw_pos : 0 < Real.log w := lt_of_lt_of_le hL₀_pos hlogw_ge_L₀
  have hlogw_ge_pow : (Real.log x) ^ α ≤ Real.log w := by
    rw [← Real.log_exp ((Real.log x) ^ α)]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have htw : 1 ≤ |ξ| * Real.log w := by
    rw [abs_of_pos hξ_pos]
    calc (1 : ℝ) = (Real.log x) ^ (-α + α) := by rw [neg_add_cancel, Real.rpow_zero]
      _ = ξ * (Real.log x) ^ α := Real.rpow_add hlogx_pos (-α) α
      _ ≤ ξ * Real.log w := mul_le_mul_of_nonneg_left hlogw_ge_pow hξ_pos.le
  have hcut : c_bv * (Real.log (2 + |ξ|)) ^ 2 ≤ Real.log w := by
    rw [abs_of_pos hξ_pos]
    have hlog_le : Real.log (2 + ξ) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (2 + ξ)) ^ 2 ≤ (Real.log 3) ^ 2 := by nlinarith
    exact ((mul_le_mul_of_nonneg_left hsq hc_bv.le).trans (le_max_right _ _)).trans hlogw_ge_L₀
  have hbv : BoundedVariationOn sectorIndicator (Set.Icc 0 (2 * Real.pi)) := by
    rw [BoundedVariationOn, eVariationOn_sectorIndicator_eq]
    exact Pretentious.boundedVariationOn_indicator_of_ordConnected Set.ordConnected_Icc _
  have hvar : (eVariationOn sectorIndicator (Set.Icc 0 (2 * Real.pi))).toReal ≤ 2 := by
    rw [eVariationOn_sectorIndicator_eq]
    exact Pretentious.eVariationOn_indicator_of_ordConnected_le Set.ordConnected_Icc _
  have hest := hbv_est sectorIndicator_periodic hbv abs_sectorIndicator_le_one hw2 hwx htw hcut
  have hmean : (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), sectorIndicator u = 1 / 24 := by
    rw [integral_sectorIndicator]; field_simp [Real.pi_ne_zero]; ring
  rw [hmean] at hest
  have hloglogw_le : Real.log (Real.log w) ≤ (1 / 2) * Real.log (Real.log x) + Real.log L₀ := by
    dsimp only [w]
    rcases le_total W₀ (Real.exp ((Real.log x) ^ α)) with hle | hle
    · rw [max_eq_right hle, Real.log_exp, Real.log_rpow hlogx_pos]
      have := mul_le_mul_of_nonneg_right hα.2.le hloglogx_nn; linarith
    · rw [max_eq_left hle, Real.log_exp]; linarith
  have hlog_ratio :
      (1 / 2) * Real.log (Real.log x) - Real.log L₀ ≤ Real.log (Real.log x / Real.log w) := by
    rw [Real.log_div hlogx_pos.ne' hlogw_pos.ne']; linarith
  have hsum_sec :
      (1 / 48) * Real.log (Real.log x) - (Real.log L₀ / 24 + 3 * C_bv) ≤
        ∑ p ∈ Pretentious.primesInRange w x,
          sectorIndicator (ξ * Real.log (p : ℝ)) / (p : ℝ) := by
    have habs := (abs_le.mp hest).1
    have hC3 : C_bv * ((eVariationOn sectorIndicator (Set.Icc 0 (2 * Real.pi))).toReal + 1) ≤
        3 * C_bv := by nlinarith
    linarith
  have hsub : Pretentious.primesInRange w x ⊆ Pretentious.primesInRange 0 x :=
    Pretentious.primesInRange_subset_primesInRange (by linarith) le_rfl
  calc
    (1 / 384 : ℝ) * δ * Real.log (Real.log x) - C₁
      ≤ (δ / 8) * ((1 / 48) * Real.log (Real.log x) - (Real.log L₀ / 24 + 3 * C_bv)) := by
        dsimp only [C₁]; have : 0 ≤ Real.log L₀ / 24 + 3 * C_bv := by positivity
        nlinarith [hδ.1, hδ.2]
    _ ≤ (δ / 8) * ∑ p ∈ Pretentious.primesInRange w x,
          sectorIndicator (ξ * Real.log (p : ℝ)) / (p : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_sec (by linarith [hδ.1])
    _ = ∑ p ∈ Pretentious.primesInRange w x,
          (δ / 8) * sectorIndicator (ξ * Real.log (p : ℝ)) / (p : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ p ∈ Pretentious.primesInRange w x, phaseGain (counterFunc ξ δ) ξ p / (p : ℝ) :=
        Finset.sum_le_sum fun p hp ↦ div_le_div_of_nonneg_right
          (phaseGain_counterFunc_ge_sectorIndicator ξ hδ (Pretentious.mem_primesInRange.mp hp).1)
          (Nat.cast_nonneg p)
    _ ≤ ∑ p ∈ Pretentious.primesInRange 0 x, phaseGain (counterFunc ξ δ) ξ p / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ div_nonneg
          (phaseGain_counterFunc_nonneg ξ hδ (Pretentious.mem_primesInRange.mp hp).1)
          (Nat.cast_nonneg p)

/-! ### Euler-Product Ratio Bounds and Large Peak Estimate -/

/-- Two-sided Euler-product ratio bounds relating $|L(\sigma + i\xi, f)\zeta(\sigma + i\xi)|$ to
$|L(\sigma, f)\zeta(\sigma)| \exp(\sum_{p \le x} \Delta_f(p)/p)$ for any $f \in \mathcal{F}$ and
$\sigma = 1 + 1 / \log x$. -/
theorem exists_LSeries_mul_riemannZeta_ratio_bounds :
    ∃ c_rat C_rat : ℝ, 0 < c_rat ∧ 0 < C_rat ∧
      ∀ {f : ArithmeticFunction ℂ}, IsOneBoundedCompMult f → ∀ (ξ : ℝ) {x : ℝ}, 3 ≤ x →
        let σ : ℝ := 1 + 1 / Real.log x
        c_rat * Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, phaseGain f ξ p / (p : ℝ)) *
            (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) ≤
          ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) *
            riemannZeta ((σ : ℂ) + Complex.I * ξ)‖ ∧
        ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) *
            riemannZeta ((σ : ℂ) + Complex.I * ξ)‖ ≤
          C_rat * Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, phaseGain f ξ p / (p : ℝ)) *
            (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) := by
  obtain ⟨c_ep, C_ep, hc_ep, hC_ep, hep⟩ :=
    Pretentious.exists_norm_LSeries_bounds_of_isCompletelyMultiplicative
  refine ⟨(c_ep / C_ep) ^ 2, (C_ep / c_ep) ^ 2, by positivity, by positivity,
    fun {f} hf ξ {x} hx ↦ ?_⟩
  dsimp only
  set σ : ℝ := 1 + 1 / Real.log x
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hζ_cm : (ArithmeticFunction.zeta : ArithmeticFunction ℂ).IsCompletelyMultiplicative :=
    Pretentious.archTwist_zero_param ▸ Pretentious.isCompletelyMultiplicative_archTwist 0
  have hζ_bd : ∀ n, ‖(ArithmeticFunction.zeta : ArithmeticFunction ℂ) n‖ ≤ 1 :=
    Pretentious.archTwist_zero_param ▸ Pretentious.norm_archTwist_le_one 0
  have hsξ_eq :
      (1 : ℂ) + 1 / (Real.log x : ℂ) + Complex.I * (ξ : ℂ) = (σ : ℂ) + Complex.I * (ξ : ℂ) := by
    dsimp only [σ]; push_cast; rfl
  have hs0_eq : (1 : ℂ) + 1 / (Real.log x : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = (σ : ℂ) := by
    dsimp only [σ]; push_cast; ring
  have hsξ_re : 1 < ((σ : ℂ) + Complex.I * (ξ : ℂ)).re := by
    have : ((σ : ℂ) + Complex.I * (ξ : ℂ)).re = 1 + 1 / Real.log x := by simp [σ]
    linarith [show 0 < 1 / Real.log x by positivity]
  have hs0_re : 1 < (σ : ℂ).re := by
    have : (σ : ℂ).re = 1 + 1 / Real.log x := by simp [σ]
    linarith [show 0 < 1 / Real.log x by positivity]
  have hζξ_eq : LSeries (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)
      ((σ : ℂ) + Complex.I * ξ) = riemannZeta ((σ : ℂ) + Complex.I * ξ) :=
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsξ_re
  have hζ0_eq : LSeries (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) (σ : ℂ) =
      riemannZeta (σ : ℂ) := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs0_re
  have hfξ := hep hf.1 hf.2 ξ hx; rw [hsξ_eq] at hfξ
  have hf0 := hep hf.1 hf.2 0 hx; rw [hs0_eq] at hf0
  have hζξ := hep hζ_cm hζ_bd ξ hx; rw [hsξ_eq, hζξ_eq] at hζξ
  have hζ0 := hep hζ_cm hζ_bd 0 hx; rw [hs0_eq, hζ0_eq] at hζ0
  set Sfξ := ∑ p ∈ Pretentious.primesInRange 0 x, (f p * (p : ℂ) ^ (-(Complex.I * ξ))).re / (p : ℝ)
  set Sζξ := ∑ p ∈ Pretentious.primesInRange 0 x,
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) p * (p : ℂ) ^ (-(Complex.I * ξ))).re / (p : ℝ)
  set Sf0 := ∑ p ∈ Pretentious.primesInRange 0 x,
    (f p * (p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ)))).re / (p : ℝ)
  set Sζ0 := ∑ p ∈ Pretentious.primesInRange 0 x,
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) p *
      (p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ)))).re / (p : ℝ)
  set D := ∑ p ∈ Pretentious.primesInRange 0 x, phaseGain f ξ p / (p : ℝ)
  have hD_eq : Sfξ + Sζξ = D + (Sf0 + Sζ0) := by
    dsimp only [Sfξ, Sζξ, Sf0, Sζ0, D]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp0 : p ≠ 0 := (Pretentious.mem_primesInRange.mp hp).1.ne_zero
    have hζp : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) p = 1 := by
      simp [ArithmeticFunction.zeta_apply, hp0]
    have hpow0 : (p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ))) = 1 := by simp
    rw [hζp, hpow0, one_mul, mul_one, phaseGain_def,
      show (1 + f p) * ((p : ℂ) ^ (-(Complex.I * ξ)) - 1) =
        f p * (p : ℂ) ^ (-(Complex.I * ξ)) + (p : ℂ) ^ (-(Complex.I * ξ)) - f p - 1 by ring]
    simp only [Complex.sub_re, Complex.add_re, mul_one, Complex.one_re]; ring
  have hξ_lo : c_ep ^ 2 * Real.exp (Sfξ + Sζξ) ≤
      ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) *
        riemannZeta ((σ : ℂ) + Complex.I * ξ)‖ := by
    rw [norm_mul, Real.exp_add]
    exact (by ring : c_ep ^ 2 * (Real.exp Sfξ * Real.exp Sζξ) = _).trans_le
      (mul_le_mul hfξ.1 hζξ.1 (by positivity) (norm_nonneg _))
  have hξ_hi : ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) *
        riemannZeta ((σ : ℂ) + Complex.I * ξ)‖ ≤ C_ep ^ 2 * Real.exp (Sfξ + Sζξ) := by
    rw [norm_mul, Real.exp_add]
    exact (mul_le_mul hfξ.2 hζξ.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h0_lo : c_ep ^ 2 * Real.exp (Sf0 + Sζ0) ≤
      ‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖ := by
    rw [Real.exp_add]
    exact (by ring : c_ep ^ 2 * (Real.exp Sf0 * Real.exp Sζ0) = _).trans_le
      (mul_le_mul hf0.1 hζ0.1 (by positivity) (norm_nonneg _))
  have h0_hi : ‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖ ≤
      C_ep ^ 2 * Real.exp (Sf0 + Sζ0) := by
    rw [Real.exp_add]
    exact (mul_le_mul hf0.2 hζ0.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · calc (c_ep / C_ep) ^ 2 * Real.exp D * (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖)
        ≤ (c_ep / C_ep) ^ 2 * Real.exp D * (C_ep ^ 2 * Real.exp (Sf0 + Sζ0)) :=
          mul_le_mul_of_nonneg_left h0_hi (by positivity)
      _ = c_ep ^ 2 * Real.exp (Sfξ + Sζξ) := by
          rw [hD_eq, Real.exp_add D (Sf0 + Sζ0)]; field_simp [hC_ep.ne']
      _ ≤ _ := hξ_lo
  · calc ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) * riemannZeta ((σ : ℂ) + Complex.I * ξ)‖
        ≤ C_ep ^ 2 * Real.exp (Sfξ + Sζξ) := hξ_hi
      _ = (C_ep / c_ep) ^ 2 * Real.exp D * (c_ep ^ 2 * Real.exp (Sf0 + Sζ0)) := by
          rw [hD_eq, Real.exp_add D (Sf0 + Sζ0)]; field_simp [hc_ep.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h0_lo (by positivity)

private lemma rpow_inv_log_eq_exp {x c δ : ℝ} (hlogx : 0 < Real.log x) :
    ((1 + 1 / Real.log x) - 1) ^ (-c * δ) = Real.exp (c * δ * Real.log (Real.log x)) := by
  rw [show (1 + 1 / Real.log x) - 1 = (Real.log x)⁻¹ by rw [add_sub_cancel_left, one_div],
    Real.rpow_def_of_pos (inv_pos.mpr hlogx), Real.log_inv]
  congr 1; ring

/-- Large peak lower bound for $L(s, f_{\xi, \delta})\zeta(s)$: there exist absolute constants
$c, \delta_0, C_{\mathrm{pk}} > 0$ and $x_0 \ge 3$ such that for all $x \ge x_0$,
$\alpha \in (0, 1/2)$, and $\delta \in (0, \delta_0)$, with $\sigma = 1 + 1 / \log x$,
$\xi = (\log x)^{-\alpha}$, and $f = f_{\xi, \delta}$,
$C_{\mathrm{pk}} (\sigma - 1)^{-c\delta} \|L(f, \sigma)\| \|\zeta(\sigma)\| \le
  \|L(f, \sigma + i\xi)\zeta(\sigma + i\xi)\|$. -/
theorem exists_LSeries_mul_riemannZeta_peak :
    ∃ c δ₀ C_pk x₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ 0 < C_pk ∧ 3 ≤ x₀ ∧
      ∀ {x α δ : ℝ}, x₀ ≤ x → α ∈ Set.Ioo (0 : ℝ) (1 / 2) → δ ∈ Set.Ioo (0 : ℝ) δ₀ →
        let σ : ℝ := 1 + 1 / Real.log x
        let ξ : ℝ := (Real.log x) ^ (-α)
        let f : ArithmeticFunction ℂ := counterFunc ξ δ
        C_pk * (σ - 1) ^ (-c * δ) *
            (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) ≤
          ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) *
            riemannZeta ((σ : ℂ) + Complex.I * ξ)‖ := by
  obtain ⟨c, C₁, x₀, hc, _, hx₀, hgain⟩ := exists_sum_phaseGain_counterFunc_ge
  obtain ⟨c_rat, _, hc_rat, _, hrat⟩ := exists_LSeries_mul_riemannZeta_ratio_bounds
  refine ⟨c, 1 / 2, c_rat * Real.exp (-C₁), x₀, hc, by norm_num, by positivity, hx₀,
    fun {x α δ} hx hα hδ ↦ ?_⟩
  dsimp only
  set σ : ℝ := 1 + 1 / Real.log x
  set ξ : ℝ := (Real.log x) ^ (-α)
  set f : ArithmeticFunction ℂ := counterFunc ξ δ
  have hx3 : 3 ≤ x := hx₀.trans hx
  have hexp_le :
      Real.exp (-C₁) * (σ - 1) ^ (-c * δ) ≤
        Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, phaseGain f ξ p / (p : ℝ)) := by
    rw [rpow_inv_log_eq_exp (Real.log_pos (by linarith)), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hgain hx hα hδ])
  calc
    c_rat * Real.exp (-C₁) * (σ - 1) ^ (-c * δ) *
        (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖)
      = c_rat * (Real.exp (-C₁) * (σ - 1) ^ (-c * δ)) *
          (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) := by ring
    _ ≤ c_rat * Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, phaseGain f ξ p / (p : ℝ)) *
          (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hc_rat.le) (by positivity)
    _ ≤ _ := (hrat (isOneBoundedCompMult_counterFunc ξ hδ) ξ hx3).1

/-! ### Prime-Perturbation Comparisons and Perturbed Peak Estimate -/

/-- General perturbation bound for prime reciprocal sums agreeing above `P₀`. -/
private lemma abs_sum_primesInRange_sub_le {F G : ℕ → ℝ} {M P₀ : ℝ} (hM : 0 ≤ M)
    (heq : ∀ p : ℕ, p.Prime → P₀ < (p : ℝ) → F p = G p)
    (hbd : ∀ p : ℕ, p.Prime → |F p - G p| ≤ M) (x : ℝ) :
    |∑ p ∈ Pretentious.primesInRange 0 x, F p / (p : ℝ) -
      ∑ p ∈ Pretentious.primesInRange 0 x, G p / (p : ℝ)| ≤
      M * ∑ p ∈ Pretentious.primesInRange 0 P₀, 1 / (p : ℝ) := by
  classical
  rw [← Finset.sum_sub_distrib]
  let S : Finset ℕ := (Pretentious.primesInRange 0 x).filter (fun p : ℕ ↦ (p : ℝ) ≤ P₀)
  have hS_sub : S ⊆ Pretentious.primesInRange 0 P₀ := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpx, hpP₀⟩
    rcases Pretentious.mem_primesInRange.mp hpx with ⟨hpr, h0, _⟩
    exact Pretentious.mem_primesInRange.mpr ⟨hpr, h0, hpP₀⟩
  have hrestrict :
      ∑ p ∈ Pretentious.primesInRange 0 x, (F p / (p : ℝ) - G p / (p : ℝ)) =
        ∑ p ∈ S, (F p / (p : ℝ) - G p / (p : ℝ)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpx hnotS ↦ ?_
    have hgt : P₀ < (p : ℝ) := lt_of_not_ge fun hle ↦ hnotS (Finset.mem_filter.mpr ⟨hpx, hle⟩)
    rw [heq p (Pretentious.mem_primesInRange.mp hpx).1 hgt, sub_self]
  rw [hrestrict, Finset.mul_sum]
  calc
    |∑ p ∈ S, (F p / (p : ℝ) - G p / (p : ℝ))|
      ≤ ∑ p ∈ S, |F p / (p : ℝ) - G p / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, M * (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpr : p.Prime := (Pretentious.mem_primesInRange.mp (Finset.mem_filter.mp hp).1).1
        have hp_abs : |(p : ℝ)| = (p : ℝ) := abs_of_nonneg (Nat.cast_nonneg p)
        rw [← sub_div, abs_div, hp_abs]
        exact (div_le_div_of_nonneg_right (hbd p hpr) (Nat.cast_nonneg p)).trans_eq (by ring)
    _ ≤ ∑ p ∈ Pretentious.primesInRange 0 P₀, M * (1 / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity

/-- If two arithmetic functions are $1$-bounded on primes and agree on all primes $p > P_0$, then
their prime sums of $\Delta_f(p)/p$ differ by at most $4 \sum_{p \le P_0} 1/p$. -/
theorem abs_sum_phaseGain_sub_le_of_eq_on_primes_gt {f g : ArithmeticFunction ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1)
    {P₀ : ℝ} (heq : ∀ p : ℕ, p.Prime → P₀ < (p : ℝ) → f p = g p) (ξ x : ℝ) :
    |∑ p ∈ Pretentious.primesInRange 0 x, phaseGain f ξ p / (p : ℝ) -
      ∑ p ∈ Pretentious.primesInRange 0 x, phaseGain g ξ p / (p : ℝ)| ≤
      4 * ∑ p ∈ Pretentious.primesInRange 0 P₀, 1 / (p : ℝ) := by
  refine abs_sum_primesInRange_sub_le (by norm_num)
    (fun p hpr hgt ↦ by rw [phaseGain_def, phaseGain_def, heq p hpr hgt]) (fun p hpr ↦ ?_) x
  have hdiff :
      phaseGain f ξ p - phaseGain g ξ p =
        ((f p - g p) * ((p : ℂ) ^ (-(Complex.I * ξ)) - 1)).re := by
    rw [phaseGain_def, phaseGain_def, ← Complex.sub_re]; congr 1; ring
  have hnorm_cpow : ‖(p : ℂ) ^ (-(Complex.I * (ξ : ℂ)))‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hpr.pos)]
    simp
  rw [hdiff]
  calc |((f p - g p) * ((p : ℂ) ^ (-(Complex.I * ξ)) - 1)).re|
      ≤ ‖(f p - g p) * ((p : ℂ) ^ (-(Complex.I * ξ)) - 1)‖ := Complex.abs_re_le_norm _
    _ = ‖f p - g p‖ * ‖(p : ℂ) ^ (-(Complex.I * ξ)) - 1‖ := norm_mul _ _
    _ ≤ (‖f p‖ + ‖g p‖) * (‖(p : ℂ) ^ (-(Complex.I * ξ))‖ + ‖(1 : ℂ)‖) :=
        mul_le_mul (norm_sub_le _ _) (norm_sub_le _ _) (norm_nonneg _) (by positivity)
    _ ≤ (1 + 1) * (1 + 1) := by
        rw [hnorm_cpow, norm_one]
        exact mul_le_mul (add_le_add (hf p hpr) (hg p hpr)) le_rfl (by norm_num) (by norm_num)
    _ = 4 := by norm_num

/-- If two arithmetic functions are $1$-bounded on primes and agree on all primes $p > P_0$, then
their prime real-part sums $\mathcal{R}_f(y)$ and $\mathcal{R}_g(y)$ differ by at most
$2 \sum_{p \le P_0} 1/p$. -/
theorem abs_primeReSum_sub_le_of_eq_on_primes_gt {f g : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1)
    {P₀ : ℝ} (heq : ∀ p : ℕ, p.Prime → P₀ < (p : ℝ) → f p = g p) (y : ℝ) :
    |primeReSum f y - primeReSum g y| ≤
      2 * ∑ p ∈ Pretentious.primesInRange 0 P₀, 1 / (p : ℝ) := by
  rw [primeReSum_def, primeReSum_def]
  refine abs_sum_primesInRange_sub_le (by norm_num)
    (fun p hpr hgt ↦ by rw [heq p hpr hgt]) (fun p hpr ↦ ?_) y
  rw [← Complex.sub_re]
  calc |(f p - g p).re| ≤ ‖f p - g p‖ := Complex.abs_re_le_norm _
    _ ≤ ‖f p‖ + ‖g p‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (hf p hpr) (hg p hpr)
    _ = 2 := by norm_num

private lemma primesInRange_zero_eq_primesLE (x : ℝ) :
    Pretentious.primesInRange 0 x = Nat.primesLE ⌊x⌋₊ := by
  ext p
  rw [Pretentious.mem_primesInRange, Nat.mem_primesLE]
  refine ⟨fun ⟨hpr, h0, hpx⟩ ↦ ⟨(Nat.le_floor_iff (le_trans h0.le hpx)).mpr hpx, hpr⟩,
    fun ⟨hple, hpr⟩ ↦ ?_⟩
  have hx0 : 0 ≤ x := by
    by_contra hx; push Not at hx
    rw [Nat.floor_of_nonpos hx.le] at hple
    exact Nat.not_lt.mpr hple hpr.pos
  exact ⟨hpr, Nat.cast_pos.mpr hpr.pos, (Nat.le_floor_iff hx0).mp hple⟩

/-- Mertens' second upper bound over `Pretentious.primesInRange`: there exists an absolute constant
$C_M > 0$ such that for all $P_0 \le z$ with $z \ge 2$,
$\sum_{p \le P_0} 1/p \le \log \log z + C_M$. -/
theorem exists_sum_primesInRange_one_div_le :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ {P₀ z : ℝ}, P₀ ≤ z → 2 ≤ z →
      ∑ p ∈ Pretentious.primesInRange 0 P₀, 1 / (p : ℝ) ≤ Real.log (Real.log z) + C_M := by
  refine ⟨max 1 (EulerProduct.meisselMertensConstant + 15 / Real.log 2),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {P₀ z} hPz hz ↦ ?_⟩
  rw [primesInRange_zero_eq_primesLE, ← EulerProduct.mertensSecondSum_eq]
  have hmono := EulerProduct.mertensSecondSum_mono hPz
  have hmert := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hz)).2
  have hdiv_le : 15 / Real.log z ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
      (Real.log_le_log zero_lt_two hz)
  have hC : EulerProduct.meisselMertensConstant + 15 / Real.log 2 ≤
      max 1 (EulerProduct.meisselMertensConstant + 15 / Real.log 2) := le_max_right _ _
  linarith

/-- Perturbed peak lower bound for functions $f \in \mathcal{F}$ agreeing with $f_{\xi, \delta}$
on all primes $p > P_0$ with $P_0 \le \log x$: there exist absolute constants
$c, \delta_0, C'_{\mathrm{pk}} > 0$ and $x_0 \ge e^2$ such that
$C'_{\mathrm{pk}} \frac{(\sigma - 1)^{-c\delta}}{(\log \log x)^4} \|L(f, \sigma)\| \|\zeta(\sigma)\|
  \le \|L(f, \sigma + i\xi)\zeta(\sigma + i\xi)\|$. -/
theorem exists_LSeries_mul_riemannZeta_peak_perturbed :
    ∃ c δ₀ C_pk' x₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ 0 < C_pk' ∧ Real.exp 2 ≤ x₀ ∧
      ∀ {x α δ P₀ : ℝ} {f : ArithmeticFunction ℂ},
        x₀ ≤ x → α ∈ Set.Ioo (0 : ℝ) (1 / 2) → δ ∈ Set.Ioo (0 : ℝ) δ₀ →
        P₀ ≤ Real.log x → IsOneBoundedCompMult f →
        (∀ p : ℕ, p.Prime → P₀ < (p : ℝ) → f p = counterFunc ((Real.log x) ^ (-α)) δ p) →
        let σ : ℝ := 1 + 1 / Real.log x
        let ξ : ℝ := (Real.log x) ^ (-α)
        C_pk' * ((σ - 1) ^ (-c * δ) / (Real.log (Real.log x)) ^ 4) *
            (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) ≤
          ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) *
            riemannZeta ((σ : ℂ) + Complex.I * ξ)‖ := by
  obtain ⟨c, C₁, x₁, hc, _, hx₁, hgain⟩ := exists_sum_phaseGain_counterFunc_ge
  obtain ⟨c_rat, _, hc_rat, _, hrat⟩ := exists_LSeries_mul_riemannZeta_ratio_bounds
  obtain ⟨C_M, _, hM⟩ := exists_sum_primesInRange_one_div_le
  refine ⟨c, 1 / 2, c_rat * Real.exp (-(C₁ + 4 * C_M)), max x₁ (Real.exp 2), hc, by norm_num,
    by positivity, le_max_right _ _, fun {x α δ P₀ f} hx hα hδ hP₀ hf heq ↦ ?_⟩
  dsimp only
  set σ : ℝ := 1 + 1 / Real.log x
  set ξ : ℝ := (Real.log x) ^ (-α)
  have hx₁_le : x₁ ≤ x := (le_max_left _ _).trans hx
  have hlogx_ge2 : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) ((le_max_right _ _).trans hx)
  have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hdiff := abs_sum_phaseGain_sub_le_of_eq_on_primes_gt
    (fun p _ ↦ hf.2 p) (fun p _ ↦ (isOneBoundedCompMult_counterFunc ξ hδ).2 p) heq ξ x
  have hmert := hM hP₀ hlogx_ge2
  have hg_ge := hgain hx₁_le hα hδ
  have hsum_f_ge :
      c * δ * Real.log (Real.log x) - (C₁ + 4 * C_M) - 4 * Real.log (Real.log (Real.log x)) ≤
        ∑ p ∈ Pretentious.primesInRange 0 x, phaseGain f ξ p / (p : ℝ) := by
    have habs := (abs_le.mp hdiff).1; linarith
  have hpow4_eq :
      Real.exp (4 * Real.log (Real.log (Real.log x))) = (Real.log (Real.log x)) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hloglogx_pos]
  have hexp_le :
      Real.exp (-(C₁ + 4 * C_M)) * ((σ - 1) ^ (-c * δ) / (Real.log (Real.log x)) ^ 4) ≤
        Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, phaseGain f ξ p / (p : ℝ)) := by
    have hrew :
        Real.exp (-(C₁ + 4 * C_M)) * ((σ - 1) ^ (-c * δ) / (Real.log (Real.log x)) ^ 4) =
          Real.exp (c * δ * Real.log (Real.log x) - (C₁ + 4 * C_M) -
            4 * Real.log (Real.log (Real.log x))) := by
      rw [rpow_inv_log_eq_exp (by linarith), ← hpow4_eq, Real.exp_sub, Real.exp_sub, Real.exp_neg]
      ring
    rw [hrew]; exact Real.exp_le_exp.mpr hsum_f_ge
  calc
    c_rat * Real.exp (-(C₁ + 4 * C_M)) *
        ((σ - 1) ^ (-c * δ) / (Real.log (Real.log x)) ^ 4) *
        (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖)
      = c_rat *
          (Real.exp (-(C₁ + 4 * C_M)) * ((σ - 1) ^ (-c * δ) / (Real.log (Real.log x)) ^ 4)) *
          (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) := by ring
    _ ≤ c_rat * Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, phaseGain f ξ p / (p : ℝ)) *
          (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hc_rat.le) (by positivity)
    _ ≤ _ := (hrat hf ξ (hx₁.trans hx₁_le)).1

end Papers.arxiv_2605_29111
