module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan,
   "Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic
   differential equations", arXiv:2608.09756v1, https://arxiv.org/abs/2608.09756v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_09756/README.md.
-/

public import Papers.arxiv_2608_09756.NonlinearScheme
public import Papers.arxiv_2608_09756.TaylorBounds

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Conditional Gaussian Moment and Taylor Remainder Bounds for Nonlinear Milstein Steps

This module proves the conditional and unconditional moment bounds for $\mathcal{N}_k^l$
($l = 1, 2, 3, 4$) and the logarithmic and fractional-power Taylor remainders
$\xi_{(1+\Delta A_k)^2}(\mathcal{N}_k)$ and $\Psi_{1+\Delta A_k}(\mathcal{N}_k)$ along the
grid filtration $\mathcal{G}_k = \mathcal{F}_{kh}$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), following Hue, Tang, and Thuan (`arXiv:2608.09756v1`).

## Main declarations

* `Papers.arxiv_2608_09756.condExp_and_lem4_2_nonlinearN_moments`,
  `Papers.arxiv_2608_09756.lem4_2_nonlinearN_moment_bounds`: conditional and unconditional moment
  bounds for $\mathcal{N}_k^l$ ($l = 1, 2, 3$) and uniform $L^2(P)$ bounds (`Lem.Non.Nk`).
* `Papers.arxiv_2608_09756.condExp_and_lem4_3_xiRemainder_bounds`,
  `Papers.arxiv_2608_09756.lem4_3_abs_integral_xiRemainder_le`: conditional and unconditional
  bounds on $\xi_{(1+\Delta A_k)^2}(\mathcal{N}_k)$ (`Lem.Non.xiNk`).
* `Papers.arxiv_2608_09756.condExp_and_lem4_4_psiRemainder_bounds`,
  `Papers.arxiv_2608_09756.lem4_4_abs_integral_psiRemainder_le`: conditional and unconditional
  bounds on $\Psi_{1+\Delta A_k}(\mathcal{N}_k)$ (`Lem.Non.PsiNk`).

## Source correspondence

* Moment and remainder bounds (`HTT_ArXiv.tex`, lines 1291–1468, 1564–1618):
  `condExp_and_lem4_2_nonlinearN_moments`, `lem4_2_nonlinearN_moment_bounds`,
  `condExp_and_lem4_3_xiRemainder_bounds`, `lem4_3_abs_integral_xiRemainder_le`,
  `condExp_and_lem4_4_psiRemainder_bounds`, `lem4_4_abs_integral_psiRemainder_le`.

## Formalization Notes

* In `HTT_ArXiv.tex` (lines 1327–1363, 1456–1466, 1607–1616), the proofs compute unconditional
  expectations as though $\gamma_{1k}$ and $\gamma_{2k}$ were deterministic constants. Conditioning
  on $\mathcal{G}_k = \mathcal{F}_{kh}$ gives the exact conditional Gaussian integral bounds
  pointwise almost surely, from which the unconditional estimates follow by integrating.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_09756

/-! ### 1. Conditional Gaussian Moments and Remainder Bounds (`Lem.Non.Nk`–`Lem.Non.PsiNk`) -/

section ConditionalMomentsAndRemainders

private lemma integral_nonlinearStepPerturb_abs_cube_and_fourth_le
    {B_A B₁ B₂ : ℝ} (hBA_nn : 0 ≤ B_A) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ C₃ C₄ : ℝ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      ∀ {A : ℝ} {u : ℝ × ℝ} {h : ℝ}, |A| ≤ B_A → 0 ≤ h → h ≤ 1 →
        (0 ≤ u.1 ∧ u.1 ≤ B₁) → (0 ≤ u.2 ∧ u.2 ≤ B₂) →
        ∫ w, |nonlinearStepPerturb A h (u, w)| ^ 3 ∂gaussianReal 0 (Real.toNNReal h) ≤
          C₃ * h ^ (3 / 2 : ℝ) ∧
        ∫ w, nonlinearStepPerturb A h (u, w) ^ 4 ∂gaussianReal 0 (Real.toNNReal h) ≤
          C₄ * h ^ 2 := by
  obtain ⟨Cz3, hCz3, hbz3⟩ := integral_abs_nonlinearStepNoise_cube_le hB₁ hB₂
  obtain ⟨Cz4, hCz4, hbz4⟩ := integral_abs_nonlinearStepNoise_pow_ge_four_le 4 (by omega) hB₁ hB₂
  obtain ⟨Cz6, hCz6, hbz6⟩ := integral_abs_nonlinearStepNoise_pow_ge_four_le 6 (by omega) hB₁ hB₂
  obtain ⟨Cz8, hCz8, hbz8⟩ := integral_abs_nonlinearStepNoise_pow_ge_four_le 8 (by omega) hB₁ hB₂
  let C₃ := 64 * B_A ^ 3 * Cz3 + 8 * Cz6
  let C₄ := 256 * B_A ^ 4 * Cz4 + 16 * Cz8
  refine ⟨C₃, C₄, by positivity, by positivity, fun {A u h} hBA hh hh1 hu1 hu2 ↦ ?_⟩
  set v := Real.toNNReal h
  have hh2_le_h32 : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · rw [zero_pow two_ne_zero, Real.zero_rpow (by norm_num)]
    · rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by norm_num)
  have htri_base : ∀ w, |nonlinearStepPerturb A h (u, w)| ≤
      2 * B_A * |nonlinearStepNoise h (u, w)| + |nonlinearStepNoise h (u, w)| ^ 2 := fun w ↦ by
    rw [nonlinearStepPerturb_def]
    calc |2 * A * nonlinearStepNoise h (u, w) + nonlinearStepNoise h (u, w) ^ 2|
        ≤ |2 * A * nonlinearStepNoise h (u, w)| +
            |nonlinearStepNoise h (u, w) ^ 2| := abs_add_le _ _
      _ = 2 * |A| * |nonlinearStepNoise h (u, w)| + |nonlinearStepNoise h (u, w)| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (sq_nonneg (nonlinearStepNoise h (u, w))), sq_abs]
      _ ≤ 2 * B_A * |nonlinearStepNoise h (u, w)| + |nonlinearStepNoise h (u, w)| ^ 2 := by gcongr
  have hiz_int : ∀ m : ℕ, Integrable (fun w ↦ |nonlinearStepNoise h (u, w)| ^ m)
      (gaussianReal 0 v) := integrable_abs_nonlinearStepNoise_pow v hh hu1 hu2
  refine ⟨?_, ?_⟩
  · have hpw3 : ∀ w, |nonlinearStepPerturb A h (u, w)| ^ 3 ≤
        64 * B_A ^ 3 * |nonlinearStepNoise h (u, w)| ^ 3 +
          8 * |nonlinearStepNoise h (u, w)| ^ 6 := fun w ↦ by
      set z := |nonlinearStepNoise h (u, w)|
      have hz_nn : 0 ≤ z := abs_nonneg _
      let mx := max (2 * B_A * z) (z ^ 2)
      have hsum : 2 * B_A * z + z ^ 2 ≤ 2 * mx := by
        linarith [le_max_left (2 * B_A * z) (z ^ 2), le_max_right (2 * B_A * z) (z ^ 2)]
      have hmx3 : mx ^ 3 ≤ (2 * B_A * z) ^ 3 + z ^ 6 := by
        rcases max_choice (2 * B_A * z) (z ^ 2) with h1 | h2
        · rw [show mx = 2 * B_A * z from h1]; linarith [pow_nonneg hz_nn 6]
        · rw [show mx = z ^ 2 from h2, show (z ^ 2) ^ 3 = z ^ 6 by ring]
          linarith [pow_nonneg (by positivity : 0 ≤ 2 * B_A * z) 3]
      calc |nonlinearStepPerturb A h (u, w)| ^ 3
          ≤ (2 * mx) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ((htri_base w).trans hsum) 3
        _ = 8 * mx ^ 3 := by ring
        _ ≤ 8 * ((2 * B_A * z) ^ 3 + z ^ 6) := mul_le_mul_of_nonneg_left hmx3 (by norm_num)
        _ = 64 * B_A ^ 3 * z ^ 3 + 8 * z ^ 6 := by ring
    have henv3 : Integrable (fun w ↦ 64 * B_A ^ 3 * |nonlinearStepNoise h (u, w)| ^ 3 +
        8 * |nonlinearStepNoise h (u, w)| ^ 6) (gaussianReal 0 v) :=
      ((hiz_int 3).const_mul (64 * B_A ^ 3)).add ((hiz_int 6).const_mul 8)
    have hmeas3 : Measurable (fun w ↦ |nonlinearStepPerturb A h (u, w)| ^ 3) :=
      (((continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.comp
        ((measurable_nonlinearStepPerturb A h).comp
          (measurable_const.prodMk measurable_id))).pow_const 3)
    have hint3 := henv3.mono' hmeas3.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]; exact hpw3 w)
    have hdom := integral_mono hint3 henv3 hpw3
    rw [integral_add ((hiz_int 3).const_mul _) ((hiz_int 6).const_mul _),
      integral_const_mul, integral_const_mul] at hdom
    have hi1 := hbz3 hh hh1 hu1 hu2
    have hi2 := (hbz6 hh hh1 hu1 hu2).trans (mul_le_mul_of_nonneg_left hh2_le_h32 hCz6)
    calc ∫ w, |nonlinearStepPerturb A h (u, w)| ^ 3 ∂gaussianReal 0 v
        ≤ 64 * B_A ^ 3 * (Cz3 * h ^ (3 / 2 : ℝ)) + 8 * (Cz6 * h ^ (3 / 2 : ℝ)) :=
          hdom.trans (add_le_add (mul_le_mul_of_nonneg_left hi1 (by positivity))
            (mul_le_mul_of_nonneg_left hi2 (by norm_num)))
      _ = C₃ * h ^ (3 / 2 : ℝ) := by dsimp only [C₃]; ring
  · have hpw4 : ∀ w, nonlinearStepPerturb A h (u, w) ^ 4 ≤
        256 * B_A ^ 4 * |nonlinearStepNoise h (u, w)| ^ 4 +
          16 * |nonlinearStepNoise h (u, w)| ^ 8 := fun w ↦ by
      set z := |nonlinearStepNoise h (u, w)|
      have hz_nn : 0 ≤ z := abs_nonneg _
      have hev4 : nonlinearStepPerturb A h (u, w) ^ 4 = |nonlinearStepPerturb A h (u, w)| ^ 4 := by
        rw [show 4 = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hev4]
      let mx := max (2 * B_A * z) (z ^ 2)
      have hsum : 2 * B_A * z + z ^ 2 ≤ 2 * mx := by
        linarith [le_max_left (2 * B_A * z) (z ^ 2), le_max_right (2 * B_A * z) (z ^ 2)]
      have hmx4 : mx ^ 4 ≤ (2 * B_A * z) ^ 4 + z ^ 8 := by
        rcases max_choice (2 * B_A * z) (z ^ 2) with h1 | h2
        · rw [show mx = 2 * B_A * z from h1]; linarith [pow_nonneg hz_nn 8]
        · rw [show mx = z ^ 2 from h2, show (z ^ 2) ^ 4 = z ^ 8 by ring]
          linarith [pow_nonneg (by positivity : 0 ≤ 2 * B_A * z) 4]
      calc |nonlinearStepPerturb A h (u, w)| ^ 4
          ≤ (2 * mx) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) ((htri_base w).trans hsum) 4
        _ = 16 * mx ^ 4 := by ring
        _ ≤ 16 * ((2 * B_A * z) ^ 4 + z ^ 8) := mul_le_mul_of_nonneg_left hmx4 (by norm_num)
        _ = 256 * B_A ^ 4 * z ^ 4 + 16 * z ^ 8 := by ring
    have henv4 : Integrable (fun w ↦ 256 * B_A ^ 4 * |nonlinearStepNoise h (u, w)| ^ 4 +
        16 * |nonlinearStepNoise h (u, w)| ^ 8) (gaussianReal 0 v) :=
      ((hiz_int 4).const_mul (256 * B_A ^ 4)).add ((hiz_int 8).const_mul 16)
    have hmeas4 : Measurable (fun w ↦ nonlinearStepPerturb A h (u, w) ^ 4) :=
      ((measurable_nonlinearStepPerturb A h).comp
        (measurable_const.prodMk measurable_id)).pow_const 4
    have hint4 := henv4.mono' hmeas4.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg ⟨2, rfl⟩ _)]; exact hpw4 w)
    have hdom := integral_mono hint4 henv4 hpw4
    rw [integral_add ((hiz_int 4).const_mul _) ((hiz_int 8).const_mul _),
      integral_const_mul, integral_const_mul] at hdom
    have hi1 := hbz4 hh hh1 hu1 hu2
    have hi2 := hbz8 hh hh1 hu1 hu2
    calc ∫ w, nonlinearStepPerturb A h (u, w) ^ 4 ∂gaussianReal 0 v
        ≤ 256 * B_A ^ 4 * (Cz4 * h ^ 2) + 16 * (Cz8 * h ^ 2) :=
          hdom.trans (add_le_add (mul_le_mul_of_nonneg_left hi1 (by positivity))
            (mul_le_mul_of_nonneg_left hi2 (by norm_num)))
      _ = C₄ * h ^ 2 := by dsimp only [C₄]; ring

/-- Conditional and unconditional moment estimates for $\mathcal{N}_k^l$ ($l = 1, 2, 3$), plus
uniform second-moment bounds on $\mathcal{N}_k^l$, covering and strengthening `Lem.Non.Nk`. -/
theorem condExp_and_lem4_2_nonlinearN_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    let M₁ := nonlinearM1 γ_low f_low
    let M₂ := nonlinearM2 f_high g_high
    ∃ C₂ C₃ B_sq : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ B_sq ∧
      ∀ {h : ℝ} (hh : 0 ≤ h), h ∈ Set.Ioo 0 (min h₀ 1) → ∀ k : ℕ,
        (∀ l : ℕ, l ≤ 4 →
          MemLp (fun ω ↦ nonlinearN a f x₀ W h k ω ^ l) 2 P ∧
            ∫ ω, (nonlinearN a f x₀ W h k ω ^ l) ^ 2 ∂P ≤ B_sq) ∧
        (P[nonlinearN a f x₀ W h k | gridFiltration ℱ h hh k] =ᵐ[P] fun ω ↦
          gamma1 a f x₀ W h k ω ^ 2 * h + (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω ^ 2 * h ^ 2) ∧
        ((fun _ ↦ f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2) ≤ᵐ[P]
            P[nonlinearN a f x₀ W h k | gridFiltration ℱ h hh k] ∧
          P[nonlinearN a f x₀ W h k | gridFiltration ℱ h hh k] ≤ᵐ[P]
            fun _ ↦ f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) ∧
        ((fun _ ↦ 4 * (1 + driftIncrement a h k) ^ 2 *
              (f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2) - C₂ * h ^ 2) ≤ᵐ[P]
            P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | gridFiltration ℱ h hh k] ∧
          P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | gridFiltration ℱ h hh k] ≤ᵐ[P]
            fun _ ↦ 4 * (1 + driftIncrement a h k) ^ 2 *
              (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) + C₂ * h ^ 2) ∧
        ((fun _ ↦ -(C₃ * h ^ 2)) ≤ᵐ[P]
            P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3 | gridFiltration ℱ h hh k] ∧
          P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3 | gridFiltration ℱ h hh k] ≤ᵐ[P]
            fun _ ↦ C₃ * h ^ 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M₁ := nonlinearM1 γ_low f_low
  let M₂ := nonlinearM2 f_high g_high
  have hB1 : 0 ≤ f_high := hf.f_high_pos.le
  have hB2 : 0 ≤ M₂ := hf.nonlinearM2_pos.le
  let B_A : ℝ := max |1 + γ_low| |1 + γ_high|
  have hBA_nn : 0 ≤ B_A := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨Cz3, hCz3, hbz3⟩ := abs_integral_nonlinearStepNoise_pow_le 3 (by omega) hB1 hB2
  obtain ⟨Cz4, hCz4, hbz4⟩ := abs_integral_nonlinearStepNoise_pow_le 4 (by omega) hB1 hB2
  obtain ⟨Cz5, hCz5, hbz5⟩ := abs_integral_nonlinearStepNoise_pow_le 5 (by omega) hB1 hB2
  obtain ⟨Cz6, hCz6, hbz6⟩ := abs_integral_nonlinearStepNoise_pow_le 6 (by omega) hB1 hB2
  obtain ⟨Cg8, hCg8, hgr8⟩ := nonlinearStepPerturb_pow_growth hBA_nn hB1 hB2 8
  let c32 := (2 : ℝ) ^ (((32 : ℕ) : ℝ) / 2) *
    Real.Gamma ((((32 : ℕ) : ℝ) + 1) / 2) / Real.sqrt Real.pi
  have hc32 : 0 ≤ c32 := div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.Gamma_pos_of_pos (by positivity)).le) (Real.sqrt_nonneg _)
  let C₂ := 4 * B_A * Cz3 + Cz4
  let C₃ := 8 * B_A ^ 3 * Cz3 + 12 * B_A ^ 2 * Cz4 + 6 * B_A * Cz5 + Cz6
  let B_sq := 1 + 2 * Cg8 * (1 + c32)
  refine ⟨C₂, C₃, B_sq, by positivity, by positivity, by positivity, fun {h} hh hh_mem k ↦ ?_⟩
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh_mem.1, hh_mem.2.trans_le (min_le_left _ _)⟩
  have hh1 : h ≤ 1 := (hh_mem.2.trans_le (min_le_right _ _)).le
  set A := 1 + driftIncrement a h k
  have hA_bounds := ha.2.2.2 h hh_h0 k
  have hA_abs : |A| ≤ B_A := by
    dsimp only [A, B_A]; rw [abs_le]
    exact ⟨by linarith [neg_abs_le (1 + γ_low), le_max_left |1 + γ_low| |1 + γ_high|, hA_bounds.1],
      by linarith [le_abs_self (1 + γ_high), le_max_right |1 + γ_low| |1 + γ_high|, hA_bounds.2]⟩
  let 𝒢 := gridFiltration ℱ h hh
  let U : Ω → ℝ × ℝ := fun ω ↦ (gamma1 a f x₀ W h k ω, gamma2 a f x₀ W h k ω)
  obtain ⟨hg1_sm, hg2_sm⟩ := stronglyMeasurable_gamma1_and_gamma2 hW a hf.measurable x₀ hh k
  have hU_meas : Measurable[𝒢 k] U := hg1_sm.measurable.prodMk hg2_sm.measurable
  have hU_bdd : ∀ ω, (0 ≤ (U ω).1 ∧ (U ω).1 ≤ f_high) ∧ (0 ≤ (U ω).2 ∧ (U ω).2 ≤ M₂) :=
    gamma1_and_gamma2_nonneg_le a hf x₀ W h k
  have hNl_ce : ∀ l : ℕ, MemLp (fun ω ↦ nonlinearN a f x₀ W h k ω ^ l) 2 P ∧
      P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ l | 𝒢 k] =ᵐ[P]
        fun ω ↦ ∫ w, nonlinearStepPerturb A h (U ω, w) ^ l ∂gaussianReal 0 (Real.toNNReal h) :=
    fun l ↦ by
      obtain ⟨Cg, hCg, hgr⟩ := nonlinearStepPerturb_pow_growth hBA_nn hB1 hB2 l
      let Φl : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ nonlinearStepPerturb A h p ^ l
      have hΦl_meas : Measurable Φl := (measurable_nonlinearStepPerturb A h).pow_const l
      obtain ⟨hL2, hce⟩ := condExp_comp_gammaPair_ae_eq_integral_gaussianReal hW hh k hU_meas
        hU_bdd hΦl_meas (fun u w hu1 hu2 ↦ hgr hA_abs hh hh1 u w hu1 hu2)
      have heq_fn : (fun ω ↦ Φl (U ω, brownianIncrement W h k ω)) =
          fun ω ↦ nonlinearN a f x₀ W h k ω ^ l := by
        ext ω; dsimp only [Φl, U]; rw [nonlinearStepPerturb_apply]
      rw [heq_fn] at hL2 hce
      exact ⟨hL2, hce⟩
  have hsq_unif : ∀ l : ℕ, l ≤ 4 →
      MemLp (fun ω ↦ nonlinearN a f x₀ W h k ω ^ l) 2 P ∧
        ∫ ω, (nonlinearN a f x₀ W h k ω ^ l) ^ 2 ∂P ≤ B_sq := fun l hl ↦ by
    refine ⟨(hNl_ce l).1, ?_⟩
    have hpw : ∀ ω, (nonlinearN a f x₀ W h k ω ^ l) ^ 2 ≤
        1 + 2 * Cg8 * (1 + brownianIncrement W h k ω ^ 32) := fun ω ↦ by
      set N := nonlinearN a f x₀ W h k ω
      rcases le_or_gt |N| 1 with hN1 | hN1
      · have h2l : (N ^ l) ^ 2 ≤ 1 := by
          rw [← sq_abs (N ^ l), abs_pow, ← pow_mul]
          exact pow_le_one₀ (abs_nonneg N) hN1
        have hw32 : 0 ≤ brownianIncrement W h k ω ^ 32 := Even.pow_nonneg ⟨16, rfl⟩ _
        have hpos_r : 0 ≤ 2 * Cg8 * (1 + brownianIncrement W h k ω ^ 32) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      · have hle8 : (N ^ l) ^ 2 ≤ N ^ 8 := by
          have heq1 : (N ^ l) ^ 2 = |N| ^ (2 * l) := by
            rw [← sq_abs (N ^ l), abs_pow, ← pow_mul, mul_comm l 2]
          have heq2 : N ^ 8 = |N| ^ 8 := by rw [show 8 = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
          rw [heq1, heq2]; exact pow_le_pow_right₀ hN1.le (by omega)
        have hN8 :=
          hgr8 hA_abs hh hh1 (U ω) (brownianIncrement W h k ω) (hU_bdd ω).1 (hU_bdd ω).2
        rw [nonlinearStepPerturb_apply, abs_of_nonneg (Even.pow_nonneg ⟨4, rfl⟩ _)] at hN8
        have hw32 : |brownianIncrement W h k ω| ^ 32 = brownianIncrement W h k ω ^ 32 := by
          rw [show 32 = 2 * 16 by rfl, pow_mul, pow_mul, sq_abs]
        rw [show 4 * 8 = 32 by rfl, hw32] at hN8
        have hw_nn : 0 ≤ brownianIncrement W h k ω ^ 32 := Even.pow_nonneg ⟨16, rfl⟩ _
        have hc_nn : 0 ≤ Cg8 * (1 + brownianIncrement W h k ω ^ 32) :=
          mul_nonneg hCg8 (by linarith)
        linarith
    have hi32 := integrable_brownianIncrement_pow hW.toIsPreBrownianReal hh k 32
    have hi1_32 : Integrable (fun ω ↦ 1 + brownianIncrement W h k ω ^ 32) P :=
      (integrable_const (1 : ℝ)).add hi32
    have henv : Integrable (fun ω ↦ 1 + 2 * Cg8 * (1 + brownianIncrement W h k ω ^ 32)) P :=
      (integrable_const (1 : ℝ)).add (hi1_32.const_mul (2 * Cg8))
    have hdom := integral_mono ((hNl_ce l).1.integrable_sq) henv hpw
    rw [integral_add (integrable_const _) (hi1_32.const_mul _),
      integral_const_mul, integral_add (integrable_const _) hi32,
      integral_const, probReal_univ, one_smul] at hdom
    have hm32 : ∫ ω, brownianIncrement W h k ω ^ 32 ∂P ≤ c32 := by
      have heq_law : ∫ ω, |brownianIncrement W h k ω| ^ 32 ∂P =
          ∫ w, |w| ^ 32 ∂gaussianReal 0 (Real.toNNReal h) := by
        simpa only [Function.comp_apply] using
          (hasLaw_brownianIncrement hW.toIsPreBrownianReal hh k).integral_comp
            (f := fun w : ℝ ↦ |w| ^ 32) (by fun_prop)
      have hev : (∫ ω, brownianIncrement W h k ω ^ 32 ∂P) =
          ∫ ω, |brownianIncrement W h k ω| ^ 32 ∂P := by
        congr with ω; rw [show 32 = 2 * 16 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hev, heq_law]
      have hb := integral_abs_pow_gaussianReal_le_h_sq 32 (by omega) hh hh1
      calc ∫ w, |w| ^ 32 ∂gaussianReal 0 (Real.toNNReal h)
          ≤ c32 * h ^ 2 := hb
        _ ≤ c32 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hh hh1) hc32
        _ = c32 := mul_one _
    have hstep :=
      mul_le_mul_of_nonneg_left (add_le_add_right hm32 1) (show 0 ≤ 2 * Cg8 by positivity)
    calc ∫ ω, (nonlinearN a f x₀ W h k ω ^ l) ^ 2 ∂P
        ≤ 1 + 2 * Cg8 * (1 + c32) := hdom.trans (add_le_add_right hstep 1)
      _ = B_sq := rfl
  have hae_gam := ae_gamma1_and_gamma2_bounds hW a hf hx₀ hh k
  set v := Real.toNNReal h
  have hiz_pow : ∀ (u : ℝ × ℝ) (m : ℕ),
      Integrable (fun w ↦ nonlinearStepNoise h (u, w) ^ m) (gaussianReal 0 v) :=
    integrable_nonlinearStepNoise_pow v h
  have hce1 : P[nonlinearN a f x₀ W h k | 𝒢 k] =ᵐ[P] fun ω ↦
      gamma1 a f x₀ W h k ω ^ 2 * h + (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω ^ 2 * h ^ 2 := by
    have h1 := (hNl_ce 1).2
    have hp1 : (fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 1) = nonlinearN a f x₀ W h k := by
      ext ω'; exact pow_one _
    rw [hp1] at h1
    filter_upwards [h1] with ω hω
    have hiz1 : Integrable (fun w ↦ nonlinearStepNoise h (U ω, w)) (gaussianReal 0 v) := by
      simpa using hiz_pow (U ω) 1
    rw [hω]; simp only [pow_one, nonlinearStepPerturb_def]
    rw [integral_add (hiz1.const_mul (2 * A)) (hiz_pow (U ω) 2), integral_const_mul,
      (integral_nonlinearStepNoise_moments hh).1, (integral_nonlinearStepNoise_moments hh).2]
    dsimp only [U]; ring
  have hce1_bds :
      ((fun _ ↦ f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2) ≤ᵐ[P]
          P[nonlinearN a f x₀ W h k | 𝒢 k]) ∧
        (P[nonlinearN a f x₀ W h k | 𝒢 k] ≤ᵐ[P]
          fun _ ↦ f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) := by
    refine ⟨?_, ?_⟩ <;> filter_upwards [hce1, hae_gam] with ω hω hgam <;> rw [hω]
    · have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf.2.1.le hgam.1.1 2) hh
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.nonlinearM1_pos.le hgam.2.1 2)
          (by positivity : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg h)
      exact add_le_add h1 h2
    · have h1 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hf.2.1.le.trans hgam.1.1) hgam.1.2 2) hh
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hf.nonlinearM1_pos.le.trans hgam.2.1) hgam.2.2 2)
          (by positivity : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg h)
      exact add_le_add h1 h2
  have hce2_bds :
      ((fun _ ↦ 4 * A ^ 2 * (f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2) - C₂ * h ^ 2) ≤ᵐ[P]
          P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | 𝒢 k]) ∧
        (P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | 𝒢 k] ≤ᵐ[P]
          fun _ ↦ 4 * A ^ 2 * (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) + C₂ * h ^ 2) := by
    have hexp2 : ∀ u : ℝ × ℝ, (0 ≤ u.1 ∧ u.1 ≤ f_high) → (0 ≤ u.2 ∧ u.2 ≤ M₂) →
        |∫ w, nonlinearStepPerturb A h (u, w) ^ 2 ∂gaussianReal 0 v -
          4 * A ^ 2 * (u.1 ^ 2 * h + (1 / 2 : ℝ) * u.2 ^ 2 * h ^ 2)| ≤ C₂ * h ^ 2 := by
      intro u hu1 hu2
      have heq : (fun w ↦ nonlinearStepPerturb A h (u, w) ^ 2) = fun w ↦
          (4 * A ^ 2 * nonlinearStepNoise h (u, w) ^ 2 +
            4 * A * nonlinearStepNoise h (u, w) ^ 3) +
              nonlinearStepNoise h (u, w) ^ 4 := by
        ext w; simp only [nonlinearStepPerturb_def]; ring
      have hint23 : Integrable (fun w ↦ 4 * A ^ 2 * nonlinearStepNoise h (u, w) ^ 2 +
          4 * A * nonlinearStepNoise h (u, w) ^ 3) (gaussianReal 0 v) :=
        ((hiz_pow u 2).const_mul (4 * A ^ 2)).add ((hiz_pow u 3).const_mul (4 * A))
      rw [heq, integral_add hint23 (hiz_pow u 4),
        integral_add ((hiz_pow u 2).const_mul _) ((hiz_pow u 3).const_mul _),
        integral_const_mul, integral_const_mul, (integral_nonlinearStepNoise_moments hh).2]
      have hrem : 4 * A ^ 2 * (u.1 ^ 2 * h + 1 / 2 * u.2 ^ 2 * h ^ 2) +
            4 * A * (∫ w, nonlinearStepNoise h (u, w) ^ 3 ∂gaussianReal 0 v) +
            (∫ w, nonlinearStepNoise h (u, w) ^ 4 ∂gaussianReal 0 v) -
            4 * A ^ 2 * (u.1 ^ 2 * h + 1 / 2 * u.2 ^ 2 * h ^ 2) =
          4 * A * (∫ w, nonlinearStepNoise h (u, w) ^ 3 ∂gaussianReal 0 v) +
            (∫ w, nonlinearStepNoise h (u, w) ^ 4 ∂gaussianReal 0 v) := by ring
      rw [hrem]
      have hb3 := hbz3 hh hh1 hu1 hu2
      have hb4 := hbz4 hh hh1 hu1 hu2
      calc |4 * A * (∫ w, nonlinearStepNoise h (u, w) ^ 3 ∂gaussianReal 0 v) +
              (∫ w, nonlinearStepNoise h (u, w) ^ 4 ∂gaussianReal 0 v)|
          ≤ |4 * A * (∫ w, nonlinearStepNoise h (u, w) ^ 3 ∂gaussianReal 0 v)| +
              |∫ w, nonlinearStepNoise h (u, w) ^ 4 ∂gaussianReal 0 v| := abs_add_le _ _
        _ = 4 * |A| * |∫ w, nonlinearStepNoise h (u, w) ^ 3 ∂gaussianReal 0 v| +
              |∫ w, nonlinearStepNoise h (u, w) ^ 4 ∂gaussianReal 0 v| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ 4 * B_A * (Cz3 * h ^ 2) + Cz4 * h ^ 2 :=
              add_le_add (mul_le_mul (by linarith) hb3 (abs_nonneg _) (by positivity)) hb4
        _ = C₂ * h ^ 2 := by dsimp only [C₂]; ring
    refine ⟨?_, ?_⟩ <;> filter_upwards [(hNl_ce 2).2, hae_gam] with ω hω hgam <;> rw [hω]
    · have hd := (abs_sub_le_iff.mp (hexp2 (U ω) (hU_bdd ω).1 (hU_bdd ω).2)).2
      have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf.2.1.le hgam.1.1 2) hh
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.nonlinearM1_pos.le hgam.2.1 2)
          (by positivity : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg h)
      have hquad := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 4 * A ^ 2 by positivity)
      linarith
    · have hd := (abs_sub_le_iff.mp (hexp2 (U ω) (hU_bdd ω).1 (hU_bdd ω).2)).1
      have h1 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hf.2.1.le.trans hgam.1.1) hgam.1.2 2) hh
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hf.nonlinearM1_pos.le.trans hgam.2.1) hgam.2.2 2)
          (by positivity : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg h)
      have hquad := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 4 * A ^ 2 by positivity)
      linarith
  have hce3_bds :
      ((fun _ ↦ -(C₃ * h ^ 2)) ≤ᵐ[P] P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3 | 𝒢 k]) ∧
        (P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3 | 𝒢 k] ≤ᵐ[P] fun _ ↦ C₃ * h ^ 2) := by
    have hexp3 : ∀ u : ℝ × ℝ, (0 ≤ u.1 ∧ u.1 ≤ f_high) → (0 ≤ u.2 ∧ u.2 ≤ M₂) →
        |∫ w, nonlinearStepPerturb A h (u, w) ^ 3 ∂gaussianReal 0 v| ≤ C₃ * h ^ 2 := by
      intro u hu1 hu2
      have heq : (fun w ↦ nonlinearStepPerturb A h (u, w) ^ 3) = fun w ↦
          (8 * A ^ 3 * nonlinearStepNoise h (u, w) ^ 3 +
            12 * A ^ 2 * nonlinearStepNoise h (u, w) ^ 4) +
              (6 * A * nonlinearStepNoise h (u, w) ^ 5 +
                nonlinearStepNoise h (u, w) ^ 6) := by
        ext w; simp only [nonlinearStepPerturb_def]; ring
      have hi34 : Integrable (fun w ↦ 8 * A ^ 3 * nonlinearStepNoise h (u, w) ^ 3 +
          12 * A ^ 2 * nonlinearStepNoise h (u, w) ^ 4) (gaussianReal 0 v) :=
        ((hiz_pow u 3).const_mul (8 * A ^ 3)).add ((hiz_pow u 4).const_mul (12 * A ^ 2))
      have hi56 : Integrable (fun w ↦ 6 * A * nonlinearStepNoise h (u, w) ^ 5 +
          nonlinearStepNoise h (u, w) ^ 6) (gaussianReal 0 v) :=
        ((hiz_pow u 5).const_mul (6 * A)).add (hiz_pow u 6)
      rw [heq, integral_add hi34 hi56,
        integral_add ((hiz_pow u 3).const_mul _) ((hiz_pow u 4).const_mul _),
        integral_add ((hiz_pow u 5).const_mul _) (hiz_pow u 6),
        integral_const_mul, integral_const_mul, integral_const_mul]
      have hb3 := hbz3 hh hh1 hu1 hu2
      have hb4 := hbz4 hh hh1 hu1 hu2
      have hb5 := hbz5 hh hh1 hu1 hu2
      have hb6 := hbz6 hh hh1 hu1 hu2
      have hA2_le : A ^ 2 ≤ B_A ^ 2 := by
        rw [← sq_abs A]; exact pow_le_pow_left₀ (abs_nonneg A) hA_abs 2
      have hA3_le : |A ^ 3| ≤ B_A ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg A) hA_abs 3
      set I3 := ∫ w, nonlinearStepNoise h (u, w) ^ 3 ∂gaussianReal 0 v
      set I4 := ∫ w, nonlinearStepNoise h (u, w) ^ 4 ∂gaussianReal 0 v
      set I5 := ∫ w, nonlinearStepNoise h (u, w) ^ 5 ∂gaussianReal 0 v
      set I6 := ∫ w, nonlinearStepNoise h (u, w) ^ 6 ∂gaussianReal 0 v
      have ht3 : |8 * A ^ 3 * I3| ≤ 8 * B_A ^ 3 * (Cz3 * h ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        exact mul_le_mul (by linarith) hb3 (abs_nonneg _) (by positivity)
      have ht4 : |12 * A ^ 2 * I4| ≤ 12 * B_A ^ 2 * (Cz4 * h ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_nonneg (sq_nonneg A)]
        exact mul_le_mul (by linarith) hb4 (abs_nonneg _) (by positivity)
      have ht5 : |6 * A * I5| ≤ 6 * B_A * (Cz5 * h ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        exact mul_le_mul (by linarith) hb5 (abs_nonneg _) (by positivity)
      calc |(8 * A ^ 3 * I3 + 12 * A ^ 2 * I4) + (6 * A * I5 + I6)|
          ≤ |8 * A ^ 3 * I3 + 12 * A ^ 2 * I4| + |6 * A * I5 + I6| := abs_add_le _ _
        _ ≤ (|8 * A ^ 3 * I3| + |12 * A ^ 2 * I4|) + (|6 * A * I5| + |I6|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ ≤ (8 * B_A ^ 3 * (Cz3 * h ^ 2) + 12 * B_A ^ 2 * (Cz4 * h ^ 2)) +
              (6 * B_A * (Cz5 * h ^ 2) + Cz6 * h ^ 2) :=
            add_le_add (add_le_add ht3 ht4) (add_le_add ht5 hb6)
        _ = C₃ * h ^ 2 := by dsimp only [C₃]; ring
    refine ⟨?_, ?_⟩ <;> filter_upwards [(hNl_ce 3).2] with ω hω <;> rw [hω]
    · exact (abs_le.mp (hexp3 (U ω) (hU_bdd ω).1 (hU_bdd ω).2)).1
    · exact (abs_le.mp (hexp3 (U ω) (hU_bdd ω).1 (hU_bdd ω).2)).2
  exact ⟨hsq_unif, hce1, hce1_bds, hce2_bds, hce3_bds⟩

/-- Unconditional two-sided moment estimates for $\mathbb{E}[\mathcal{N}_k^l]$ ($l = 1, 2, 3$),
matching `Lem.Non.Nk`. -/
theorem lem4_2_nonlinearN_moment_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    let M₁ := nonlinearM1 γ_low f_low
    let M₂ := nonlinearM2 f_high g_high
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
        (f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2 ≤ ∫ ω, nonlinearN a f x₀ W h k ω ∂P ∧
          ∫ ω, nonlinearN a f x₀ W h k ω ∂P ≤ f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) ∧
        (4 * (1 + driftIncrement a h k) ^ 2 *
              (f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2) - C₂ * h ^ 2 ≤
            ∫ ω, nonlinearN a f x₀ W h k ω ^ 2 ∂P ∧
          ∫ ω, nonlinearN a f x₀ W h k ω ^ 2 ∂P ≤
            4 * (1 + driftIncrement a h k) ^ 2 *
              (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) + C₂ * h ^ 2) ∧
        |∫ ω, nonlinearN a f x₀ W h k ω ^ 3 ∂P| ≤ C₃ * h ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C₂, C₃, _, hC₂, hC₃, _, hcond⟩ := condExp_and_lem4_2_nonlinearN_moments hW ha hf hx₀
  refine ⟨C₂, C₃, hC₂, hC₃, fun h hh k ↦ ?_⟩
  obtain ⟨_, _, h1, h2, h3⟩ := hcond hh.1.le hh k
  let 𝒢 := gridFiltration ℱ h hh.1.le
  have hint_ce : ∀ Z : Ω → ℝ, ∀ L U_bd : ℝ,
      ((fun _ ↦ L) ≤ᵐ[P] P[Z | 𝒢 k]) → (P[Z | 𝒢 k] ≤ᵐ[P] fun _ ↦ U_bd) →
      L ≤ ∫ ω, Z ω ∂P ∧ ∫ ω, Z ω ∂P ≤ U_bd := fun Z L U_bd hL hU ↦ by
    rw [← integral_condExp (𝒢.le k)]
    have hlow := integral_mono_ae (integrable_const L) integrable_condExp hL
    have hhigh := integral_mono_ae integrable_condExp (integrable_const U_bd) hU
    simp only [integral_const, probReal_univ, one_smul] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  refine ⟨hint_ce _ _ _ h1.1 h1.2, hint_ce _ _ _ h2.1 h2.2, ?_⟩
  obtain ⟨h3l, h3u⟩ := hint_ce _ _ _ h3.1 h3.2
  exact abs_le.mpr ⟨h3l, h3u⟩

private lemma condExp_piecewiseRemainder_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) (x₀ : ℝ)
    (Cp3 Cp4 B_sq : ℝ)
    (hpert : ∀ {A : ℝ} {u : ℝ × ℝ} {h : ℝ}, |A| ≤ max |1 + γ_low| |1 + γ_high| → 0 ≤ h → h ≤ 1 →
      (0 ≤ u.1 ∧ u.1 ≤ f_high) → (0 ≤ u.2 ∧ u.2 ≤ nonlinearM2 f_high g_high) →
      ∫ w, |nonlinearStepPerturb A h (u, w)| ^ 3 ∂gaussianReal 0 (Real.toNNReal h) ≤
        Cp3 * h ^ (3 / 2 : ℝ) ∧
      ∫ w, nonlinearStepPerturb A h (u, w) ^ 4 ∂gaussianReal 0 (Real.toNNReal h) ≤
        Cp4 * h ^ 2)
    (hN_L2 : ∀ {h : ℝ}, h ∈ Set.Ioo 0 (min h₀ 1) → ∀ k : ℕ, ∀ l : ℕ, l ≤ 4 →
      MemLp (fun ω ↦ nonlinearN a f x₀ W h k ω ^ l) 2 P ∧
        ∫ ω, (nonlinearN a f x₀ W h k ω ^ l) ^ 2 ∂P ≤ B_sq)
    {h : ℝ} (hh : 0 ≤ h) (hh_mem : h ∈ Set.Ioo 0 (min h₀ 1)) (k : ℕ)
    {rem : ℝ → ℝ} (hrem_meas : Measurable rem) (hrem_nonpos : ∀ x, rem x ≤ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hrem_abs : ∀ x, |rem x| ≤ c₁ * |x| ^ 3 + c₂ * x ^ 4) :
    StronglyMeasurable[gridFiltration ℱ h hh (k + 1)]
        (fun ω ↦ rem (nonlinearN a f x₀ W h k ω)) ∧
      MemLp (fun ω ↦ rem (nonlinearN a f x₀ W h k ω)) 2 P ∧
      ∫ ω, (rem (nonlinearN a f x₀ W h k ω)) ^ 2 ∂P ≤ (2 * c₁ ^ 2 + 2 * c₂ ^ 2) * B_sq ∧
      ((fun _ ↦ -((c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ))) ≤ᵐ[P]
          P[fun ω ↦ rem (nonlinearN a f x₀ W h k ω) | gridFiltration ℱ h hh k] ∧
        P[fun ω ↦ rem (nonlinearN a f x₀ W h k ω) | gridFiltration ℱ h hh k] ≤ᵐ[P] fun _ ↦ 0) ∧
      |∫ ω, rem (nonlinearN a f x₀ W h k ω) ∂P| ≤ (c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let B_A := max |1 + γ_low| |1 + γ_high|
  have hBA_nn : 0 ≤ B_A := (abs_nonneg _).trans (le_max_left _ _)
  have hB1 : 0 ≤ f_high := hf.f_high_pos.le
  have hB2 : 0 ≤ nonlinearM2 f_high g_high := hf.nonlinearM2_pos.le
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh_mem.1, hh_mem.2.trans_le (min_le_left _ _)⟩
  have hh1 : h ≤ 1 := (hh_mem.2.trans_le (min_le_right _ _)).le
  set A := 1 + driftIncrement a h k
  have hA_bounds := ha.2.2.2 h hh_h0 k
  have hA_abs : |A| ≤ B_A := by
    dsimp only [A, B_A]; rw [abs_le]
    exact ⟨by linarith [neg_abs_le (1 + γ_low), le_max_left |1 + γ_low| |1 + γ_high|, hA_bounds.1],
      by linarith [le_abs_self (1 + γ_high), le_max_right |1 + γ_low| |1 + γ_high|, hA_bounds.2]⟩
  let 𝒢 := gridFiltration ℱ h hh
  let U : Ω → ℝ × ℝ := fun ω ↦ (gamma1 a f x₀ W h k ω, gamma2 a f x₀ W h k ω)
  obtain ⟨hg1_sm, hg2_sm⟩ := stronglyMeasurable_gamma1_and_gamma2 hW a hf.measurable x₀ hh k
  have hU_meas : Measurable[𝒢 k] U := hg1_sm.measurable.prodMk hg2_sm.measurable
  have hU_bdd : ∀ ω, (0 ≤ (U ω).1 ∧ (U ω).1 ≤ f_high) ∧
      (0 ≤ (U ω).2 ∧ (U ω).2 ≤ nonlinearM2 f_high g_high) :=
    gamma1_and_gamma2_nonneg_le a hf x₀ W h k
  obtain ⟨Cg3, hCg3, hgr3⟩ := nonlinearStepPerturb_pow_growth hBA_nn hB1 hB2 3
  obtain ⟨Cg4, hCg4, hgr4⟩ := nonlinearStepPerturb_pow_growth hBA_nn hB1 hB2 4
  let Φr : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ rem (nonlinearStepPerturb A h p)
  have hΦr_meas : Measurable Φr := hrem_meas.comp (measurable_nonlinearStepPerturb A h)
  have hΦr_gr : ∀ (u : ℝ × ℝ) (w : ℝ), (0 ≤ u.1 ∧ u.1 ≤ f_high) →
      (0 ≤ u.2 ∧ u.2 ≤ nonlinearM2 f_high g_high) →
      |Φr (u, w)| ≤ (c₁ * (2 * Cg3) + c₂ * Cg4) * (1 + |w| ^ 16) := by
    intro u w hu1 hu2
    have hw12_16 : |w| ^ 12 ≤ 1 + |w| ^ 16 := by
      rcases le_or_gt |w| 1 with hw1 | hw1
      · linarith [pow_le_one₀ (abs_nonneg w) hw1 (n := 12), pow_nonneg (abs_nonneg w) 16]
      · linarith [pow_le_pow_right₀ hw1.le (show 12 ≤ 16 by omega)]
    have hg3 := hgr3 hA_abs hh hh1 u w hu1 hu2
    rw [abs_pow, show 4 * 3 = 12 by rfl] at hg3
    have hg4 := hgr4 hA_abs hh hh1 u w hu1 hu2
    rw [abs_of_nonneg (Even.pow_nonneg ⟨2, rfl⟩ _), show 4 * 4 = 16 by rfl] at hg4
    have hg3' : |nonlinearStepPerturb A h (u, w)| ^ 3 ≤ 2 * Cg3 * (1 + |w| ^ 16) :=
      hg3.trans (by nlinarith [pow_nonneg (abs_nonneg w) 16])
    calc |Φr (u, w)|
        ≤ c₁ * |nonlinearStepPerturb A h (u, w)| ^ 3 +
            c₂ * nonlinearStepPerturb A h (u, w) ^ 4 := hrem_abs _
      _ ≤ c₁ * (2 * Cg3 * (1 + |w| ^ 16)) + c₂ * (Cg4 * (1 + |w| ^ 16)) :=
          add_le_add (mul_le_mul_of_nonneg_left hg3' hc₁) (mul_le_mul_of_nonneg_left hg4 hc₂)
      _ = (c₁ * (2 * Cg3) + c₂ * Cg4) * (1 + |w| ^ 16) := by ring
  obtain ⟨hL2, hce⟩ := condExp_comp_gammaPair_ae_eq_integral_gaussianReal hW hh k hU_meas hU_bdd
    hΦr_meas hΦr_gr
  have heq_fn : (fun ω ↦ Φr (U ω, brownianIncrement W h k ω)) =
      fun ω ↦ rem (nonlinearN a f x₀ W h k ω) := by
    ext ω; dsimp only [Φr, U]; rw [nonlinearStepPerturb_apply]
  rw [heq_fn] at hL2 hce
  have hsm : StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦ rem (nonlinearN a f x₀ W h k ω)) :=
    hrem_meas.stronglyMeasurable.comp_measurable
      (stronglyMeasurable_nonlinearN hW a hf.measurable x₀ hh k).measurable
  have hsq_bd : ∫ ω, (rem (nonlinearN a f x₀ W h k ω)) ^ 2 ∂P ≤
      (2 * c₁ ^ 2 + 2 * c₂ ^ 2) * B_sq := by
    have hpw : ∀ ω, (rem (nonlinearN a f x₀ W h k ω)) ^ 2 ≤
        2 * c₁ ^ 2 * (nonlinearN a f x₀ W h k ω ^ 3) ^ 2 +
          2 * c₂ ^ 2 * (nonlinearN a f x₀ W h k ω ^ 4) ^ 2 := fun ω ↦ by
      set N := nonlinearN a f x₀ W h k ω
      have habs := hrem_abs N
      have hsq1 : (rem N) ^ 2 ≤ (c₁ * |N| ^ 3 + c₂ * N ^ 4) ^ 2 := by
        rw [← sq_abs (rem N)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have habs6 : (|N| ^ 3) ^ 2 = (N ^ 3) ^ 2 := by
        rw [← pow_mul, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
      nlinarith [sq_nonneg (c₁ * |N| ^ 3 - c₂ * N ^ 4), habs6]
    have hN3 := hN_L2 hh_mem k 3 (by omega)
    have hN4 := hN_L2 hh_mem k 4 (by omega)
    have henv : Integrable (fun ω ↦ 2 * c₁ ^ 2 * (nonlinearN a f x₀ W h k ω ^ 3) ^ 2 +
        2 * c₂ ^ 2 * (nonlinearN a f x₀ W h k ω ^ 4) ^ 2) P :=
      ((hN3.1.integrable_sq).const_mul (2 * c₁ ^ 2)).add
        ((hN4.1.integrable_sq).const_mul (2 * c₂ ^ 2))
    have hdom := integral_mono hL2.integrable_sq henv hpw
    rw [integral_add ((hN3.1.integrable_sq).const_mul _) ((hN4.1.integrable_sq).const_mul _),
      integral_const_mul, integral_const_mul] at hdom
    have hm3 := mul_le_mul_of_nonneg_left hN3.2 (show 0 ≤ 2 * c₁ ^ 2 by positivity)
    have hm4 := mul_le_mul_of_nonneg_left hN4.2 (show 0 ≤ 2 * c₂ ^ 2 by positivity)
    linarith
  have hh2_le_h32 : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · rw [zero_pow two_ne_zero, Real.zero_rpow (by norm_num)]
    · rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by norm_num)
  have hce_bds :
      ((fun _ ↦ -((c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ))) ≤ᵐ[P]
          P[fun ω ↦ rem (nonlinearN a f x₀ W h k ω) | 𝒢 k]) ∧
        (P[fun ω ↦ rem (nonlinearN a f x₀ W h k ω) | 𝒢 k] ≤ᵐ[P] fun _ ↦ 0) := by
    refine ⟨?_, ?_⟩ <;> filter_upwards [hce] with ω hω <;> rw [hω]
    · set v := Real.toNNReal h
      obtain ⟨hp3_le, hp4_le⟩ := hpert hA_abs hh hh1 (hU_bdd ω).1 (hU_bdd ω).2
      have hip_pow : ∀ l : ℕ, Integrable (fun w ↦ |nonlinearStepPerturb A h (U ω, w)| ^ l)
          (gaussianReal 0 v) := fun l ↦ by
        obtain ⟨Cgl, _, hgrl⟩ := nonlinearStepPerturb_pow_growth hBA_nn hB1 hB2 l
        have hi4l : Integrable (fun w : ℝ ↦ |w| ^ (4 * l)) (gaussianReal 0 v) := by
          let m4 : ℕ := 4 * l
          have hm_lp := memLp_id_gaussianReal' (μ := 0) (v := v) (m4 : ℝ≥0∞) (by simp)
          simpa only [m4, id_eq, Real.norm_eq_abs, Real.rpow_natCast] using
            hm_lp.integrable_norm_pow'
        have henv := ((integrable_const (1 : ℝ)).add hi4l).const_mul Cgl
        have hmeas : Measurable (fun w ↦ |nonlinearStepPerturb A h (U ω, w)| ^ l) :=
          (((continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.comp
            ((measurable_nonlinearStepPerturb A h).comp
              (measurable_const.prodMk measurable_id))).pow_const l)
        exact henv.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) l), ← abs_pow]
          exact hgrl hA_abs hh hh1 (U ω) w (hU_bdd ω).1 (hU_bdd ω).2)
      have hip4 : Integrable (fun w ↦ nonlinearStepPerturb A h (U ω, w) ^ 4)
          (gaussianReal 0 v) :=
        (hip_pow 4).congr (ae_of_all _ fun w ↦ by
          dsimp only; rw [show 4 = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs])
      have henv_r : Integrable (fun w ↦ c₁ * |nonlinearStepPerturb A h (U ω, w)| ^ 3 +
          c₂ * nonlinearStepPerturb A h (U ω, w) ^ 4) (gaussianReal 0 v) :=
        ((hip_pow 3).const_mul c₁).add (hip4.const_mul c₂)
      have hint_Φr : Integrable (fun w ↦ |Φr (U ω, w)|) (gaussianReal 0 v) := by
        have hmeas : Measurable (fun w ↦ |Φr (U ω, w)|) :=
          (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.comp
            (hΦr_meas.comp (measurable_const.prodMk measurable_id))
        exact henv_r.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact hrem_abs _)
      have hdom := integral_mono hint_Φr henv_r (fun w ↦ hrem_abs _)
      rw [integral_add ((hip_pow 3).const_mul c₁) (hip4.const_mul c₂),
        integral_const_mul, integral_const_mul] at hdom
      have hp4_h32 : Cp4 * h ^ 2 ≤ Cp4 * h ^ (3 / 2 : ℝ) := by
        have hCp4_nn : 0 ≤ Cp4 := by
          have hpos_h2 : 0 < h ^ 2 := sq_pos_of_pos hh_mem.1
          have hint_nn : 0 ≤ ∫ w, nonlinearStepPerturb A h (U ω, w) ^ 4 ∂gaussianReal 0 v :=
            integral_nonneg fun _ ↦ Even.pow_nonneg ⟨2, rfl⟩ _
          nlinarith
        exact mul_le_mul_of_nonneg_left hh2_le_h32 hCp4_nn
      have habs_int :
          |∫ w, Φr (U ω, w) ∂gaussianReal 0 v| ≤ (c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ) := by
        calc |∫ w, Φr (U ω, w) ∂gaussianReal 0 v|
            ≤ ∫ w, |Φr (U ω, w)| ∂gaussianReal 0 v := abs_integral_le_integral_abs
          _ ≤ c₁ * (Cp3 * h ^ (3 / 2 : ℝ)) + c₂ * (Cp4 * h ^ (3 / 2 : ℝ)) :=
              hdom.trans (add_le_add (mul_le_mul_of_nonneg_left hp3_le hc₁)
                (mul_le_mul_of_nonneg_left (hp4_le.trans hp4_h32) hc₂))
          _ = (c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ) := by ring
      exact (abs_le.mp habs_int).1
    · exact integral_nonpos fun _ ↦ hrem_nonpos _
  have hint_abs : |∫ ω, rem (nonlinearN a f x₀ W h k ω) ∂P| ≤
      (c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ) := by
    rw [← integral_condExp (𝒢.le k)]
    have hlow := integral_mono_ae (integrable_const _) integrable_condExp hce_bds.1
    have hhigh := integral_mono_ae integrable_condExp (integrable_const 0) hce_bds.2
    simp only [integral_const, probReal_univ, one_smul] at hlow hhigh
    exact abs_le.mpr ⟨hlow, by linarith⟩
  exact ⟨hsm, hL2, hsq_bd, hce_bds, hint_abs⟩

/-- Conditional and unconditional bounds on the logarithmic Taylor remainder
$\xi_{(1+\Delta A_k)^2}(\mathcal{N}_k)$, proving `Lem.Non.xiNk` together with `L^2(P)` and
$\mathcal{G}_k$-conditional domination. -/
theorem condExp_and_lem4_3_xiRemainder_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {m : ℝ} (hm : 1 < m) :
    ∃ C_xi B_xi : ℝ, 0 ≤ C_xi ∧ 0 ≤ B_xi ∧
      ∀ {h : ℝ} (hh : 0 ≤ h), h ∈ Set.Ioo 0 (min h₀ 1) → ∀ k : ℕ,
        let ρ := (1 + driftIncrement a h k) ^ 2
        StronglyMeasurable[gridFiltration ℱ h hh (k + 1)]
          (fun ω ↦ xiRemainder m ρ (nonlinearN a f x₀ W h k ω)) ∧
        MemLp (fun ω ↦ xiRemainder m ρ (nonlinearN a f x₀ W h k ω)) 2 P ∧
        ∫ ω, (xiRemainder m ρ (nonlinearN a f x₀ W h k ω)) ^ 2 ∂P ≤ B_xi ∧
        ((fun _ ↦ -(C_xi * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ 3)) ≤ᵐ[P]
            P[fun ω ↦ xiRemainder m ρ (nonlinearN a f x₀ W h k ω) | gridFiltration ℱ h hh k] ∧
          P[fun ω ↦ xiRemainder m ρ (nonlinearN a f x₀ W h k ω) | gridFiltration ℱ h hh k] ≤ᵐ[P]
            fun _ ↦ 0) ∧
        |∫ ω, xiRemainder m ρ (nonlinearN a f x₀ W h k ω) ∂P| ≤
          C_xi * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ 3 := by
  have hm0 : 0 ≤ m := by linarith
  have ha_min : 0 < 1 + γ_low := by linarith [ha.2.2.1]
  let B_A := max |1 + γ_low| |1 + γ_high|
  have hBA_nn : 0 ≤ B_A := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨Cp3, Cp4, hCp3, hCp4, hpert⟩ :=
    integral_nonlinearStepPerturb_abs_cube_and_fourth_le
      hBA_nn hf.f_high_pos.le hf.nonlinearM2_pos.le
  obtain ⟨_, _, B_sq, _, _, hB_sq, hmom⟩ := condExp_and_lem4_2_nonlinearN_moments hW ha hf hx₀
  let C_xi := m ^ 3 / (3 * (1 + γ_low) ^ 3) * Cp3 + 1 / (4 * (1 + γ_low) ^ 5) * Cp4
  let B_xi := (2 * (m ^ 3 / (3 * (1 + γ_low) ^ 6)) ^ 2 +
    2 * (1 / (4 * (1 + γ_low) ^ 8)) ^ 2) * B_sq
  refine ⟨C_xi, B_xi, by positivity, by positivity, fun {h} hh hh_mem k ↦ ?_⟩
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh_mem.1, hh_mem.2.trans_le (min_le_left _ _)⟩
  set A := 1 + driftIncrement a h k
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [(ha.2.2.2 h hh_h0 k).1]
  have hA_pos : 0 < A := ha_min.trans_le hA_ge
  let c₁ := m ^ 3 / (3 * A ^ 6)
  let c₂ := 1 / (4 * A ^ 8)
  have hxi_m : Measurable (xiRemainder m (A ^ 2)) := by
    rw [funext (xiRemainder_apply m (A ^ 2))]
    exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)
  obtain ⟨hsm, hL2, hsq, hce, hint⟩ := condExp_piecewiseRemainder_bounds hW ha hf x₀ Cp3 Cp4 B_sq
    hpert (fun hh' j l hl ↦ (hmom hh'.1.le hh' j).1 l hl) hh hh_mem k hxi_m
    (xiRemainder_nonpos (sq_pos_of_pos hA_pos) hm0) (by positivity : 0 ≤ c₁)
    (by positivity : 0 ≤ c₂) (abs_xiRemainder_sq_le hA_pos hm0)
  have hc1_le : c₁ ≤ m ^ 3 / (3 * (1 + γ_low) ^ 6) := by
    dsimp only [c₁]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hA_ge 6) (by norm_num))
  have hc2_le : c₂ ≤ 1 / (4 * (1 + γ_low) ^ 8) := by
    dsimp only [c₂]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hA_ge 8) (by norm_num))
  have hrate : (c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ) ≤ C_xi * h ^ (3 / 2 : ℝ) / A ^ 3 := by
    have hA3 : (1 + γ_low) ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ ha_min.le hA_ge 3
    have hA5 : (1 + γ_low) ^ 5 ≤ A ^ 5 := pow_le_pow_left₀ ha_min.le hA_ge 5
    have hd1 : m ^ 3 / (3 * A ^ 3) ≤ m ^ 3 / (3 * (1 + γ_low) ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hd2 : 1 / (4 * A ^ 5) ≤ 1 / (4 * (1 + γ_low) ^ 5) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcoef_le : c₁ * Cp3 + c₂ * Cp4 ≤ C_xi / A ^ 3 := by
      have heq : c₁ * Cp3 + c₂ * Cp4 =
          (m ^ 3 / (3 * A ^ 3) * Cp3 + 1 / (4 * A ^ 5) * Cp4) / A ^ 3 := by
        dsimp only [c₁, c₂]; field_simp [hA_pos.ne']
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [C_xi]
      exact add_le_add (mul_le_mul_of_nonneg_right hd1 hCp3) (mul_le_mul_of_nonneg_right hd2 hCp4)
    calc (c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ)
        ≤ (C_xi / A ^ 3) * h ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hh _)
      _ = C_xi * h ^ (3 / 2 : ℝ) / A ^ 3 := by ring
  have hsq_le : (2 * c₁ ^ 2 + 2 * c₂ ^ 2) * B_sq ≤ B_xi := by
    dsimp only [B_xi]
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hB_sq
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc1_le 2) zero_le_two
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc2_le 2) zero_le_two
  refine ⟨hsm, hL2, hsq.trans hsq_le, ⟨?_, hce.2⟩, hint.trans hrate⟩
  filter_upwards [hce.1] with ω hω
  exact (neg_le_neg hrate).trans hω

/-- Unconditional logarithmic Taylor remainder estimate (`Lem.Non.xiNk`). -/
theorem lem4_3_abs_integral_xiRemainder_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {m : ℝ} (hm : 1 < m) :
    ∃ C_xi ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      |∫ ω, xiRemainder m ((1 + driftIncrement a h k) ^ 2) (nonlinearN a f x₀ W h k ω) ∂P| ≤
        C_xi * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ 3 := by
  obtain ⟨C_xi, _, hC_xi, _, hxi⟩ := condExp_and_lem4_3_xiRemainder_bounds hW ha hf hx₀ hm
  exact ⟨C_xi, hC_xi, fun h hh k ↦ (hxi hh.1.le hh k).2.2.2.2⟩

/-- Conditional and unconditional bounds on the fractional-power Taylor remainder
$\Psi_{1+\Delta A_k}(\mathcal{N}_k)$ ($0 < p < 1$), proving `Lem.Non.PsiNk` together with
$\mathcal{G}_k$-conditional domination. -/
theorem condExp_and_lem4_4_psiRemainder_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {m : ℝ} (hm : 1 < m) :
    ∃ C_psi ≥ 0, ∀ {h : ℝ} (hh : 0 ≤ h), h ∈ Set.Ioo 0 (min h₀ 1) → ∀ k : ℕ,
      let A := 1 + driftIncrement a h k
      MemLp (fun ω ↦ psiRemainder m p A (nonlinearN a f x₀ W h k ω)) 2 P ∧
      ((fun _ ↦ -(C_psi * h ^ (3 / 2 : ℝ) / A ^ (3 - p))) ≤ᵐ[P]
          P[fun ω ↦ psiRemainder m p A (nonlinearN a f x₀ W h k ω) | gridFiltration ℱ h hh k] ∧
        P[fun ω ↦ psiRemainder m p A (nonlinearN a f x₀ W h k ω) | gridFiltration ℱ h hh k] ≤ᵐ[P]
          fun _ ↦ 0) ∧
      |∫ ω, psiRemainder m p A (nonlinearN a f x₀ W h k ω) ∂P| ≤
        C_psi * h ^ (3 / 2 : ℝ) / A ^ (3 - p) := by
  have hm0 : 0 ≤ m := by linarith
  have ha_min : 0 < 1 + γ_low := by linarith [ha.2.2.1]
  let B_A := max |1 + γ_low| |1 + γ_high|
  have hBA_nn : 0 ≤ B_A := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨Cp3, Cp4, hCp3, hCp4, hpert⟩ :=
    integral_nonlinearStepPerturb_abs_cube_and_fourth_le
      hBA_nn hf.f_high_pos.le hf.nonlinearM2_pos.le
  obtain ⟨_, _, B_sq, _, _, _, hmom⟩ := condExp_and_lem4_2_nonlinearN_moments hW ha hf hx₀
  let b3 := |Ring.choose (p / 2) 3| * m ^ (3 - p / 2)
  let b4 := |Ring.choose (p / 2) 4|
  let C_psi := b3 / (1 + γ_low) ^ (3 : ℝ) * Cp3 + b4 / (1 + γ_low) ^ (5 : ℝ) * Cp4
  refine ⟨C_psi, by positivity, fun {h} hh hh_mem k ↦ ?_⟩
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh_mem.1, hh_mem.2.trans_le (min_le_left _ _)⟩
  set A := 1 + driftIncrement a h k
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [(ha.2.2.2 h hh_h0 k).1]
  have hA_pos : 0 < A := ha_min.trans_le hA_ge
  let c₁ := b3 / A ^ (6 - p)
  let c₂ := b4 / A ^ (8 - p)
  have hpsi_m : Measurable (psiRemainder m p A) := by
    rw [funext (psiRemainder_apply m p A)]
    exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)
  have hpsi_abs : ∀ x, |psiRemainder m p A x| ≤ c₁ * |x| ^ 3 + c₂ * x ^ 4 := fun x ↦ by
    refine (abs_psiRemainder_le hA_pos hp₀ hp₁ hm x).trans_eq ?_
    dsimp only [c₁, c₂, b3, b4]; ring
  obtain ⟨_, hL2, _, hce, hint⟩ := condExp_piecewiseRemainder_bounds hW ha hf x₀ Cp3 Cp4 B_sq
    hpert (fun hh' j l hl ↦ (hmom hh'.1.le hh' j).1 l hl) hh hh_mem k hpsi_m
    (psiRemainder_nonpos hA_pos hp₀ hp₁ hm0) (by positivity : 0 ≤ c₁)
    (by positivity : 0 ≤ c₂) hpsi_abs
  have hrate : (c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ) ≤
      C_psi * h ^ (3 / 2 : ℝ) / A ^ (3 - p) := by
    have hr6 : A ^ (6 - p) = A ^ (3 : ℝ) * A ^ (3 - p) := by
      rw [← Real.rpow_add hA_pos]; congr 1; ring
    have hr8 : A ^ (8 - p) = A ^ (5 : ℝ) * A ^ (3 - p) := by
      rw [← Real.rpow_add hA_pos]; congr 1; ring
    have hA3 : (1 + γ_low) ^ (3 : ℝ) ≤ A ^ (3 : ℝ) :=
      Real.rpow_le_rpow ha_min.le hA_ge (by norm_num)
    have hA5 : (1 + γ_low) ^ (5 : ℝ) ≤ A ^ (5 : ℝ) :=
      Real.rpow_le_rpow ha_min.le hA_ge (by norm_num)
    have hd1 : b3 / A ^ (3 : ℝ) ≤ b3 / (1 + γ_low) ^ (3 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ha_min _) hA3
    have hd2 : b4 / A ^ (5 : ℝ) ≤ b4 / (1 + γ_low) ^ (5 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ha_min _) hA5
    have hcoef_le : c₁ * Cp3 + c₂ * Cp4 ≤ C_psi / A ^ (3 - p) := by
      have heq : c₁ * Cp3 + c₂ * Cp4 =
          (b3 / A ^ (3 : ℝ) * Cp3 + b4 / A ^ (5 : ℝ) * Cp4) / A ^ (3 - p) := by
        dsimp only [c₁, c₂]; rw [hr6, hr8]
        field_simp [(Real.rpow_pos_of_pos hA_pos 3).ne', (Real.rpow_pos_of_pos hA_pos 5).ne',
          (Real.rpow_pos_of_pos hA_pos (3 - p)).ne']
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hA_pos.le _)
      dsimp only [C_psi]
      exact add_le_add (mul_le_mul_of_nonneg_right hd1 hCp3) (mul_le_mul_of_nonneg_right hd2 hCp4)
    calc (c₁ * Cp3 + c₂ * Cp4) * h ^ (3 / 2 : ℝ)
        ≤ (C_psi / A ^ (3 - p)) * h ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hh _)
      _ = C_psi * h ^ (3 / 2 : ℝ) / A ^ (3 - p) := by ring
  refine ⟨hL2, ⟨?_, hce.2⟩, hint.trans hrate⟩
  filter_upwards [hce.1] with ω hω
  exact (neg_le_neg hrate).trans hω

/-- Unconditional fractional-power Taylor remainder estimate (`Lem.Non.PsiNk`). -/
theorem lem4_4_abs_integral_psiRemainder_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {m : ℝ} (hm : 1 < m) :
    ∃ C_psi ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      |∫ ω, psiRemainder m p (1 + driftIncrement a h k) (nonlinearN a f x₀ W h k ω) ∂P| ≤
        C_psi * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p) := by
  obtain ⟨C_psi, hC_psi, hpsi⟩ := condExp_and_lem4_4_psiRemainder_bounds hW ha hf hx₀ hp₀ hp₁ hm
  exact ⟨C_psi, hC_psi, fun h hh k ↦ (hpsi hh.1.le hh k).2.2⟩

end ConditionalMomentsAndRemainders

end Papers.arxiv_2608_09756
end
