module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.EqualVelocitiesSpectrum

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Complex.Sqrt

/-!
# Qualitative and Quantitative Properties of Equal-Velocity Eigenvalues `λ_k^±`

Real-part enclosure, monotonicity in `|k|`, limits as `|k| → ∞`, eventual monotonicity and
divergence of imaginary parts as `k → ±∞`, exact algebraic criterion for non-zero-mode real
eigenvalues, refutation of the extra factor `2` in `\eqref{eq:k}`, and non-monotonicity of
`Im(λ_k^+)` for small `|k|` (`arXiv:2605.15973`, Section 6).

## Main declarations

* `equalVelDiscU_bounds`, `re_lambda_bounds`, `re_lambda_chain`.
* `equalVelDiscU_antitone_abs`, `re_lambdaPlus_antitone_abs`, `re_lambdaMinus_monotone_abs`.
* `tendsto_re_lambdaPlus_cocompact`, `tendsto_re_lambdaMinus_cocompact`.
* `im_lambda_tendsto_and_mono_of_gt_one`, `im_lambda_tendsto_and_mono_of_lt_one`,
  `im_lambda_tendsto_and_mono_P_eq_one_atTop`.
* `im_lambda_eq_zero_iff`, `exists_printed_prop64_threshold_ne`,
  `exists_im_lambdaPlus_nonmonotone_small_k`.

## Source correspondence

* Section 6, `\label{prop:properties}`, `\eqref{eq:k}`, and Remark on line 1209:
  `re_lambda_chain`, `re_lambda_bounds`, `re_lambdaPlus_antitone_abs`,
  `re_lambdaMinus_monotone_abs`, `tendsto_re_lambdaPlus_cocompact`,
  `tendsto_re_lambdaMinus_cocompact`, `im_lambda_tendsto_and_mono_of_gt_one`,
  `im_lambda_tendsto_and_mono_of_lt_one`, `im_lambda_tendsto_and_mono_P_eq_one_atTop`,
  `im_lambda_eq_zero_iff`, `exists_im_lambdaPlus_nonmonotone_small_k`.

## Formalization notes

* `\eqref{eq:k}` (line 1279, `arXiv:2605.15973v1`) includes an extra factor `2` inside the square
  root in the real-eigenvalue index formula; refuted by `exists_printed_prop64_threshold_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Asymptotics Complex Filter MeasureTheory NormedSpace Real Set Topology intervalIntegral
open scoped ENNReal InnerProductSpace Interval Matrix NNReal

/-! ### 1. Qualitative Properties of Equal-Velocity Eigenvalue Branches `λ_k^±` -/

/-- Uniform two-sided bounds `R |P² - 1| ≤ U(k) ≤ R (1 + P²)` for all `k : ℤ` and `R ≥ 0`. -/
theorem equalVelDiscU_bounds (v₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) (P : ℝ) (k : ℤ) :
    R * |P ^ 2 - 1| ≤ equalVelDiscU v₀ R P k ∧
      equalVelDiscU v₀ R P k ≤ R * (1 + P ^ 2) := by
  set s := Real.pi * (k : ℝ) * (v₀ + 1) / 2
  set M := R * (1 + P ^ 2)
  set D := R * |P ^ 2 - 1|
  have hD0 : 0 ≤ D := mul_nonneg hR (abs_nonneg _)
  have hM0 : 0 ≤ M := mul_nonneg hR (by positivity)
  have hDM : D ≤ M :=
    mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hR
  have hM2D2 : 0 ≤ M ^ 2 - D ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hD0 hDM 2)
  have hX : equalVelDiscX v₀ R P k = M ^ 2 - s ^ 2 := by
    rw [equalVelDiscX_def]; dsimp only [M, s]; ring
  have hY2 : equalVelDiscY v₀ R P k ^ 2 = 4 * s ^ 2 * D ^ 2 := by
    rw [equalVelDiscY_def]; simp only [D, s, mul_pow, div_pow, sq_abs]; ring
  set X := equalVelDiscX v₀ R P k
  set Y := equalVelDiscY v₀ R P k
  set Rxy := Real.sqrt (X ^ 2 + Y ^ 2)
  have hlow_sq : D ^ 2 ≤ (Rxy + X) / 2 := by
    have h1 : 2 * D ^ 2 - X ≤ Rxy := by
      rcases le_or_gt (2 * D ^ 2 - X) 0 with hle | hgt
      · exact hle.trans (Real.sqrt_nonneg _)
      · rw [Real.le_sqrt hgt.le (by positivity)]
        have hid : (X ^ 2 + Y ^ 2) - (2 * D ^ 2 - X) ^ 2 = 4 * D ^ 2 * (M ^ 2 - D ^ 2) := by
          rw [hX, hY2]; ring
        nlinarith [sq_nonneg D]
    linarith
  have hhigh_sq : (Rxy + X) / 2 ≤ M ^ 2 := by
    have h2M : 0 ≤ 2 * M ^ 2 - X := by rw [hX]; nlinarith [sq_nonneg M, sq_nonneg s]
    have h1 : Rxy ≤ 2 * M ^ 2 - X := by
      rw [Real.sqrt_le_iff]
      refine ⟨h2M, ?_⟩
      have hid : (2 * M ^ 2 - X) ^ 2 - (X ^ 2 + Y ^ 2) = 4 * s ^ 2 * (M ^ 2 - D ^ 2) := by
        rw [hX, hY2]; ring
      nlinarith [sq_nonneg s]
    linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq hD0, equalVelDiscU_def]
    exact Real.sqrt_le_sqrt hlow_sq
  · rw [← Real.sqrt_sq hM0, equalVelDiscU_def]
    exact Real.sqrt_le_sqrt hhigh_sq

private lemma neg_M_pm_D_eq (R P : ℝ) (hR : 0 ≤ R) :
    (-(R * (1 + P ^ 2)) + R * |P ^ 2 - 1|) / 2 = max (-R) (-R * P ^ 2) ∧
    (-(R * (1 + P ^ 2)) - R * |P ^ 2 - 1|) / 2 = min (-R) (-R * P ^ 2) := by
  rcases le_or_gt (P ^ 2) 1 with hle | hgt
  · rw [abs_of_nonpos (by linarith), max_eq_right (by nlinarith), min_eq_left (by nlinarith)]
    constructor <;> ring
  · rw [abs_of_pos (by linarith), max_eq_left (by nlinarith), min_eq_right (by nlinarith)]
    constructor <;> ring

/-- Sharp real-part enclosure for all equal-velocity eigenvalues `λ_k^±` (`k : ℤ`):
`-R(1 + P²) ≤ Re(λ_k^-) ≤ min(-R, -R P²) ≤ max(-R, -R P²) ≤ Re(λ_k^+) ≤ 0`. -/
theorem re_lambda_bounds (v₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) (P : ℝ) (k : ℤ) :
    -R * (1 + P ^ 2) ≤ (lambdaMinus v₀ R P k).re ∧
      (lambdaMinus v₀ R P k).re ≤ min (-R) (-R * P ^ 2) ∧
      min (-R) (-R * P ^ 2) ≤ max (-R) (-R * P ^ 2) ∧
      max (-R) (-R * P ^ 2) ≤ (lambdaPlus v₀ R P k).re ∧
      (lambdaPlus v₀ R P k).re ≤ 0 := by
  obtain ⟨hD, hM⟩ := equalVelDiscU_bounds v₀ hR P k
  obtain ⟨hmax, hmin⟩ := neg_M_pm_D_eq R P hR
  rw [lambdaMinus_re, lambdaPlus_re]
  exact ⟨by linarith, by linarith, min_le_max, by linarith, by linarith⟩

/-- Ordering chain `-R(1 + P²) = Re(λ_0^-) ≤ Re(λ_k^-) ≤ Re(λ_k^+) ≤ Re(λ_0^+) = 0`. -/
theorem re_lambda_chain (v₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) (P : ℝ) (k : ℤ) :
    (lambdaMinus v₀ R P 0).re = -R * (1 + P ^ 2) ∧
      (lambdaPlus v₀ R P 0).re = 0 ∧
      -R * (1 + P ^ 2) ≤ (lambdaMinus v₀ R P k).re ∧
      (lambdaMinus v₀ R P k).re ≤ (lambdaPlus v₀ R P k).re ∧
      (lambdaPlus v₀ R P k).re ≤ 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := re_lambda_bounds v₀ hR P k
  refine ⟨?_, ?_, h1, (h2.trans h3).trans h4, h5⟩
  · rw [lambdaMinus_zero hR]; simp [-Complex.ofReal_pow]
  · rw [lambdaPlus_zero hR]; simp

/-- `equalVelDiscU v₀ R P k` is nonincreasing in `|k|`. -/
theorem equalVelDiscU_antitone_abs {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 ≤ R) {k₁ k₂ : ℤ}
    (hk : |(k₁ : ℝ)| ≤ |(k₂ : ℝ)|) :
    equalVelDiscU v₀ R P k₂ ≤ equalVelDiscU v₀ R P k₁ := by
  set a := Real.pi * (v₀ + 1) / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  set u := (a * |(k₁ : ℝ)|) ^ 2
  set w := (a * |(k₂ : ℝ)|) ^ 2
  have huw : u ≤ w := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hk ha.le) 2
  set M := R * (1 + P ^ 2)
  set D := R * |P ^ 2 - 1|
  have hDM : D ≤ M :=
    mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hR
  have hM2D2 : 0 ≤ M ^ 2 - D ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (mul_nonneg hR (abs_nonneg _)) hDM 2)
  have hX1 : equalVelDiscX v₀ R P k₁ = M ^ 2 - u := by
    rw [equalVelDiscX_def]; simp only [M, u, a, mul_pow, div_pow, sq_abs]; ring
  have hX2 : equalVelDiscX v₀ R P k₂ = M ^ 2 - w := by
    rw [equalVelDiscX_def]; simp only [M, w, a, mul_pow, div_pow, sq_abs]; ring
  have hY1 : equalVelDiscY v₀ R P k₁ ^ 2 = 4 * D ^ 2 * u := by
    rw [equalVelDiscY_def]; simp only [D, u, a, mul_pow, div_pow, sq_abs]; ring
  have hY2 : equalVelDiscY v₀ R P k₂ ^ 2 = 4 * D ^ 2 * w := by
    rw [equalVelDiscY_def]; simp only [D, w, a, mul_pow, div_pow, sq_abs]; ring
  set Ru := Real.sqrt ((M ^ 2 - u) ^ 2 + 4 * D ^ 2 * u)
  set Rw := Real.sqrt ((M ^ 2 - w) ^ 2 + 4 * D ^ 2 * w)
  have hRu_ge : 0 ≤ Ru + M ^ 2 - u - 2 * D ^ 2 := by
    have h1 : u + 2 * D ^ 2 - M ^ 2 ≤ Ru := by
      rcases le_or_gt (u + 2 * D ^ 2 - M ^ 2) 0 with hle | hgt
      · exact hle.trans (Real.sqrt_nonneg _)
      · rw [Real.le_sqrt hgt.le (by positivity)]
        have hid : ((M ^ 2 - u) ^ 2 + 4 * D ^ 2 * u) - (u + 2 * D ^ 2 - M ^ 2) ^ 2 =
            4 * D ^ 2 * (M ^ 2 - D ^ 2) := by ring
        nlinarith [sq_nonneg D]
    linarith
  have hRw_le : Rw ≤ Ru + (w - u) := by
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr huw), ?_⟩
    have hRu_sq : Ru ^ 2 = (M ^ 2 - u) ^ 2 + 4 * D ^ 2 * u :=
      Real.sq_sqrt (by positivity)
    have hid : (Ru + (w - u)) ^ 2 - ((M ^ 2 - w) ^ 2 + 4 * D ^ 2 * w) =
        2 * (w - u) * (Ru + M ^ 2 - u - 2 * D ^ 2) := by linear_combination hRu_sq
    nlinarith [sub_nonneg.mpr huw]
  rw [equalVelDiscU_def, equalVelDiscU_def, hX1, hX2, hY1, hY2]
  exact Real.sqrt_le_sqrt (by linarith)

/-- `Re(λ_k^+)` is decreasing (antitone) as a function of `|k|`. -/
theorem re_lambdaPlus_antitone_abs {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 ≤ R) {k₁ k₂ : ℤ}
    (hk : |(k₁ : ℝ)| ≤ |(k₂ : ℝ)|) :
    (lambdaPlus v₀ R P k₂).re ≤ (lambdaPlus v₀ R P k₁).re := by
  rw [lambdaPlus_re, lambdaPlus_re]
  linarith [equalVelDiscU_antitone_abs (P := P) hv₀ hR hk]

/-- `Re(λ_k^-)` is increasing (monotone) as a function of `|k|`. -/
theorem re_lambdaMinus_monotone_abs {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 ≤ R) {k₁ k₂ : ℤ}
    (hk : |(k₁ : ℝ)| ≤ |(k₂ : ℝ)|) :
    (lambdaMinus v₀ R P k₁).re ≤ (lambdaMinus v₀ R P k₂).re := by
  rw [lambdaMinus_re, lambdaMinus_re]
  linarith [equalVelDiscU_antitone_abs (P := P) hv₀ hR hk]

private lemma tendsto_inv_abs_cocompact_int :
    Tendsto (fun k : ℤ ↦ (|(k : ℝ)|)⁻¹) (cocompact ℤ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : (0 : ℝ) < N := lt_trans (div_pos zero_lt_one hε) hN
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  have hbound : ∀ k : ℤ, (N : ℝ) ≤ |(k : ℝ)| → dist (|(k : ℝ)|)⁻¹ 0 < ε := fun k hk ↦ by
    have hk_pos : 0 < |(k : ℝ)| := lt_of_lt_of_le hN_pos hk
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos), inv_eq_one_div,
      div_lt_iff₀ hk_pos]
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  refine ⟨eventually_atBot.mpr ⟨-(N : ℤ), fun k hk ↦ hbound k ?_⟩,
    eventually_atTop.mpr ⟨(N : ℤ), fun k hk ↦ hbound k ?_⟩⟩
  · have hkr : (k : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hk
    linarith [neg_le_abs (k : ℝ)]
  · exact ((by exact_mod_cast hk : (N : ℝ) ≤ (k : ℝ)).trans (le_abs_self _))

private lemma tendsto_equalVelDiscU_cocompact {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 ≤ R) :
    Tendsto (fun k : ℤ ↦ equalVelDiscU v₀ R P k) (cocompact ℤ) (𝓝 (R * |P ^ 2 - 1|)) := by
  set a := Real.pi * (v₀ + 1) / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  set M := R * (1 + P ^ 2)
  set D := R * |P ^ 2 - 1|
  have hD0 : 0 ≤ D := mul_nonneg hR (abs_nonneg _)
  have hM0 : 0 ≤ M := mul_nonneg hR (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / a + 1)
  have hupper : ∀ᶠ k : ℤ in cocompact ℤ,
      equalVelDiscU v₀ R P k ≤ D + (2 * D * M / a) * (|(k : ℝ)|)⁻¹ := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    have hmain : ∀ k : ℤ, (N : ℝ) ≤ |(k : ℝ)| →
        equalVelDiscU v₀ R P k ≤ D + (2 * D * M / a) * (|(k : ℝ)|)⁻¹ := fun k hk ↦ by
      have ht_gt : 2 * M / a + 1 < |(k : ℝ)| := lt_of_lt_of_le hN hk
      have ht_pos : 0 < |(k : ℝ)| := lt_of_le_of_lt (by positivity) ht_gt
      set s := a * |(k : ℝ)|
      have hs_pos : 0 < s := mul_pos ha ht_pos
      have h2M : 2 * M < s := by
        have h1 : 2 * M / a < |(k : ℝ)| := by linarith
        exact (div_lt_iff₀' ha).mp h1
      have hX : equalVelDiscX v₀ R P k = M ^ 2 - s ^ 2 := by
        rw [equalVelDiscX_def]; simp only [M, s, a, mul_pow, div_pow, sq_abs]; ring
      have hY2 : equalVelDiscY v₀ R P k ^ 2 = 4 * s ^ 2 * D ^ 2 := by
        rw [equalVelDiscY_def]; simp only [D, s, a, mul_pow, div_pow, sq_abs]; ring
      set X := equalVelDiscX v₀ R P k
      set Y := equalVelDiscY v₀ R P k
      set Rxy := Real.sqrt (X ^ 2 + Y ^ 2)
      have hsM : (1 / 2 : ℝ) * s ^ 2 ≤ s ^ 2 - M ^ 2 := by nlinarith
      have hX_neg : X < 0 := by rw [hX]; nlinarith
      have hRxy_ge : -X ≤ Rxy := by
        calc -X = |X| := (abs_of_neg hX_neg).symm
          _ = Real.sqrt (X ^ 2) := (Real.sqrt_sq_eq_abs X).symm
          _ ≤ Rxy := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg Y))
      have hden_pos : 0 < Rxy - X := by linarith
      have hden_ge : s ^ 2 ≤ Rxy - X := by rw [hX] at hRxy_ge ⊢; linarith
      have hprod : ((Rxy + X) / 2) * (Rxy - X) = 2 * s ^ 2 * D ^ 2 := by
        have hsq : Rxy ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
        rw [hY2] at hsq; linear_combination hsq / 2
      have hquot : (Rxy + X) / 2 ≤ D ^ 2 + 2 * D ^ 2 * M ^ 2 / s ^ 2 := by
        have h1 : (Rxy + X) / 2 = 2 * s ^ 2 * D ^ 2 / (Rxy - X) :=
          (eq_div_iff hden_pos.ne').mpr hprod
        -- Wait: 2 * s^2 * D^2 / (Rxy - X) needs Rxy - X ≥ 2 * (s^2 - M^2)!
        have hden2 : 2 * (s ^ 2 - M ^ 2) ≤ Rxy - X := by rw [hX] at hRxy_ge ⊢; linarith
        have hsm_pos : 0 < 2 * (s ^ 2 - M ^ 2) := by linarith
        rw [h1]
        calc 2 * s ^ 2 * D ^ 2 / (Rxy - X)
            ≤ 2 * s ^ 2 * D ^ 2 / (2 * (s ^ 2 - M ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) hsm_pos hden2
          _ = D ^ 2 + D ^ 2 * M ^ 2 / (s ^ 2 - M ^ 2) := by
              have hne : s ^ 2 - M ^ 2 ≠ 0 := by linarith
              field_simp [hne]; ring
          _ ≤ D ^ 2 + D ^ 2 * M ^ 2 / ((1 / 2 : ℝ) * s ^ 2) := by
              gcongr
          _ = D ^ 2 + 2 * D ^ 2 * M ^ 2 / s ^ 2 := by
              field_simp [hs_pos.ne']
      have hU_le : equalVelDiscU v₀ R P k ≤ D + 2 * D * M / s := by
        rw [equalVelDiscU_def, Real.sqrt_le_iff]
        refine ⟨by positivity, hquot.trans ?_⟩
        have hdiff : (D + 2 * D * M / s) ^ 2 - (D ^ 2 + 2 * D ^ 2 * M ^ 2 / s ^ 2) =
            4 * D ^ 2 * M / s + 2 * D ^ 2 * M ^ 2 / s ^ 2 := by
          field_simp [hs_pos.ne']; ring
        have hpos1 : 0 ≤ 4 * D ^ 2 * M / s := by positivity
        have hpos2 : 0 ≤ 2 * D ^ 2 * M ^ 2 / s ^ 2 := by positivity
        linarith
      refine hU_le.trans_eq ?_
      dsimp only [s]; rw [inv_eq_one_div]; field_simp [ha.ne', ht_pos.ne']
    refine ⟨eventually_atBot.mpr ⟨-(N : ℤ), fun k hk ↦ hmain k ?_⟩,
      eventually_atTop.mpr ⟨(N : ℤ), fun k hk ↦ hmain k ?_⟩⟩
    · have hkr : (k : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hk
      linarith [neg_le_abs (k : ℝ)]
    · exact ((by exact_mod_cast hk : (N : ℝ) ≤ (k : ℝ)).trans (le_abs_self _))
  have hlim_rhs : Tendsto (fun k : ℤ ↦ D + (2 * D * M / a) * (|(k : ℝ)|)⁻¹) (cocompact ℤ)
      (𝓝 D) := by
    simpa using tendsto_const_nhds.add
      (tendsto_inv_abs_cocompact_int.const_mul (2 * D * M / a))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun k ↦ (equalVelDiscU_bounds v₀ hR P k).1) hupper

/-- As `|k| → ∞` (`cocompact ℤ`), `Re(λ_k^+) → max(-R, -R P²)`. -/
theorem tendsto_re_lambdaPlus_cocompact {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 ≤ R) :
    Tendsto (fun k : ℤ ↦ (lambdaPlus v₀ R P k).re) (cocompact ℤ)
      (𝓝 (max (-R) (-R * P ^ 2))) := by
  obtain ⟨hmax, -⟩ := neg_M_pm_D_eq R P hR
  rw [← hmax]
  have h := (tendsto_const_nhds (x := -(R * (1 + P ^ 2)) / 2)).add
    ((tendsto_equalVelDiscU_cocompact (P := P) hv₀ hR).div_const 2)
  simpa only [lambdaPlus_re, add_div] using h

/-- As `|k| → ∞` (`cocompact ℤ`), `Re(λ_k^-) → min(-R, -R P²)`. -/
theorem tendsto_re_lambdaMinus_cocompact {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 ≤ R) :
    Tendsto (fun k : ℤ ↦ (lambdaMinus v₀ R P k).re) (cocompact ℤ)
      (𝓝 (min (-R) (-R * P ^ 2))) := by
  obtain ⟨-, hmin⟩ := neg_M_pm_D_eq R P hR
  rw [← hmin]
  have h := (tendsto_const_nhds (x := -(R * (1 + P ^ 2)) / 2)).sub
    ((tendsto_equalVelDiscU_cocompact (P := P) hv₀ hR).div_const 2)
  simpa only [lambdaMinus_re, sub_div] using h

private lemma strictMonoOn_Ici_and_tendsto_of_step_ge {g : ℤ → ℝ} {K : ℤ} {δ : ℝ}
    (hδ : 0 < δ) (hstep : ∀ k : ℤ, K ≤ k → δ ≤ g (k + 1) - g k) :
    StrictMonoOn g (Set.Ici K) ∧ Tendsto g atTop atTop := by
  have hdiff : ∀ (n : ℕ) (k : ℤ), K ≤ k → (n : ℝ) * δ ≤ g (k + n) - g k := by
    intro n
    induction n with
    | zero => intro k _; simp
    | succ n ih =>
      intro k hk
      have h1 := ih k hk
      have h2 := hstep (k + n) (by omega)
      have heq : k + ((n + 1 : ℕ) : ℤ) = (k + n) + 1 := by omega
      rw [heq, Nat.cast_add, Nat.cast_one]
      linarith
  refine ⟨fun k₁ hk₁ k₂ hk₂ hlt ↦ ?_, tendsto_atTop.mpr fun B ↦ ?_⟩
  · obtain ⟨n, hn_pos, rfl⟩ : ∃ n : ℕ, 0 < n ∧ k₂ = k₁ + n :=
      ⟨(k₂ - k₁).toNat, by omega, by omega⟩
    have hd := hdiff n k₁ hk₁
    have hnδ : 0 < (n : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hn_pos) hδ
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_ge ((B - g K) / δ)
    refine eventually_atTop.mpr ⟨K + N, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = K + m := ⟨(k - K).toNat, by omega⟩
    have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show N ≤ m by omega)
    have hd := hdiff m K le_rfl
    have hB : B - g K ≤ (m : ℝ) * δ :=
      ((div_le_iff₀ hδ).mp hN).trans (mul_le_mul_of_nonneg_right hmN hδ.le)
    linarith

private lemma im_linear_step_bounds {g : ℤ → ℝ} {m b C : ℝ} {K₀ : ℕ}
    (hm : 0 < m) (hC : 0 ≤ C)
    (herr : ∀ k : ℤ, (K₀ : ℝ) ≤ |(k : ℝ)| → |g k - (m * (k : ℝ) + b / (k : ℝ))| ≤ C / |(k : ℝ)|) :
    ∃ K : ℤ, 1 ≤ K ∧
      (∀ k : ℤ, K ≤ k → m / 2 ≤ g (k + 1) - g k) ∧
      (∀ k : ℤ, k ≤ -K → m / 2 ≤ g k - g (k - 1)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max (K₀ : ℝ) 2) ((4 * |b| + 8 * C) / m + 2))
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNK0 : (K₀ : ℝ) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNm : (4 * |b| + 8 * C) / m + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ (N : ℤ) := by
    exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  refine ⟨(N : ℤ), hN1, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hkr : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have hk1_pos : (1 : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have habs_k : |(k : ℝ)| = (k : ℝ) := abs_of_pos (by linarith)
    have habs_k1 : |((k + 1 : ℤ) : ℝ)| = (k : ℝ) + 1 := by
      rw [Int.cast_add, Int.cast_one, abs_of_pos (by linarith)]
    have he1 := herr k (by rw [habs_k]; linarith)
    have he2 := herr (k + 1) (by rw [habs_k1]; linarith)
    rw [habs_k] at he1
    rw [habs_k1, Int.cast_add, Int.cast_one] at he2
    have hb_diff : |b / ((k : ℝ) + 1) - b / (k : ℝ)| ≤ |b| / (k : ℝ) := by
      have hne1 : (k : ℝ) + 1 ≠ 0 := by linarith
      have hne0 : (k : ℝ) ≠ 0 := by linarith
      rw [show b / ((k : ℝ) + 1) - b / (k : ℝ) = -b / ((k : ℝ) * ((k : ℝ) + 1)) by
        field_simp [hne0, hne1]; ring, abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < (k : ℝ) * ((k : ℝ) + 1))]
      exact div_le_div_of_nonneg_left (abs_nonneg b) (by linarith) (by nlinarith)
    have hsmall : (|b| + 2 * C) / (k : ℝ) ≤ m / 4 := by
      have h1 : 4 * |b| + 8 * C ≤ m * (k : ℝ) := by
        have hmN : 4 * |b| + 8 * C ≤ m * (N : ℝ) := by
          have := (div_le_iff₀ hm).mp (show (4 * |b| + 8 * C) / m ≤ N by linarith)
          linarith
        nlinarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hC1 : C / ((k : ℝ) + 1) ≤ C / (k : ℝ) :=
      div_le_div_of_nonneg_left hC (by linarith) (by linarith)
    have hlin : (m * ((k : ℝ) + 1) + b / ((k : ℝ) + 1)) - (m * (k : ℝ) + b / (k : ℝ)) =
        m + (b / ((k : ℝ) + 1) - b / (k : ℝ)) := by ring
    have h1 := (abs_le.mp he1).2
    have h2 := (abs_le.mp he2).1
    have h3 := (abs_le.mp hb_diff).1
    have hsplit : (|b| + 2 * C) / (k : ℝ) = |b| / (k : ℝ) + 2 * (C / (k : ℝ)) := by ring
    linarith
  · have hkr : (k : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hk
    have hk_neg : (k : ℝ) ≤ -2 := by linarith
    have hkm1_neg : ((k - 1 : ℤ) : ℝ) ≤ -3 := by push_cast; linarith
    have habs_k : |(k : ℝ)| = -(k : ℝ) := abs_of_neg (by linarith)
    have habs_km1 : |((k - 1 : ℤ) : ℝ)| = -((k : ℝ) - 1) := by
      rw [Int.cast_sub, Int.cast_one, abs_of_neg (by linarith)]
    have he1 := herr k (by rw [habs_k]; linarith)
    have he2 := herr (k - 1) (by rw [habs_km1]; linarith)
    rw [habs_k] at he1
    rw [habs_km1, Int.cast_sub, Int.cast_one] at he2
    set t := -(k : ℝ)
    have ht_ge : (N : ℝ) ≤ t := by dsimp only [t]; linarith
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t + 1 := by linarith
    have hb_diff : |b / (k : ℝ) - b / ((k : ℝ) - 1)| ≤ |b| / t := by
      have hne0 : (k : ℝ) ≠ 0 := by linarith
      have hne1 : (k : ℝ) - 1 ≠ 0 := by linarith
      have hprod_pos : 0 < t * (t + 1) := mul_pos ht_pos ht1_pos
      rw [show b / (k : ℝ) - b / ((k : ℝ) - 1) = -b / (t * (t + 1)) by
        field_simp [hne0, hne1, ht_pos.ne', ht1_pos.ne']; dsimp only [t]; ring, abs_div, abs_neg,
        abs_of_pos hprod_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg b) ht_pos (by nlinarith)
    have hsmall : (|b| + 2 * C) / t ≤ m / 4 := by
      have h1 : 4 * |b| + 8 * C ≤ m * t := by
        have hmN : 4 * |b| + 8 * C ≤ m * (N : ℝ) := by
          have := (div_le_iff₀ hm).mp (show (4 * |b| + 8 * C) / m ≤ N by linarith)
          linarith
        nlinarith
      rw [div_le_div_iff₀ ht_pos (by norm_num)]; linarith
    have hC1 : C / (t + 1) ≤ C / t :=
      div_le_div_of_nonneg_left hC ht_pos (by linarith)
    have hC1' : C / -((k : ℝ) - 1) ≤ C / t := by
      simpa [show -((k : ℝ) - 1) = t + 1 by dsimp only [t]; ring] using hC1
    have hlin : (m * (k : ℝ) + b / (k : ℝ)) - (m * ((k : ℝ) - 1) + b / ((k : ℝ) - 1)) =
        m + (b / (k : ℝ) - b / ((k : ℝ) - 1)) := by ring
    have h1 := (abs_le.mp he1).1
    have h2 := (abs_le.mp he2).2
    have h3 := (abs_le.mp hb_diff).1
    have hsplit : (|b| + 2 * C) / t = |b| / t + 2 * (C / t) := by ring
    linarith

private lemma extract_im_asymp_bound {f : ℤ → ℂ} {re0 re2 m b : ℝ}
    (hO : (fun k : ℤ ↦ f k - (((re0 + re2 / (k : ℝ) ^ 2 : ℝ) : ℂ) +
      ((m * (k : ℝ) + b / (k : ℝ) : ℝ) : ℂ) * I)) =O[cocompact ℤ]
      (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3)) :
    ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧
      ∀ k : ℤ, (K₀ : ℝ) ≤ |(k : ℝ)| → |(f k).im - (m * (k : ℝ) + b / (k : ℝ))| ≤ C / |(k : ℝ)| := by
  obtain ⟨c, hc_pos, hc⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff, cocompact_eq_atBot_atTop, Filter.eventually_sup] at hc
  obtain ⟨Ka, hKa⟩ := eventually_atBot.mp hc.1
  obtain ⟨Kb, hKb⟩ := eventually_atTop.mp hc.2
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max 1 (max (-Ka : ℝ) (Kb : ℝ)))
  have hK1 : 1 ≤ K₀ := by
    have : (1 : ℝ) ≤ K₀ := le_trans (le_max_left _ _) hK₀
    exact_mod_cast this
  refine ⟨c, K₀, hc_pos.le, hK1, fun k hk ↦ ?_⟩
  have hk_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := le_trans (by exact_mod_cast hK1) hk
  have hbound_at : ‖f k - (((re0 + re2 / (k : ℝ) ^ 2 : ℝ) : ℂ) +
      ((m * (k : ℝ) + b / (k : ℝ) : ℝ) : ℂ) * I)‖ ≤ c * ‖(1 : ℝ) / |(k : ℝ)| ^ 3‖ := by
    rcases le_or_gt 0 k with hkn | hkn
    · rw [abs_of_nonneg (by exact_mod_cast hkn)] at hk
      have hkKb : Kb ≤ k := by
        have : (Kb : ℝ) ≤ (k : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hK₀.trans hk)
        exact_mod_cast this
      exact hKb k hkKb
    · rw [abs_of_neg (by exact_mod_cast hkn)] at hk
      have hkKa : k ≤ Ka := by
        have : -(Ka : ℝ) ≤ -(k : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hK₀.trans hk)
        have h2 : (k : ℝ) ≤ (Ka : ℝ) := by linarith
        exact_mod_cast h2
      exact hKa k hkKa
  have him_le : |(f k).im - (m * (k : ℝ) + b / (k : ℝ))| ≤
      ‖f k - (((re0 + re2 / (k : ℝ) ^ 2 : ℝ) : ℂ) +
        ((m * (k : ℝ) + b / (k : ℝ) : ℝ) : ℂ) * I)‖ := by
    have him := Complex.abs_im_le_norm
      (f k - (((re0 + re2 / (k : ℝ) ^ 2 : ℝ) : ℂ) +
        ((m * (k : ℝ) + b / (k : ℝ) : ℝ) : ℂ) * I))
    have hre_im : (f k - (((re0 + re2 / (k : ℝ) ^ 2 : ℝ) : ℂ) +
        ((m * (k : ℝ) + b / (k : ℝ) : ℝ) : ℂ) * I)).im =
        (f k).im - (m * (k : ℝ) + b / (k : ℝ)) := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rwa [hre_im] at him
  have hpow : |(k : ℝ)| ≤ |(k : ℝ)| ^ 3 := by nlinarith [sq_nonneg |(k : ℝ)|]
  calc |(f k).im - (m * (k : ℝ) + b / (k : ℝ))|
      ≤ c * ‖(1 : ℝ) / |(k : ℝ)| ^ 3‖ := him_le.trans hbound_at
    _ = c / |(k : ℝ)| ^ 3 := by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), mul_one_div]
    _ ≤ c / |(k : ℝ)| := div_le_div_of_nonneg_left hc_pos.le (by linarith) hpow

/-- Eventual monotonicity and divergence of `Im(λ_k^±)` when `P > 1`:
`Im(λ_k^+)` increases to `+∞` as `k → +∞` and decreases to `-∞` as `k → -∞`, while
`Im(λ_k^-)` decreases to `-∞` as `k → +∞` and increases to `+∞` as `k → -∞`. -/
theorem im_lambda_tendsto_and_mono_of_gt_one {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R)
    (hP : 1 < P) :
    Tendsto (fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) atTop atTop ∧
      Tendsto (fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) atBot atBot ∧
      Tendsto (fun k : ℤ ↦ (lambdaMinus v₀ R P k).im) atTop atBot ∧
      Tendsto (fun k : ℤ ↦ (lambdaMinus v₀ R P k).im) atBot atTop ∧
      ∃ K : ℤ, 1 ≤ K ∧
        StrictMonoOn (fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) (Set.Ici K) ∧
        StrictMonoOn (fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) (Set.Iic (-K)) ∧
        StrictAntiOn (fun k : ℤ ↦ (lambdaMinus v₀ R P k).im) (Set.Ici K) ∧
        StrictAntiOn (fun k : ℤ ↦ (lambdaMinus v₀ R P k).im) (Set.Iic (-K)) := by
  have hp_raw := lambdaPlus_asymp_of_gt_one hv₀ hR hP
  have hp_rew : (fun k : ℤ ↦ lambdaPlus v₀ R P k -
      (((-R + (4 * R ^ 3 * (P ^ 2 - 1) * P ^ 2 / (Real.pi ^ 2 * (v₀ + 1) ^ 2)) /
          (k : ℝ) ^ 2 : ℝ) : ℂ) +
        (((Real.pi / 2) * (k : ℝ) +
          (-(2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1)))) / (k : ℝ) : ℝ) : ℂ) * I))
      =O[cocompact ℤ] (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3) := by
    refine hp_raw.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    simp only [div_eq_mul_inv, mul_inv]; push_cast; ring
  obtain ⟨Cp, K0p, hCp, _, herr_p⟩ := extract_im_asymp_bound hp_rew
  obtain ⟨Kp, hKp1, hstep_p_top, hstep_p_bot⟩ :=
    im_linear_step_bounds (by positivity : 0 < Real.pi / 2) hCp herr_p
  have hm_raw := lambdaMinus_asymp_of_gt_one hv₀ hR hP
  have hm_neg : (fun k : ℤ ↦ -lambdaMinus v₀ R P k -
      (((R * P ^ 2 + (4 * R ^ 3 * (P ^ 2 - 1) * P ^ 2 / (Real.pi ^ 2 * (v₀ + 1) ^ 2)) /
          (k : ℝ) ^ 2 : ℝ) : ℂ) +
        (((Real.pi * v₀ / 2) * (k : ℝ) +
          (-(2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1)))) / (k : ℝ) : ℝ) : ℂ) * I))
      =O[cocompact ℤ] (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3) := by
    refine hm_raw.neg_left.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    simp only [div_eq_mul_inv, mul_inv]; push_cast; ring
  obtain ⟨Cm, K0m, hCm, _, herr_m⟩ := extract_im_asymp_bound hm_neg
  obtain ⟨Km, hKm1, hstep_m_top, hstep_m_bot⟩ :=
    im_linear_step_bounds (by positivity : 0 < Real.pi * v₀ / 2) hCm herr_m
  let K := max Kp Km
  have hK_ge1 : 1 ≤ K := le_trans hKp1 (le_max_left _ _)
  have hp_top := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) (K := K)
    (by positivity : 0 < Real.pi / 4)
    (fun k hk ↦ by
      have hs := hstep_p_top k (le_trans (le_max_left _ _) hk)
      linarith [show Real.pi / 2 / 2 = Real.pi / 4 by ring])
  have hp_bot_aux := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ -(lambdaPlus v₀ R P (-k)).im) (K := K)
    (by positivity : 0 < Real.pi / 4)
    (fun k hk ↦ by
      have hk' : -k ≤ -Kp := by linarith [le_max_left Kp Km]
      have hs := hstep_p_bot (-k) hk'
      rw [show -(k + 1) = -k - 1 by omega]; linarith [show Real.pi / 2 / 2 = Real.pi / 4 by ring])
  have hm_top_aux := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ -(lambdaMinus v₀ R P k).im) (K := K)
    (by positivity : 0 < Real.pi * v₀ / 4)
    (fun k hk ↦ by
      have hs := hstep_m_top k (le_trans (le_max_right _ _) hk)
      simp only [Complex.neg_im] at hs
      linarith [show Real.pi * v₀ / 2 / 2 = Real.pi * v₀ / 4 by ring])
  have hm_bot_aux := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ (lambdaMinus v₀ R P (-k)).im) (K := K)
    (by positivity : 0 < Real.pi * v₀ / 4)
    (fun k hk ↦ by
      have hk' : -k ≤ -Km := by linarith [le_max_right Kp Km]
      have hs := hstep_m_bot (-k) hk'
      simp only [Complex.neg_im] at hs
      rw [show -(k + 1) = -k - 1 by omega]
      linarith [show Real.pi * v₀ / 2 / 2 = Real.pi * v₀ / 4 by ring])
  refine ⟨hp_top.2, ?_, ?_, ?_, K, hK_ge1, hp_top.1, ?_, ?_, ?_⟩
  · have h1 := Filter.tendsto_neg_atTop_atBot.comp
      (hp_bot_aux.2.comp Filter.tendsto_neg_atBot_atTop)
    simpa [Function.comp_def] using h1
  · have h1 := Filter.tendsto_neg_atTop_atBot.comp hm_top_aux.2
    simpa [Function.comp_def] using h1
  · have h1 := hm_bot_aux.2.comp Filter.tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using h1
  · intro k₁ hk₁ k₂ hk₂ hlt
    change k₁ ≤ -K at hk₁; change k₂ ≤ -K at hk₂
    have h := hp_bot_aux.1 (show K ≤ -k₂ by omega) (show K ≤ -k₁ by omega) (by omega)
    dsimp only at h; rw [neg_neg, neg_neg] at h; linarith
  · intro k₁ hk₁ k₂ hk₂ hlt
    have h := hm_top_aux.1 hk₁ hk₂ hlt
    dsimp only at h; linarith
  · intro k₁ hk₁ k₂ hk₂ hlt
    change k₁ ≤ -K at hk₁; change k₂ ≤ -K at hk₂
    have h := hm_bot_aux.1 (show K ≤ -k₂ by omega) (show K ≤ -k₁ by omega) (by omega)
    dsimp only at h; rw [neg_neg, neg_neg] at h; exact h

/-- Eventual monotonicity and divergence of `Im(λ_k^±)` when `0 < P < 1`:
`Im(λ_k^+)` decreases to `-∞` as `k → +∞` and increases to `+∞` as `k → -∞`, while
`Im(λ_k^-)` increases to `+∞` as `k → +∞` and decreases to `-∞` as `k → -∞`. -/
theorem im_lambda_tendsto_and_mono_of_lt_one {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R)
    (hP0 : 0 < P) (hP1 : P < 1) :
    Tendsto (fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) atTop atBot ∧
      Tendsto (fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) atBot atTop ∧
      Tendsto (fun k : ℤ ↦ (lambdaMinus v₀ R P k).im) atTop atTop ∧
      Tendsto (fun k : ℤ ↦ (lambdaMinus v₀ R P k).im) atBot atBot ∧
      ∃ K : ℤ, 1 ≤ K ∧
        StrictAntiOn (fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) (Set.Ici K) ∧
        StrictAntiOn (fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) (Set.Iic (-K)) ∧
        StrictMonoOn (fun k : ℤ ↦ (lambdaMinus v₀ R P k).im) (Set.Ici K) ∧
        StrictMonoOn (fun k : ℤ ↦ (lambdaMinus v₀ R P k).im) (Set.Iic (-K)) := by
  have hp_raw := lambdaPlus_asymp_of_lt_one hv₀ hR hP0 hP1
  have hp_neg : (fun k : ℤ ↦ -lambdaPlus v₀ R P k -
      (((R * P ^ 2 + (4 * R ^ 3 * (P ^ 2 - 1) * P ^ 2 / (Real.pi ^ 2 * (v₀ + 1) ^ 2)) /
          (k : ℝ) ^ 2 : ℝ) : ℂ) +
        (((Real.pi * v₀ / 2) * (k : ℝ) +
          (-(2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1)))) / (k : ℝ) : ℝ) : ℂ) * I))
      =O[cocompact ℤ] (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3) := by
    refine hp_raw.neg_left.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    simp only [div_eq_mul_inv, mul_inv]; push_cast; ring
  obtain ⟨Cp, K0p, hCp, _, herr_p⟩ := extract_im_asymp_bound hp_neg
  obtain ⟨Kp, hKp1, hstep_p_top, hstep_p_bot⟩ :=
    im_linear_step_bounds (by positivity : 0 < Real.pi * v₀ / 2) hCp herr_p
  have hm_raw := lambdaMinus_asymp_of_lt_one hv₀ hR hP0 hP1
  have hm_rew : (fun k : ℤ ↦ lambdaMinus v₀ R P k -
      (((-R + (4 * R ^ 3 * (P ^ 2 - 1) * P ^ 2 / (Real.pi ^ 2 * (v₀ + 1) ^ 2)) /
          (k : ℝ) ^ 2 : ℝ) : ℂ) +
        (((Real.pi / 2) * (k : ℝ) +
          (-(2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1)))) / (k : ℝ) : ℝ) : ℂ) * I))
      =O[cocompact ℤ] (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3) := by
    refine hm_raw.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    simp only [div_eq_mul_inv, mul_inv]; push_cast; ring
  obtain ⟨Cm, K0m, hCm, _, herr_m⟩ := extract_im_asymp_bound hm_rew
  obtain ⟨Km, hKm1, hstep_m_top, hstep_m_bot⟩ :=
    im_linear_step_bounds (by positivity : 0 < Real.pi / 2) hCm herr_m
  let K := max Kp Km
  have hK_ge1 : 1 ≤ K := le_trans hKp1 (le_max_left _ _)
  have hp_top_aux := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ -(lambdaPlus v₀ R P k).im) (K := K)
    (by positivity : 0 < Real.pi * v₀ / 4)
    (fun k hk ↦ by
      have hs := hstep_p_top k (le_trans (le_max_left _ _) hk)
      simp only [Complex.neg_im] at hs
      linarith [show Real.pi * v₀ / 2 / 2 = Real.pi * v₀ / 4 by ring])
  have hp_bot_aux := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ (lambdaPlus v₀ R P (-k)).im) (K := K)
    (by positivity : 0 < Real.pi * v₀ / 4)
    (fun k hk ↦ by
      have hk' : -k ≤ -Kp := by linarith [le_max_left Kp Km]
      have hs := hstep_p_bot (-k) hk'
      simp only [Complex.neg_im] at hs
      rw [show -(k + 1) = -k - 1 by omega]
      linarith [show Real.pi * v₀ / 2 / 2 = Real.pi * v₀ / 4 by ring])
  have hm_top := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ (lambdaMinus v₀ R P k).im) (K := K)
    (by positivity : 0 < Real.pi / 4)
    (fun k hk ↦ by
      have hs := hstep_m_top k (le_trans (le_max_right _ _) hk)
      linarith [show Real.pi / 2 / 2 = Real.pi / 4 by ring])
  have hm_bot_aux := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ -(lambdaMinus v₀ R P (-k)).im) (K := K)
    (by positivity : 0 < Real.pi / 4)
    (fun k hk ↦ by
      have hk' : -k ≤ -Km := by linarith [le_max_right Kp Km]
      have hs := hstep_m_bot (-k) hk'
      rw [show -(k + 1) = -k - 1 by omega]
      linarith [show Real.pi / 2 / 2 = Real.pi / 4 by ring])
  refine ⟨?_, ?_, hm_top.2, ?_, K, hK_ge1, ?_, ?_, hm_top.1, ?_⟩
  · have h1 := Filter.tendsto_neg_atTop_atBot.comp hp_top_aux.2
    simpa [Function.comp_def] using h1
  · have h1 := hp_bot_aux.2.comp Filter.tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using h1
  · have h1 := Filter.tendsto_neg_atTop_atBot.comp
      (hm_bot_aux.2.comp Filter.tendsto_neg_atBot_atTop)
    simpa [Function.comp_def] using h1
  · intro k₁ hk₁ k₂ hk₂ hlt
    have h := hp_top_aux.1 hk₁ hk₂ hlt
    dsimp only at h; linarith
  · intro k₁ hk₁ k₂ hk₂ hlt
    change k₁ ≤ -K at hk₁; change k₂ ≤ -K at hk₂
    have h := hp_bot_aux.1 (show K ≤ -k₂ by omega) (show K ≤ -k₁ by omega) (by omega)
    dsimp only at h; rw [neg_neg, neg_neg] at h; exact h
  · intro k₁ hk₁ k₂ hk₂ hlt
    change k₁ ≤ -K at hk₁; change k₂ ≤ -K at hk₂
    have h := hm_bot_aux.1 (show K ≤ -k₂ by omega) (show K ≤ -k₁ by omega) (by omega)
    dsimp only at h; rw [neg_neg, neg_neg] at h; linarith

/-- At `P = 1`, for `k` large and positive, `Im(λ_k^+)` increases monotonically to `+∞` and
`Im(λ_k^-)` decreases monotonically to `-∞` as `k → +∞`. -/
theorem im_lambda_tendsto_and_mono_P_eq_one_atTop {v₀ R : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) :
    Tendsto (fun k : ℤ ↦ (lambdaPlus v₀ R 1 k).im) atTop atTop ∧
      Tendsto (fun k : ℤ ↦ (lambdaMinus v₀ R 1 k).im) atTop atBot ∧
      ∃ K : ℤ, 1 ≤ K ∧
        StrictMonoOn (fun k : ℤ ↦ (lambdaPlus v₀ R 1 k).im) (Set.Ici K) ∧
        StrictAntiOn (fun k : ℤ ↦ (lambdaMinus v₀ R 1 k).im) (Set.Ici K) := by
  set a := Real.pi * (v₀ + 1) / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (max (4 * R / (Real.pi * (v₀ + 1)) + 1)
    (v₀ + 1 + (v₀ + 1) / v₀ + 2)))
  let K : ℤ := N
  have hK1 : 1 ≤ K := by
    change 1 ≤ (N : ℤ)
    have h2 : (2 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
    exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have hstep : ∀ k : ℤ, K ≤ k →
      Real.pi / 4 ≤ (lambdaPlus v₀ R 1 (k + 1)).im - (lambdaPlus v₀ R 1 k).im ∧
      Real.pi * v₀ / 4 ≤ (lambdaMinus v₀ R 1 k).im - (lambdaMinus v₀ R 1 (k + 1)).im := by
    intro k hk
    have hkr : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (2 : ℝ) ≤ (k : ℝ) := le_trans (le_max_left _ _) (hN.trans hkr)
    have hk_thr : 4 * R / (Real.pi * (v₀ + 1)) ≤ |(k : ℝ)| := by
      rw [abs_of_pos (by linarith)]
      have h1 : 4 * R / (Real.pi * (v₀ + 1)) + 1 ≤ (k : ℝ) :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (hN.trans hkr))
      linarith
    have hk1_thr : 4 * R / (Real.pi * (v₀ + 1)) ≤ |((k + 1 : ℤ) : ℝ)| := by
      rw [Int.cast_add, Int.cast_one, abs_of_pos (by linarith)]
      rw [abs_of_pos (by linarith)] at hk_thr
      linarith
    have hrad_ge : ∀ x : ℝ, 4 * R / (Real.pi * (v₀ + 1)) ≤ x →
        0 ≤ a ^ 2 * x ^ 2 - 4 * R ^ 2 := fun x hx ↦ by
      have h1 : 2 * R ≤ a * x := by
        dsimp only [a]
        have := (div_le_iff₀' (mul_pos Real.pi_pos (by linarith))).mp hx
        linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show (2 * R) ^ 2 = 4 * R ^ 2 by ring, show (a * x) ^ 2 = a ^ 2 * x ^ 2 by ring]
    set s0 := Real.sqrt (a ^ 2 * (k : ℝ) ^ 2 - 4 * R ^ 2)
    set s1 := Real.sqrt (a ^ 2 * ((k : ℝ) + 1) ^ 2 - 4 * R ^ 2)
    have hs0_le : s0 ≤ a * (k : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith [sq_nonneg R]⟩
    have hs1_le : s1 ≤ a * ((k : ℝ) + 1) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith [sq_nonneg R]⟩
    have hdiff_sq : s1 ^ 2 - s0 ^ 2 = a ^ 2 * (2 * (k : ℝ) + 1) := by
      have h0 : s0 ^ 2 = a ^ 2 * (k : ℝ) ^ 2 - 4 * R ^ 2 :=
        Real.sq_sqrt (hrad_ge (k : ℝ) (by rwa [abs_of_pos (by linarith)] at hk_thr))
      have h1 : s1 ^ 2 = a ^ 2 * ((k : ℝ) + 1) ^ 2 - 4 * R ^ 2 :=
        Real.sq_sqrt (hrad_ge ((k : ℝ) + 1) (by
          rw [Int.cast_add, Int.cast_one, abs_of_pos (by linarith)] at hk1_thr; exact hk1_thr))
      rw [h0, h1]; ring
    have hs_diff_ge : a - a / (2 * ((k : ℝ) + 1)) ≤ s1 - s0 := by
      have hsum_le : s1 + s0 ≤ 2 * a * ((k : ℝ) + 1) := by linarith
      have hprod : (s1 - s0) * (s1 + s0) = a ^ 2 * (2 * (k : ℝ) + 1) := by
        linear_combination hdiff_sq
      have hs1_ge_s0 : 0 ≤ s1 - s0 := by
        dsimp only [s0, s1]; apply sub_nonneg.mpr; apply Real.sqrt_le_sqrt; nlinarith
      have hmul : a ^ 2 * (2 * (k : ℝ) + 1) ≤ (s1 - s0) * (2 * a * ((k : ℝ) + 1)) := by
        rw [← hprod]; exact mul_le_mul_of_nonneg_left hsum_le hs1_ge_s0
      have hdiv : a * (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≤ s1 - s0 := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * ((k : ℝ) + 1))]; nlinarith
      refine hdiv.trans' (le_of_eq ?_)
      field_simp [(by linarith : (k : ℝ) + 1 ≠ 0)]; ring
    have hp0 := lambdaPlus_P_eq_one_im hv₀ hR hk_thr
    have hp1 := lambdaPlus_P_eq_one_im hv₀ hR hk1_thr
    have hm0 := lambdaMinus_P_eq_one_im hv₀ hR hk_thr
    have hm1 := lambdaMinus_P_eq_one_im hv₀ hR hk1_thr
    rw [Int.cast_add, Int.cast_one] at hp1 hm1
    have hrew0 : Real.sqrt (Real.pi ^ 2 * (k : ℝ) ^ 2 * (v₀ + 1) ^ 2 / 4 - 4 * R ^ 2) = s0 := by
      dsimp only [s0, a]; congr 1; ring
    have hrew1 : Real.sqrt (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 * (v₀ + 1) ^ 2 / 4 - 4 * R ^ 2) =
        s1 := by
      dsimp only [s1, a]; congr 1; ring
    rw [hrew0] at hp0 hm0
    rw [hrew1] at hp1 hm1
    have hv_bound : v₀ + 1 + (v₀ + 1) / v₀ + 2 ≤ (k : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hN.trans hkr))
    have hv_pos_div : 0 < (v₀ + 1) / v₀ := by positivity
    have hk1_ge_v : v₀ + 1 ≤ (k : ℝ) + 1 := by linarith
    have hk1_ge_vdiv : (v₀ + 1) / v₀ ≤ (k : ℝ) + 1 := by linarith
    have ha_rem1 : a / (4 * ((k : ℝ) + 1)) ≤ Real.pi / 4 := by
      dsimp only [a]
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have ha_rem2 : a / (4 * ((k : ℝ) + 1)) ≤ Real.pi * v₀ / 4 := by
      dsimp only [a]
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left hk1_ge_vdiv hv₀.le
      rw [mul_div_cancel₀ _ hv₀.ne'] at hm
      nlinarith [Real.pi_pos]
    have ha_def : a = Real.pi * (v₀ + 1) / 2 := rfl
    have hrem_eq : (a / (2 * ((k : ℝ) + 1))) / 2 = a / (4 * ((k : ℝ) + 1)) := by
      field_simp [(by linarith : (k : ℝ) + 1 ≠ 0)]; ring
    refine ⟨?_, ?_⟩
    · rw [hp1, hp0]; linarith
    · rw [hm0, hm1]; linarith
  have hp := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ (lambdaPlus v₀ R 1 k).im) (K := K) (by positivity : 0 < Real.pi / 4)
    (fun k hk ↦ (hstep k hk).1)
  have hm := strictMonoOn_Ici_and_tendsto_of_step_ge
    (g := fun k : ℤ ↦ -(lambdaMinus v₀ R 1 k).im) (K := K) (by positivity : 0 < Real.pi * v₀ / 4)
    (fun k hk ↦ by linarith [(hstep k hk).2])
  refine ⟨hp.2, ?_, K, hK1, hp.1, ?_⟩
  · have h1 := Filter.tendsto_neg_atTop_atBot.comp hm.2
    simpa [Function.comp_def] using h1
  · intro k₁ hk₁ k₂ hk₂ hlt
    have h := hm.1 hk₁ hk₂ hlt
    dsimp only at h; linarith

/-- Exact criterion for an equal-velocity mode `k ≠ 0` (`v₀ ≠ 1`) to admit a purely real
eigenvalue (`Im(λ_k^+) = 0` or `Im(λ_k^-) = 0`):
`k² = 4 R² (P² v₀² - (P⁴ + 1) v₀ + P²) / (π² (v₀ - 1)² v₀)` (without the extra factor `2` inside
the square root printed in `\eqref{eq:k}`). -/
theorem im_lambda_eq_zero_iff {v₀ : ℝ} (hv₀ : 0 < v₀) (hv1 : v₀ ≠ 1) (R P : ℝ)
    {k : ℤ} (hk : k ≠ 0) :
    ((lambdaPlus v₀ R P k).im = 0 ∨ (lambdaMinus v₀ R P k).im = 0) ↔
      (k : ℝ) ^ 2 =
        4 * R ^ 2 * (P ^ 2 * v₀ ^ 2 - (P ^ 4 + 1) * v₀ + P ^ 2) /
          (Real.pi ^ 2 * (v₀ - 1) ^ 2 * v₀) := by
  have hsq := Complex.sq_sqrt ((equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I)
  have hfact : ∀ z : ℂ,
      z ^ 2 + ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) * z +
        ((Real.pi * (k : ℝ) * R * (v₀ - P ^ 2) / 2 : ℝ) : ℂ) * I +
        ((v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 : ℝ) : ℂ) =
      (z - lambdaPlus v₀ R P k) * (z - lambdaMinus v₀ R P k) := fun z ↦ by
    have hdisc : ((R * (1 + P ^ 2) : ℝ) +
        ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) ^ 2 -
        4 * (((Real.pi * (k : ℝ) * R * (v₀ - P ^ 2) / 2 : ℝ) : ℂ) * I +
          ((v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 : ℝ) : ℂ)) =
      (equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I := by
      rw [equalVelDiscX_def, equalVelDiscY_def]; push_cast; ring_nf; rw [I_sq]; ring
    rw [lambdaPlus_def, lambdaMinus_def]
    linear_combination (1 / 4 : ℂ) * hsq - (1 / 4 : ℂ) * hdisc
  have hreal_root : ((lambdaPlus v₀ R P k).im = 0 ∨ (lambdaMinus v₀ R P k).im = 0) ↔
      ∃ r : ℝ, r ^ 2 + R * (1 + P ^ 2) * r + v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 = 0 ∧
        Real.pi * (k : ℝ) / 2 * ((v₀ - 1) * r + R * (v₀ - P ^ 2)) = 0 := by
    constructor
    · intro him
      have hex : ∃ r : ℝ, (r : ℂ) = lambdaPlus v₀ R P k ∨ (r : ℂ) = lambdaMinus v₀ R P k := by
        rcases him with hp | hm
        · exact ⟨(lambdaPlus v₀ R P k).re, Or.inl (Complex.ext rfl hp.symm)⟩
        · exact ⟨(lambdaMinus v₀ R P k).re, Or.inr (Complex.ext rfl hm.symm)⟩
      obtain ⟨r, hr⟩ := hex
      have h0 : ((r : ℂ) - lambdaPlus v₀ R P k) * ((r : ℂ) - lambdaMinus v₀ R P k) = 0 := by
        rcases hr with h | h <;> simp [h]
      rw [← hfact (r : ℂ)] at h0
      have hre := congrArg Complex.re h0
      have him0 := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, ← Complex.ofReal_pow,
        Complex.zero_re, Complex.zero_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
        at hre him0
      exact ⟨r, by linarith, by linarith⟩
    · rintro ⟨r, hre, him0⟩
      have h0 : (r : ℂ) ^ 2 +
          ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) * (r : ℂ) +
          ((Real.pi * (k : ℝ) * R * (v₀ - P ^ 2) / 2 : ℝ) : ℂ) * I +
          ((v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 : ℝ) : ℂ) = 0 := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, ← Complex.ofReal_pow, Complex.zero_re]
          linarith
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, ← Complex.ofReal_pow, Complex.zero_im]
          linarith
      rw [hfact (r : ℂ), mul_eq_zero, sub_eq_zero, sub_eq_zero] at h0
      rcases h0 with hp | hm
      · left; rw [← hp]; simp
      · right; rw [← hm]; simp
  rw [hreal_root]
  have hpk : Real.pi * (k : ℝ) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)) two_ne_zero
  have hv1' : v₀ - 1 ≠ 0 := sub_ne_zero.mpr hv1
  constructor
  · rintro ⟨r, hre, him0⟩
    have hr_lin : (v₀ - 1) * r + R * (v₀ - P ^ 2) = 0 := (mul_eq_zero.mp him0).resolve_left hpk
    have hr_eq : r = -R * (v₀ - P ^ 2) / (v₀ - 1) := by
      rw [eq_div_iff hv1']; linear_combination hr_lin
    rw [hr_eq] at hre
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero)
      (pow_ne_zero 2 hv1')) hv₀.ne')]
    have hre' : (-R * (v₀ - P ^ 2)) ^ 2 + R * (1 + P ^ 2) * (-R * (v₀ - P ^ 2)) * (v₀ - 1) +
        v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 * (v₀ - 1) ^ 2 = 0 := by
      field_simp [hv1'] at hre
      linear_combination (1 / 4 : ℝ) * hre
    linear_combination 4 * hre'
  · intro hk2
    refine ⟨-R * (v₀ - P ^ 2) / (v₀ - 1), ?_, ?_⟩
    · rw [hk2]
      field_simp [Real.pi_ne_zero, hv1', hv₀.ne']
      ring
    · rw [mul_div_cancel₀ _ hv1']; ring

/-- Refutation of the printed real-eigenvalue index formula `\eqref{eq:k}` (line 1279): at
`v₀ = 9`, `P = 2`, `k = 1`, and `R = 4 π / √(175 / 9)`, the mode `k = 1` has `Im(λ_1^+) = 0 ∨
Im(λ_1^-) = 0`, whereas the printed right-hand side with the extra factor `2` inside the square
root evaluates to `±√2 ≠ 1`. -/
theorem exists_printed_prop64_threshold_ne :
    ∃ (v₀ R P : ℝ) (k : ℤ), 0 < v₀ ∧ v₀ ≠ 1 ∧ 0 < R ∧ 0 < P ∧ k ≠ 0 ∧
      ((lambdaPlus v₀ R P k).im = 0 ∨ (lambdaMinus v₀ R P k).im = 0) ∧
      (k : ℝ) ≠ 2 * R / (Real.pi * (v₀ - 1)) *
        Real.sqrt (2 * (P ^ 2 * v₀ ^ 2 - (P ^ 4 + 1) * v₀ + P ^ 2) / v₀) ∧
      (k : ℝ) ≠ -(2 * R / (Real.pi * (v₀ - 1)) *
        Real.sqrt (2 * (P ^ 2 * v₀ ^ 2 - (P ^ 4 + 1) * v₀ + P ^ 2) / v₀)) := by
  let s : ℝ := Real.sqrt (175 / 9)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 175 / 9 := Real.sq_sqrt (by norm_num)
  let R : ℝ := 4 * Real.pi / s
  have hR_pos : 0 < R := div_pos (by positivity) hs_pos
  refine ⟨9, R, 2, 1, by norm_num, by norm_num, hR_pos, by norm_num, one_ne_zero, ?_, ?_, ?_⟩
  · rw [im_lambda_eq_zero_iff (by norm_num) (by norm_num) R 2 one_ne_zero]
    dsimp only [R]
    rw [Int.cast_one, one_pow, div_pow, hs_sq]
    field_simp [Real.pi_ne_zero]
    ring
  · have hrhs : 2 * R / (Real.pi * (9 - 1)) *
        Real.sqrt (2 * ((2 : ℝ) ^ 2 * 9 ^ 2 - ((2 : ℝ) ^ 4 + 1) * 9 + 2 ^ 2) / 9) =
        Real.sqrt 2 := by
      have harg : 2 * ((2 : ℝ) ^ 2 * 9 ^ 2 - ((2 : ℝ) ^ 4 + 1) * 9 + 2 ^ 2) / 9 =
          2 * (175 / 9) := by norm_num
      rw [harg, Real.sqrt_mul zero_le_two]
      change 2 * (4 * Real.pi / s) / (Real.pi * (9 - 1)) * (Real.sqrt 2 * s) = Real.sqrt 2
      field_simp [Real.pi_ne_zero, hs_pos.ne']
      ring
    rw [Int.cast_one, hrhs]
    intro h1
    have h2 : (1 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt zero_le_two] at h2
    norm_num at h2
  · have hrhs : 2 * R / (Real.pi * (9 - 1)) *
        Real.sqrt (2 * ((2 : ℝ) ^ 2 * 9 ^ 2 - ((2 : ℝ) ^ 4 + 1) * 9 + 2 ^ 2) / 9) =
        Real.sqrt 2 := by
      have harg : 2 * ((2 : ℝ) ^ 2 * 9 ^ 2 - ((2 : ℝ) ^ 4 + 1) * 9 + 2 ^ 2) / 9 =
          2 * (175 / 9) := by norm_num
      rw [harg, Real.sqrt_mul zero_le_two]
      change 2 * (4 * Real.pi / s) / (Real.pi * (9 - 1)) * (Real.sqrt 2 * s) = Real.sqrt 2
      field_simp [Real.pi_ne_zero, hs_pos.ne']
      ring
    rw [Int.cast_one, hrhs]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    linarith

/-- Non-monotonicity of `Im(λ_k^+)` for small `|k|` despite eventual monotonicity at infinity
(Remark on line 1209): at `(v₀, R, P) = (8, 4, 2)`, `Im(λ_1^+) < Im(λ_0^+) = 0 < Im(λ_2^+)` while
`Im(λ_k^+) → +∞` monotonically for large `k`. -/
theorem exists_im_lambdaPlus_nonmonotone_small_k :
    ∃ v₀ R P : ℝ, 0 < v₀ ∧ 0 < R ∧ 1 < P ∧
      (lambdaPlus v₀ R P 1).im < (lambdaPlus v₀ R P 0).im ∧
      (lambdaPlus v₀ R P 0).im < (lambdaPlus v₀ R P 2).im ∧
      Tendsto (fun k : ℤ ↦ (lambdaPlus v₀ R P k).im) atTop atTop := by
  refine ⟨8, 4, 2, by norm_num, by norm_num, by norm_num, ?_, ?_,
    (im_lambda_tendsto_and_mono_of_gt_one (by norm_num) (by norm_num) (by norm_num)).1⟩
  · rw [lambdaPlus_zero (by norm_num : (0 : ℝ) ≤ 4), Complex.zero_im, lambdaPlus_im,
      equalVelDiscV_def]
    have hY1 : 0 < equalVelDiscY 8 4 2 1 := by
      rw [equalVelDiscY_def]; positivity
    simp only [hY1.le, ↓reduceIte, one_mul, Int.cast_one, mul_one]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    set X1 := equalVelDiscX 8 4 2 1
    set Y1 := equalVelDiscY 8 4 2 1
    have hX1 : X1 = 400 - 81 / 4 * Real.pi ^ 2 := by dsimp only [X1]; rw [equalVelDiscX_def]; ring
    have hY1_eq : Y1 = 108 * Real.pi := by dsimp only [Y1]; rw [equalVelDiscY_def]; ring
    have hsum_pos : 0 < X1 + 49 / 2 * Real.pi ^ 2 := by rw [hX1]; nlinarith
    have hrad_lt : Real.sqrt (X1 ^ 2 + Y1 ^ 2) < X1 + 49 / 2 * Real.pi ^ 2 := by
      rw [Real.sqrt_lt' hsum_pos]
      have hid : (X1 + 49 / 2 * Real.pi ^ 2) ^ 2 - (X1 ^ 2 + Y1 ^ 2) =
          Real.pi ^ 2 * (7936 - 392 * Real.pi ^ 2) := by rw [hX1, hY1_eq]; ring
      have h7936 : 0 < 7936 - 392 * Real.pi ^ 2 := by nlinarith
      nlinarith [mul_pos (pow_pos hpi0 2) h7936]
    have hv_lt : Real.sqrt ((Real.sqrt (X1 ^ 2 + Y1 ^ 2) - X1) / 2) < 7 * Real.pi / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      linarith [show (7 * Real.pi / 2) ^ 2 = 49 / 4 * Real.pi ^ 2 by ring]
    linarith
  · rw [lambdaPlus_zero (by norm_num : (0 : ℝ) ≤ 4), Complex.zero_im, lambdaPlus_im,
      equalVelDiscV_def]
    have hY2 : 0 < equalVelDiscY 8 4 2 2 := by
      rw [equalVelDiscY_def]; positivity
    simp only [hY2.le, ↓reduceIte, one_mul, Int.cast_ofNat]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hpi0 : 0 < Real.pi := Real.pi_pos
    set X2 := equalVelDiscX 8 4 2 2
    set Y2 := equalVelDiscY 8 4 2 2
    have hX2 : X2 = 400 - 81 * Real.pi ^ 2 := by dsimp only [X2]; rw [equalVelDiscX_def]; ring
    have hY2_eq : Y2 = 216 * Real.pi := by dsimp only [Y2]; rw [equalVelDiscY_def]; ring
    have hrad_gt : X2 + 98 * Real.pi ^ 2 < Real.sqrt (X2 ^ 2 + Y2 ^ 2) := by
      rw [Real.lt_sqrt (by rw [hX2]; nlinarith)]
      have hid : (X2 ^ 2 + Y2 ^ 2) - (X2 + 98 * Real.pi ^ 2) ^ 2 =
          Real.pi ^ 2 * (6272 * Real.pi ^ 2 - 31744) := by rw [hX2, hY2_eq]; ring
      have h6272 : 0 < 6272 * Real.pi ^ 2 - 31744 := by nlinarith
      nlinarith [mul_pos (pow_pos hpi0 2) h6272]
    have hv_gt : 7 * Real.pi < Real.sqrt ((Real.sqrt (X2 ^ 2 + Y2 ^ 2) - X2) / 2) := by
      rw [Real.lt_sqrt (by positivity)]
      linarith [show (7 * Real.pi) ^ 2 = 49 * Real.pi ^ 2 by ring]
    linarith

end Papers.arxiv_2605_15973
