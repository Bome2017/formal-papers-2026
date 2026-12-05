module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Gargyants, Anna Konovalova, Olga
   Rozanova, "Internal free boundary problem for cold plasma equations", arXiv:2602.03463 (v1),
   https://arxiv.org/abs/2602.03463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03463.ColdPlasmaCharacteristics
public import Papers.arxiv_2602_03463.SingularShockRH

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Singular Shock Profiles and `\eqref{K200}` Scaling Counterexamples

This module constructs explicit non-degenerate singular shock solutions for Section 3.1 of Lidia
Gargyants, Anna Konovalova, and Olga Rozanova, *Internal free boundary problem for cold plasma
equations* (`arXiv:2602.03463v1`), under standard Lean axioms, and proves that both profiles
satisfy the consistent weak formulation `IsGeneralizedSingularSol` while refuting the printed
unscaled electric-energy weak identity `IsPrintedEnergyWeakForm` (`\eqref{K200}`).

## Main declarations

* `Papers.arxiv_2602_03463.entropyAdmissibleShockProfile`,
  `Papers.arxiv_2602_03463.entropyAdmissibleShockProfile_isClassical`,
  `Papers.arxiv_2602_03463.entropyAdmissibleShockProfile_isPiecewiseC1Sides`,
  `Papers.arxiv_2602_03463.entropyAdmissibleShockProfile_isGeneralizedSingularSol`,
  `Papers.arxiv_2602_03463.entropyAdmissibleShockProfile_not_printedEnergyWeakForm`: strictly
  entropy-admissible constant-speed singular shock profile (`Φ(t) = t`, `e(t) = 1/3 + 3 t > 0`,
  `e₀ = 1/3 > 0`) for `\eqref{K4}` refuting `\eqref{K200}` at the shock interface.
* `Papers.arxiv_2602_03463.coldPlasmaHarmonicShockProfile`,
  `Papers.arxiv_2602_03463.coldPlasmaHarmonicShockProfile_isFullColdPlasmaSol`,
  `Papers.arxiv_2602_03463.coldPlasmaHarmonicShockProfile_isClassical`,
  `Papers.arxiv_2602_03463.coldPlasmaHarmonicShockProfile_isPiecewiseC1Sides`,
  `Papers.arxiv_2602_03463.coldPlasmaHarmonicShockProfile_isGeneralizedSingularSol`,
  `Papers.arxiv_2602_03463.coldPlasmaHarmonicShockProfile_not_printedEnergyWeakForm`,
  `Papers.arxiv_2602_03463.exists_fullColdPlasma_generalizedSol_not_printedEnergyWeakForm`:
  exact closed-form Riemann singular shock solution (`n_- = 1`, `n_+ = 5/8`,
  `Φ(t) = (2/3) sin t`, `e(t) = (3/4) sin t`) whose left and right regular states solve the full
  three-equation cold plasma system `IsClassicalColdPlasmaSol` via `charVelocity` and `charField`
  with initial data `riemannStep`, satisfying `IsGeneralizedSingularSol` globally while violating
  `IsPrintedEnergyWeakForm`.

## Source correspondence

* `Riemann_Lida31_12.tex` (`arXiv:2602.03463v1`):
  * Section 3.1, `\eqref{K4}`, `\eqref{K19}`–`\eqref{K21}`, Definition 3.1 (`\eqref{K190}`,
    `\eqref{K200}`), Theorem 1 (`\eqref{RH1}`, `\eqref{RH2}`):
    `entropyAdmissibleShockProfile`, `entropyAdmissibleShockProfile_isPiecewiseC1Sides`,
    `coldPlasmaHarmonicShockProfile`, `coldPlasmaHarmonicShockProfile_isPiecewiseC1Sides`,
    `exists_fullColdPlasma_generalizedSol_not_printedEnergyWeakForm`.

## Formalization Notes

* In Definition 3.1 (`\eqref{K200}`, lines 294–295 of `arXiv:2602.03463v1`), the weak total-energy
  identity prints `\hat{\rho} V^2 / 2 + E^2` and `\hat{\rho}^0 (V^0)^2 / 2 + (E^0)^2` without the
  factor `1 / 2` on `E^2`, whereas both `\eqref{K4}` (line 265) and Theorem 1 `\eqref{RH2}` (line
  319) carry `(\hat{\rho} V^2 + E^2) / 2`. Both `entropyAdmissibleShockProfile` (constant states
  with positive initial delta mass `e₀ = 1/3 > 0`) and `coldPlasmaHarmonicShockProfile` (an exact
  full cold-plasma Riemann shock with curved harmonic interface `Φ(t) = (2/3) sin t`) satisfy
  `IsGeneralizedSingularSol` and refute `IsPrintedEnergyWeakForm`.
-/

@[expose] public section

namespace Papers.arxiv_2602_03463

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions

/-! ### Private Integration and Cutoff Helpers -/

private lemma riemannStep_eq_ite (fₗ fᵣ x : ℝ) :
    riemannStep fₗ fᵣ x = if x < 0 then fₗ else fᵣ := by
  by_cases hx : x < 0
  · simp [hx]
  · simp [hx, not_lt.mp hx]

private lemma integral_Iio_eq_intervalIntegral {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : ∀ x ≤ a, g x = 0) :
    ∫ x in Set.Iio b, g x = ∫ x in a..b, g x := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic,
    intervalIntegral.integral_of_le hab,
    ← Set.inter_eq_right.mpr Set.Ioc_subset_Iic_self,
    ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
  by_cases hxa : a < x
  · simp [Set.mem_Ioc.mpr ⟨hxa, hx⟩]
  · simp [Set.mem_Ioc, hxa, hg x (not_lt.mp hxa)]

private lemma integral_Ioi_eq_intervalIntegral {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : ∀ x ≥ b, g x = 0) :
    ∫ x in Set.Ioi a, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab,
    ← Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  by_cases hxb : x ≤ b
  · simp [Set.mem_Ioc.mpr ⟨hx, hxb⟩]
  · simp [Set.mem_Ioc, hxb, hg x (not_le.mp hxb).le]

private lemma hasDerivAt_partial_time {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t x : ℝ) :
    HasDerivAt (fun s ↦ φ (s, x)) (fderiv ℝ φ (t, x) (1, 0)) t := by
  have hL : HasFDerivAt φ (fderiv ℝ φ (t, x)) (t, x) :=
    (hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  simpa [Function.comp_def] using
    hL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_partial_space {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t x : ℝ) :
    HasDerivAt (fun y ↦ φ (t, y)) (fderiv ℝ φ (t, x) (0, 1)) x := by
  have hL : HasFDerivAt φ (fderiv ℝ φ (t, x)) (t, x) :=
    (hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  simpa [Function.comp_def] using
    hL.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private lemma continuous_partial_time {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact h1.congr fun p ↦ (hasDerivAt_partial_time hφ p.1 p.2).deriv.symm

private lemma continuous_partial_space {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact h1.congr fun p ↦ (hasDerivAt_partial_space hφ p.1 p.2).deriv.symm

/-- General weak-form verification for any conservation law with constant side densities `uₘ, uₚ`,
spatially homogeneous fluxes `fₘ(t), fₚ(t)`, `C^1` free boundary `Φ(t)` (`Φ(0) = 0`), and `C^1`
singular amplitude `a(t)` satisfying `a'(t) = -(fₚ(t) - fₘ(t)) + (uₚ - uₘ) Φ'(t)`. -/
private lemma constDensity_movingInterface_weakForm
    {uₘ uₚ : ℝ} {fₘ fₚ Φ a : ℝ → ℝ}
    (hΦ0 : Φ 0 = 0) (hΦ : ContDiff ℝ 1 Φ) (ha : ContDiff ℝ 1 a)
    (hfₘ : Continuous fₘ) (hfₚ : Continuous fₚ)
    (hRH : ∀ t : ℝ, HasDerivAt a (-(fₚ t - fₘ t) + (uₚ - uₘ) * deriv Φ t) t)
    {φ : ℝ × ℝ → ℝ} (hφc : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    (∫ t in Set.Ioi (0 : ℝ),
        (∫ x in Set.Iio (Φ t),
          (uₘ * deriv (fun s ↦ φ (s, x)) t + fₘ t * deriv (fun y ↦ φ (t, y)) x)) +
        (∫ x in Set.Ioi (Φ t),
          (uₚ * deriv (fun s ↦ φ (s, x)) t + fₚ t * deriv (fun y ↦ φ (t, y)) x))) +
      (∫ t in Set.Ioi (0 : ℝ), a t * tangentialDeriv Φ φ t) +
      (∫ x : ℝ, riemannStep uₘ uₚ x * φ (0, x)) +
      a 0 * φ (0, 0) = 0 := by
  have hφ : ContDiff ℝ 1 φ ∧ HasCompactSupport φ := ⟨hφc, hφs⟩
  obtain ⟨B, hB⟩ := Metric.isBounded_iff_subset_ball (0 : ℝ × ℝ) |>.mp hφ.2.isBounded
  set R : ℝ := max B 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := -1) (b := R + 2)).bddAbove_image
    (continuous_abs.comp hΦ.continuous).continuousOn
  set M : ℝ := max R K₀ + 1
  have hRM : R + 1 ≤ M := by linarith [le_max_left R K₀]
  have hM_pos : 0 < M := by linarith
  have hΦ_abs : ∀ t ∈ Icc (-1 : ℝ) (R + 2), |Φ t| ≤ M := by
    intro t ht
    have hle : |Φ t| ≤ K₀ := hK₀ ⟨t, ht, rfl⟩
    linarith [le_max_right R K₀]
  have hΦ_mem : ∀ t ∈ Icc (-1 : ℝ) (R + 2), Φ t ∈ Icc (-M) M := fun t ht ↦
    ⟨by linarith [(abs_le.mp (hΦ_abs t ht)).1], by linarith [(abs_le.mp (hΦ_abs t ht)).2]⟩
  have hsupp : ∀ p : ℝ × ℝ, R ≤ ‖p‖ → φ p = 0 := by
    intro p hp
    by_contra hne
    have hmem : p ∈ Metric.ball (0 : ℝ × ℝ) B := hB (subset_tsupport φ hne)
    rw [Metric.mem_ball, dist_zero_right] at hmem
    linarith [le_max_left B 1]
  have hφ_zero_t : ∀ t x : ℝ, R ≤ |t| → φ (t, x) = 0 := fun t x ht ↦
    hsupp (t, x) (le_trans ht (by simp [Prod.norm_def, Real.norm_eq_abs]))
  have hφ_zero_x : ∀ t x : ℝ, R ≤ |x| → φ (t, x) = 0 := fun t x hx ↦
    hsupp (t, x) (le_trans hx (by simp [Prod.norm_def, Real.norm_eq_abs]))
  have hdφ_t_zero_t : ∀ t x : ℝ, R + 1 ≤ |t| → deriv (fun s ↦ φ (s, x)) t = 0 := by
    intro t x ht
    have hev : (fun s ↦ φ (s, x)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds t (half_pos zero_lt_one)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
      apply hφ_zero_t s x
      rcases le_total 0 t with hnonneg | hneg
      · rw [abs_of_nonneg hnonneg] at ht; exact le_trans (by linarith) (le_abs_self s)
      · rw [abs_of_nonpos hneg] at ht; exact le_trans (by linarith) (neg_le_abs s)
    simpa using hev.deriv_eq
  have hdφ_t_zero_x : ∀ t x : ℝ, R + 1 ≤ |x| → deriv (fun s ↦ φ (s, x)) t = 0 := by
    intro t x hx
    have hev : (fun s ↦ φ (s, x)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.of_forall fun s ↦ hφ_zero_x s x (by linarith)
    simpa using hev.deriv_eq
  have hdφ_x_zero_x : ∀ t x : ℝ, R + 1 ≤ |x| → deriv (fun y ↦ φ (t, y)) x = 0 := by
    intro t x hx
    have hev : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x (half_pos zero_lt_one)] with y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hy
      apply hφ_zero_x t y
      rcases le_total 0 x with hnonneg | hneg
      · rw [abs_of_nonneg hnonneg] at hx; exact le_trans (by linarith) (le_abs_self y)
      · rw [abs_of_nonpos hneg] at hx; exact le_trans (by linarith) (neg_le_abs y)
    simpa using hev.deriv_eq
  have hΦ_diff : ∀ t : ℝ, DifferentiableAt ℝ Φ t :=
    fun t ↦ (hΦ.differentiable one_ne_zero).differentiableAt
  have htan_eq : tangentialDeriv Φ φ =
      fun t ↦ deriv (fun s ↦ φ (s, Φ t)) t + deriv Φ t * deriv (fun y ↦ φ (t, y)) (Φ t) := by
    ext t; exact tangentialDeriv_eq hφ.1 (hΦ_diff t)
  have htan_zero : ∀ t : ℝ, R + 1 ≤ |t| → tangentialDeriv Φ φ t = 0 := by
    intro t ht
    rw [htan_eq]
    have hdx0 : deriv (fun y ↦ φ (t, y)) (Φ t) = 0 := by
      have hev : (fun y ↦ φ (t, y)) =ᶠ[𝓝 (Φ t)] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.of_forall fun y ↦ hφ_zero_t t y (by linarith)
      simpa using hev.deriv_eq
    simp [hdφ_t_zero_t t (Φ t) ht, hdx0]
  have hpart_t : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) :=
    continuous_partial_time hφ.1
  have hpart_x : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) :=
    continuous_partial_space hφ.1
  have htan_cont : Continuous (tangentialDeriv Φ φ) := by
    rw [htan_eq]
    exact (hpart_t.comp (continuous_id.prodMk hΦ.continuous)).add
      ((hΦ.continuous_deriv le_rfl).mul (hpart_x.comp (continuous_id.prodMk hΦ.continuous)))
  have hpart_t_deriv : ∀ t x : ℝ,
      HasDerivAt (fun s ↦ φ (s, x)) (deriv (fun τ ↦ φ (τ, x)) t) t := fun t x ↦ by
    have hd := hasDerivAt_partial_time hφ.1 t x
    simpa [hd.deriv] using hd
  have hpart_x_deriv : ∀ t x : ℝ,
      HasDerivAt (fun y ↦ φ (t, y)) (deriv (fun z ↦ φ (t, z)) x) x := fun t x ↦ by
    have hd := hasDerivAt_partial_space hφ.1 t x
    simpa [hd.deriv] using hd
  have hftc_left : ∀ t : ℝ,
      (∫ x in (-M)..(Φ t), fₘ t * deriv (fun y ↦ φ (t, y)) x) = fₘ t * φ (t, Φ t) := by
    intro t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -M) (b := Φ t)
      (f := fun x ↦ fₘ t * φ (t, x)) (f' := fun x ↦ fₘ t * deriv (fun y ↦ φ (t, y)) x)
      (fun x _ ↦ (hpart_x_deriv t x).const_mul (fₘ t))
      ((continuous_const.mul (hpart_x.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable (-M) (Φ t))
    have hlo : φ (t, -M) = 0 :=
      hφ_zero_x t (-M) (by rw [abs_neg, abs_of_pos hM_pos]; linarith)
    rw [h, hlo]; ring
  have hftc_right : ∀ t : ℝ,
      (∫ x in (Φ t)..M, fₚ t * deriv (fun y ↦ φ (t, y)) x) = -(fₚ t * φ (t, Φ t)) := by
    intro t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := Φ t) (b := M)
      (f := fun x ↦ fₚ t * φ (t, x)) (f' := fun x ↦ fₚ t * deriv (fun y ↦ φ (t, y)) x)
      (fun x _ ↦ (hpart_x_deriv t x).const_mul (fₚ t))
      ((continuous_const.mul (hpart_x.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable (Φ t) M)
    have hhi : φ (t, M) = 0 :=
      hφ_zero_x t M (by rw [abs_of_pos hM_pos]; linarith)
    rw [h, hhi]; ring
  set F : ℝ → ℝ := fun t ↦
    (∫ x in (-M)..(Φ t), uₘ * φ (t, x)) + (∫ x in (Φ t)..M, uₚ * φ (t, x)) +
      a t * φ (t, Φ t)
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) (R + 1),
      HasDerivAt F
        ((∫ x in (-M)..(Φ t),
            (uₘ * deriv (fun s ↦ φ (s, x)) t + fₘ t * deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in (Φ t)..M,
            (uₚ * deriv (fun s ↦ φ (s, x)) t + fₚ t * deriv (fun y ↦ φ (t, y)) x)) +
          a t * tangentialDeriv Φ φ t) t := by
    intro t ht
    have hΦ_nhds : ∀ᶠ τ in 𝓝 t, Φ τ ∈ Icc (-M - 1) (M + 1) := by
      filter_upwards [Icc_mem_nhds (by linarith [ht.1] : -1 < t)
        (by linarith [ht.2] : t < R + 2)] with τ hτ
      have hb := hΦ_mem τ hτ
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hleib1 := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn zero_lt_one
      (F := fun x s ↦ uₘ * φ (s, x)) (Ft := fun x s ↦ uₘ * deriv (fun τ ↦ φ (τ, x)) s)
      (A := -M - 1) (B := M + 1) (a := -M) (s := Φ) (s' := deriv Φ t)
      (continuous_const.mul (hφ.1.continuous.comp
        (continuous_snd.prodMk continuous_fst))).continuousOn
      (continuous_const.mul (hpart_t.comp
        (continuous_snd.prodMk continuous_fst))).continuousOn
      (fun x _ τ _ ↦ (hpart_t_deriv τ x).const_mul uₘ)
      ⟨by linarith, by linarith⟩ hΦ_nhds (hΦ_diff t).hasDerivAt
    have hleib2 := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn zero_lt_one
      (F := fun x s ↦ uₚ * φ (s, x)) (Ft := fun x s ↦ uₚ * deriv (fun τ ↦ φ (τ, x)) s)
      (A := -M - 1) (B := M + 1) (b := M) (r := Φ) (r' := deriv Φ t)
      (continuous_const.mul (hφ.1.continuous.comp
        (continuous_snd.prodMk continuous_fst))).continuousOn
      (continuous_const.mul (hpart_t.comp
        (continuous_snd.prodMk continuous_fst))).continuousOn
      (fun x _ τ _ ↦ (hpart_t_deriv τ x).const_mul uₚ)
      ⟨by linarith, by linarith⟩ hΦ_nhds (hΦ_diff t).hasDerivAt
    have hcurve_diff : DifferentiableAt ℝ (fun s ↦ φ (s, Φ s)) t :=
      ((hφ.1.differentiable one_ne_zero).differentiableAt).comp t
        (differentiableAt_id.prodMk (hΦ_diff t))
    have hcurve_hd : HasDerivAt (fun s ↦ φ (s, Φ s)) (tangentialDeriv Φ φ t) t := by
      rw [tangentialDeriv_def]
      exact hcurve_diff.hasDerivAt
    have hprod : HasDerivAt (fun s ↦ a s * φ (s, Φ s))
        ((-(fₚ t - fₘ t) + (uₚ - uₘ) * deriv Φ t) * φ (t, Φ t) +
          a t * tangentialDeriv Φ φ t) t :=
      (hRH t).mul hcurve_hd
    have hadd_left :
        (∫ x in (-M)..(Φ t),
          (uₘ * deriv (fun s ↦ φ (s, x)) t + fₘ t * deriv (fun y ↦ φ (t, y)) x)) =
        (∫ x in (-M)..(Φ t), uₘ * deriv (fun s ↦ φ (s, x)) t) +
          (∫ x in (-M)..(Φ t), fₘ t * deriv (fun y ↦ φ (t, y)) x) :=
      intervalIntegral.integral_add
        ((continuous_const.mul (hpart_t.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable (-M) (Φ t))
        ((continuous_const.mul (hpart_x.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable (-M) (Φ t))
    have hadd_right :
        (∫ x in (Φ t)..M,
          (uₚ * deriv (fun s ↦ φ (s, x)) t + fₚ t * deriv (fun y ↦ φ (t, y)) x)) =
        (∫ x in (Φ t)..M, uₚ * deriv (fun s ↦ φ (s, x)) t) +
          (∫ x in (Φ t)..M, fₚ t * deriv (fun y ↦ φ (t, y)) x) :=
      intervalIntegral.integral_add
        ((continuous_const.mul (hpart_t.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable (Φ t) M)
        ((continuous_const.mul (hpart_x.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable (Φ t) M)
    refine ((hleib1.add hleib2).add hprod).congr_deriv ?_
    rw [hadd_left, hadd_right, hftc_left t, hftc_right t]
    ring
  have hc_int_left : ContinuousOn
      (fun t ↦ ∫ x in (-M)..(Φ t),
        (uₘ * deriv (fun s ↦ φ (s, x)) t + fₘ t * deriv (fun y ↦ φ (t, y)) x))
      (Icc 0 (R + 1)) := by
    refine intervalIntegral.continuousOn_integral_of_continuousOn
      (A := -M - 1) (B := M + 1)
      (F := fun x t ↦ uₘ * deriv (fun s ↦ φ (s, x)) t + fₘ t * deriv (fun y ↦ φ (t, y)) x)
      ?_ continuousOn_const hΦ.continuous.continuousOn
      (fun _ _ ↦ ⟨by linarith, by linarith⟩)
      (fun t ht ↦ ⟨by linarith [(hΦ_mem t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1],
        by linarith [(hΦ_mem t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2]⟩)
    exact ((continuous_const.mul (hpart_t.comp (continuous_snd.prodMk continuous_fst))).add
      ((hfₘ.comp continuous_snd).mul
        (hpart_x.comp (continuous_snd.prodMk continuous_fst)))).continuousOn
  have hc_int_right : ContinuousOn
      (fun t ↦ ∫ x in (Φ t)..M,
        (uₚ * deriv (fun s ↦ φ (s, x)) t + fₚ t * deriv (fun y ↦ φ (t, y)) x))
      (Icc 0 (R + 1)) := by
    refine intervalIntegral.continuousOn_integral_of_continuousOn
      (A := -M - 1) (B := M + 1)
      (F := fun x t ↦ uₚ * deriv (fun s ↦ φ (s, x)) t + fₚ t * deriv (fun y ↦ φ (t, y)) x)
      ?_ hΦ.continuous.continuousOn continuousOn_const
      (fun t ht ↦ ⟨by linarith [(hΦ_mem t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1],
        by linarith [(hΦ_mem t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2]⟩)
      (fun _ _ ↦ ⟨by linarith, by linarith⟩)
    exact ((continuous_const.mul (hpart_t.comp (continuous_snd.prodMk continuous_fst))).add
      ((hfₚ.comp continuous_snd).mul
        (hpart_x.comp (continuous_snd.prodMk continuous_fst)))).continuousOn
  have hdF_cont : ContinuousOn
      (fun t ↦
        (∫ x in (-M)..(Φ t),
            (uₘ * deriv (fun s ↦ φ (s, x)) t + fₘ t * deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in (Φ t)..M,
            (uₚ * deriv (fun s ↦ φ (s, x)) t + fₚ t * deriv (fun y ↦ φ (t, y)) x)) +
          a t * tangentialDeriv Φ φ t) (Icc 0 (R + 1)) :=
    (hc_int_left.add hc_int_right).add (ha.continuous.mul htan_cont).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := R + 1)
    (fun t ht ↦ hF_deriv t (by rwa [uIcc_of_le (by linarith)] at ht))
    (hdF_cont.intervalIntegrable_of_Icc (by linarith))
  have hFR : F (R + 1) = 0 := by
    have hslice : ∀ x : ℝ, φ (R + 1, x) = 0 := fun x ↦
      hφ_zero_t (R + 1) x (by rw [abs_of_pos (by linarith)]; linarith)
    simp [F, hslice]
  have hinit :
      (∫ x : ℝ, riemannStep uₘ uₚ x * φ (0, x)) + a 0 * φ (0, 0) = F 0 := by
    have hsupp0 : HasCompactSupport (fun x : ℝ ↦ φ (0, x)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun x hx ↦ by
          simp only [Function.mem_support, ne_eq] at hx
          by_contra hnot
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with hlt | hgt
          · exact hx (hφ_zero_x 0 x (by rw [abs_of_neg (by linarith)]; linarith))
          · exact hx (hφ_zero_x 0 x (by rw [abs_of_pos (by linarith)]; linarith))
    have hstep_eq : (fun x : ℝ ↦ riemannStep uₘ uₚ x * φ (0, x)) =
        fun x ↦ (if x < 0 then uₘ else uₚ) * φ (0, x) := by
      ext x; rw [riemannStep_eq_ite]
    rw [hstep_eq]
    have hmeas_ite : AEStronglyMeasurable
        (fun x : ℝ ↦ (if x < 0 then uₘ else uₚ) * φ (0, x)) volume :=
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable.mul
        (hφ.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hint : Integrable (fun x : ℝ ↦ (if x < 0 then uₘ else uₚ) * φ (0, x)) volume := by
      set C := max |uₘ| |uₚ|
      refine (((hφ.1.continuous.comp
        (continuous_const.prodMk continuous_id)).norm.integrable_of_hasCompactSupport
        hsupp0.norm).const_mul C).mono' hmeas_ite (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hsplit :
        (∫ x : ℝ, (if x < 0 then uₘ else uₚ) * φ (0, x)) =
        (∫ x in Set.Iio (0 : ℝ), uₘ * φ (0, x)) + (∫ x in Set.Ioi (0 : ℝ), uₚ * φ (0, x)) := by
      have hcompl :=
        (MeasureTheory.integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint).symm
      rw [Set.compl_Iic,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic] at hcompl
      rw [hcompl]
      congr 1
      · exact MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
          simp [mem_Iio.mp hx]
      · exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
          simp [not_lt.mpr (mem_Ioi.mp hx).le]
    rw [hsplit,
      integral_Iio_eq_intervalIntegral (a := -M) (b := 0) (by linarith) fun x hx ↦ by
        simp [hφ_zero_x 0 x (by rw [abs_of_neg (by linarith)]; linarith)],
      integral_Ioi_eq_intervalIntegral (a := 0) (b := M) (by linarith) fun x hx ↦ by
        have hRx : R ≤ |x| := le_trans (by linarith) (le_abs_self x)
        simp [hφ_zero_x 0 x hRx]]
    simp [F, hΦ0]
  set G₁ : ℝ → ℝ := fun t ↦
    (∫ x in Set.Iio (Φ t),
      (uₘ * deriv (fun s ↦ φ (s, x)) t + fₘ t * deriv (fun y ↦ φ (t, y)) x)) +
    (∫ x in Set.Ioi (Φ t),
      (uₚ * deriv (fun s ↦ φ (s, x)) t + fₚ t * deriv (fun y ↦ φ (t, y)) x))
  set G₂ : ℝ → ℝ := fun t ↦ a t * tangentialDeriv Φ φ t
  have hG₁_eq : EqOn G₁
      (fun t ↦
        (∫ x in (-M)..(Φ t),
          (uₘ * deriv (fun s ↦ φ (s, x)) t + fₘ t * deriv (fun y ↦ φ (t, y)) x)) +
        (∫ x in (Φ t)..M,
          (uₚ * deriv (fun s ↦ φ (s, x)) t + fₚ t * deriv (fun y ↦ φ (t, y)) x)))
      (Icc 0 (R + 1)) := by
    intro t ht
    have hΦ_t := hΦ_mem t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp [G₁]
    rw [integral_Iio_eq_intervalIntegral (a := -M) (b := Φ t) hΦ_t.1 fun x hx ↦ by
          have hRx : R + 1 ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
          simp [hdφ_t_zero_x t x hRx, hdφ_x_zero_x t x hRx],
      integral_Ioi_eq_intervalIntegral (a := Φ t) (b := M) hΦ_t.2 fun x hx ↦ by
        have hRx : R + 1 ≤ |x| := le_trans (by linarith) (le_abs_self x)
        simp [hdφ_t_zero_x t x hRx, hdφ_x_zero_x t x hRx]]
  have hG₁_zero_t : ∀ t : ℝ, R + 1 ≤ |t| → G₁ t = 0 := by
    intro t ht
    have hdt : ∀ x, deriv (fun s ↦ φ (s, x)) t = 0 := fun x ↦ hdφ_t_zero_t t x ht
    have hdx : ∀ x, deriv (fun y ↦ φ (t, y)) x = 0 := by
      intro x
      have hev : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.of_forall fun y ↦ hφ_zero_t t y (by linarith)
      simpa using hev.deriv_eq
    simp [G₁, hdt, hdx]
  have hIoi_G₁ : ∫ t in Set.Ioi (0 : ℝ), G₁ t = ∫ t in (0 : ℝ)..(R + 1), G₁ t :=
    integral_Ioi_eq_intervalIntegral (by linarith) fun t ht ↦
      hG₁_zero_t t (le_trans ht (le_abs_self t))
  have hIoi_G₂ : ∫ t in Set.Ioi (0 : ℝ), G₂ t = ∫ t in (0 : ℝ)..(R + 1), G₂ t :=
    integral_Ioi_eq_intervalIntegral (by linarith) fun t ht ↦ by
      simp [G₂, htan_zero t (le_trans ht (le_abs_self t))]
  have hG₁_ii : IntervalIntegrable G₁ volume 0 (R + 1) := by
    refine ((hc_int_left.add hc_int_right).intervalIntegrable_of_Icc (by linarith)).congr ?_
    intro t ht
    exact (hG₁_eq (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith)] at ht))).symm
  have hG₂_cont : Continuous G₂ := ha.continuous.mul htan_cont
  have hassoc :
      (∫ t in Set.Ioi (0 : ℝ), G₁ t) + (∫ t in Set.Ioi (0 : ℝ), G₂ t) +
        (∫ x : ℝ, riemannStep uₘ uₚ x * φ (0, x)) + a 0 * φ (0, 0) =
      (∫ t in Set.Ioi (0 : ℝ), G₁ t) + (∫ t in Set.Ioi (0 : ℝ), G₂ t) +
        ((∫ x : ℝ, riemannStep uₘ uₚ x * φ (0, x)) + a 0 * φ (0, 0)) := by ring
  change (∫ t in Set.Ioi (0 : ℝ), G₁ t) + (∫ t in Set.Ioi (0 : ℝ), G₂ t) +
      (∫ x : ℝ, riemannStep uₘ uₚ x * φ (0, x)) + a 0 * φ (0, 0) = 0
  rw [hassoc, hIoi_G₁, hIoi_G₂,
    ← intervalIntegral.integral_add hG₁_ii (hG₂_cont.intervalIntegrable 0 (R + 1)), hinit]
  have hcongr_F :
      (∫ t in (0 : ℝ)..(R + 1), (G₁ t + G₂ t)) =
      ∫ t in (0 : ℝ)..(R + 1),
        ((∫ x in (-M)..(Φ t),
            (uₘ * deriv (fun s ↦ φ (s, x)) t + fₘ t * deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in (Φ t)..M,
            (uₚ * deriv (fun s ↦ φ (s, x)) t + fₚ t * deriv (fun y ↦ φ (t, y)) x)) +
          a t * tangentialDeriv Φ φ t) := by
    refine intervalIntegral.integral_congr (μ := volume) ?_
    rw [uIcc_of_le (by linarith)]
    intro t ht
    change G₁ t + G₂ t = _
    rw [hG₁_eq ht]
  rw [hcongr_F, hftc, hFR]
  ring

/-! ### Constant-Speed Entropy-Admissible Singular Shock Profile (`e₀ = 1/3 > 0`) -/

/-- Strictly entropy-admissible singular shock profile for the conservative cold plasma mass and
total energy system with positive regular densities (`\hat{ρ}_- = 1 > 0`, `\hat{ρ}_+ = 2 > 0`),
shock-ordered velocities (`V_- = 2 > 0 = V_+` with `V_+ < Φ'(t) = 1 < V_-`), electric jump
`[E]^0 = 4/3 - 5/3 = -1/3 < 0`, and positive delta mass `e(t) = 1/3 + 3 t > 0`
(`e(0) = -[E]^0 = 1/3 > 0`). -/
noncomputable def entropyAdmissibleShockProfile : SingularShockProfile where
  Φ := fun t ↦ t
  e := fun t ↦ 1 / 3 + 3 * t
  Vₘ := fun _ _ ↦ 2
  Vₚ := fun _ _ ↦ 0
  Eₘ := fun _ _ ↦ 5 / 3
  Eₚ := fun _ _ ↦ 4 / 3
  ρₘ := fun _ _ ↦ 1
  ρₚ := fun _ _ ↦ 2
  V₀ := riemannStep 2 0
  E₀ := riemannStep (5 / 3) (4 / 3)
  ρ₀ := riemannStep 1 2
  e₀ := 1 / 3

@[simp] theorem entropyAdmissibleShockProfile_Φ :
    entropyAdmissibleShockProfile.Φ = fun t ↦ t := rfl

@[simp] theorem entropyAdmissibleShockProfile_e :
    entropyAdmissibleShockProfile.e = fun t ↦ 1 / 3 + 3 * t := rfl

@[simp] theorem entropyAdmissibleShockProfile_Vₘ :
    entropyAdmissibleShockProfile.Vₘ = fun _ _ ↦ 2 := rfl

@[simp] theorem entropyAdmissibleShockProfile_Vₚ :
    entropyAdmissibleShockProfile.Vₚ = fun _ _ ↦ 0 := rfl

@[simp] theorem entropyAdmissibleShockProfile_Eₘ :
    entropyAdmissibleShockProfile.Eₘ = fun _ _ ↦ 5 / 3 := rfl

@[simp] theorem entropyAdmissibleShockProfile_Eₚ :
    entropyAdmissibleShockProfile.Eₚ = fun _ _ ↦ 4 / 3 := rfl

@[simp] theorem entropyAdmissibleShockProfile_ρₘ :
    entropyAdmissibleShockProfile.ρₘ = fun _ _ ↦ 1 := rfl

@[simp] theorem entropyAdmissibleShockProfile_ρₚ :
    entropyAdmissibleShockProfile.ρₚ = fun _ _ ↦ 2 := rfl

@[simp] theorem entropyAdmissibleShockProfile_V₀ :
    entropyAdmissibleShockProfile.V₀ = riemannStep 2 0 := rfl

@[simp] theorem entropyAdmissibleShockProfile_E₀ :
    entropyAdmissibleShockProfile.E₀ = riemannStep (5 / 3) (4 / 3) := rfl

@[simp] theorem entropyAdmissibleShockProfile_ρ₀ :
    entropyAdmissibleShockProfile.ρ₀ = riemannStep 1 2 := rfl

@[simp] theorem entropyAdmissibleShockProfile_e₀ :
    entropyAdmissibleShockProfile.e₀ = 1 / 3 := rfl

/-- `entropyAdmissibleShockProfile` satisfies `IsClassicalConservativeSolOnSides`. -/
theorem entropyAdmissibleShockProfile_isClassical :
    IsClassicalConservativeSolOnSides entropyAdmissibleShockProfile := by
  rw [isClassicalConservativeSolOnSides_def]
  refine ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    contDiff_const, contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx
    simp [hx.le]
  · intro t _ x _
    simp
  · intro t _ x _
    simp

/-- `entropyAdmissibleShockProfile` has piecewise `C^1` left and right regular fields. -/
@[simp] theorem entropyAdmissibleShockProfile_isPiecewiseC1Sides :
    IsPiecewiseC1Sides entropyAdmissibleShockProfile :=
  entropyAdmissibleShockProfile_isClassical.isPiecewiseC1Sides

/-- `entropyAdmissibleShockProfile` is a generalized strongly singular solution
(`IsGeneralizedSingularSol`) of the conservative cold plasma mass and total energy system. -/
theorem entropyAdmissibleShockProfile_isGeneralizedSingularSol :
    IsGeneralizedSingularSol entropyAdmissibleShockProfile := by
  rw [isGeneralizedSingularSol_def]
  refine ⟨by simp, contDiff_id, by simp, fun φ ↦ ?_⟩
  have hφc : ContDiff ℝ 1 (φ : ℝ × ℝ → ℝ) := φ.contDiff.of_le (mod_cast le_top)
  have hφs : HasCompactSupport (φ : ℝ × ℝ → ℝ) := φ.hasCompactSupport
  refine ⟨?_, ?_⟩
  · have hm := constDensity_movingInterface_weakForm
      (uₘ := 1) (uₚ := 2) (fₘ := fun _ ↦ 2) (fₚ := fun _ ↦ 0)
      (Φ := fun t ↦ t) (a := fun t ↦ 1 / 3 + 3 * t)
      rfl contDiff_id (contDiff_const.add (contDiff_const.mul contDiff_id))
      continuous_const continuous_const
      (fun t ↦ by
        simpa [deriv_id''] using ((hasDerivAt_id t).const_mul (3 : ℝ)).const_add (1 / 3 : ℝ)
          |>.congr_deriv (by norm_num))
      hφc hφs
    simpa [mul_add] using hm
  · have he := constDensity_movingInterface_weakForm
      (uₘ := 61 / 18) (uₚ := 16 / 18) (fₘ := fun _ ↦ 4) (fₚ := fun _ ↦ 0)
      (Φ := fun t ↦ t) (a := fun t ↦ 1 / 6 + 3 / 2 * t)
      rfl contDiff_id (contDiff_const.add (contDiff_const.mul contDiff_id))
      continuous_const continuous_const
      (fun t ↦ by
        simpa [deriv_id''] using ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).const_add (1 / 6 : ℝ)
          |>.congr_deriv (by norm_num))
      hφc hφs
    have hinit_eq :
        (fun x : ℝ ↦
          ((entropyAdmissibleShockProfile.ρ₀ x * entropyAdmissibleShockProfile.V₀ x ^ 2 +
              entropyAdmissibleShockProfile.E₀ x ^ 2) / 2) * φ (0, x)) =
        fun x ↦ riemannStep (61 / 18) (16 / 18) x * φ (0, x) := by
      ext x
      simp only [entropyAdmissibleShockProfile_ρ₀, entropyAdmissibleShockProfile_V₀,
        entropyAdmissibleShockProfile_E₀, riemannStep_eq_ite]
      split_ifs <;> norm_num
    have hcur_eq :
        (fun t : ℝ ↦
          (entropyAdmissibleShockProfile.e t *
              deriv entropyAdmissibleShockProfile.Φ t ^ 2 / 2) *
            tangentialDeriv entropyAdmissibleShockProfile.Φ φ t) =
        fun t ↦ (1 / 6 + 3 / 2 * t) * tangentialDeriv (fun s ↦ s) φ t := by
      ext t
      simp only [entropyAdmissibleShockProfile_e, entropyAdmissibleShockProfile_Φ, deriv_id'']
      ring
    have hbulk_eq :
        (fun t : ℝ ↦
          (∫ x in Set.Iio (entropyAdmissibleShockProfile.Φ t),
            ((entropyAdmissibleShockProfile.ρₘ t x *
                  entropyAdmissibleShockProfile.Vₘ t x ^ 2 +
                entropyAdmissibleShockProfile.Eₘ t x ^ 2) / 2 *
                deriv (fun s ↦ φ (s, x)) t +
              (entropyAdmissibleShockProfile.ρₘ t x *
                entropyAdmissibleShockProfile.Vₘ t x ^ 3 / 2) *
                deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in Set.Ioi (entropyAdmissibleShockProfile.Φ t),
            ((entropyAdmissibleShockProfile.ρₚ t x *
                  entropyAdmissibleShockProfile.Vₚ t x ^ 2 +
                entropyAdmissibleShockProfile.Eₚ t x ^ 2) / 2 *
                deriv (fun s ↦ φ (s, x)) t +
              (entropyAdmissibleShockProfile.ρₚ t x *
                entropyAdmissibleShockProfile.Vₚ t x ^ 3 / 2) *
                deriv (fun y ↦ φ (t, y)) x))) =
        fun t ↦
          (∫ x in Set.Iio t,
            ((61 / 18 : ℝ) * deriv (fun s ↦ φ (s, x)) t + 4 * deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in Set.Ioi t,
            ((16 / 18 : ℝ) * deriv (fun s ↦ φ (s, x)) t + 0 * deriv (fun y ↦ φ (t, y)) x)) := by
      ext t
      simp only [entropyAdmissibleShockProfile_Φ, entropyAdmissibleShockProfile_ρₘ,
        entropyAdmissibleShockProfile_Vₘ, entropyAdmissibleShockProfile_Eₘ,
        entropyAdmissibleShockProfile_ρₚ, entropyAdmissibleShockProfile_Vₚ,
        entropyAdmissibleShockProfile_Eₚ]
      norm_num
    have h0 :
        (entropyAdmissibleShockProfile.e 0 * deriv entropyAdmissibleShockProfile.Φ 0 ^ 2 / 2) *
          φ (0, 0) = (1 / 6 + 3 / 2 * (0 : ℝ)) * φ (0, 0) := by
      simp only [entropyAdmissibleShockProfile_e, entropyAdmissibleShockProfile_Φ, deriv_id'']
      ring
    rw [hbulk_eq, hcur_eq, hinit_eq, h0]
    exact he

/-- `entropyAdmissibleShockProfile` violates the unscaled weak energy identity
`IsPrintedEnergyWeakForm`, because omitting the `1 / 2` factor on `E^2` forces the
Rankine–Hugoniot energy rate at `t = 1` to equal `1` instead of `3 / 2`. -/
theorem entropyAdmissibleShockProfile_not_printedEnergyWeakForm :
    ¬ IsPrintedEnergyWeakForm entropyAdmissibleShockProfile := by
  intro hprint
  rw [isPrintedEnergyWeakForm_def] at hprint
  have hrh := generalizedRH_conservationLaw
    (Φ := fun t ↦ t)
    (a := fun s ↦ (1 / 3 + 3 * s) * deriv (fun t : ℝ ↦ t) s ^ 2 / 2)
    (u₀ := fun x ↦
      entropyAdmissibleShockProfile.ρ₀ x * entropyAdmissibleShockProfile.V₀ x ^ 2 / 2 +
        entropyAdmissibleShockProfile.E₀ x ^ 2)
    (uₘ := fun _ _ ↦ (1 : ℝ) * 2 ^ 2 / 2 + (5 / 3) ^ 2)
    (uₚ := fun _ _ ↦ (2 : ℝ) * 0 ^ 2 / 2 + (4 / 3) ^ 2)
    (fₘ := fun _ _ ↦ (1 : ℝ) * 2 ^ 3 / 2)
    (fₚ := fun _ _ ↦ (2 : ℝ) * 0 ^ 3 / 2)
    contDiff_id
    (((contDiff_const.add (contDiff_const.mul contDiff_id)).mul
      ((ContDiff.deriv' (n := 1) contDiff_id).pow 2)).div_const 2)
    contDiff_const contDiff_const contDiff_const contDiff_const
    (fun φ ↦ by simpa using hprint φ) zero_lt_one
  have ha_eq : (fun s : ℝ ↦ (1 / 3 + 3 * s) * deriv (fun t : ℝ ↦ t) s ^ 2 / 2) =
      fun s ↦ 1 / 6 + 3 / 2 * s := by
    ext s; simp only [deriv_id'']; ring
  rw [ha_eq] at hrh
  have htrue : HasDerivAt (fun s : ℝ ↦ 1 / 6 + 3 / 2 * s) (3 / 2) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (3 / 2 : ℝ)).const_add (1 / 6 : ℝ)
  have heq := htrue.unique hrh
  rw [deriv_id''] at heq
  norm_num at heq

/-! ### Exact Harmonic Full-Cold-Plasma Riemann Singular Shock Profile -/

/-- Exact closed-form Riemann singular shock profile for the full one-dimensional cold plasma
system with positive background ion densities `n_- = 1` and `n_+ = 5/8`, initial velocities
`V_-^0 = 1 > 0 = V_+^0`, initial electric fields `E_-^0 = E_+^0 = 0`, curved harmonic interface
`Φ(t) = (2/3) sin t`, and singular delta mass `e(t) = (3/4) sin t`. -/
noncomputable def coldPlasmaHarmonicShockProfile : SingularShockProfile where
  Φ := fun t ↦ 2 / 3 * Real.sin t
  e := fun t ↦ 3 / 4 * Real.sin t
  Vₘ := fun t _ ↦ charVelocity 1 1 0 t
  Vₚ := fun t _ ↦ charVelocity (5 / 8) 0 0 t
  Eₘ := fun t _ ↦ charField 1 1 0 t
  Eₚ := fun t _ ↦ charField (5 / 8) 0 0 t
  ρₘ := fun _ _ ↦ 1
  ρₚ := fun _ _ ↦ 5 / 8
  V₀ := riemannStep 1 0
  E₀ := riemannStep 0 0
  ρ₀ := riemannStep 1 (5 / 8)
  e₀ := 0

@[simp] theorem coldPlasmaHarmonicShockProfile_Φ :
    coldPlasmaHarmonicShockProfile.Φ = fun t ↦ 2 / 3 * Real.sin t := rfl

@[simp] theorem coldPlasmaHarmonicShockProfile_e :
    coldPlasmaHarmonicShockProfile.e = fun t ↦ 3 / 4 * Real.sin t := rfl

@[simp] theorem coldPlasmaHarmonicShockProfile_Vₘ (t x : ℝ) :
    coldPlasmaHarmonicShockProfile.Vₘ t x = Real.cos t := by
  simp [coldPlasmaHarmonicShockProfile, charVelocity_def]

@[simp] theorem coldPlasmaHarmonicShockProfile_Vₚ (t x : ℝ) :
    coldPlasmaHarmonicShockProfile.Vₚ t x = 0 := by
  simp [coldPlasmaHarmonicShockProfile, charVelocity_def]

@[simp] theorem coldPlasmaHarmonicShockProfile_Eₘ (t x : ℝ) :
    coldPlasmaHarmonicShockProfile.Eₘ t x = Real.sin t := by
  simp [coldPlasmaHarmonicShockProfile, charField_def]

@[simp] theorem coldPlasmaHarmonicShockProfile_Eₚ (t x : ℝ) :
    coldPlasmaHarmonicShockProfile.Eₚ t x = 0 := by
  simp [coldPlasmaHarmonicShockProfile, charField_def]

@[simp] theorem coldPlasmaHarmonicShockProfile_ρₘ :
    coldPlasmaHarmonicShockProfile.ρₘ = fun _ _ ↦ 1 := rfl

@[simp] theorem coldPlasmaHarmonicShockProfile_ρₚ :
    coldPlasmaHarmonicShockProfile.ρₚ = fun _ _ ↦ 5 / 8 := rfl

@[simp] theorem coldPlasmaHarmonicShockProfile_V₀ :
    coldPlasmaHarmonicShockProfile.V₀ = riemannStep 1 0 := rfl

@[simp] theorem coldPlasmaHarmonicShockProfile_E₀ :
    coldPlasmaHarmonicShockProfile.E₀ = riemannStep 0 0 := rfl

@[simp] theorem coldPlasmaHarmonicShockProfile_ρ₀ :
    coldPlasmaHarmonicShockProfile.ρ₀ = riemannStep 1 (5 / 8) := rfl

@[simp] theorem coldPlasmaHarmonicShockProfile_e₀ :
    coldPlasmaHarmonicShockProfile.e₀ = 0 := rfl

/-- Both left and right regular states of `coldPlasmaHarmonicShockProfile` solve the full
three-equation classical cold plasma system `IsClassicalColdPlasmaSol` on all of `ℝ × ℝ`. -/
theorem coldPlasmaHarmonicShockProfile_isFullColdPlasmaSol :
    IsClassicalColdPlasmaSol coldPlasmaHarmonicShockProfile.ρₘ
      coldPlasmaHarmonicShockProfile.Vₘ coldPlasmaHarmonicShockProfile.Eₘ Set.univ ∧
    IsClassicalColdPlasmaSol coldPlasmaHarmonicShockProfile.ρₚ
      coldPlasmaHarmonicShockProfile.Vₚ coldPlasmaHarmonicShockProfile.Eₚ Set.univ := by
  constructor
  · rw [isClassicalColdPlasmaSol_def]
    intro t x _
    simp only [coldPlasmaHarmonicShockProfile_ρₘ, coldPlasmaHarmonicShockProfile_Vₘ,
      coldPlasmaHarmonicShockProfile_Eₘ, one_mul, deriv_const]
    refine ⟨differentiableAt_const 1, differentiableAt_const (Real.cos t),
      Real.differentiableAt_cos, differentiableAt_const (Real.cos t),
      Real.differentiableAt_sin, differentiableAt_const (Real.sin t), by norm_num, ?_, ?_⟩
    · rw [Real.deriv_cos]; ring
    · rw [Real.deriv_sin]
  · rw [isClassicalColdPlasmaSol_def]
    intro t x _
    simp only [coldPlasmaHarmonicShockProfile_ρₚ, coldPlasmaHarmonicShockProfile_Vₚ,
      coldPlasmaHarmonicShockProfile_Eₚ, mul_zero, deriv_const]
    exact ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
      by norm_num, by norm_num, by norm_num⟩

/-- `coldPlasmaHarmonicShockProfile` satisfies `IsClassicalConservativeSolOnSides`. -/
theorem coldPlasmaHarmonicShockProfile_isClassical :
    IsClassicalConservativeSolOnSides coldPlasmaHarmonicShockProfile := by
  rw [isClassicalConservativeSolOnSides_def]
  have hVₘ_eq : Function.uncurry coldPlasmaHarmonicShockProfile.Vₘ =
      fun p : ℝ × ℝ ↦ Real.cos p.1 := by ext ⟨t, x⟩; simp
  have hVₚ_eq : Function.uncurry coldPlasmaHarmonicShockProfile.Vₚ = fun _ ↦ 0 := by
    ext ⟨t, x⟩; simp
  have hEₘ_eq : Function.uncurry coldPlasmaHarmonicShockProfile.Eₘ =
      fun p : ℝ × ℝ ↦ Real.sin p.1 := by ext ⟨t, x⟩; simp
  have hEₚ_eq : Function.uncurry coldPlasmaHarmonicShockProfile.Eₚ = fun _ ↦ 0 := by
    ext ⟨t, x⟩; simp
  refine ⟨by rw [hVₘ_eq]; exact Real.contDiff_cos.comp contDiff_fst,
    by rw [hVₚ_eq]; exact contDiff_const,
    by rw [hEₘ_eq]; exact Real.contDiff_sin.comp contDiff_fst,
    by rw [hEₚ_eq]; exact contDiff_const,
    contDiff_const, contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx
    simp [hx.le]
  · intro t _ x _
    simp
  · intro t _ x _
    simp

/-- `coldPlasmaHarmonicShockProfile` has piecewise `C^1` left and right regular fields. -/
@[simp] theorem coldPlasmaHarmonicShockProfile_isPiecewiseC1Sides :
    IsPiecewiseC1Sides coldPlasmaHarmonicShockProfile :=
  coldPlasmaHarmonicShockProfile_isClassical.isPiecewiseC1Sides

/-- `coldPlasmaHarmonicShockProfile` is a generalized strongly singular solution
(`IsGeneralizedSingularSol`) of the conservative cold plasma mass and total energy system for all
smooth compactly supported test functions. -/
theorem coldPlasmaHarmonicShockProfile_isGeneralizedSingularSol :
    IsGeneralizedSingularSol coldPlasmaHarmonicShockProfile := by
  rw [isGeneralizedSingularSol_def]
  have hΦ_cd : ContDiff ℝ 1 coldPlasmaHarmonicShockProfile.Φ :=
    contDiff_const.mul Real.contDiff_sin
  have hdΦ : ∀ t : ℝ, deriv coldPlasmaHarmonicShockProfile.Φ t = 2 / 3 * Real.cos t := fun t ↦ by
    simp only [coldPlasmaHarmonicShockProfile_Φ]
    exact ((Real.hasDerivAt_sin t).const_mul (2 / 3 : ℝ)).deriv
  refine ⟨by simp, hΦ_cd, by simp, fun φ ↦ ?_⟩
  have hφc : ContDiff ℝ 1 (φ : ℝ × ℝ → ℝ) := φ.contDiff.of_le (mod_cast le_top)
  have hφs : HasCompactSupport (φ : ℝ × ℝ → ℝ) := φ.hasCompactSupport
  refine ⟨?_, ?_⟩
  · have hm := constDensity_movingInterface_weakForm
      (uₘ := 1) (uₚ := 5 / 8) (fₘ := Real.cos) (fₚ := fun _ ↦ 0)
      (Φ := coldPlasmaHarmonicShockProfile.Φ)
      (a := coldPlasmaHarmonicShockProfile.e)
      (by simp) hΦ_cd (contDiff_const.mul Real.contDiff_sin)
      Real.continuous_cos continuous_const
      (fun t ↦ by
        rw [hdΦ t]
        simpa [coldPlasmaHarmonicShockProfile_e] using
          ((Real.hasDerivAt_sin t).const_mul (3 / 4 : ℝ)).congr_deriv (by ring))
      hφc hφs
    have hbulk :
        (fun t : ℝ ↦
          (∫ x in Set.Iio (coldPlasmaHarmonicShockProfile.Φ t),
            coldPlasmaHarmonicShockProfile.ρₘ t x *
              (deriv (fun s ↦ φ (s, x)) t +
                coldPlasmaHarmonicShockProfile.Vₘ t x * deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in Set.Ioi (coldPlasmaHarmonicShockProfile.Φ t),
            coldPlasmaHarmonicShockProfile.ρₚ t x *
              (deriv (fun s ↦ φ (s, x)) t +
                coldPlasmaHarmonicShockProfile.Vₚ t x * deriv (fun y ↦ φ (t, y)) x))) =
        fun t ↦
          (∫ x in Set.Iio (coldPlasmaHarmonicShockProfile.Φ t),
            ((1 : ℝ) * deriv (fun s ↦ φ (s, x)) t + Real.cos t * deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in Set.Ioi (coldPlasmaHarmonicShockProfile.Φ t),
            ((5 / 8 : ℝ) * deriv (fun s ↦ φ (s, x)) t + 0 * deriv (fun y ↦ φ (t, y)) x)) := by
      ext t
      simp [mul_add]
    rw [hbulk, coldPlasmaHarmonicShockProfile_ρ₀]
    exact hm
  · set a_en : ℝ → ℝ := fun t ↦ 1 / 6 * Real.sin t * Real.cos t ^ 2
    have ha_en_cd : ContDiff ℝ 1 a_en :=
      (contDiff_const.mul Real.contDiff_sin).mul (Real.contDiff_cos.pow 2)
    have ha_en_deriv : ∀ t : ℝ,
        HasDerivAt a_en (-(0 - Real.cos t ^ 3 / 2) +
          (0 - 1 / 2) * deriv coldPlasmaHarmonicShockProfile.Φ t) t := by
      intro t
      rw [hdΦ t]
      have h1 : HasDerivAt (fun s ↦ 1 / 6 * Real.sin s) (1 / 6 * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul (1 / 6 : ℝ)
      have h2 : HasDerivAt (fun s ↦ Real.cos s ^ 2) (2 * Real.cos t * (-Real.sin t)) t := by
        convert (Real.hasDerivAt_cos t).pow 2 using 1
        ring
      refine (h1.mul h2).congr_deriv ?_
      have hsq : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq t]
      calc
        1 / 6 * Real.cos t * Real.cos t ^ 2 +
            1 / 6 * Real.sin t * (2 * Real.cos t * -Real.sin t)
          = 1 / 6 * Real.cos t ^ 3 - 1 / 3 * Real.cos t * Real.sin t ^ 2 := by ring
        _ = 1 / 6 * Real.cos t ^ 3 - 1 / 3 * Real.cos t * (1 - Real.cos t ^ 2) := by rw [hsq]
        _ = -(0 - Real.cos t ^ 3 / 2) + (0 - 1 / 2) * (2 / 3 * Real.cos t) := by ring
    have he := constDensity_movingInterface_weakForm
      (uₘ := 1 / 2) (uₚ := 0) (fₘ := fun t ↦ Real.cos t ^ 3 / 2) (fₚ := fun _ ↦ 0)
      (Φ := coldPlasmaHarmonicShockProfile.Φ) (a := a_en)
      (by simp) hΦ_cd ha_en_cd
      ((Real.continuous_cos.pow 3).div_const 2) continuous_const
      ha_en_deriv hφc hφs
    have hbulk_eq :
        (fun t : ℝ ↦
          (∫ x in Set.Iio (coldPlasmaHarmonicShockProfile.Φ t),
            ((coldPlasmaHarmonicShockProfile.ρₘ t x *
                  coldPlasmaHarmonicShockProfile.Vₘ t x ^ 2 +
                coldPlasmaHarmonicShockProfile.Eₘ t x ^ 2) / 2 *
                deriv (fun s ↦ φ (s, x)) t +
              (coldPlasmaHarmonicShockProfile.ρₘ t x *
                coldPlasmaHarmonicShockProfile.Vₘ t x ^ 3 / 2) *
                deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in Set.Ioi (coldPlasmaHarmonicShockProfile.Φ t),
            ((coldPlasmaHarmonicShockProfile.ρₚ t x *
                  coldPlasmaHarmonicShockProfile.Vₚ t x ^ 2 +
                coldPlasmaHarmonicShockProfile.Eₚ t x ^ 2) / 2 *
                deriv (fun s ↦ φ (s, x)) t +
              (coldPlasmaHarmonicShockProfile.ρₚ t x *
                coldPlasmaHarmonicShockProfile.Vₚ t x ^ 3 / 2) *
                deriv (fun y ↦ φ (t, y)) x))) =
        fun t ↦
          (∫ x in Set.Iio (coldPlasmaHarmonicShockProfile.Φ t),
            ((1 / 2 : ℝ) * deriv (fun s ↦ φ (s, x)) t +
              Real.cos t ^ 3 / 2 * deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in Set.Ioi (coldPlasmaHarmonicShockProfile.Φ t),
            ((0 : ℝ) * deriv (fun s ↦ φ (s, x)) t + 0 * deriv (fun y ↦ φ (t, y)) x)) := by
      ext t
      simp only [coldPlasmaHarmonicShockProfile_ρₘ, coldPlasmaHarmonicShockProfile_Vₘ,
        coldPlasmaHarmonicShockProfile_Eₘ, coldPlasmaHarmonicShockProfile_ρₚ,
        coldPlasmaHarmonicShockProfile_Vₚ, coldPlasmaHarmonicShockProfile_Eₚ,
        one_mul, Real.cos_sq_add_sin_sq]
      norm_num
    have hcur_eq :
        (fun t : ℝ ↦
          (coldPlasmaHarmonicShockProfile.e t *
              deriv coldPlasmaHarmonicShockProfile.Φ t ^ 2 / 2) *
            tangentialDeriv coldPlasmaHarmonicShockProfile.Φ φ t) =
        fun t ↦ a_en t * tangentialDeriv coldPlasmaHarmonicShockProfile.Φ φ t := by
      ext t
      rw [hdΦ t]
      simp only [coldPlasmaHarmonicShockProfile_e, a_en]
      ring
    have hinit_eq :
        (fun x : ℝ ↦
          ((coldPlasmaHarmonicShockProfile.ρ₀ x * coldPlasmaHarmonicShockProfile.V₀ x ^ 2 +
              coldPlasmaHarmonicShockProfile.E₀ x ^ 2) / 2) * φ (0, x)) =
        fun x ↦ riemannStep (1 / 2) 0 x * φ (0, x) := by
      ext x
      simp only [coldPlasmaHarmonicShockProfile_ρ₀, coldPlasmaHarmonicShockProfile_V₀,
        coldPlasmaHarmonicShockProfile_E₀, riemannStep_eq_ite]
      split_ifs <;> norm_num
    have h0 :
        (coldPlasmaHarmonicShockProfile.e 0 *
            deriv coldPlasmaHarmonicShockProfile.Φ 0 ^ 2 / 2) * φ (0, 0) =
        a_en 0 * φ (0, 0) := by
      simp [a_en]
    rw [hbulk_eq, hcur_eq, hinit_eq, h0]
    exact he

/-- Even on the exact full cold-plasma Riemann shock solution `coldPlasmaHarmonicShockProfile`, the
unscaled weak energy identity `IsPrintedEnergyWeakForm` fails: testing against a smooth bump
supported strictly inside the smooth left bulk `[1/2, 3/2] × [-5/2, -3/2]` leaves a nonzero
residual `-∫ sin t cos t χ(t) dt < 0` from the unscaled `E_-^2 = sin^2 t` term. -/
theorem coldPlasmaHarmonicShockProfile_not_printedEnergyWeakForm :
    ¬ IsPrintedEnergyWeakForm coldPlasmaHarmonicShockProfile := by
  intro hprint
  rw [isPrintedEnergyWeakForm_def] at hprint
  let bχ : ContDiffBump (1 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let bψ : ContDiffBump (-2 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let χ : ℝ → ℝ := bχ
  let ψ : ℝ → ℝ := bψ
  let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p.2
  have hχc_top : ContDiff ℝ (⊤ : ℕ∞) χ := bχ.contDiff
  have hψc_top : ContDiff ℝ (⊤ : ℕ∞) ψ := bψ.contDiff
  have hχc : ContDiff ℝ 1 χ := bχ.contDiff
  have hψc : ContDiff ℝ 1 ψ := bψ.contDiff
  have hφs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact
      (bχ.hasCompactSupport.isCompact.prod bψ.hasCompactSupport.isCompact) fun p hp ↦ by
      simp only [φ, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
      exact ⟨subset_tsupport χ hp.1, subset_tsupport ψ hp.2⟩
  let φ_test : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
    TestFunction.mk φ ((hχc_top.comp contDiff_fst).mul (hψc_top.comp contDiff_snd))
      hφs (Set.subset_univ _)
  have hφ_coe : (φ_test : ℝ × ℝ → ℝ) = φ := rfl
  have hχ_zero : ∀ t : ℝ, 1 / 2 ≤ |t - 1| → χ t = 0 := fun t ht ↦
    bχ.zero_of_le_dist (by simpa [bχ, Real.dist_eq] using ht)
  have hψ_zero : ∀ x : ℝ, 1 / 2 ≤ |x - (-2)| → ψ x = 0 := fun x hx ↦
    bψ.zero_of_le_dist (by simpa [bψ, Real.dist_eq] using hx)
  have hΦ_ge : ∀ t : ℝ, -2 / 3 ≤ coldPlasmaHarmonicShockProfile.Φ t := fun t ↦ by
    simp only [coldPlasmaHarmonicShockProfile_Φ]
    linarith [Real.neg_one_le_sin t]
  have htan0 : ∀ t : ℝ, tangentialDeriv coldPlasmaHarmonicShockProfile.Φ φ t = 0 := by
    intro t
    rw [tangentialDeriv_def]
    have hev : (fun s ↦ φ (s, coldPlasmaHarmonicShockProfile.Φ s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.of_forall fun s ↦ by
        have hdist : 1 / 2 ≤ |coldPlasmaHarmonicShockProfile.Φ s - (-2)| := by
          have := hΦ_ge s
          rw [abs_of_pos (by linarith)]; linarith
        dsimp only [φ]
        rw [hψ_zero _ hdist, mul_zero]
    simpa using hev.deriv_eq
  have hdφ_t : ∀ t x : ℝ, deriv (fun s ↦ φ (s, x)) t = deriv χ t * ψ x := fun t x ↦
    (((hχc.differentiable one_ne_zero).differentiableAt.hasDerivAt).mul_const (ψ x)).deriv
  have hdφ_x : ∀ t x : ℝ, deriv (fun y ↦ φ (t, y)) x = χ t * deriv ψ x := fun t x ↦
    (((hψc.differentiable one_ne_zero).differentiableAt.hasDerivAt).const_mul (χ t)).deriv
  have hdψ_zero_out : ∀ x : ℝ, (x ≤ -3 ∨ -1 ≤ x) → deriv ψ x = 0 := by
    intro x hx
    have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
      have hb : |y - x| < 1 / 4 := by simpa [Real.dist_eq] using hy
      rw [abs_sub_lt_iff] at hb
      apply hψ_zero
      rcases hx with hle | hge
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simpa using hev.deriv_eq
  have hdχ_zero_out : ∀ t : ℝ, (t ≤ 1 / 4 ∨ 7 / 4 ≤ t) → deriv χ t = 0 := by
    intro t ht
    have hev : χ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 8 by norm_num)] with s hs
      have hb : |s - t| < 1 / 8 := by simpa [Real.dist_eq] using hs
      rw [abs_sub_lt_iff] at hb
      apply hχ_zero
      rcases ht with hle | hge
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simpa using hev.deriv_eq
  have hinner : ∀ t : ℝ,
      ∫ x in Set.Iio (coldPlasmaHarmonicShockProfile.Φ t),
        ((coldPlasmaHarmonicShockProfile.ρₘ t x * coldPlasmaHarmonicShockProfile.Vₘ t x ^ 2 / 2 +
            coldPlasmaHarmonicShockProfile.Eₘ t x ^ 2) * deriv (fun s ↦ φ (s, x)) t +
          (coldPlasmaHarmonicShockProfile.ρₘ t x * coldPlasmaHarmonicShockProfile.Vₘ t x ^ 3 / 2) *
            deriv (fun y ↦ φ (t, y)) x) =
      ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * (∫ x in (-3 : ℝ)..(-1 : ℝ), ψ x) := by
    intro t
    have hΦt := hΦ_ge t
    have h1 :
        ∫ x in Set.Iio (coldPlasmaHarmonicShockProfile.Φ t),
          ((coldPlasmaHarmonicShockProfile.ρₘ t x *
                coldPlasmaHarmonicShockProfile.Vₘ t x ^ 2 / 2 +
              coldPlasmaHarmonicShockProfile.Eₘ t x ^ 2) * deriv (fun s ↦ φ (s, x)) t +
            (coldPlasmaHarmonicShockProfile.ρₘ t x *
              coldPlasmaHarmonicShockProfile.Vₘ t x ^ 3 / 2) *
              deriv (fun y ↦ φ (t, y)) x) =
        ∫ x in (-3 : ℝ)..(coldPlasmaHarmonicShockProfile.Φ t),
          (((1 + Real.sin t ^ 2) / 2 * deriv χ t) * ψ x +
            (Real.cos t ^ 3 / 2 * χ t) * deriv ψ x) := by
      rw [integral_Iio_eq_intervalIntegral (a := -3) (by linarith) fun x hx ↦ by
        simp [hdφ_t, hdφ_x, hψ_zero x (by rw [abs_of_neg (by linarith)]; linarith),
          hdψ_zero_out x (Or.inl hx)]]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [coldPlasmaHarmonicShockProfile_ρₘ, coldPlasmaHarmonicShockProfile_Vₘ,
        coldPlasmaHarmonicShockProfile_Eₘ, hdφ_t, hdφ_x]
      have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
      rw [hcs]; ring
    have htail :
        ∫ x in (-1 : ℝ)..(coldPlasmaHarmonicShockProfile.Φ t),
          (((1 + Real.sin t ^ 2) / 2 * deriv χ t) * ψ x +
            (Real.cos t ^ 3 / 2 * χ t) * deriv ψ x) = 0 := by
      have hc := intervalIntegral.integral_congr (μ := volume)
        (a := -1) (b := coldPlasmaHarmonicShockProfile.Φ t)
        (f := fun x ↦ ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * ψ x +
          (Real.cos t ^ 3 / 2 * χ t) * deriv ψ x)
        (g := fun _ ↦ (0 : ℝ)) (by
          rw [uIcc_of_le (by linarith)]
          intro x hx
          simp [hψ_zero x (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]),
            hdψ_zero_out x (Or.inr hx.1)])
      simpa using hc
    have hii_a : IntervalIntegrable
        (fun x ↦ ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * ψ x +
          (Real.cos t ^ 3 / 2 * χ t) * deriv ψ x) volume (-3) (-1) :=
      (((continuous_const.mul hψc.continuous).add
        (continuous_const.mul (hψc.continuous_deriv le_rfl))).intervalIntegrable _ _)
    have hii_b : IntervalIntegrable
        (fun x ↦ ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * ψ x +
          (Real.cos t ^ 3 / 2 * χ t) * deriv ψ x) volume (-1)
        (coldPlasmaHarmonicShockProfile.Φ t) :=
      (((continuous_const.mul hψc.continuous).add
        (continuous_const.mul (hψc.continuous_deriv le_rfl))).intervalIntegrable _ _)
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals hii_a hii_b, htail, add_zero,
      intervalIntegral.integral_add
        (f := fun x ↦ ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * ψ x)
        (g := fun x ↦ (Real.cos t ^ 3 / 2 * χ t) * deriv ψ x)
        ((continuous_const.mul hψc.continuous).intervalIntegrable _ _)
        ((continuous_const.mul (hψc.continuous_deriv le_rfl)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hftc_ψ : ∫ x in (-3 : ℝ)..(-1 : ℝ), deriv ψ x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -3) (b := -1)
        (f := ψ) (f' := deriv ψ)
        (fun x _ ↦ (hψc.differentiable one_ne_zero).differentiableAt.hasDerivAt)
        ((hψc.continuous_deriv le_rfl).intervalIntegrable _ _),
        hψ_zero (-1) (by norm_num), hψ_zero (-3) (by norm_num), sub_zero]
    rw [hftc_ψ, mul_zero, add_zero]
  have hpr := hprint φ_test
  have hχ0 : χ 0 = 0 := hχ_zero 0 (by norm_num)
  have hφ0 : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦ by simp [φ, hχ0]
  simp only [hφ_coe, coldPlasmaHarmonicShockProfile_Vₚ, coldPlasmaHarmonicShockProfile_Eₚ,
    coldPlasmaHarmonicShockProfile_e, htan0, hφ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, add_zero, zero_mul, MeasureTheory.integral_zero, Real.sin_zero,
    hinner] at hpr
  have hIoi_t :
      (∫ t in Set.Ioi (0 : ℝ),
        ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * (∫ x in (-3 : ℝ)..(-1 : ℝ), ψ x)) =
      (∫ t in (1 / 4 : ℝ)..(7 / 4 : ℝ), (1 + Real.sin t ^ 2) / 2 * deriv χ t) *
        (∫ x in (-3 : ℝ)..(-1 : ℝ), ψ x) := by
    set Cψ : ℝ := ∫ x in (-3 : ℝ)..(-1 : ℝ), ψ x
    have h1 : (∫ t in Set.Ioi (0 : ℝ), ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * Cψ) =
        ∫ t in (0 : ℝ)..(7 / 4 : ℝ), ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * Cψ :=
      integral_Ioi_eq_intervalIntegral (by norm_num) fun t ht ↦ by
        simp [hdχ_zero_out t (Or.inr ht)]
    have hc_g : Continuous (fun t ↦ ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * Cψ) :=
      (((continuous_const.add (Real.continuous_sin.pow 2)).div_const 2).mul
        (hχc.continuous_deriv le_rfl)).mul continuous_const
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
      (hc_g.intervalIntegrable 0 (1 / 4)) (hc_g.intervalIntegrable (1 / 4) (7 / 4))]
    have h0_part :
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * Cψ = 0 := by
      have hc := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 1 / 4)
        (f := fun t ↦ ((1 + Real.sin t ^ 2) / 2 * deriv χ t) * Cψ) (g := fun _ ↦ (0 : ℝ))
        (by rw [uIcc_of_le (by norm_num)]; intro t ht; simp [hdχ_zero_out t (Or.inl ht.2)])
      simpa using hc
    rw [h0_part, zero_add, intervalIntegral.integral_mul_const]
  rw [hIoi_t] at hpr
  have hibp :
      ∫ t in (1 / 4 : ℝ)..(7 / 4 : ℝ),
        (Real.sin t * Real.cos t * χ t + (1 + Real.sin t ^ 2) / 2 * deriv χ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1 / 4) (b := 7 / 4)
      (f := fun t ↦ (1 + Real.sin t ^ 2) / 2 * χ t)
      (f' := fun t ↦ Real.sin t * Real.cos t * χ t + (1 + Real.sin t ^ 2) / 2 * deriv χ t)
      (fun t _ ↦ by
        have hs2 : HasDerivAt (fun s ↦ (1 + Real.sin s ^ 2) / 2)
            (Real.sin t * Real.cos t) t := by
          have hsq : HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t := by
            convert (Real.hasDerivAt_sin t).pow 2 using 1
            ring
          exact (hsq.const_add 1 |>.div_const 2).congr_deriv (by ring)
        exact hs2.mul ((hχc.differentiable one_ne_zero).differentiableAt.hasDerivAt))
      (((Real.continuous_sin.mul Real.continuous_cos |>.mul hχc.continuous).add
        (((continuous_const.add (Real.continuous_sin.pow 2)).div_const 2).mul
          (hχc.continuous_deriv le_rfl))).intervalIntegrable _ _),
      hχ_zero (7 / 4) (by norm_num), hχ_zero (1 / 4) (by norm_num)]
    ring
  rw [intervalIntegral.integral_add
    (f := fun t ↦ Real.sin t * Real.cos t * χ t)
    (g := fun t ↦ (1 + Real.sin t ^ 2) / 2 * deriv χ t)
    ((Real.continuous_sin.mul Real.continuous_cos |>.mul hχc.continuous).intervalIntegrable _ _)
    ((((continuous_const.add (Real.continuous_sin.pow 2)).div_const 2).mul
      (hχc.continuous_deriv le_rfl)).intervalIntegrable _ _)] at hibp
  have hψ_pos : 0 < ∫ x in (-3 : ℝ)..(-1 : ℝ), ψ x := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ ↦ (0 : ℝ)) (g := ψ)
      (by norm_num) continuousOn_const hψc.continuous.continuousOn
      (fun x _ ↦ bψ.nonneg)
      ⟨-2, ⟨by norm_num, by norm_num⟩, by
        have h1 : ψ (-2) = 1 := bψ.one_of_mem_closedBall (by simp [bψ])
        linarith⟩
  have hχ_pos : 0 < ∫ t in (1 / 4 : ℝ)..(7 / 4 : ℝ), Real.sin t * Real.cos t * χ t := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ ↦ (0 : ℝ)) (g := fun t ↦ Real.sin t * Real.cos t * χ t)
      (by norm_num) continuousOn_const
      (Real.continuous_sin.mul Real.continuous_cos |>.mul hχc.continuous).continuousOn
      (fun t ht ↦ by
        by_cases hsupp_χ : |t - 1| < 1 / 2
        · rw [abs_lt] at hsupp_χ
          have hsin : 0 < Real.sin t :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hcos : 0 < Real.cos t :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          exact mul_nonneg (mul_pos hsin hcos).le bχ.nonneg
        · rw [not_lt] at hsupp_χ
          simp [hχ_zero t hsupp_χ])
      ⟨1, ⟨by norm_num, by norm_num⟩, by
        have h1 : χ 1 = 1 := bχ.one_of_mem_closedBall (by simp [bχ])
        have hsin1 : 0 < Real.sin 1 :=
          Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith)
        have hcos1 : 0 < Real.cos 1 :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [h1, mul_one]
        exact mul_pos hsin1 hcos1⟩
  rcases mul_eq_zero.mp hpr with hleft | hright
  · linarith
  · linarith

/-- Existence of an exact full cold-plasma Riemann singular shock solution satisfying
`IsClassicalConservativeSolOnSides` and `IsGeneralizedSingularSol` while refuting the unscaled weak
energy identity `IsPrintedEnergyWeakForm`. -/
theorem exists_fullColdPlasma_generalizedSol_not_printedEnergyWeakForm :
    ∃ P : SingularShockProfile,
      IsClassicalColdPlasmaSol P.ρₘ P.Vₘ P.Eₘ Set.univ ∧
      IsClassicalColdPlasmaSol P.ρₚ P.Vₚ P.Eₚ Set.univ ∧
      IsClassicalConservativeSolOnSides P ∧
      IsGeneralizedSingularSol P ∧
      ¬ IsPrintedEnergyWeakForm P :=
  ⟨coldPlasmaHarmonicShockProfile,
    coldPlasmaHarmonicShockProfile_isFullColdPlasmaSol.1,
    coldPlasmaHarmonicShockProfile_isFullColdPlasmaSol.2,
    coldPlasmaHarmonicShockProfile_isClassical,
    coldPlasmaHarmonicShockProfile_isGeneralizedSingularSol,
    coldPlasmaHarmonicShockProfile_not_printedEnergyWeakForm⟩

end Papers.arxiv_2602_03463
