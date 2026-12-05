module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09508.SquarePartitions
public import TauCeti.Probability.Distributions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Strict Partitions into Squares: `Gamma(1 / 2, 1)` Bridge and Scaling Limit (Example 9, Part 2)

This module formalizes the `Gamma(1 / 2, 1)` survival curve, continuum calibration integrals, and
parameterized loop-iteration and rescaled Young diagram scaling limits of Section 4, Example 9
(, `main.tex`, lines 345–375, Figure 3 `part_square1.png`/`part_square2.png`)
of Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets* (`arXiv:2601.09508v3`), building
on `Papers/arxiv_2601_09508/SquarePartitions.lean`. The discrete calibration asymptotics for
`squareBoltzmannExpectedLength` and `squareBoltzmannExpectedSize` and the linkage of
`squareLambdaBar` and `squareRescaledExpectedYoungDiagram` to those discrete expectations appear in
`Papers/arxiv_2601_09508/SquareCalibration.lean`.

We formalize:
1. **`Gamma(1 / 2, 1)` survival limit shape and canonical `gammaMeasure` / Gaussian bridges**:
   `gammaHalfSurvival`, continuity `continuousOn_gammaHalfSurvival`, tail-integral identity
   `gammaHalfSurvival_eq_integral_Ioi`, canonical measure identity
   `(gammaMeasure (1 / 2) 1).real (Ioi x) = gammaHalfSurvival x`, and Gaussian tail
   change-of-variables `gammaHalfSurvival_eq_two_div_sqrt_pi_mul_integral_gaussian`.
2. **Two-parameter calibration schedules and continuum integrals**: `squareKappa`,
   `squareCalibZ1`, `squareCalibZ2`, `integral_Ioi_sq_mul_exp_neg_mul_sq`,
   `squareCalibZ2_mul_integral_exp_neg_mul_sq`,
   and `squareCalibZ2_mul_integral_sq_mul_exp_neg_mul_sq`.
3. **Expected loop-iteration asymptotics and pointwise `Gamma(1 / 2, 1)` scaling limit**:
   `squareCalibZ2_div_ratio`, `squareLambdaBar_isEquivalent_of_tendsto`,
   `squareLambdaBar_isEquivalent`, `tendsto_squareRescaledExpectedYoungDiagram_of_tendsto`, and
   `tendsto_squareRescaledExpectedYoungDiagram`.

## Main declarations

* `Papers.arxiv_2601_09508.gammaHalfSurvival`,
  `Papers.arxiv_2601_09508.gammaHalfSurvival_eq_integral_Ioi`,
  `Papers.arxiv_2601_09508.gammaHalfSurvival_eq_gammaMeasure_Ioi`,
  `Papers.arxiv_2601_09508.gammaHalfSurvival_eq_two_div_sqrt_pi_mul_integral_gaussian`,
  `Papers.arxiv_2601_09508.continuousOn_gammaHalfSurvival`.
* `Papers.arxiv_2601_09508.gamma_three_halves_eq`,
  `Papers.arxiv_2601_09508.squareKappa`,
  `Papers.arxiv_2601_09508.squareCalibZ1`,
  `Papers.arxiv_2601_09508.squareCalibZ2`,
  `Papers.arxiv_2601_09508.integral_Ioi_sq_mul_exp_neg_mul_sq`,
  `Papers.arxiv_2601_09508.squareCalibZ2_mul_integral_exp_neg_mul_sq`,
  `Papers.arxiv_2601_09508.squareCalibZ2_mul_integral_sq_mul_exp_neg_mul_sq`.
* `Papers.arxiv_2601_09508.squareCalibZ2_div_ratio`,
  `Papers.arxiv_2601_09508.squareLambdaBar_isEquivalent_of_tendsto`,
  `Papers.arxiv_2601_09508.squareLambdaBar_isEquivalent`,
  `Papers.arxiv_2601_09508.tendsto_squareRescaledExpectedYoungDiagram_of_tendsto`,
  `Papers.arxiv_2601_09508.tendsto_squareRescaledExpectedYoungDiagram`.

## Source correspondence

* Section 4, Example 9 (, `main.tex`, lines 345–374) ↔
  `gammaHalfSurvival`, `gammaHalfSurvival_eq_gammaMeasure_Ioi`,
  `gammaHalfSurvival_eq_two_div_sqrt_pi_mul_integral_gaussian`,
  `squareKappa`, `squareCalibZ1`, `squareCalibZ2`,
  `squareCalibZ2_mul_integral_exp_neg_mul_sq`,
  `squareCalibZ2_mul_integral_sq_mul_exp_neg_mul_sq`,
  `squareLambdaBar_isEquivalent_of_tendsto`, `squareLambdaBar_isEquivalent`,
  `tendsto_squareRescaledExpectedYoungDiagram_of_tendsto`,
  `tendsto_squareRescaledExpectedYoungDiagram`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### `Gamma(1 / 2, 1)` survival limit shape and canonical `gammaMeasure` / Gaussian bridges -/

/-- Survival function `1 - (1 / √π) * ∫ u in 0..x, u^(-1/2) * exp(-u)` of `Gamma(1 / 2, 1)`. -/
def gammaHalfSurvival (x : ℝ) : ℝ :=
  1 - (1 / Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..x, u ^ (- (1 / 2 : ℝ)) * Real.exp (-u)

theorem gammaHalfSurvival_def (x : ℝ) :
    gammaHalfSurvival x =
      1 - (1 / Real.sqrt Real.pi) *
        ∫ u in (0 : ℝ)..x, u ^ (- (1 / 2 : ℝ)) * Real.exp (-u) := (rfl)

@[simp, grind =]
theorem gammaHalfSurvival_zero : gammaHalfSurvival 0 = 1 := by
  simp [gammaHalfSurvival_def]

/-- `u ^ (-1/2) * exp (-u)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_rpow_neg_half_mul_exp_neg :
    IntegrableOn (fun u : ℝ ↦ u ^ (- (1 / 2 : ℝ)) * Real.exp (-u)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < 1 / 2)
  have hsub : (1 / 2 : ℝ) - 1 = - (1 / 2 : ℝ) := by norm_num
  rw [hsub] at h
  simpa only [mul_comm] using h

/-- Full `Gamma(1 / 2)` integral on `(0, ∞)` equals `√π`. -/
theorem integral_Ioi_rpow_neg_half_mul_exp_neg :
    ∫ u in Ioi (0 : ℝ), u ^ (- (1 / 2 : ℝ)) * Real.exp (-u) = Real.sqrt Real.pi := by
  have h := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < 1 / 2)
  have hsub : (1 / 2 : ℝ) - 1 = - (1 / 2 : ℝ) := by norm_num
  rw [Real.Gamma_one_half_eq, hsub] at h
  simpa only [mul_comm] using h.symm

/-- For `x ≥ 0`, `gammaHalfSurvival x = (1 / √π) * ∫ u in Ioi x, u^(-1/2) * exp(-u)`. -/
theorem gammaHalfSurvival_eq_integral_Ioi {x : ℝ} (hx : 0 ≤ x) :
    gammaHalfSurvival x =
      (1 / Real.sqrt Real.pi) * ∫ u in Ioi x, u ^ (- (1 / 2 : ℝ)) * Real.exp (-u) := by
  rw [gammaHalfSurvival_def,
    ← intervalIntegral.integral_Ioi_sub_Ioi integrableOn_Ioi_rpow_neg_half_mul_exp_neg hx,
    integral_Ioi_rpow_neg_half_mul_exp_neg]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

/-- For `x ≥ 0`, `gammaHalfSurvival x` coincides with the tail probability
`(gammaMeasure (1 / 2) 1).real (Ioi x)` of `ProbabilityTheory.gammaMeasure` with shape `1 / 2` and
rate `1`. -/
theorem gammaHalfSurvival_eq_gammaMeasure_Ioi {x : ℝ} (hx : 0 ≤ x) :
    (gammaMeasure (1 / 2) 1).real (Ioi x) = gammaHalfSurvival x := by
  have _ : IsProbabilityMeasure (gammaMeasure (1 / 2) 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) one_pos
  rw [← integral_indicator_one measurableSet_Ioi,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (by norm_num) one_pos]
  have hfun : (fun u : ℝ ↦ (1 ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
      u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * u))) •
      (Ioi x).indicator (1 : ℝ → ℝ) u) =
      (Ioi x).indicator (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) *
        (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))) := by
    funext u
    have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [Real.one_rpow, Real.Gamma_one_half_eq, hsub, one_mul]
    by_cases hu : u ∈ Ioi x <;> simp [hu, mul_assoc]
  rw [hfun, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hx), integral_const_mul,
    ← gammaHalfSurvival_eq_integral_Ioi hx]

/-- For `x ≥ 0`, `0 ≤ gammaHalfSurvival x`. -/
theorem gammaHalfSurvival_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gammaHalfSurvival x := by
  rw [← gammaHalfSurvival_eq_gammaMeasure_Ioi hx]; exact measureReal_nonneg

/-- For `x ≥ 0`, `gammaHalfSurvival x ≤ 1`. -/
theorem gammaHalfSurvival_le_one {x : ℝ} (hx : 0 ≤ x) : gammaHalfSurvival x ≤ 1 := by
  rw [gammaHalfSurvival_def]
  have hint : 0 ≤ ∫ u in (0 : ℝ)..x, u ^ (- (1 / 2 : ℝ)) * Real.exp (-u) :=
    intervalIntegral.integral_nonneg hx fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.exp_pos _).le
  linarith [mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg Real.pi)) hint]

/-- `gammaHalfSurvival` is antitone on `[0, ∞)`. -/
theorem gammaHalfSurvival_antitoneOn : AntitoneOn gammaHalfSurvival (Ici 0) := by
  intro x hx y hy hxy
  rw [gammaHalfSurvival_eq_integral_Ioi hx, gammaHalfSurvival_eq_integral_Ioi hy]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_set
    (integrableOn_Ioi_rpow_neg_half_mul_exp_neg.mono_set (Ioi_subset_Ioi hx)) ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg (hx.trans (le_of_lt hu)) _) (Real.exp_pos _).le
  · exact Eventually.of_forall (Ioi_subset_Ioi hxy)

/-- For `x ≥ 0`, changing variables `u = t ^ 2` expresses `gammaHalfSurvival x` as the Gaussian
tail integral `(2 / √π) * ∫ t in Ioi √x, exp(-(t ^ 2))`. -/
theorem gammaHalfSurvival_eq_two_div_sqrt_pi_mul_integral_gaussian {x : ℝ} (hx : 0 ≤ x) :
    gammaHalfSurvival x =
      (2 / Real.sqrt Real.pi) * ∫ t in Ioi (Real.sqrt x), Real.exp (- (t ^ 2)) := by
  have himg : (fun t : ℝ ↦ t ^ 2) '' Ioi (Real.sqrt x) = Ioi x := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hsq : (Real.sqrt x) ^ 2 < t ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg x),
          abs_of_pos (lt_of_le_of_lt (Real.sqrt_nonneg x) ht)]; exact ht)
      rwa [Real.sq_sqrt hx] at hsq
    · intro hu
      exact ⟨Real.sqrt u, Real.sqrt_lt_sqrt hx hu, Real.sq_sqrt (hx.trans hu.le)⟩
  have hinj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioi (Real.sqrt x)) := fun a ha b hb hab ↦ by
    have ha0 : 0 ≤ a := (Real.sqrt_nonneg x).trans (le_of_lt ha)
    have hb0 : 0 ≤ b := (Real.sqrt_nonneg x).trans (le_of_lt hb)
    exact (sq_eq_sq₀ ha0 hb0).mp hab
  have hderiv : ∀ t ∈ Ioi (Real.sqrt x),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * t) (Ioi (Real.sqrt x)) t := fun t _ ↦ by
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ ↦ u ^ (- (1 / 2 : ℝ)) * Real.exp (-u))
  rw [himg] at hchg
  have hcongr : (∫ t in Ioi (Real.sqrt x), |2 * t| •
      ((t ^ 2) ^ (- (1 / 2 : ℝ)) * Real.exp (- (t ^ 2)))) =
      ∫ t in Ioi (Real.sqrt x), 2 * Real.exp (- (t ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_le_of_lt (Real.sqrt_nonneg x) ht
    have hrpow : (t ^ 2) ^ (- (1 / 2 : ℝ)) = t⁻¹ := by
      rw [← Real.rpow_two t, ← Real.rpow_mul ht_pos.le]
      norm_num
      exact Real.rpow_neg_one t
    rw [abs_of_pos (by positivity), smul_eq_mul, hrpow]
    have ht_ne : t ≠ 0 := ht_pos.ne'
    field_simp
  rw [gammaHalfSurvival_eq_integral_Ioi hx, hchg, hcongr, integral_const_mul]
  ring

/-- `gammaHalfSurvival` is continuous on `[0, ∞)`. -/
theorem continuousOn_gammaHalfSurvival : ContinuousOn gammaHalfSurvival (Ici 0) := by
  have hint_all : Integrable (fun t : ℝ ↦ Real.exp (- (t ^ 2))) := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
  let g : ℝ → ℝ := fun x ↦ (2 / Real.sqrt Real.pi) *
    ((∫ t in Ioi (0 : ℝ), Real.exp (- (t ^ 2))) -
      ∫ t in (0 : ℝ)..Real.sqrt x, Real.exp (- (t ^ 2)))
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_const.sub
      ((hint_all.continuous_primitive 0).comp Real.continuous_sqrt))
  refine hg_cont.continuousOn.congr fun x hx ↦ ?_
  rw [gammaHalfSurvival_eq_two_div_sqrt_pi_mul_integral_gaussian hx]
  dsimp [g]
  congr 1
  linarith [intervalIntegral.integral_Ioi_sub_Ioi hint_all.integrableOn (Real.sqrt_nonneg x)]

/-! ### Calibration parameters, continuum integrals, loop asymptotics, and scaling limit -/

/-- Special value `Γ(3 / 2) = √π / 2`. -/
theorem gamma_three_halves_eq : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

/-- Calibration ratio `κ = eM^3 / eN` for strict partitions into squares. -/
def squareKappa (eN eM : ℝ) : ℝ := eM ^ 3 / eN

theorem squareKappa_def (eN eM : ℝ) : squareKappa eN eM = eM ^ 3 / eN := (rfl)

/-- For `0 < eN` and `0 < eM`, `0 < squareKappa eN eM`. -/
theorem squareKappa_pos {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) : 0 < squareKappa eN eM := by
  rw [squareKappa_def]; positivity

/-- Size-calibration parameter `z_1 = exp(-eM / (2 * eN))` for strict partitions into squares. -/
def squareCalibZ1 (eN eM : ℝ) : ℝ := Real.exp (- (eM / (2 * eN)))

theorem squareCalibZ1_def (eN eM : ℝ) : squareCalibZ1 eN eM = Real.exp (- (eM / (2 * eN))) := (rfl)

/-- `0 < squareCalibZ1 eN eM`. -/
theorem squareCalibZ1_pos (eN eM : ℝ) : 0 < squareCalibZ1 eN eM := Real.exp_pos _

/-- For `0 < eN` and `0 < eM`, `squareCalibZ1 eN eM < 1`. -/
theorem squareCalibZ1_lt_one {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) :
    squareCalibZ1 eN eM < 1 := by
  rw [squareCalibZ1_def, Real.exp_lt_one_iff, neg_lt_zero]; positivity

/-- Length-calibration parameter `z_2 = √(κ / 2) / Γ(3 / 2)` for strict partitions into squares. -/
def squareCalibZ2 (eN eM : ℝ) : ℝ := Real.sqrt (squareKappa eN eM / 2) / Real.Gamma (3 / 2)

theorem squareCalibZ2_def (eN eM : ℝ) :
    squareCalibZ2 eN eM = Real.sqrt (squareKappa eN eM / 2) / Real.Gamma (3 / 2) := (rfl)

/-- For `0 < eN` and `0 < eM`, `0 < squareCalibZ2 eN eM`. -/
theorem squareCalibZ2_pos {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) : 0 < squareCalibZ2 eN eM := by
  rw [squareCalibZ2_def]
  exact div_pos (Real.sqrt_pos.mpr (div_pos (squareKappa_pos heN heM) two_pos))
    (by rw [gamma_three_halves_eq]; positivity)

private lemma integral_Ioi_exp_neg_mul_sq (α : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-α * t ^ 2) = Real.Gamma (3 / 2) / Real.sqrt α := by
  rw [integral_gaussian_Ioi α, gamma_three_halves_eq, Real.sqrt_div Real.pi_pos.le, div_right_comm]

/-- For `α > 0`, `∫ t in Ioi 0, t^2 * exp(-α * t^2) = Γ(3 / 2) / (2 * α * √α)`. -/
theorem integral_Ioi_sq_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-α * t ^ 2) =
      Real.Gamma (3 / 2) / (2 * α * Real.sqrt α) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := α)
    two_pos (by norm_num) hα
  have hcongr : (∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-α * t ^ 2)) =
      ∫ t in Ioi (0 : ℝ), t ^ (2 : ℝ) * Real.exp (-α * t ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  rw [hcongr, h]
  have hexp : (- ((2 : ℝ) + 1) / 2 : ℝ) = - (1 + (1 / 2 : ℝ)) := by norm_num
  have hgam : (((2 : ℝ) + 1) / 2 : ℝ) = 3 / 2 := by norm_num
  rw [hexp, hgam, Real.rpow_neg hα.le, Real.rpow_add hα, Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp

/-- Continuum expected-length calibration integral:
`squareCalibZ2 eN eM * ∫_0^∞ exp(-(eM / (2 * eN)) * t^2) dt = eM`. -/
theorem squareCalibZ2_mul_integral_exp_neg_mul_sq {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) :
    squareCalibZ2 eN eM * ∫ t in Ioi (0 : ℝ), Real.exp (- (eM / (2 * eN)) * t ^ 2) = eM := by
  have hα : 0 < eM / (2 * eN) := by positivity
  rw [integral_Ioi_exp_neg_mul_sq (eM / (2 * eN)), squareCalibZ2_def, squareKappa_def]
  have hgam : Real.Gamma (3 / 2) ≠ 0 := by rw [gamma_three_halves_eq]; positivity
  have hkap : eM ^ 3 / eN / 2 = eM ^ 2 * (eM / (2 * eN)) := by field_simp
  rw [hkap, Real.sqrt_mul (sq_nonneg eM), Real.sqrt_sq heM.le]
  have hsqα : Real.sqrt (eM / (2 * eN)) ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  field_simp

/-- Continuum expected-size calibration integral:
`squareCalibZ2 eN eM * ∫_0^∞ t^2 * exp(-(eM / (2 * eN)) * t^2) dt = eN`. -/
theorem squareCalibZ2_mul_integral_sq_mul_exp_neg_mul_sq {eN eM : ℝ}
    (heN : 0 < eN) (heM : 0 < eM) :
    squareCalibZ2 eN eM * ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (- (eM / (2 * eN)) * t ^ 2) =
      eN := by
  have hα : 0 < eM / (2 * eN) := by positivity
  rw [integral_Ioi_sq_mul_exp_neg_mul_sq hα, squareCalibZ2_def, squareKappa_def]
  have hgam : Real.Gamma (3 / 2) ≠ 0 := by rw [gamma_three_halves_eq]; positivity
  have hkap : eM ^ 3 / eN / 2 = eM ^ 2 * (eM / (2 * eN)) := by field_simp
  rw [hkap, Real.sqrt_mul (sq_nonneg eM), Real.sqrt_sq heM.le]
  have hsqα : Real.sqrt (eM / (2 * eN)) ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  field_simp

/-- Algebraic ratio identity `squareCalibZ2 eN eM / (eM / (2 * eN)) = √(2 * eN * eM) / Γ(3 / 2)`. -/
theorem squareCalibZ2_div_ratio {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) :
    squareCalibZ2 eN eM / (eM / (2 * eN)) =
      Real.sqrt (2 * eN * eM) / Real.Gamma (3 / 2) := by
  rw [squareCalibZ2_def, squareKappa_def]
  have hratio : 0 < eM / (2 * eN) := by positivity
  have h1 : Real.sqrt (eM ^ 3 / eN / 2) / Real.Gamma (3 / 2) / (eM / (2 * eN)) =
      (Real.sqrt (eM ^ 3 / eN / 2) / Real.sqrt ((eM / (2 * eN)) ^ 2)) / Real.Gamma (3 / 2) := by
    rw [Real.sqrt_sq hratio.le, div_right_comm]
  rw [h1, ← Real.sqrt_div (by positivity)]
  congr 2
  field_simp

/-- Along any filter where `0 < eN x`, `0 < eM x`, and `eM x / (2 * eN x) → 0`, the expected loop
iteration count satisfies `λ̄ = z_2 / (1 - z_1) ~ √(2 * eN * eM) / Γ(3 / 2)`. -/
theorem squareLambdaBar_isEquivalent_of_tendsto {α : Type*} {l : Filter α} {eN eM : α → ℝ}
    (heN : ∀ᶠ x in l, 0 < eN x) (heM : ∀ᶠ x in l, 0 < eM x)
    (hratio : Tendsto (fun x ↦ eM x / (2 * eN x)) l (𝓝 0)) :
    (fun x ↦ squareLambdaBar (squareCalibZ1 (eN x) (eM x)) (squareCalibZ2 (eN x) (eM x))) ~[l]
      fun x ↦ Real.sqrt (2 * eN x * eM x) / Real.Gamma (3 / 2) := by
  have hgnz : ∀ᶠ x in l, eM x / (2 * eN x) ≠ 0 :=
    (heN.and heM).mono fun _ ⟨hN, hM⟩ ↦ by positivity
  have h1 := isEquivalent_one_sub_exp_neg hratio hgnz
  have h2 : (fun x ↦ squareLambdaBar (squareCalibZ1 (eN x) (eM x))
      (squareCalibZ2 (eN x) (eM x))) ~[l]
      fun x ↦ squareCalibZ2 (eN x) (eM x) / (eM x / (2 * eN x)) := by
    refine (IsEquivalent.refl.div h1).congr_left ?_
    exact Eventually.of_forall fun x ↦ by dsimp; rw [squareLambdaBar_def, squareCalibZ1_def]
  exact h2.congr_right ((heN.and heM).mono fun _ ⟨hN, hM⟩ ↦ squareCalibZ2_div_ratio hN hM)

/-- For fixed `eM > 0`, as `eN → ∞`, `λ̄ ~ √(2 * eN * eM) / Γ(3 / 2)`. -/
theorem squareLambdaBar_isEquivalent {eM : ℝ} (heM : 0 < eM) :
    (fun eN : ℝ ↦ squareLambdaBar (squareCalibZ1 eN eM) (squareCalibZ2 eN eM)) ~[atTop]
      fun eN ↦ Real.sqrt (2 * eN * eM) / Real.Gamma (3 / 2) := by
  refine squareLambdaBar_isEquivalent_of_tendsto (eventually_gt_atTop 0)
    (Eventually.of_forall fun _ ↦ heM) ?_
  have h2 : Tendsto (fun eN : ℝ ↦ (2 * eN)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop two_pos tendsto_id)
  simpa [Function.comp_def, div_eq_mul_inv] using (tendsto_const_nhds (x := eM)).mul h2

private lemma summable_gaussian_step {h : ℝ} (hh : 0 < h) (m : ℕ) :
    Summable (fun j : ℕ ↦ h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2))) := by
  have hgeom : Summable (fun j : ℕ ↦ h * (Real.exp (-(h ^ 2))) ^ j) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hh)))).mul_left h
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hj_le : (j : ℝ) ≤ (((m + j : ℕ) : ℝ)) ^ 2 := by
    have hnat : j ≤ (m + j) ^ 2 :=
      (Nat.le_add_left j m).trans (Nat.le_self_pow two_ne_zero (m + j))
    exact_mod_cast hnat
  nlinarith [sq_nonneg h]

private lemma gaussian_riemann_tail_bounds {h : ℝ} (hh : 0 < h) (m : ℕ) :
    (∫ t in Ioi ((m : ℝ) * h), Real.exp (- (t ^ 2))) ≤
        (∑' j : ℕ, h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2))) ∧
      (∑' j : ℕ, h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2))) ≤
        h + ∫ t in Ioi ((m : ℝ) * h), Real.exp (- (t ^ 2)) := by
  let s : ℕ → Set ℝ := fun j ↦
    Ioc (((m + j : ℕ) : ℝ) * h) (((m + j + 1 : ℕ) : ℝ) * h)
  have hs_meas : ∀ j : ℕ, MeasurableSet (s j) := fun _ ↦ measurableSet_Ioc
  have hs_disj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
      have hle : ((m + i + 1 : ℕ) : ℝ) * h ≤ ((m + j : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m + i + 1 ≤ m + j)) hh.le
      linarith [hti.2, htj.1]
    · refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
      have hle : ((m + j + 1 : ℕ) : ℝ) * h ≤ ((m + i : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m + j + 1 ≤ m + i)) hh.le
      linarith [hti.1, htj.2]
  have hs_union : (⋃ j : ℕ, s j) = Ioi ((m : ℝ) * h) := by
    ext t
    simp only [mem_iUnion, mem_Ioc, mem_Ioi, s]
    constructor
    · rintro ⟨j, hj1, _⟩
      have hm_le : (m : ℝ) * h ≤ ((m + j : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right m j) hh.le
      linarith
    · intro ht
      have hdiv_pos : 0 < t / h - (m : ℝ) := by
        have hlt : (m : ℝ) < t / h := (lt_div_iff₀ hh).mpr ht
        linarith
      let j : ℕ := Nat.ceil (t / h - (m : ℝ)) - 1
      have hceil_pos : 1 ≤ Nat.ceil (t / h - (m : ℝ)) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
      refine ⟨j, ?_, ?_⟩
      · have hj_lt : (j : ℝ) < t / h - (m : ℝ) := by
          by_cases h0 : Nat.ceil (t / h - (m : ℝ)) = 1
          · simp [j, h0, hdiv_pos]
          · have hk : 1 ≤ j := by omega
            by_contra hge
            push Not at hge
            have hle_ceil : Nat.ceil (t / h - (m : ℝ)) ≤ j := Nat.ceil_le.mpr hge
            omega
        have h1 : ((m : ℝ) + (j : ℝ)) * h < t := (lt_div_iff₀ hh).mp (by linarith)
        simpa [Nat.cast_add] using h1
      · have hj1_eq : j + 1 = Nat.ceil (t / h - (m : ℝ)) := Nat.sub_add_cancel hceil_pos
        have hle : t / h - (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          rw [hj1_eq]; exact Nat.le_ceil _
        have h2 : t ≤ ((m : ℝ) + ((j + 1 : ℕ) : ℝ)) * h := (div_le_iff₀ hh).mp (by linarith)
        simpa [Nat.cast_add, add_assoc] using h2
  have hint_all : Integrable (fun t : ℝ ↦ Real.exp (- (t ^ 2))) := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
  have hhasSum_int : HasSum (fun j : ℕ ↦ ∫ t in s j, Real.exp (- (t ^ 2)))
      (∫ t in Ioi ((m : ℝ) * h), Real.exp (- (t ^ 2))) := by
    rw [← hs_union]
    exact hasSum_integral_iUnion hs_meas hs_disj hint_all.integrableOn
  have hstep := summable_gaussian_step hh m
  have hbox (j : ℕ) :
      h * Real.exp (- ((((m + j + 1 : ℕ) : ℝ) * h) ^ 2)) ≤
          ∫ t in s j, Real.exp (- (t ^ 2)) ∧
        (∫ t in s j, Real.exp (- (t ^ 2))) ≤
          h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2)) := by
    have hlen : volume.real (s j) = h := by
      dsimp [s]
      rw [Real.volume_real_Ioc_of_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hh.le)]
      push_cast; ring
    have hlow : (∫ _t in s j, Real.exp (- ((((m + j + 1 : ℕ) : ℝ) * h) ^ 2))) ≤
        ∫ t in s j, Real.exp (- (t ^ 2)) := by
      refine setIntegral_mono_on (integrableOn_const (by dsimp [s]; exact measure_Ioc_lt_top.ne))
        hint_all.integrableOn (hs_meas j) fun t ht ↦ Real.exp_le_exp.mpr (neg_le_neg
          (pow_le_pow_left₀ (le_trans (by positivity) ht.1.le) ht.2 2))
    have hhigh : (∫ t in s j, Real.exp (- (t ^ 2))) ≤
        ∫ _t in s j, Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2)) := by
      refine setIntegral_mono_on hint_all.integrableOn
        (integrableOn_const (by dsimp [s]; exact measure_Ioc_lt_top.ne)) (hs_meas j) fun t ht ↦
          Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (by positivity) ht.1.le 2))
    rw [setIntegral_const, smul_eq_mul, hlen] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  constructor
  · rw [← hhasSum_int.tsum_eq]
    exact hhasSum_int.summable.tsum_le_tsum (fun j ↦ (hbox j).2) hstep
  · rw [← Summable.sum_add_tsum_nat_add 1 hstep, Finset.sum_range_one]
    have h0 : h * Real.exp (- ((((m + 0 : ℕ) : ℝ) * h) ^ 2)) ≤ h :=
      mul_le_of_le_one_right hh.le
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((m + 0 : ℕ) : ℝ) * h)]))
    have htail : (∑' j : ℕ, h * Real.exp (- ((((m + (j + 1) : ℕ) : ℝ) * h) ^ 2))) ≤
        ∫ t in Ioi ((m : ℝ) * h), Real.exp (- (t ^ 2)) := by
      rw [← hhasSum_int.tsum_eq]
      refine (hstep.comp_injective (add_left_injective 1)).tsum_le_tsum (fun j ↦ ?_)
        hhasSum_int.summable
      simpa [Nat.add_assoc] using (hbox j).1
    linarith

private lemma squareCalib_scale_eq {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) :
    (1 / eM) * squareCalibZ2 eN eM =
      (2 / Real.sqrt Real.pi) * Real.sqrt (eM / (2 * eN)) := by
  rw [squareCalibZ2_def, squareKappa_def, gamma_three_halves_eq]
  have hkap : eM ^ 3 / eN / 2 = eM ^ 2 * (eM / (2 * eN)) := by field_simp
  rw [hkap, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq heM.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hm_ne : eM ≠ 0 := heM.ne'
  field_simp

private lemma squareCalibZ1_pow_eq_exp_neg {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) (k : ℕ) :
    (squareCalibZ1 eN eM) ^ (k ^ 2) =
      Real.exp (- (((k : ℝ) * Real.sqrt (eM / (2 * eN))) ^ 2)) := by
  rw [squareCalibZ1_def, ← Real.exp_nat_mul]
  congr 1
  rw [Nat.cast_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma summable_squareRescaledTerm {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) (x : ℝ) :
    Summable (fun k : ℕ ↦ (1 / eM) *
      if 2 * eN * x / eM ≤ ((k ^ 2 : ℕ) : ℝ) then
        squareCalibZ2 eN eM * (squareCalibZ1 eN eM) ^ (k ^ 2) /
          (1 + squareCalibZ2 eN eM * (squareCalibZ1 eN eM) ^ (k ^ 2)) else 0) := by
  have hz1_0 : 0 < squareCalibZ1 eN eM := squareCalibZ1_pos eN eM
  have hz1_1 : squareCalibZ1 eN eM < 1 := squareCalibZ1_lt_one heN heM
  have hz2_pos : 0 < squareCalibZ2 eN eM := squareCalibZ2_pos heN heM
  refine (((summable_geometric_of_lt_one hz1_0.le hz1_1).mul_left
    (squareCalibZ2 eN eM)).mul_left (1 / eM)).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdiv_le : squareCalibZ2 eN eM * (squareCalibZ1 eN eM) ^ (k ^ 2) /
        (1 + squareCalibZ2 eN eM * (squareCalibZ1 eN eM) ^ (k ^ 2)) ≤
        squareCalibZ2 eN eM * (squareCalibZ1 eN eM) ^ (k ^ 2) :=
      div_le_self (by positivity) (by linarith [mul_pos hz2_pos (pow_pos hz1_0 (k ^ 2))])
    exact hdiv_le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz1_0.le hz1_1.le (Nat.le_self_pow two_ne_zero k)) hz2_pos.le)
  · rw [mul_zero]
    exact mul_nonneg (div_nonneg zero_le_one heM.le)
      (mul_nonneg hz2_pos.le (pow_nonneg hz1_0.le k))

private lemma squareRescaledExpectedYoungDiagram_eq_tsum_tail {eN eM x : ℝ}
    (heN : 0 < eN) (heM : 0 < eM) (hx : 0 ≤ x) :
    squareRescaledExpectedYoungDiagram eN eM (squareCalibZ1 eN eM) (squareCalibZ2 eN eM) x =
      ∑' j : ℕ, (1 / eM) *
        (squareCalibZ2 eN eM *
          (squareCalibZ1 eN eM) ^
            ((Nat.ceil (Real.sqrt x / Real.sqrt (eM / (2 * eN))) + j) ^ 2) /
          (1 + squareCalibZ2 eN eM *
            (squareCalibZ1 eN eM) ^
              ((Nat.ceil (Real.sqrt x / Real.sqrt (eM / (2 * eN))) + j) ^ 2))) := by
  let h : ℝ := Real.sqrt (eM / (2 * eN))
  let m : ℕ := Nat.ceil (Real.sqrt x / h)
  have hhi : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hiff (k : ℕ) : 2 * eN * x / eM ≤ ((k ^ 2 : ℕ) : ℝ) ↔ m ≤ k := by
    have hsq_h : h ^ 2 = eM / (2 * eN) := Real.sq_sqrt (by positivity)
    have hlhs : 2 * eN * x / eM = (Real.sqrt x / h) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hx, hsq_h]; field_simp
    rw [hlhs, Nat.cast_pow,
      sq_le_sq₀ (div_nonneg (Real.sqrt_nonneg x) hhi.le) (Nat.cast_nonneg k), Nat.ceil_le]
  let term : ℕ → ℝ := fun k ↦ (1 / eM) *
    if 2 * eN * x / eM ≤ ((k ^ 2 : ℕ) : ℝ) then
      squareCalibZ2 eN eM * (squareCalibZ1 eN eM) ^ (k ^ 2) /
        (1 + squareCalibZ2 eN eM * (squareCalibZ1 eN eM) ^ (k ^ 2)) else 0
  have hterm_sum : Summable term := summable_squareRescaledTerm heN heM x
  rw [squareRescaledExpectedYoungDiagram_def, squareExpectedYoungDiagram_def, ← tsum_mul_left]
  change ∑' k : ℕ, term k = _
  rw [← Summable.sum_add_tsum_nat_add m hterm_sum]
  have hfin0 : ∑ k ∈ Finset.range m, term k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hnot : ¬ (2 * eN * x / eM ≤ ((k ^ 2 : ℕ) : ℝ)) := fun hle ↦ hk.not_ge ((hiff k).mp hle)
    dsimp [term]
    split_ifs
    exact mul_zero _
  rw [hfin0, zero_add]
  refine tsum_congr fun j ↦ ?_
  have hle : 2 * eN * x / eM ≤ (((j + m) ^ 2 : ℕ) : ℝ) :=
    (hiff (j + m)).mpr (Nat.le_add_left m j)
  dsimp [term]
  rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hle), Nat.add_comm j m]

private lemma squareRescaled_tail_bounds {eN eM x : ℝ} (heN : 0 < eN) (heM : 0 < eM) (hx : 0 ≤ x) :
    (1 / (1 + squareCalibZ2 eN eM)) * ((2 / Real.sqrt Real.pi) *
        ∫ t in Ioi ((Nat.ceil (Real.sqrt x / Real.sqrt (eM / (2 * eN))) : ℝ) *
          Real.sqrt (eM / (2 * eN))), Real.exp (- (t ^ 2))) ≤
      squareRescaledExpectedYoungDiagram eN eM (squareCalibZ1 eN eM) (squareCalibZ2 eN eM) x ∧
      squareRescaledExpectedYoungDiagram eN eM (squareCalibZ1 eN eM) (squareCalibZ2 eN eM) x ≤
        (2 / Real.sqrt Real.pi) * (Real.sqrt (eM / (2 * eN)) +
          ∫ t in Ioi ((Nat.ceil (Real.sqrt x / Real.sqrt (eM / (2 * eN))) : ℝ) *
            Real.sqrt (eM / (2 * eN))), Real.exp (- (t ^ 2))) := by
  let h : ℝ := Real.sqrt (eM / (2 * eN))
  let m : ℕ := Nat.ceil (Real.sqrt x / h)
  let z2 : ℝ := squareCalibZ2 eN eM
  let cpi : ℝ := 2 / Real.sqrt Real.pi
  have hhi : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hcpi_pos : 0 < cpi := by dsimp [cpi]; positivity
  have hz1_0 : 0 < squareCalibZ1 eN eM := squareCalibZ1_pos eN eM
  have hz1_1 : squareCalibZ1 eN eM < 1 := squareCalibZ1_lt_one heN heM
  have hz2_pos : 0 < z2 := squareCalibZ2_pos heN heM
  have hscale : (1 / eM) * z2 = cpi * h := squareCalib_scale_eq heN heM
  have hterm_le (j : ℕ) :
      (1 / eM) * (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) /
          (1 + z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2))) ≤
        cpi * (h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2))) := by
    have hpow := squareCalibZ1_pow_eq_exp_neg heN heM (m + j)
    have hle1 : z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) /
        (1 + z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2)) ≤
        z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) :=
      div_le_self (by positivity) (by linarith [mul_pos hz2_pos (pow_pos hz1_0 ((m + j) ^ 2))])
    calc
      (1 / eM) * (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) /
          (1 + z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2)))
          ≤ (1 / eM) * (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = cpi * (h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2))) := by
        rw [← mul_assoc, hscale]; dsimp [h]; rw [← hpow]; ring
  have hactual_sum : Summable (fun j : ℕ ↦ (1 / eM) *
      (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) /
        (1 + z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2)))) :=
    ((summable_gaussian_step hhi m).mul_left cpi).of_nonneg_of_le
      (fun j ↦ by positivity) hterm_le
  rw [squareRescaledExpectedYoungDiagram_eq_tsum_tail heN heM hx]
  constructor
  · have hstep_sum := ((summable_gaussian_step hhi m).mul_left cpi).mul_left (1 / (1 + z2))
    calc
      (1 / (1 + z2)) * (cpi * ∫ t in Ioi ((m : ℝ) * h), Real.exp (- (t ^ 2)))
          ≤ (1 / (1 + z2)) *
              (cpi * ∑' j : ℕ, h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (gaussian_riemann_tail_bounds hhi m).1 hcpi_pos.le)
          (by positivity)
      _ = ∑' j : ℕ, (1 / (1 + z2)) *
            (cpi * (h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2)))) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
      _ ≤ ∑' j : ℕ, (1 / eM) *
            (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) /
              (1 + z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2))) := by
        refine hstep_sum.tsum_le_tsum (fun j ↦ ?_) hactual_sum
        have hpow := squareCalibZ1_pow_eq_exp_neg heN heM (m + j)
        have hden_le : 1 + z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) ≤ 1 + z2 :=
          add_le_add_right
            (mul_le_of_le_one_right hz2_pos.le (pow_le_one₀ hz1_0.le hz1_1.le)) 1
        have hnum_eq : cpi * (h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2))) =
            (1 / eM) * (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2)) := by
          rw [← mul_assoc, ← hscale]; dsimp [h]; rw [← hpow]; ring
        rw [hnum_eq]
        calc
          (1 / (1 + z2)) * ((1 / eM) * (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2)))
              = (1 / eM) * (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) / (1 + z2)) := by ring
          _ ≤ (1 / eM) * (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) /
                (1 + z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity)
              (by linarith [mul_pos hz2_pos (pow_pos hz1_0 ((m + j) ^ 2))]) hden_le
  · calc
      ∑' j : ℕ, (1 / eM) * (z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2) /
          (1 + z2 * (squareCalibZ1 eN eM) ^ ((m + j) ^ 2)))
          ≤ ∑' j : ℕ, cpi * (h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2))) :=
        hactual_sum.tsum_le_tsum hterm_le ((summable_gaussian_step hhi m).mul_left cpi)
      _ = cpi * ∑' j : ℕ, h * Real.exp (- ((((m + j : ℕ) : ℝ) * h) ^ 2)) := tsum_mul_left
      _ ≤ cpi * (h + ∫ t in Ioi ((m : ℝ) * h), Real.exp (- (t ^ 2))) :=
        mul_le_mul_of_nonneg_left (gaussian_riemann_tail_bounds hhi m).2 hcpi_pos.le

/-- Along any filter where `0 < eN`, `0 < eM`, `eM / (2 * eN) → 0`, and `squareKappa eN eM → 0`,
the calibrated rescaled expected Young diagram of strict partitions into squares converges
pointwise on `[0, ∞)` to `gammaHalfSurvival x`. -/
theorem tendsto_squareRescaledExpectedYoungDiagram_of_tendsto {α : Type*} {l : Filter α}
    {eN eM : α → ℝ} (heN : ∀ᶠ i in l, 0 < eN i) (heM : ∀ᶠ i in l, 0 < eM i)
    (hratio : Tendsto (fun i ↦ eM i / (2 * eN i)) l (𝓝 0))
    (hkappa : Tendsto (fun i ↦ squareKappa (eN i) (eM i)) l (𝓝 0)) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i ↦
      squareRescaledExpectedYoungDiagram (eN i) (eM i)
        (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x)
      l (𝓝 (gammaHalfSurvival x)) := by
  let h : α → ℝ := fun i ↦ Real.sqrt (eM i / (2 * eN i))
  let m : α → ℕ := fun i ↦ Nat.ceil (Real.sqrt x / h i)
  let z2 : α → ℝ := fun i ↦ squareCalibZ2 (eN i) (eM i)
  have hh0 : Tendsto h l (𝓝 0) := by
    simpa [h, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hratio
  have hz2_0 : Tendsto z2 l (𝓝 0) := by
    have hk2 : Tendsto (fun i ↦ squareKappa (eN i) (eM i) / 2) l (𝓝 0) := by
      simpa using hkappa.div_const (2 : ℝ)
    simpa [z2, squareCalibZ2_def, Function.comp_def] using
      ((Real.continuous_sqrt.tendsto 0).comp hk2).div_const (Real.Gamma (3 / 2))
  have hmh_lim : Tendsto (fun i ↦ (m i : ℝ) * h i) l (𝓝 (Real.sqrt x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := Real.sqrt x)).add hh0) ?_ ?_
    · refine (heN.and heM).mono fun i ⟨hN, hM⟩ ↦ ?_
      have hhi : 0 < h i := Real.sqrt_pos.mpr (by positivity)
      exact (div_le_iff₀ hhi).mp (Nat.le_ceil _)
    · refine (heN.and heM).mono fun i ⟨hN, hM⟩ ↦ ?_
      have hhi : 0 < h i := Real.sqrt_pos.mpr (by positivity)
      have hlt := (Nat.ceil_lt_add_one (div_nonneg (Real.sqrt_nonneg x) hhi.le)).le
      have hmul := mul_le_mul_of_nonneg_right hlt hhi.le
      rwa [add_mul, div_mul_cancel₀ _ hhi.ne', one_mul] at hmul
  have hint_all : Integrable (fun t : ℝ ↦ Real.exp (- (t ^ 2))) := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
  have hIoi (a : ℝ) (ha : 0 ≤ a) :
      (∫ t in Ioi (0 : ℝ), Real.exp (- (t ^ 2))) -
        (∫ t in (0 : ℝ)..a, Real.exp (- (t ^ 2))) =
        ∫ t in Ioi a, Real.exp (- (t ^ 2)) := by
    linarith [intervalIntegral.integral_Ioi_sub_Ioi hint_all.integrableOn ha]
  have htail_lim : Tendsto (fun i ↦ ∫ t in Ioi ((m i : ℝ) * h i), Real.exp (- (t ^ 2))) l
      (𝓝 (∫ t in Ioi (Real.sqrt x), Real.exp (- (t ^ 2)))) := by
    have hprim_cont : Continuous (fun a : ℝ ↦
        (∫ t in Ioi (0 : ℝ), Real.exp (- (t ^ 2))) -
          ∫ t in (0 : ℝ)..a, Real.exp (- (t ^ 2))) :=
      continuous_const.sub (hint_all.continuous_primitive 0)
    have hcomp := (hprim_cont.tendsto (Real.sqrt x)).comp hmh_lim
    rw [hIoi (Real.sqrt x) (Real.sqrt_nonneg x)] at hcomp
    refine hcomp.congr' ((heN.and heM).mono fun i _ ↦ ?_)
    exact hIoi ((m i : ℝ) * h i) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  let cpi : ℝ := 2 / Real.sqrt Real.pi
  have hlow_lim : Tendsto (fun i ↦
      (1 / (1 + z2 i)) * (cpi * ∫ t in Ioi ((m i : ℝ) * h i), Real.exp (- (t ^ 2))))
      l (𝓝 (gammaHalfSurvival x)) := by
    have h1 : Tendsto (fun i ↦ 1 / (1 + z2 i)) l (𝓝 1) := by
      have had := (tendsto_const_nhds (x := (1 : ℝ))).add hz2_0
      rw [add_zero] at had
      simpa [one_div] using had.inv₀ one_ne_zero
    have h2 := h1.mul ((tendsto_const_nhds (x := cpi)).mul htail_lim)
    rwa [one_mul, ← gammaHalfSurvival_eq_two_div_sqrt_pi_mul_integral_gaussian hx] at h2
  have hhigh_lim : Tendsto (fun i ↦
      cpi * (h i + ∫ t in Ioi ((m i : ℝ) * h i), Real.exp (- (t ^ 2))))
      l (𝓝 (gammaHalfSurvival x)) := by
    have hsum := hh0.add htail_lim
    rw [zero_add] at hsum
    have h2 := (tendsto_const_nhds (x := cpi)).mul hsum
    rwa [← gammaHalfSurvival_eq_two_div_sqrt_pi_mul_integral_gaussian hx] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
    ((heN.and heM).mono fun i ⟨hN, hM⟩ ↦ (squareRescaled_tail_bounds hN hM hx).1)
    ((heN.and heM).mono fun i ⟨hN, hM⟩ ↦ (squareRescaled_tail_bounds hN hM hx).2)

/-- For fixed `eM > 0`, as `eN → ∞`, the calibrated rescaled expected Young diagram of strict
partitions into squares converges pointwise on `[0, ∞)` to `gammaHalfSurvival x`. -/
theorem tendsto_squareRescaledExpectedYoungDiagram {eM x : ℝ} (heM : 0 < eM) (hx : 0 ≤ x) :
    Tendsto (fun eN : ℝ ↦
      squareRescaledExpectedYoungDiagram eN eM
        (squareCalibZ1 eN eM) (squareCalibZ2 eN eM) x)
      atTop (𝓝 (gammaHalfSurvival x)) := by
  refine tendsto_squareRescaledExpectedYoungDiagram_of_tendsto (eventually_gt_atTop 0)
    (Eventually.of_forall fun _ ↦ heM) ?_ ?_ hx
  · have h2 : Tendsto (fun eN : ℝ ↦ (2 * eN)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop two_pos tendsto_id)
    simpa [Function.comp_def, div_eq_mul_inv] using (tendsto_const_nhds (x := eM)).mul h2
  · simpa [squareKappa_def, div_eq_mul_inv] using
      (tendsto_const_nhds (x := eM ^ 3)).mul tendsto_inv_atTop_zero

end Papers.arxiv_2601_09508
