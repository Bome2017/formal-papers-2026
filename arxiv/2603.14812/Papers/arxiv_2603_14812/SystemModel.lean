module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueshan Lin, Wei Feng, Yunfei Chen, Yongxu
   Zhu, Ning Ge, Shi Jin, "Latency-Constrained Resource Synergization for Mission-Oriented 6G
   Non-Terrestrial Networks", arXiv:2603.14812 (v1), https://arxiv.org/abs/2603.14812v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EIH-Empowered 6G Non-Terrestrial Network System Model

Formalizes the air-to-ground channel geometry, large-scale path-loss and Rayleigh ergodic rate
expressions, and the five-regime piecewise data-flow upload latency and storage model for an
edge information hub (EIH)-equipped UAV in a mission-oriented 6G non-terrestrial network.

## Main declarations

- `userDistance`, `elevationAngle`, `losProbability`, `largeScaleGain`, `rayleighErgodicCoeff`,
  `rayleighErgodicCoeff_pos`, `ergodicRate`, `ergodicRateInv`, `userErgodicRate`: air-to-ground
  geometry, LoS probability, large-scale channel gain, Rayleigh ergodic coefficient integrability
  and positivity, and ergodic user-EIH transmission rate with explicit inverse.
- `FlowCond1`, `FlowCond2`, `FlowCond3`, `FlowCond4`, `FlowCond5`: the five operating regimes
  partitioning concurrent communication and computing data flows.
- `uploadLatency`, `minStorage`: piecewise overall uploading latency (in `ℝ≥0∞`) and minimum
  required EIH storage buffer size.

## Source correspondence

- `Manuscript.tex` (`arXiv:2603.14812v1`), Section III:
  Equations `(3)`–`(6)`, Figure `fig data flow`, and Table `T_u V_u` (Conditions 1–5).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_14812

open scoped ENNReal
open MeasureTheory Set

/-! ### Air-to-Ground Channel Geometry and Ergodic Rate -/

/-- Three-dimensional Euclidean distance `d_u` between ground sensor `(hux, huy, 0)` and the
EIH-equipped UAV at `(hx, hy, H)`. -/
noncomputable def userDistance (hx hy hux huy H : ℝ) : ℝ :=
  Real.sqrt ((hx - hux) ^ 2 + (hy - huy) ^ 2 + H ^ 2)

/-- Unfolding lemma for `userDistance`. -/
theorem userDistance_def (hx hy hux huy H : ℝ) :
    userDistance hx hy hux huy H = Real.sqrt ((hx - hux) ^ 2 + (hy - huy) ^ 2 + H ^ 2) :=
  rfl

/-- `userDistance` is strictly positive whenever the UAV altitude `H` is positive. -/
theorem userDistance_pos {hx hy hux huy H : ℝ} (hH : 0 < H) :
    0 < userDistance hx hy hux huy H := by
  rw [userDistance_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- `userDistance` is at least the UAV altitude `H` when `0 ≤ H`. -/
theorem height_le_userDistance {hx hy hux huy H : ℝ} (hH : 0 ≤ H) :
    H ≤ userDistance hx hy hux huy H := by
  rw [userDistance_def]
  nth_rw 1 [← Real.sqrt_sq hH]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (hx - hux), sq_nonneg (hy - huy)])

/-- Squared distance identity `d_u^2 = (hx - hux)^2 + (hy - huy)^2 + H^2`. -/
theorem userDistance_sq (hx hy hux huy H : ℝ) :
    userDistance hx hy hux huy H ^ 2 = (hx - hux) ^ 2 + (hy - huy) ^ 2 + H ^ 2 := by
  rw [userDistance_def, Real.sq_sqrt (by positivity)]

/-- Elevation angle `θ_u = arcsin(H / d_u) ∈ [0, π / 2]` between ground sensor `(hux, huy, 0)` and
the EIH at `(hx, hy, H)`, extending `arctan(H / r)` continuously to `π / 2` at `r = 0`. -/
noncomputable def elevationAngle (hx hy hux huy H : ℝ) : ℝ :=
  Real.arcsin (H / userDistance hx hy hux huy H)

/-- Unfolding lemma for `elevationAngle`. -/
theorem elevationAngle_def (hx hy hux huy H : ℝ) :
    elevationAngle hx hy hux huy H = Real.arcsin (H / userDistance hx hy hux huy H) :=
  rfl

/-- `elevationAngle` is strictly positive when `0 < H`. -/
theorem elevationAngle_pos {hx hy hux huy H : ℝ} (hH : 0 < H) :
    0 < elevationAngle hx hy hux huy H := by
  rw [elevationAngle_def]
  exact Real.arcsin_pos.mpr (div_pos hH (userDistance_pos hH))

/-- `elevationAngle` is bounded above by `π / 2`. -/
theorem elevationAngle_le_pi_div_two (hx hy hux huy H : ℝ) :
    elevationAngle hx hy hux huy H ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

/-- Sine of the elevation angle equals `H / d_u` when `0 < H`. -/
theorem sin_elevationAngle {hx hy hux huy H : ℝ} (hH : 0 < H) :
    Real.sin (elevationAngle hx hy hux huy H) = H / userDistance hx hy hux huy H := by
  rw [elevationAngle_def]
  apply Real.sin_arcsin
  · have hpos : 0 ≤ H / userDistance hx hy hux huy H :=
      div_nonneg hH.le (userDistance_pos hH).le
    linarith
  · exact (div_le_one (userDistance_pos hH)).mpr (height_le_userDistance hH.le)

/-- Directly overhead `(hx, hy) = (hux, huy)`, the elevation angle equals `π / 2`. -/
theorem elevationAngle_self {hux huy H : ℝ} (hH : 0 < H) :
    elevationAngle hux huy hux huy H = Real.pi / 2 := by
  rw [elevationAngle_def, userDistance_def]
  have hd : Real.sqrt ((hux - hux) ^ 2 + (huy - huy) ^ 2 + H ^ 2) = H := by
    simp [Real.sqrt_sq hH.le]
  rw [hd, div_self hH.ne', Real.arcsin_one]

/-- Away from the sensor's horizontal coordinates, `elevationAngle` agrees with
`arctan(H / √((hx - hux)^2 + (hy - huy)^2))`. -/
theorem elevationAngle_eq_arctan {hx hy hux huy H : ℝ} (hH : 0 < H)
    (hne : hx ≠ hux ∨ hy ≠ huy) :
    elevationAngle hx hy hux huy H =
      Real.arctan (H / Real.sqrt ((hx - hux) ^ 2 + (hy - huy) ^ 2)) := by
  have hr2 : 0 < (hx - hux) ^ 2 + (hy - huy) ^ 2 := by
    rcases hne with hxne | hyne
    · have : 0 < (hx - hux) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxne)
      linarith [sq_nonneg (hy - huy)]
    · have : 0 < (hy - huy) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hyne)
      linarith [sq_nonneg (hx - hux)]
  set r := Real.sqrt ((hx - hux) ^ 2 + (hy - huy) ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hr2
  have hd : userDistance hx hy hux huy H = Real.sqrt (r ^ 2 + H ^ 2) := by
    rw [userDistance_def, Real.sq_sqrt hr2.le]
  rw [elevationAngle_def, hd]
  have h1 : 0 < 1 + (H / r) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (H / r) ^ 2) = Real.sqrt (r ^ 2 + H ^ 2) / r := by
    have heq : 1 + (H / r) ^ 2 = (r ^ 2 + H ^ 2) / r ^ 2 := by
      field_simp [hr.ne']
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
  have harg : H / Real.sqrt (r ^ 2 + H ^ 2) = (H / r) / Real.sqrt (1 + (H / r) ^ 2) := by
    rw [hsq]
    field_simp [hr.ne', (Real.sqrt_pos.mpr (by positivity : 0 < r ^ 2 + H ^ 2)).ne']
  rw [harg, ← Real.sin_arctan (H / r), Real.arcsin_sin]
  · linarith [Real.neg_pi_div_two_lt_arctan (H / r)]
  · exact (Real.arctan_lt_pi_div_two (H / r)).le

/-- Line-of-sight (LoS) probability `Pr_u(θ) = 1 / (1 + a exp(-b (θ - a)))`. -/
noncomputable def losProbability (a b θ : ℝ) : ℝ :=
  1 / (1 + a * Real.exp (-b * (θ - a)))

/-- Unfolding lemma for `losProbability`. -/
theorem losProbability_def (a b θ : ℝ) :
    losProbability a b θ = 1 / (1 + a * Real.exp (-b * (θ - a))) :=
  rfl

/-- `losProbability` is strictly positive whenever `0 < a`. -/
theorem losProbability_pos {a b θ : ℝ} (ha : 0 < a) :
    0 < losProbability a b θ := by
  rw [losProbability_def]
  have : 0 < 1 + a * Real.exp (-b * (θ - a)) := by positivity
  positivity

/-- `losProbability` is strictly less than `1` whenever `0 < a`. -/
theorem losProbability_lt_one {a b θ : ℝ} (ha : 0 < a) :
    losProbability a b θ < 1 := by
  rw [losProbability_def, div_lt_one (by positivity)]
  linarith [mul_pos ha (Real.exp_pos (-b * (θ - a)))]

/-- `losProbability` is monotone non-decreasing in elevation angle `θ` when `0 < a` and `0 < b`. -/
theorem losProbability_mono {a b θ₁ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : θ₁ ≤ θ₂) :
    losProbability a b θ₁ ≤ losProbability a b θ₂ := by
  rw [losProbability_def, losProbability_def]
  apply one_div_le_one_div_of_le (by positivity)
  have hexp : Real.exp (-b * (θ₂ - a)) ≤ Real.exp (-b * (θ₁ - a)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  nlinarith

/-- `losProbability` is strictly increasing in `θ` when `0 < a` and `0 < b`. -/
theorem losProbability_strictMono {a b θ₁ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : θ₁ < θ₂) :
    losProbability a b θ₁ < losProbability a b θ₂ := by
  rw [losProbability_def, losProbability_def]
  apply one_div_lt_one_div_of_lt (by positivity)
  have hexp : Real.exp (-b * (θ₂ - a)) < Real.exp (-b * (θ₁ - a)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  nlinarith

/-- Large-scale user-EIH channel gain `l_u(hx, hy)` combining free-space path loss and excess
LoS/NLoS attenuation. -/
noncomputable def largeScaleGain (c f ηLoS ηNLoS a b hx hy hux huy H : ℝ) : ℝ :=
  let d := userDistance hx hy hux huy H
  let θ := elevationAngle hx hy hux huy H
  let pLoS := losProbability a b θ
  (c / (4 * Real.pi * f * d)) * (10 : ℝ) ^ (-(((ηLoS - ηNLoS) * pLoS + ηNLoS) / 20))

/-- Unfolding lemma for `largeScaleGain`. -/
theorem largeScaleGain_def (c f ηLoS ηNLoS a b hx hy hux huy H : ℝ) :
    largeScaleGain c f ηLoS ηNLoS a b hx hy hux huy H =
      (c / (4 * Real.pi * f * userDistance hx hy hux huy H)) *
        (10 : ℝ) ^ (-(((ηLoS - ηNLoS) *
          losProbability a b (elevationAngle hx hy hux huy H) + ηNLoS) / 20)) :=
  rfl

/-- `largeScaleGain` is strictly positive for positive `c`, `f`, and `H`. -/
theorem largeScaleGain_pos {c f ηLoS ηNLoS a b hx hy hux huy H : ℝ}
    (hc : 0 < c) (hf : 0 < f) (hH : 0 < H) :
    0 < largeScaleGain c f ηLoS ηNLoS a b hx hy hux huy H := by
  rw [largeScaleGain_def]
  have hd : 0 < userDistance hx hy hux huy H := userDistance_pos hH
  have hpi : 0 < Real.pi := Real.pi_pos
  have h10 : 0 < (10 : ℝ) ^ (-(((ηLoS - ηNLoS) *
      losProbability a b (elevationAngle hx hy hux huy H) + ηNLoS) / 20)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-- Squared large-scale gain identity used in the location optimization reformulation. -/
theorem largeScaleGain_sq_eq (c f ηLoS ηNLoS a b hx hy hux huy H : ℝ) :
    largeScaleGain c f ηLoS ηNLoS a b hx hy hux huy H ^ 2 =
      (c / (4 * Real.pi * f * userDistance hx hy hux huy H)) ^ 2 *
        (10 : ℝ) ^ (((ηNLoS - ηLoS) *
          losProbability a b (elevationAngle hx hy hux huy H) - ηNLoS) / 10) := by
  rw [largeScaleGain_def, mul_pow, ← Real.rpow_natCast ((10 : ℝ) ^ _) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
  congr 2
  push_cast
  ring

/-- Ergodic spectral efficiency `𝔼[log₂(1 + (p l² / σ²) |s|²)]` under unit-mean Rayleigh fading
`|s|² ~ Exp(1)`. -/
noncomputable def rayleighErgodicCoeff (p σSq l : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), (Real.log (1 + p * l ^ 2 * x / σSq) / Real.log 2) * Real.exp (-x)

/-- Unfolding lemma for `rayleighErgodicCoeff`. -/
theorem rayleighErgodicCoeff_def (p σSq l : ℝ) :
    rayleighErgodicCoeff p σSq l =
      ∫ x in Ioi (0 : ℝ), (Real.log (1 + p * l ^ 2 * x / σSq) / Real.log 2) * Real.exp (-x) :=
  rfl

/-- For `p > 0`, `σSq > 0`, `l > 0`, the integrand of `rayleighErgodicCoeff` is strictly positive
on `(0, ∞)`. -/
theorem rayleighErgodicCoeff_integrand_pos {p σSq l x : ℝ}
    (hp : 0 < p) (hσ : 0 < σSq) (hl : 0 < l) (hx : 0 < x) :
    0 < (Real.log (1 + p * l ^ 2 * x / σSq) / Real.log 2) * Real.exp (-x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : 0 < p * l ^ 2 * x / σSq := by positivity
  have hlog1 : 0 < Real.log (1 + p * l ^ 2 * x / σSq) := Real.log_pos (by linarith)
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  positivity

/-- For `p ≥ 0`, `σSq > 0`, the Rayleigh ergodic spectral efficiency integrand is integrable on
`(0, ∞)`. -/
theorem rayleighErgodicCoeff_integrableOn {p σSq l : ℝ} (hp : 0 ≤ p) (hσ : 0 < σSq) :
    IntegrableOn
      (fun x : ℝ ↦ (Real.log (1 + p * l ^ 2 * x / σSq) / Real.log 2) * Real.exp (-x))
      (Ioi (0 : ℝ)) := by
  let C : ℝ := (p * l ^ 2 / σSq) / Real.log 2
  have hC : 0 ≤ C := div_nonneg (div_nonneg (mul_nonneg hp (sq_nonneg l)) hσ.le)
    (Real.log_pos (by norm_num)).le
  have hdom : IntegrableOn (fun x : ℝ ↦ C * (x * Real.exp (-x))) (Ioi (0 : ℝ)) := by
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-1 * x ^ (1 : ℝ)))
        (Ioi (0 : ℝ)) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)
    refine IntegrableOn.congr_fun (hint.const_mul C) ?_ measurableSet_Ioi
    intro x _
    simp [C]
  refine Integrable.mono hdom ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    intro x hx
    have hxpos : 0 < x := hx
    have h1 : 0 < 1 + p * l ^ 2 * x / σSq := by positivity
    have hca : ContinuousAt
        (fun t : ℝ ↦ (Real.log (1 + p * l ^ 2 * t / σSq) / Real.log 2) * Real.exp (-t)) x :=
      (((continuousAt_const.add
        ((continuousAt_const.mul continuousAt_id).div_const σSq)).log h1.ne').div_const
        (Real.log 2)).mul (Real.continuous_exp.continuousAt.comp continuousAt_id.neg)
    exact hca.continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := hx
    have h1 : 0 < 1 + p * l ^ 2 * x / σSq := by positivity
    have hlog_le : Real.log (1 + p * l ^ 2 * x / σSq) ≤ p * l ^ 2 * x / σSq := by
      linarith [Real.log_le_sub_one_of_pos h1]
    have hlog_nonneg : 0 ≤ Real.log (1 + p * l ^ 2 * x / σSq) := Real.log_nonneg (by
      have : 0 ≤ p * l ^ 2 * x / σSq := by positivity
      linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hval_nonneg :
        0 ≤ (Real.log (1 + p * l ^ 2 * x / σSq) / Real.log 2) * Real.exp (-x) := by positivity
    have hbound : (Real.log (1 + p * l ^ 2 * x / σSq) / Real.log 2) * Real.exp (-x) ≤
        C * (x * Real.exp (-x)) := by
      have h1' : Real.log (1 + p * l ^ 2 * x / σSq) / Real.log 2 ≤ C * x := by
        calc
          Real.log (1 + p * l ^ 2 * x / σSq) / Real.log 2
              ≤ (p * l ^ 2 * x / σSq) / Real.log 2 := div_le_div_of_nonneg_right hlog_le hlog2.le
          _ = C * x := by dsimp [C]; ring
      nlinarith
    rw [Real.norm_of_nonneg hval_nonneg,
      Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg hxpos.le hexp.le))]
    exact hbound

/-- For `p > 0`, `σSq > 0`, and `l > 0`, `rayleighErgodicCoeff p σSq l` is strictly positive. -/
theorem rayleighErgodicCoeff_pos {p σSq l : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hl : 0 < l) :
    0 < rayleighErgodicCoeff p σSq l := by
  rw [rayleighErgodicCoeff_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆
        Function.support (fun x ↦ (Real.log (1 + p * l ^ 2 * x / σSq) / Real.log 2) *
          Real.exp (-x)) ∩ Ioi 0 := by
      intro x hx
      exact ⟨ne_of_gt (rayleighErgodicCoeff_integrand_pos hp hσ hl hx), hx⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (rayleighErgodicCoeff_integrand_pos hp hσ hl hx).le
  · exact rayleighErgodicCoeff_integrableOn hp.le hσ

/-- User-EIH ergodic transmission rate `R_u = γ_u · B_u`. -/
def ergodicRate (γ B : ℝ) : ℝ :=
  γ * B

/-- Evaluation lemma for `ergodicRate`. -/
@[simp]
theorem ergodicRate_apply (γ B : ℝ) : ergodicRate γ B = γ * B :=
  rfl

/-- `ergodicRate` is strictly monotone in bandwidth `B` when `0 < γ`. -/
theorem ergodicRate_strictMono {γ : ℝ} (hγ : 0 < γ) : StrictMono (ergodicRate γ) :=
  fun _ _ hB ↦ mul_lt_mul_of_pos_left hB hγ

/-- `ergodicRate` vanishes at zero bandwidth. -/
theorem ergodicRate_zero (γ : ℝ) : ergodicRate γ 0 = 0 :=
  mul_zero γ

/-- Inverse user-EIH ergodic transmission rate `R_u^{-1}(y) = y / γ_u` for bandwidth `B_u`. -/
noncomputable def ergodicRateInv (γ y : ℝ) : ℝ :=
  y / γ

/-- Unfolding lemma for `ergodicRateInv`. -/
theorem ergodicRateInv_def (γ y : ℝ) : ergodicRateInv γ y = y / γ :=
  rfl

/-- `ergodicRateInv` is a non-negative right inverse to `ergodicRate` whenever `0 < γ` and
`0 ≤ y`. -/
theorem ergodicRateInv_spec {γ y : ℝ} (hγ : 0 < γ) (hy : 0 ≤ y) :
    0 ≤ ergodicRateInv γ y ∧ ergodicRate γ (ergodicRateInv γ y) = y := by
  rw [ergodicRateInv_def, ergodicRate_apply]
  exact ⟨div_nonneg hy hγ.le, mul_div_cancel₀ y hγ.ne'⟩

/-- Full user-EIH ergodic transmission rate `R_u(B_u, h_x, h_y)` from Eqs. `(3)`–`(6)`. -/
noncomputable def userErgodicRate (c f ηLoS ηNLoS a b H hx hy hux huy p σSq B : ℝ) : ℝ :=
  ergodicRate (rayleighErgodicCoeff p σSq (largeScaleGain c f ηLoS ηNLoS a b hx hy hux huy H)) B

/-- Unfolding lemma for `userErgodicRate`. -/
theorem userErgodicRate_def (c f ηLoS ηNLoS a b H hx hy hux huy p σSq B : ℝ) :
    userErgodicRate c f ηLoS ηNLoS a b H hx hy hux huy p σSq B =
      ergodicRate
        (rayleighErgodicCoeff p σSq (largeScaleGain c f ηLoS ηNLoS a b hx hy hux huy H)) B :=
  rfl

/-- `userErgodicRate` vanishes at `B = 0`. -/
theorem userErgodicRate_zero (c f ηLoS ηNLoS a b H hx hy hux huy p σSq : ℝ) :
    userErgodicRate c f ηLoS ηNLoS a b H hx hy hux huy p σSq 0 = 0 :=
  ergodicRate_zero _

/-- `userErgodicRate` is strictly increasing in bandwidth `B` under positive system parameters. -/
theorem userErgodicRate_strictMono {c f ηLoS ηNLoS a b H hx hy hux huy p σSq : ℝ}
    (hc : 0 < c) (hf : 0 < f) (hH : 0 < H) (hp : 0 < p) (hσ : 0 < σSq) :
    StrictMono (userErgodicRate c f ηLoS ηNLoS a b H hx hy hux huy p σSq) :=
  ergodicRate_strictMono (rayleighErgodicCoeff_pos hp hσ (largeScaleGain_pos hc hf hH))

/-- Inverse function `R_u^{-1}(·; h_x, h_y)` to `userErgodicRate` satisfies the bandwidth-rate
inversion specification under positive system parameters. -/
theorem userErgodicRate_inv_spec {c f ηLoS ηNLoS a b H hx hy hux huy p σSq r : ℝ}
    (hc : 0 < c) (hf : 0 < f) (hH : 0 < H) (hp : 0 < p) (hσ : 0 < σSq) (hr : 0 ≤ r) :
    let γ := rayleighErgodicCoeff p σSq (largeScaleGain c f ηLoS ηNLoS a b hx hy hux huy H)
    0 ≤ ergodicRateInv γ r ∧
      userErgodicRate c f ηLoS ηNLoS a b H hx hy hux huy p σSq (ergodicRateInv γ r) = r :=
  ergodicRateInv_spec (rayleighErgodicCoeff_pos hp hσ (largeScaleGain_pos hc hf hH)) hr

/-! ### Piecewise Data-Flow Upload Latency and Minimum Storage (Table I) -/

/-- Condition 1 of Table I: both to-be-computed and to-be-uploaded data accumulate during
user-EIH transmission, and to-be-computed data drain first afterwards (`η_u > 0`). -/
def FlowCond1 (ρ ζ Ru RSu Fu η : ℝ) : Prop :=
  Fu / ρ ≤ η * Ru ∧ η * RSu / (ζ * η + 1 - η) ≤ Fu / ρ ∧ RSu ≤ ζ * (Fu / ρ) + (1 - η) * Ru ∧
    0 < η

/-- Condition 2 of Table I: both to-be-computed and to-be-uploaded data accumulate during
user-EIH transmission, and to-be-uploaded data drain first afterwards (`η_u > 0`). -/
def FlowCond2 (ρ ζ Ru RSu Fu η : ℝ) : Prop :=
  Fu / ρ ≤ η * Ru ∧ Fu / ρ < η * RSu / (ζ * η + 1 - η) ∧ RSu ≤ ζ * (Fu / ρ) + (1 - η) * Ru ∧
    0 < η

/-- Condition 3 of Table I: only to-be-computed data accumulate during user-EIH transmission
(`η_u > 0`). -/
def FlowCond3 (ρ ζ Ru RSu Fu η : ℝ) : Prop :=
  Fu / ρ ≤ η * Ru ∧ ζ * (Fu / ρ) + (1 - η) * Ru < RSu ∧ 0 < η

/-- Condition 4 of Table I: only to-be-uploaded data accumulate during user-EIH transmission. -/
def FlowCond4 (ρ ζ Ru RSu Fu η : ℝ) : Prop :=
  (η * Ru < Fu / ρ ∨ η = 0) ∧ RSu ≤ (ζ * η + 1 - η) * Ru

/-- Condition 5 of Table I: neither data queue accumulates during user-EIH transmission. -/
def FlowCond5 (ρ ζ Ru RSu Fu η : ℝ) : Prop :=
  (η * Ru < Fu / ρ ∨ η = 0) ∧ (ζ * η + 1 - η) * Ru < RSu

/-- Overall data uploading latency `T_u(R_u, R_u^S, F_u, η_u)` in `ℝ≥0∞` (so division by zero rate
or zero CPU frequency with positive workload yields `⊤`). -/
noncomputable def uploadLatency (D ρ ζ Ru RSu Fu η : ℝ) : ℝ≥0∞ := by
  classical
  exact if FlowCond1 ρ ζ Ru RSu Fu η then
    ENNReal.ofReal (D * (ζ * η + 1 - η)) / ENNReal.ofReal RSu
  else if FlowCond2 ρ ζ Ru RSu Fu η then
    ENNReal.ofReal (η * D * ρ) / ENNReal.ofReal Fu
  else if FlowCond3 ρ ζ Ru RSu Fu η then
    ENNReal.ofReal (η * D * ρ) / ENNReal.ofReal Fu
  else if FlowCond4 ρ ζ Ru RSu Fu η then
    ENNReal.ofReal (D * (ζ * η + 1 - η)) / ENNReal.ofReal RSu
  else
    ENNReal.ofReal D / ENNReal.ofReal Ru

/-- Minimum required EIH storage `V_u(R_u, R_u^S, F_u, η_u)` across the five regimes of Table I. -/
noncomputable def minStorage (D ρ ζ Ru RSu Fu η : ℝ) : ℝ := by
  classical
  exact if FlowCond1 ρ ζ Ru RSu Fu η then
    D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru
  else if FlowCond2 ρ ζ Ru RSu Fu η then
    D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru
  else if FlowCond3 ρ ζ Ru RSu Fu η then
    D * (η * Ru - Fu / ρ) / Ru
  else if FlowCond4 ρ ζ Ru RSu Fu η then
    D * ((ζ * η + 1 - η) * Ru - RSu) / Ru
  else
    0

/-- Every tuple `(ρ, ζ, Ru, RSu, Fu, η)` with `0 ≤ η` satisfies at least one of Conditions 1–5. -/
theorem flowCond_exhaustive (ρ ζ Ru RSu Fu η : ℝ) (hη : 0 ≤ η) :
    FlowCond1 ρ ζ Ru RSu Fu η ∨ FlowCond2 ρ ζ Ru RSu Fu η ∨ FlowCond3 ρ ζ Ru RSu Fu η ∨
      FlowCond4 ρ ζ Ru RSu Fu η ∨ FlowCond5 ρ ζ Ru RSu Fu η := by
  by_cases hη0 : η = 0
  · subst hη0
    by_cases h2 : RSu ≤ (ζ * 0 + 1 - 0) * Ru
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, lt_of_not_ge h2⟩)))
  · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    by_cases h1 : Fu / ρ ≤ η * Ru
    · by_cases h2 : RSu ≤ ζ * (Fu / ρ) + (1 - η) * Ru
      · by_cases h3 : η * RSu / (ζ * η + 1 - η) ≤ Fu / ρ
        · exact Or.inl ⟨h1, h3, h2, hηpos⟩
        · exact Or.inr (Or.inl ⟨h1, lt_of_not_ge h3, h2, hηpos⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, lt_of_not_ge h2, hηpos⟩))
    · have h1' : η * Ru < Fu / ρ := lt_of_not_ge h1
      by_cases h2 : RSu ≤ (ζ * η + 1 - η) * Ru
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl h1', h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl h1', lt_of_not_ge h2⟩)))

private lemma not_cond_of_cond4 {ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond4 ρ ζ Ru RSu Fu η) :
    ¬FlowCond1 ρ ζ Ru RSu Fu η ∧ ¬FlowCond2 ρ ζ Ru RSu Fu η ∧ ¬FlowCond3 ρ ζ Ru RSu Fu η := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    rcases h.1 with hlt | heq
    · exact not_lt_of_ge h1.1 hlt
    · exact h1.2.2.2.ne' heq
  · intro h2
    rcases h.1 with hlt | heq
    · exact not_lt_of_ge h2.1 hlt
    · exact h2.2.2.2.ne' heq
  · intro h3
    rcases h.1 with hlt | heq
    · exact not_lt_of_ge h3.1 hlt
    · exact h3.2.2.ne' heq

private lemma not_cond_of_cond5 {ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond5 ρ ζ Ru RSu Fu η) :
    ¬FlowCond1 ρ ζ Ru RSu Fu η ∧ ¬FlowCond2 ρ ζ Ru RSu Fu η ∧
      ¬FlowCond3 ρ ζ Ru RSu Fu η ∧ ¬FlowCond4 ρ ζ Ru RSu Fu η := by
  refine ⟨?_, ?_, ?_, fun h' ↦ not_lt_of_ge h'.2 h.2⟩
  · intro h1
    rcases h.1 with hlt | heq
    · exact not_lt_of_ge h1.1 hlt
    · exact h1.2.2.2.ne' heq
  · intro h2
    rcases h.1 with hlt | heq
    · exact not_lt_of_ge h2.1 hlt
    · exact h2.2.2.2.ne' heq
  · intro h3
    rcases h.1 with hlt | heq
    · exact not_lt_of_ge h3.1 hlt
    · exact h3.2.2.ne' heq

/-- Evaluation of `uploadLatency` under Condition 1. -/
theorem uploadLatency_of_cond1 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond1 ρ ζ Ru RSu Fu η) :
    uploadLatency D ρ ζ Ru RSu Fu η =
      ENNReal.ofReal (D * (ζ * η + 1 - η)) / ENNReal.ofReal RSu := by
  classical
  simp [uploadLatency, h]

/-- Evaluation of `uploadLatency` under Condition 2. -/
theorem uploadLatency_of_cond2 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond2 ρ ζ Ru RSu Fu η) :
    uploadLatency D ρ ζ Ru RSu Fu η = ENNReal.ofReal (η * D * ρ) / ENNReal.ofReal Fu := by
  classical
  have hn1 : ¬FlowCond1 ρ ζ Ru RSu Fu η := fun h1 ↦ not_lt_of_ge h1.2.1 h.2.1
  simp [uploadLatency, hn1, h]

/-- Evaluation of `uploadLatency` under Condition 3. -/
theorem uploadLatency_of_cond3 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond3 ρ ζ Ru RSu Fu η) :
    uploadLatency D ρ ζ Ru RSu Fu η = ENNReal.ofReal (η * D * ρ) / ENNReal.ofReal Fu := by
  classical
  have hn1 : ¬FlowCond1 ρ ζ Ru RSu Fu η := fun h1 ↦ not_lt_of_ge h1.2.2.1 h.2.1
  have hn2 : ¬FlowCond2 ρ ζ Ru RSu Fu η := fun h2 ↦ not_lt_of_ge h2.2.2.1 h.2.1
  simp [uploadLatency, hn1, hn2, h]

/-- Evaluation of `uploadLatency` under Condition 4. -/
theorem uploadLatency_of_cond4 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond4 ρ ζ Ru RSu Fu η) :
    uploadLatency D ρ ζ Ru RSu Fu η =
      ENNReal.ofReal (D * (ζ * η + 1 - η)) / ENNReal.ofReal RSu := by
  classical
  obtain ⟨hn1, hn2, hn3⟩ := not_cond_of_cond4 h
  simp [uploadLatency, hn1, hn2, hn3, h]

/-- Evaluation of `uploadLatency` under Condition 5. -/
theorem uploadLatency_of_cond5 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond5 ρ ζ Ru RSu Fu η) :
    uploadLatency D ρ ζ Ru RSu Fu η = ENNReal.ofReal D / ENNReal.ofReal Ru := by
  classical
  obtain ⟨hn1, hn2, hn3, hn4⟩ := not_cond_of_cond5 h
  simp [uploadLatency, hn1, hn2, hn3, hn4]

/-- Evaluation of `minStorage` under Condition 1. -/
theorem minStorage_of_cond1 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond1 ρ ζ Ru RSu Fu η) :
    minStorage D ρ ζ Ru RSu Fu η = D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru := by
  classical
  simp [minStorage, h]

/-- Evaluation of `minStorage` under Condition 2. -/
theorem minStorage_of_cond2 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond2 ρ ζ Ru RSu Fu η) :
    minStorage D ρ ζ Ru RSu Fu η = D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru := by
  classical
  have hn1 : ¬FlowCond1 ρ ζ Ru RSu Fu η := fun h1 ↦ not_lt_of_ge h1.2.1 h.2.1
  simp [minStorage, hn1, h]

/-- Evaluation of `minStorage` under Condition 3. -/
theorem minStorage_of_cond3 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond3 ρ ζ Ru RSu Fu η) :
    minStorage D ρ ζ Ru RSu Fu η = D * (η * Ru - Fu / ρ) / Ru := by
  classical
  have hn1 : ¬FlowCond1 ρ ζ Ru RSu Fu η := fun h1 ↦ not_lt_of_ge h1.2.2.1 h.2.1
  have hn2 : ¬FlowCond2 ρ ζ Ru RSu Fu η := fun h2 ↦ not_lt_of_ge h2.2.2.1 h.2.1
  simp [minStorage, hn1, hn2, h]

/-- Evaluation of `minStorage` under Condition 4. -/
theorem minStorage_of_cond4 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond4 ρ ζ Ru RSu Fu η) :
    minStorage D ρ ζ Ru RSu Fu η = D * ((ζ * η + 1 - η) * Ru - RSu) / Ru := by
  classical
  obtain ⟨hn1, hn2, hn3⟩ := not_cond_of_cond4 h
  simp [minStorage, hn1, hn2, hn3, h]

/-- Evaluation of `minStorage` under Condition 5. -/
theorem minStorage_of_cond5 {D ρ ζ Ru RSu Fu η : ℝ} (h : FlowCond5 ρ ζ Ru RSu Fu η) :
    minStorage D ρ ζ Ru RSu Fu η = 0 := by
  classical
  obtain ⟨hn1, hn2, hn3, hn4⟩ := not_cond_of_cond5 h
  simp [minStorage, hn1, hn2, hn3, hn4]

end Papers.arxiv_2603_14812
