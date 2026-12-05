module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "Generalizations of the Squircle-Lemniscate Relation and Keplerian Dynamics",
   arXiv:2601.17358 (v5), https://arxiv.org/abs/2601.17358. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17358.Curves
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The Lamé–Sinusoidal Spiral Integral Identity

Formalization of Sections 2 and 3 (Theorem 1 and Remark 1) of Fiedorowicz and Ramalingam
(`arXiv:2601.17358v5`): the radial arc-length form of sinusoidal spirals, the fundamental integral
identity relating the half-leaf arc length of the sinusoidal spiral `r^n = cos(n θ)` to the
first-quadrant integral of the Lamé curve `|x|^(2n) + |y|^(2n) = 1`, Levin's `n = 2` identity,
and the second proof via Beta and Gamma functions and Legendre's duplication formula.

## Main declarations

- `Papers.arxiv_2601_17358.sinusoidalSpiralAngle`: inverse polar angle
  `θ(r) = arccos(r^n) / n` of the sinusoidal spiral on `0 ≤ θ ≤ π / (2 n)`.
- `Papers.arxiv_2601_17358.sinusoidalSpiral_radial_arcLength_eq`,
  `Papers.arxiv_2601_17358.sinusoidalSpiral_radial_arcLength_deriv_eq`: equivalence of the radial
  arc-length integral `∫ r in R₁..R₂, √(1 + r^2 (dθ/dr)^2)` with `sinusoidalArcLength n R₁ R₂`.
- `Papers.arxiv_2601_17358.fundamental_integral_theorem`: Theorem 1
  (`\eqref{fundamental_identity}`), relating `∫ r in 0..1, (√(1 - r^(2n)))⁻¹` to
  `2^(1/n) * ∫ x in 0..1, (1 - x^(2n))^(1/(2n))`.
- `Papers.arxiv_2601_17358.fundamental_integral_theorem_nat`,
  `Papers.arxiv_2601_17358.levin_integral_identity`: positive-integer specialization and
  Levin's `n = 2` squircle–lemniscate integral identity.
- `Papers.arxiv_2601_17358.lame_quadrant_beta_gamma_eq`,
  `Papers.arxiv_2601_17358.sinusoidal_half_leaf_gamma_intermediate`,
  `Papers.arxiv_2601_17358.sinusoidal_half_leaf_beta_gamma_eq`,
  `Papers.arxiv_2601_17358.fundamental_integral_theorem_of_beta_gamma`: Beta and Gamma
  function evaluations and second proof of Theorem 1 via Legendre duplication.

## Source correspondence

- Section 2 (`\eqref{arc_length_in_r}`, `\eqref{sinusoidal_arc_length}`):
  `sinusoidalSpiralAngle`, `hasDerivAt_sinusoidalSpiralAngle`,
  `sinusoidalSpiral_radial_arcLength_eq`, `sinusoidalSpiral_radial_arcLength_deriv_eq`.
- Section 3, Theorem 1 (`\label{fundamental_integral_theorem}`, `\eqref{fundamental_identity}`):
  `fundamental_integral_theorem`, `fundamental_integral_theorem_nat`, `levin_integral_identity`.
- Section 3, Remark 1 (Beta/Gamma evaluations & Legendre duplication proof):
  `lame_quadrant_beta_gamma_eq`, `sinusoidal_half_leaf_gamma_intermediate`,
  `sinusoidal_half_leaf_beta_gamma_eq`, `fundamental_integral_theorem_of_beta_gamma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17358

open Real Set MeasureTheory

private lemma eventually_ne_endpoints (a b : ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a ∧ t ≠ b :=
  Filter.Eventually.and (compl_mem_ae_iff.mpr (measure_singleton a))
    (compl_mem_ae_iff.mpr (measure_singleton b))

/-- Inverse polar angle `θ(r) = arccos(r^n) / n` of the sinusoidal spiral `r^n = cos(n θ)`
on the sector `0 ≤ θ ≤ π / (2 n)`. -/
noncomputable def sinusoidalSpiralAngle (n r : ℝ) : ℝ :=
  Real.arccos (r ^ n) / n

theorem sinusoidalSpiralAngle_def (n r : ℝ) :
    sinusoidalSpiralAngle n r = Real.arccos (r ^ n) / n := by
  unfold sinusoidalSpiralAngle; rfl

/-- Derivative `dθ/dr = -r^(n - 1) / √(1 - r^(2n))` of `θ(r) = arccos(r^n) / n` for `0 < r < 1`. -/
theorem hasDerivAt_sinusoidalSpiralAngle {n r : ℝ} (hn : 0 < n) (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (sinusoidalSpiralAngle n) (-(r ^ (n - 1) / Real.sqrt (1 - r ^ (2 * n)))) r := by
  have hrn_pos : 0 < r ^ n := Real.rpow_pos_of_pos hr0 n
  have hrn_lt : r ^ n < 1 := Real.rpow_lt_one hr0.le hr1 hn
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ n) (n * r ^ (n - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr0.ne')
  have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (r ^ n) ^ 2)) (r ^ n) :=
    Real.hasDerivAt_arcsin (by linarith) hrn_lt.ne
  have hcomp0 : HasDerivAt (fun t : ℝ ↦ Real.arccos (t ^ n))
      (-(1 / Real.sqrt (1 - (r ^ n) ^ 2)) * (n * r ^ (n - 1))) r := by
    have hsub := (harcsin.comp r hpow).const_sub (Real.pi / 2)
    have hfn : (fun t : ℝ ↦ Real.arccos (t ^ n)) =
        fun x ↦ Real.pi / 2 - (Real.arcsin ∘ fun t : ℝ ↦ t ^ n) x := rfl
    rw [hfn]
    convert hsub using 1
    ring
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.arccos (t ^ n) / n)
      (-(1 / Real.sqrt (1 - (r ^ n) ^ 2)) * (n * r ^ (n - 1)) / n) r :=
    hcomp0.div_const n
  have hsq : (r ^ n) ^ 2 = r ^ (2 * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    ring_nf
  have hfun : sinusoidalSpiralAngle n = fun t : ℝ ↦ Real.arccos (t ^ n) / n := by
    ext t; exact sinusoidalSpiralAngle_def n t
  rw [hfun]
  convert hcomp using 1
  rw [hsq]
  field_simp [hn.ne']

/-- Differential arc-length simplification `√(1 + r^2 (-r^(n-1) / √(1 - r^(2n)))^2) =
(√(1 - r^(2n)))⁻¹` on `0 < r < 1`. -/
theorem sinusoidalSpiral_radial_speed_eq {n r : ℝ} (hn : 0 < n) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.sqrt (1 + r ^ 2 * (-(r ^ (n - 1) / Real.sqrt (1 - r ^ (2 * n)))) ^ 2) =
      (Real.sqrt (1 - r ^ (2 * n)))⁻¹ := by
  have hr2n_lt : r ^ (2 * n) < 1 := Real.rpow_lt_one hr0.le hr1 (by positivity)
  have hsub_pos : 0 < 1 - r ^ (2 * n) := sub_pos.mpr hr2n_lt
  have hr_pow : r ^ 2 * (r ^ (n - 1)) ^ 2 = r ^ (2 * n) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_natCast (r ^ (n - 1)) 2,
      ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
    congr 1
    ring
  have hinside : 1 + r ^ 2 * (-(r ^ (n - 1) / Real.sqrt (1 - r ^ (2 * n)))) ^ 2 =
      (1 - r ^ (2 * n))⁻¹ := by
    rw [neg_sq, div_pow, Real.sq_sqrt hsub_pos.le, ← mul_div_assoc, hr_pow]
    field_simp [hsub_pos.ne']
    ring
  rw [hinside, Real.sqrt_inv]

/-- Radial arc-length integral identity (`\eqref{arc_length_in_r}`–`\eqref{sinusoidal_arc_length}`):
for `0 ≤ R₁ ≤ R₂ ≤ 1`,
`∫ r in R₁..R₂, √(1 + r^2 (-r^(n - 1) / √(1 - r^(2n)))^2) = sinusoidalArcLength n R₁ R₂`. -/
theorem sinusoidalSpiral_radial_arcLength_eq {n R₁ R₂ : ℝ} (hn : 0 < n)
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂ : R₂ ≤ 1) :
    (∫ r in R₁..R₂,
      Real.sqrt (1 + r ^ 2 * (-(r ^ (n - 1) / Real.sqrt (1 - r ^ (2 * n)))) ^ 2)) =
      sinusoidalArcLength n R₁ R₂ := by
  rw [sinusoidalArcLength_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventually_ne_endpoints R₁ R₂] with r ⟨hr₁, hr₂⟩ hrmem
  rw [uIoc_of_le hR₁₂] at hrmem
  exact sinusoidalSpiral_radial_speed_eq hn (hR₁.trans_lt hrmem.1)
    ((lt_of_le_of_ne hrmem.2 hr₂).trans_le hR₂)

/-- Literal `deriv`-form radial arc-length integral identity
(`\eqref{arc_length_in_r}`–`\eqref{sinusoidal_arc_length}`): for `0 ≤ R₁ ≤ R₂ ≤ 1`,
`∫ r in R₁..R₂, √(1 + r^2 * deriv (sinusoidalSpiralAngle n) r ^ 2) =`
`sinusoidalArcLength n R₁ R₂`. -/
theorem sinusoidalSpiral_radial_arcLength_deriv_eq {n R₁ R₂ : ℝ} (hn : 0 < n)
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂ : R₂ ≤ 1) :
    (∫ r in R₁..R₂,
      Real.sqrt (1 + r ^ 2 * deriv (sinusoidalSpiralAngle n) r ^ 2)) =
      sinusoidalArcLength n R₁ R₂ := by
  rw [← sinusoidalSpiral_radial_arcLength_eq hn hR₁ hR₁₂ hR₂]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventually_ne_endpoints R₁ R₂] with r ⟨_, hr₂⟩ hrmem
  rw [uIoc_of_le hR₁₂] at hrmem
  have hr0 : 0 < r := hR₁.trans_lt hrmem.1
  have hr1 : r < 1 := (lt_of_le_of_ne hrmem.2 hr₂).trans_le hR₂
  rw [(hasDerivAt_sinusoidalSpiralAngle hn hr0 hr1).deriv]

private lemma intervalIntegrable_sin_rpow {n : ℝ} (hn : 0 < n) :
    IntervalIntegrable (fun u : ℝ ↦ (Real.sin (n * u)) ^ (1 / n - 1))
      volume 0 (Real.pi / (2 * n)) := by
  set b := Real.pi / (2 * n)
  have hb0 : 0 ≤ b := by positivity
  by_cases hexp : 0 ≤ 1 / n - 1
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hb0]
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr hexp)
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  · push Not at hexp
    have hgt : -1 < 1 / n - 1 := by linarith [show (0 : ℝ) < 1 / n by positivity]
    have hdom : IntervalIntegrable
        (fun u : ℝ ↦ (2 * n / Real.pi) ^ (1 / n - 1) * u ^ (1 / n - 1)) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' hgt).const_mul _
    refine hdom.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u _ humem
    rw [uIoc_of_le hb0] at humem
    have hu0' : 0 < u := humem.1
    have hmul0 : 0 ≤ n * u := mul_nonneg hn.le hu0'.le
    have hmul1 : n * u ≤ Real.pi / 2 := by
      calc n * u ≤ n * b := mul_le_mul_of_nonneg_left humem.2 hn.le
        _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
    have hsin_lb : (2 * n / Real.pi) * u ≤ Real.sin (n * u) := by
      calc (2 * n / Real.pi) * u = (2 / Real.pi) * (n * u) := by ring
        _ ≤ Real.sin (n * u) := Real.mul_le_sin hmul0 hmul1
    have hbase_pos : 0 < (2 * n / Real.pi) * u := by positivity
    have hsin_pos : 0 < Real.sin (n * u) := lt_of_lt_of_le hbase_pos hsin_lb
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsin_pos.le _),
      ← Real.mul_rpow (by positivity) hu0'.le]
    exact Real.rpow_le_rpow_of_nonpos hbase_pos hsin_lb hexp.le

private lemma integral_sin_rpow_symm {n : ℝ} (hn : 0 < n) :
    (∫ u in (Real.pi / (2 * n))..(Real.pi / n), (Real.sin (n * u)) ^ (1 / n - 1)) =
      ∫ u in (0 : ℝ)..(Real.pi / (2 * n)), (Real.sin (n * u)) ^ (1 / n - 1) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (a := Real.pi / (2 * n)) (b := Real.pi / n)
    (fun u : ℝ ↦ (Real.sin (n * u)) ^ (1 / n - 1)) (Real.pi / n)
  have heq1 : Real.pi / n - Real.pi / (2 * n) = Real.pi / (2 * n) := by field_simp [hn.ne']; ring
  have heq2 : Real.pi / n - Real.pi / n = 0 := sub_self _
  rw [heq1, heq2] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have harg : n * (Real.pi / n - u) = Real.pi - n * u := by field_simp [hn.ne']
  rw [harg, Real.sin_pi_sub]

private lemma integral_sin_rpow_eq_arcLength {n : ℝ} (hn : 0 < n) :
    (∫ u in (0 : ℝ)..(Real.pi / (2 * n)), (Real.sin (n * u)) ^ (1 / n - 1)) =
      ∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹ := by
  set b := Real.pi / (2 * n)
  have hb0 : 0 ≤ b := by positivity
  let f : ℝ → ℝ := fun u ↦ (Real.sin (n * u)) ^ (1 / n)
  let f' : ℝ → ℝ := fun u ↦ (Real.sin (n * u)) ^ (1 / n - 1) * Real.cos (n * u)
  have hcont : ContinuousOn f (uIcc 0 b) := by
    rw [uIcc_of_le hb0]
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by positivity))
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hderiv : ∀ u ∈ Ioo (min 0 b) (max 0 b), HasDerivAt f (f' u) u := by
    intro u hu
    rw [min_eq_left hb0, max_eq_right hb0] at hu
    have hmul1 : 0 < n * u := mul_pos hn hu.1
    have hmul2 : n * u < Real.pi / 2 := by
      calc n * u < n * b := mul_lt_mul_of_pos_left hu.2 hn
        _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
    have hsin : 0 < Real.sin (n * u) :=
      Real.sin_pos_of_mem_Ioo ⟨hmul1, by linarith [Real.pi_pos]⟩
    have hlin : HasDerivAt (fun t : ℝ ↦ n * t) n u := by
      simpa using (hasDerivAt_id u).const_mul n
    have hinner : HasDerivAt (fun t : ℝ ↦ Real.sin (n * t)) (Real.cos (n * u) * n) u :=
      (Real.hasDerivAt_sin (n * u)).comp u hlin
    have hpow := HasDerivAt.rpow_const (p := 1 / n) hinner (Or.inl hsin.ne')
    have hfun : f = fun t : ℝ ↦ (Real.sin (n * t)) ^ (1 / n) := rfl
    rw [hfun]
    convert hpow using 1
    dsimp [f']
    field_simp [hn.ne']
  have hnonneg : ∀ u ∈ Ioo (min 0 b) (max 0 b), 0 ≤ f' u := by
    intro u hu
    rw [min_eq_left hb0, max_eq_right hb0] at hu
    have hmul1 : 0 < n * u := mul_pos hn hu.1
    have hmul2 : n * u < Real.pi / 2 := by
      calc n * u < n * b := mul_lt_mul_of_pos_left hu.2 hn
        _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
    have hsin : 0 ≤ Real.sin (n * u) :=
      (Real.sin_pos_of_mem_Ioo ⟨hmul1, by linarith [Real.pi_pos]⟩).le
    have hcos : 0 ≤ Real.cos (n * u) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmul2⟩).le
    exact mul_nonneg (Real.rpow_nonneg hsin _) hcos
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [mul_zero, Real.sin_zero, Real.zero_rpow (by positivity)]
  have hfb : f b = 1 := by
    dsimp [f, b]
    have hmul : n * (Real.pi / (2 * n)) = Real.pi / 2 := by field_simp [hn.ne']
    rw [hmul, Real.sin_pi_div_two, Real.one_rpow]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun r ↦ (Real.sqrt (1 - r ^ (2 * n)))⁻¹) hcont hderiv hnonneg
  rw [hf0, hfb] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventually_ne_endpoints 0 b] with u ⟨hu0, hub⟩ humem
  rw [uIoc_of_le hb0] at humem
  have hu0' : 0 < u := humem.1
  have hub' : u < b := lt_of_le_of_ne humem.2 hub
  have hmul1 : 0 < n * u := mul_pos hn hu0'
  have hmul2 : n * u < Real.pi / 2 := by
    calc n * u < n * b := mul_lt_mul_of_pos_left hub' hn
      _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
  have hsin : 0 < Real.sin (n * u) := Real.sin_pos_of_mem_Ioo ⟨hmul1, by linarith [Real.pi_pos]⟩
  have hcos : 0 < Real.cos (n * u) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmul2⟩
  have hf2n : f u ^ (2 * n) = Real.sin (n * u) ^ 2 := by
    dsimp [f]
    rw [← Real.rpow_mul hsin.le]
    have hexp : 1 / n * (2 * n) = 2 := by field_simp [hn.ne']
    rw [hexp, Real.rpow_two]
  have hsqrt : Real.sqrt (1 - f u ^ (2 * n)) = Real.cos (n * u) := by
    rw [hf2n, ← Real.cos_sq', Real.sqrt_sq hcos.le]
  simp only [Function.comp_apply, hsqrt, f']
  field_simp [hcos.ne']

private lemma integral_lame_quadrant_eq_trig {n : ℝ} (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n))) =
      (1 / (2 : ℝ) ^ (1 / n)) *
        ∫ u in (0 : ℝ)..(Real.pi / (2 * n)), (Real.sin (n * u)) ^ (1 / n - 1) := by
  set b := Real.pi / (2 * n)
  have hb0 : 0 ≤ b := by positivity
  let x : ℝ → ℝ := sinusoidalSpiralRadius n
  let x' : ℝ → ℝ := fun t ↦ -(Real.cos (n * t)) ^ (1 / n - 1) * Real.sin (n * t)
  have hcont : ContinuousOn x (uIcc 0 b) := by
    rw [uIcc_of_le hb0]
    have hfun : x = fun t : ℝ ↦ (Real.cos (n * t)) ^ (1 / n) := by
      ext t; exact sinusoidalSpiralRadius_def n t
    rw [hfun]
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by positivity))
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hderiv : ∀ t ∈ Ioo (min 0 b) (max 0 b), HasDerivAt x (x' t) t := by
    intro t ht
    rw [min_eq_left hb0, max_eq_right hb0] at ht
    exact sinusoidalSpiral_hasDerivAt hn ht.1 ht.2
  have hnonpos : ∀ t ∈ Ioo (min 0 b) (max 0 b), x' t ≤ 0 := by
    intro t ht
    rw [min_eq_left hb0, max_eq_right hb0] at ht
    have hmul1 : 0 < n * t := mul_pos hn ht.1
    have hmul2 : n * t < Real.pi / 2 := by
      calc n * t < n * b := mul_lt_mul_of_pos_left ht.2 hn
        _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
    have hsin : 0 ≤ Real.sin (n * t) :=
      (Real.sin_pos_of_mem_Ioo ⟨hmul1, by linarith [Real.pi_pos]⟩).le
    have hcos : 0 ≤ Real.cos (n * t) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmul2⟩).le
    have hpow : 0 ≤ (Real.cos (n * t)) ^ (1 / n - 1) := Real.rpow_nonneg hcos _
    dsimp [x']
    nlinarith
  have hx0 : x 0 = 1 := by
    dsimp [x]
    rw [sinusoidalSpiralRadius_def, mul_zero, Real.cos_zero, Real.one_rpow]
  have hxb : x b = 0 := by
    dsimp [x, b]
    have hmul : n * (Real.pi / (2 * n)) = Real.pi / 2 := by field_simp [hn.ne']
    rw [sinusoidalSpiralRadius_def, hmul, Real.cos_pi_div_two, Real.zero_rpow (by positivity)]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := fun u : ℝ ↦ (1 - u ^ (2 * n)) ^ (1 / (2 * n))) hcont hderiv hnonpos
  rw [hx0, hxb, intervalIntegral.integral_symm 0 1] at hsub
  have htrig1 : (∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n))) =
      ∫ t in (0 : ℝ)..b, (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1) := by
    have hsub' : (∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n))) =
        -∫ t in (0 : ℝ)..b, ((1 - x t ^ (2 * n)) ^ (1 / (2 * n))) * x' t :=
      neg_eq_iff_eq_neg.mp hsub.symm
    rw [hsub', ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [eventually_ne_endpoints 0 b] with t ⟨_, htb⟩ htmem
    rw [uIoc_of_le hb0] at htmem
    have ht0' : 0 < t := htmem.1
    have htb' : t < b := lt_of_le_of_ne htmem.2 htb
    have hmul1 : 0 < n * t := mul_pos hn ht0'
    have hmul2 : n * t < Real.pi / 2 := by
      calc n * t < n * b := mul_lt_mul_of_pos_left htb' hn
        _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
    have hsin : 0 < Real.sin (n * t) := Real.sin_pos_of_mem_Ioo ⟨hmul1, by linarith [Real.pi_pos]⟩
    have hcos : 0 < Real.cos (n * t) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmul2⟩
    have hx2n : x t ^ (2 * n) = Real.cos (n * t) ^ 2 := by
      dsimp [x]
      rw [sinusoidalSpiralRadius_def, ← Real.rpow_mul hcos.le]
      have hexp : 1 / n * (2 * n) = 2 := by field_simp [hn.ne']
      rw [hexp, Real.rpow_two]
    have hbase : (1 - x t ^ (2 * n)) ^ (1 / (2 * n)) = (Real.sin (n * t)) ^ (1 / n) := by
      rw [hx2n, ← Real.sin_sq, ← Real.rpow_two (Real.sin (n * t)), ← Real.rpow_mul hsin.le]
      congr 1
      field_simp [hn.ne']
    have hsin_add : (Real.sin (n * t)) ^ (1 / n) * Real.sin (n * t) =
        (Real.sin (n * t)) ^ (1 / n + 1) := by
      calc (Real.sin (n * t)) ^ (1 / n) * Real.sin (n * t)
          = (Real.sin (n * t)) ^ (1 / n) * (Real.sin (n * t)) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.sin (n * t)) ^ (1 / n + 1) := (Real.rpow_add hsin _ _).symm
    dsimp [x']
    rw [hbase]
    calc -((Real.sin (n * t)) ^ (1 / n) * (-(Real.cos (n * t)) ^ (1 / n - 1) * Real.sin (n * t)))
        = ((Real.sin (n * t)) ^ (1 / n) * Real.sin (n * t)) * (Real.cos (n * t)) ^ (1 / n - 1) := by
            ring
      _ = (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1) := by rw [hsin_add]
  have htrig2 : (∫ t in (0 : ℝ)..b,
        (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1)) =
      ∫ t in (0 : ℝ)..b, (Real.cos (n * t)) ^ (1 / n + 1) * (Real.sin (n * t)) ^ (1 / n - 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (a := 0) (b := b)
      (fun t : ℝ ↦ (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1)) b
    rw [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have harg : n * (b - t) = Real.pi / 2 - n * t := by dsimp [b]; field_simp [hn.ne']
    rw [harg, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, mul_comm]
  have hint_half : IntervalIntegrable
      (fun t : ℝ ↦ (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1))
      volume 0 b := by
    have hdom : IntervalIntegrable (fun t : ℝ ↦ (Real.cos (n * t)) ^ (1 / n - 1)) volume 0 b := by
      have hcomp := (intervalIntegrable_sin_rpow hn).comp_sub_left b
      rw [sub_zero, sub_self] at hcomp
      refine hcomp.symm.congr fun t _ ↦ ?_
      have harg : n * (b - t) = Real.pi / 2 - n * t := by dsimp [b]; field_simp [hn.ne']
      rw [harg, Real.sin_pi_div_two_sub]
    refine hdom.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [eventually_ne_endpoints 0 b] with t ⟨_, htb⟩ htmem
    rw [uIoc_of_le hb0] at htmem
    have ht0' : 0 < t := htmem.1
    have htb' : t < b := lt_of_le_of_ne htmem.2 htb
    have hmul1 : 0 < n * t := mul_pos hn ht0'
    have hmul2 : n * t < Real.pi / 2 := by
      calc n * t < n * b := mul_lt_mul_of_pos_left htb' hn
        _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
    have hsin : 0 < Real.sin (n * t) := Real.sin_pos_of_mem_Ioo ⟨hmul1, by linarith [Real.pi_pos]⟩
    have hcos : 0 < Real.cos (n * t) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmul2⟩
    have hsin_le : (Real.sin (n * t)) ^ (1 / n + 1) ≤ 1 :=
      Real.rpow_le_one hsin.le (Real.sin_le_one _) (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hsin.le _) (Real.rpow_nonneg hcos.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hcos.le _) hsin_le
  have hint_half' : IntervalIntegrable
      (fun t : ℝ ↦ (Real.cos (n * t)) ^ (1 / n + 1) * (Real.sin (n * t)) ^ (1 / n - 1))
      volume 0 b := by
    have hcomp := hint_half.comp_sub_left b
    rw [sub_zero, sub_self] at hcomp
    refine hcomp.symm.congr fun t _ ↦ ?_
    have harg : n * (b - t) = Real.pi / 2 - n * t := by dsimp [b]; field_simp [hn.ne']
    rw [harg, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, mul_comm]
  have hdouble :
      2 * (∫ t in (0 : ℝ)..b,
        (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1)) =
      (2 : ℝ) ^ (1 - 1 / n) *
        ∫ t in (0 : ℝ)..b, (Real.sin (n * (2 * t))) ^ (1 / n - 1) := by
    have hsum : 2 * (∫ t in (0 : ℝ)..b,
          (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1)) =
        ∫ t in (0 : ℝ)..b,
          ((Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1) +
           (Real.cos (n * t)) ^ (1 / n + 1) * (Real.sin (n * t)) ^ (1 / n - 1)) := by
      conv_lhs => rw [two_mul]
      conv_lhs => arg 2; rw [htrig2]
      exact (intervalIntegral.integral_add hint_half hint_half').symm
    rw [hsum, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [eventually_ne_endpoints 0 b] with t ⟨_, htb⟩ htmem
    rw [uIoc_of_le hb0] at htmem
    have ht0' : 0 < t := htmem.1
    have htb' : t < b := lt_of_le_of_ne htmem.2 htb
    have hmul1 : 0 < n * t := mul_pos hn ht0'
    have hmul2 : n * t < Real.pi / 2 := by
      calc n * t < n * b := mul_lt_mul_of_pos_left htb' hn
        _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
    have hsin : 0 < Real.sin (n * t) := Real.sin_pos_of_mem_Ioo ⟨hmul1, by linarith [Real.pi_pos]⟩
    have hcos : 0 < Real.cos (n * t) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmul2⟩
    have hprod_pos : 0 < Real.sin (n * t) * Real.cos (n * t) := mul_pos hsin hcos
    have hsin_split : (Real.sin (n * t)) ^ (1 / n + 1) =
        (Real.sin (n * t)) ^ (1 / n - 1) * Real.sin (n * t) ^ 2 := by
      calc (Real.sin (n * t)) ^ (1 / n + 1)
          = (Real.sin (n * t)) ^ ((1 / n - 1) + 2) := by ring_nf
        _ = (Real.sin (n * t)) ^ (1 / n - 1) * (Real.sin (n * t)) ^ (2 : ℝ) :=
            Real.rpow_add hsin _ _
        _ = (Real.sin (n * t)) ^ (1 / n - 1) * Real.sin (n * t) ^ 2 := by rw [Real.rpow_two]
    have hcos_split : (Real.cos (n * t)) ^ (1 / n + 1) =
        (Real.cos (n * t)) ^ (1 / n - 1) * Real.cos (n * t) ^ 2 := by
      calc (Real.cos (n * t)) ^ (1 / n + 1)
          = (Real.cos (n * t)) ^ ((1 / n - 1) + 2) := by ring_nf
        _ = (Real.cos (n * t)) ^ (1 / n - 1) * (Real.cos (n * t)) ^ (2 : ℝ) :=
            Real.rpow_add hcos _ _
        _ = (Real.cos (n * t)) ^ (1 / n - 1) * Real.cos (n * t) ^ 2 := by rw [Real.rpow_two]
    have hpyth :
        (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1) +
        (Real.cos (n * t)) ^ (1 / n + 1) * (Real.sin (n * t)) ^ (1 / n - 1) =
        (Real.sin (n * t) * Real.cos (n * t)) ^ (1 / n - 1) := by
      rw [hsin_split, hcos_split]
      have hfac :
          (Real.sin (n * t)) ^ (1 / n - 1) * Real.sin (n * t) ^ 2 *
            (Real.cos (n * t)) ^ (1 / n - 1) +
          (Real.cos (n * t)) ^ (1 / n - 1) * Real.cos (n * t) ^ 2 *
            (Real.sin (n * t)) ^ (1 / n - 1) =
          ((Real.sin (n * t)) ^ (1 / n - 1) * (Real.cos (n * t)) ^ (1 / n - 1)) *
            (Real.sin (n * t) ^ 2 + Real.cos (n * t) ^ 2) := by ring
      rw [hfac, Real.sin_sq_add_cos_sq, mul_one, ← Real.mul_rpow hsin.le hcos.le]
    have hsin2 : Real.sin (n * (2 * t)) = 2 * (Real.sin (n * t) * Real.cos (n * t)) := by
      have harg : n * (2 * t) = 2 * (n * t) := by ring
      rw [harg, Real.sin_two_mul]
      ring
    rw [hpyth, hsin2, Real.mul_rpow zero_le_two hprod_pos.le, ← mul_assoc,
      ← Real.rpow_add zero_lt_two]
    norm_num
  have hchange2t := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ (Real.sin (n * u)) ^ (1 / n - 1)) two_ne_zero (a := 0) (b := b)
  rw [mul_zero] at hchange2t
  have h2b : 2 * b = Real.pi / n := by dsimp [b]; field_simp [hn.ne']
  rw [h2b] at hchange2t
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ (Real.sin (n * u)) ^ (1 / n - 1)) volume 0 b := intervalIntegrable_sin_rpow hn
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (Real.sin (n * u)) ^ (1 / n - 1)) volume b (Real.pi / n) := by
    have hcomp := hint1.comp_sub_left (Real.pi / n)
    have heq1 : Real.pi / n - 0 = Real.pi / n := sub_zero _
    have heq2 : Real.pi / n - b = b := by dsimp [b]; field_simp [hn.ne']; ring
    rw [heq1, heq2] at hcomp
    refine hcomp.symm.congr fun u _ ↦ ?_
    have harg : n * (Real.pi / n - u) = Real.pi - n * u := by field_simp [hn.ne']
    rw [harg, Real.sin_pi_sub]
  have hsplit_pi : (∫ u in (0 : ℝ)..(Real.pi / n), (Real.sin (n * u)) ^ (1 / n - 1)) =
      2 * ∫ u in (0 : ℝ)..b, (Real.sin (n * u)) ^ (1 / n - 1) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    rw [integral_sin_rpow_symm hn] at hadd
    linarith
  rw [htrig1]
  have h2_rel : (2 : ℝ) ^ (1 - 1 / n) = 2 * (1 / (2 : ℝ) ^ (1 / n)) := by
    rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two]
    simp only [one_div]
  have hcomb : 2 * (∫ t in (0 : ℝ)..b,
        (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1)) =
      2 * ((1 / (2 : ℝ) ^ (1 / n)) *
        ∫ u in (0 : ℝ)..b, (Real.sin (n * u)) ^ (1 / n - 1)) := by
    calc 2 * (∫ t in (0 : ℝ)..b,
          (Real.sin (n * t)) ^ (1 / n + 1) * (Real.cos (n * t)) ^ (1 / n - 1))
        = (2 : ℝ) ^ (1 - 1 / n) *
            ∫ t in (0 : ℝ)..b, (Real.sin (n * (2 * t))) ^ (1 / n - 1) := hdouble
      _ = (2 : ℝ) ^ (1 - 1 / n) * ((2 : ℝ)⁻¹ *
            ∫ u in (0 : ℝ)..(Real.pi / n), (Real.sin (n * u)) ^ (1 / n - 1)) := by
          rw [hchange2t, smul_eq_mul]
      _ = (2 : ℝ) ^ (1 - 1 / n) * ((2 : ℝ)⁻¹ *
            (2 * ∫ u in (0 : ℝ)..b, (Real.sin (n * u)) ^ (1 / n - 1))) := by
          rw [hsplit_pi]
      _ = 2 * ((1 / (2 : ℝ) ^ (1 / n)) *
            ∫ u in (0 : ℝ)..b, (Real.sin (n * u)) ^ (1 / n - 1)) := by
          rw [h2_rel]
          ring
  linarith

/-- Theorem 1 (`\label{fundamental_integral_theorem}`, `\eqref{fundamental_identity}`):
for any positive real exponent `n > 0`,
`∫ r in 0..1, (√(1 - r^(2n)))⁻¹ = 2^(1/n) * ∫ x in 0..1, (1 - x^(2n))^(1/(2n))`. -/
theorem fundamental_integral_theorem {n : ℝ} (hn : 0 < n) :
    (∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
      (2 : ℝ) ^ (1 / n) * ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) := by
  rw [integral_lame_quadrant_eq_trig hn, integral_sin_rpow_eq_arcLength hn]
  have h2ne : (2 : ℝ) ^ (1 / n) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  field_simp [h2ne]

/-- Positive-integer statement of Theorem 1. -/
theorem fundamental_integral_theorem_nat {n : ℕ} (hn : 0 < n) :
    (∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * (n : ℝ))))⁻¹) =
      (2 : ℝ) ^ (1 / (n : ℝ)) *
        ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * (n : ℝ))) ^ (1 / (2 * (n : ℝ))) :=
  fundamental_integral_theorem (Nat.cast_pos.mpr hn)

/-- Levin's 2006 squircle–lemniscate integral identity (`\eqref{alevin_eqn}`), the `n = 2`
special case of Theorem 1: `∫ r in 0..1, (√(1 - r^4))⁻¹ = √2 * ∫ x in 0..1, (1 - x^4)^(1/4)`. -/
theorem levin_integral_identity :
    (∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ 4))⁻¹) =
      Real.sqrt 2 * ∫ x in (0 : ℝ)..1, (1 - x ^ 4) ^ ((1 : ℝ) / 4) := by
  have h := fundamental_integral_theorem (n := 2) zero_lt_two
  norm_num [Real.sqrt_eq_rpow] at h ⊢
  exact h

private lemma integral_rpow_one_sub_eq_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hconv := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hre : (Complex.betaIntegral a b).re =
      ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    rw [Complex.betaIntegral, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hconv]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [eventually_ne_endpoints 0 1] with t ⟨_, ht1⟩ htmem
    rw [uIoc_of_le zero_le_one] at htmem
    have ht0' : 0 < t := htmem.1
    have ht1' : t < 1 := lt_of_le_of_ne htmem.2 ht1
    have h1 : ((t : ℂ) ^ ((a : ℂ) - 1)) = ((t ^ (a - 1) : ℝ) : ℂ) := by
      have hexp : ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hexp, ← Complex.ofReal_cpow ht0'.le]
    have h2 : ((1 - (t : ℂ)) ^ ((b : ℂ) - 1)) = (((1 - t) ^ (b - 1) : ℝ) : ℂ) := by
      have hsub : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
      have hexp : ((b : ℂ) - 1) = ((b - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hsub, hexp, ← Complex.ofReal_cpow (sub_pos.mpr ht1').le]
    rw [Complex.reCLM_apply, h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hb)]
  have hga : Complex.Gamma (a : ℂ) = ((Real.Gamma a : ℝ) : ℂ) := Complex.Gamma_ofReal a
  have hgb : Complex.Gamma (b : ℂ) = ((Real.Gamma b : ℝ) : ℂ) := Complex.Gamma_ofReal b
  have hgab : Complex.Gamma ((a : ℂ) + (b : ℂ)) = ((Real.Gamma (a + b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
  rw [hga, hgb, hgab, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma integral_rpow_subst_unit {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (∫ x in (0 : ℝ)..1, (1 - x ^ α) ^ β) =
      (1 / α) * ∫ t in (0 : ℝ)..1, t ^ (1 / α - 1) * (1 - t) ^ β := by
  let f : ℝ → ℝ := fun t ↦ t ^ (1 / α)
  let f' : ℝ → ℝ := fun t ↦ (1 / α) * t ^ (1 / α - 1)
  have hcont : ContinuousOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by positivity))
  have hderiv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt f (f' t) t := by
    intro t ht
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    exact Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
  have hnonneg : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ f' t := by
    intro t ht
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    dsimp [f']
    exact mul_nonneg (one_div_nonneg.mpr hα.le) (Real.rpow_nonneg ht.1.le _)
  have hf0 : f 0 = 0 := Real.zero_rpow (by positivity)
  have hf1 : f 1 = 1 := Real.one_rpow _
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun x : ℝ ↦ (1 - x ^ α) ^ β) hcont hderiv hnonneg
  rw [hf0, hf1] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventually_ne_endpoints 0 1] with t _ htmem
  rw [uIoc_of_le zero_le_one] at htmem
  have ht0' : 0 < t := htmem.1
  have hfa : f t ^ α = t := by
    dsimp [f]
    rw [← Real.rpow_mul ht0'.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  simp only [Function.comp_apply, hfa, f']
  ring

/-- Beta and Gamma function evaluation of the Lamé quadrant integral
(Section 3 Remark 1 of `arXiv:2601.17358v5`):
`∫ x in 0..1, (1 - x^(2n))^(1/(2n)) = Real.Gamma (1 / (2n)) ^ 2 / (4 n Real.Gamma (1 / n))`. -/
theorem lame_quadrant_beta_gamma_eq {n : ℝ} (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n))) =
      Real.Gamma (1 / (2 * n)) ^ 2 / (4 * n * Real.Gamma (1 / n)) := by
  have h2n : 0 < 2 * n := by positivity
  have hpos1 : 0 < 1 / (2 * n) := one_div_pos.mpr h2n
  have hpos2 : 0 < 1 + 1 / (2 * n) := by linarith
  rw [integral_rpow_subst_unit h2n (1 / (2 * n))]
  have hbeta := integral_rpow_one_sub_eq_beta hpos1 hpos2
  rw [add_sub_cancel_left] at hbeta
  rw [hbeta]
  have hg1 : Real.Gamma (1 + 1 / (2 * n)) = (1 / (2 * n)) * Real.Gamma (1 / (2 * n)) := by
    rw [add_comm, Real.Gamma_add_one hpos1.ne']
  have hsum : 1 / (2 * n) + (1 + 1 / (2 * n)) = 1 / n + 1 := by field_simp [hn.ne']; ring
  have hg2 : Real.Gamma (1 / n + 1) = (1 / n) * Real.Gamma (1 / n) :=
    Real.Gamma_add_one (one_div_pos.mpr hn).ne'
  rw [hg1, hsum, hg2]
  have hg_ne : Real.Gamma (1 / n) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hn)).ne'
  field_simp [hn.ne', hg_ne]
  ring

/-- Intermediate Beta/Gamma identity for the sinusoidal spiral half-leaf integral
(Section 3 Remark 1 of `arXiv:2601.17358v5`):
`∫ r in 0..1, (√(1 - r^(2n)))⁻¹ = √π * Γ(1/(2n)) / (2 n Γ(1/(2n) + 1/2))`. -/
theorem sinusoidal_half_leaf_gamma_intermediate {n : ℝ} (hn : 0 < n) :
    (∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
      Real.sqrt Real.pi * Real.Gamma (1 / (2 * n)) /
        (2 * n * Real.Gamma (1 / (2 * n) + 1 / 2)) := by
  have h2n : 0 < 2 * n := by positivity
  have hcongr : (∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
      ∫ r in (0 : ℝ)..1, (1 - r ^ (2 * n)) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    have hnonneg : 0 ≤ 1 - r ^ (2 * n) :=
      sub_nonneg.mpr (Real.rpow_le_one hr.1 hr.2 h2n.le)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hnonneg]
  rw [hcongr, integral_rpow_subst_unit h2n (-(1 / 2 : ℝ))]
  have hexp : -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 := by norm_num
  rw [hexp, integral_rpow_one_sub_eq_beta (one_div_pos.mpr h2n) (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp [hn.ne']

/-- Direct Beta and Gamma function evaluation of the sinusoidal spiral half-leaf integral via
Legendre's duplication formula (Section 3 Remark 1 of `arXiv:2601.17358v5`):
`∫ r in 0..1, (√(1 - r^(2n)))⁻¹ = Real.Gamma (1 / (2n)) ^ 2 / (2^(2 - 1/n) n Real.Gamma (1/n))`. -/
theorem sinusoidal_half_leaf_beta_gamma_eq {n : ℝ} (hn : 0 < n) :
    (∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
      Real.Gamma (1 / (2 * n)) ^ 2 / ((2 : ℝ) ^ (2 - 1 / n) * n * Real.Gamma (1 / n)) := by
  rw [sinusoidal_half_leaf_gamma_intermediate hn]
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / (2 * n))
  have h2s : 2 * (1 / (2 * n)) = 1 / n := by field_simp [hn.ne']
  rw [h2s] at hdup
  have hg_ne : Real.Gamma (1 / n) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hn)).ne'
  have hg_half_ne : Real.Gamma (1 / (2 * n) + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_rel : (2 : ℝ) ^ (2 - 1 / n) = 2 * (2 : ℝ) ^ (1 - 1 / n) := by
    calc (2 : ℝ) ^ (2 - 1 / n) = (2 : ℝ) ^ (1 + (1 - 1 / n)) := by ring_nf
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - 1 / n) := Real.rpow_add zero_lt_two _ _
      _ = 2 * (2 : ℝ) ^ (1 - 1 / n) := by rw [Real.rpow_one]
  rw [div_eq_div_iff (by positivity) (by positivity), h2_rel]
  calc Real.sqrt Real.pi * Real.Gamma (1 / (2 * n)) *
        (2 * (2 : ℝ) ^ (1 - 1 / n) * n * Real.Gamma (1 / n))
      = 2 * n * Real.Gamma (1 / (2 * n)) *
          (Real.Gamma (1 / n) * (2 : ℝ) ^ (1 - 1 / n) * Real.sqrt Real.pi) := by ring
    _ = 2 * n * Real.Gamma (1 / (2 * n)) *
          (Real.Gamma (1 / (2 * n)) * Real.Gamma (1 / (2 * n) + 1 / 2)) := by rw [← hdup]
    _ = Real.Gamma (1 / (2 * n)) ^ 2 * (2 * n * Real.Gamma (1 / (2 * n) + 1 / 2)) := by ring

/-- Second proof of Theorem 1 (`\eqref{fundamental_identity}`) by comparing the Beta and Gamma
evaluations of both integrals (Section 3 Remark 1 of `arXiv:2601.17358v5`). -/
theorem fundamental_integral_theorem_of_beta_gamma {n : ℝ} (hn : 0 < n) :
    (∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
      (2 : ℝ) ^ (1 / n) * ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) := by
  rw [sinusoidal_half_leaf_beta_gamma_eq hn, lame_quadrant_beta_gamma_eq hn]
  have hg_ne : Real.Gamma (1 / n) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hn)).ne'
  have h2ne : (2 : ℝ) ^ (2 - 1 / n) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h2_rel : (2 : ℝ) ^ (1 / n) * (2 : ℝ) ^ (2 - 1 / n) = 4 := by
    rw [← Real.rpow_add zero_lt_two]
    norm_num
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  calc Real.Gamma (1 / (2 * n)) ^ 2 * (4 * n * Real.Gamma (1 / n))
      = 4 * (Real.Gamma (1 / (2 * n)) ^ 2 * n * Real.Gamma (1 / n)) := by ring
    _ = ((2 : ℝ) ^ (1 / n) * (2 : ℝ) ^ (2 - 1 / n)) *
          (Real.Gamma (1 / (2 * n)) ^ 2 * n * Real.Gamma (1 / n)) := by rw [h2_rel]
    _ = (2 : ℝ) ^ (1 / n) * Real.Gamma (1 / (2 * n)) ^ 2 *
          ((2 : ℝ) ^ (2 - 1 / n) * n * Real.Gamma (1 / n)) := by ring

end Papers.arxiv_2601_17358
