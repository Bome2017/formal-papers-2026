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
public import Papers.arxiv_2601_17358.PolarGeometry

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sinusoidal Spirals and Policles

Formalization of Section 7 of Fiedorowicz and Ramalingam (`arXiv:2601.17358v5`): the arc-length
and radial-sector-area identity `l = 2 a √n` relating sinusoidal spirals `r^n = cos(n θ)` and
policles `r^4 = n sin^2(n θ) / (1 - |cos(n θ)|^(2n))`, together with its Keplerian-versus-uniform
motion duality.

## Main declarations

- `Papers.arxiv_2601_17358.sinusoidalSpiralPoint_zero`,
  `Papers.arxiv_2601_17358.policlePoint_zero`: confirmation that both curves pass through the
  common reference point `P = (1, 0)` at `θ = 0`.
- `Papers.arxiv_2601_17358.policleCorrespondenceAngle`: polar angle
  `β = arccos((cos(n α))^n) / n` of the point `C` on `r^n = cos(n θ)` satisfying
  `‖C‖ = ‖B‖^n = cos(n α)`.
- `Papers.arxiv_2601_17358.policlePoint_radial_projection`: radial projection relation between
  `B = sinusoidalSpiralPoint n α` and `B' = policlePoint n α`.
- `Papers.arxiv_2601_17358.policle_spiral_relation`,
  `Papers.arxiv_2601_17358.policle_spiral_volume_relation`,
  `Papers.arxiv_2601_17358.policle_spiral_volume_relation_of_le_two_pi`,
  `Papers.arxiv_2601_17358.policle_spiral_volume_relation_firstQuadrant`,
  `Papers.arxiv_2601_17358.policle_spiral_volume_relation_ge_quarter`,
  `Papers.arxiv_2601_17358.policle_spiral_volume_relation_nat`: Theorem 12 (eqs. (36)–(37)),
  proving `l = 2 * a * √n` for `n > 0` (and `n : ℕ`, `n > 0`) and `0 ≤ α ≤ π / (2 n)`, where
  `l` is the sinusoidal spiral arc length from `C` to `P = (1, 0)` and `a` is the policular
  sector area on `0 ≤ θ ≤ α`.
- `Papers.arxiv_2601_17358.policle_kepler_uniform_sector_arc_duality`,
  `Papers.arxiv_2601_17358.policle_kepler_uniform_sector_volume_arc_duality`,
  `Papers.arxiv_2601_17358.policle_kepler_uniform_sector_volume_arc_duality_of_sub_le_two_pi`,
  `Papers.arxiv_2601_17358.policle_kepler_uniform_rate_duality`,
  `Papers.arxiv_2601_17358.exists_policle_kepler_uniform_rate_duality_witness`: Keplerian motion
  around the policle versus uniform motion along the sinusoidal spiral (Section 7 concluding
  remark).

## Source correspondence

- Section 7, Theorem 12 (eqs. (36)–(37), Figure 4):
  `sinusoidalSpiralPoint_zero`, `policlePoint_zero`, `policleCorrespondenceAngle`,
  `policlePoint_radial_projection`, `policle_spiral_relation`,
  `policle_spiral_volume_relation`, `policle_spiral_volume_relation_of_le_two_pi`,
  `policle_spiral_volume_relation_firstQuadrant`, `policle_spiral_volume_relation_ge_quarter`,
  `policle_spiral_volume_relation_nat`.
- Section 7, concluding dynamical remark:
  `policle_kepler_uniform_sector_arc_duality`,
  `policle_kepler_uniform_sector_volume_arc_duality`,
  `policle_kepler_uniform_sector_volume_arc_duality_of_sub_le_two_pi`,
  `policle_kepler_uniform_rate_duality`, `exists_policle_kepler_uniform_rate_duality_witness`.

## Formalization Notes

- For real `n > 0`, `policle_spiral_relation` holds unconditionally via the polar-area integral
  `polarSectorArea`. For the 2D Lebesgue measure `volume (polarSectorSet (policleRadius n) 0 α)`
  to equal `ENNReal.ofReal (polarSectorArea ...)`, the polar sector must not wrap past `2 π` and
  self-overlap (`α ≤ 2 π`, which holds unconditionally for `1 / 4 ≤ n` and in the first quadrant
  `α ≤ π / 2` for all `n > 0`; cf. Section 1).
-/

public section

namespace Papers.arxiv_2601_17358

open Real Set MeasureTheory

private lemma eventually_ne_pair_pol (a b : ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a ∧ t ≠ b :=
  Filter.Eventually.and (compl_mem_ae_iff.mpr (measure_singleton a))
    (compl_mem_ae_iff.mpr (measure_singleton b))

/-- Polar angle `β = arccos((cos(n α))^n) / n` of the point `C` on the sinusoidal spiral
`r^n = cos(n θ)` in `0 ≤ θ ≤ π / (2 n)` satisfying `‖C‖ = ‖B‖^n = cos(n α)`. -/
noncomputable def policleCorrespondenceAngle (n α : ℝ) : ℝ :=
  Real.arccos ((Real.cos (n * α)) ^ n) / n

theorem policleCorrespondenceAngle_def (n α : ℝ) :
    policleCorrespondenceAngle n α = Real.arccos ((Real.cos (n * α)) ^ n) / n := by
  unfold policleCorrespondenceAngle; rfl

private lemma cos_mul_nonneg_of_mem_Icc {n α : ℝ} (hn : 0 < n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / (2 * n)) : 0 ≤ Real.cos (n * α) := by
  have hmul1 : 0 ≤ n * α := mul_nonneg hn.le hα0
  have hmul2 : n * α ≤ Real.pi / 2 := by
    calc n * α ≤ n * (Real.pi / (2 * n)) := mul_le_mul_of_nonneg_left hα1 hn.le
      _ = Real.pi / 2 := by field_simp [hn.ne']
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hmul2⟩

private lemma sin_mul_pos_of_Ioc {n θ : ℝ} (hn : 0 < n)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi / (2 * n)) : 0 < Real.sin (n * θ) := by
  have hmul1 : 0 < n * θ := mul_pos hn hθ0
  have hmul2 : n * θ ≤ Real.pi / 2 := by
    calc n * θ ≤ n * (Real.pi / (2 * n)) := mul_le_mul_of_nonneg_left hθ1 hn.le
      _ = Real.pi / 2 := by field_simp [hn.ne']
  exact Real.sin_pos_of_mem_Ioo ⟨hmul1, by linarith [Real.pi_pos]⟩

private lemma policleRadius_sq_le_sqrt_max {n : ℝ} (hn : 0 < n) (θ : ℝ) :
    policleRadius n θ ^ 2 ≤ Real.sqrt (max (2 * n) 1) := by
  have hmax_ge_one : (1 : ℝ) ≤ max (2 * n) 1 := le_max_right _ _
  by_cases hs : Real.sin (n * θ) = 0
  · have h1 : policleRadius n θ = 1 := policleRadius_eq_one_of_sin_eq_zero hs
    rw [h1, one_pow]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (max (2 * n) 1) := Real.sqrt_le_sqrt hmax_ge_one
  · have h4 := policleRadius_rpow_four hn hs
    have hcos_le : |Real.cos (n * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hsin_ne : 0 < Real.sin (n * θ) ^ 2 := sq_pos_of_ne_zero hs
    have hcos_lt : |Real.cos (n * θ)| < 1 := by
      rw [abs_lt]
      have hpy := Real.cos_sq_add_sin_sq (n * θ)
      constructor <;> nlinarith [Real.neg_one_le_cos (n * θ), Real.cos_le_one (n * θ)]
    have h1c_pos : 0 < 1 - |Real.cos (n * θ)| := sub_pos.mpr hcos_lt
    have hden_lb : min (2 * n) 1 * (1 - |Real.cos (n * θ)|) ≤
        1 - |Real.cos (n * θ)| ^ (2 * n) := by
      rcases le_total 1 (2 * n) with h2n1 | h2n1
      · rw [min_eq_right h2n1, one_mul]
        have hpow_le : |Real.cos (n * θ)| ^ (2 * n) ≤ |Real.cos (n * θ)| := by
          rcases eq_or_lt_of_le (abs_nonneg (Real.cos (n * θ))) with hc0 | hc0
          · rw [← hc0, Real.zero_rpow (by positivity)]
          · calc |Real.cos (n * θ)| ^ (2 * n) ≤ |Real.cos (n * θ)| ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hc0 hcos_le h2n1
              _ = |Real.cos (n * θ)| := Real.rpow_one _
        linarith
      · rw [min_eq_left h2n1]
        have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 * n) (w₂ := 1 - 2 * n)
          (p₁ := |Real.cos (n * θ)|) (p₂ := 1) (by positivity) (by linarith)
          (abs_nonneg _) zero_le_one (by ring)
        rw [Real.one_rpow, mul_one, mul_one] at hgm
        linarith
    have hsin_ub : Real.sin (n * θ) ^ 2 ≤ 2 * (1 - |Real.cos (n * θ)|) := by
      have hpy := Real.cos_sq_add_sin_sq (n * θ)
      have hsq : Real.cos (n * θ) ^ 2 = |Real.cos (n * θ)| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (Real.cos (n * θ))]
    have hmin_pos : 0 < min (2 * n) 1 := lt_min (by positivity) zero_lt_one
    have hden_pos : 0 < 1 - |Real.cos (n * θ)| ^ (2 * n) :=
      lt_of_lt_of_le (mul_pos hmin_pos h1c_pos) hden_lb
    have hquot_le : n * Real.sin (n * θ) ^ 2 / (1 - |Real.cos (n * θ)| ^ (2 * n)) ≤
        max (2 * n) 1 := by
      rw [div_le_iff₀ hden_pos]
      have hmax_mul : max (2 * n) 1 * min (2 * n) 1 = 2 * n := by
        rw [max_mul_min, mul_one]
      calc n * Real.sin (n * θ) ^ 2
          ≤ n * (2 * (1 - |Real.cos (n * θ)|)) := mul_le_mul_of_nonneg_left hsin_ub hn.le
        _ = (max (2 * n) 1 * min (2 * n) 1) * (1 - |Real.cos (n * θ)|) := by
              rw [hmax_mul]; ring
        _ = max (2 * n) 1 * (min (2 * n) 1 * (1 - |Real.cos (n * θ)|)) := by ring
        _ ≤ max (2 * n) 1 * (1 - |Real.cos (n * θ)| ^ (2 * n)) :=
              mul_le_mul_of_nonneg_left hden_lb (by positivity)
    have hsq_sq : (policleRadius n θ ^ 2) ^ 2 = policleRadius n θ ^ 4 := by ring
    have hr_nonneg : 0 ≤ policleRadius n θ ^ 2 := sq_nonneg _
    calc policleRadius n θ ^ 2 = Real.sqrt ((policleRadius n θ ^ 2) ^ 2) :=
          (Real.sqrt_sq hr_nonneg).symm
      _ = Real.sqrt (policleRadius n θ ^ 4) := by rw [hsq_sq]
      _ ≤ Real.sqrt (max (2 * n) 1) := Real.sqrt_le_sqrt (h4.le.trans hquot_le)

private lemma intervalIntegrable_policleRadius_sq {n : ℝ} (hn : 0 < n) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 / 2) * policleRadius n θ ^ 2) volume a b := by
  have hmeas : Measurable (fun θ : ℝ ↦ (1 / 2) * policleRadius n θ ^ 2) := by
    simp_rw [policleRadius_def]
    have hset : MeasurableSet {θ : ℝ | Real.sin (n * θ) = 0} :=
      isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_id))
        continuous_const |>.measurableSet
    refine Measurable.const_mul (Measurable.pow_const ?_ 2) _
    exact Measurable.ite hset measurable_const (by fun_prop)
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2) * Real.sqrt (max (2 * n) 1)) volume a b :=
    intervalIntegrable_const
  refine hdom.mono_fun' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun θ ↦ ?_
  dsimp only
  have hnonneg : 0 ≤ (1 / 2) * policleRadius n θ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_left (policleRadius_sq_le_sqrt_max hn θ) (by norm_num)

private lemma policle_sector_subinterval {n α₀ α : ℝ} (hn : 0 < n)
    (hα₀ : 0 < α₀) (hα₀α : α₀ ≤ α) (hα : α ≤ Real.pi / (2 * n)) :
    polarSectorArea (policleRadius n) α₀ α =
      (1 / (2 * Real.sqrt n)) *
        ∫ r in (Real.cos (n * α))..(Real.cos (n * α₀)), (Real.sqrt (1 - r ^ (2 * n)))⁻¹ := by
  let f : ℝ → ℝ := fun θ ↦ Real.cos (n * θ)
  let f' : ℝ → ℝ := fun θ ↦ -n * Real.sin (n * θ)
  have hcont : ContinuousOn f (uIcc α₀ α) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hderiv : ∀ θ ∈ Ioo (min α₀ α) (max α₀ α), HasDerivAt f (f' θ) θ := by
    intro θ _
    have hlin : HasDerivAt (fun t : ℝ ↦ n * t) n θ := by
      simpa using (hasDerivAt_id θ).const_mul n
    have hc := (Real.hasDerivAt_cos (n * θ)).comp θ hlin
    exact hc.congr_deriv (by dsimp [f']; ring)
  have hnonpos : ∀ θ ∈ Ioo (min α₀ α) (max α₀ α), f' θ ≤ 0 := by
    intro θ hθ
    rw [min_eq_left hα₀α, max_eq_right hα₀α] at hθ
    have hsin : 0 ≤ Real.sin (n * θ) :=
      (sin_mul_pos_of_Ioc hn (hα₀.trans hθ.1) (hθ.2.le.trans hα)).le
    dsimp [f']
    nlinarith
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := fun r : ℝ ↦ (Real.sqrt (1 - r ^ (2 * n)))⁻¹) hcont hderiv hnonpos
  dsimp [f] at hsub
  rw [intervalIntegral.integral_symm (Real.cos (n * α)) (Real.cos (n * α₀))] at hsub
  have hsub' : (∫ r in (Real.cos (n * α))..(Real.cos (n * α₀)),
        (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
      -∫ x in α₀..α, (Real.sqrt (1 - Real.cos (n * x) ^ (2 * n)))⁻¹ * f' x := by
    linarith
  rw [polarSectorArea_def, hsub', ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventually_ne_pair_pol α₀ α] with θ ⟨hθα₀, _⟩ hθmem
  rw [uIoc_of_le hα₀α] at hθmem
  have hθ_pos : 0 < θ := hα₀.trans hθmem.1
  have hsin_pos : 0 < Real.sin (n * θ) := sin_mul_pos_of_Ioc hn hθ_pos (hθmem.2.trans hα)
  have hcos_nonneg : 0 ≤ Real.cos (n * θ) :=
    cos_mul_nonneg_of_mem_Icc hn hθ_pos.le (hθmem.2.trans hα)
  have hcos_lt : Real.cos (n * θ) < 1 := by
    have hpy := Real.cos_sq_add_sin_sq (n * θ)
    have hs2 : 0 < Real.sin (n * θ) ^ 2 := sq_pos_of_ne_zero hsin_pos.ne'
    nlinarith [Real.neg_one_le_cos (n * θ)]
  have hden_pos : 0 < 1 - Real.cos (n * θ) ^ (2 * n) := by
    have hpow : Real.cos (n * θ) ^ (2 * n) < 1 :=
      Real.rpow_lt_one hcos_nonneg hcos_lt (by positivity)
    linarith
  have hpol_sq : policleRadius n θ ^ 2 =
      Real.sqrt n * Real.sin (n * θ) / Real.sqrt (1 - Real.cos (n * θ) ^ (2 * n)) := by
    have h4 := policleRadius_rpow_four hn hsin_pos.ne'
    rw [abs_of_nonneg hcos_nonneg] at h4
    have hsq_sq : (policleRadius n θ ^ 2) ^ 2 = policleRadius n θ ^ 4 := by ring
    have hr_nonneg : 0 ≤ policleRadius n θ ^ 2 := sq_nonneg _
    have hnum_nonneg : 0 ≤ n * Real.sin (n * θ) ^ 2 := by positivity
    calc policleRadius n θ ^ 2 = Real.sqrt ((policleRadius n θ ^ 2) ^ 2) :=
          (Real.sqrt_sq hr_nonneg).symm
      _ = Real.sqrt (policleRadius n θ ^ 4) := by rw [hsq_sq]
      _ = Real.sqrt (n * Real.sin (n * θ) ^ 2 / (1 - Real.cos (n * θ) ^ (2 * n))) := by rw [h4]
      _ = Real.sqrt (n * Real.sin (n * θ) ^ 2) / Real.sqrt (1 - Real.cos (n * θ) ^ (2 * n)) :=
            Real.sqrt_div hnum_nonneg _
      _ = (Real.sqrt n * Real.sqrt (Real.sin (n * θ) ^ 2)) /
            Real.sqrt (1 - Real.cos (n * θ) ^ (2 * n)) := by
            rw [Real.sqrt_mul hn.le]
      _ = Real.sqrt n * Real.sin (n * θ) / Real.sqrt (1 - Real.cos (n * θ) ^ (2 * n)) := by
            rw [Real.sqrt_sq hsin_pos.le]
  have hsqrt_n_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hsqrt_n_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hden_ne : Real.sqrt (1 - Real.cos (n * θ) ^ (2 * n)) ≠ 0 :=
    (Real.sqrt_pos.mpr hden_pos).ne'
  dsimp only [f']
  rw [hpol_sq]
  calc (1 / 2) * (Real.sqrt n * Real.sin (n * θ) / Real.sqrt (1 - Real.cos (n * θ) ^ (2 * n)))
      = (1 / (2 * Real.sqrt n)) *
          ((Real.sqrt n * Real.sqrt n) * Real.sin (n * θ) /
            Real.sqrt (1 - Real.cos (n * θ) ^ (2 * n))) := by
          field_simp [hsqrt_n_ne, hden_ne]
    _ = (1 / (2 * Real.sqrt n)) *
          -((Real.sqrt (1 - Real.cos (n * θ) ^ (2 * n)))⁻¹ * (-n * Real.sin (n * θ))) := by
          rw [hsqrt_n_sq]
          ring

private lemma intervalIntegrable_inv_sqrt_one_sub_rpow_pol {n : ℝ} (hn : 0 < n) :
    IntervalIntegrable (fun r : ℝ ↦ (Real.sqrt (1 - r ^ (2 * n)))⁻¹) volume 0 1 := by
  have h2n : 0 < 2 * n := by positivity
  have hgt : -(1 / 2 : ℝ) > -1 := by norm_num
  have hdom : IntervalIntegrable
      (fun r : ℝ ↦ (min 1 (2 * n)) ^ (-(1 / 2 : ℝ)) * (1 - r) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hgt
    have hcomp := h1.comp_sub_left 1
    rw [sub_zero, sub_self] at hcomp
    exact hcomp.symm.const_mul _
  have hmin_pos : 0 < min 1 (2 * n) := lt_min zero_lt_one h2n
  refine hdom.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [eventually_ne_pair_pol 0 1] with r ⟨hr0, hr1⟩ hrmem
  rw [uIoc_of_le zero_le_one] at hrmem
  have hr0' : 0 < r := hrmem.1
  have hr1' : r < 1 := lt_of_le_of_ne hrmem.2 hr1
  have hr2n_lt : r ^ (2 * n) < 1 := Real.rpow_lt_one hr0'.le hr1' h2n
  have hsub_pos : 0 < 1 - r ^ (2 * n) := sub_pos.mpr hr2n_lt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1'
  have hmean : min 1 (2 * n) * (1 - r) ≤ 1 - r ^ (2 * n) := by
    rcases le_total 1 (2 * n) with h2n1 | h2n1
    · rw [min_eq_left h2n1, one_mul]
      have hpow_le : r ^ (2 * n) ≤ r := by
        calc r ^ (2 * n) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0' hr1'.le h2n1
          _ = r := Real.rpow_one r
      linarith
    · rw [min_eq_right h2n1]
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 * n) (w₂ := 1 - 2 * n)
        (p₁ := r) (p₂ := 1) h2n.le (by linarith) hr0'.le zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one] at hgm
      linarith
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.sqrt_eq_rpow,
    ← Real.rpow_neg hsub_pos.le, ← Real.mul_rpow hmin_pos.le h1r_pos.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hmin_pos h1r_pos) hmean (by norm_num)

private lemma tendsto_intervalIntegral_right_pol {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 1) volume) {a : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k < 1)
    (hat : Filter.Tendsto a Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k : ℕ ↦ ∫ x in (0 : ℝ)..(a k), f x) Filter.atTop
      (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  have heq : (fun k : ℕ ↦ ∫ x in (0 : ℝ)..(a k), f x) =
      fun k : ℕ ↦ ∫ x in Ioc (0 : ℝ) 1, (Ioc (0 : ℝ) (a k)).indicator f x := by
    ext k
    have hinter : Ioc (0 : ℝ) 1 ∩ Ioc (0 : ℝ) (a k) = Ioc (0 : ℝ) (a k) :=
      inter_eq_right.mpr (Ioc_subset_Ioc_right (ha1 k).le)
    rw [intervalIntegral.integral_of_le (ha0 k),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter]
  rw [heq, intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ ‖f x‖) ?_ ?_ hf.norm ?_
  · exact Filter.Eventually.of_forall fun k ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc
  · refine Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_
    exact norm_indicator_le_norm_self f x
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx1 hx
    have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hev : ∀ᶠ k : ℕ in Filter.atTop, x ≤ a k :=
      hat.eventually (Ici_mem_nhds hx_lt)
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with k hxk
    have hmem : x ∈ Ioc (0 : ℝ) (a k) := ⟨hx.1, hxk⟩
    rw [Set.indicator_of_mem hmem]

/-- Theorem 12 (Section 7 of `arXiv:2601.17358v5`): for `n > 0` and `0 ≤ α ≤ π / (2 n)`, let
`B = sinusoidalSpiralPoint n α`, `B' = policlePoint n α` be its radial projection onto the
policle, and `C = sinusoidalSpiralPoint n (policleCorrespondenceAngle n α)` be the point on the
same sector of the sinusoidal spiral with `‖C‖ = ‖B‖^n = cos(n α)`. Then the arc length `l` of
the sinusoidal spiral from `C` to `P = (1, 0)` and the area `a` of the policular sector `O P B'`
satisfy `l = 2 * a * √n`. -/
theorem policle_spiral_relation {n α : ℝ} (hn : 0 < n) (hα0 : 0 ≤ α)
    (hα1 : α ≤ Real.pi / (2 * n)) :
    let B := sinusoidalSpiralPoint n α
    let C := sinusoidalSpiralPoint n (policleCorrespondenceAngle n α)
    ‖C‖ = ‖B‖ ^ n ∧ ‖B‖ ^ n = Real.cos (n * α) ∧
      (∫ θ in (0 : ℝ)..(policleCorrespondenceAngle n α),
        (Real.cos (n * θ)) ^ (1 / n - 1)) =
      2 * polarSectorArea (policleRadius n) 0 α * Real.sqrt n := by
  have hcos_nonneg : 0 ≤ Real.cos (n * α) := cos_mul_nonneg_of_mem_Icc hn hα0 hα1
  have hcos_le_one : Real.cos (n * α) ≤ 1 := Real.cos_le_one _
  have hBn : ‖sinusoidalSpiralPoint n α‖ ^ n = Real.cos (n * α) := by
    rw [sinusoidalSpiralPoint_def,
      norm_polarPoint_of_nonneg (sinusoidalSpiralRadius_nonneg hcos_nonneg),
      sinusoidalSpiralRadius_rpow hn.ne' hcos_nonneg]
  have hCn : ‖sinusoidalSpiralPoint n (policleCorrespondenceAngle n α)‖ = Real.cos (n * α) := by
    have hpow_nonneg : 0 ≤ (Real.cos (n * α)) ^ n := Real.rpow_nonneg hcos_nonneg n
    have hpow_le : (Real.cos (n * α)) ^ n ≤ 1 := Real.rpow_le_one hcos_nonneg hcos_le_one hn.le
    have hcos_β : Real.cos (n * policleCorrespondenceAngle n α) = (Real.cos (n * α)) ^ n := by
      rw [policleCorrespondenceAngle_def, mul_div_cancel₀ _ hn.ne',
        Real.cos_arccos (by linarith) hpow_le]
    rw [sinusoidalSpiralPoint_def,
      norm_polarPoint_of_nonneg (sinusoidalSpiralRadius_nonneg (by linarith)),
      sinusoidalSpiralRadius_def, hcos_β, ← Real.rpow_mul hcos_nonneg,
      mul_one_div_cancel hn.ne', Real.rpow_one]
  refine ⟨hCn.trans hBn.symm, hBn, ?_⟩
  have harc := sinusoidalSpiral_arcLength_eq hn hcos_nonneg hcos_le_one le_rfl
  have h1_eq : Real.arccos ((1 : ℝ) ^ n) / n = 0 := by
    rw [Real.one_rpow, Real.arccos_one, zero_div]
  rw [h1_eq, ← policleCorrespondenceAngle_def, sinusoidalArcLength_def] at harc
  rw [harc]
  have hsqrt_n_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hsqrt_n_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have harea : polarSectorArea (policleRadius n) 0 α =
      (1 / (2 * Real.sqrt n)) *
        ∫ r in (Real.cos (n * α))..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹ := by
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · simp [polarSectorArea_def]
    let seq : ℕ → ℝ := fun k : ℕ ↦ α / ((k : ℝ) + 2)
    have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ by
      dsimp [seq]
      positivity
    have hseq_lt : ∀ k : ℕ, seq k < α := fun k ↦ by
      dsimp [seq]
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_lt_self hα_pos hk
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1))
            Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
        refine h1.congr fun k ↦ ?_
        push_cast
        ring
      simpa [seq, div_eq_mul_inv] using h0.const_mul α
    have h_lhs_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ polarSectorArea (policleRadius n) (seq k) α)
          Filter.atTop (nhds (polarSectorArea (policleRadius n) 0 α)) := by
      have hsplit : ∀ k : ℕ, polarSectorArea (policleRadius n) (seq k) α =
          polarSectorArea (policleRadius n) 0 α -
            polarSectorArea (policleRadius n) 0 (seq k) := fun k ↦ by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_policleRadius_sq hn 0 (seq k))
          (intervalIntegrable_policleRadius_sq hn (seq k) α)
        rw [polarSectorArea_def, polarSectorArea_def, polarSectorArea_def]
        linarith
      simp_rw [hsplit]
      suffices h0 : Filter.Tendsto (fun k : ℕ ↦ polarSectorArea (policleRadius n) 0 (seq k))
          Filter.atTop (nhds 0) by
        simpa using tendsto_const_nhds.sub h0
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := (1 / 2) * Real.sqrt (max (2 * n) 1) + 1
      have hM : 0 < M := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_tendsto (ε / M) (div_pos hε hM)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hk_dist := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_pos k)] at hk_dist
      have hnonneg : 0 ≤ polarSectorArea (policleRadius n) 0 (seq k) := by
        rw [polarSectorArea_def]
        exact intervalIntegral.integral_nonneg (hseq_pos k).le (fun θ _ ↦ by positivity)
      have hub : polarSectorArea (policleRadius n) 0 (seq k) ≤
          ((1 / 2) * Real.sqrt (max (2 * n) 1)) * (seq k - 0) := by
        rw [polarSectorArea_def]
        have hmono := intervalIntegral.integral_mono_on (hseq_pos k).le
          (intervalIntegrable_policleRadius_sq hn 0 (seq k)) intervalIntegrable_const
          (fun θ _ ↦ mul_le_mul_of_nonneg_left (policleRadius_sq_le_sqrt_max hn θ) (by norm_num))
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
        exact hmono
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      calc polarSectorArea (policleRadius n) 0 (seq k)
          ≤ ((1 / 2) * Real.sqrt (max (2 * n) 1)) * seq k := by linarith
        _ ≤ M * seq k := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (hseq_pos k).le
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hk_dist hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    have hcos_seq_nonneg : ∀ k : ℕ, 0 ≤ Real.cos (n * seq k) := fun k ↦
      cos_mul_nonneg_of_mem_Icc hn (hseq_pos k).le ((hseq_lt k).le.trans hα1)
    have hcos_seq_lt : ∀ k : ℕ, Real.cos (n * seq k) < 1 := fun k ↦ by
      have hsin := sin_mul_pos_of_Ioc hn (hseq_pos k) ((hseq_lt k).le.trans hα1)
      have hpy := Real.cos_sq_add_sin_sq (n * seq k)
      have hs2 : 0 < Real.sin (n * seq k) ^ 2 := sq_pos_of_ne_zero hsin.ne'
      nlinarith [Real.neg_one_le_cos (n * seq k)]
    have hcos_seq_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ Real.cos (n * seq k)) Filter.atTop (nhds 1) := by
      have hcont : Continuous (fun t : ℝ ↦ Real.cos (n * t)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have h0 : Real.cos (n * 0) = 1 := by simp
      rw [← h0]
      exact hcont.continuousAt.tendsto.comp hseq_tendsto
    have h_int_all := intervalIntegrable_inv_sqrt_one_sub_rpow_pol hn
    have h_rhs_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ (1 / (2 * Real.sqrt n)) *
          ∫ r in (Real.cos (n * α))..(Real.cos (n * seq k)), (Real.sqrt (1 - r ^ (2 * n)))⁻¹)
          Filter.atTop
          (nhds ((1 / (2 * Real.sqrt n)) *
            ∫ r in (Real.cos (n * α))..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹)) := by
      have hsub_tendsto := tendsto_intervalIntegral_right_pol h_int_all.1
        hcos_seq_nonneg hcos_seq_lt hcos_seq_tendsto
      have hsplit_r : ∀ k : ℕ,
          (∫ r in (Real.cos (n * α))..(Real.cos (n * seq k)), (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
          (∫ r in (0 : ℝ)..(Real.cos (n * seq k)), (Real.sqrt (1 - r ^ (2 * n)))⁻¹) -
            ∫ r in (0 : ℝ)..(Real.cos (n * α)), (Real.sqrt (1 - r ^ (2 * n)))⁻¹ := fun k ↦ by
        have hle_k : Real.cos (n * α) ≤ Real.cos (n * seq k) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hn.le (hseq_pos k).le)
            (by
              calc n * α ≤ n * (Real.pi / (2 * n)) := mul_le_mul_of_nonneg_left hα1 hn.le
                _ = Real.pi / 2 := by field_simp [hn.ne']
                _ ≤ Real.pi := by linarith [Real.pi_pos])
            (mul_le_mul_of_nonneg_left (hseq_lt k).le hn.le)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (h_int_all.mono_set (by
            rw [uIcc_of_le hcos_nonneg, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc_right hcos_le_one))
          (h_int_all.mono_set (by
            rw [uIcc_of_le hle_k, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc hcos_nonneg (hcos_seq_lt k).le))
        linarith
      have hsplit_1 :
          (∫ r in (Real.cos (n * α))..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
          (∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹) -
            ∫ r in (0 : ℝ)..(Real.cos (n * α)), (Real.sqrt (1 - r ^ (2 * n)))⁻¹ := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (h_int_all.mono_set (by
            rw [uIcc_of_le hcos_nonneg, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc_right hcos_le_one))
          (h_int_all.mono_set (by
            rw [uIcc_of_le hcos_le_one, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc_left hcos_nonneg))
        linarith
      simp_rw [hsplit_r]
      rw [hsplit_1]
      exact (hsub_tendsto.sub tendsto_const_nhds).const_mul _
    have heq_seq : (fun k : ℕ ↦ polarSectorArea (policleRadius n) (seq k) α) =
        fun k : ℕ ↦ (1 / (2 * Real.sqrt n)) *
          ∫ r in (Real.cos (n * α))..(Real.cos (n * seq k)), (Real.sqrt (1 - r ^ (2 * n)))⁻¹ := by
      ext k
      exact policle_sector_subinterval hn (hseq_pos k) (hseq_lt k).le hα1
    rw [heq_seq] at h_lhs_tendsto
    exact tendsto_nhds_unique h_lhs_tendsto h_rhs_tendsto
  rw [harea]
  field_simp [hsqrt_n_ne]

/-- Section 7 Keplerian vs. uniform motion duality for policles (sector–arc form): for
`0 ≤ α₁ ≤ α₂ ≤ π / (2 n)`, the sinusoidal spiral arc length on
`[policleCorrespondenceAngle n α₁, policleCorrespondenceAngle n α₂]` equals `2 * √n` times
the policular sector area on `[α₁, α₂]`. -/
theorem policle_kepler_uniform_sector_arc_duality {n α₁ α₂ : ℝ} (hn : 0 < n)
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ Real.pi / (2 * n)) :
    (∫ θ in (policleCorrespondenceAngle n α₁)..(policleCorrespondenceAngle n α₂),
      (Real.cos (n * θ)) ^ (1 / n - 1)) =
    2 * polarSectorArea (policleRadius n) α₁ α₂ * Real.sqrt n := by
  have hrel1 := (policle_spiral_relation hn hα₁ (hα₁₂.trans hα₂)).2.2
  have hrel2 := (policle_spiral_relation hn (hα₁.trans hα₁₂) hα₂).2.2
  have harea_add : polarSectorArea (policleRadius n) 0 α₁ +
      polarSectorArea (policleRadius n) α₁ α₂ =
      polarSectorArea (policleRadius n) 0 α₂ := by
    rw [polarSectorArea_def, polarSectorArea_def, polarSectorArea_def]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_policleRadius_sq hn 0 α₁)
      (intervalIntegrable_policleRadius_sq hn α₁ α₂)
  have hint_pos : ∀ α : ℝ, 0 ≤ α → α ≤ Real.pi / (2 * n) →
      IntervalIntegrable (fun θ : ℝ ↦ (Real.cos (n * θ)) ^ (1 / n - 1)) volume
        0 (policleCorrespondenceAngle n α) := by
    intro α h0 h4
    set b := Real.pi / (2 * n)
    have hcos_nonneg : 0 ≤ Real.cos (n * α) := cos_mul_nonneg_of_mem_Icc hn h0 h4
    have hβ0 : 0 ≤ policleCorrespondenceAngle n α := div_nonneg (Real.arccos_nonneg _) hn.le
    have hβb : policleCorrespondenceAngle n α ≤ b := by
      rw [policleCorrespondenceAngle_def]
      have harc : Real.arccos ((Real.cos (n * α)) ^ n) ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.mpr (Real.rpow_nonneg hcos_nonneg n)
      calc Real.arccos ((Real.cos (n * α)) ^ n) / n
          ≤ (Real.pi / 2) / n := div_le_div_of_nonneg_right harc hn.le
        _ = b := by dsimp [b]; ring
    have hbase : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos (n * θ)) ^ (1 / n - 1)) volume 0 b := by
      have hsin_int : IntervalIntegrable
          (fun u : ℝ ↦ (Real.sin (n * u)) ^ (1 / n - 1)) volume 0 b := by
        by_cases hexp : 0 ≤ 1 / n - 1
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (by positivity)]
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
          rw [uIoc_of_le (by positivity)] at humem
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
      have hcomp := hsin_int.comp_sub_left b
      rw [sub_zero, sub_self] at hcomp
      refine hcomp.symm.congr fun θ _ ↦ ?_
      have harg : n * (b - θ) = Real.pi / 2 - n * θ := by dsimp [b]; field_simp [hn.ne']
      rw [harg, Real.sin_pi_div_two_sub]
    refine hbase.mono_set ?_
    rw [uIcc_of_le hβ0, uIcc_of_le (by positivity)]
    exact Icc_subset_Icc_right hβb
  have hle : policleCorrespondenceAngle n α₁ ≤ policleCorrespondenceAngle n α₂ := by
    rw [policleCorrespondenceAngle_def, policleCorrespondenceAngle_def]
    refine div_le_div_of_nonneg_right (Real.arccos_le_arccos ?_) hn.le
    refine Real.rpow_le_rpow (cos_mul_nonneg_of_mem_Icc hn (hα₁.trans hα₁₂) hα₂) ?_ hn.le
    refine Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hn.le hα₁) ?_
      (mul_le_mul_of_nonneg_left hα₁₂ hn.le)
    calc n * α₂ ≤ n * (Real.pi / (2 * n)) := mul_le_mul_of_nonneg_left hα₂ hn.le
      _ = Real.pi / 2 := by field_simp [hn.ne']
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  have harc_add := intervalIntegral.integral_add_adjacent_intervals
    (hint_pos α₁ hα₁ (hα₁₂.trans hα₂))
    ((hint_pos α₂ (hα₁.trans hα₁₂) hα₂).mono_set (by
      have hβ2_0 : 0 ≤ policleCorrespondenceAngle n α₂ :=
        div_nonneg (Real.arccos_nonneg _) hn.le
      rw [uIcc_of_le hle, uIcc_of_le hβ2_0]
      exact Icc_subset_Icc_left (div_nonneg (Real.arccos_nonneg _) hn.le)))
  rw [← harea_add] at hrel2
  linarith

/-- Section 7: `policleCorrespondenceAngle n α` lies in `[0, π / (2 n)]` whenever
`0 ≤ α ≤ π / (2 n)`. -/
theorem policleCorrespondenceAngle_mem_Icc {n α : ℝ} (hn : 0 < n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / (2 * n)) :
    policleCorrespondenceAngle n α ∈ Icc 0 (Real.pi / (2 * n)) := by
  have hcos_nonneg : 0 ≤ Real.cos (n * α) := cos_mul_nonneg_of_mem_Icc hn hα0 hα1
  refine ⟨div_nonneg (Real.arccos_nonneg _) hn.le, ?_⟩
  rw [policleCorrespondenceAngle_def]
  have harc : Real.arccos ((Real.cos (n * α)) ^ n) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (Real.rpow_nonneg hcos_nonneg n)
  calc Real.arccos ((Real.cos (n * α)) ^ n) / n
      ≤ (Real.pi / 2) / n := div_le_div_of_nonneg_right harc hn.le
    _ = Real.pi / (2 * n) := by ring

/-- Section 7 radial projection property (`B'` is the radial projection of `B` onto the policle):
for `0 ≤ α ≤ π / (2 n)`, `B = sinusoidalSpiralPoint n α` and `B' = policlePoint n α` lie on the
same ray at polar angle `α`, with `policleRadius n α > 0`. -/
theorem policlePoint_radial_projection {n α : ℝ} (hn : 0 < n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / (2 * n)) :
    0 < policleRadius n α ∧
    sinusoidalSpiralRadius n α • policlePoint n α =
      policleRadius n α • sinusoidalSpiralPoint n α := by
  have hpos : 0 < policleRadius n α := by
    by_cases hs : Real.sin (n * α) = 0
    · rw [policleRadius_eq_one_of_sin_eq_zero hs]
      exact zero_lt_one
    · rw [policleRadius_eq_of_sin_ne_zero hs]
      have hcos_nonneg : 0 ≤ Real.cos (n * α) := cos_mul_nonneg_of_mem_Icc hn hα0 hα1
      have hcos_lt : Real.cos (n * α) < 1 := by
        have hpy := Real.cos_sq_add_sin_sq (n * α)
        have hs2 : 0 < Real.sin (n * α) ^ 2 := sq_pos_of_ne_zero hs
        nlinarith [Real.neg_one_le_cos (n * α)]
      have hden_pos : 0 < 1 - |Real.cos (n * α)| ^ (2 * n) := by
        rw [abs_of_nonneg hcos_nonneg]
        have hpow : Real.cos (n * α) ^ (2 * n) < 1 :=
          Real.rpow_lt_one hcos_nonneg hcos_lt (by positivity)
        linarith
      have hnum_pos : 0 < n * Real.sin (n * α) ^ 2 := mul_pos hn (sq_pos_of_ne_zero hs)
      exact Real.rpow_pos_of_pos (div_pos hnum_pos hden_pos) _
  refine ⟨hpos, ?_⟩
  rw [policlePoint_def, sinusoidalSpiralPoint_def]
  ext i
  fin_cases i
  · change sinusoidalSpiralRadius n α * polarPoint (policleRadius n α) α 0 =
      policleRadius n α * polarPoint (sinusoidalSpiralRadius n α) α 0
    simp only [polarPoint_apply_zero]
    ring
  · change sinusoidalSpiralRadius n α * polarPoint (policleRadius n α) α 1 =
      policleRadius n α * polarPoint (sinusoidalSpiralRadius n α) α 1
    simp only [polarPoint_apply_one]
    ring

/-- 2D Lebesgue measure of a policular sector `polarSectorSet (policleRadius n) θ₁ θ₂` for any
`n > 0` and `0 ≤ θ₁ ≤ θ₂ ≤ π / (2 n)` with `θ₂ - θ₁ ≤ 2 π`. -/
theorem policle_polarSectorSet_volume_eq_of_sub_le_two_pi {n θ₁ θ₂ : ℝ} (hn : 0 < n)
    (hθ₁ : 0 ≤ θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ Real.pi / (2 * n))
    (hle : θ₂ - θ₁ ≤ 2 * Real.pi) :
    volume (polarSectorSet (policleRadius n) θ₁ θ₂) =
      ENNReal.ofReal (polarSectorArea (policleRadius n) θ₁ θ₂) := by
  refine volume_polarSectorSet_eq_of_sub_le_two_pi hθ₁₂ hle ?_
    (fun θ _ ↦ policleRadius_nonneg hn.le θ) (intervalIntegrable_policleRadius_sq hn θ₁ θ₂)
  have hcont_formula : ContinuousOn
      (fun θ : ℝ ↦ (n * Real.sin (n * θ) ^ 2 / (1 - |Real.cos (n * θ)| ^ (2 * n))) ^ ((1 : ℝ) / 4))
      (Ioo θ₁ θ₂) := by
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by norm_num))
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := hθ₁.trans_lt hθ.1
    have hθ_le : θ ≤ Real.pi / (2 * n) := hθ.2.le.trans hθ₂
    have hsin_pos : 0 < Real.sin (n * θ) := sin_mul_pos_of_Ioc hn hθ_pos hθ_le
    have hcos_nonneg : 0 ≤ Real.cos (n * θ) := cos_mul_nonneg_of_mem_Icc hn hθ_pos.le hθ_le
    have hcos_lt : Real.cos (n * θ) < 1 := by
      have hpy := Real.cos_sq_add_sin_sq (n * θ)
      have hs2 : 0 < Real.sin (n * θ) ^ 2 := sq_pos_of_ne_zero hsin_pos.ne'
      nlinarith [Real.neg_one_le_cos (n * θ)]
    rw [abs_of_nonneg hcos_nonneg]
    have hpow : Real.cos (n * θ) ^ (2 * n) < 1 :=
      Real.rpow_lt_one hcos_nonneg hcos_lt (by positivity)
    linarith
  refine hcont_formula.congr fun θ hθ ↦ ?_
  have hsin_pos : 0 < Real.sin (n * θ) :=
    sin_mul_pos_of_Ioc hn (hθ₁.trans_lt hθ.1) (hθ.2.le.trans hθ₂)
  exact policleRadius_eq_of_sin_ne_zero hsin_pos.ne'

/-- 2D Lebesgue measure of a policular sector `polarSectorSet (policleRadius n) θ₁ θ₂` for
`0 ≤ θ₁ ≤ θ₂ ≤ π / (2 n)` and `n > 1/2`. -/
theorem policle_polarSectorSet_volume_eq {n θ₁ θ₂ : ℝ} (hn : 1 / 2 < n)
    (hθ₁ : 0 ≤ θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ Real.pi / (2 * n)) :
    volume (polarSectorSet (policleRadius n) θ₁ θ₂) =
      ENNReal.ofReal (polarSectorArea (policleRadius n) θ₁ θ₂) := by
  have hn0 : 0 < n := by linarith
  have hle : θ₂ - θ₁ ≤ 2 * Real.pi := by
    have hpi_ub : Real.pi / (2 * n) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    linarith
  exact policle_polarSectorSet_volume_eq_of_sub_le_two_pi hn0 hθ₁ hθ₁₂ hθ₂ hle

/-- Geometric `deriv` and 2D-Lebesgue-measure version of Theorem 12 (eqs. (36)–(37)) for any real
`n > 0` on non-overlapping polar angles `0 ≤ α ≤ min (π / (2n)) (2 π)`: the sinusoidal spiral
arc length `∫ θ in 0..β, √(r(θ)^2 + r'(θ)^2)` from `C` to `P = (1, 0)` equals `2 * √n` times
the 2D Lebesgue area of `polarSectorSet (policleRadius n) 0 α`. -/
theorem policle_spiral_volume_relation_of_le_two_pi {n α : ℝ} (hn : 0 < n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / (2 * n)) (hα2pi : α ≤ 2 * Real.pi) :
    (∫ θ in (0 : ℝ)..(policleCorrespondenceAngle n α),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
    2 * (volume (polarSectorSet (policleRadius n) 0 α)).toReal * Real.sqrt n := by
  have hvol := policle_polarSectorSet_volume_eq_of_sub_le_two_pi hn le_rfl hα0 hα1 (by linarith)
  have harea_nonneg : 0 ≤ polarSectorArea (policleRadius n) 0 α := by
    rw [polarSectorArea_def]
    exact intervalIntegral.integral_nonneg hα0 fun _ _ ↦ by positivity
  rw [hvol, ENNReal.toReal_ofReal harea_nonneg, ← (policle_spiral_relation hn hα0 hα1).2.2]
  have hcos_nonneg : 0 ≤ Real.cos (n * α) := cos_mul_nonneg_of_mem_Icc hn hα0 hα1
  have hcos_le_one : Real.cos (n * α) ≤ 1 := Real.cos_le_one _
  have hd := sinusoidalSpiral_angular_arcLength_deriv_eq hn hcos_nonneg hcos_le_one le_rfl
  have ha := sinusoidalSpiral_arcLength_eq hn hcos_nonneg hcos_le_one le_rfl
  have h1_eq : Real.arccos ((1 : ℝ) ^ n) / n = 0 := by
    rw [Real.one_rpow, Real.arccos_one, zero_div]
  rw [h1_eq, ← policleCorrespondenceAngle_def, sinusoidalArcLength_def] at hd ha
  exact hd.trans ha.symm

/-- First-quadrant 2D-Lebesgue-measure version of Theorem 12 (eqs. (36)–(37))
for every real `n > 0` (`0 ≤ α ≤ π / (2 n)` and `α ≤ π / 2`; cf. Section 1). -/
theorem policle_spiral_volume_relation_firstQuadrant {n α : ℝ} (hn : 0 < n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / (2 * n)) (hα_quad : α ≤ Real.pi / 2) :
    (∫ θ in (0 : ℝ)..(policleCorrespondenceAngle n α),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
    2 * (volume (polarSectorSet (policleRadius n) 0 α)).toReal * Real.sqrt n :=
  policle_spiral_volume_relation_of_le_two_pi hn hα0 hα1
    (hα_quad.trans (by linarith [Real.pi_pos]))

/-- Unconditional real-exponent 2D-Lebesgue-measure version of Theorem 12 (eqs. (36)–(37)) for
all `n ≥ 1 / 4` (where `π / (2 n) ≤ 2 π` so the sector never wraps past a full turn). -/
theorem policle_spiral_volume_relation_ge_quarter {n α : ℝ} (hn : 1 / 4 ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / (2 * n)) :
    (∫ θ in (0 : ℝ)..(policleCorrespondenceAngle n α),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
    2 * (volume (polarSectorSet (policleRadius n) 0 α)).toReal * Real.sqrt n := by
  have hn0 : 0 < n := by linarith
  have hα2pi : α ≤ 2 * Real.pi := by
    have hdiv : Real.pi / (2 * n) ≤ 2 * Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    exact hα1.trans hdiv
  exact policle_spiral_volume_relation_of_le_two_pi hn0 hα0 hα1 hα2pi

/-- Geometric `deriv` and 2D-Lebesgue-measure version of Theorem 12 (eqs. (36)–(37)): for
`n > 1/2` and `0 ≤ α ≤ π / (2 n)`, the sinusoidal spiral arc length
`∫ θ in 0..β, √(r(θ)^2 + r'(θ)^2)` from `C` to `P = (1, 0)` equals `2 * √n` times the 2D
Lebesgue area of the policular sector `polarSectorSet (policleRadius n) 0 α`. -/
theorem policle_spiral_volume_relation {n α : ℝ} (hn : 1 / 2 < n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / (2 * n)) :
    (∫ θ in (0 : ℝ)..(policleCorrespondenceAngle n α),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
    2 * (volume (polarSectorSet (policleRadius n) 0 α)).toReal * Real.sqrt n :=
  policle_spiral_volume_relation_ge_quarter (by linarith) hα0 hα1

/-- Positive-integer statement of Theorem 12 (eqs. (36)–(37)): for `n : ℕ`
with `n > 0` and `0 ≤ α ≤ π / (2 n)`, the sinusoidal spiral arc length
`∫ θ in 0..β, √(r(θ)^2 + r'(θ)^2)` from `C` to `P = (1, 0)` equals `2 * √n` times the 2D
Lebesgue area of the policular sector `polarSectorSet (policleRadius n) 0 α`. -/
theorem policle_spiral_volume_relation_nat {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / (2 * (n : ℝ))) :
    (∫ θ in (0 : ℝ)..(policleCorrespondenceAngle n α),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
    2 * (volume (polarSectorSet (policleRadius n) 0 α)).toReal * Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact policle_spiral_volume_relation (by linarith) hα0 hα1

/-- Geometric `deriv` and 2D-Lebesgue-measure version of Section 7 Keplerian–uniform duality
for policles on `[α₁, α₂]` for any `n > 0` with `α₂ - α₁ ≤ 2 π`. -/
theorem policle_kepler_uniform_sector_volume_arc_duality_of_sub_le_two_pi {n α₁ α₂ : ℝ}
    (hn : 0 < n) (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ Real.pi / (2 * n))
    (hle : α₂ - α₁ ≤ 2 * Real.pi) :
    (∫ θ in (policleCorrespondenceAngle n α₁)..(policleCorrespondenceAngle n α₂),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
    2 * (volume (polarSectorSet (policleRadius n) α₁ α₂)).toReal * Real.sqrt n := by
  have hvol := policle_polarSectorSet_volume_eq_of_sub_le_two_pi hn hα₁ hα₁₂ hα₂ hle
  have harea_nonneg : 0 ≤ polarSectorArea (policleRadius n) α₁ α₂ := by
    rw [polarSectorArea_def]
    exact intervalIntegral.integral_nonneg hα₁₂ fun _ _ ↦ by positivity
  rw [hvol, ENNReal.toReal_ofReal harea_nonneg,
    ← policle_kepler_uniform_sector_arc_duality hn hα₁ hα₁₂ hα₂]
  have hcos1_nonneg : 0 ≤ Real.cos (n * α₁) :=
    cos_mul_nonneg_of_mem_Icc hn hα₁ (hα₁₂.trans hα₂)
  have hcos2_nonneg : 0 ≤ Real.cos (n * α₂) :=
    cos_mul_nonneg_of_mem_Icc hn (hα₁.trans hα₁₂) hα₂
  have hcos_le : Real.cos (n * α₂) ≤ Real.cos (n * α₁) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hn.le hα₁) ?_
      (mul_le_mul_of_nonneg_left hα₁₂ hn.le)
    calc n * α₂ ≤ n * (Real.pi / (2 * n)) := mul_le_mul_of_nonneg_left hα₂ hn.le
      _ = Real.pi / 2 := by field_simp [hn.ne']
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  have hd := sinusoidalSpiral_angular_arcLength_deriv_eq hn hcos2_nonneg hcos_le
    (Real.cos_le_one _)
  have ha := sinusoidalSpiral_arcLength_eq hn hcos2_nonneg hcos_le (Real.cos_le_one _)
  rw [← policleCorrespondenceAngle_def, ← policleCorrespondenceAngle_def,
    sinusoidalArcLength_def] at hd ha
  exact hd.trans ha.symm

/-- Geometric `deriv` and 2D-Lebesgue-measure version of Section 7 Keplerian–uniform duality
for policles on `[α₁, α₂]`. -/
theorem policle_kepler_uniform_sector_volume_arc_duality {n α₁ α₂ : ℝ} (hn : 1 / 2 < n)
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ Real.pi / (2 * n)) :
    (∫ θ in (policleCorrespondenceAngle n α₁)..(policleCorrespondenceAngle n α₂),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
    2 * (volume (polarSectorSet (policleRadius n) α₁ α₂)).toReal * Real.sqrt n := by
  have hn0 : 0 < n := by linarith
  have hle : α₂ - α₁ ≤ 2 * Real.pi := by
    have hpi_ub : Real.pi / (2 * n) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    linarith
  exact policle_kepler_uniform_sector_volume_arc_duality_of_sub_le_two_pi hn0 hα₁ hα₁₂ hα₂ hle

/-- Section 7 Keplerian vs. uniform motion duality for policles (kinematic rate form): if a
particle moves along the policle sweeping radial sector area at constant Keplerian areal rate
`h / 2`, then the paired point `C` moves along the sinusoidal spiral at constant speed
`h * √n`. -/
theorem policle_kepler_uniform_rate_duality {n h t : ℝ} {α : ℝ → ℝ} (hn : 0 < n)
    (hα_mem : ∀ᶠ τ in nhds t, 0 ≤ α τ ∧ α τ ≤ Real.pi / (2 * n))
    (hkepler : HasDerivAt (fun τ : ℝ ↦ polarSectorArea (policleRadius n) 0 (α τ)) (h / 2) t) :
    HasDerivAt (fun τ : ℝ ↦ ∫ θ in (0 : ℝ)..(policleCorrespondenceAngle n (α τ)),
      (Real.cos (n * θ)) ^ (1 / n - 1)) (h * Real.sqrt n) t := by
  have hev : (fun τ : ℝ ↦ ∫ θ in (0 : ℝ)..(policleCorrespondenceAngle n (α τ)),
        (Real.cos (n * θ)) ^ (1 / n - 1)) =ᶠ[nhds t]
      fun τ : ℝ ↦ 2 * polarSectorArea (policleRadius n) 0 (α τ) * Real.sqrt n := by
    filter_upwards [hα_mem] with τ ⟨h0, h1⟩
    exact (policle_spiral_relation hn h0 h1).2.2
  have hderiv := ((hkepler.const_mul 2).mul_const (Real.sqrt n)).congr_of_eventuallyEq hev
  have hsimp : 2 * (h / 2) * Real.sqrt n = h * Real.sqrt n := by ring
  rwa [hsimp] at hderiv

/-- The sinusoidal spiral `r^n = cos(n θ)` passes through `P = (1, 0)` at `θ = 0`. -/
theorem sinusoidalSpiralPoint_zero (n : ℝ) :
    sinusoidalSpiralPoint n 0 = polarPoint 1 0 := by
  rw [sinusoidalSpiralPoint_def, sinusoidalSpiralRadius_def, mul_zero, Real.cos_zero,
    Real.one_rpow]

/-- The policle passes through `P = (1, 0)` at `θ = 0`. -/
theorem policlePoint_zero (n : ℝ) :
    policlePoint n 0 = polarPoint 1 0 := by
  rw [policlePoint_def, policleRadius_eq_one_of_sin_eq_zero (by simp)]

/-- Unconditional non-degenerate witness for `policle_kepler_uniform_rate_duality`: for any
`n > 0` and areal rate parameter `h : ℝ`, there exists an angle trajectory `α : ℝ → ℝ` passing
through `α 0 = π / (4 n)` inside `[0, π / (2 n)]` that sweeps policular sector area at
instantaneous rate `h / 2` and drives the paired sinusoidal-spiral point at speed `h * √n`. -/
theorem exists_policle_kepler_uniform_rate_duality_witness {n h : ℝ} (hn : 0 < n) :
    ∃ α : ℝ → ℝ, α 0 = Real.pi / (4 * n) ∧
      (∀ᶠ τ in nhds (0 : ℝ), 0 ≤ α τ ∧ α τ ≤ Real.pi / (2 * n)) ∧
      HasDerivAt (fun τ : ℝ ↦ polarSectorArea (policleRadius n) 0 (α τ)) (h / 2) 0 ∧
      HasDerivAt (fun τ : ℝ ↦ ∫ θ in (0 : ℝ)..(policleCorrespondenceAngle n (α τ)),
        (Real.cos (n * θ)) ^ (1 / n - 1)) (h * Real.sqrt n) 0 := by
  let θ₀ : ℝ := Real.pi / (4 * n)
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
  have hθ₀_lt : θ₀ < Real.pi / (2 * n) := by
    dsimp [θ₀]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  let r₀ : ℝ := policleRadius n θ₀
  let c : ℝ := h / r₀ ^ 2
  let α : ℝ → ℝ := fun τ ↦ θ₀ + c * τ
  have hα0 : α 0 = Real.pi / (4 * n) := by simp [α, θ₀]
  have hα_cont : Continuous α := continuous_const.add (continuous_const.mul continuous_id)
  have hα_mem : ∀ᶠ τ in nhds (0 : ℝ), 0 ≤ α τ ∧ α τ ≤ Real.pi / (2 * n) := by
    have hmem : Icc (0 : ℝ) (Real.pi / (2 * n)) ∈ nhds (α 0) := by
      rw [hα0]
      exact Icc_mem_nhds hθ₀_pos hθ₀_lt
    exact hα_cont.continuousAt hmem
  have hpol_cont : ContinuousAt (policleRadius n) θ₀ := by
    let g : ℝ → ℝ := fun θ ↦
      (n * Real.sin (n * θ) ^ 2 / (1 - |Real.cos (n * θ)| ^ (2 * n))) ^ ((1 : ℝ) / 4)
    have hev : policleRadius n =ᶠ[nhds θ₀] g := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hθ₀_pos hθ₀_lt) fun θ hθ ↦ ?_
      exact policleRadius_eq_of_sin_ne_zero (sin_mul_pos_of_Ioc hn hθ.1 hθ.2.le).ne'
    have hsin_pos : 0 < Real.sin (n * θ₀) := sin_mul_pos_of_Ioc hn hθ₀_pos hθ₀_lt.le
    have hcos_nonneg : 0 ≤ Real.cos (n * θ₀) :=
      cos_mul_nonneg_of_mem_Icc hn hθ₀_pos.le hθ₀_lt.le
    have hcos_lt : Real.cos (n * θ₀) < 1 := by
      have hpy := Real.cos_sq_add_sin_sq (n * θ₀)
      have hs2 : 0 < Real.sin (n * θ₀) ^ 2 := sq_pos_of_ne_zero hsin_pos.ne'
      nlinarith [Real.neg_one_le_cos (n * θ₀)]
    have hden_ne : 1 - |Real.cos (n * θ₀)| ^ (2 * n) ≠ 0 := by
      rw [abs_of_nonneg hcos_nonneg]
      have hpow : Real.cos (n * θ₀) ^ (2 * n) < 1 :=
        Real.rpow_lt_one hcos_nonneg hcos_lt (by positivity)
      linarith
    have hnum_cont : ContinuousAt (fun θ : ℝ ↦ n * Real.sin (n * θ) ^ 2) θ₀ :=
      (continuous_const.mul
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)).continuousAt
    have hden_cont : ContinuousAt (fun θ : ℝ ↦ 1 - |Real.cos (n * θ)| ^ (2 * n)) θ₀ :=
      (continuous_const.sub
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs.rpow_const
          (fun _ ↦ Or.inr (by positivity)))).continuousAt
    have hg_cont : ContinuousAt g θ₀ :=
      (hnum_cont.div hden_cont hden_ne).rpow_const (Or.inr (by norm_num))
    exact hg_cont.congr hev.symm
  have hf_cont : ContinuousAt (fun θ : ℝ ↦ (1 / 2) * policleRadius n θ ^ 2) θ₀ :=
    continuousAt_const.mul (hpol_cont.pow 2)
  have hf_meas : Measurable (fun θ : ℝ ↦ (1 / 2) * policleRadius n θ ^ 2) := by
    simp_rw [policleRadius_def]
    have hset : MeasurableSet {θ : ℝ | Real.sin (n * θ) = 0} :=
      isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_id))
        continuous_const |>.measurableSet
    refine Measurable.const_mul (Measurable.pow_const ?_ 2) _
    exact Measurable.ite hset measurable_const (by fun_prop)
  have hF : HasDerivAt (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..u, (1 / 2) * policleRadius n θ ^ 2)
      ((1 / 2) * r₀ ^ 2) θ₀ :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_policleRadius_sq hn 0 θ₀)
      hf_meas.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont
  have hα_deriv : HasDerivAt α c 0 := by
    simpa [α] using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add θ₀
  have hcomp : HasDerivAt
      (fun τ : ℝ ↦ ∫ θ in (0 : ℝ)..(α τ), (1 / 2) * policleRadius n θ ^ 2)
      ((1 / 2) * r₀ ^ 2 * c) 0 := by
    have hF' : HasDerivAt (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..u, (1 / 2) * policleRadius n θ ^ 2)
        ((1 / 2) * r₀ ^ 2) (α 0) := by
      rw [hα0]
      exact hF
    exact hF'.comp 0 hα_deriv
  have hr₀_ne : r₀ ≠ 0 := (policlePoint_radial_projection hn hθ₀_pos.le hθ₀_lt.le).1.ne'
  have hrate : (1 / 2) * r₀ ^ 2 * c = h / 2 := by
    dsimp [c]
    field_simp [hr₀_ne]
  have hkepler : HasDerivAt (fun τ : ℝ ↦ polarSectorArea (policleRadius n) 0 (α τ)) (h / 2) 0 := by
    have hfun : (fun τ : ℝ ↦ polarSectorArea (policleRadius n) 0 (α τ)) =
        fun τ : ℝ ↦ ∫ θ in (0 : ℝ)..(α τ), (1 / 2) * policleRadius n θ ^ 2 := by
      ext τ
      exact polarSectorArea_def _ _ _
    rw [hfun]
    rwa [hrate] at hcomp
  exact ⟨α, hα0, hα_mem, hkepler, policle_kepler_uniform_rate_duality hn hα_mem hkepler⟩

end Papers.arxiv_2601_17358
