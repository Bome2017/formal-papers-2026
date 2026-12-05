module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fourier Cosine Integral Lower Bounds for the Cusp Function `√|u|`

Helper harmonic-analysis bounds for `Papers/arxiv_2605_05967/RegretFloorBounds.lean`
(`arXiv:2605.05967v1`, Appendix C.3):

1. `cuspIntegrand`: the singular derivative weight `(cos u / √(sin u)) * sin (2 * n * u)` arising
   from integrating `∫_0^{2π} √|cos θ| cos(2 n θ) dθ` by parts on `[ε, π/2]` as `ε → 0+`
   (`integral_sqrt_abs_cos_mul_cos_two_mul_eq`).
2. `cusp_integral_lower_bound`: alternating half-period block pairing on `[0, π/2]` showing
   `1 / (200 * √n) ≤ ∫_0^{π/2} cuspIntegrand n u du` for all `n ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05967

open Filter MeasureTheory Set Topology
open scoped Real

private lemma hasDerivAt_sin_mul_div (a : ℝ) (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t) / a) (Real.cos (a * x)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * x) * (a * 1)) x :=
    (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)
  convert hd.div_const a using 1; field_simp [ha]

/-- Integrand `(cos u / √(sin u)) * sin (2 * n * u)` obtained by integrating by parts the `2n`-th
Fourier cosine coefficient of `θ ↦ √|cos θ|`. -/
def cuspIntegrand (n : ℕ) (u : ℝ) : ℝ :=
  (Real.cos u / Real.sqrt (Real.sin u)) * Real.sin (2 * (n : ℝ) * u)

/-- Definitional equality for `cuspIntegrand`. -/
lemma cuspIntegrand_def (n : ℕ) :
    cuspIntegrand n =
      fun u ↦ (Real.cos u / Real.sqrt (Real.sin u)) * Real.sin (2 * (n : ℝ) * u) := by
  unfold cuspIntegrand; rfl

/-- Pointwise evaluation of `cuspIntegrand`. -/
@[simp, grind =] lemma cuspIntegrand_apply (n : ℕ) (u : ℝ) :
    cuspIntegrand n u = (Real.cos u / Real.sqrt (Real.sin u)) * Real.sin (2 * (n : ℝ) * u) := by
  unfold cuspIntegrand; rfl

private lemma cuspIntegrand_nonneg_of_sin_nonneg {n : ℕ} {u : ℝ}
    (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi / 2) (hsin : 0 ≤ Real.sin (2 * (n : ℝ) * u)) :
    0 ≤ cuspIntegrand n u := by
  rw [cuspIntegrand_apply]
  exact mul_nonneg (div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu0], huπ⟩)
    (Real.sqrt_nonneg _)) hsin

private lemma abs_cuspIntegrand_le (n : ℕ) {u : ℝ} (hu0 : 0 < u) (huπ : u ≤ Real.pi / 2) :
    |cuspIntegrand n u| ≤ Real.sqrt (Real.pi / 2) * (1 / Real.sqrt u) := by
  have hsin_lb : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu0.le huπ
  have hcos_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], huπ⟩
  rw [cuspIntegrand_apply, abs_mul, abs_div, abs_of_nonneg hcos_nn,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc (Real.cos u / Real.sqrt (Real.sin u)) * |Real.sin (2 * (n : ℝ) * u)|
      ≤ (1 / Real.sqrt ((2 / Real.pi) * u)) * 1 :=
        mul_le_mul (div_le_div₀ zero_le_one (Real.cos_le_one u)
          (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hsin_lb))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
    _ = Real.sqrt (Real.pi / 2) * (1 / Real.sqrt u) := by
        rw [mul_one, Real.sqrt_mul (by positivity), one_div, one_div, mul_inv,
          ← Real.sqrt_inv (2 / Real.pi), inv_div]

private lemma integrableOn_inv_sqrt_Ioc :
    IntegrableOn (fun u : ℝ ↦ (1 / Real.sqrt u : ℝ)) (Set.Ioc 0 (Real.pi / 2)) := by
  have h_eq : Set.EqOn (fun u : ℝ ↦ (1 / Real.sqrt u : ℝ)) (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
      (Set.Ioc 0 (Real.pi / 2)) := fun u hu ↦ by
    dsimp only; rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hu.1.le]
  rw [integrableOn_congr_fun h_eq measurableSet_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)

private lemma integrableOn_cuspIntegrand (n : ℕ) :
    IntegrableOn (cuspIntegrand n) (Set.Ioc 0 (Real.pi / 2)) := by
  have hmeas : Measurable (cuspIntegrand n) := by
    rw [cuspIntegrand_def]
    exact (Real.continuous_cos.measurable.div
      (Real.continuous_sqrt.comp Real.continuous_sin).measurable).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable
  refine (integrableOn_inv_sqrt_Ioc.const_mul (Real.sqrt (Real.pi / 2))).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs]
  exact abs_cuspIntegrand_le n hu.1 hu.2

private lemma intervalIntegrable_cuspIntegrand (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    IntervalIntegrable (cuspIntegrand n) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrableOn_cuspIntegrand n).mono_set fun x hx ↦ ⟨lt_of_le_of_lt ha hx.1, hx.2.trans hb⟩

/-- Integration-by-parts identity for the `2n`-th Fourier cosine integral of `θ ↦ √|cos θ|`:
`∫_0^{2π} √|cos θ| cos(2 n θ) dθ = ((-1)^(n - 1) / n) * ∫_0^{π/2} cuspIntegrand n u du`. -/
theorem integral_sqrt_abs_cos_mul_cos_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt |Real.cos θ| * Real.cos (2 * (n : ℝ) * θ) =
      (-1 : ℝ) ^ (n - 1) / (n : ℝ) * ∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand n u := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun θ ↦ Real.sqrt |Real.cos θ| * Real.cos (2 * (n : ℝ) * θ)
  have hf_cont : Continuous f := by fun_prop
  have hf_per : Function.Periodic f Real.pi := fun θ ↦ by
    simp only [f, Real.cos_add_pi, abs_neg]
    rw [show 2 * (n : ℝ) * (θ + Real.pi) = 2 * (n : ℝ) * θ + (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hdouble : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    have hsplit1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
        2 * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ := by
      rw [show (2 * Real.pi : ℝ) = Real.pi + Real.pi by ring,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable 0 Real.pi) (hf_cont.intervalIntegrable Real.pi _),
        show ∫ θ in Real.pi..(Real.pi + Real.pi), f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ by
          simpa using hf_per.intervalIntegral_add_eq Real.pi 0,
        show ∫ θ in (0 : ℝ)..Real.pi, f θ = ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ by
          have := hf_per.intervalIntegral_add_eq (-(Real.pi / 2)) 0
          rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring, zero_add] at this
          exact this.symm]
      ring
    have heven : ∫ θ in (-(Real.pi / 2))..(0 : ℝ), f θ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2) f
      rw [neg_zero] at hneg
      rw [← hneg]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp [f]
    rw [hsplit1, ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-(Real.pi / 2)) 0)
      (hf_cont.intervalIntegrable 0 (Real.pi / 2)), heven]
    ring
  have hshift_u : ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ =
      (-1 : ℝ) ^ n * ∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt (Real.sin u) * Real.cos (2 * (n : ℝ) * u) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ Real.sqrt |Real.cos θ| * Real.cos (2 * (n : ℝ) * θ)) (Real.pi / 2)
      (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by positivity)] at hu
    have hcos_sin : Real.cos (Real.pi / 2 - u) = Real.sin u := Real.cos_pi_div_two_sub u
    have hsin_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans (by linarith [Real.pi_pos]))
    have hcos_2n : Real.cos (2 * (n : ℝ) * (Real.pi / 2 - u)) =
        (-1 : ℝ) ^ n * Real.cos (2 * (n : ℝ) * u) := by
      rw [show 2 * (n : ℝ) * (Real.pi / 2 - u) = -(2 * (n : ℝ) * u) + (n : ℝ) * Real.pi by ring,
        Real.cos_add_nat_mul_pi, Real.cos_neg, mul_comm]
    simp only [hcos_sin, abs_of_nonneg hsin_nn, hcos_2n]; ring
  have hibp (ε : ℝ) (hε0 : 0 < ε) (hεπ : ε < Real.pi / 2) :
      ∫ u in ε..(Real.pi / 2), Real.sqrt (Real.sin u) * Real.cos (2 * (n : ℝ) * u) =
        -(Real.sqrt (Real.sin ε) * (Real.sin (2 * (n : ℝ) * ε) / (2 * (n : ℝ)))) -
          (1 / (4 * (n : ℝ))) * ∫ u in ε..(Real.pi / 2), cuspIntegrand n u := by
    have hsin_pos : ∀ u ∈ Set.uIcc ε (Real.pi / 2), 0 < Real.sin u := fun u hu ↦ by
      rw [Set.uIcc_of_le hεπ.le] at hu
      exact Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hu.1)
        (lt_of_le_of_lt hu.2 (by linarith [Real.pi_pos]))
    have hu_deriv : ∀ u ∈ Set.uIcc ε (Real.pi / 2),
        HasDerivAt (fun t ↦ Real.sqrt (Real.sin t))
          (Real.cos u / (2 * Real.sqrt (Real.sin u))) u := fun u hu ↦
      HasDerivAt.sqrt (Real.hasDerivAt_sin u) (hsin_pos u hu).ne'
    have hv_deriv : ∀ u ∈ Set.uIcc ε (Real.pi / 2),
        HasDerivAt (fun t ↦ Real.sin (2 * (n : ℝ) * t) / (2 * (n : ℝ)))
          (Real.cos (2 * (n : ℝ) * u)) u := fun u _ ↦
      hasDerivAt_sin_mul_div (2 * (n : ℝ)) (by positivity) u
    have hu'_int : IntervalIntegrable (fun u ↦ Real.cos u / (2 * Real.sqrt (Real.sin u))) volume
        ε (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεπ.le]
      refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
      have hsp := hsin_pos u (by rwa [Set.uIcc_of_le hεπ.le])
      exact ContinuousAt.div Real.continuous_cos.continuousAt
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
          Real.continuous_sin.continuousAt)) (by positivity)
    have hv'_int : IntervalIntegrable (fun u ↦ Real.cos (2 * (n : ℝ) * u)) volume
        ε (Real.pi / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
    have h_eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
    rw [show Real.sin (2 * (n : ℝ) * (Real.pi / 2)) = 0 by
        rw [show 2 * (n : ℝ) * (Real.pi / 2) = (n : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi],
      zero_div, mul_zero, zero_sub] at h_eq
    rw [h_eq, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [cuspIntegrand_apply]; ring
  have htend_lhs : Filter.Tendsto (fun ε : ℝ ↦
      ∫ u in ε..(Real.pi / 2), Real.sqrt (Real.sin u) * Real.cos (2 * (n : ℝ) * u))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt (Real.sin u) * Real.cos (2 * (n : ℝ) * u))) := by
    let g₀ : ℝ → ℝ := fun u ↦ Real.sqrt (Real.sin u) * Real.cos (2 * (n : ℝ) * u)
    have hg₀ : Continuous g₀ := by fun_prop
    have h_diff : ∀ ε : ℝ,
        ∫ u in ε..(Real.pi / 2), g₀ u =
          (∫ u in (0 : ℝ)..(Real.pi / 2), g₀ u) - ∫ u in (0 : ℝ)..ε, g₀ u := fun ε ↦
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hg₀.intervalIntegrable 0 ε) (hg₀.intervalIntegrable ε (Real.pi / 2)))
    have hcont : Continuous (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, g₀ u) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hg₀.intervalIntegrable a b) 0
    have h0 : Filter.Tendsto (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, g₀ u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    change Filter.Tendsto (fun ε : ℝ ↦ ∫ u in ε..(Real.pi / 2), g₀ u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (0 : ℝ)..(Real.pi / 2), g₀ u))
    rw [show (∫ u in (0 : ℝ)..(Real.pi / 2), g₀ u) =
        (∫ u in (0 : ℝ)..(Real.pi / 2), g₀ u) - 0 by ring]
    exact (tendsto_const_nhds.sub h0).congr fun ε ↦ (h_diff ε).symm
  have htend_bdy : Filter.Tendsto (fun ε : ℝ ↦
      -(Real.sqrt (Real.sin ε) * (Real.sin (2 * (n : ℝ) * ε) / (2 * (n : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Continuous (fun ε : ℝ ↦
        -(Real.sqrt (Real.sin ε) * (Real.sin (2 * (n : ℝ) * ε) / (2 * (n : ℝ))))) := by fun_prop
    simpa using h0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have htend_rhs_int : Filter.Tendsto (fun ε : ℝ ↦
      ∫ u in ε..(Real.pi / 2), cuspIntegrand n u) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand n u)) := by
    have h_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ u in ε..(Real.pi / 2), cuspIntegrand n u =
          (∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand n u) -
            ∫ u in (0 : ℝ)..ε, cuspIntegrand n u := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with ε hε
      have h1 := intervalIntegrable_cuspIntegrand n le_rfl hε.1.le hε.2.le
      have h2 := intervalIntegrable_cuspIntegrand n hε.1.le hε.2.le le_rfl
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h_small : Filter.Tendsto (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, cuspIntegrand n u)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          |∫ u in (0 : ℝ)..ε, cuspIntegrand n u| ≤
            2 * Real.sqrt (Real.pi / 2) * Real.sqrt ε := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with ε hε
        calc |∫ u in (0 : ℝ)..ε, cuspIntegrand n u|
            ≤ ∫ u in (0 : ℝ)..ε, |cuspIntegrand n u| :=
              intervalIntegral.abs_integral_le_integral_abs hε.1.le
          _ ≤ ∫ u in (0 : ℝ)..ε, Real.sqrt (Real.pi / 2) * (1 / Real.sqrt u) := by
              have h_inv_int : IntervalIntegrable (fun u : ℝ ↦ Real.sqrt (Real.pi / 2) *
                  (1 / Real.sqrt u)) volume 0 ε := by
                rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.1.le]
                exact (integrableOn_inv_sqrt_Ioc.mono_set
                  (Set.Ioc_subset_Ioc le_rfl hε.2.le)).const_mul _
              refine intervalIntegral.integral_mono_on_of_le_Ioo hε.1.le
                (intervalIntegrable_cuspIntegrand n le_rfl hε.1.le hε.2.le).abs h_inv_int
                fun u hu ↦ abs_cuspIntegrand_le n hu.1 (hu.2.le.trans hε.2.le)
          _ = Real.sqrt (Real.pi / 2) * ∫ u in (0 : ℝ)..ε, u ^ (-(1 / 2 : ℝ)) := by
              rw [intervalIntegral.integral_const_mul]
              congr 1
              refine intervalIntegral.integral_congr_Ioo_of_le hε.1.le fun u hu ↦ ?_
              rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hu.1.le]
          _ = 2 * Real.sqrt (Real.pi / 2) * Real.sqrt ε := by
              rw [integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))),
                Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
                ← Real.sqrt_eq_rpow]
              ring
      have hlim : Filter.Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt (Real.pi / 2) * Real.sqrt ε)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Continuous (fun ε : ℝ ↦ 2 * Real.sqrt (Real.pi / 2) * Real.sqrt ε) := by
          fun_prop
        simpa using h0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      exact (tendsto_zero_iff_abs_tendsto_zero _).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hlim (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbound)
    rw [← sub_zero (∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand n u)]
    exact (tendsto_const_nhds.sub h_small).congr' (h_diff.mono fun _ h ↦ h.symm)
  have htend_rhs : Filter.Tendsto (fun ε : ℝ ↦
      -(Real.sqrt (Real.sin ε) * (Real.sin (2 * (n : ℝ) * ε) / (2 * (n : ℝ)))) -
        (1 / (4 * (n : ℝ))) * ∫ u in ε..(Real.pi / 2), cuspIntegrand n u)
      (𝓝[>] (0 : ℝ))
      (𝓝 (0 - (1 / (4 * (n : ℝ))) * ∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand n u)) :=
    htend_bdy.sub (tendsto_const_nhds.mul htend_rhs_int)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ u in ε..(Real.pi / 2), Real.sqrt (Real.sin u) * Real.cos (2 * (n : ℝ) * u) =
        -(Real.sqrt (Real.sin ε) * (Real.sin (2 * (n : ℝ) * ε) / (2 * (n : ℝ)))) -
          (1 / (4 * (n : ℝ))) * ∫ u in ε..(Real.pi / 2), cuspIntegrand n u := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with ε hε
    exact hibp ε hε.1 hε.2
  have h_id := tendsto_nhds_unique (htend_lhs.congr' hev) htend_rhs
  have hsign : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    ring
  rw [hdouble, hshift_u, h_id, zero_sub, hsign]
  ring

private lemma antitoneOn_cuspWeight :
    AntitoneOn (fun u : ℝ ↦ Real.cos u / Real.sqrt (Real.sin u)) (Set.Ioc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hsinx : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_of_le_of_lt hx.2 (by linarith [Real.pi_pos]))
  have hcos_le : Real.cos y ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le (hy.2.trans (by linarith [Real.pi_pos])) hxy
  have hsin_le : Real.sin x ≤ Real.sin y :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hy.2 hxy
  have hcosx_nn : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  exact div_le_div₀ hcosx_nn hcos_le (Real.sqrt_pos.mpr hsinx) (Real.sqrt_le_sqrt hsin_le)

private lemma cusp_pair_block_nonneg {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (hj : 2 * j + 2 ≤ n) :
    0 ≤ ∫ u in ((2 * j : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))..
        ((2 * j + 2 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)), cuspIntegrand n u := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ := Real.pi / (2 * (n : ℝ))
  set a : ℝ := ((2 * j : ℕ) : ℝ) * h
  set b : ℝ := ((2 * j + 1 : ℕ) : ℝ) * h
  set c : ℝ := ((2 * j + 2 : ℕ) : ℝ) * h
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
  have hbc : b ≤ c := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
  have hcπ : c ≤ Real.pi / 2 := by
    dsimp [c, h]
    rw [show ((2 * j + 2 : ℕ) : ℝ) * (Real.pi / (2 * (n : ℝ))) =
        (((2 * j + 2 : ℕ) : ℝ) / (n : ℝ)) * (Real.pi / 2) by ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hn_pos).mpr (by exact_mod_cast hj))
  have ha_eq : ((2 * j : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) = a := by simp [a, h]; ring
  have hc_eq : ((2 * j + 2 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) = c := by simp [c, h]; ring
  rw [ha_eq, hc_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cuspIntegrand n ha0 hab (hbc.trans hcπ))
    (intervalIntegrable_cuspIntegrand n (ha0.trans hab) hbc hcπ)]
  have hshift : ∫ u in b..c, cuspIntegrand n u =
      -∫ t in a..b, (Real.cos (t + h) / Real.sqrt (Real.sin (t + h))) *
        Real.sin (2 * (n : ℝ) * t) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u ↦ cuspIntegrand n u) h (a := a) (b := b)
    have hab_eq : a + h = b := by dsimp [a, b, h]; push_cast; ring
    have hbc_eq : b + h = c := by dsimp [b, c, h]; push_cast; ring
    rw [hab_eq, hbc_eq] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [cuspIntegrand_apply]
    rw [show 2 * (n : ℝ) * (t + h) = 2 * (n : ℝ) * t + Real.pi by
        dsimp [h]; field_simp [hn_pos.ne'],
      Real.sin_add_pi]
    ring
  have h_sub_int : IntervalIntegrable
      (fun t ↦ (Real.cos (t + h) / Real.sqrt (Real.sin (t + h))) * Real.sin (2 * (n : ℝ) * t))
      volume a b := by
    have h_eq : Set.EqOn (fun t ↦ -(cuspIntegrand n (t + h)))
        (fun t ↦ (Real.cos (t + h) / Real.sqrt (Real.sin (t + h))) * Real.sin (2 * (n : ℝ) * t))
        (Set.uIoc a b) := fun t _ ↦ by
      simp only [cuspIntegrand_apply]
      rw [show 2 * (n : ℝ) * (t + h) = 2 * (n : ℝ) * t + Real.pi by
          dsimp [h]; field_simp [hn_pos.ne'], Real.sin_add_pi]; ring
    have h_int := ((intervalIntegrable_cuspIntegrand n (ha0.trans hab) hbc hcπ).comp_add_right
      h).neg
    have hab_eq : a + h = b := by dsimp [a, b, h]; push_cast; ring
    have hbc_eq : b + h = c := by dsimp [b, c, h]; push_cast; ring
    have h_int' : IntervalIntegrable (fun t ↦ -(cuspIntegrand n (t + h))) volume a b := by
      convert h_int using 2 <;> linarith
    exact (intervalIntegrable_congr h_eq).mp h_int'
  rw [hshift, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub (intervalIntegrable_cuspIntegrand n ha0 hab (hbc.trans hcπ))
      h_sub_int]
  refine intervalIntegral.integral_nonneg hab fun t ht ↦ ?_
  have hsin_nn : 0 ≤ Real.sin (2 * (n : ℝ) * t) := by
    have hlo : ((2 * j : ℕ) : ℝ) * Real.pi ≤ 2 * (n : ℝ) * t := by
      have : a ≤ t := ht.1
      dsimp [a, h] at this
      calc ((2 * j : ℕ) : ℝ) * Real.pi = 2 * (n : ℝ) * (((2 * j : ℕ) : ℝ) *
          (Real.pi / (2 * (n : ℝ)))) := by field_simp [hn_pos.ne']
        _ ≤ 2 * (n : ℝ) * t := mul_le_mul_of_nonneg_left this (by positivity)
    have hhi : 2 * (n : ℝ) * t ≤ ((2 * j : ℕ) : ℝ) * Real.pi + Real.pi := by
      have : t ≤ b := ht.2
      dsimp [b, h] at this
      calc 2 * (n : ℝ) * t ≤ 2 * (n : ℝ) * (((2 * j + 1 : ℕ) : ℝ) *
          (Real.pi / (2 * (n : ℝ)))) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = ((2 * j : ℕ) : ℝ) * Real.pi + Real.pi := by
          push_cast; field_simp [hn_pos.ne']
    have hper : Real.sin (2 * (n : ℝ) * t) =
        Real.sin (2 * (n : ℝ) * t - ((2 * j : ℕ) : ℝ) * Real.pi) := by
      rw [show 2 * (n : ℝ) * t - ((2 * j : ℕ) : ℝ) * Real.pi =
          2 * (n : ℝ) * t + ((-j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
    rw [hper]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  by_cases ht0 : t = 0
  · subst ht0; simp [cuspIntegrand_apply]
  · have ht_pos : 0 < t := lt_of_le_of_ne (ha0.trans ht.1) (Ne.symm ht0)
    have hbc_eq : b + h = c := by dsimp [b, c, h]; push_cast; ring
    have hth_mem : t + h ∈ Set.Ioc 0 (Real.pi / 2) :=
      ⟨by positivity, by linarith [ht.2, hbc_eq, hcπ]⟩
    have hmono := antitoneOn_cuspWeight
      ⟨ht_pos, (ht.2.trans hbc).trans hcπ⟩ hth_mem (by linarith [show 0 < h by positivity])
    change 0 ≤ (cuspIntegrand n t -
      Real.cos (t + h) / Real.sqrt (Real.sin (t + h)) * Real.sin (2 * (n : ℝ) * t))
    rw [cuspIntegrand_apply, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr hmono) hsin_nn

private lemma cusp_tail_nonneg {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : 2 * k ≤ n) :
    0 ≤ ∫ u in ((2 * k : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))..(Real.pi / 2), cuspIntegrand n u := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ := Real.pi / (2 * (n : ℝ))
  have hbase_le : ∀ r : ℕ, 2 * r ≤ n → r = n / 2 →
      0 ≤ ∫ u in ((2 * r : ℕ) : ℝ) * h..(Real.pi / 2), cuspIntegrand n u := by
    intro r hr _
    rcases eq_or_lt_of_le hr with heq | hlt
    · have hpt : ((2 * r : ℕ) : ℝ) * h = Real.pi / 2 := by
        rw [heq]; dsimp [h]; field_simp [hn_pos.ne']
      rw [hpt, intervalIntegral.integral_same]
    · have hodd : 2 * r + 1 = n := by omega
      have ha0 : 0 ≤ ((2 * r : ℕ) : ℝ) * h := by positivity
      have hb : ((2 * r : ℕ) : ℝ) * h ≤ Real.pi / 2 := by
        rw [show Real.pi / 2 = (n : ℝ) * h by dsimp [h]; field_simp [hn_pos.ne']]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
      refine intervalIntegral.integral_nonneg hb fun u hu ↦ ?_
      refine cuspIntegrand_nonneg_of_sin_nonneg (ha0.trans hu.1) hu.2 ?_
      have hlo : ((2 * r : ℕ) : ℝ) * Real.pi ≤ 2 * (n : ℝ) * u := by
        calc ((2 * r : ℕ) : ℝ) * Real.pi = 2 * (n : ℝ) * (((2 * r : ℕ) : ℝ) * h) := by
              dsimp [h]; field_simp [hn_pos.ne']
          _ ≤ 2 * (n : ℝ) * u := mul_le_mul_of_nonneg_left hu.1 (by positivity)
      have hhi : 2 * (n : ℝ) * u ≤ ((2 * r : ℕ) : ℝ) * Real.pi + Real.pi := by
        calc 2 * (n : ℝ) * u ≤ 2 * (n : ℝ) * (Real.pi / 2) :=
              mul_le_mul_of_nonneg_left hu.2 (by positivity)
          _ = (n : ℝ) * Real.pi := by ring
          _ = ((2 * r : ℕ) : ℝ) * Real.pi + Real.pi := by
              rw [← hodd]; push_cast; ring
      have hper : Real.sin (2 * (n : ℝ) * u) =
          Real.sin (2 * (n : ℝ) * u - ((2 * r : ℕ) : ℝ) * Real.pi) := by
        rw [show 2 * (n : ℝ) * u - ((2 * r : ℕ) : ℝ) * Real.pi =
            2 * (n : ℝ) * u + ((-r : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi]
      rw [hper]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hdown : ∀ m : ℕ, 2 * k + 2 * m ≤ n →
      ∫ u in ((2 * k : ℕ) : ℝ) * h..(Real.pi / 2), cuspIntegrand n u =
        (∑ j ∈ Finset.range m,
          ∫ u in ((2 * (k + j) : ℕ) : ℝ) * h..((2 * (k + j) + 2 : ℕ) : ℝ) * h,
            cuspIntegrand n u) +
        ∫ u in ((2 * (k + m) : ℕ) : ℝ) * h..(Real.pi / 2), cuspIntegrand n u := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm0 : 2 * k + 2 * m ≤ n := by omega
      have h_ih := ih hm0
      have ha0 : 0 ≤ ((2 * (k + m) : ℕ) : ℝ) * h := by positivity
      have hab : ((2 * (k + m) : ℕ) : ℝ) * h ≤ ((2 * (k + m) + 2 : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 * (k + m) ≤ 2 * (k + m) + 2))
          (by positivity)
      have hbπ : ((2 * (k + m) + 2 : ℕ) : ℝ) * h ≤ Real.pi / 2 := by
        rw [show Real.pi / 2 = (n : ℝ) * h by dsimp [h]; field_simp [hn_pos.ne']]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : 2 * (k + m) + 2 ≤ n)) (by positivity)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cuspIntegrand n ha0 hab hbπ)
        (intervalIntegrable_cuspIntegrand n (ha0.trans hab) hbπ le_rfl)
      rw [show 2 * (k + (m + 1)) = 2 * (k + m) + 2 by omega]
      rw [Finset.sum_range_succ, add_assoc, hsplit]
      exact h_ih
  set m : ℕ := n / 2 - k
  have hm_bound : 2 * k + 2 * m ≤ n := by omega
  have hkm : k + m = n / 2 := by omega
  have h_eq := hdown m hm_bound
  have h_cast : ((2 * k : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) = ((2 * k : ℕ) : ℝ) * h := by
    simp [h]; ring
  rw [h_cast, h_eq]
  refine add_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) ?_
  · have hj_lt : j < m := Finset.mem_range.mp hj
    have h_mul : 2 * (k + j) + 2 ≤ n := by omega
    have hblk := cusp_pair_block_nonneg hn (k + j) h_mul
    simpa [h, mul_div_assoc] using hblk
  · rw [hkm]
    exact hbase_le (n / 2) (by omega) rfl

private lemma cusp_first_pair_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (200 * Real.sqrt (n : ℝ)) ≤
      ∫ u in (0 : ℝ)..(Real.pi / (n : ℝ)), cuspIntegrand n u := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2_le_n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set h : ℝ := Real.pi / (2 * (n : ℝ))
  have hh_pos : 0 < h := by positivity
  have h2h : 2 * h = Real.pi / (n : ℝ) := by dsimp [h]; ring
  have h2h_le : 2 * h ≤ Real.pi / 2 := by
    rw [h2h]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2_le_n
  have hh_le_pi2 : h ≤ Real.pi / 2 := by linarith
  have h_sub_int : IntervalIntegrable
      (fun u ↦ (Real.cos (u + h) / Real.sqrt (Real.sin (u + h))) * Real.sin (2 * (n : ℝ) * u))
      volume 0 h := by
    have h_eq : Set.EqOn (fun u ↦ -(cuspIntegrand n (u + h)))
        (fun u ↦ (Real.cos (u + h) / Real.sqrt (Real.sin (u + h))) * Real.sin (2 * (n : ℝ) * u))
        (Set.uIoc 0 h) := fun u _ ↦ by
      simp only [cuspIntegrand_apply]
      rw [show 2 * (n : ℝ) * (u + h) = 2 * (n : ℝ) * u + Real.pi by
          dsimp [h]; field_simp [hn_pos.ne'], Real.sin_add_pi]; ring
    have h_int := ((intervalIntegrable_cuspIntegrand n hh_pos.le (by linarith)
      h2h_le).comp_add_right h).neg
    have h_int' : IntervalIntegrable (fun u ↦ -(cuspIntegrand n (u + h))) volume 0 h := by
      convert h_int using 2 <;> linarith
    exact (intervalIntegrable_congr h_eq).mp h_int'
  have hblk_split : ∫ u in (0 : ℝ)..(Real.pi / (n : ℝ)), cuspIntegrand n u =
      ∫ u in (0 : ℝ)..h, (Real.cos u / Real.sqrt (Real.sin u) -
        Real.cos (u + h) / Real.sqrt (Real.sin (u + h))) * Real.sin (2 * (n : ℝ) * u) := by
    rw [← h2h, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cuspIntegrand n le_rfl hh_pos.le hh_le_pi2)
      (intervalIntegrable_cuspIntegrand n hh_pos.le (by linarith) h2h_le)]
    have hshift : ∫ u in h..(2 * h), cuspIntegrand n u =
        -∫ u in (0 : ℝ)..h, (Real.cos (u + h) / Real.sqrt (Real.sin (u + h))) *
          Real.sin (2 * (n : ℝ) * u) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun u ↦ cuspIntegrand n u) h (a := (0 : ℝ)) (b := h)
      rw [zero_add, show h + h = 2 * h by ring] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [cuspIntegrand_apply]
      rw [show 2 * (n : ℝ) * (u + h) = 2 * (n : ℝ) * u + Real.pi by
          dsimp [h]; field_simp [hn_pos.ne'], Real.sin_add_pi]
      ring
    rw [hshift, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_cuspIntegrand n le_rfl hh_pos.le hh_le_pi2) h_sub_int]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [cuspIntegrand_apply]; ring
  set g : ℝ → ℝ := fun u ↦ (Real.cos u / Real.sqrt (Real.sin u) -
    Real.cos (u + h) / Real.sqrt (Real.sin (u + h))) * Real.sin (2 * (n : ℝ) * u)
  have hg_nn : ∀ u ∈ Set.Icc (0 : ℝ) h, 0 ≤ g u := fun u hu ↦ by
    have hsin_nn : 0 ≤ Real.sin (2 * (n : ℝ) * u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) hu.1)
        ((mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_eq (by
          dsimp [h]; field_simp [hn_pos.ne']))
    by_cases hu0 : u = 0
    · subst hu0; simp [g]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hmono : Real.cos (u + h) / Real.sqrt (Real.sin (u + h)) ≤
          Real.cos u / Real.sqrt (Real.sin u) :=
        antitoneOn_cuspWeight
          ⟨hu_pos, (hu.2.trans (by linarith)).trans h2h_le⟩
          ⟨by positivity, by linarith [hu.2, h2h_le]⟩ (le_add_of_nonneg_right hh_pos.le)
      dsimp only [g]
      exact mul_nonneg (sub_nonneg.mpr hmono) hsin_nn
  set p1 : ℝ := Real.pi / (20 * (n : ℝ))
  set p2 : ℝ := Real.pi / (10 * (n : ℝ))
  have hp1_pos : 0 < p1 := by positivity
  have hp12 : p1 ≤ p2 := by dsimp [p1, p2]; gcongr; norm_num
  have hp2_le : p2 ≤ h := by dsimp [p2, h]; gcongr; norm_num
  have hg_int_0h : IntervalIntegrable g volume 0 h :=
    ((intervalIntegrable_cuspIntegrand n le_rfl hh_pos.le hh_le_pi2).sub h_sub_int).congr
      fun u _ ↦ by dsimp [g]; rw [cuspIntegrand_apply]; ring
  have hg_sub_int : ∫ u in p1..p2, g u ≤ ∫ u in (0 : ℝ)..h, g u :=
    intervalIntegral.integral_mono_interval hp1_pos.le hp12 hp2_le
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu ↦
        hg_nn u ⟨hu.1.le, hu.2⟩)) hg_int_0h
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hg_on_sub : ∀ u ∈ Set.Icc p1 p2, Real.sqrt (n : ℝ) / 15 ≤ g u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hp1_pos hu.1
    have huπ6 : u ≤ Real.pi / 6 := by
      have : p2 ≤ Real.pi / (10 * (2 : ℝ)) := by dsimp [p2]; gcongr
      exact hu.2.trans (this.trans (by gcongr; norm_num))
    have huh_pi2 : u + h ≤ Real.pi / 2 := by
      calc u + h ≤ p2 + h := by linarith [hu.2]
        _ = 6 * Real.pi / (10 * (n : ℝ)) := by dsimp [p2, h]; ring
        _ ≤ 6 * Real.pi / (10 * (2 : ℝ)) := by gcongr
        _ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hcos_u : Real.sqrt 3 / 2 ≤ Real.cos u := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hu_pos.le (by linarith [Real.pi_pos]) huπ6
    have hsin_u_bound : Real.sin u ≤ 2 / (5 * (n : ℝ)) := by
      calc Real.sin u ≤ u := Real.sin_le hu_pos.le
        _ ≤ p2 := hu.2
        _ ≤ 4 / (10 * (n : ℝ)) := div_le_div_of_nonneg_right hpi4.le (by positivity)
        _ = 2 / (5 * (n : ℝ)) := by ring
    have hsin_uh_lb : (11 : ℝ) / (10 * (n : ℝ)) ≤ Real.sin (u + h) := by
      have hp1h : 11 * Real.pi / (20 * (n : ℝ)) ≤ u + h := by
        have : p1 + h ≤ u + h := by linarith [hu.1]
        linarith [show 11 * Real.pi / (20 * (n : ℝ)) = p1 + h by dsimp [p1, h]; ring]
      have hj := Real.mul_le_sin (by positivity) huh_pi2
      calc (11 : ℝ) / (10 * (n : ℝ)) = (2 / Real.pi) * (11 * Real.pi / (20 * (n : ℝ))) := by
            field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
        _ ≤ (2 / Real.pi) * (u + h) := mul_le_mul_of_nonneg_left hp1h (by positivity)
        _ ≤ Real.sin (u + h) := hj
    have hsin_u_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos (lt_of_le_of_lt huπ6 (by linarith [Real.pi_pos]))
    have h_diff_ge : (1 / 3 : ℝ) * Real.sqrt (n : ℝ) ≤
        Real.cos u / Real.sqrt (Real.sin u) -
          Real.cos (u + h) / Real.sqrt (Real.sin (u + h)) := by
      have hterm1 : (Real.sqrt 15 / (2 * Real.sqrt 2)) * Real.sqrt (n : ℝ) ≤
          Real.cos u / Real.sqrt (Real.sin u) := by
        have h_den : Real.sqrt (Real.sin u) ≤ Real.sqrt 2 / Real.sqrt (5 * (n : ℝ)) := by
          rw [← Real.sqrt_div (by positivity)]
          exact Real.sqrt_le_sqrt hsin_u_bound
        have hcos_u_nn : 0 ≤ Real.cos u := le_trans (by positivity) hcos_u
        have h_div := div_le_div₀ hcos_u_nn hcos_u (Real.sqrt_pos.mpr hsin_u_pos) h_den
        refine le_trans ?_ h_div
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
        have h15 : Real.sqrt 3 * Real.sqrt 5 = Real.sqrt 15 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        have h2p : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        rw [← h15]
        field_simp [h2p]
        exact le_rfl
      have hterm2 : Real.cos (u + h) / Real.sqrt (Real.sin (u + h)) ≤
          Real.sqrt (10 / 11 : ℝ) * Real.sqrt (n : ℝ) := by
        have h_den : Real.sqrt (11 / (10 * (n : ℝ))) ≤ Real.sqrt (Real.sin (u + h)) :=
          Real.sqrt_le_sqrt hsin_uh_lb
        refine (div_le_div₀ zero_le_one (Real.cos_le_one _)
          (Real.sqrt_pos.mpr (by positivity)) h_den).trans_eq ?_
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_div (by norm_num)]
        have h10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have h11 : Real.sqrt 11 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hn' : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [h10, h11, hn']
      have h_num_gap : (1 / 3 : ℝ) ≤
          Real.sqrt 15 / (2 * Real.sqrt 2) - Real.sqrt (10 / 11 : ℝ) := by
        have h15_gt : (133 : ℝ) / 100 < Real.sqrt 15 / (2 * Real.sqrt 2) := by
          rw [lt_div_iff₀ (by positivity)]
          have h2_lt : Real.sqrt 2 < (10 / 7 : ℝ) :=
            (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
          have h15_low : (19 / 5 : ℝ) < Real.sqrt 15 :=
            Real.lt_sqrt_of_sq_lt (by norm_num)
          nlinarith
        have h10_lt : Real.sqrt (10 / 11 : ℝ) < (29 / 30 : ℝ) :=
          (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
        linarith
      calc (1 / 3 : ℝ) * Real.sqrt (n : ℝ)
          ≤ (Real.sqrt 15 / (2 * Real.sqrt 2) - Real.sqrt (10 / 11 : ℝ)) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right h_num_gap (Real.sqrt_nonneg _)
        _ = (Real.sqrt 15 / (2 * Real.sqrt 2)) * Real.sqrt (n : ℝ) -
            Real.sqrt (10 / 11 : ℝ) * Real.sqrt (n : ℝ) := by ring
        _ ≤ Real.cos u / Real.sqrt (Real.sin u) -
            Real.cos (u + h) / Real.sqrt (Real.sin (u + h)) := sub_le_sub hterm1 hterm2
    have hsin_2n_lb : (1 : ℝ) / 5 ≤ Real.sin (2 * (n : ℝ) * u) := by
      have hlo : Real.pi / 10 ≤ 2 * (n : ℝ) * u := by
        calc Real.pi / 10 = 2 * (n : ℝ) * p1 := by dsimp [p1]; field_simp [hn_pos.ne']; ring
          _ ≤ 2 * (n : ℝ) * u := mul_le_mul_of_nonneg_left hu.1 (by positivity)
      have hhi : 2 * (n : ℝ) * u ≤ Real.pi / 5 := by
        calc 2 * (n : ℝ) * u ≤ 2 * (n : ℝ) * p2 := mul_le_mul_of_nonneg_left hu.2 (by positivity)
          _ = Real.pi / 5 := by dsimp [p2]; field_simp [hn_pos.ne']; ring
      have h_j : (2 / Real.pi) * (2 * (n : ℝ) * u) ≤ Real.sin (2 * (n : ℝ) * u) :=
        Real.mul_le_sin (by positivity) (hhi.trans (by linarith [Real.pi_pos]))
      calc (1 : ℝ) / 5 = (2 / Real.pi) * (Real.pi / 10) := by
            field_simp [Real.pi_ne_zero]; ring
        _ ≤ (2 / Real.pi) * (2 * (n : ℝ) * u) := mul_le_mul_of_nonneg_left hlo (by positivity)
        _ ≤ Real.sin (2 * (n : ℝ) * u) := h_j
    have h_diff_nn : 0 ≤ Real.cos u / Real.sqrt (Real.sin u) -
        Real.cos (u + h) / Real.sqrt (Real.sin (u + h)) :=
      le_trans (by positivity) h_diff_ge
    dsimp [g]
    calc Real.sqrt (n : ℝ) / 15
        = ((1 / 3 : ℝ) * Real.sqrt (n : ℝ)) * (1 / 5) := by ring
      _ ≤ (Real.cos u / Real.sqrt (Real.sin u) -
            Real.cos (u + h) / Real.sqrt (Real.sin (u + h))) * Real.sin (2 * (n : ℝ) * u) :=
          mul_le_mul h_diff_ge hsin_2n_lb (by positivity) h_diff_nn
  have hconst_int : ∫ _ in p1..p2, Real.sqrt (n : ℝ) / 15 ≤ ∫ u in p1..p2, g u :=
    intervalIntegral.integral_mono_on hp12 intervalIntegrable_const
      (hg_int_0h.mono_set (Set.uIcc_subset_uIcc
        (by
          rw [Set.uIcc_of_le (hp1_pos.le.trans (hp12.trans hp2_le))]
          exact ⟨hp1_pos.le, hp12.trans hp2_le⟩)
        (by
          rw [Set.uIcc_of_le (hp1_pos.le.trans (hp12.trans hp2_le))]
          exact ⟨hp1_pos.le.trans hp12, hp2_le⟩)))
      hg_on_sub
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show p2 - p1 = Real.pi / (20 * (n : ℝ)) by dsimp [p1, p2]; ring] at hconst_int
  have h_final : (1 : ℝ) / (200 * Real.sqrt (n : ℝ)) ≤
      (Real.pi / (20 * (n : ℝ))) * (Real.sqrt (n : ℝ) / 15) := by
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_pos.ne'
    have h300 : (1 : ℝ) / (200 * Real.sqrt (n : ℝ)) ≤ (3 : ℝ) / (300 * Real.sqrt (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3eq : (3 : ℝ) / (300 * Real.sqrt (n : ℝ)) =
        ((3 : ℝ) / (20 * (n : ℝ))) * (Real.sqrt (n : ℝ) / 15) := by
      have hn_sq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt hn_pos.le).symm
      calc (3 : ℝ) / (300 * Real.sqrt (n : ℝ))
          = (3 * Real.sqrt (n : ℝ)) / (300 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
              field_simp [hsqrt_ne]
        _ = (3 * Real.sqrt (n : ℝ)) / (300 * (n : ℝ)) := by rw [← hn_sq]
        _ = ((3 : ℝ) / (20 * (n : ℝ))) * (Real.sqrt (n : ℝ) / 15) := by ring
    calc (1 : ℝ) / (200 * Real.sqrt (n : ℝ))
        ≤ (3 : ℝ) / (300 * Real.sqrt (n : ℝ)) := h300
      _ = ((3 : ℝ) / (20 * (n : ℝ))) * (Real.sqrt (n : ℝ) / 15) := h3eq
      _ ≤ (Real.pi / (20 * (n : ℝ))) * (Real.sqrt (n : ℝ) / 15) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpi3.le (by positivity))
            (by positivity)
  rw [hblk_split]
  exact h_final.trans (hconst_int.trans hg_sub_int)

/-- Quantitative lower bound for the cusp integral: for every `n ≥ 1`,
`1 / (200 * √n) ≤ ∫_0^{π/2} cuspIntegrand n u du`. -/
theorem cusp_integral_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (200 * Real.sqrt (n : ℝ)) ≤
      ∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand n u := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h_nn : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ cuspIntegrand 1 u := fun u hu ↦ by
      refine cuspIntegrand_nonneg_of_sin_nonneg hu.1 hu.2 ?_
      simpa using Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2])
    have h_mono : ∫ u in (Real.pi / 12)..(Real.pi / 6), cuspIntegrand 1 u ≤
        ∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand 1 u :=
      intervalIntegral.integral_mono_interval (by positivity) (by gcongr; norm_num)
        (by gcongr; norm_num)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu ↦
          h_nn u ⟨hu.1.le, hu.2⟩))
        (intervalIntegrable_cuspIntegrand 1 le_rfl (by positivity) le_rfl)
    have h_pt : ∀ u ∈ Set.Icc (Real.pi / 12) (Real.pi / 6), (1 / 4 : ℝ) ≤ cuspIntegrand 1 u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      have hcos : Real.sqrt 3 / 2 ≤ Real.cos u := by
        rw [← Real.cos_pi_div_six]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hu_pos.le (by linarith [Real.pi_pos]) hu.2
      have hden : Real.sqrt (Real.sin u) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Real.sin_le_one u)
      have hsin2 : (1 / 2 : ℝ) ≤ Real.sin (2 * ((1 : ℕ) : ℝ) * u) := by
        rw [Nat.cast_one, show 2 * (1 : ℝ) * u = 2 * u by ring]
        have hlo : Real.pi / 6 ≤ 2 * u := by linarith [hu.1]
        have hhi : 2 * u ≤ Real.pi / 3 := by linarith [hu.2]
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (hhi.trans (by linarith [Real.pi_pos])) hlo
      have hsin_pos : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu_pos (lt_of_le_of_lt hu.2 (by linarith [Real.pi_pos]))
      have h3_gt : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
        have : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
        linarith
      have hcos_nn : 0 ≤ Real.cos u := le_trans (by positivity) (h3_gt.trans hcos)
      rw [cuspIntegrand_apply]
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ (Real.cos u / Real.sqrt (Real.sin u)) * Real.sin (2 * ((1 : ℕ) : ℝ) * u) :=
            mul_le_mul ((h3_gt.trans hcos).trans (le_div_self hcos_nn
              (Real.sqrt_pos.mpr hsin_pos) hden)) hsin2 (by positivity)
              (div_nonneg hcos_nn (Real.sqrt_nonneg _))
    have h_const : ∫ _ in (Real.pi / 12)..(Real.pi / 6), (1 / 4 : ℝ) ≤
        ∫ u in (Real.pi / 12)..(Real.pi / 6), cuspIntegrand 1 u :=
      intervalIntegral.integral_mono_on (by gcongr; norm_num) intervalIntegrable_const
        (intervalIntegrable_cuspIntegrand 1 (by positivity) (by gcongr; norm_num)
          (by gcongr; norm_num)) h_pt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi / 6 - Real.pi / 12 = Real.pi / 12 by ring] at h_const
    simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    linarith [h_const, h_mono, hpi3]
  · have hn2' : 2 ≤ n := hn2
    have h2_le_n : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
    have h_eq_split : ∫ u in (0 : ℝ)..(Real.pi / 2), cuspIntegrand n u =
        (∫ u in (0 : ℝ)..(Real.pi / (n : ℝ)), cuspIntegrand n u) +
          ∫ u in ((2 * 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))..(Real.pi / 2),
            cuspIntegrand n u := by
      have h_pt : ((2 * 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) = Real.pi / (n : ℝ) := by
        push_cast; ring
      rw [h_pt]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cuspIntegrand n le_rfl (by positivity)
          (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2_le_n))
        (intervalIntegrable_cuspIntegrand n (by positivity)
          (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2_le_n) le_rfl)).symm
    rw [h_eq_split]
    linarith [cusp_first_pair_lower_bound hn2', cusp_tail_nonneg hn 1 (by omega)]

end Papers.arxiv_2605_05967

end
