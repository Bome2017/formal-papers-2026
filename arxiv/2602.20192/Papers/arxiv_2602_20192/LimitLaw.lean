module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Asymptotic zero
   distribution of the polynomials $\widetildeΞ_n$", arXiv:2602.20192 (v1),
   https://arxiv.org/abs/2602.20192. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limiting Zero Distribution Law for $\widetilde{\Xi}_n$

This module defines and analyzes the limiting zero density $\rho$, cumulative distribution
function $F$, Borel probability measure $\mu$, upper-half-plane Stieltjes transform $s(z)$, and
endpoint asymptotics for the rescaled polynomials $\widetilde{\Xi}_n(x) = \Xi_n(\sqrt{x})$.

## Main declarations

* `Papers.«arxiv-2602.20192».limitDensity`: limiting density $\rho(x)$ supported on $(0, 1)$.
* `Papers.«arxiv-2602.20192».limitCdf`: limiting cumulative distribution function $F(x)$ on
  $\mathbb{R}$.
* `Papers.«arxiv-2602.20192».hasDerivAt_limitCdf`: derivative relation $F'(x) = \rho(x)$ on
  $(0, 1)$.
* `Papers.«arxiv-2602.20192».limitMeasure` & `Papers.«arxiv-2602.20192».limitProbabilityMeasure`:
  limiting Borel probability measure $\mu = \rho(x)\,dx$ on $\mathbb{R}$ with CDF $F$.
* `Papers.«arxiv-2602.20192».limitStieltjesExplicit`: explicit limiting Stieltjes transform $s(z)$
  and its upper-half-plane boundary inversion limit $-\pi^{-1} \mathrm{Im} s(x + i\varepsilon)
  \to \rho(x)$ as $\varepsilon \to 0^+$ for $x \in (0, 1)$.
* `Papers.«arxiv-2602.20192».tendsto_limitDensity_mul_sqrt_nhdsGT_zero`,
  `Papers.«arxiv-2602.20192».tendsto_limitCdf_div_sqrt_nhdsGT_zero`, and
  `Papers.«arxiv-2602.20192».tendsto_one_sub_limitCdf_mul_log_nhdsLT_one`: endpoint asymptotics at
  $x \to 0^+$ and $x \to 1^-$.

## Source correspondence

* `arXiv:2602.20192v1`, `article3.tex` (`\label{eq:rho-density}`, `\label{eq:s-limit}`,
  `\label{thm:limiting-density}`, `\label{thm:limiting-zero-distribution}`, and
  `\label{sec:interpretation}`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2602_20192

/-! ### Limiting density -/

/-- Limiting zero density $\rho(x)$ of $\widetilde{\Xi}_n$, supported on $(0, 1)$ and defined by
$\rho(x) = \frac{2}{\sqrt{x}(1 - x)\left(\log^2\frac{1 - \sqrt{x}}{1 + \sqrt{x}} + \pi^2\right)}$
for $0 < x < 1$ and $0$ otherwise. -/
noncomputable def limitDensity (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    2 / (Real.sqrt x * (1 - x) *
      ((Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x))) ^ 2 + Real.pi ^ 2))
  else 0

theorem limitDensity_def (x : ℝ) :
    limitDensity x =
      if 0 < x ∧ x < 1 then
        2 / (Real.sqrt x * (1 - x) *
          ((Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x))) ^ 2 + Real.pi ^ 2))
      else 0 := rfl

theorem limitDensity_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    limitDensity x =
      2 / (Real.sqrt x * (1 - x) *
        ((Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x))) ^ 2 + Real.pi ^ 2)) := by
  simp [limitDensity, hx.1, hx.2]

theorem limitDensity_of_not_mem_Ioo {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    limitDensity x = 0 := by
  simp [limitDensity, show ¬(0 < x ∧ x < 1) from hx]

private lemma one_sub_sqrt_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - Real.sqrt x := by
  have hsqrt : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hx.1.le hx.2
  linarith

private lemma log_sq_add_pi_sq_pos (r : ℝ) :
    0 < Real.log r ^ 2 + Real.pi ^ 2 := by
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hlog : 0 ≤ Real.log r ^ 2 := sq_nonneg _
  linarith

private lemma limitDensity_denom_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sqrt x * (1 - x) *
      ((Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x))) ^ 2 + Real.pi ^ 2) := by
  have h1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have h2 : 0 < 1 - x := sub_pos.mpr hx.2
  have h3 : 0 < (Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x))) ^ 2 + Real.pi ^ 2 :=
    log_sq_add_pi_sq_pos _
  positivity

/-- The limiting density $\rho(x)$ is non-negative everywhere on $\mathbb{R}$. -/
theorem limitDensity_nonneg (x : ℝ) : 0 ≤ limitDensity x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [limitDensity_of_mem_Ioo hx]
    exact div_nonneg (by positivity) (limitDensity_denom_pos hx).le
  · rw [limitDensity_of_not_mem_Ioo hx]

/-- The limiting density $\rho(x)$ is strictly positive on $(0, 1)$. -/
theorem limitDensity_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < limitDensity x := by
  rw [limitDensity_of_mem_Ioo hx]
  exact div_pos (by positivity) (limitDensity_denom_pos hx)

/-- The limiting density $\rho$ is continuous on the open interval $(0, 1)$. -/
theorem continuousOn_limitDensity_Ioo : ContinuousOn limitDensity (Ioo (0 : ℝ) 1) := by
  refine ContinuousOn.congr ?_ (fun _ hx ↦ limitDensity_of_mem_Ioo hx)
  refine continuousOn_const.div ?_ (fun x hx ↦ (limitDensity_denom_pos hx).ne')
  refine (Real.continuous_sqrt.continuousOn.mul
    (continuous_const.sub continuous_id).continuousOn).mul ?_
  refine ContinuousOn.add ?_ continuousOn_const
  refine ContinuousOn.pow ?_ 2
  refine Real.continuousOn_log.comp ?_ (fun x hx ↦ ?_)
  · refine (continuous_const.sub Real.continuous_sqrt).continuousOn.div
      (continuous_const.add Real.continuous_sqrt).continuousOn (fun x hx ↦ ?_)
    have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    linarith
  · have hnum : 0 < 1 - Real.sqrt x := one_sub_sqrt_pos_of_mem_Ioo hx
    have hden : 0 < 1 + Real.sqrt x := by
      have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
      linarith
    exact (div_pos hnum hden).ne'

/-- The limiting density $\rho : \mathbb{R} \to \mathbb{R}$ is Borel measurable. -/
theorem measurable_limitDensity : Measurable limitDensity := by
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  fun_prop

/-! ### Limiting cumulative distribution function -/

/-- Limiting cumulative distribution function $F(x)$ of $\widetilde{\Xi}_n$, equal to $0$ for
$x \le 0$, $\frac{2}{\pi}\arctan\left(\frac{1}{\pi}\log\frac{1 + \sqrt{x}}{1 - \sqrt{x}}\right)$
for $0 < x < 1$, and $1$ for $1 \le x$. -/
noncomputable def limitCdf (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x < 1 then
    (2 / Real.pi) * Real.arctan ((1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
  else 1

theorem limitCdf_def (x : ℝ) :
    limitCdf x =
      if x ≤ 0 then 0
      else if x < 1 then
        (2 / Real.pi) *
          Real.arctan ((1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
      else 1 := rfl

theorem limitCdf_of_le_zero {x : ℝ} (hx : x ≤ 0) : limitCdf x = 0 := by
  simp [limitCdf, hx]

theorem limitCdf_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    limitCdf x =
      (2 / Real.pi) *
        Real.arctan ((1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) := by
  simp [limitCdf, hx.2, not_le.mpr hx.1]

theorem limitCdf_of_one_le {x : ℝ} (hx : 1 ≤ x) : limitCdf x = 1 := by
  simp [limitCdf, show ¬(x ≤ 0) by linarith, not_lt.mpr hx]

private noncomputable def limitCdfInterior (x : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan ((1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))

private lemma hasDerivAt_limitCdfInterior {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt limitCdfInterior (limitDensity x) x := by
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h1_sub_sqrt : 0 < 1 - Real.sqrt x := one_sub_sqrt_pos_of_mem_Ioo hx
  have h1_add_sqrt : 0 < 1 + Real.sqrt x := by linarith
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
  have hnum : HasDerivAt (fun t ↦ 1 + Real.sqrt t) (1 / (2 * Real.sqrt x)) x := hs.const_add 1
  have hden : HasDerivAt (fun t ↦ 1 - Real.sqrt t) (-(1 / (2 * Real.sqrt x))) x :=
    hs.const_sub 1
  have hrat :
      HasDerivAt (fun t ↦ (1 + Real.sqrt t) / (1 - Real.sqrt t))
        ((1 / (2 * Real.sqrt x) * (1 - Real.sqrt x) -
          (1 + Real.sqrt x) * -(1 / (2 * Real.sqrt x))) / (1 - Real.sqrt x) ^ 2) x :=
    hnum.div hden h1_sub_sqrt.ne'
  have hrat_val :
      (1 / (2 * Real.sqrt x) * (1 - Real.sqrt x) -
        (1 + Real.sqrt x) * -(1 / (2 * Real.sqrt x))) / (1 - Real.sqrt x) ^ 2 =
      1 / (Real.sqrt x * (1 - Real.sqrt x) ^ 2) := by
    field_simp
    ring
  rw [hrat_val] at hrat
  have hlog :
      HasDerivAt (fun t ↦ Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)))
        ((1 / (Real.sqrt x * (1 - Real.sqrt x) ^ 2)) /
          ((1 + Real.sqrt x) / (1 - Real.sqrt x))) x :=
    hrat.log (div_pos h1_add_sqrt h1_sub_sqrt).ne'
  have hlog_val :
      (1 / (Real.sqrt x * (1 - Real.sqrt x) ^ 2)) /
        ((1 + Real.sqrt x) / (1 - Real.sqrt x)) =
      1 / (Real.sqrt x * (1 - x)) := by
    have hprod : (1 - Real.sqrt x) * (1 + Real.sqrt x) = 1 - x := by nlinarith
    field_simp
    nlinarith
  rw [hlog_val] at hlog
  have harg :
      HasDerivAt (fun t ↦ (1 / Real.pi) * Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)))
        ((1 / Real.pi) * (1 / (Real.sqrt x * (1 - x)))) x :=
    hlog.const_mul (1 / Real.pi)
  have harctan :
      HasDerivAt limitCdfInterior
        ((2 / Real.pi) * (1 / (1 + ((1 / Real.pi) *
          Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) ^ 2) *
          ((1 / Real.pi) * (1 / (Real.sqrt x * (1 - x)))))) x :=
    (harg.arctan).const_mul (2 / Real.pi)
  refine harctan.congr_deriv ?_
  have hlog_inv :
      Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) =
        -Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)) := by
    rw [← Real.log_inv, inv_div]
  rw [limitDensity_of_mem_Ioo hx, hlog_inv, neg_sq]
  have hden_pos :
      0 < (Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) ^ 2 + Real.pi ^ 2 :=
    log_sq_add_pi_sq_pos _
  have hx_sub : 0 < 1 - x := sub_pos.mpr hx1
  field_simp
  ring

/-- At every interior point $x \in (0, 1)$, the limiting cumulative distribution function $F$ is
differentiable with derivative $F'(x) = \rho(x)$. -/
theorem hasDerivAt_limitCdf {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt limitCdf (limitDensity x) x := by
  refine (hasDerivAt_limitCdfInterior hx0 hx1).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
  exact limitCdf_of_mem_Ioo ht

/-- Right-hand boundary limit $\lim_{x \to 0^+} F(x) = 0$. -/
theorem tendsto_limitCdf_nhdsGT_zero : Tendsto limitCdf (𝓝[>] 0) (𝓝 0) := by
  have heq : limitCdf =ᶠ[𝓝[>] 0] limitCdfInterior := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact limitCdf_of_mem_Ioo hx
  rw [tendsto_congr' heq]
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun x ↦ 1 + Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
  have hden : Tendsto (fun x ↦ 1 - Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt
  have hrat :
      Tendsto (fun x ↦ (1 + Real.sqrt x) / (1 - Real.sqrt x)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hnum.div hden one_ne_zero
    rwa [div_one] at h
  have hlog :
      Tendsto (fun x ↦ Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    rwa [Real.log_one] at h
  have harg :
      Tendsto (fun x ↦ (1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlog
  have harctan :
      Tendsto (fun x ↦
        Real.arctan ((1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuous_arctan.tendsto 0).comp harg
    rwa [Real.arctan_zero] at h
  have hmul := (tendsto_const_nhds (x := 2 / Real.pi)).mul harctan
  rwa [mul_zero] at hmul

private lemma tendsto_log_one_add_div_one_sub_nhdsLT_one :
    Tendsto (fun x ↦ Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) (𝓝[<] 1) atTop := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun x ↦ 1 + Real.sqrt x) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
    norm_num at h
    exact h
  have hden0 : Tendsto (fun x ↦ 1 - Real.sqrt x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt
  have hden_pos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < 1 - Real.sqrt x := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact one_sub_sqrt_pos_of_mem_Ioo hx
  have hden : Tendsto (fun x ↦ 1 - Real.sqrt x) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0 hden_pos
  have hinv : Tendsto (fun x ↦ (1 - Real.sqrt x)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hrat :
      Tendsto (fun x ↦ (1 + Real.sqrt x) / (1 - Real.sqrt x)) (𝓝[<] (1 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using
      Tendsto.pos_mul_atTop (zero_lt_two : (0 : ℝ) < 2) hnum hinv
  exact Real.tendsto_log_atTop.comp hrat

/-- Left-hand boundary limit $\lim_{x \to 1^-} F(x) = 1$. -/
theorem tendsto_limitCdf_nhdsLT_one : Tendsto limitCdf (𝓝[<] 1) (𝓝 1) := by
  have heq : limitCdf =ᶠ[𝓝[<] 1] limitCdfInterior := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact limitCdf_of_mem_Ioo hx
  rw [tendsto_congr' heq]
  have hpi_inv : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
  have harg :
      Tendsto (fun x ↦ (1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
        (𝓝[<] (1 : ℝ)) atTop :=
    Tendsto.const_mul_atTop hpi_inv tendsto_log_one_add_div_one_sub_nhdsLT_one
  have harctan :
      Tendsto (fun x ↦
        Real.arctan ((1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))))
        (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  have hlim : (2 / Real.pi) * (Real.pi / 2) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have hmul := (tendsto_const_nhds (x := 2 / Real.pi)).mul harctan
  rwa [hlim] at hmul

/-- The limiting cumulative distribution function $F$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_limitCdf : Continuous limitCdf := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx0] with t ht
    exact (limitCdf_of_le_zero ht.le).symm
  · have hleft : ContinuousWithinAt limitCdf (Iic 0) 0 := by
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr ?_ (limitCdf_of_le_zero le_rfl)
      intro t ht
      exact limitCdf_of_le_zero ht
    have hright : ContinuousWithinAt limitCdf (Ioi 0) 0 := by
      simpa [ContinuousWithinAt, limitCdf_of_le_zero le_rfl] using tendsto_limitCdf_nhdsGT_zero
    rw [← continuousWithinAt_univ, ← Iic_union_Ioi]
    exact hleft.union hright
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact (hasDerivAt_limitCdf hx0 hx1).continuousAt
    · have hleft : ContinuousWithinAt limitCdf (Iio 1) 1 := by
        simpa [ContinuousWithinAt, limitCdf_of_one_le le_rfl] using tendsto_limitCdf_nhdsLT_one
      have hright : ContinuousWithinAt limitCdf (Ici 1) 1 := by
        refine (continuousWithinAt_const (b := (1 : ℝ))).congr ?_ (limitCdf_of_one_le le_rfl)
        intro t ht
        exact limitCdf_of_one_le ht
      rw [← continuousWithinAt_univ, ← Iio_union_Ici]
      exact hleft.union hright
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds hx1] with t ht
      exact (limitCdf_of_one_le ht.le).symm

/-- The limiting cumulative distribution function $F$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_limitCdf_Icc : StrictMonoOn limitCdf (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_limitCdf.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_limitCdf hx.1 hx.2).deriv]
  exact limitDensity_pos_of_mem_Ioo hx

/-- The limiting cumulative distribution function $F$ is monotone on $\mathbb{R}$. -/
theorem monotone_limitCdf : Monotone limitCdf := by
  intro x y hxy
  by_cases hx0 : x ≤ 0
  · rw [limitCdf_of_le_zero hx0]
    by_cases hy0 : y ≤ 0
    · rw [limitCdf_of_le_zero hy0]
    · by_cases hy1 : y ≤ 1
      · rw [← limitCdf_of_le_zero le_rfl]
        exact strictMonoOn_limitCdf_Icc.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨by linarith, hy1⟩
          (by linarith)
      · rw [limitCdf_of_one_le (by linarith)]
        exact zero_le_one
  · by_cases hy1 : 1 ≤ y
    · rw [limitCdf_of_one_le hy1]
      by_cases hx1 : 1 ≤ x
      · rw [limitCdf_of_one_le hx1]
      · rw [← limitCdf_of_one_le le_rfl]
        exact strictMonoOn_limitCdf_Icc.monotoneOn ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩
          (by linarith)
    · exact strictMonoOn_limitCdf_Icc.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy

theorem limitCdf_nonneg (x : ℝ) : 0 ≤ limitCdf x := by
  rw [← limitCdf_of_le_zero le_rfl]
  by_cases hx : x ≤ 0
  · rw [limitCdf_of_le_zero hx, limitCdf_of_le_zero le_rfl]
  · exact monotone_limitCdf (by linarith)

theorem limitCdf_le_one (x : ℝ) : limitCdf x ≤ 1 := by
  rw [← limitCdf_of_one_le le_rfl]
  by_cases hx : 1 ≤ x
  · rw [limitCdf_of_one_le hx, limitCdf_of_one_le le_rfl]
  · exact monotone_limitCdf (by linarith)

/-! ### Limiting Borel probability measure -/

/-- Limiting Borel measure $\mu = \rho(x)\,dx$ on $\mathbb{R}$. -/
noncomputable def limitMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (limitDensity x))

/-- Fundamental theorem of calculus evaluation $\int_a^b \rho(x)\,dx = F(b) - F(a)$ for
$0 < a \le b < 1$. -/
theorem intervalIntegral_limitDensity_of_mem_Ioo {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    ∫ x in a..b, limitDensity x = limitCdf b - limitCdf a := by
  have hsub : uIcc a b ⊆ Ioo 0 1 := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Ioo ha0 hb1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · intro x hx
    have hx' := hsub hx
    exact hasDerivAt_limitCdf hx'.1 hx'.2
  · exact (continuousOn_limitDensity_Ioo.mono hsub).intervalIntegrable

private lemma lintegral_ofReal_limitDensity_Ioc {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (limitDensity x) =
      ENNReal.ofReal (limitCdf b - limitCdf a) := by
  have hsub : Icc a b ⊆ Ioo 0 1 := Icc_subset_Ioo ha0 hb1
  have hint : IntegrableOn limitDensity (Ioc a b) volume :=
    ((continuousOn_limitDensity_Ioo.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ limitDensity_nonneg)]
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral_limitDensity_of_mem_Ioo ha0 hab hb1]

private lemma lintegral_ofReal_limitDensity :
    ∫⁻ x, ENNReal.ofReal (limitDensity x) = 1 := by
  have hsupp :
      ∫⁻ x, ENNReal.ofReal (limitDensity x) =
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (limitDensity x) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1 with x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp [hx]
    · simp [hx, limitDensity_of_not_mem_Ioo hx]
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have ha0 : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have hb1 : ∀ n : ℕ, b n < 1 := fun n ↦ by dsimp [b]; linarith [ha0 n]
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha_le : a n ≤ 1 / 3 := one_div_le_one_div_of_le (by positivity) h3
    dsimp [b]
    linarith
  have hmono_set : Monotone (fun n ↦ Ioc (a n) (b n)) := by
    intro m n hmn
    apply Ioc_subset_Ioc
    · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    · have : a n ≤ a m := one_div_le_one_div_of_le (by positivity) (by gcongr)
      dsimp [b]
      linarith
  have hunion : (⋃ n : ℕ, Ioc (a n) (b n)) = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨n, hax, hxb⟩
      exact ⟨(ha0 n).trans hax, hxb.trans_lt (hb1 n)⟩
    · rintro ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / x) (1 / (1 - x)))
      refine ⟨n, ?_, ?_⟩
      · have h1 : 1 / x < (n : ℝ) + 3 :=
          lt_of_le_of_lt (le_max_left _ _) (lt_add_of_lt_of_pos hn (by norm_num))
        have h2 : 1 / ((n : ℝ) + 3) < x := by
          rw [div_lt_iff₀ (by positivity)] at h1 ⊢
          nlinarith
        exact h2
      · have h1 : 1 / (1 - x) < (n : ℝ) + 3 :=
          lt_of_le_of_lt (le_max_right _ _) (lt_add_of_lt_of_pos hn (by norm_num))
        have h2 : 1 / ((n : ℝ) + 3) < 1 - x := by
          have hx1' : 0 < 1 - x := sub_pos.mpr hx1
          rw [div_lt_iff₀ (by positivity)] at h1 ⊢
          nlinarith
        dsimp [b]
        linarith
  rw [hsupp, ← hunion,
    setLIntegral_iUnion_of_directed (fun x ↦ ENNReal.ofReal (limitDensity x)) hmono_set.directed_le]
  have heval : ∀ n : ℕ,
      ∫⁻ x in Ioc (a n) (b n), ENNReal.ofReal (limitDensity x) =
        ENNReal.ofReal (limitCdf (b n) - limitCdf (a n)) :=
    fun n ↦ lintegral_ofReal_limitDensity_Ioc (ha0 n) (hab n) (hb1 n)
  simp_rw [heval]
  have ha0_lim : Tendsto a atTop (𝓝 0) := by
    have h_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_atTop
  have ha_lim : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha0_lim (Eventually.of_forall ha0)
  have hb_lim : Tendsto b atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hb1)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ha0_lim
    rwa [sub_zero] at h
  have hcdf_lim :
      Tendsto (fun n ↦ ENNReal.ofReal (limitCdf (b n) - limitCdf (a n))) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun n ↦ limitCdf (b n) - limitCdf (a n)) atTop (𝓝 (1 - 0)) :=
      (tendsto_limitCdf_nhdsLT_one.comp hb_lim).sub (tendsto_limitCdf_nhdsGT_zero.comp ha_lim)
    rw [sub_zero] at hdiff
    have hcomp := (ENNReal.continuous_ofReal.tendsto 1).comp hdiff
    rwa [ENNReal.ofReal_one] at hcomp
  have hmono_seq : Monotone (fun n ↦ ENNReal.ofReal (limitCdf (b n) - limitCdf (a n))) := by
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    have h1 : limitCdf (a n) ≤ limitCdf (a m) :=
      monotone_limitCdf (one_div_le_one_div_of_le (by positivity) (by gcongr))
    have h2 : limitCdf (b m) ≤ limitCdf (b n) := by
      apply monotone_limitCdf
      have : a n ≤ a m := one_div_le_one_div_of_le (by positivity) (by gcongr)
      dsimp [b]
      linarith
    linarith
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_seq) hcdf_lim

/-- The limiting density $\rho$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_limitDensity : Integrable limitDensity volume := by
  refine ⟨measurable_limitDensity.aestronglyMeasurable, ?_⟩
  have hnorm :
      (∫⁻ x, ‖limitDensity x‖ₑ) = ∫⁻ x, ENNReal.ofReal (limitDensity x) := by
    congr 1 with x
    exact Real.eNorm_eq_ofReal (limitDensity_nonneg x)
  rw [HasFiniteIntegral, hnorm, lintegral_ofReal_limitDensity]
  exact ENNReal.one_lt_top

/-- The limiting density $\rho$ has total integral $1$. -/
theorem integral_limitDensity : ∫ x, limitDensity x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ limitDensity_nonneg)
    measurable_limitDensity.aestronglyMeasurable, lintegral_ofReal_limitDensity,
    ENNReal.toReal_one]

/-- The limiting measure $\mu = \rho(x)\,dx$ is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_limitMeasure : IsProbabilityMeasure limitMeasure := by
  refine ⟨?_⟩
  rw [limitMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_ofReal_limitDensity]

/-- The limiting Borel probability measure $\mu \in \mathcal{P}(\mathbb{R})$ of
$\widetilde{\Xi}_n$. -/
noncomputable def limitProbabilityMeasure : ProbabilityMeasure ℝ :=
  ⟨limitMeasure, isProbabilityMeasure_limitMeasure⟩

theorem limitMeasure_Ioo_compl : limitMeasure (Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [limitMeasure, withDensity_apply _ measurableSet_Ioo.compl]
  have hcongr :
      ∫⁻ x in (Ioo (0 : ℝ) 1)ᶜ, ENNReal.ofReal (limitDensity x) =
        ∫⁻ x in (Ioo (0 : ℝ) 1)ᶜ, (0 : ENNReal) := by
    refine setLIntegral_congr_fun measurableSet_Ioo.compl fun x hx ↦ ?_
    simp [limitDensity_of_not_mem_Ioo hx]
  rw [hcongr, lintegral_zero]

private lemma limitMeasure_Iic_zero : limitMeasure (Iic (0 : ℝ)) = 0 := by
  rw [limitMeasure, withDensity_apply _ measurableSet_Iic]
  have hcongr :
      ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (limitDensity x) =
        ∫⁻ x in Iic (0 : ℝ), (0 : ENNReal) := by
    refine setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    have hnot : x ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hx h.1
    simp [limitDensity_of_not_mem_Ioo hnot]
  rw [hcongr, lintegral_zero]

/-- Evaluation of the limiting measure on half-lines $(-\infty, x]$. -/
theorem limitMeasure_Iic (x : ℝ) : limitMeasure (Iic x) = ENNReal.ofReal (limitCdf x) := by
  by_cases hx0 : x ≤ 0
  · rw [limitCdf_of_le_zero hx0, ENNReal.ofReal_zero]
    exact measure_mono_null (Iic_subset_Iic.mpr hx0) limitMeasure_Iic_zero
  · push Not at hx0
    by_cases hx1 : x < 1
    · have hunion : Iic x = Iic 0 ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx0.le).symm
      rw [hunion, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        limitMeasure_Iic_zero, zero_add, limitMeasure, withDensity_apply _ measurableSet_Ioc]
      let a : ℕ → ℝ := fun n ↦ x / ((n : ℝ) + 2)
      have ha0 : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
      have hax : ∀ n : ℕ, a n ≤ x := fun n ↦ by
        dsimp [a]
        exact div_le_self hx0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmono_set : Monotone (fun n ↦ Ioc (a n) x) := by
        intro m n hmn
        apply Ioc_subset_Ioc _ le_rfl
        exact div_le_div_of_nonneg_left hx0.le (by positivity) (by gcongr)
      have hseq_union : (⋃ n : ℕ, Ioc (a n) x) = Ioc 0 x := by
        ext t
        simp only [mem_iUnion, mem_Ioc]
        constructor
        · rintro ⟨n, hat, htx⟩
          exact ⟨(ha0 n).trans hat, htx⟩
        · rintro ⟨ht0, htx⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (x / t)
          refine ⟨n, ?_, htx⟩
          have h1 : x / t < (n : ℝ) + 2 := lt_trans hn (by linarith)
          have h2 : x / ((n : ℝ) + 2) < t := by
            rw [div_lt_iff₀ (by positivity)] at h1 ⊢
            nlinarith
          exact h2
      rw [← hseq_union,
        setLIntegral_iUnion_of_directed (fun t ↦ ENNReal.ofReal (limitDensity t))
          hmono_set.directed_le]
      have heval : ∀ n : ℕ,
          ∫⁻ t in Ioc (a n) x, ENNReal.ofReal (limitDensity t) =
            ENNReal.ofReal (limitCdf x - limitCdf (a n)) :=
        fun n ↦ lintegral_ofReal_limitDensity_Ioc (ha0 n) (hax n) hx1
      simp_rw [heval]
      have ha_lim : Tendsto a atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall ha0)
        have h_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [a] using (tendsto_const_nhds (x := x)).div_atTop h_atTop
      have hcdf_lim :
          Tendsto (fun n ↦ ENNReal.ofReal (limitCdf x - limitCdf (a n))) atTop
            (𝓝 (ENNReal.ofReal (limitCdf x))) := by
        have hdiff : Tendsto (fun n ↦ limitCdf x - limitCdf (a n)) atTop (𝓝 (limitCdf x - 0)) :=
          tendsto_const_nhds.sub (tendsto_limitCdf_nhdsGT_zero.comp ha_lim)
        rw [sub_zero] at hdiff
        exact (ENNReal.continuous_ofReal.tendsto (limitCdf x)).comp hdiff
      have hmono_seq : Monotone (fun n ↦ ENNReal.ofReal (limitCdf x - limitCdf (a n))) := by
        intro m n hmn
        apply ENNReal.ofReal_le_ofReal
        have : limitCdf (a n) ≤ limitCdf (a m) :=
          monotone_limitCdf (div_le_div_of_nonneg_left hx0.le (by positivity) (by gcongr))
        linarith
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_seq) hcdf_lim
    · push Not at hx1
      have hcompl : (Iic x)ᶜ ⊆ (Ioo (0 : ℝ) 1)ᶜ := by
        intro t ht hmem
        exact ht (hmem.2.le.trans hx1)
      have hnull : limitMeasure (Iic x)ᶜ = 0 := measure_mono_null hcompl limitMeasure_Ioo_compl
      have huniv : limitMeasure (Iic x) + limitMeasure (Iic x)ᶜ = limitMeasure univ :=
        measure_add_measure_compl measurableSet_Iic
      rw [hnull, add_zero, @measure_univ _ _ limitMeasure isProbabilityMeasure_limitMeasure]
        at huniv
      rw [huniv, limitCdf_of_one_le hx1, ENNReal.ofReal_one]

/-- The cumulative distribution function of `limitProbabilityMeasure` agrees everywhere with
`limitCdf`. -/
theorem cdf_limitProbabilityMeasure_apply (x : ℝ) :
    ProbabilityTheory.cdf limitProbabilityMeasure x = limitCdf x := by
  have h1 := ProbabilityTheory.ofReal_cdf (limitProbabilityMeasure : Measure ℝ) x
  have h2 : (limitProbabilityMeasure : Measure ℝ) (Iic x) = ENNReal.ofReal (limitCdf x) :=
    limitMeasure_Iic x
  rw [h2] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (ProbabilityTheory.cdf_nonneg _ x) (limitCdf_nonneg x)).mp h1

/-- Integral representation of the resolvent (Stieltjes) transform of `limitMeasure`. -/
theorem resolventTransform_limitMeasure_apply (z : ℂ) :
    resolventTransform limitMeasure z = ∫ x : ℝ, limitDensity x • ((x : ℂ) - z)⁻¹ := by
  rw [resolventTransform_apply, limitMeasure,
    integral_withDensity_eq_integral_toReal_smul measurable_limitDensity.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp [ENNReal.toReal_ofReal (limitDensity_nonneg x), resolvent, Ring.inverse_eq_inv']

/-! ### Upper-half-plane Stieltjes transform and boundary inversion -/

/-- Explicit limiting Stieltjes transform
$s(z) = \frac{2}{\sqrt{z}(1 - z)\log\frac{\sqrt{z} - 1}{\sqrt{z} + 1}}$ on
$\mathbb{C} \setminus [0, 1]$. -/
noncomputable def limitStieltjesExplicit (z : ℂ) : ℂ :=
  2 / (Complex.sqrt z * (1 - z) * Complex.log ((Complex.sqrt z - 1) / (Complex.sqrt z + 1)))

theorem limitStieltjesExplicit_def (z : ℂ) :
    limitStieltjesExplicit z =
      2 / (Complex.sqrt z * (1 - z) * Complex.log ((Complex.sqrt z - 1) / (Complex.sqrt z + 1))) :=
  rfl

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

/-- Algebraic equivalence between the compact formula `limitStieltjesExplicit z` and the paper's
expanded form $\frac{1}{\sqrt{z}(1+\sqrt{z})} + \frac{1}{\sqrt{z}(1-\sqrt{z})}\left(u(z) +
\frac{1 - u(z)}{\log u(z)}\right)$ with $u(z) = \frac{\sqrt{z} - 1}{\sqrt{z} + 1}$ for
$z \notin \{0, 1\}$. -/
theorem limitStieltjesExplicit_eq {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    limitStieltjesExplicit z =
      1 / (Complex.sqrt z * (1 + Complex.sqrt z)) +
        (1 / (Complex.sqrt z * (1 - Complex.sqrt z))) *
          ((Complex.sqrt z - 1) / (Complex.sqrt z + 1) +
            (1 - (Complex.sqrt z - 1) / (Complex.sqrt z + 1)) /
              Complex.log ((Complex.sqrt z - 1) / (Complex.sqrt z + 1))) := by
  set w : ℂ := Complex.sqrt z
  have hw2 : w ^ 2 = z := complex_sq_sqrt z
  have hw0 : w ≠ 0 := by
    intro h
    apply hz0
    rw [← hw2, h]
    ring
  have hw_sub : 1 - w ≠ 0 := by
    intro h
    apply hz1
    have hw_eq : w = 1 := (eq_of_sub_eq_zero h).symm
    rw [← hw2, hw_eq]
    ring
  have hw_add : 1 + w ≠ 0 := by
    intro h
    apply hz1
    have hw_eq : w = -1 := eq_neg_of_add_eq_zero_right h
    rw [← hw2, hw_eq]
    ring
  have hw_add' : w + 1 ≠ 0 := by simpa [add_comm] using hw_add
  set u : ℂ := (w - 1) / (w + 1)
  have hu0 : u ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (fun h ↦ hw_sub (sub_eq_zero.mpr h.symm))) hw_add'
  have hu1 : u ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hw_add'] at h
    have : (-1 : ℂ) = 1 := by linear_combination h
    norm_num at this
  have hlog : Complex.log u ≠ 0 := by
    intro h
    apply hu1
    have hexp := congrArg Complex.exp h
    rw [Complex.exp_log hu0, Complex.exp_zero] at hexp
    exact hexp
  have h1z : (1 - w) * (1 + w) = 1 - z := by
    calc (1 - w) * (1 + w) = 1 - w ^ 2 := by ring
      _ = 1 - z := by rw [hw2]
  rw [limitStieltjesExplicit_def]
  change 2 / (w * (1 - z) * Complex.log u) =
    1 / (w * (1 + w)) + (1 / (w * (1 - w))) * (u + (1 - u) / Complex.log u)
  rw [← h1z]
  dsimp [u]
  field_simp
  ring

private lemma im_mobius_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    0 < ((w - 1) / (w + 1)).im := by
  have hw_add : w + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero]
  have hnorm : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.mpr hw_add
  have hnum : 0 < (w.re - 1) * -w.im + w.im * (w.re + 1) := by linarith
  have hrew :
      (w.re - 1) * (-w.im / Complex.normSq (w + 1)) +
        w.im * ((w.re + 1) / Complex.normSq (w + 1)) =
      ((w.re - 1) * -w.im + w.im * (w.re + 1)) / Complex.normSq (w + 1) := by
    ring
  rw [hrew]
  exact div_pos hnum hnorm

private lemma sqrt_im_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (Complex.sqrt z).im := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [hz.le, ↓reduceIte, Complex.add_im, Complex.ofReal_im, one_mul, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  refine Real.sqrt_pos.mpr (half_pos (sub_pos.mpr ?_))
  have hre : z.re ≤ |z.re| := le_abs_self z.re
  have habs : |z.re| < ‖z‖ := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    nlinarith
  linarith

/-- Stieltjes boundary inversion along upper-half-plane vertical limits: for every $x \in (0, 1)$,
$-\frac{1}{\pi}\lim_{\varepsilon \to 0^+} \mathrm{Im} s(x + i\varepsilon) = \rho(x)$. -/
theorem tendsto_boundary_im_limitStieltjesExplicit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto
      (fun ε : ℝ ↦ -(1 / Real.pi) * (limitStieltjesExplicit ((x : ℂ) + (ε : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (limitDensity x)) := by
  let z : ℝ → ℂ := fun ε ↦ (x : ℂ) + (ε : ℂ) * Complex.I
  have hz_lim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have hcont : Continuous z := by fun_prop
    simpa [z] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsqrt_cont : ContinuousAt Complex.sqrt (x : ℂ) :=
    Complex.continuousAt_sqrt (Or.inl (by simp [hx.1.le]))
  have hsqrt_x : Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) :=
    Complex.sqrt_of_nonneg (by exact_mod_cast hx.1.le)
  have hw_lim : Tendsto (fun ε ↦ Complex.sqrt (z ε)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt x : ℂ)) := by
    rw [← hsqrt_x]
    exact hsqrt_cont.tendsto.comp hz_lim
  have h1_add_sqrt : 0 < 1 + Real.sqrt x := by
    have := Real.sqrt_pos.mpr hx.1
    linarith
  have h1_sub_sqrt : 0 < 1 - Real.sqrt x := one_sub_sqrt_pos_of_mem_Ioo hx
  let q : ℝ := (1 - Real.sqrt x) / (1 + Real.sqrt x)
  have hq_pos : 0 < q := div_pos h1_sub_sqrt h1_add_sqrt
  let u : ℝ → ℂ := fun ε ↦ (Complex.sqrt (z ε) - 1) / (Complex.sqrt (z ε) + 1)
  have hu0_eq : ((Real.sqrt x : ℂ) - 1) / ((Real.sqrt x : ℂ) + 1) = ((-q : ℝ) : ℂ) := by
    dsimp [q]
    push_cast
    have hden' : Real.sqrt x + 1 ≠ 0 := by linarith
    have hden : (Real.sqrt x : ℂ) + 1 ≠ 0 := by exact_mod_cast hden'
    have hden1' : 1 + Real.sqrt x ≠ 0 := h1_add_sqrt.ne'
    have hden1 : (1 : ℂ) + (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hden1'
    field_simp
    ring
  have hu_lim : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 ((-q : ℝ) : ℂ)) := by
    rw [← hu0_eq]
    have hden' : Real.sqrt x + 1 ≠ 0 := by linarith
    have hden : (Real.sqrt x : ℂ) + 1 ≠ 0 := by exact_mod_cast hden'
    exact (hw_lim.sub tendsto_const_nhds).div (hw_lim.add tendsto_const_nhds) hden
  have hu_im : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ {ζ : ℂ | 0 ≤ ζ.im} := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hzim : 0 < (z ε).im := by simp [z, hε]
    exact (im_mobius_pos_of_im_pos (sqrt_im_pos_of_im_pos hzim)).le
  have hu_within : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝[{ζ : ℂ | 0 ≤ ζ.im}] ((-q : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim hu_im
  have hlog_lim :
      Tendsto (fun ε ↦ Complex.log (u ε)) (𝓝[>] (0 : ℝ))
        (𝓝 ((Real.log q : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
    have hbase := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := ((-q : ℝ) : ℂ)) (by simp [hq_pos]) (by simp)
    have hnorm : ‖((-q : ℝ) : ℂ)‖ = q := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hq_pos]
    simp only [hnorm] at hbase
    exact hbase.comp hu_within
  let D0 : ℂ :=
    (Real.sqrt x : ℂ) * ((1 - x : ℝ) : ℂ) * ((Real.log q : ℂ) + (Real.pi : ℂ) * Complex.I)
  have hD_lim :
      Tendsto (fun ε ↦ Complex.sqrt (z ε) * (1 - z ε) * Complex.log (u ε))
        (𝓝[>] (0 : ℝ)) (𝓝 D0) := by
    have h1z_lim : Tendsto (fun ε ↦ 1 - z ε) (𝓝[>] (0 : ℝ)) (𝓝 ((1 - x : ℝ) : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hz_lim
    exact (hw_lim.mul h1z_lim).mul hlog_lim
  have hD0_ne : D0 ≠ 0 := by
    dsimp [D0]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact_mod_cast (Real.sqrt_pos.mpr hx.1).ne'
    · exact_mod_cast (sub_pos.mpr hx.2).ne'
    · intro h
      have him := congrArg Complex.im h
      simp at him
  have hs_lim : Tendsto (fun ε ↦ limitStieltjesExplicit (z ε)) (𝓝[>] (0 : ℝ)) (𝓝 (2 / D0)) :=
    (tendsto_const_nhds (x := (2 : ℂ))).div hD_lim hD0_ne
  have him_lim :
      Tendsto (fun ε ↦ -(1 / Real.pi) * (limitStieltjesExplicit (z ε)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / Real.pi) * (2 / D0).im)) :=
    tendsto_const_nhds.mul (Complex.continuous_im.continuousAt.tendsto.comp hs_lim)
  have hval : -(1 / Real.pi) * (2 / D0).im = limitDensity x := by
    let c : ℝ := Real.sqrt x * (1 - x)
    have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hD0_eq : D0 = (c : ℂ) * ((Real.log q : ℂ) + (Real.pi : ℂ) * Complex.I) := by
      dsimp [D0, c]
      push_cast
      ring
    rw [hD0_eq, div_mul_eq_div_div, div_eq_mul_inv (2 / (c : ℂ)), Complex.mul_im, Complex.inv_im]
    simp only [Complex.div_ofReal_re, Complex.re_ofNat, Complex.div_ofReal_im, Complex.im_ofNat,
      zero_div, zero_mul, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, zero_add]
    have hnormSq :
        Complex.normSq ((Real.log q : ℂ) + (Real.pi : ℂ) * Complex.I) =
          Real.log q ^ 2 + Real.pi ^ 2 := by
      rw [Complex.normSq_apply]
      simp [sq]
    rw [hnormSq, limitDensity_of_mem_Ioo hx]
    have hden_pos : 0 < Real.log q ^ 2 + Real.pi ^ 2 := log_sq_add_pi_sq_pos q
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp [c, q]
    field_simp
  rwa [hval] at him_lim

/-! ### Endpoint asymptotics at 0 and 1 -/

/-- Left endpoint asymptotic $\lim_{x \to 0^+} \sqrt{x}\,\rho(x) = \frac{2}{\pi^2}$. -/
theorem tendsto_limitDensity_mul_sqrt_nhdsGT_zero :
    Tendsto (fun x ↦ Real.sqrt x * limitDensity x) (𝓝[>] 0) (𝓝 (2 / Real.pi ^ 2)) := by
  have heq :
      (fun x ↦ Real.sqrt x * limitDensity x) =ᶠ[𝓝[>] 0]
        (fun x ↦ 2 / ((1 - x) *
          ((Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x))) ^ 2 + Real.pi ^ 2))) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    have hsqrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
    rw [limitDensity_of_mem_Ioo hx]
    field_simp
  rw [tendsto_congr' heq]
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun x ↦ 1 - Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt
  have hden1 : Tendsto (fun x ↦ 1 + Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
  have hrat :
      Tendsto (fun x ↦ (1 - Real.sqrt x) / (1 + Real.sqrt x)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hnum.div hden1 one_ne_zero
    rwa [div_one] at h
  have hlog :
      Tendsto (fun x ↦ Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    rwa [Real.log_one] at h
  have hden :
      Tendsto (fun x ↦ (1 - x) *
        ((Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x))) ^ 2 + Real.pi ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2)) := by
    have h1x : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    simpa using h1x.mul ((hlog.pow 2).add tendsto_const_nhds)
  have hpi2 : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
  exact tendsto_const_nhds.div hden hpi2

/-- Left endpoint cumulative distribution asymptotic $\lim_{x \to 0^+} \frac{F(x)}{\sqrt{x}} =
\frac{4}{\pi^2}$. -/
theorem tendsto_limitCdf_div_sqrt_nhdsGT_zero :
    Tendsto (fun x ↦ limitCdf x / Real.sqrt x) (𝓝[>] 0) (𝓝 (4 / Real.pi ^ 2)) := by
  let g : ℝ → ℝ :=
    fun s ↦ (2 / Real.pi) * Real.arctan ((1 / Real.pi) * Real.log ((1 + s) / (1 - s)))
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : HasDerivAt g (4 / Real.pi ^ 2) 0 := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hrat : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s)) 2 0 := by
      have h := hnum.div hden (by norm_num)
      norm_num at h
      exact h
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) 2 0 := by
      simpa using hrat.log (by norm_num)
    have harg : HasDerivAt (fun s : ℝ ↦ (1 / Real.pi) * Real.log ((1 + s) / (1 - s)))
        ((1 / Real.pi) * 2) 0 := hlog.const_mul (1 / Real.pi)
    have harctan : HasDerivAt g ((2 / Real.pi) * (1 / (1 + 0 ^ 2) * ((1 / Real.pi) * 2))) 0 := by
      simpa [g] using harg.arctan.const_mul (2 / Real.pi)
    refine harctan.congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  have hslope : Tendsto (fun s : ℝ ↦ g s / s) (𝓝[≠] 0) (𝓝 (4 / Real.pi ^ 2)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
    simpa [hg0, div_eq_inv_mul] using hs
  have hsqrt_tendsto : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact (Real.sqrt_pos.mpr hx).ne'
  have hcomp := hslope.comp hsqrt_tendsto
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  simp only [Function.comp_apply, g, limitCdf_of_mem_Ioo hx]

/-- Right endpoint asymptotic $\lim_{x \to 1^-} (1 - F(x)) \log\frac{1 + \sqrt{x}}{1 - \sqrt{x}}
= 2$. -/
theorem tendsto_one_sub_limitCdf_mul_log_nhdsLT_one :
    Tendsto
      (fun x ↦ (1 - limitCdf x) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
      (𝓝[<] 1) (𝓝 2) := by
  have heq :
      (fun x ↦ (1 - limitCdf x) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) =ᶠ[𝓝[<] 1]
        (fun x ↦
          2 * (Real.arctan (((1 / Real.pi) *
            Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))⁻¹) /
            (((1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))⁻¹))) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have h1_sub : 0 < 1 - Real.sqrt x := one_sub_sqrt_pos_of_mem_Ioo hx
    have h1_add : 0 < 1 + Real.sqrt x := by linarith
    have hgt1 : 1 < (1 + Real.sqrt x) / (1 - Real.sqrt x) := by
      rw [one_lt_div h1_sub]
      linarith
    have hL_pos : 0 < Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)) := Real.log_pos hgt1
    have hu_pos : 0 < (1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)) :=
      mul_pos (one_div_pos.mpr Real.pi_pos) hL_pos
    rw [limitCdf_of_mem_Ioo hx, Real.arctan_inv_of_pos hu_pos]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hu_ne : (1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)) ≠ 0 :=
      hu_pos.ne'
    field_simp
  rw [tendsto_congr' heq]
  have hpi_inv : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
  have hu_atTop :
      Tendsto (fun x ↦ (1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
        (𝓝[<] (1 : ℝ)) atTop :=
    Tendsto.const_mul_atTop hpi_inv tendsto_log_one_add_div_one_sub_nhdsLT_one
  have ht_nhds :
      Tendsto (fun x ↦ ((1 / Real.pi) * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))⁻¹)
        (𝓝[<] (1 : ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp hu_atTop) ?_
    filter_upwards [hu_atTop.eventually (eventually_gt_atTop 0)] with x hx
    exact inv_ne_zero hx.ne'
  have harctan_slope : Tendsto (fun t : ℝ ↦ Real.arctan t / t) (𝓝[≠] 0) (𝓝 1) := by
    have h0 : HasDerivAt Real.arctan 1 0 := by simpa using Real.hasDerivAt_arctan 0
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp h0
    simpa [div_eq_inv_mul] using hs
  simpa using tendsto_const_nhds.mul (harctan_slope.comp ht_nhds)

end Papers.arxiv_2602_20192
