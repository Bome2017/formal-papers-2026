module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Structure and
   Zero Asymptotics of Differential Operators Associated with Ξ_n and Λ_n", arXiv:2604.13117
   (v1), https://arxiv.org/abs/2604.13117v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Limiting Zero Density, Cumulative Distribution Function, Quantile Function, and Measure

This module formalizes the explicit limiting probability distribution $\mu$ on $(0, 1)$, its
Lebesgue density $\rho(x)$, cumulative distribution function $F(x)$, and quantile function
$F^{-1}(t) = \tanh^2(\frac{\pi}{2}\tan(\frac{\pi t}{2}))$ appearing in Section 9
(`\label{cor:transport-density-cdf}` and `\label{cor:transport-quantiles}`) of Luc Ramsès
Talla Waffo's preprint *Structure and Zero Asymptotics of Differential Operators Associated with
$\Xi_n$ and $\Lambda_n$* (`arXiv:2604.13117v1`).

## Main declarations

* `limitDensity`, `limitDensity_def`, `limitDensity_of_mem_Ioo`, `limitDensity_of_notMem_Ioo`,
  `limitDensity_pos_of_mem_Ioo`, `limitDensity_nonneg`, `continuousOn_limitDensity_Ioo`,
  `measurable_limitDensity`: limiting zero density $\rho(x)$ supported on $(0, 1)$.
* `limitCdf`, `limitCdf_def`, `limitCdf_of_nonpos`, `limitCdf_of_one_le`, `limitCdf_of_mem_Ioo`,
  `hasDerivAt_limitCdf`, `tendsto_limitCdf_nhdsGT_zero`, `tendsto_limitCdf_nhdsLT_one`,
  `continuous_limitCdf`, `strictMonoOn_limitCdf_Ioo`, `limitCdf_mem_Ioo`: limiting cumulative
  distribution function $F(x)$.
* `limitQuantile`, `limitQuantile_def`, `limitQuantile_mem_Ioo`, `limitCdf_limitQuantile`,
  `limitQuantile_limitCdf`, `continuousOn_limitQuantile_Ioo`: explicit quantile function
  $F^{-1}(t)$ on $(0, 1)$.
* `limitMeasure`, `instIsProbabilityMeasureLimitMeasure`, `cdf_limitMeasure`,
  `cdf_limitMeasure_apply`, `continuous_cdf_limitMeasure`, `limitMeasure_Ioo_zero_one`,
  `limitMeasure_compl_Ioo_zero_one`, `limitMeasure_eq_withDensity`,
  `instNullSingletonClassLimitMeasure`, `absolutelyContinuous_limitMeasure_volume`,
  `hasPDF_limitMeasure`, `pdf_limitMeasure_ae`, `quantile_limitMeasure`: limiting probability
  measure $\mu$, its absolute continuity with respect to Lebesgue measure, its density, and its
  quantile function.

## Source correspondence

* Section 9, Corollary `\label{cor:transport-density-cdf}` (`article4.tex`, lines 2254–2289):
  `limitDensity`, `limitCdf`, `limitMeasure`, `cdf_limitMeasure`, `limitMeasure_eq_withDensity`,
  `absolutelyContinuous_limitMeasure_volume`, `hasPDF_limitMeasure`, `pdf_limitMeasure_ae`.
* Section 9, Corollary `\label{cor:transport-quantiles}` (`article4.tex`, lines 2291–2351):
  `limitQuantile`, `limitCdf_limitQuantile`, `limitQuantile_limitCdf`, `quantile_limitMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2604_13117

section LimitDistribution

/-- Limiting zero density $\rho(x)$ on $\mathbb{R}$, supported on $(0, 1)$
(`article4.tex`, lines 2258–2264):
$$
\rho(x) =
  \frac{2}{\sqrt{x}(1 - x)\left(\log^2\!\left(\frac{1-\sqrt{x}}{1+\sqrt{x}}\right)+\pi^2\right)}
\quad (0 < x < 1), \qquad \rho(x) = 0 \quad (x \notin (0, 1)).
$$ -/
noncomputable def limitDensity (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    2 / (Real.sqrt x * (1 - x) *
      (Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) ^ 2 + π ^ 2))
  else 0

theorem limitDensity_def (x : ℝ) :
    limitDensity x =
      if 0 < x ∧ x < 1 then
        2 / (Real.sqrt x * (1 - x) *
          (Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) ^ 2 + π ^ 2))
      else 0 := rfl

theorem limitDensity_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    limitDensity x =
      2 / (Real.sqrt x * (1 - x) *
        (Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) ^ 2 + π ^ 2)) := by
  simp [limitDensity, hx.1, hx.2]

theorem limitDensity_of_notMem_Ioo {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    limitDensity x = 0 := by
  simp [limitDensity, mem_Ioo.not.mp hx]

theorem limitDensity_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < limitDensity x := by
  rw [limitDensity_of_mem_Ioo hx]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hden : 0 < Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) ^ 2 + π ^ 2 := by
    positivity [Real.pi_pos]
  positivity

theorem limitDensity_nonneg (x : ℝ) : 0 ≤ limitDensity x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · exact (limitDensity_pos_of_mem_Ioo hx).le
  · simp [limitDensity_of_notMem_Ioo hx]

theorem continuousOn_limitDensity_Ioo : ContinuousOn limitDensity (Ioo (0 : ℝ) 1) := by
  have hquot : ContinuousOn (fun y : ℝ ↦ (1 - Real.sqrt y) / (1 + Real.sqrt y)) (Ioo (0 : ℝ) 1) :=
    (continuousOn_const.sub Real.continuous_sqrt.continuousOn).div
      (continuousOn_const.add Real.continuous_sqrt.continuousOn)
      fun y hy ↦ (add_pos zero_lt_one (Real.sqrt_pos.mpr hy.1)).ne'
  have hlog : ContinuousOn
      (fun y : ℝ ↦ Real.log ((1 - Real.sqrt y) / (1 + Real.sqrt y)) ^ 2 + π ^ 2)
      (Ioo (0 : ℝ) 1) := by
    refine ((Real.continuousOn_log.comp hquot fun y hy ↦ ?_).pow 2).add continuousOn_const
    have hs1 : Real.sqrt y < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hy.1.le hy.2
    exact (div_pos (sub_pos.mpr hs1) (add_pos zero_lt_one (Real.sqrt_pos.mpr hy.1))).ne'
  have hcont : ContinuousOn
      (fun x : ℝ ↦ 2 / (Real.sqrt x * (1 - x) *
        (Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) ^ 2 + π ^ 2)))
      (Ioo (0 : ℝ) 1) := by
    refine continuousOn_const.div
      ((Real.continuous_sqrt.continuousOn.mul (continuousOn_const.sub continuousOn_id)).mul hlog)
      fun x hx ↦ ?_
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hden : 0 < Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) ^ 2 + π ^ 2 := by
      positivity [Real.pi_pos]
    positivity
  exact hcont.congr fun _ hx ↦ limitDensity_of_mem_Ioo hx

@[fun_prop]
theorem measurable_limitDensity : Measurable limitDensity := by
  change Measurable (fun x : ℝ ↦ if x ∈ Ioo (0 : ℝ) 1 then
    2 / (Real.sqrt x * (1 - x) *
      (Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) ^ 2 + π ^ 2)) else 0)
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  fun_prop

/-- Limiting cumulative distribution function $F(x)$ (`article4.tex`, lines 2268–2277):
$$
F(x) = \begin{cases}
0, & x \le 0,\\
\frac{2}{\pi}\arctan\!\left(\frac{1}{\pi}\log\!\left(\frac{1+\sqrt{x}}{1-\sqrt{x}}\right)\right),
& 0 < x < 1,\\
1, & x \ge 1.
\end{cases}
$$ -/
noncomputable def limitCdf (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else (2 / π) * Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))

theorem limitCdf_def (x : ℝ) :
    limitCdf x =
      if x ≤ 0 then 0
      else if 1 ≤ x then 1
      else (2 / π) * Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) :=
  rfl

theorem limitCdf_of_nonpos {x : ℝ} (hx : x ≤ 0) : limitCdf x = 0 := by
  simp [limitCdf, hx]

theorem limitCdf_of_one_le {x : ℝ} (hx : 1 ≤ x) : limitCdf x = 1 := by
  simp [limitCdf, hx, not_le.mpr (zero_lt_one.trans_le hx)]

theorem limitCdf_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    limitCdf x =
      (2 / π) * Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) := by
  simp [limitCdf, not_le.mpr hx.1, not_le.mpr hx.2]

/-- Limiting quantile function
$F^{-1}(t) = \tanh^2\!\left(\frac{\pi}{2}\tan\!\left(\frac{\pi t}{2}\right)\right)$
for $0 < t < 1$ (`article4.tex`, line 2347). -/
noncomputable def limitQuantile (t : ℝ) : ℝ :=
  Real.tanh (π / 2 * Real.tan (π * t / 2)) ^ 2

theorem limitQuantile_def (t : ℝ) :
    limitQuantile t = Real.tanh (π / 2 * Real.tan (π * t / 2)) ^ 2 := rfl

theorem limitQuantile_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    limitQuantile t ∈ Ioo (0 : ℝ) 1 := by
  have harg : π * t / 2 ∈ Ioo (0 : ℝ) (π / 2) := by
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have htan : 0 < Real.tan (π * t / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two harg.1 harg.2
  have hth_pos : 0 < Real.tanh (π / 2 * Real.tan (π * t / 2)) := by
    rw [← Real.tanh_zero]
    exact Real.tanh_lt_tanh_iff.mpr (mul_pos (half_pos Real.pi_pos) htan)
  have hth_lt : Real.tanh (π / 2 * Real.tan (π * t / 2)) < 1 := Real.tanh_lt_one _
  rw [limitQuantile_def]
  exact ⟨sq_pos_of_pos hth_pos, by nlinarith⟩

theorem limitCdf_limitQuantile {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    limitCdf (limitQuantile t) = t := by
  have hmem := limitQuantile_mem_Ioo ht
  rw [limitCdf_of_mem_Ioo hmem, limitQuantile_def]
  have harg : π * t / 2 ∈ Ioo (0 : ℝ) (π / 2) := by
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have htan : 0 < Real.tan (π * t / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two harg.1 harg.2
  have hth_nn : 0 ≤ Real.tanh (π / 2 * Real.tan (π * t / 2)) :=
    Real.tanh_nonneg (by positivity [Real.pi_pos])
  have hth_lt : Real.tanh (π / 2 * Real.tan (π * t / 2)) < 1 := Real.tanh_lt_one _
  rw [Real.sqrt_sq hth_nn]
  set y : ℝ := Real.tanh (π / 2 * Real.tan (π * t / 2))
  have hy_mem : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hth_lt⟩
  have hlog : Real.log ((1 + y) / (1 - y)) = 2 * Real.artanh y := by
    rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hy_mem)]
    ring
  have hartanh : Real.artanh y = π / 2 * Real.tan (π * t / 2) := Real.artanh_tanh _
  rw [hlog, hartanh]
  have hmul : π⁻¹ * (2 * (π / 2 * Real.tan (π * t / 2))) = Real.tan (π * t / 2) := by
    field_simp [Real.pi_ne_zero]
  rw [hmul, Real.arctan_tan (by linarith [Real.pi_pos, harg.1]) harg.2]
  field_simp [Real.pi_ne_zero]

theorem limitQuantile_limitCdf {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    limitQuantile (limitCdf x) = x := by
  rw [limitCdf_of_mem_Ioo hx, limitQuantile_def]
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hs_lt : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
  have hquot_gt : 1 < (1 + Real.sqrt x) / (1 - Real.sqrt x) := by
    rw [one_lt_div (sub_pos.mpr hs_lt)]; linarith
  have hlog_pos : 0 < Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)) :=
    Real.log_pos hquot_gt
  have harg :
      π * ((2 / π) * Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))) / 2 =
        Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) := by
    field_simp [Real.pi_ne_zero]
  rw [harg, Real.tan_arctan]
  have hmul : π / 2 * (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) =
      Real.artanh (Real.sqrt x) := by
    rw [Real.artanh_eq_half_log ⟨by linarith, hs_lt.le⟩]
    field_simp [Real.pi_ne_zero]
  rw [hmul, Real.tanh_artanh ⟨by linarith, hs_lt⟩, Real.sq_sqrt hx.1.le]

theorem strictMonoOn_limitCdf_Ioo : StrictMonoOn limitCdf (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [limitCdf_of_mem_Ioo hx, limitCdf_of_mem_Ioo hy]
  have hsx : Real.sqrt x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [Real.sqrt_nonneg x], by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
  have hsy : Real.sqrt y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [Real.sqrt_nonneg y], by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hy.1.le hy.2⟩
  have hquot := Real.strictMonoOn_one_add_div_one_sub hsx hsy (Real.sqrt_lt_sqrt hx.1.le hxy)
  have hlog := Real.log_lt_log (div_pos (by linarith [hsx.1]) (by linarith [hsx.2])) hquot
  have hatan := Real.arctan_lt_arctan_iff.mpr
    (mul_lt_mul_of_pos_left hlog (inv_pos.mpr Real.pi_pos))
  exact mul_lt_mul_of_pos_left hatan (by positivity [Real.pi_pos])

theorem limitCdf_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    limitCdf x ∈ Ioo (0 : ℝ) 1 := by
  rw [limitCdf_of_mem_Ioo hx]
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hs_lt : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
  have hlog_pos : 0 < Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)) := by
    refine Real.log_pos ?_
    rw [one_lt_div (sub_pos.mpr hs_lt)]; linarith
  have hatan_pos :
      0 < Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) :=
    Real.arctan_pos.mpr (mul_pos (inv_pos.mpr Real.pi_pos) hlog_pos)
  have hatan_lt :
      Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) < π / 2 :=
    Real.arctan_lt_pi_div_two _
  refine ⟨mul_pos (by positivity [Real.pi_pos]) hatan_pos, ?_⟩
  calc (2 / π) * Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
      < (2 / π) * (π / 2) := mul_lt_mul_of_pos_left hatan_lt (by positivity [Real.pi_pos])
    _ = 1 := by field_simp [Real.pi_ne_zero]

theorem hasDerivAt_limitCdf {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt limitCdf (limitDensity x) x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hs_lt : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
  have hs_ne : Real.sqrt x ≠ 0 := hs_pos.ne'
  have h1ms : 1 - Real.sqrt x ≠ 0 := (sub_pos.mpr hs_lt).ne'
  have h1ps : 1 + Real.sqrt x ≠ 0 := (add_pos zero_lt_one hs_pos).ne'
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hds : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hx.1.ne'
  have hnum : HasDerivAt (fun y : ℝ ↦ 1 + Real.sqrt y) (1 / (2 * Real.sqrt x)) x := by
    simpa using hds.const_add (1 : ℝ)
  have hden : HasDerivAt (fun y : ℝ ↦ 1 - Real.sqrt y) (-(1 / (2 * Real.sqrt x))) x := by
    simpa using hds.const_sub (1 : ℝ)
  have hquot_ne : (1 + Real.sqrt x) / (1 - Real.sqrt x) ≠ 0 := div_ne_zero h1ps h1ms
  have hquot : HasDerivAt (fun y : ℝ ↦ (1 + Real.sqrt y) / (1 - Real.sqrt y))
      (1 / (Real.sqrt x * (1 - Real.sqrt x) ^ 2)) x := by
    convert hnum.div hden h1ms using 1
    field_simp [hs_ne, h1ms]; ring
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log ((1 + Real.sqrt y) / (1 - Real.sqrt y)))
      (1 / (Real.sqrt x * (1 - x))) x := by
    convert (hquot.log hquot_ne) using 1
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.1.le
    field_simp [hs_ne, h1ms, h1ps, h1x]
    nlinarith
  have hatan : HasDerivAt
      (fun y : ℝ ↦
        (2 / π) * Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt y) / (1 - Real.sqrt y))))
      ((2 / π) * ((1 / (1 + (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) ^ 2)) *
        (π⁻¹ * (1 / (Real.sqrt x * (1 - x)))))) x :=
    ((Real.hasDerivAt_arctan _).comp x (hlog.const_mul π⁻¹)).const_mul (2 / π)
  have hev : limitCdf =ᶠ[𝓝 x]
      fun y : ℝ ↦
        (2 / π) * Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt y) / (1 - Real.sqrt y))) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact limitCdf_of_mem_Ioo hy
  refine (hatan.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [limitDensity_of_mem_Ioo hx]
  have hlog_inv : Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) =
      -Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)) := by
    rw [← inv_div, Real.log_inv]
  rw [hlog_inv, neg_sq]
  have hden2 : Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)) ^ 2 + π ^ 2 ≠ 0 := by
    positivity [Real.pi_pos]
  have hden1 : 1 + (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) ^ 2 ≠ 0 := by
    positivity
  field_simp [Real.pi_ne_zero, hs_ne, h1x, hden1, hden2]
  ring

theorem tendsto_limitCdf_nhdsGT_zero : Tendsto limitCdf (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
  have hquot : Tendsto (fun x : ℝ ↦ (1 + Real.sqrt x) / (1 - Real.sqrt x)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.sqrt x) (𝓝[>] 0) (𝓝 1) := by
      simpa using hsqrt.const_add (1 : ℝ)
    have h2 : Tendsto (fun x : ℝ ↦ 1 - Real.sqrt x) (𝓝[>] 0) (𝓝 1) := by
      simpa using hsqrt.const_sub (1 : ℝ)
    have hdiv := h1.div h2 one_ne_zero
    rwa [div_one] at hdiv
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
    rw [Real.log_one] at hc
    exact hc
  have hatan : Tendsto
      (fun x : ℝ ↦
        (2 / π) * Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hlog.const_mul π⁻¹
    simpa using ((Real.continuous_arctan.tendsto 0).comp hmul).const_mul (2 / π)
  refine hatan.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact (limitCdf_of_mem_Ioo hx).symm

theorem tendsto_limitCdf_nhdsLT_one : Tendsto limitCdf (𝓝[<] 1) (𝓝 1) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds |>.trans (by simp)
  have hnum : Tendsto (fun x : ℝ ↦ 1 + Real.sqrt x) (𝓝[<] 1) (𝓝 2) := by
    simpa [one_add_one_eq_two] using hsqrt.const_add (1 : ℝ)
  have hden : Tendsto (fun x : ℝ ↦ 1 - Real.sqrt x) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hsqrt.const_sub (1 : ℝ), ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [mem_Ioi, sub_pos, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hx.1.le hx.2
  have hquot : Tendsto (fun x : ℝ ↦ (1 + Real.sqrt x) / (1 - Real.sqrt x)) (𝓝[<] 1) atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_two hnum (tendsto_inv_nhdsGT_zero.comp hden)
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
      (𝓝[<] 1) atTop :=
    Real.tendsto_log_atTop.comp hquot
  have hatan : Tendsto
      (fun x : ℝ ↦
        (2 / π) * Real.arctan (π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))))
      (𝓝[<] 1) (𝓝 1) := by
    have hmul : Tendsto (fun x : ℝ ↦ π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
        (𝓝[<] 1) atTop :=
      Filter.Tendsto.const_mul_atTop (inv_pos.mpr Real.pi_pos) hlog
    have ha :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul).const_mul (2 / π)
    have hlim : (2 / π) * (π / 2) = 1 := by field_simp [Real.pi_ne_zero]
    rwa [hlim] at ha
  refine hatan.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  exact (limitCdf_of_mem_Ioo hx).symm

theorem continuous_limitCdf : Continuous limitCdf := by
  rw [continuous_iff_continuousAt]
  intro x
  have hcompl : ({x} : Set ℝ)ᶜ = Iio x ∪ Ioi x := by
    ext y; exact ne_iff_lt_or_gt
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx0] with y hy
    exact (limitCdf_of_nonpos hy.le).symm
  · rw [continuousAt_iff_punctured_nhds, hcompl, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, by simpa [limitCdf_of_nonpos le_rfl] using tendsto_limitCdf_nhdsGT_zero⟩
    rw [limitCdf_of_nonpos le_rfl]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (limitCdf_of_nonpos (le_of_lt hy)).symm
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact (hasDerivAt_limitCdf ⟨hx0, hx1⟩).continuousAt
    · rw [continuousAt_iff_punctured_nhds, hcompl, nhdsWithin_union, tendsto_sup]
      refine ⟨by simpa [limitCdf_of_one_le le_rfl] using tendsto_limitCdf_nhdsLT_one, ?_⟩
      rw [limitCdf_of_one_le le_rfl]
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (limitCdf_of_one_le (le_of_lt hy)).symm
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact (limitCdf_of_one_le hy.le).symm

theorem continuousOn_limitQuantile_Ioo : ContinuousOn limitQuantile (Ioo (0 : ℝ) 1) := by
  intro t ht
  have harg : π * t / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have harg_cont : Continuous (fun s : ℝ ↦ π * s / 2) :=
    (continuous_const.mul continuous_id).div_const 2
  have hd_tan : ContinuousAt (fun s : ℝ ↦ Real.tan (π * s / 2)) t :=
    ContinuousAt.comp (g := Real.tan) (f := fun s : ℝ ↦ π * s / 2)
      (Real.hasDerivAt_tan_of_mem_Ioo harg).continuousAt harg_cont.continuousAt
  exact (((Real.continuous_tanh.continuousAt.comp
    (continuousAt_const.mul hd_tan)).pow 2)).continuousWithinAt

/-- The limiting zero distribution $\mu$, realized as the pushforward of the standard Cauchy
law under $t \mapsto \tanh^2(\pi |t| / 2)$. -/
noncomputable def limitMeasure : Measure ℝ :=
  (ProbabilityTheory.cauchyMeasure 0 1).map (fun t : ℝ ↦ Real.tanh (π * |t| / 2) ^ 2)

instance instIsProbabilityMeasureLimitMeasure : IsProbabilityMeasure limitMeasure := by
  rw [limitMeasure]
  infer_instance

/-- **Corollary `\label{cor:transport-density-cdf}` (distribution function formula)**:
the CDF of $\mu$ equals `limitCdf` everywhere on $\mathbb{R}$. -/
theorem cdf_limitMeasure : ProbabilityTheory.cdf limitMeasure = limitCdf := by
  ext x
  rw [limitMeasure, Measure.cdf_map _ _ (by fun_prop)]
  by_cases hx0 : x ≤ 0
  · rw [limitCdf_of_nonpos hx0]
    have hpre : (fun t : ℝ ↦ Real.tanh (π * |t| / 2) ^ 2) ⁻¹' Iic x =
        if x = 0 then ({0} : Set ℝ) else ∅ := by
      split_ifs with hx_eq
      · subst hx_eq
        ext t
        simp only [mem_preimage, mem_Iic, mem_singleton_iff]
        constructor
        · intro hle
          have h0 : Real.tanh (π * |t| / 2) = 0 :=
            sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
          have habs0 : π * |t| / 2 = 0 := by
            by_contra ht0
            have hpos : 0 < π * |t| / 2 := by positivity [Real.pi_pos, abs_pos.mpr ht0]
            have hgt := Real.tanh_lt_tanh_iff.mpr hpos
            rw [Real.tanh_zero, h0] at hgt
            exact lt_irrefl 0 hgt
          have : |t| = 0 := by
            have : π * |t| = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left Real.pi_ne_zero
          exact abs_eq_zero.mp this
        · rintro rfl; simp
      · ext t
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (lt_of_le_of_ne hx0 hx_eq) (sq_nonneg _)
    rw [hpre]
    split_ifs
    · have hcont : Continuous (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) := by
        have hfun : (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1) : ℝ → ℝ) =
            fun y ↦ 1 / 2 + Real.arctan ((y - 0) / (1 : ℝ≥0)) / π := by
          ext y
          exact TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero y
        rw [hfun]
        fun_prop
      have h0 := (Measure.continuousAt_cdf_iff (ProbabilityTheory.cauchyMeasure 0 1) 0).mp
        hcont.continuousAt
      simp [measureReal_def, h0]
    · simp
  · push Not at hx0
    by_cases hx1 : 1 ≤ x
    · rw [limitCdf_of_one_le hx1]
      have hpre : (fun t : ℝ ↦ Real.tanh (π * |t| / 2) ^ 2) ⁻¹' Iic x = univ := by
        ext t
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        have hlt1 : Real.tanh (π * |t| / 2) < 1 := Real.tanh_lt_one _
        have hnn : 0 ≤ Real.tanh (π * |t| / 2) := Real.tanh_nonneg (by positivity [Real.pi_pos])
        nlinarith
      rw [hpre, probReal_univ]
    · push Not at hx1
      rw [limitCdf_of_mem_Ioo ⟨hx0, hx1⟩]
      set T : ℝ := π⁻¹ * Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))
      have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hs_lt : Real.sqrt x < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx0.le hx1
      have hT_tanh : Real.tanh (π * T / 2) = Real.sqrt x := by
        have harg : π * T / 2 = Real.artanh (Real.sqrt x) := by
          dsimp [T]
          rw [Real.artanh_eq_half_log ⟨by linarith, hs_lt.le⟩]
          field_simp [Real.pi_ne_zero]
        rw [harg, Real.tanh_artanh ⟨by linarith, hs_lt⟩]
      have hpre : (fun t : ℝ ↦ Real.tanh (π * |t| / 2) ^ 2) ⁻¹' Iic x = Icc (-T) T := by
        ext t
        simp only [mem_preimage, mem_Iic, mem_Icc]
        have hnn : 0 ≤ Real.tanh (π * |t| / 2) := Real.tanh_nonneg (by positivity [Real.pi_pos])
        rw [← Real.sq_sqrt hx0.le, sq_le_sq₀ hnn hs_pos.le, ← hT_tanh,
          Real.tanh_strictMono.le_iff_le]
        constructor
        · intro hle
          have habs : |t| ≤ T := by
            have : π * |t| ≤ π * T := by linarith
            exact (mul_le_mul_iff_right₀ Real.pi_pos).mp this
          exact abs_le.mp habs
        · intro hcc
          have habs : |t| ≤ T := abs_le.mpr hcc
          have : π * |t| ≤ π * T := mul_le_mul_of_nonneg_left habs Real.pi_pos.le
          linarith
      have hT_nonneg : 0 ≤ T := by
        dsimp [T]
        refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.log_nonneg ?_)
        rw [one_le_div (sub_pos.mpr hs_lt)]; linarith
      have hcont : Continuous (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) := by
        have hfun : (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1) : ℝ → ℝ) =
            fun y ↦ 1 / 2 + Real.arctan ((y - 0) / (1 : ℝ≥0)) / π := by
          ext y
          exact TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero y
        rw [hfun]
        fun_prop
      have hnull_negT : ProbabilityTheory.cauchyMeasure 0 1 {-T} = 0 :=
        (Measure.continuousAt_cdf_iff (ProbabilityTheory.cauchyMeasure 0 1) (-T)).mp
          hcont.continuousAt
      rw [hpre, measureReal_congr (Ioc_ae_eq_Icc' hnull_negT).symm,
        Measure.measureReal_Ioc_eq_cdf_sub (ProbabilityTheory.cauchyMeasure 0 1)
          (by linarith : -T ≤ T),
        TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero T,
        TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero (-T)]
      simp only [sub_zero, NNReal.coe_one, div_one, Real.arctan_neg]
      dsimp [T]
      ring

theorem cdf_limitMeasure_apply (x : ℝ) : ProbabilityTheory.cdf limitMeasure x = limitCdf x := by
  rw [cdf_limitMeasure]

theorem continuous_cdf_limitMeasure : Continuous (ProbabilityTheory.cdf limitMeasure) := by
  rw [cdf_limitMeasure]; exact continuous_limitCdf

theorem limitMeasure_Ioo_zero_one : limitMeasure (Ioo (0 : ℝ) 1) = 1 := by
  have h0 : ProbabilityTheory.cdf limitMeasure 0 = 0 := by
    rw [cdf_limitMeasure_apply, limitCdf_of_nonpos le_rfl]
  have h1 : ProbabilityTheory.cdf limitMeasure 1 = 1 := by
    rw [cdf_limitMeasure_apply, limitCdf_of_one_le le_rfl]
  have hnull1 : limitMeasure {1} = 0 :=
    (Measure.continuousAt_cdf_iff limitMeasure 1).mp (continuous_cdf_limitMeasure.continuousAt)
  have hreal : limitMeasure.real (Ioo 0 1) = 1 := by
    rw [measureReal_congr (Ioo_ae_eq_Ioc' hnull1),
      Measure.measureReal_Ioc_eq_cdf_sub limitMeasure zero_le_one, h0, h1, sub_zero]
  exact (ENNReal.toReal_eq_one_iff _).mp hreal

theorem limitMeasure_compl_Ioo_zero_one : limitMeasure (Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [measure_compl measurableSet_Ioo (measure_ne_top limitMeasure _), limitMeasure_Ioo_zero_one,
    measure_univ, tsub_self]

/-- **Corollary `\label{cor:transport-density-cdf}` (density formula)**:
$\mu$ equals Lebesgue measure weighted by `limitDensity`. -/
theorem limitMeasure_eq_withDensity :
    limitMeasure = volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (limitDensity x)) := by
  set ν : Measure ℝ := volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (limitDensity x))
  have hIoc_inner : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 →
      ν (Ioc a b) = ENNReal.ofReal (limitCdf b - limitCdf a) := by
    intro a b ha hab hb
    have hsub_uIcc : uIcc a b ⊆ Ioo (0 : ℝ) 1 := by
      rw [uIcc_of_le hab]
      exact fun x hx ↦ ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
    have hint_int : IntegrableOn limitDensity (Ioc a b) :=
      ((continuousOn_limitDensity_Ioo.mono hsub_uIcc).intervalIntegrable).1
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_int (ae_of_all _ fun x ↦ limitDensity_nonneg x),
      ← intervalIntegral.integral_of_le hab]
    have hint : ∫ x in a..b, limitDensity x = limitCdf b - limitCdf a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hasDerivAt_limitCdf (hsub_uIcc hx))
        ((continuousOn_limitDensity_Ioo.mono hsub_uIcc).intervalIntegrable)
    rw [hint]
  have hIoc_zero : ∀ {b : ℝ}, 0 < b → b < 1 → ν (Ioc 0 b) = ENNReal.ofReal (limitCdf b) := by
    intro b hb0 hb1
    have h1 : Tendsto (fun n : ℕ ↦ ν (Ioc (b / ((n : ℝ) + 2)) b)) atTop (𝓝 (ν (Ioc 0 b))) := by
      have h_eq : Ioc (0 : ℝ) b = ⋃ n : ℕ, Ioc (b / ((n : ℝ) + 2)) b := by
        ext x
        simp only [mem_Ioc, mem_iUnion]
        refine ⟨fun ⟨hx0, hxb⟩ ↦ ?_, fun ⟨n, hxn, hxb⟩ ↦ ⟨lt_of_le_of_lt (by positivity) hxn, hxb⟩⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (b / x)
        refine ⟨n, ?_, hxb⟩
        rw [div_lt_iff₀ (by positivity)]
        have h1 : b < (n : ℝ) * x := (div_lt_iff₀ hx0).mp hn
        nlinarith
      rw [h_eq]
      refine tendsto_measure_iUnion_atTop fun n m hnm ↦ Ioc_subset_Ioc_left ?_
      exact div_le_div_of_nonneg_left hb0.le (by positivity) (by gcongr)
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (limitCdf b - limitCdf (b / ((n : ℝ) + 2))))
        atTop (𝓝 (ENNReal.ofReal (limitCdf b))) := by
      have hdiv : Tendsto (fun n : ℕ ↦ b / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ div_pos hb0 (by positivity)⟩
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun n : ℕ ↦ limitCdf b - limitCdf (b / ((n : ℝ) + 2))) atTop
          (𝓝 (limitCdf b - 0)) :=
        tendsto_const_nhds.sub (tendsto_limitCdf_nhdsGT_zero.comp hdiv)
      rw [sub_zero] at hsub
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
    refine tendsto_nhds_unique h1 (h2.congr fun n ↦ (hIoc_inner (div_pos hb0 (by positivity))
      (div_le_self hb0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])) hb1).symm)
  have hIoo_one : ν (Ioo 0 1) = 1 := by
    have h1 : Tendsto (fun n : ℕ ↦ ν (Ioc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2))))
        atTop (𝓝 (ν (Ioo 0 1))) := by
      have h_eq : Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Ioc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2)) := by
        ext x
        simp only [mem_Ioo, mem_Ioc, mem_iUnion]
        refine ⟨fun ⟨hx0, hx1⟩ ↦ ?_, fun ⟨n, hx0, hxn⟩ ↦ ⟨hx0, ?_⟩⟩
        · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
          refine ⟨n, hx0, ?_⟩
          have h1 : 1 < (n : ℝ) * (1 - x) := (div_lt_iff₀ (sub_pos.mpr hx1)).mp hn
          have h2 : 1 / ((n : ℝ) + 2) ≤ 1 - x := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [sub_pos.mpr hx1]
          linarith
        · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      rw [h_eq]
      refine tendsto_measure_iUnion_atTop fun n m hnm ↦ Ioc_subset_Ioc_right ?_
      have : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
      linarith
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (limitCdf (1 - 1 / ((n : ℝ) + 2))))
        atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n : ℕ ↦
          show 1 - 1 / ((n : ℝ) + 2) < 1 by
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith⟩
        have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have hcomp : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (limitCdf (1 - 1 / ((n : ℝ) + 2))))
          atTop (𝓝 (ENNReal.ofReal 1)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_limitCdf_nhdsLT_one.comp hsub)
      rwa [ENNReal.ofReal_one] at hcomp
    refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    exact (hIoc_zero hn_pos hn_lt).symm
  have hIoc_one : ν (Ioc 0 1) = 1 := by
    have h1 : ν {1} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 1)]
      simp
    rw [← Ioo_union_right zero_lt_one, measure_union (by simp) (measurableSet_singleton 1),
      hIoo_one, h1, add_zero]
  have hIic_nonpos : ∀ {x : ℝ}, x ≤ 0 → ν (Iic x) = 0 := by
    intro x hx
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic measurable_limitDensity.ennreal_ofReal]
    filter_upwards with y hy
    simp [limitDensity_of_notMem_Ioo (fun h ↦ not_lt.mpr (hy.trans hx) h.1)]
  have hIoi_one : ν (Ioi 1) = 0 := by
    rw [withDensity_apply _ measurableSet_Ioi,
      setLIntegral_eq_zero_iff measurableSet_Ioi measurable_limitDensity.ennreal_ofReal]
    filter_upwards with y hy
    simp [limitDensity_of_notMem_Ioo (fun h ↦ not_lt.mpr (le_of_lt hy) h.2)]
  have hν_Iic : ∀ x : ℝ, ν (Iic x) = ENNReal.ofReal (limitCdf x) := by
    intro x
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [hIic_nonpos hx0, limitCdf_of_nonpos hx0, ENNReal.ofReal_zero]
    · rcases lt_or_ge x 1 with hx1 | hx1
      · have hunion : Iic x = Iic 0 ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx0.le).symm
        rw [hunion, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
          hIic_nonpos le_rfl, zero_add, hIoc_zero hx0 hx1]
      · have hunion : Iic x = (Iic 0 ∪ Ioc 0 1) ∪ Ioc 1 x := by
          rw [Iic_union_Ioc_eq_Iic zero_le_one, Iic_union_Ioc_eq_Iic hx1]
        have hdisj1 : Disjoint (Iic (0 : ℝ) ∪ Ioc 0 1) (Ioc 1 x) := by
          rw [Iic_union_Ioc_eq_Iic zero_le_one]
          exact Set.Iic_disjoint_Ioc le_rfl
        have hIoc1x : ν (Ioc 1 x) = 0 := measure_mono_null Ioc_subset_Ioi_self hIoi_one
        rw [hunion, measure_union hdisj1 measurableSet_Ioc,
          measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
          hIic_nonpos le_rfl, hIoc_one, hIoc1x, limitCdf_of_one_le hx1]
        simp
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have huniv : (univ : Set ℝ) = Iic 1 ∪ Ioi 1 := (Iic_union_Ioi).symm
    rw [huniv, measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, hν_Iic 1,
      hIoi_one, limitCdf_of_one_le le_rfl]
    simp
  refine Measure.ext_of_Iic limitMeasure ν fun x ↦ ?_
  rw [hν_Iic, ← cdf_limitMeasure_apply, cdf_eq_real, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top limitMeasure _)]

instance instNullSingletonClassLimitMeasure : NullSingletonClass limitMeasure := by
  rw [limitMeasure_eq_withDensity]
  infer_instance

/-- **Corollary `\label{cor:transport-density-cdf}` (absolute continuity)**:
$\mu \ll \mathrm{Leb}$ on $\mathbb{R}$. -/
theorem absolutelyContinuous_limitMeasure_volume : limitMeasure ≪ volume := by
  rw [limitMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

theorem hasPDF_limitMeasure : MeasureTheory.HasPDF id limitMeasure volume := by
  have hlaw : HasLaw id (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (limitDensity x)))
      limitMeasure :=
    ⟨aemeasurable_id, by rw [Measure.map_id, limitMeasure_eq_withDensity]⟩
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    measurable_limitDensity.ennreal_ofReal.aemeasurable hlaw

theorem pdf_limitMeasure_ae :
    MeasureTheory.pdf id limitMeasure volume =ᵐ[volume]
      fun x : ℝ ↦ ENNReal.ofReal (limitDensity x) := by
  have hlaw : HasLaw id (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (limitDensity x)))
      limitMeasure :=
    ⟨aemeasurable_id, by rw [Measure.map_id, limitMeasure_eq_withDensity]⟩
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    measurable_limitDensity.ennreal_ofReal.aemeasurable hlaw

/-- **Corollary `\label{cor:transport-quantiles}` (explicit quantile formula)**:
for $0 < t < 1$, the quantile function of $\mu$ is
$F^{-1}(t) = \tanh^2\!\left(\frac{\pi}{2}\tan\!\left(\frac{\pi t}{2}\right)\right)$
(`article4.tex`, line 2347). -/
theorem quantile_limitMeasure {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    limitMeasure.quantile t = limitQuantile t := by
  have hmono : StrictMonoOn (ProbabilityTheory.cdf limitMeasure)
      (ProbabilityTheory.cdf limitMeasure ⁻¹' Ioo 0 1) := by
    rw [cdf_limitMeasure]
    intro x hx y hy hxy
    have hx_mem : x ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by by_contra hle; rw [mem_preimage, limitCdf_of_nonpos (not_lt.mp hle)] at hx
                 linarith [hx.1],
        by by_contra hle; rw [mem_preimage, limitCdf_of_one_le (not_lt.mp hle)] at hx
           linarith [hx.2]⟩
    have hy_mem : y ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by by_contra hle; rw [mem_preimage, limitCdf_of_nonpos (not_lt.mp hle)] at hy
                 linarith [hy.1],
        by by_contra hle; rw [mem_preimage, limitCdf_of_one_le (not_lt.mp hle)] at hy
           linarith [hy.2]⟩
    exact strictMonoOn_limitCdf_Ioo hx_mem hy_mem hxy
  exact Measure.quantile_eq_of_cdf_eq limitMeasure hmono
    (by rw [cdf_limitMeasure_apply, limitCdf_limitQuantile ht]) ht

end LimitDistribution

end Papers.arxiv_2604_13117
