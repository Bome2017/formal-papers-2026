module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.MeanResidualLife
public import Papers.arxiv_2603_16037.Representations

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Relevation Transform and Increasing Transformations of CRIE (Sections 3.3–3.4)

Formalization of Sections 3.3–3.4 (eqs (23)–(28), Definition 4, Theorem 3, Remark 4, Theorem 4,
and Proposition 1) of Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`):

- `untruncRelevationSurvival`, `untruncRelevationSurvival_eq_of_pos`,
  `untruncRelevationSurvival_eq_zero`, `untruncRelevationSurvival_eq_one_add_cumHazardFun_mul`,
  `cre_eq_integral_untruncRelevationSurvival_sub`: eqs (23), (26) (for both bounded- and
  unbounded-support `[0, ∞)` laws), and `[1 + Λ_X(x)] S_X(x)` bridge via
  `ProbabilityTheory.cumHazardFun`.
- `dtCumHazard`, `dtCumHazard_eq_cumHazardFun_truncIntervalMeasure`, `relevationSurvival`,
  `relevationSurvival_left`, `tendsto_relevationSurvival_nhdsLT`,
  `relevationSurvival_eq_add_integral_gfr`, `dtCumHazard_eq_neg_log`,
  `relevationSurvival_eq_one_sub_log_mul`, `relevationSurvival_eq_one_add_cumHazardFun_mul`,
  `hasDerivAt_relevationSurvival`: Definition 4 (using true $\overline{F}_{X_{\tau_1,\tau_2}}$
  in eq (24)), eq (25), boundary value at $\tau_1$ and left limit as $x \to \tau_2^-$,
  cumulative hazard bridges, and derivative formula.
- `crie_eq_integral_relevationSurvival_sub`, `dcre_eq_integral_relevationSurvival_sub_cond`,
  `dcre_eq_integral_relevationSurvival_sub_residual`: Theorem 3 (eq (27)) and Remark 4(i)–(ii)
  (for both bounded- and unbounded-support conditioning-positive laws).
- `crie_map_eq_integral_deriv`, `crie_map_affine`: Theorem 4 (on `[0, ∞)`, with corrected
  denominator $\overline{F}_X(\varphi^{-1}(\tau_1)) - \overline{F}_X(\varphi^{-1}(\tau_2))$) and
  Proposition 1 ($Y = aX + b$).

## Source correspondence

- Sections 3.3–3.4 (`arXiv:2603.16037`, eqs (23)–(28), Definition 4, Theorem 3, Remark 4,
  Theorem 4, Proposition 1).

## Formalization notes

- Definition 4 (`ArXiv.tex` L589–590) prints
  $\overline{F}_{X_{\tau_1,\tau_2}\# X_{\tau_1,\tau_2}}(x)$ in place of
  $\overline{F}_{X_{\tau_1,\tau_2}}(x)$ on the RHS of eq (24).
- Theorem 4 (`ArXiv.tex` L657, L659, L666) prints $D_X$ instead of $D_Y$ at L657,
  $\overline{F}_X(x) - \overline{F}_X(\varphi^{-1}(\tau_2))$ in the denominator at L659, and
  $\overline{F}_X(\tau_2)$ at L666; the paper self-corrects both eq (24) and L659 immediately in
  eq (25) and L671. Formalized with true expressions here and refuted literally in `Errata.lean`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

/-! ### Self-relevation transform and Theorem 3 / Remark 4 (Section 3.3) -/

section RelevationTransform

/-- Untruncated self-relevation survival function $(\overline{F}_X \# \overline{F}_X)(x) =
\overline{F}_X(x) + \overline{F}_X(x) \int_0^x h_X(u)\,du$ on the support
`0 < survivalFun μ x`, and `0` otherwise (eq (23)). -/
noncomputable def untruncRelevationSurvival (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < survivalFun μ x then
    survivalFun μ x + survivalFun μ x * ∫ u in (0 : ℝ)..x, hazardRate μ f u
  else 0

/-- Definitional expansion of `untruncRelevationSurvival`. -/
theorem untruncRelevationSurvival_def (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :
    untruncRelevationSurvival μ f x =
      if 0 < survivalFun μ x then
        survivalFun μ x + survivalFun μ x * ∫ u in (0 : ℝ)..x, hazardRate μ f u
      else 0 := by rfl

/-- On the positivity region `0 < survivalFun μ x`, `untruncRelevationSurvival` expands to
$\overline{F}_X(x) + \overline{F}_X(x) \int_0^x h_X(u)\,du$. -/
theorem untruncRelevationSurvival_eq_of_pos {μ : Measure ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < survivalFun μ x) :
    untruncRelevationSurvival μ f x =
      survivalFun μ x + survivalFun μ x * ∫ u in (0 : ℝ)..x, hazardRate μ f u := by
  rw [untruncRelevationSurvival_def]
  split_ifs
  rfl

/-- Outside the positivity region `survivalFun μ x = 0`, `untruncRelevationSurvival` vanishes. -/
theorem untruncRelevationSurvival_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : survivalFun μ x = 0) :
    untruncRelevationSurvival μ f x = 0 := by
  rw [untruncRelevationSurvival_def]
  split_ifs with h
  · exact absurd (hx ▸ h) (lt_irrefl 0)
  · rfl

/-- Cumulative hazard rate $\Lambda_X(x; \tau_1, \tau_2) = \int_{\tau_1}^x h_{X,1}(u, \tau_2)\,du$
for the doubly truncated variable $X_{\tau_1,\tau_2}$. -/
noncomputable def dtCumHazard (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ x : ℝ) : ℝ :=
  ∫ u in τ₁..x, genFailureRate μ f u τ₂

/-- Definitional expansion of `dtCumHazard`. -/
theorem dtCumHazard_def (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ x : ℝ) :
    dtCumHazard μ f τ₁ τ₂ x = ∫ u in τ₁..x, genFailureRate μ f u τ₂ := by rfl

/-- Definition 4 (eq (24), true expression): survival function of the self-relevation
transform $X_{\tau_1,\tau_2} \# X_{\tau_1,\tau_2}$ for $\tau_1 \le x \le \tau_2$:
$$(\overline{F}_{X_{\tau_1,\tau_2}} \# \overline{F}_{X_{\tau_1,\tau_2}})(x) =
\overline{F}_{X_{\tau_1,\tau_2}}(x) + \overline{F}_{X_{\tau_1,\tau_2}}(x)
\int_{\tau_1}^x \frac{f_{X_{\tau_1,\tau_2}}(u)}{\overline{F}_{X_{\tau_1,\tau_2}}(u)}\,du.$$ -/
noncomputable def relevationSurvival (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ x : ℝ) : ℝ :=
  survivalFun (truncIntervalMeasure μ τ₁ τ₂) x +
    survivalFun (truncIntervalMeasure μ τ₁ τ₂) x *
      ∫ u in τ₁..x,
        (f u / (survivalFun μ τ₁ - survivalFun μ τ₂)) /
          survivalFun (truncIntervalMeasure μ τ₁ τ₂) u

/-- Definitional expansion of `relevationSurvival`. -/
theorem relevationSurvival_def (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ x : ℝ) :
    relevationSurvival μ f τ₁ τ₂ x =
      survivalFun (truncIntervalMeasure μ τ₁ τ₂) x +
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) x *
          ∫ u in τ₁..x,
            (f u / (survivalFun μ τ₁ - survivalFun μ τ₂)) /
              survivalFun (truncIntervalMeasure μ τ₁ τ₂) u := by rfl

/-- Boundary value of `relevationSurvival` at `x = τ₁`. -/
theorem relevationSurvival_left {μ : Measure ℝ} [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    relevationSurvival μ f τ₁ τ₂ τ₁ = 1 := by
  rw [relevationSurvival_def, survivalFun_truncIntervalMeasure_of_mem_Icc h
    ⟨le_rfl, (lt_of_mem_intervalDomain h).le⟩,
    div_self (survivalFun_sub_pos_of_mem_intervalDomain h).ne',
    intervalIntegral.integral_same, mul_zero, add_zero]

/-- Eq (25): on `[τ₁, τ₂)`, `relevationSurvival` simplifies to
$\overline{F}_{X_{\tau_1,\tau_2}}(x) (1 + \int_{\tau_1}^x h_{X,1}(u, \tau_2)\,du)$. -/
theorem relevationSurvival_eq_add_integral_gfr {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) {τ₁ τ₂ x : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) (hx : x ∈ Set.Ico τ₁ τ₂) :
    relevationSurvival μ f τ₁ τ₂ x =
      survivalFun (truncIntervalMeasure μ τ₁ τ₂) x * (1 + dtCumHazard μ f τ₁ τ₂ x) := by
  have hden := (survivalFun_sub_pos_of_mem_intervalDomain h).ne'
  rw [relevationSurvival_def, dtCumHazard_def]
  have hcongr : Set.EqOn
      (fun u ↦ (f u / (survivalFun μ τ₁ - survivalFun μ τ₂)) /
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) u)
      (fun u ↦ genFailureRate μ f u τ₂) (Set.uIcc τ₁ x) := by
    intro u hu
    rw [Set.uIcc_of_le hx.1] at hu
    have hu_mem : u ∈ Set.Icc τ₁ τ₂ := ⟨hu.1, hu.2.trans hx.2.le⟩
    dsimp only
    rw [survivalFun_truncIntervalMeasure_of_mem_Icc h hu_mem, genFailureRate_def]
    field_simp [hden]
  rw [intervalIntegral.integral_congr hcongr]
  ring

/-- Cumulative hazard log identity: for `x ∈ [τ₁, τ₂)` with `(x, τ₂) ∈ intervalDomain μ`,
$\Lambda_X(x; \tau_1, \tau_2) = -\ln \overline{F}_{X_{\tau_1,\tau_2}}(x)$. -/
theorem dtCumHazard_eq_neg_log {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ x : ℝ}
    (hxτ₁ : τ₁ ≤ x) (hx_dom : (x, τ₂) ∈ intervalDomain μ) :
    dtCumHazard μ f τ₁ τ₂ x = -Real.log (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x) := by
  have hτ₁μ : (τ₁, τ₂) ∈ intervalDomain μ := mem_intervalDomain_iff.mpr
    ((monotone_cdf μ hxτ₁).trans_lt (mem_intervalDomain_iff.mp hx_dom))
  have hx_le : x ≤ τ₂ := (lt_of_mem_intervalDomain hx_dom).le
  obtain ⟨_, hexp⟩ := genFailureRate_inversion_ratio hμ hfm hfnn hxτ₁ hx_dom
  rw [dtCumHazard_def,
    survivalFun_truncIntervalMeasure_of_mem_Icc hτ₁μ ⟨hxτ₁, hx_le⟩, hexp, Real.log_exp, neg_neg]

/-- Product representation $(1 + \Lambda_X(x; \tau_1, \tau_2)) \overline{F}_{X_{\tau_1,\tau_2}}(x)$
using the logarithmic formula $-\ln \overline{F}_{X_{\tau_1,\tau_2}}(x)$. -/
theorem relevationSurvival_eq_one_sub_log_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ x : ℝ}
    (hxτ₁ : τ₁ ≤ x) (hx_dom : (x, τ₂) ∈ intervalDomain μ) :
    relevationSurvival μ f τ₁ τ₂ x =
      (1 - Real.log (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x)) *
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) x := by
  have hτ₁μ : (τ₁, τ₂) ∈ intervalDomain μ := mem_intervalDomain_iff.mpr
    ((monotone_cdf μ hxτ₁).trans_lt (mem_intervalDomain_iff.mp hx_dom))
  have hx_lt : x < τ₂ := lt_of_mem_intervalDomain hx_dom
  rw [relevationSurvival_eq_add_integral_gfr f hτ₁μ ⟨hxτ₁, hx_lt⟩,
    dtCumHazard_eq_neg_log hμ hfm hfnn hxτ₁ hx_dom]
  ring

/-- Bridge from `dtCumHazard` to `PaperLib`'s `ProbabilityTheory.cumHazardFun`. -/
theorem dtCumHazard_eq_cumHazardFun_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ x : ℝ}
    (hxτ₁ : τ₁ ≤ x) (hx_dom : (x, τ₂) ∈ intervalDomain μ) :
    dtCumHazard μ f τ₁ τ₂ x =
      ProbabilityTheory.cumHazardFun (truncIntervalMeasure μ τ₁ τ₂) x := by
  rw [ProbabilityTheory.cumHazardFun_def]
  exact dtCumHazard_eq_neg_log hμ hfm hfnn hxτ₁ hx_dom

/-- Product representation `[1 + Λ_{X_{τ₁,τ₂}}(x)] S_{X_{τ₁,τ₂}}(x)` using
`ProbabilityTheory.cumHazardFun`. -/
theorem relevationSurvival_eq_one_add_cumHazardFun_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ x : ℝ}
    (hxτ₁ : τ₁ ≤ x) (hx_dom : (x, τ₂) ∈ intervalDomain μ) :
    relevationSurvival μ f τ₁ τ₂ x =
      (1 + ProbabilityTheory.cumHazardFun (truncIntervalMeasure μ τ₁ τ₂) x) *
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) x := by
  rw [relevationSurvival_eq_one_sub_log_mul hμ hfm hfnn hxτ₁ hx_dom,
    ProbabilityTheory.cumHazardFun_def]
  ring

/-- Left-hand boundary limit of `relevationSurvival` as `x → τ₂⁻` (`ArXiv.tex` L595):
$\lim_{x \to \tau_2^-}
(\overline{F}_{X_{\tau_1,\tau_2}} \# \overline{F}_{X_{\tau_1,\tau_2}})(x) = 0$. -/
theorem tendsto_relevationSurvival_nhdsLT {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hdom : ∀ x ∈ Set.Ioo τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ) :
    Tendsto (relevationSurvival μ f τ₁ τ₂) (𝓝[<] τ₂) (𝓝 0) := by
  have hnull : NullSingletonClass μ := ⟨fun x ↦ by
    rw [hμ, withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ (measure_singleton x)⟩
  have hS_cont : Continuous (survivalFun μ) := by
    rw [show (survivalFun μ : ℝ → ℝ) = fun x ↦ 1 - cdf μ x from funext (survivalFun_def μ)]
    exact continuous_const.sub (Measure.continuous_cdf_of_noAtoms μ)
  have hratio_cont : Continuous fun x ↦
      (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) :=
    (hS_cont.sub continuous_const).div_const _
  have hratio_tendsto : Tendsto
      (fun x ↦ (survivalFun μ x - survivalFun μ τ₂) /
        (survivalFun μ τ₁ - survivalFun μ τ₂))
      (𝓝[<] τ₂) (𝓝 0) := by
    have ht := hratio_cont.continuousAt.tendsto (x := τ₂)
    rw [sub_self, zero_div] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hIoo : Set.Ioo τ₁ τ₂ ∈ 𝓝[<] τ₂ := Ioo_mem_nhdsLT (lt_of_mem_intervalDomain h)
  have hF_tendsto :
      Tendsto (survivalFun (truncIntervalMeasure μ τ₁ τ₂)) (𝓝[<] τ₂) (𝓝 0) := by
    refine hratio_tendsto.congr' (mem_of_superset hIoo fun x hx ↦ ?_)
    exact (survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2.le⟩).symm
  have hcont_g : Continuous fun y : ℝ ↦ y + Real.negMulLog y :=
    continuous_id.add Real.continuous_negMulLog
  have hg_tendsto : Tendsto
      (fun x ↦ survivalFun (truncIntervalMeasure μ τ₁ τ₂) x +
        Real.negMulLog (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x))
      (𝓝[<] τ₂) (𝓝 0) := by
    have h0 := (hcont_g.continuousAt (x := (0 : ℝ))).tendsto.comp hF_tendsto
    rw [Real.negMulLog_zero, add_zero] at h0
    exact h0
  refine hg_tendsto.congr' (mem_of_superset hIoo fun x hx ↦ ?_)
  change survivalFun (truncIntervalMeasure μ τ₁ τ₂) x +
      Real.negMulLog (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x) =
    relevationSurvival μ f τ₁ τ₂ x
  rw [relevationSurvival_eq_one_sub_log_mul hμ hfm hfnn hx.1.le (hdom x hx), Real.negMulLog_def]
  ring

/-- Derivative of `relevationSurvival` at interior points `x ∈ (τ₁, τ₂)` with continuous density:
$\frac{d}{dx}(\overline{F}_{X_{\tau_1,\tau_2}}\# \overline{F}_{X_{\tau_1,\tau_2}})(x) =
-f_{X_{\tau_1,\tau_2}}(x) \Lambda_X(x; \tau_1, \tau_2)$. -/
theorem hasDerivAt_relevationSurvival {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ x : ℝ}
    (hx : x ∈ Set.Ioo τ₁ τ₂) (hx_dom : (x, τ₂) ∈ intervalDomain μ)
    (hf_cont : ContinuousAt f x) :
    HasDerivAt (relevationSurvival μ f τ₁ τ₂)
      (-(f x / (survivalFun μ τ₁ - survivalFun μ τ₂)) * dtCumHazard μ f τ₁ τ₂ x) x := by
  have hτ₁μ : (τ₁, τ₂) ∈ intervalDomain μ := mem_intervalDomain_iff.mpr
    ((monotone_cdf μ hx.1.le).trans_lt (mem_intervalDomain_iff.mp hx_dom))
  have hD : 0 < survivalFun μ τ₁ - survivalFun μ τ₂ :=
    survivalFun_sub_pos_of_mem_intervalDomain hτ₁μ
  have hSx_pos : 0 < survivalFun μ x - survivalFun μ τ₂ :=
    survivalFun_sub_pos_of_mem_intervalDomain hx_dom
  have hcdf_d := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn hf_cont
  have hS_cont : ContinuousAt (survivalFun μ) x := by
    have hS : (survivalFun μ : ℝ → ℝ) = fun t ↦ 1 - cdf μ t := funext (survivalFun_def μ)
    rw [hS]
    exact continuousAt_const.sub hcdf_d.continuousAt
  have hev_dom : ∀ᶠ t in 𝓝 x, t ∈ Set.Ioo τ₁ τ₂ ∧ (t, τ₂) ∈ intervalDomain μ := by
    have hIoo : ∀ᶠ t in 𝓝 x, t ∈ Set.Ioo τ₁ τ₂ := Ioo_mem_nhds hx.1 hx.2
    refine hIoo.and ?_
    have hlt_S : ∀ᶠ t in 𝓝 x, survivalFun μ τ₂ < survivalFun μ t :=
      hS_cont.eventually (Ioi_mem_nhds (survivalFun_lt_of_mem_intervalDomain hx_dom))
    exact hlt_S.mono fun t ht ↦ mem_intervalDomain_iff.mpr (by
      rw [survivalFun_def, survivalFun_def] at ht; linarith)
  have hev_eq : relevationSurvival μ f τ₁ τ₂ =ᶠ[𝓝 x]
      fun t ↦ (1 - Real.log (survivalFun (truncIntervalMeasure μ τ₁ τ₂) t)) *
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) t :=
    hev_dom.mono fun t ht ↦ relevationSurvival_eq_one_sub_log_mul hμ hfm hfnn ht.1.1.le ht.2
  have hF_deriv : HasDerivAt (fun t ↦ survivalFun (truncIntervalMeasure μ τ₁ τ₂) t)
      (-(f x / (survivalFun μ τ₁ - survivalFun μ τ₂))) x := by
    have hS_d : HasDerivAt (fun t ↦ (survivalFun μ t - survivalFun μ τ₂) /
        (survivalFun μ τ₁ - survivalFun μ τ₂))
        (-(f x / (survivalFun μ τ₁ - survivalFun μ τ₂))) x := by
      have heq : (fun t ↦ (survivalFun μ t - survivalFun μ τ₂) /
          (survivalFun μ τ₁ - survivalFun μ τ₂)) =
          fun t ↦ ((1 - cdf μ t) - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) := by
        ext t; rw [survivalFun_def]
      rw [heq]
      exact ((((hasDerivAt_const x (1 : ℝ)).sub hcdf_d).sub_const _).div_const _).congr_deriv
        (by ring)
    refine hS_d.congr_of_eventuallyEq ?_
    have hx_oo : ∀ᶠ t in 𝓝 x, t ∈ Set.Ioo τ₁ τ₂ := Ioo_mem_nhds hx.1 hx.2
    exact hx_oo.mono fun t ht ↦
      survivalFun_truncIntervalMeasure_of_mem_Icc hτ₁μ ⟨ht.1.le, ht.2.le⟩
  have hFx_pos : 0 < survivalFun (truncIntervalMeasure μ τ₁ τ₂) x := by
    rw [survivalFun_truncIntervalMeasure_of_mem_Icc hτ₁μ ⟨hx.1.le, hx.2.le⟩]
    exact div_pos hSx_pos hD
  have hlog_d : HasDerivAt
      (fun t ↦ (1 - Real.log (survivalFun (truncIntervalMeasure μ τ₁ τ₂) t)) *
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) t)
      ((-((-(f x / (survivalFun μ τ₁ - survivalFun μ τ₂))) /
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) x)) *
          survivalFun (truncIntervalMeasure μ τ₁ τ₂) x +
        (1 - Real.log (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x)) *
          (-(f x / (survivalFun μ τ₁ - survivalFun μ τ₂)))) x := by
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hF_deriv.log hFx_pos.ne')).mul hF_deriv
    convert h1 using 2
    ring
  refine (hlog_d.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  rw [dtCumHazard_eq_neg_log hμ hfm hfnn hx.1.le hx_dom]
  field_simp [hFx_pos.ne']
  ring

private lemma hazardRate_eq_ratio_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {x : ℝ} (hx0 : 0 ≤ x)
    (hx_pos : 0 < survivalFun μ x) :
    IntervalIntegrable (hazardRate μ f) volume 0 x ∧
      survivalFun μ x = survivalFun μ 0 * Real.exp (-∫ u in (0 : ℝ)..x, hazardRate μ f u) := by
  have hcdf : AbsolutelyContinuousOnInterval (cdf μ) 0 x :=
    TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hfnn 0 x
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 x :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      continuousOn_const countable_empty (fun t _ ↦ hasDerivAt_const t _) intervalIntegrable_const
  have hS_ac : AbsolutelyContinuousOnInterval (survivalFun μ) 0 x := by
    have heq : (survivalFun μ : ℝ → ℝ) = fun t ↦ 1 - cdf μ t := funext (survivalFun_def μ)
    rw [heq]; exact hconst.sub hcdf
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) x, 0 < survivalFun μ t := fun t ht ↦ by
    rw [Set.uIcc_of_le hx0] at ht
    exact hx_pos.trans_le (antitone_survivalFun μ ht.2)
  have hderiv : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) x → HasDerivAt (survivalFun μ) (-f t) t := by
    filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn] with t ht _
    have heq : (survivalFun μ : ℝ → ℝ) = fun s ↦ 1 - cdf μ s := funext (survivalFun_def μ)
    rw [heq]; exact ((hasDerivAt_const t (1 : ℝ)).sub ht).congr_deriv (by ring)
  obtain ⟨hint_raw, hmul⟩ := TauCeti.Probability.survival_eq_exp_integral_hazard hS_ac hpos hderiv
  refine ⟨hint_raw.congr fun u _ ↦ (hazardRate_def μ f u).symm, ?_⟩
  rw [hmul]
  congr 3
  exact intervalIntegral.integral_congr fun u _ ↦ (hazardRate_def μ f u).symm

private lemma survivalFun_zero_eq_one_of_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (h0 : μ (Set.Iio 0) = 0) : survivalFun μ 0 = 1 := by
  have hnull : NullSingletonClass μ := ⟨fun x ↦ by
    rw [hμ, withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ (measure_singleton x)⟩
  have hIic : μ (Set.Iic 0) = 0 := by
    have hu : Set.Iio (0 : ℝ) ∪ {0} = Set.Iic 0 := Set.Iio_union_right
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) {0} :=
      Set.disjoint_singleton_right.mpr fun hm ↦ lt_irrefl _ hm
    rw [← hu, measure_union hdisj (measurableSet_singleton 0), h0, measure_singleton, add_zero]
  rw [survivalFun_def, cdf_eq_real, measureReal_def, hIic, ENNReal.toReal_zero, sub_zero]

/-- Untruncated cumulative hazard representation (`ArXiv.tex` L612):
$(\overline{F}_X \# \overline{F}_X)(x) = [1 + \Lambda_X(x)] \overline{F}_X(x)$ via
`ProbabilityTheory.cumHazardFun`. -/
theorem untruncRelevationSurvival_eq_one_add_cumHazardFun_mul {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f)
    (h0 : μ (Set.Iio 0) = 0) {x : ℝ} (hx0 : 0 ≤ x) (hx_pos : 0 < survivalFun μ x) :
    untruncRelevationSurvival μ f x =
      (1 + ProbabilityTheory.cumHazardFun μ x) * survivalFun μ x := by
  obtain ⟨_, hexp⟩ := hazardRate_eq_ratio_of_density hμ hfm hfnn hx0 hx_pos
  rw [survivalFun_zero_eq_one_of_withDensity hμ h0, one_mul] at hexp
  have hlog : ∫ u in (0 : ℝ)..x, hazardRate μ f u = -Real.log (survivalFun μ x) := by
    rw [hexp, Real.log_exp, neg_neg]
  rw [untruncRelevationSurvival_eq_of_pos hx_pos, hlog, ProbabilityTheory.cumHazardFun_def]
  ring

/-- Eq (26): for an absolutely continuous law on `[0, ∞)` with finite mean and CRE (both
bounded- and unbounded-support),
$\mathcal{E}(X) = \int_0^\infty (\overline{F}_X \# \overline{F}_X)(x)\,dx - \mathbb{E}[X]$. -/
theorem cre_eq_integral_untruncRelevationSurvival_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ)
    (hcre_int : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioi 0)) :
    IntegrableOn (untruncRelevationSurvival μ f) (Set.Ioi 0) ∧
      cre μ = (∫ x in Set.Ioi (0 : ℝ), untruncRelevationSurvival μ f x) - ∫ x, x ∂μ := by
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_withDensity hμ h0
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      untruncRelevationSurvival μ f x = survivalFun μ x + Real.negMulLog (survivalFun μ x) := by
    intro x hx
    rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos
    · rw [untruncRelevationSurvival_eq_zero hx0.symm, ← hx0, Real.negMulLog_zero, add_zero]
    · obtain ⟨_, hexp⟩ := hazardRate_eq_ratio_of_density hμ hfm hfnn (mem_Ioi.mp hx).le hx_pos
      rw [hS0, one_mul] at hexp
      have hlog : ∫ u in (0 : ℝ)..x, hazardRate μ f u = -Real.log (survivalFun μ x) := by
        rw [hexp, Real.log_exp, neg_neg]
      rw [untruncRelevationSurvival_eq_of_pos hx_pos, hlog, Real.negMulLog_def]
      ring
  have hS_int : IntegrableOn (survivalFun μ) (Set.Ioi 0) :=
    integrableOn_survivalFun_Ioi hint 0
  have hint_rel : IntegrableOn (untruncRelevationSurvival μ f) (Set.Ioi 0) :=
    (hS_int.add hcre_int).congr_fun (fun x hx ↦ (hpt x hx).symm) measurableSet_Ioi
  have hmean : ∫ x in Set.Ioi (0 : ℝ), survivalFun μ x = ∫ x, x ∂μ := by
    rw [integral_survivalFun_Ioi_zero_eq_integral h0 hint]
  refine ⟨hint_rel, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hS_int hcre_int, hmean, cre_def]
  ring

/-- Theorem 3, eq (27): for an absolutely continuous law `μ` and `(τ₁, τ₂) ∈ intervalDomain μ`
such that `(x, τ₂) ∈ intervalDomain μ` for all `x ∈ (τ₁, τ₂)`,
$$H(X; \tau_1, \tau_2) =
\int_{\tau_1}^{\tau_2} (\overline{F}_{X_{\tau_1,\tau_2}} \#
\overline{F}_{X_{\tau_1,\tau_2}})(x)\,dx - m_{X,1}(\tau_1, \tau_2).$$ -/
theorem crie_eq_integral_relevationSurvival_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hdom : ∀ x ∈ Set.Ioo τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ) :
    IntegrableOn (relevationSurvival μ f τ₁ τ₂) (Set.Ioc τ₁ τ₂) ∧
      crie μ τ₁ τ₂ =
        (∫ x in Set.Ioc τ₁ τ₂, relevationSurvival μ f τ₁ τ₂ x) - dtMrl μ τ₁ τ₂ := by
  have hpt : ∀ x ∈ Set.Ioo τ₁ τ₂,
      relevationSurvival μ f τ₁ τ₂ x =
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) x +
          Real.negMulLog (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x) := fun x hx ↦ by
    rw [relevationSurvival_eq_one_sub_log_mul hμ hfm hfnn hx.1.le (hdom x hx), Real.negMulLog_def]
    ring
  have hF_int : IntegrableOn (survivalFun (truncIntervalMeasure μ τ₁ τ₂)) (Set.Ioc τ₁ τ₂) := by
    have hratio : IntegrableOn (fun x ↦ (survivalFun μ x - survivalFun μ τ₂) /
        (survivalFun μ τ₁ - survivalFun μ τ₂)) (Set.Ioc τ₁ τ₂) :=
      ((integrableOn_survivalFun_Ioc μ τ₁ τ₂).sub
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const _
    exact hratio.congr_fun (fun x hx ↦
      (survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2⟩).symm) measurableSet_Ioc
  have hneg_int : IntegrableOn
      (fun x ↦ Real.negMulLog (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x)) (Set.Ioc τ₁ τ₂) :=
    (integrableOn_crie_integrand h).congr_fun (fun x hx ↦ by
      rw [survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2⟩]) measurableSet_Ioc
  have hint_rel_Ioo : IntegrableOn (relevationSurvival μ f τ₁ τ₂) (Set.Ioo τ₁ τ₂) :=
    ((hF_int.add hneg_int).mono_set Set.Ioo_subset_Ioc_self).congr_fun
      (fun x hx ↦ (hpt x hx).symm) measurableSet_Ioo
  have hint_rel : IntegrableOn (relevationSurvival μ f τ₁ τ₂) (Set.Ioc τ₁ τ₂) :=
    hint_rel_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  refine ⟨hint_rel, ?_⟩
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hpt,
    setIntegral_congr_set Ioo_ae_eq_Ioc, integral_add hF_int hneg_int]
  have hmrl : ∫ x in Set.Ioc τ₁ τ₂, survivalFun (truncIntervalMeasure μ τ₁ τ₂) x =
      dtMrl μ τ₁ τ₂ := by
    rw [dtMrl_eq_integral_ratio h]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2⟩
  rw [hmrl, ← crie_eq_integral_truncIntervalMeasure h]
  ring

/-- Remark 4(i): for the left-truncated variable $X_t = (X \mid X > t)$,
$\mathcal{E}(X; t) = \int_t^\infty (\overline{F}_{X_t} \# \overline{F}_{X_t})(x)\,dx - m_X(t)$.
-/
theorem dcre_eq_integral_relevationSurvival_sub_cond {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {t : ℝ} (ht : 0 ≤ t)
    (hSt : 0 < survivalFun μ t) (hint : Integrable id μ)
    (hdcre_int : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t)) :
    let μt := ProbabilityTheory.cond μ (Set.Ioi t)
    let ft := fun x ↦ if t < x then f x / survivalFun μ t else 0
    IntegrableOn (untruncRelevationSurvival μt ft) (Set.Ioi t) ∧
      dcre μ t = (∫ x in Set.Ioi t, untruncRelevationSurvival μt ft x) - meanResidualLife μ t := by
  let μt := ProbabilityTheory.cond μ (Set.Ioi t)
  let ft : ℝ → ℝ := fun x ↦ if t < x then f x / survivalFun μ t else 0
  have hpos : μ (Set.Ioi t) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSt.ne'
  have : IsProbabilityMeasure μt := cond_isProbabilityMeasure hpos
  have hμt_inv : (μ (Set.Ioi t))⁻¹ = ENNReal.ofReal (survivalFun μ t)⁻¹ := by
    have hSt_real : 0 < (μ (Set.Ioi t)).toReal := by
      rw [survivalFun_eq_measureReal_Ioi, measureReal_def] at hSt; exact hSt
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      ENNReal.ofReal_inv_of_pos hSt_real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hμt : μt = volume.withDensity fun x ↦ ENNReal.ofReal (ft x) := by
    have hres : μ.restrict (Set.Ioi t) =
        volume.withDensity (Set.indicator (Set.Ioi t) fun x ↦ ENNReal.ofReal (f x)) := by
      rw [hμ, restrict_withDensity measurableSet_Ioi, ← withDensity_indicator measurableSet_Ioi]
    dsimp only [μt, ProbabilityTheory.cond]
    rw [hres, hμt_inv, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [ft]
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hx : t < x
    · rw [Set.indicator_of_mem hx, ite_eq_left hx,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hSt.le), mul_comm, div_eq_mul_inv]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx, mul_zero, ENNReal.ofReal_zero]
  have hft_m : AEMeasurable ft := by
    have h1 : AEMeasurable (Set.indicator (Set.Ioi t) fun x ↦ f x / survivalFun μ t) :=
      (hfm.div_const _).indicator measurableSet_Ioi
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [ft]
    by_cases hx : t < x
    · rw [Set.indicator_of_mem hx, ite_eq_left hx]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx]
  have hft_nn : 0 ≤ᵐ[volume] ft := hfnn.mono fun x hx ↦ by
    dsimp only [ft]; split_ifs
    · exact div_nonneg hx hSt.le
    · exact le_rfl
  have hμt_Iic : μt (Set.Iic t) = 0 := by
    dsimp only [μt]
    rw [ProbabilityTheory.cond_apply measurableSet_Ioi]
    have hemp : Set.Ioi t ∩ Set.Iic t = ∅ := by ext x; simp [not_le]
    rw [hemp, measure_empty, mul_zero]
  have hμt_Iio0 : μt (Set.Iio 0) = 0 :=
    measure_mono_null (Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr ht)) hμt_Iic
  have hμt_S_on : ∀ x ∈ Set.Ioi t, survivalFun μt x = survivalFun μ x / survivalFun μ t := by
    intro x hx
    dsimp only [μt]
    rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi, measureReal_def,
      ProbabilityTheory.cond_apply measurableSet_Ioi, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (mem_Ioi.mp hx).le), ← measureReal_def,
      ← measureReal_def, ← survivalFun_eq_measureReal_Ioi, inv_mul_eq_div]
  have hμt_int : Integrable id μt := by
    dsimp only [μt, ProbabilityTheory.cond]
    exact hint.restrict.smul_measure (ENNReal.inv_ne_top.mpr hpos)
  have hcongr_cre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μt x)) (Set.Ioi 0) := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi ht).symm
    have h1 : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μt x)) (Set.Ioc 0 t) := by
      have h0 : ∀ x ∈ Set.Ioc 0 t, Real.negMulLog (survivalFun μt x) = 0 := fun x hx ↦ by
        have hx0 : μt (Set.Iic x) = 0 := measure_mono_null (Set.Iic_subset_Iic.mpr hx.2) hμt_Iic
        rw [survivalFun_def, cdf_eq_real, measureReal_def, hx0, ENNReal.toReal_zero, sub_zero,
          Real.negMulLog_one]
      exact (integrableOn_zero (μ := volume) (s := Set.Ioc 0 t)).congr_fun
        (fun x hx ↦ (h0 x hx).symm) measurableSet_Ioc
    have h2 : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μt x)) (Set.Ioi t) :=
      hdcre_int.congr_fun (fun x hx ↦ by rw [hμt_S_on x hx]) measurableSet_Ioi
    rw [hsplit]
    exact h1.union h2
  obtain ⟨hint_untrunc, hcre_eq⟩ :=
    cre_eq_integral_untruncRelevationSurvival_sub hμt hft_m hft_nn hμt_Iio0 hμt_int hcongr_cre
  have hint_t : IntegrableOn (untruncRelevationSurvival μt ft) (Set.Ioi t) :=
    hint_untrunc.mono_set (Set.Ioi_subset_Ioi ht)
  have hIoc0 : ∫ x in Set.Ioc 0 t, untruncRelevationSurvival μt ft x =
      ∫ _ in Set.Ioc 0 t, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : μt (Set.Iic x) = 0 := measure_mono_null (Set.Iic_subset_Iic.mpr hx.2) hμt_Iic
    have hSx : survivalFun μt x = 1 := by
      rw [survivalFun_def, cdf_eq_real, measureReal_def, hx0, ENNReal.toReal_zero, sub_zero]
    have hSx_pos : 0 < survivalFun μt x := hSx.symm ▸ zero_lt_one
    have hhaz : ∫ u in (0 : ℝ)..x, hazardRate μt ft u = 0 := by
      rw [intervalIntegral.integral_of_le hx.1.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [hazardRate_def]; dsimp only [ft]; rw [ite_eq_right (not_lt.mpr (hu.2.trans hx.2)),
          zero_div]
    rw [untruncRelevationSurvival_eq_of_pos hSx_pos, hSx, hhaz, mul_zero, add_zero]
  have hsplit_int : ∫ x in Set.Ioi (0 : ℝ), untruncRelevationSurvival μt ft x =
      t + ∫ x in Set.Ioi t, untruncRelevationSurvival μt ft x := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_untrunc.mono_set Set.Ioc_subset_Ioi_self) hint_t,
      hIoc0, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht, sub_zero, mul_one]
  have hmean_eq : (∫ x, x ∂μt) - t = meanResidualLife μ t := by
    have hX_int : Integrable id μt := hμt_int
    have hIoi_eq : ∫ x in Set.Ioi t, (x - t) ∂μ = survivalFun μ t * ∫ x, (x - t) ∂μt := by
      dsimp only [μt]
      rw [ProbabilityTheory.cond, integral_smul_measure,
        show ((μ (Set.Ioi t))⁻¹).toReal = (μ.real (Set.Ioi t))⁻¹ by simp [measureReal_def],
        smul_eq_mul, ← survivalFun_eq_measureReal_Ioi, mul_inv_cancel_left₀ hSt.ne']
    have hsf_ton : ∫ s in Set.Ioi t, survivalFun μ s = ∫ x in Set.Ioi t, (x - t) ∂μ :=
      ProbabilityTheory.integral_survivalFun_Ioi_eq_setIntegral_sub_of_max
        (hint.sup (integrable_const 0)) t
    rw [meanResidualLife_def, hsf_ton, hIoi_eq, mul_div_cancel_left₀ _ hSt.ne',
      show (fun x ↦ x - t) = fun x ↦ id x - t by rfl,
      integral_sub hX_int (integrable_const t), integral_const, probReal_univ, one_smul]
    rfl
  refine ⟨hint_t, ?_⟩
  rw [dcre_eq_cre_cond ht hSt, hcre_eq, hsplit_int]
  linarith

/-- Remark 4(ii): for the residual lifetime law $X_{(t)} = (X - t \mid X > t)$,
$\mathcal{E}(X; t) = \int_0^\infty (\overline{F}_{X_{(t)}} \# \overline{F}_{X_{(t)}})(x)\,dx
- m_X(t)$. -/
theorem dcre_eq_integral_relevationSurvival_sub_residual {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {t : ℝ}
    (hSt : 0 < survivalFun μ t) (hint : Integrable id μ)
    (hdcre_int : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t)) :
    let ν := ProbabilityTheory.thresholdExcessMeasure μ t
    let g := fun x ↦ if 0 < x then f (x + t) / survivalFun μ t else 0
    IntegrableOn (untruncRelevationSurvival ν g) (Set.Ioi 0) ∧
      dcre μ t =
        (∫ x in Set.Ioi (0 : ℝ), untruncRelevationSurvival ν g x) - meanResidualLife μ t := by
  have hcdf_lt : cdf μ t < 1 := by rw [← survivalFun_pos_iff_cdf_lt_one]; exact hSt
  let ν := ProbabilityTheory.thresholdExcessMeasure μ t
  let g : ℝ → ℝ := fun x ↦ if 0 < x then f (x + t) / survivalFun μ t else 0
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_thresholdExcessMeasure hcdf_lt
  have hpos : μ (Set.Ioi t) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSt.ne'
  have hμt_inv : (μ (Set.Ioi t))⁻¹ = ENNReal.ofReal (survivalFun μ t)⁻¹ := by
    have hSt_real : 0 < (μ (Set.Ioi t)).toReal := by
      rw [survivalFun_eq_measureReal_Ioi, measureReal_def] at hSt; exact hSt
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      ENNReal.ofReal_inv_of_pos hSt_real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hres_wd : (μ.restrict (Set.Ioi t)).map (fun x ↦ x - t) =
      volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then f (x + t) else 0) := by
    have hsub_eq : (μ.restrict (Set.Ioi t)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (if t < x then f x else 0)) := by
      rw [hμ, restrict_withDensity measurableSet_Ioi, ← withDensity_indicator measurableSet_Ioi]
      refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      by_cases hx : t < x
      · rw [Set.indicator_of_mem hx, ite_eq_left hx]
      · rw [Set.indicator_of_notMem hx, ite_eq_right hx, ENNReal.ofReal_zero]
    have htrans : ((volume.withDensity fun x ↦ ENNReal.ofReal (if t < x then f x else 0)).map
        (fun x ↦ x + (-t))) =
        volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then f (x + t) else 0) := by
      rw [Measure.map_add_right_withDensity volume _ (-t)]
      refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hsub : x - -t = x + t := sub_neg_eq_add x t
      rw [hsub]
      have hlt_iff : t < x + t ↔ 0 < x := by constructor <;> intro hx <;> linarith
      by_cases hx : 0 < x
      · rw [ite_eq_left (hlt_iff.mpr hx), ite_eq_left hx]
      · rw [ite_eq_right (mt hlt_iff.mp hx), ite_eq_right hx]
    rw [show (fun x : ℝ ↦ x - t) = fun x ↦ x + (-t) by funext x; ring, hsub_eq, htrans]
  have hν_wd : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
    dsimp only [ν]
    rw [ProbabilityTheory.thresholdExcessMeasure_def, ProbabilityTheory.cond,
      Measure.map_smul _ (measurable_id'.sub_const t).aemeasurable, hres_wd, hμt_inv,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, ite_eq_left hx,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hSt.le), mul_comm, div_eq_mul_inv]
    · rw [ite_eq_right hx, ite_eq_right hx, ENNReal.ofReal_zero, mul_zero]
  have hg_m : AEMeasurable g := by
    have hadd : MeasurePreserving (fun x : ℝ ↦ x + t) volume volume :=
      measurePreserving_add_right volume t
    have hcomp : AEMeasurable (fun x ↦ f (x + t) / survivalFun μ t) volume :=
      (hfm.comp_quasiMeasurePreserving hadd.quasiMeasurePreserving).div_const _
    have h1 : AEMeasurable (Set.indicator (Set.Ioi 0) fun x ↦ f (x + t) / survivalFun μ t) :=
      hcomp.indicator measurableSet_Ioi
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx, ite_eq_left hx]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx]
  have hg_nn : 0 ≤ᵐ[volume] g := by
    have hadd : MeasurePreserving (fun x : ℝ ↦ x + t) volume volume :=
      measurePreserving_add_right volume t
    have hcomp : 0 ≤ᵐ[volume] fun x ↦ f (x + t) :=
      hadd.quasiMeasurePreserving.ae hfnn
    filter_upwards [hcomp] with x hx
    dsimp only [g]
    split_ifs
    · exact div_nonneg hx hSt.le
    · exact le_rfl
  have hν0 : ν (Set.Iio 0) = 0 := ProbabilityTheory.thresholdExcessMeasure_Iio_zero μ t
  have hν_S : ∀ x ≥ 0, survivalFun ν x = survivalFun μ (x + t) / survivalFun μ t := fun x hx ↦ by
    simpa only [add_comm t x] using
      ProbabilityTheory.survivalFun_thresholdExcessMeasure hcdf_lt hx
  have hν_int : Integrable id ν :=
    ProbabilityTheory.integrable_id_thresholdExcessMeasure_of_integrable_id hint t
  have hν_cre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun ν x)) (Set.Ioi 0) := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ x + t) volume volume :=
      measurePreserving_add_right volume t
    have hpre : (fun x : ℝ ↦ x + t) ⁻¹' Set.Ioi t = Set.Ioi 0 := by
      ext x; simp
    have hshift : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ (x + t) / survivalFun μ t))
        (Set.Ioi 0) := by
      have h1 := (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight t)
        (f := fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
        (s := Set.Ioi t)).mpr hdcre_int
      rwa [hpre] at h1
    exact hshift.congr_fun (fun x hx ↦ by rw [hν_S x (mem_Ioi.mp hx).le]) measurableSet_Ioi
  obtain ⟨hint_ν, hcre_eq⟩ :=
    cre_eq_integral_untruncRelevationSurvival_sub hν_wd hg_m hg_nn hν0 hν_int hν_cre
  have hdcre_eq : dcre μ t = cre ν := by
    rw [cre_def, dcre_def]
    have hshift : ∫ x in Set.Ioi (0 : ℝ),
        Real.negMulLog (survivalFun μ (x + t) / survivalFun μ t) =
        ∫ x in Set.Ioi t, Real.negMulLog (survivalFun μ x / survivalFun μ t) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self
          (Set.indicator (Set.Ioi t) fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
          t]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      by_cases hx : 0 < x
      · have hx' : x + t ∈ Set.Ioi t := by change t < x + t; linarith
        rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hx,
          Set.indicator_of_mem (s := Set.Ioi t) hx']
      · have hx' : x + t ∉ Set.Ioi t := by change ¬(t < x + t); linarith
        rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) hx,
          Set.indicator_of_notMem (s := Set.Ioi t) hx']
    rw [← hshift]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hν_S x (mem_Ioi.mp hx).le]
  have hmrl_eq : ∫ x, x ∂ν = meanResidualLife μ t :=
    ProbabilityTheory.integral_id_thresholdExcessMeasure_eq_meanResidualLife
      (hint.sup (integrable_const 0)) t
  refine ⟨hint_ν, ?_⟩
  rw [hdcre_eq, hcre_eq, show (fun x : ℝ ↦ x) = id by rfl, ← hmrl_eq]
  rfl

end RelevationTransform

/-! ### Increasing transformations of CRIE (Theorem 4 and Proposition 1, Section 3.4) -/

section IncreasingTransformations

private lemma survivalFun_map_strictMonoOn_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Set ℝ} (hs_meas : MeasurableSet s) (hs_up : ∀ x y : ℝ, x ∈ s → x ≤ y → y ∈ s)
    (hμs : μ sᶜ = 0) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ s) (hφ_meas : Measurable φ)
    {a : ℝ} (ha : a ∈ s) :
    survivalFun (μ.map φ) (φ a) = survivalFun μ a := by
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi, measureReal_def,
    measureReal_def, Measure.map_apply hφ_meas measurableSet_Ioi]
  have hpre : φ ⁻¹' Set.Ioi (φ a) ∩ s = Set.Ioi a := by
    ext x
    refine ⟨fun hx ↦ (hφ.lt_iff_lt ha hx.2).mp hx.1, fun hx ↦ ?_⟩
    have hxs : x ∈ s := hs_up a x ha (mem_Ioi.mp hx).le
    exact ⟨(hφ.lt_iff_lt ha hxs).mpr hx, hxs⟩
  rw [← measure_inter_add_sdiff (φ ⁻¹' Set.Ioi (φ a)) hs_meas, hpre,
    show μ (φ ⁻¹' Set.Ioi (φ a) \ s) = 0 from measure_mono_null (fun _ h ↦ h.2) hμs, add_zero]

private lemma image_Ioc_strictMonoOn_upper {s : Set ℝ}
    (hs_up : ∀ x y : ℝ, x ∈ s → x ≤ y → y ∈ s) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ s)
    (hφ_cont : ContinuousOn φ s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    φ '' Set.Ioc a b = Set.Ioc (φ a) (φ b) := by
  rcases le_or_gt b a with hba | hab
  · have hφba : φ b ≤ φ a := (hφ.le_iff_le hb ha).mpr hba
    rw [Set.Ioc_eq_empty (not_lt.mpr hba), Set.Ioc_eq_empty (not_lt.mpr hφba), Set.image_empty]
  · ext y
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxs : x ∈ s := hs_up a x ha hx.1.le
      exact ⟨(hφ.lt_iff_lt ha hxs).mpr hx.1, (hφ.le_iff_le hxs hb).mpr hx.2⟩
    · intro hy
      have hsub : Set.Icc a b ⊆ s := fun z hz ↦ hs_up a z ha hz.1
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hab.le (hφ_cont.mono hsub) ⟨hy.1.le, hy.2⟩
      refine ⟨x, ⟨?_, hx.2⟩, hxy⟩
      by_contra hxa
      have hxeq : x = a := le_antisymm (not_lt.mp hxa) hx.1
      rw [hxeq] at hxy
      rw [← hxy] at hy
      exact lt_irrefl _ hy.1

/-- Survival function identity under a continuous strictly increasing map on `[0, ∞)`:
if `μ (Set.Iio 0) = 0`, `StrictMonoOn φ (Set.Ici 0)`, and `0 ≤ a`, then
`survivalFun (μ.map φ) (φ a) = survivalFun μ a`. -/
theorem survivalFun_map_strictMonoOn_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ici 0))
    (hφ_meas : Measurable φ) {a : ℝ} (ha : 0 ≤ a) :
    survivalFun (μ.map φ) (φ a) = survivalFun μ a :=
  survivalFun_map_strictMonoOn_upper measurableSet_Ici (fun _ _ hx hxy ↦ le_trans hx hxy)
    (by simpa only [compl_Ici] using h0) hφ hφ_meas ha

/-- Image of `(a, b]` under a continuous strictly increasing function on `[0, ∞)`. -/
theorem image_Ioc_strictMonoOn_Ici {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ici 0))
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    φ '' Set.Ioc a b = Set.Ioc (φ a) (φ b) :=
  image_Ioc_strictMonoOn_upper (fun _ _ hx hxy ↦ le_trans hx hxy) hφ hφ_cont ha hb

private lemma crie_map_eq_integral_deriv_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Set ℝ} (hs_meas : MeasurableSet s) (hs_up : ∀ x y : ℝ, x ∈ s → x ≤ y → y ∈ s)
    (hμs : μ sᶜ = 0) {φ φ' φ_inv : ℝ → ℝ} (hφ : StrictMonoOn φ s)
    (hφ_cont : ContinuousOn φ s) (hφ_meas : Measurable φ)
    {τ₁ τ₂ : ℝ} (hτ₁ : φ_inv τ₁ ∈ s) (hright₁ : φ (φ_inv τ₁) = τ₁)
    (hτ₂ : φ_inv τ₂ ∈ s) (hright₂ : φ (φ_inv τ₂) = τ₂)
    (hφ_deriv : ∀ x ∈ Set.Ioc (φ_inv τ₁) (φ_inv τ₂),
      HasDerivWithinAt φ (φ' x) (Set.Ioc (φ_inv τ₁) (φ_inv τ₂)) x) :
    crie (μ.map φ) τ₁ τ₂ =
      ∫ x in Set.Ioc (φ_inv τ₁) (φ_inv τ₂),
        φ' x * Real.negMulLog
          ((survivalFun μ x - survivalFun μ (φ_inv τ₂)) /
            (survivalFun μ (φ_inv τ₁) - survivalFun μ (φ_inv τ₂))) := by
  let g : ℝ → ℝ := fun y ↦
    Real.negMulLog ((survivalFun (μ.map φ) y - survivalFun (μ.map φ) τ₂) /
      (survivalFun (μ.map φ) τ₁ - survivalFun (μ.map φ) τ₂))
  have himg : φ '' Set.Ioc (φ_inv τ₁) (φ_inv τ₂) = Set.Ioc τ₁ τ₂ := by
    rw [image_Ioc_strictMonoOn_upper hs_up hφ hφ_cont hτ₁ hτ₂, hright₁, hright₂]
  have hmono : MonotoneOn φ (Set.Ioc (φ_inv τ₁) (φ_inv τ₂)) :=
    hφ.monotoneOn.mono (fun x hx ↦ hs_up (φ_inv τ₁) x hτ₁ hx.1.le)
  have hjac := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := Set.Ioc (φ_inv τ₁) (φ_inv τ₂)) measurableSet_Ioc hφ_deriv hmono g
  rw [himg] at hjac
  rw [crie_def, hjac]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have hxs : x ∈ s := hs_up (φ_inv τ₁) x hτ₁ hx.1.le
  have hS1 : survivalFun (μ.map φ) τ₁ = survivalFun μ (φ_inv τ₁) := by
    conv_lhs => rw [← hright₁]
    exact survivalFun_map_strictMonoOn_upper hs_meas hs_up hμs hφ hφ_meas hτ₁
  have hS2 : survivalFun (μ.map φ) τ₂ = survivalFun μ (φ_inv τ₂) := by
    conv_lhs => rw [← hright₂]
    exact survivalFun_map_strictMonoOn_upper hs_meas hs_up hμs hφ hφ_meas hτ₂
  dsimp only [g]
  rw [smul_eq_mul, survivalFun_map_strictMonoOn_upper hs_meas hs_up hμs hφ hφ_meas hxs, hS1, hS2]

/-- Theorem 4 (`ArXiv.tex` L656–673, with corrected denominator from L671): if $X \ge 0$ a.s.
(`μ (Set.Iio 0) = 0`) and $Y = \varphi(X)$ for a continuous strictly increasing map $\varphi$ on
`[0, ∞)` differentiable on `(φ_inv τ₁, φ_inv τ₂]`, then
$$H(\varphi(X); \tau_1, \tau_2) =
-\int_{\varphi^{-1}(\tau_1)}^{\varphi^{-1}(\tau_2)} \varphi'(x)
\frac{\overline{F}_X(x) - \overline{F}_X(\varphi^{-1}(\tau_2))}
  {\overline{F}_X(\varphi^{-1}(\tau_1)) - \overline{F}_X(\varphi^{-1}(\tau_2))}
\ln\!\left(\frac{\overline{F}_X(x) - \overline{F}_X(\varphi^{-1}(\tau_2))}
  {\overline{F}_X(\varphi^{-1}(\tau_1)) - \overline{F}_X(\varphi^{-1}(\tau_2))}\right) dx.$$ -/
theorem crie_map_eq_integral_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {φ φ' φ_inv : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Set.Ici 0)) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_meas : Measurable φ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ φ_inv τ₁) (hright₁ : φ (φ_inv τ₁) = τ₁)
    (hτ₂ : 0 ≤ φ_inv τ₂) (hright₂ : φ (φ_inv τ₂) = τ₂)
    (hφ_deriv : ∀ x ∈ Set.Ioc (φ_inv τ₁) (φ_inv τ₂),
      HasDerivWithinAt φ (φ' x) (Set.Ioc (φ_inv τ₁) (φ_inv τ₂)) x) :
    crie (μ.map φ) τ₁ τ₂ =
      ∫ x in Set.Ioc (φ_inv τ₁) (φ_inv τ₂),
        φ' x * Real.negMulLog
          ((survivalFun μ x - survivalFun μ (φ_inv τ₂)) /
            (survivalFun μ (φ_inv τ₁) - survivalFun μ (φ_inv τ₂))) :=
  crie_map_eq_integral_deriv_upper measurableSet_Ici (fun _ _ hx hxy ↦ le_trans hx hxy)
    (by simpa only [compl_Ici] using h0) hφ hφ_cont hφ_meas hτ₁ hright₁ hτ₂ hright₂ hφ_deriv

/-- Proposition 1: for $a > 0$, $b \in \mathbb{R}$, and $Y = a X + b$,
$H(aX + b; \tau_1, \tau_2) = a H(X; (\tau_1 - b)/a, (\tau_2 - b)/a)$. -/
theorem crie_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b τ₁ τ₂ : ℝ} (ha : 0 < a) :
    crie (μ.map fun x ↦ a * x + b) τ₁ τ₂ = a * crie μ ((τ₁ - b) / a) ((τ₂ - b) / a) := by
  let φ : ℝ → ℝ := fun x ↦ a * x + b
  let φ_inv : ℝ → ℝ := fun y ↦ (y - b) / a
  have hφ : StrictMonoOn φ Set.univ := fun _ _ _ _ h ↦ by dsimp only [φ]; nlinarith
  have hright : RightInverse φ_inv φ := fun y ↦ by dsimp only [φ, φ_inv]; field_simp [ha.ne']; ring
  have hcrie : crie (μ.map φ) τ₁ τ₂ =
      ∫ x in Set.Ioc (φ_inv τ₁) (φ_inv τ₂),
        a * Real.negMulLog
          ((survivalFun μ x - survivalFun μ (φ_inv τ₂)) /
            (survivalFun μ (φ_inv τ₁) - survivalFun μ (φ_inv τ₂))) :=
    crie_map_eq_integral_deriv_upper MeasurableSet.univ (fun _ _ _ _ ↦ trivial)
      (by simp) hφ (by fun_prop) (by fun_prop) trivial (hright τ₁) trivial (hright τ₂)
      (fun x _ ↦ ((((hasDerivAt_id x).const_mul a).add_const b).congr_deriv
        (by ring)).hasDerivWithinAt)
  rw [hcrie, integral_const_mul, crie_def]

end IncreasingTransformations

end Papers.arxiv_2603_16037
