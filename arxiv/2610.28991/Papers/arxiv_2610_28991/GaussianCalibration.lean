module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tue Do, Daniel Alabi, "Diffusion
   Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs",
   arXiv:2610.28991 (v1), https://arxiv.org/abs/2610.28991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28991.RenyiAndGDP

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Analytic Gaussian Calibration, RDP-to-DP Conversion, and Privacy Profile

This module formalizes the differential-privacy conversion and exact analytic Gaussian
calibration results of Section 4 (`\label{sec:renyi-dp}`, Eq. `\label{eq:zcdpconversion}`,
Eq. `\label{eq:profile}`) of *Diffusion Sensitivity Geometry and Strong Duality for Optimal
Privacy-Utility Tradeoffs* (`arXiv:2610.28991v1`), under standard Lean axioms:

1. **Mironov RDP-to-DP conversion and optimal zCDP-to-DP conversion
   (`\label{eq:zcdpconversion}`)**:
   - One-sided and symmetric RDP-to-DP conversion `measureReal_le_exp_mul_add_of_renyiDiv_le`
     and `isApproxDP_of_isRenyiDP` yielding $(\varepsilon_\alpha + \log(1/\delta)/(\alpha - 1),
     \delta)$-DP for $\alpha > 1$ and $0 < \delta < 1$.
   - Exact infimum evaluation `sInf_zcdp_to_dp_conversion` over $\alpha > 1$ showing
     $\inf_{\alpha > 1} (\tfrac{\alpha}{2}\rho_* + \tfrac{\log(1/\delta)}{\alpha - 1}) =
     \tfrac{\rho_*}{2} + \sqrt{2 \rho_* \log(1/\delta)}$, plus `isApproxDP_of_isZCDP` and
     `idealDenoiserMechanism` corollaries.
2. **Gaussian log-likelihood ratio (LLR) laws and tail formulas**:
   - Pushforward distributions `map_llr_multivariateGaussian_left` ($\mathcal{N}(q/2, q)$) and
     `map_llr_multivariateGaussian_right` ($\mathcal{N}(-q/2, q)$) for
     $q = s^{\mathsf{T}} S^{-1} s$.
   - Exact upper-tail probabilities `measureReal_llr_gt_multivariateGaussian_left` and
     `measureReal_llr_gt_multivariateGaussian_right` in terms of the standard normal CDF $\Phi$.
3. **Balle–Wang analytic privacy profile (`\label{eq:profile}`) and inverse**:
   - Definition `gaussianPrivacyProfile`, derivative `hasDerivAt_gaussianPrivacyProfile`,
     continuity `continuousWithinAt_gaussianPrivacyProfile_zero` and
     `continuousOn_gaussianPrivacyProfile` for $\varepsilon \ge 0$, strict monotonicity
     `strictMonoOn_gaussianPrivacyProfile`, asymptotic limit
     `tendsto_gaussianPrivacyProfile_atTop`, and analytic inverse `gaussianPrivacyProfileInv`
     with `gaussianPrivacyProfile_le_iff_le_inv`.
4. **Neyman–Pearson exact $(\varepsilon, \delta)$-DP calibration and pure-DP impossibility**:
   - Exact worst-case event bound `measureReal_sub_exp_mul_le_gaussianPrivacyProfile` and pairwise
     equivalence `isApproxIndistinguishable_multivariateGaussian_iff`.
   - Mechanism equivalence `isApproxDP_gaussianMechanism_iff`
     ($\rho_* \le h_\varepsilon^{-1}(\delta)$) and instantiations for `idealDenoiserMechanism`.
   - Pure-DP ($\delta = 0$) impossibility `not_isApproxIndistinguishable_multivariateGaussian_zero`,
     `not_isApproxDP_gaussianMechanism_zero`, and
     `not_isApproxDP_idealDenoiserMechanism_addRemove_zero`.

## Main declarations

* `Papers.«arxiv-2610.28991».measureReal_le_exp_mul_add_of_renyiDiv_le`,
  `Papers.«arxiv-2610.28991».isApproxDP_of_isRenyiDP`,
  `Papers.«arxiv-2610.28991».sInf_zcdp_to_dp_conversion`,
  `Papers.«arxiv-2610.28991».isApproxDP_of_isZCDP`,
  `Papers.«arxiv-2610.28991».isApproxDP_idealDenoiserMechanism_addRemove_of_zcdp`.
* `Papers.«arxiv-2610.28991».map_llr_multivariateGaussian_left`,
  `Papers.«arxiv-2610.28991».map_llr_multivariateGaussian_right`,
  `Papers.«arxiv-2610.28991».measureReal_llr_gt_multivariateGaussian_left`,
  `Papers.«arxiv-2610.28991».measureReal_llr_gt_multivariateGaussian_right`.
* `Papers.«arxiv-2610.28991».gaussianPrivacyProfile`,
  `Papers.«arxiv-2610.28991».hasDerivAt_gaussianPrivacyProfile`,
  `Papers.«arxiv-2610.28991».continuousWithinAt_gaussianPrivacyProfile_zero`,
  `Papers.«arxiv-2610.28991».continuousOn_gaussianPrivacyProfile`,
  `Papers.«arxiv-2610.28991».strictMonoOn_gaussianPrivacyProfile`,
  `Papers.«arxiv-2610.28991».tendsto_gaussianPrivacyProfile_atTop`,
  `Papers.«arxiv-2610.28991».gaussianPrivacyProfileInv`,
  `Papers.«arxiv-2610.28991».gaussianPrivacyProfile_le_iff_le_inv`.
* `Papers.«arxiv-2610.28991».measureReal_sub_exp_mul_le_gaussianPrivacyProfile`,
  `Papers.«arxiv-2610.28991».isApproxIndistinguishable_multivariateGaussian_iff`,
  `Papers.«arxiv-2610.28991».isApproxDP_gaussianMechanism_iff`,
  `Papers.«arxiv-2610.28991».isApproxDP_idealDenoiserMechanism_addRemove_iff`,
  `Papers.«arxiv-2610.28991».not_isApproxIndistinguishable_multivariateGaussian_zero`,
  `Papers.«arxiv-2610.28991».not_isApproxDP_gaussianMechanism_zero`.

## Source correspondence

* Section 4 (`\label{sec:renyi-dp}`): Mironov RDP-to-DP, `\label{eq:zcdpconversion}`, Gaussian LLR
  laws, Balle–Wang profile `\label{eq:profile}`, exact $(\varepsilon, \delta)$-DP calibration, and
  pure-DP impossibility.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2610_28991

/-! ### 1. Mironov RDP-to-DP and optimal zCDP-to-DP conversion (`\label{eq:zcdpconversion}`) -/

section RDPAndZCDPConversion

variable {d : ℕ}

/-- **One-sided Mironov RDP-to-DP bound**: if probability measures `P, Q` satisfy
$D_\alpha(P \Vert Q) \le \varepsilon_\alpha$ for $\alpha > 1$ and $\varepsilon_\alpha \ge 0$, then
for every $\delta > 0$ and measurable event $E$,
$P(E) \le e^{\varepsilon_\alpha + \log(1/\delta)/(\alpha - 1)} Q(E) + \delta$. -/
theorem measureReal_le_exp_mul_add_of_renyiDiv_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε_α δ : ℝ} (hα : 1 < α) (hε_α : 0 ≤ ε_α) (hδ0 : 0 < δ)
    (hdiv : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε_α)
    {E : Set Ω} (hE : MeasurableSet E) :
    P.real E ≤ Real.exp (ε_α + Real.log (1 / δ) / (α - 1)) * Q.real E + δ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hac : P ≪ Q := by
    by_contra hnac
    have htop : renyiDiv (ENNReal.ofReal α) P Q = ∞ := by
      rw [renyiDiv_ofReal hα0 hα.ne', hellingerIntegral_of_one_lt_of_not_ac hα hnac,
        ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hα1), EReal.toENNReal_top]
    rw [htop] at hdiv
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hdiv)
  have hH_le : hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε_α)) := by
    have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
    have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
      hα.ne' (by simpa [hα0.le] using congrArg ENNReal.toReal h)
    have hexp := exp_mul_renyiDiv (μ := P) (ν := Q) h0 h1 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hα0.le] at hexp
    rw [← hexp]
    have hmul : (((α - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) P Q : EReal)) ≤
        ((α - 1 : ℝ) : EReal) * ((ENNReal.ofReal ε_α : ℝ≥0∞) : EReal) :=
      mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hdiv)
        (EReal.coe_nonneg.mpr hα1.le)
    have hcoe : ((α - 1 : ℝ) : EReal) * ((ENNReal.ofReal ε_α : ℝ≥0∞) : EReal) =
        (((α - 1) * ε_α : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hε_α, ← EReal.coe_mul]
    rw [hcoe] at hmul
    exact (EReal.exp_monotone hmul).trans_eq (EReal.exp_coe _)
  have hH_int : ∫⁻ x, P.rnDeriv Q x ^ α ∂Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε_α)) := by
    rwa [← hellingerIntegral_of_one_lt_of_ac hα hac]
  let ε : ℝ := ε_α + Real.log (1 / δ) / (α - 1)
  let M : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  have hM_pos : 0 < M := ENNReal.ofReal_pos.mpr (Real.exp_pos ε)
  have hM_ne_top : M ≠ ∞ := ENNReal.ofReal_ne_top
  let B : Set Ω := {x | M < P.rnDeriv Q x}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (Measure.measurable_rnDeriv P Q)
  have hP_Bc : P (E ∩ Bᶜ) ≤ M * Q E := by
    rw [← Measure.setLIntegral_rnDeriv' hac (hE.inter hB.compl)]
    calc ∫⁻ x in E ∩ Bᶜ, P.rnDeriv Q x ∂Q
        ≤ ∫⁻ _ in E ∩ Bᶜ, M ∂Q := setLIntegral_mono_ae aemeasurable_const
          (ae_of_all Q fun x hx ↦ not_lt.mp (show ¬ (M < P.rnDeriv Q x) from hx.2))
      _ = M * Q (E ∩ Bᶜ) := by simp
      _ ≤ M * Q E := mul_le_mul_right (measure_mono Set.inter_subset_left) M
  have hpt_B : ∀ x ∈ B, M ^ (α - 1) * P.rnDeriv Q x ≤ P.rnDeriv Q x ^ α := fun x hx ↦ by
    have hpow : M ^ (α - 1) ≤ P.rnDeriv Q x ^ (α - 1) := ENNReal.rpow_le_rpow hx.le hα1.le
    rcases eq_or_ne (P.rnDeriv Q x) ∞ with hx_top | hx_top
    · rw [hx_top, ENNReal.top_rpow_of_pos hα0,
        ENNReal.mul_top (ENNReal.rpow_pos hM_pos hM_ne_top).ne']
    · calc M ^ (α - 1) * P.rnDeriv Q x
          ≤ P.rnDeriv Q x ^ (α - 1) * P.rnDeriv Q x := mul_le_mul_left hpow _
        _ = P.rnDeriv Q x ^ (α - 1) * P.rnDeriv Q x ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = P.rnDeriv Q x ^ ((α - 1) + 1) :=
            (ENNReal.rpow_add _ _ (hM_pos.trans hx).ne' hx_top).symm
        _ = P.rnDeriv Q x ^ α := by ring_nf
  have hM_pow : M ^ (α - 1) =
      ENNReal.ofReal (Real.exp ((α - 1) * ε_α)) * ENNReal.ofReal (1 / δ) := by
    have hexp_mul : Real.exp ε ^ (α - 1) = Real.exp ((α - 1) * ε_α) * (1 / δ) := by
      rw [← Real.exp_mul, mul_comm ε (α - 1)]
      have harg : (α - 1) * ε = (α - 1) * ε_α + Real.log (1 / δ) := by
        dsimp [ε]; field_simp [hα1.ne']
      rw [harg, Real.exp_add, Real.exp_log (one_div_pos.mpr hδ0)]
    dsimp only [M]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), hexp_mul,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hP_B_mul : M ^ (α - 1) * P B ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε_α)) := by
    rw [← Measure.setLIntegral_rnDeriv' hac hB,
      ← lintegral_const_mul _ (Measure.measurable_rnDeriv P Q)]
    calc ∫⁻ x in B, M ^ (α - 1) * P.rnDeriv Q x ∂Q
        ≤ ∫⁻ x in B, P.rnDeriv Q x ^ α ∂Q := setLIntegral_mono_ae
          ((Measure.measurable_rnDeriv P Q).pow_const α).aemeasurable
          (ae_of_all Q fun x hx ↦ hpt_B x hx)
      _ ≤ ∫⁻ x, P.rnDeriv Q x ^ α ∂Q := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε_α)) := hH_int
  have hP_B : P B ≤ ENNReal.ofReal δ := by
    let c := ENNReal.ofReal (Real.exp ((α - 1) * ε_α))
    rw [hM_pow, mul_assoc] at hP_B_mul
    have hmul_le : ENNReal.ofReal (1 / δ) * P B ≤ 1 :=
      (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top).mp (by simpa using hP_B_mul)
    calc P B = (ENNReal.ofReal (1 / δ))⁻¹ * (ENNReal.ofReal (1 / δ) * P B) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hδ0)).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (1 / δ))⁻¹ * 1 := mul_le_mul_right hmul_le _
      _ = ENNReal.ofReal δ := by rw [mul_one, one_div, ENNReal.ofReal_inv_of_pos hδ0, inv_inv]
  have hP_E : P E ≤ M * Q E + ENNReal.ofReal δ := by
    calc P E = P (E \ B) + P (E ∩ B) := by
          rw [add_comm]; exact (measure_inter_add_sdiff E hB).symm
      _ ≤ P (E ∩ Bᶜ) + P B := add_le_add (by rfl) (measure_mono Set.inter_subset_right)
      _ ≤ M * Q E + ENNReal.ofReal δ := add_le_add hP_Bc hP_B
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hM_ne_top (measure_ne_top Q E), ENNReal.ofReal_ne_top⟩) hP_E
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hM_ne_top (measure_ne_top Q E)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le,
    ENNReal.toReal_ofReal hδ0.le] at hreal
  exact hreal

/-- **Symmetric Mironov RDP-to-DP conversion (`L213`)**: if `IsRenyiDP M adj α ε_α` with
symmetric adjacency `adj`, `1 < α`, `0 ≤ ε_α`, and `0 < δ`, then `M` satisfies
$(\varepsilon_\alpha + \log(1/\delta)/(\alpha - 1), \delta)$-approximate DP. -/
theorem isApproxDP_of_isRenyiDP {𝒟 Ω : Type*} [MeasurableSpace Ω]
    {M : 𝒟 → Measure Ω} {adj : 𝒟 → 𝒟 → Prop} (hadj : ∀ D D', adj D D' → adj D' D)
    {α ε_α δ : ℝ} (hRDP : IsRenyiDP M adj α ε_α) (hα : 1 < α) (hε_α : 0 ≤ ε_α)
    (hδ0 : 0 < δ) (hM : ∀ D, IsProbabilityMeasure (M D)) :
    IsApproxDP M adj (ε_α + Real.log (1 / δ) / (α - 1)) δ := by
  rw [isApproxDP_iff]
  intro D D' hDD'
  have : IsProbabilityMeasure (M D) := hM D
  have : IsProbabilityMeasure (M D') := hM D'
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  exact ⟨measureReal_le_exp_mul_add_of_renyiDiv_le hα hε_α hδ0 (hRDP D D' hDD') hE,
    measureReal_le_exp_mul_add_of_renyiDiv_le hα hε_α hδ0
      (hRDP D' D (hadj D D' hDD')) hE⟩

private lemma zcdp_optimal_alpha_identity {ρ_star L : ℝ} (hρ : 0 < ρ_star) (hL : 0 < L) :
    let α₀ : ℝ := 1 + Real.sqrt (2 * L / ρ_star)
    1 < α₀ ∧ (ρ_star / 2) * α₀ + L / (α₀ - 1) = ρ_star / 2 + Real.sqrt (2 * ρ_star * L) := by
  intro α₀
  have hα₀ : 1 < α₀ := by
    dsimp [α₀]; linarith [Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hL) hρ)]
  have hα₀1 : 0 < α₀ - 1 := sub_pos.mpr hα₀
  have hsub : α₀ - 1 = Real.sqrt (2 * L / ρ_star) := by dsimp [α₀]; ring
  have hsq : (α₀ - 1) ^ 2 = 2 * L / ρ_star := by rw [hsub, Real.sq_sqrt (by positivity)]
  have hterm1 : (α₀ - 1) * (ρ_star / 2) = Real.sqrt (2 * ρ_star * L) / 2 := by
    rw [hsub]
    have h1 : Real.sqrt (2 * L / ρ_star) * (ρ_star / 2) =
        Real.sqrt ((2 * L / ρ_star) * (ρ_star / 2) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h2 : (2 * L / ρ_star) * (ρ_star / 2) ^ 2 = (2 * ρ_star * L) / 4 := by
      field_simp [hρ.ne']; ring
    rw [h1, h2, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hterm2 : L / (α₀ - 1) = Real.sqrt (2 * ρ_star * L) / 2 := by
    have hmul : (α₀ - 1) * (ρ_star / 2) * (α₀ - 1) = L := by
      calc (α₀ - 1) * (ρ_star / 2) * (α₀ - 1) = (α₀ - 1) ^ 2 * (ρ_star / 2) := by ring
        _ = (2 * L / ρ_star) * (ρ_star / 2) := by rw [hsq]
        _ = L := by field_simp [hρ.ne']
    rw [← hterm1]; field_simp [hα₀1.ne']; linarith
  refine ⟨hα₀, ?_⟩
  calc (ρ_star / 2) * α₀ + L / (α₀ - 1)
      = ρ_star / 2 + (α₀ - 1) * (ρ_star / 2) + L / (α₀ - 1) := by ring
    _ = ρ_star / 2 + Real.sqrt (2 * ρ_star * L) := by rw [hterm1, hterm2]; ring

/-- **Optimal zCDP-to-DP conversion identity (`\label{eq:zcdpconversion}`)**:
$\inf_{\alpha > 1} \bigl(\frac{\alpha}{2}\rho_* + \frac{\log(1/\delta)}{\alpha - 1}\bigr) =
\frac{\rho_*}{2} + \sqrt{2 \rho_* \log(1/\delta)}$ for $\rho_* \ge 0$ and $0 < \delta < 1$. -/
theorem sInf_zcdp_to_dp_conversion {ρ_star δ : ℝ} (hρ : 0 ≤ ρ_star) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    sInf {r : ℝ | ∃ α : ℝ, 1 < α ∧ r = (α / 2) * ρ_star + Real.log (1 / δ) / (α - 1)} =
      ρ_star / 2 + Real.sqrt (2 * ρ_star * Real.log (1 / δ)) := by
  let L : ℝ := Real.log (1 / δ)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp only [zero_div, mul_zero, zero_mul, Real.sqrt_zero, add_zero]
    let S₀ : Set ℝ := {r : ℝ | ∃ α : ℝ, 1 < α ∧ r = 0 + L / (α - 1)}
    have hS₀_ne : S₀.Nonempty := ⟨0 + L, 2, one_lt_two, by norm_num⟩
    have hlower₀ : ∀ r ∈ S₀, 0 ≤ r := by
      rintro _ ⟨α, hα, rfl⟩
      have hα1 : 0 < α - 1 := sub_pos.mpr hα
      have : 0 ≤ L / (α - 1) := div_nonneg hL_pos.le hα1.le
      linarith
    refine le_antisymm ?_ (le_csInf hS₀_ne hlower₀)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let α : ℝ := 1 + L / ε
    have hα : 1 < α := by dsimp [α]; linarith [div_pos hL_pos hε]
    have heval : 0 + L / (α - 1) = ε := by
      dsimp [α]; field_simp [hε.ne', hL_pos.ne']; ring
    exact (csInf_le ⟨0, hlower₀⟩ ⟨α, hα, rfl⟩).trans_eq heval
  · let S : Set ℝ := {r : ℝ | ∃ α : ℝ, 1 < α ∧ r = (α / 2) * ρ_star + L / (α - 1)}
    have hS_ne : S.Nonempty := ⟨ρ_star + L, 2, one_lt_two, by norm_num⟩
    have hlower : ∀ r ∈ S, ρ_star / 2 + Real.sqrt (2 * ρ_star * L) ≤ r := by
      rintro _ ⟨α, hα, rfl⟩
      have hα1 : 0 < α - 1 := sub_pos.mpr hα
      let a : ℝ := (α - 1) * (ρ_star / 2)
      let b : ℝ := L / (α - 1)
      have ha : 0 ≤ a := mul_nonneg hα1.le (by positivity)
      have hb : 0 ≤ b := div_nonneg hL_pos.le hα1.le
      have hab : Real.sqrt (2 * ρ_star * L) = 2 * Real.sqrt (a * b) := by
        have hmul : a * b = (2 * ρ_star * L) / 4 := by dsimp [a, b]; field_simp [hα1.ne']; ring
        rw [hmul, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; ring
      have hamgm : 2 * Real.sqrt (a * b) ≤ a + b := by
        have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
        have hsr : (Real.sqrt a - Real.sqrt b) ^ 2 = a - 2 * (Real.sqrt a * Real.sqrt b) + b := by
          rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
        rw [Real.sqrt_mul ha b]
        linarith
      have hid : (α / 2) * ρ_star + L / (α - 1) = ρ_star / 2 + (a + b) := by dsimp [a, b]; ring
      linarith
    refine le_antisymm ?_ (le_csInf hS_ne hlower)
    obtain ⟨hα₀, heval⟩ := zcdp_optimal_alpha_identity hρ_pos hL_pos
    exact csInf_le ⟨ρ_star / 2 + Real.sqrt (2 * ρ_star * L), hlower⟩
      ⟨1 + Real.sqrt (2 * L / ρ_star), hα₀, by linarith⟩

/-- **zCDP-to-DP conversion (`\label{eq:zcdpconversion}`)**: a `(ρ_star / 2)`-zCDP mechanism on
probability measures with symmetric adjacency satisfies
$(\rho_*/2 + \sqrt{2 \rho_* \log(1/\delta)}, \delta)$-DP for $0 < \delta < 1$. -/
theorem isApproxDP_of_isZCDP {𝒟 Ω : Type*} [MeasurableSpace Ω]
    {M : 𝒟 → Measure Ω} {adj : 𝒟 → 𝒟 → Prop} (hadj : ∀ D D', adj D D' → adj D' D)
    {ρ_star δ : ℝ} (hZCDP : IsZCDP M adj (ρ_star / 2)) (hρ : 0 ≤ ρ_star)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : ∀ D, IsProbabilityMeasure (M D)) :
    IsApproxDP M adj (ρ_star / 2 + Real.sqrt (2 * ρ_star * Real.log (1 / δ))) δ := by
  let L : ℝ := Real.log (1 / δ)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp only [zero_div, mul_zero, zero_mul, Real.sqrt_zero, add_zero]
    rw [isApproxDP_iff]
    intro D D' hDD'
    have : IsProbabilityMeasure (M D) := hM D
    have : IsProbabilityMeasure (M D') := hM D'
    rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    have hseq : ∀ n : ℕ,
        (M D).real E ≤ Real.exp (L / ((n : ℝ) + 1)) * (M D').real E + δ ∧
        (M D').real E ≤ Real.exp (L / ((n : ℝ) + 1)) * (M D).real E + δ := fun n ↦ by
      have hα : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hRDP := hZCDP ((n : ℝ) + 2) hα
      simp only [zero_div, zero_mul] at hRDP
      have hDP := isApproxDP_of_isRenyiDP hadj hRDP hα le_rfl hδ0 hM
      have heq : (0 + L / ((n : ℝ) + 2 - 1)) = L / ((n : ℝ) + 1) := by ring
      have hreal := (hDP D D' hDD').approxIndistinguishableReal hE
      rw [heq] at hreal
      exact hreal
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (L / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ L / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (Real.continuous_exp.continuousAt.tendsto.comp hdiv).trans (by simp)
    refine ⟨?_, ?_⟩
    · have hb : Tendsto (fun n : ℕ ↦ Real.exp (L / ((n : ℝ) + 1)) * (M D').real E + δ)
          atTop (𝓝 (Real.exp 0 * (M D').real E + δ)) := by
        simpa using (hlim.mul_const _).add_const δ
      exact ge_of_tendsto hb (Eventually.of_forall fun n ↦ (hseq n).1)
    · have hb : Tendsto (fun n : ℕ ↦ Real.exp (L / ((n : ℝ) + 1)) * (M D).real E + δ)
          atTop (𝓝 (Real.exp 0 * (M D).real E + δ)) := by
        simpa using (hlim.mul_const _).add_const δ
      exact ge_of_tendsto hb (Eventually.of_forall fun n ↦ (hseq n).2)
  · obtain ⟨hα₀, heval⟩ := zcdp_optimal_alpha_identity hρ_pos hL_pos
    let α₀ : ℝ := 1 + Real.sqrt (2 * L / ρ_star)
    have hε_nn : 0 ≤ (ρ_star / 2) * α₀ :=
      mul_nonneg (by positivity) (zero_lt_one.trans hα₀).le
    have hDP := isApproxDP_of_isRenyiDP hadj (hZCDP α₀ hα₀) hα₀ hε_nn hδ0 hM
    rw [heval] at hDP
    exact hDP

/-- zCDP-to-DP conversion corollary for `idealDenoiserMechanism` under add/remove adjacency. -/
theorem isApproxDP_idealDenoiserMechanism_addRemove_of_zcdp (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ρ_star := rhoStar S (addRemoveSensitivitySet σ g K)
    IsApproxDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K)
      (ρ_star / 2 + Real.sqrt (2 * ρ_star * Real.log (1 / δ))) δ := by
  dsimp only
  have hZCDP := (isZCDP_idealDenoiserMechanism_addRemove_iff σ g hK hS
    (div_nonneg (rhoStar_nonneg hS.posSemidef _) (by norm_num))).mpr le_rfl
  exact isApproxDP_of_isZCDP (addRemoveAdjacent_symm K).symm hZCDP
    (rhoStar_nonneg hS.posSemidef _) hδ0 hδ1
    (fun x ↦ show IsProbabilityMeasure (multivariateGaussian (posteriorMean σ g x) S) from
      inferInstance)

end RDPAndZCDPConversion

/-! ### 2. Gaussian log-likelihood ratio laws (`L219–222`) -/

section GaussianLLR

variable {d : ℕ}

private lemma inner_inv_comm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, S⁻¹.toEuclideanLin v⟫ = ⟪v, S⁻¹.toEuclideanLin u⟫ := by
  have hadj : LinearMap.adjoint S⁻¹.toEuclideanLin = S⁻¹.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS.inv.isHermitian.eq]
  conv_lhs => rw [← hadj, LinearMap.adjoint_inner_right]
  exact real_inner_comm _ _

private lemma inner_inv_pos_of_ne_zero {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    0 < ⟪s, S⁻¹.toEuclideanLin s⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ s,
    dotProduct_comm]
  have hs_lp : s.ofLp ≠ 0 := fun h ↦ hs (WithLp.ofLp_injective 2 h)
  simpa [Matrix.toLin'_apply] using hS.inv.dotProduct_mulVec_pos hs_lp

private lemma llr_multivariateGaussian_ae_linear {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (s : EuclideanSpace ℝ (Fin d)) :
    let q : ℝ := ⟪s, S⁻¹.toEuclideanLin s⟫
    llr (multivariateGaussian s S) (multivariateGaussian 0 S) =ᵐ[volume]
      fun x ↦ ⟪S⁻¹.toEuclideanLin s, x⟫ - q / 2 := by
  intro q
  filter_upwards [llr_multivariateGaussian_ae_volume s (0 : EuclideanSpace ℝ (Fin d)) hS hS]
    with x hx
  rw [hx, div_self hS.det_pos.ne', Real.log_one, zero_sub, sub_zero, map_sub,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_inv_comm hS x s]
  dsimp [q]
  rw [inner_inv_comm hS s x, real_inner_comm x (S⁻¹.toEuclideanLin s)]
  ring

private lemma map_linear_shift_multivariateGaussian {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (m s : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ) :
    (multivariateGaussian m S).map (fun x ↦ ⟪S⁻¹.toEuclideanLin s, x⟫ + c₀) =
      gaussianReal (⟪S⁻¹.toEuclideanLin s, m⟫ + c₀)
        (Real.toNNReal ⟪s, S⁻¹.toEuclideanLin s⟫) := by
  let v : EuclideanSpace ℝ (Fin d) := S⁻¹.toEuclideanLin s
  let L : Matrix Unit (Fin d) ℝ := Matrix.of fun _ i ↦ v i
  let c : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ c₀)
  have hL_apply : ∀ x : EuclideanSpace ℝ (Fin d), (L.toEuclideanLin x) () = ⟪v, x⟫ := fun x ↦ by
    rw [Matrix.ofLp_toLpLin (p := 2) (q := 2) L x, Matrix.toLin'_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, star_trivial, L]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v.ofLp i) (x.ofLp i)
  have hL_cov : L * S * L.transpose = ⟪s, S⁻¹.toEuclideanLin s⟫ • (1 : Matrix Unit Unit ℝ) := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, L]
    have hmul : ⟪v, S.toEuclideanLin v⟫ = ⟪s, S⁻¹.toEuclideanLin s⟫ := by
      have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
      have hSv : S.toEuclideanLin v = s := by
        ext i
        have hm1 := Matrix.ofLp_toLpLin (p := 2) (q := 2) S v
        have hm2 := Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ s
        change (S.toEuclideanLin v).ofLp i = s.ofLp i
        rw [hm1, Matrix.toLin'_apply, hm2, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hSS,
          Matrix.one_mulVec]
      rw [hSv]; exact real_inner_comm _ _
    rw [← hmul, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toLpLin (p := 2) (q := 2) S v, Matrix.toLin'_apply]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let e : EuclideanSpace ℝ Unit ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Unit → ℝ)).symm.trans (MeasurableEquiv.funUnique Unit ℝ)
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫ + c₀) =
      e ∘ (fun x ↦ L.toEuclideanLin x + c) := by
    ext x
    change ⟪v, x⟫ + c₀ = (L.toEuclideanLin x + c).ofLp ()
    simp [hL_apply, c]
  let q : ℝ := ⟪s, S⁻¹.toEuclideanLin s⟫
  have hq_nn : 0 ≤ q := by
    by_cases hs : s = 0
    · subst hs; simp [q]
    · exact (inner_inv_pos_of_ne_zero hS hs).le
  have he_gauss : ∀ a : EuclideanSpace ℝ Unit,
      (multivariateGaussian a (q • (1 : Matrix Unit Unit ℝ))).map e =
        gaussianReal (a ()) (Real.toNNReal q) := fun a ↦ by
    have hsmul : (multivariateGaussian (0 : EuclideanSpace ℝ Unit) (1 : Matrix Unit Unit ℝ)).map
        (fun z ↦ a + Real.sqrt q • z) =
        multivariateGaussian a (q • (1 : Matrix Unit Unit ℝ)) := by
      simpa [Real.sq_sqrt hq_nn] using map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ Unit) Matrix.PosSemidef.one a (Real.sqrt q)
    have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ Unit) (1 : Matrix Unit Unit ℝ)).map e =
        gaussianReal 0 1 := by
      rw [multivariateGaussian_one_eq_map_pi 0]
      have hcoe : (⇑(MeasurableEquiv.toLp 2 (Unit → ℝ))) = WithLp.toLp 2 := rfl
      rw [← hcoe, Measure.map_map e.measurable (MeasurableEquiv.toLp 2 (Unit → ℝ)).measurable]
      have hcomp2 : (e ∘ ⇑(MeasurableEquiv.toLp 2 (Unit → ℝ))) = fun f : Unit → ℝ ↦ f () := by
        ext f; rfl
      rw [hcomp2]
      exact (MeasureTheory.measurePreserving_funUnique (gaussianReal 0 1) Unit).map_eq
    have haff : e ∘ (fun z : EuclideanSpace ℝ Unit ↦ a + Real.sqrt q • z) =
        (fun t : ℝ ↦ a () + Real.sqrt q * t) ∘ e := by
      ext z
      change (a + Real.sqrt q • z).ofLp () = a () + Real.sqrt q * z.ofLp ()
      simp
    rw [← hsmul, Measure.map_map e.measurable (by fun_prop), haff,
      ← Measure.map_map (by fun_prop) e.measurable, h1, gaussianReal_map_const_add_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [Real.sq_sqrt hq_nn, Real.coe_toNNReal q hq_nn]
  rw [hcomp, ← Measure.map_map e.measurable (by fun_prop),
    map_affine_multivariateGaussian m hS.posSemidef L c, hL_cov, he_gauss]
  simp [hL_apply, c, v, q]

/-- **Gaussian LLR law under the numerator (`L219–220`)**: for `S.PosDef`,
$P = \mathcal{N}(s, S)$, $Q = \mathcal{N}(0, S)$, and $q = s^{\mathsf{T}} S^{-1} s$,
`P.map (llr P Q) = gaussianReal (q / 2) (Real.toNNReal q)`. -/
theorem map_llr_multivariateGaussian_left {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (s : EuclideanSpace ℝ (Fin d)) :
    let P := multivariateGaussian s S
    let Q := multivariateGaussian 0 S
    let q := ⟪s, S⁻¹.toEuclideanLin s⟫
    P.map (llr P Q) = gaussianReal (q / 2) (Real.toNNReal q) := by
  intro P Q q
  have hae : llr P Q =ᵐ[P] fun x ↦ ⟪S⁻¹.toEuclideanLin s, x⟫ + (-(q / 2)) := by
    filter_upwards [(multivariateGaussian_absolutelyContinuous_volume s hS).ae_le
      (llr_multivariateGaussian_ae_linear hS s)] with x hx
    rw [hx, sub_eq_add_neg]
  rw [Measure.map_congr hae, map_linear_shift_multivariateGaussian hS s s (-(q / 2)),
    real_inner_comm]
  dsimp [q]
  ring_nf

/-- **Gaussian LLR law under the denominator (`L219–220`)**: for `S.PosDef`,
$P = \mathcal{N}(s, S)$, $Q = \mathcal{N}(0, S)$, and $q = s^{\mathsf{T}} S^{-1} s$,
`Q.map (llr P Q) = gaussianReal (-q / 2) (Real.toNNReal q)`. -/
theorem map_llr_multivariateGaussian_right {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (s : EuclideanSpace ℝ (Fin d)) :
    let P := multivariateGaussian s S
    let Q := multivariateGaussian 0 S
    let q := ⟪s, S⁻¹.toEuclideanLin s⟫
    Q.map (llr P Q) = gaussianReal (-q / 2) (Real.toNNReal q) := by
  intro P Q q
  have hae : llr P Q =ᵐ[Q] fun x ↦ ⟪S⁻¹.toEuclideanLin s, x⟫ + (-(q / 2)) := by
    filter_upwards [(multivariateGaussian_absolutelyContinuous_volume 0 hS).ae_le
      (llr_multivariateGaussian_ae_linear hS s)] with x hx
    rw [hx, sub_eq_add_neg]
  rw [Measure.map_congr hae, map_linear_shift_multivariateGaussian hS 0 s (-(q / 2))]
  simp [q, neg_div]

/-- **Exact LLR upper tail under the numerator (`L221–222`)**: for `q > 0`,
$P(\Lambda > \varepsilon) = \Phi(\sqrt{q}/2 - \varepsilon/\sqrt{q})$. -/
theorem measureReal_llr_gt_multivariateGaussian_left {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {s : EuclideanSpace ℝ (Fin d)}
    (hq : 0 < ⟪s, S⁻¹.toEuclideanLin s⟫) (ε : ℝ) :
    let P := multivariateGaussian s S
    let Q := multivariateGaussian 0 S
    let q := ⟪s, S⁻¹.toEuclideanLin s⟫
    P.real {x | ε < llr P Q x} =
      cdf (gaussianReal 0 1) (Real.sqrt q / 2 - ε / Real.sqrt q) := by
  intro P Q q
  have hv : Real.toNNReal q ≠ 0 := (Real.toNNReal_pos.mpr hq).ne'
  change P.real ((llr P Q) ⁻¹' Set.Ioi ε) = _
  rw [← map_measureReal_apply (measurable_llr P Q) measurableSet_Ioi,
    map_llr_multivariateGaussian_left hS s, measureReal_Ioi_gaussianReal_eq_cdf (q / 2) hv ε,
    Real.coe_toNNReal q hq.le]
  congr 1
  have hsq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq.le).symm
  rw [show (q / 2 - ε) / Real.sqrt q = (Real.sqrt q * Real.sqrt q / 2 - ε) / Real.sqrt q by
    rw [← hsq]]
  field_simp [(Real.sqrt_pos.mpr hq).ne']

/-- **Exact LLR upper tail under the denominator (`L221–222`)**: for `q > 0`,
$Q(\Lambda > \varepsilon) = \Phi(-\sqrt{q}/2 - \varepsilon/\sqrt{q})$. -/
theorem measureReal_llr_gt_multivariateGaussian_right {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {s : EuclideanSpace ℝ (Fin d)}
    (hq : 0 < ⟪s, S⁻¹.toEuclideanLin s⟫) (ε : ℝ) :
    let P := multivariateGaussian s S
    let Q := multivariateGaussian 0 S
    let q := ⟪s, S⁻¹.toEuclideanLin s⟫
    Q.real {x | ε < llr P Q x} =
      cdf (gaussianReal 0 1) (-Real.sqrt q / 2 - ε / Real.sqrt q) := by
  intro P Q q
  have hv : Real.toNNReal q ≠ 0 := (Real.toNNReal_pos.mpr hq).ne'
  change Q.real ((llr P Q) ⁻¹' Set.Ioi ε) = _
  rw [← map_measureReal_apply (measurable_llr P Q) measurableSet_Ioi,
    map_llr_multivariateGaussian_right hS s, measureReal_Ioi_gaussianReal_eq_cdf (-q / 2) hv ε,
    Real.coe_toNNReal q hq.le]
  congr 1
  have hsq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq.le).symm
  rw [show (-q / 2 - ε) / Real.sqrt q =
    (-(Real.sqrt q * Real.sqrt q) / 2 - ε) / Real.sqrt q by rw [← hsq]]
  field_simp [(Real.sqrt_pos.mpr hq).ne']

end GaussianLLR

/-! ### 3. Balle–Wang privacy profile and analytic inverse (`\label{eq:profile}`) -/

section PrivacyProfile

/-- **Balle–Wang Gaussian privacy profile (`\label{eq:profile}`)**:
$h_\varepsilon(q) = \Phi(\sqrt{q}/2 - \varepsilon/\sqrt{q}) -
e^\varepsilon \Phi(-\sqrt{q}/2 - \varepsilon/\sqrt{q})$ for $q > 0$, and $h_\varepsilon(q) = 0$
for $q \le 0$. -/
noncomputable def gaussianPrivacyProfile (ε q : ℝ) : ℝ :=
  if q ≤ 0 then 0
  else cdf (gaussianReal 0 1) (Real.sqrt q / 2 - ε / Real.sqrt q) -
    Real.exp ε * cdf (gaussianReal 0 1) (-Real.sqrt q / 2 - ε / Real.sqrt q)

/-- Definitional unfolding of `gaussianPrivacyProfile`. -/
lemma gaussianPrivacyProfile_def (ε q : ℝ) :
    gaussianPrivacyProfile ε q =
      if q ≤ 0 then 0
      else cdf (gaussianReal 0 1) (Real.sqrt q / 2 - ε / Real.sqrt q) -
        Real.exp ε * cdf (gaussianReal 0 1) (-Real.sqrt q / 2 - ε / Real.sqrt q) := (rfl)

/-- Evaluation of `gaussianPrivacyProfile` for `q ≤ 0`. -/
@[simp, grind =]
lemma gaussianPrivacyProfile_nonpos (ε : ℝ) {q : ℝ} (hq : q ≤ 0) :
    gaussianPrivacyProfile ε q = 0 := by
  rw [gaussianPrivacyProfile_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hq hnot]

/-- Evaluation of `gaussianPrivacyProfile` at `q = 0`. -/
lemma gaussianPrivacyProfile_zero (ε : ℝ) : gaussianPrivacyProfile ε 0 = 0 :=
  gaussianPrivacyProfile_nonpos ε le_rfl

/-- Evaluation of `gaussianPrivacyProfile` for `0 < q`. -/
lemma gaussianPrivacyProfile_pos (ε : ℝ) {q : ℝ} (hq : 0 < q) :
    gaussianPrivacyProfile ε q =
      cdf (gaussianReal 0 1) (Real.sqrt q / 2 - ε / Real.sqrt q) -
        Real.exp ε * cdf (gaussianReal 0 1) (-Real.sqrt q / 2 - ε / Real.sqrt q) := by
  rw [gaussianPrivacyProfile_def, ite_eq_right_iff.mpr fun hle ↦ absurd hq (not_lt.mpr hle)]

private lemma exp_mul_gaussianPDFReal_neg (ε q : ℝ) (hq : 0 < q) :
    Real.exp ε * gaussianPDFReal 0 1 (-Real.sqrt q / 2 - ε / Real.sqrt q) =
      gaussianPDFReal 0 1 (Real.sqrt q / 2 - ε / Real.sqrt q) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  have hdiff : -((Real.sqrt q / 2 - ε / Real.sqrt q) ^ 2) / 2 =
      ε + -((-Real.sqrt q / 2 - ε / Real.sqrt q) ^ 2) / 2 := by
    field_simp [(Real.sqrt_pos.mpr hq).ne']; nlinarith [hsq]
  rw [hdiff, Real.exp_add]; ring

/-- **Derivative of the Balle–Wang privacy profile (`L230`)**: for any $\varepsilon \in \mathbb{R}$
and $q > 0$,
$h_\varepsilon'(q) = \frac{\phi(\sqrt{q}/2 - \varepsilon/\sqrt{q})}{2 \sqrt{q}}$. -/
theorem hasDerivAt_gaussianPrivacyProfile (ε : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (gaussianPrivacyProfile ε)
      (gaussianPDFReal 0 1 (Real.sqrt q / 2 - ε / Real.sqrt q) / (2 * Real.sqrt q)) q := by
  have hsr : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt q)) q := Real.hasDerivAt_sqrt hq.ne'
  have hinv : HasDerivAt (fun x ↦ (Real.sqrt x)⁻¹) (-(1 / (2 * Real.sqrt q)) / Real.sqrt q ^ 2) q :=
    hsr.inv (Real.sqrt_pos.mpr hq).ne'
  have hu : HasDerivAt (fun x ↦ Real.sqrt x / 2 - ε / Real.sqrt x)
      ((1 / (2 * Real.sqrt q)) / 2 - ε * (-(1 / (2 * Real.sqrt q)) / Real.sqrt q ^ 2)) q := by
    convert (hsr.div_const 2).sub (hinv.const_mul ε) using 1
    ext x; simp [div_eq_mul_inv]
  have hv : HasDerivAt (fun x ↦ -Real.sqrt x / 2 - ε / Real.sqrt x)
      ((-(1 / (2 * Real.sqrt q))) / 2 - ε * (-(1 / (2 * Real.sqrt q)) / Real.sqrt q ^ 2)) q := by
    convert (hsr.neg.div_const 2).sub (hinv.const_mul ε) using 1
    ext x; simp [div_eq_mul_inv]
  have hsub := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp q hu).sub
    (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp q hv).const_mul (Real.exp ε))
  have hderiv_eq :
      gaussianPDFReal 0 1 (Real.sqrt q / 2 - ε / Real.sqrt q) *
          ((1 / (2 * Real.sqrt q)) / 2 - ε * (-(1 / (2 * Real.sqrt q)) / Real.sqrt q ^ 2)) -
        Real.exp ε * (gaussianPDFReal 0 1 (-Real.sqrt q / 2 - ε / Real.sqrt q) *
          ((-(1 / (2 * Real.sqrt q))) / 2 - ε * (-(1 / (2 * Real.sqrt q)) / Real.sqrt q ^ 2))) =
      gaussianPDFReal 0 1 (Real.sqrt q / 2 - ε / Real.sqrt q) / (2 * Real.sqrt q) := by
    rw [← mul_assoc, exp_mul_gaussianPDFReal_neg ε q hq]; ring
  rw [hderiv_eq] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hq] with x hx
  exact gaussianPrivacyProfile_pos ε hx

private lemma tendsto_cdf_gaussianReal_atBot :
    Tendsto (cdf (gaussianReal (0 : ℝ) 1)) atBot (𝓝 0) := by
  have heq : (⇑(cdf (gaussianReal (0 : ℝ) 1))) =
      fun x ↦ (1 + TauCeti.Real.erf (x / √2)) / 2 := funext cdf_gaussianReal_zero_one
  rw [heq]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (TauCeti.Real.tendsto_erf_atBot.comp
      (tendsto_id.atBot_div_const (Real.sqrt_pos.mpr zero_lt_two)))).div_const 2

private lemma tendsto_cdf_gaussianReal_atTop :
    Tendsto (cdf (gaussianReal (0 : ℝ) 1)) atTop (𝓝 1) := by
  have heq : (⇑(cdf (gaussianReal (0 : ℝ) 1))) =
      fun x ↦ (1 + TauCeti.Real.erf (x / √2)) / 2 := funext cdf_gaussianReal_zero_one
  rw [heq]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (TauCeti.Real.tendsto_erf_atTop.comp
      (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr zero_lt_two)))).div_const 2

/-- Right-continuity at `0` of `gaussianPrivacyProfile ε` for `0 ≤ ε`. -/
theorem continuousWithinAt_gaussianPrivacyProfile_zero {ε : ℝ} (hε : 0 ≤ ε) :
    ContinuousWithinAt (gaussianPrivacyProfile ε) (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, gaussianPrivacyProfile_zero]
  have hlim_pos : Tendsto (fun q : ℝ ↦
      cdf (gaussianReal 0 1) (Real.sqrt q / 2 - ε / Real.sqrt q) -
        Real.exp ε * cdf (gaussianReal 0 1) (-Real.sqrt q / 2 - ε / Real.sqrt q))
      (𝓝[>] 0) (𝓝 0) := by
    have hsr : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rcases hε.eq_or_lt with rfl | hε_pos
    · have hcdf : Continuous (cdf (gaussianReal (0 : ℝ) 1)) := continuous_iff_continuousAt.mpr
        fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
      have h1' : Tendsto (fun q ↦ Real.sqrt q / 2 - 0 / Real.sqrt q) (𝓝[>] 0) (𝓝 0) := by
        simpa using hsr.div_const 2
      have h2' : Tendsto (fun q ↦ -Real.sqrt q / 2 - 0 / Real.sqrt q) (𝓝[>] 0) (𝓝 0) := by
        simpa using hsr.neg.div_const 2
      have h1 : Tendsto (fun q ↦ cdf (gaussianReal 0 1) (Real.sqrt q / 2 - 0 / Real.sqrt q))
          (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) 0)) := (hcdf.tendsto 0).comp h1'
      have h2 : Tendsto (fun q ↦ cdf (gaussianReal 0 1) (-Real.sqrt q / 2 - 0 / Real.sqrt q))
          (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) 0)) := (hcdf.tendsto 0).comp h2'
      simpa using h1.sub (h2.const_mul (Real.exp 0))
    · have hsr_gt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hsr, by
          filter_upwards [self_mem_nhdsWithin] with q hq
          exact Real.sqrt_pos.mpr hq⟩
      have heps : Tendsto (fun q : ℝ ↦ -(ε / Real.sqrt q)) (𝓝[>] 0) atBot := by
        have h1 := tendsto_neg_atTop_atBot.comp
          ((tendsto_inv_nhdsGT_zero.comp hsr_gt).const_mul_atTop hε_pos)
        convert h1 using 1
        ext q; dsimp [Function.comp]; ring
      have hsr2 : Tendsto (fun q : ℝ ↦ Real.sqrt q / 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using hsr.div_const 2
      have hnsr2 : Tendsto (fun q : ℝ ↦ -Real.sqrt q / 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using hsr.neg.div_const 2
      have hterm1 : Tendsto (fun q : ℝ ↦ Real.sqrt q / 2 - ε / Real.sqrt q) (𝓝[>] 0) atBot := by
        simpa [sub_eq_add_neg] using hsr2.add_atBot heps
      have hterm2 : Tendsto (fun q : ℝ ↦ -Real.sqrt q / 2 - ε / Real.sqrt q) (𝓝[>] 0) atBot := by
        simpa [sub_eq_add_neg] using hnsr2.add_atBot heps
      simpa using (tendsto_cdf_gaussianReal_atBot.comp hterm1).sub
        ((tendsto_cdf_gaussianReal_atBot.comp hterm2).const_mul (Real.exp ε))
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
  intro η hη
  obtain ⟨δ, hδ, hball⟩ := hlim_pos η hη
  refine ⟨δ, hδ, fun q hq0 hqδ ↦ ?_⟩
  rcases hq0.eq_or_lt with rfl | hqp
  · simpa [gaussianPrivacyProfile_zero] using hη
  · rw [gaussianPrivacyProfile_pos ε hqp]; exact hball hqp hqδ

/-- Continuity of `gaussianPrivacyProfile ε` on `[0, ∞)` when `0 ≤ ε`. -/
theorem continuousOn_gaussianPrivacyProfile {ε : ℝ} (hε : 0 ≤ ε) :
    ContinuousOn (gaussianPrivacyProfile ε) (Set.Ici 0) := fun q hq ↦ by
  rcases hq.eq_or_lt with rfl | hqp
  · exact continuousWithinAt_gaussianPrivacyProfile_zero hε
  · exact (hasDerivAt_gaussianPrivacyProfile ε hqp).continuousAt.continuousWithinAt

/-- Strict monotonicity of `gaussianPrivacyProfile ε` on `[0, ∞)` when `0 ≤ ε`. -/
theorem strictMonoOn_gaussianPrivacyProfile {ε : ℝ} (hε : 0 ≤ ε) :
    StrictMonoOn (gaussianPrivacyProfile ε) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_gaussianPrivacyProfile hε) ?_
  intro q hq
  rw [interior_Ici] at hq
  rw [(hasDerivAt_gaussianPrivacyProfile ε hq).deriv]
  exact div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero)
    (mul_pos zero_lt_two (Real.sqrt_pos.mpr hq))

/-- Nonnegativity of `gaussianPrivacyProfile ε q` when `0 ≤ ε`. -/
lemma gaussianPrivacyProfile_nonneg {ε : ℝ} (hε : 0 ≤ ε) (q : ℝ) :
    0 ≤ gaussianPrivacyProfile ε q := by
  rcases le_or_gt q 0 with hq | hq
  · rw [gaussianPrivacyProfile_nonpos ε hq]
  · rw [← gaussianPrivacyProfile_zero ε]
    exact ((strictMonoOn_gaussianPrivacyProfile hε) le_rfl hq.le hq).le

/-- Strict positivity of `gaussianPrivacyProfile ε q` when `0 ≤ ε` and `0 < q`. -/
lemma gaussianPrivacyProfile_pos_of_pos {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 < q) :
    0 < gaussianPrivacyProfile ε q := by
  rw [← gaussianPrivacyProfile_zero ε]
  exact (strictMonoOn_gaussianPrivacyProfile hε) le_rfl hq.le hq

/-- Upper bound `gaussianPrivacyProfile ε q < 1` for all `ε, q`. -/
lemma gaussianPrivacyProfile_lt_one (ε q : ℝ) : gaussianPrivacyProfile ε q < 1 := by
  rcases le_or_gt q 0 with hq | hq
  · rw [gaussianPrivacyProfile_nonpos ε hq]; norm_num
  · rw [gaussianPrivacyProfile_pos ε hq]
    have h1 := cdf_gaussianReal_lt_one 0 one_ne_zero (Real.sqrt q / 2 - ε / Real.sqrt q)
    have h2 : 0 ≤ Real.exp ε * cdf (gaussianReal 0 1) (-Real.sqrt q / 2 - ε / Real.sqrt q) :=
      mul_nonneg (Real.exp_pos ε).le (cdf_gaussianReal_pos 0 one_ne_zero _).le
    linarith

/-- Limit $\lim_{q \to \infty} h_\varepsilon(q) = 1$ for every $\varepsilon \in \mathbb{R}$. -/
theorem tendsto_gaussianPrivacyProfile_atTop (ε : ℝ) :
    Tendsto (gaussianPrivacyProfile ε) atTop (𝓝 1) := by
  have hsr : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have heps : Tendsto (fun q : ℝ ↦ ε / Real.sqrt q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsr
  have hterm1 : Tendsto (fun q : ℝ ↦ Real.sqrt q / 2 - ε / Real.sqrt q) atTop atTop := by
    simpa [sub_eq_add_neg] using (hsr.atTop_div_const zero_lt_two).atTop_add heps.neg
  have hterm2 : Tendsto (fun q : ℝ ↦ -Real.sqrt q / 2 - ε / Real.sqrt q) atTop atBot := by
    have h2 : Tendsto (fun q : ℝ ↦ -Real.sqrt q / 2) atTop atBot := by
      convert tendsto_neg_atTop_atBot.comp (hsr.atTop_div_const zero_lt_two) using 1
      ext q; simp [neg_div]
    simpa [sub_eq_add_neg] using h2.atBot_add heps.neg
  have hlim : Tendsto (fun q : ℝ ↦
      cdf (gaussianReal 0 1) (Real.sqrt q / 2 - ε / Real.sqrt q) -
        Real.exp ε * cdf (gaussianReal 0 1) (-Real.sqrt q / 2 - ε / Real.sqrt q))
      atTop (𝓝 1) := by
    simpa using (tendsto_cdf_gaussianReal_atTop.comp hterm1).sub
      ((tendsto_cdf_gaussianReal_atBot.comp hterm2).const_mul (Real.exp ε))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  exact (gaussianPrivacyProfile_pos ε hq).symm

/-- Inverse $h_\varepsilon^{-1}(\delta)$ of the Balle–Wang privacy profile on $[0, \infty)$. -/
noncomputable def gaussianPrivacyProfileInv (ε δ : ℝ) : ℝ :=
  sSup {q : ℝ | 0 ≤ q ∧ gaussianPrivacyProfile ε q ≤ δ}

/-- Definitional unfolding of `gaussianPrivacyProfileInv`. -/
lemma gaussianPrivacyProfileInv_def (ε δ : ℝ) :
    gaussianPrivacyProfileInv ε δ =
      sSup {q : ℝ | 0 ≤ q ∧ gaussianPrivacyProfile ε q ≤ δ} := (rfl)

/-- Nonnegativity of `gaussianPrivacyProfileInv ε δ` for `0 ≤ δ < 1`. -/
lemma gaussianPrivacyProfileInv_nonneg (ε : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 ≤ gaussianPrivacyProfileInv ε δ := by
  obtain ⟨Q₀, hQ₀⟩ :=
    ((tendsto_order.mp (tendsto_gaussianPrivacyProfile_atTop ε)).1 δ hδ1).exists_forall_of_atTop
  have hbdd : BddAbove {q : ℝ | 0 ≤ q ∧ gaussianPrivacyProfile ε q ≤ δ} :=
    ⟨max Q₀ 0, fun q hq ↦ by
      by_contra hlt
      exact absurd hq.2 (not_le.mpr (hQ₀ q ((le_max_left Q₀ 0).trans (not_le.mp hlt).le)))⟩
  rw [gaussianPrivacyProfileInv_def]
  exact le_csSup hbdd ⟨le_rfl, by simpa [gaussianPrivacyProfile_zero] using hδ0⟩

/-- Exact inversion `h_ε(h_ε⁻¹(δ)) = δ` for `0 ≤ ε` and `0 ≤ δ < 1`. -/
theorem gaussianPrivacyProfile_gaussianPrivacyProfileInv {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    gaussianPrivacyProfile ε (gaussianPrivacyProfileInv ε δ) = δ := by
  obtain ⟨Q₀, hQ₀⟩ :=
    ((tendsto_order.mp (tendsto_gaussianPrivacyProfile_atTop ε)).1 δ hδ1).exists_forall_of_atTop
  let Q := max Q₀ 0
  have hmem : δ ∈ Set.Icc (gaussianPrivacyProfile ε 0) (gaussianPrivacyProfile ε Q) :=
    ⟨by simpa [gaussianPrivacyProfile_zero] using hδ0, (hQ₀ Q (le_max_left Q₀ 0)).le⟩
  obtain ⟨q_star, hq_mem, hq_eq⟩ := intermediate_value_Icc (le_max_right Q₀ 0)
    ((continuousOn_gaussianPrivacyProfile hε).mono Set.Icc_subset_Ici_self) hmem
  have hset_eq : {q : ℝ | 0 ≤ q ∧ gaussianPrivacyProfile ε q ≤ δ} = Set.Icc 0 q_star := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨fun ⟨hq0, hle⟩ ↦ ⟨hq0, ?_⟩, fun ⟨hq0, hle⟩ ↦ ⟨hq0, ?_⟩⟩
    · rw [← hq_eq] at hle
      exact ((strictMonoOn_gaussianPrivacyProfile hε).le_iff_le hq0 hq_mem.1).mp hle
    · rw [← hq_eq]
      exact (strictMonoOn_gaussianPrivacyProfile hε).monotoneOn hq0 hq_mem.1 hle
  have hinv_eq : gaussianPrivacyProfileInv ε δ = q_star := by
    rw [gaussianPrivacyProfileInv_def, hset_eq, csSup_Icc hq_mem.1]
  rwa [hinv_eq]

/-- Strict positivity of `gaussianPrivacyProfileInv ε δ` when `0 ≤ ε` and `0 < δ < 1`. -/
lemma gaussianPrivacyProfileInv_pos {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < gaussianPrivacyProfileInv ε δ := by
  refine lt_of_le_of_ne (gaussianPrivacyProfileInv_nonneg ε hδ0.le hδ1) fun h0 ↦ ?_
  have heq := gaussianPrivacyProfile_gaussianPrivacyProfileInv hε hδ0.le hδ1
  rw [← h0, gaussianPrivacyProfile_zero] at heq; linarith

/-- **Privacy profile inversion equivalence (`L231–232`)**: for `0 ≤ ε`, `0 ≤ q`, `0 ≤ δ < 1`,
$h_\varepsilon(q) \le \delta \iff q \le h_\varepsilon^{-1}(\delta)$. -/
theorem gaussianPrivacyProfile_le_iff_le_inv {ε q δ : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ q)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    gaussianPrivacyProfile ε q ≤ δ ↔ q ≤ gaussianPrivacyProfileInv ε δ := by
  nth_rw 1 [← gaussianPrivacyProfile_gaussianPrivacyProfileInv hε hδ0 hδ1]
  exact (strictMonoOn_gaussianPrivacyProfile hε).le_iff_le hq
    (gaussianPrivacyProfileInv_nonneg ε hδ0 hδ1)

end PrivacyProfile

/-! ### 4. Exact $(\varepsilon, \delta)$-DP calibration and pure-DP impossibility -/

section ExactDPCalibration

variable {d : ℕ}

private lemma map_subRight_multivariateGaussian (m m₂ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (MeasurableEquiv.subRight m₂) =
      multivariateGaussian (m - m₂) S := by
  have hfun : ((MeasurableEquiv.subRight m₂ :
      EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x + (-m₂) := by
    ext x i
    change (x - m₂).ofLp i = ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x + (-m₂)).ofLp i
    simp [sub_eq_add_neg]
  rw [hfun, map_affine_multivariateGaussian m hS 1 (-m₂),
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  simp [sub_eq_add_neg]

private lemma neymanPearson_multivariateGaussian_event_le
    (s : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε : ℝ} {B₀ A : Set (EuclideanSpace ℝ (Fin d))} (hB₀ : MeasurableSet B₀) (hA : MeasurableSet A)
    (hpt : ∀ x, 0 ≤ (B₀.indicator (fun _ ↦ (1 : ℝ)) x - A.indicator (fun _ ↦ (1 : ℝ)) x) *
      (multivariateGaussianPDFReal s S x - Real.exp ε * multivariateGaussianPDFReal 0 S x)) :
    (multivariateGaussian s S).real A - Real.exp ε * (multivariateGaussian 0 S).real A ≤
      (multivariateGaussian s S).real B₀ - Real.exp ε * (multivariateGaussian 0 S).real B₀ := by
  have hint_pdf : ∀ m, Integrable (fun x ↦ multivariateGaussianPDFReal m S x) volume := fun m ↦ by
    have hdens : multivariateGaussian m S =
        volume.withDensity (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal m S x)) := by
      simpa [multivariateGaussianPDF_def] using multivariateGaussian_eq_withDensity hS m
    exact integrable_of_eq_withDensity hdens
      (measurable_multivariateGaussianPDFReal m S).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))
  have hint_ind : ∀ {E}, MeasurableSet E → ∀ m,
      Integrable (fun x ↦ E.indicator (fun _ ↦ (1 : ℝ)) x *
        multivariateGaussianPDFReal m S x) volume := fun {E} hE m ↦
    (hint_pdf m).mono'
      (((measurable_const.indicator hE).mul
        (measurable_multivariateGaussianPDFReal m S)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        have hm0 := multivariateGaussianPDFReal_nonneg m S x
        by_cases hx : x ∈ E <;> simp [hx, hm0, Real.norm_of_nonneg hm0])
  have hreal_eq : ∀ {E}, MeasurableSet E → ∀ m,
      (multivariateGaussian m S).real E =
        ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x * multivariateGaussianPDFReal m S x ∂volume :=
    fun {E} hE m ↦ by
      let fd : EuclideanSpace ℝ (Fin d) → ℝ≥0 :=
        fun x ↦ ⟨multivariateGaussianPDFReal m S x, multivariateGaussianPDFReal_nonneg m S x⟩
      have hwd : multivariateGaussian m S = volume.withDensity (fun x ↦ (fd x : ℝ≥0∞)) := by
        rw [multivariateGaussian_eq_withDensity hS m]; congr 1; ext x
        rw [multivariateGaussianPDF_def]
        change ENNReal.ofReal (fd x : ℝ) = (fd x : ℝ≥0∞)
        exact ENNReal.ofReal_coe_nnreal
      calc (multivariateGaussian m S).real E
          = ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂multivariateGaussian m S := by
              rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x * multivariateGaussianPDFReal m S x ∂volume := by
              rw [hwd, integral_withDensity_eq_integral_smul
                (measurable_multivariateGaussianPDFReal m S).subtype_mk]
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              change (fd x : ℝ) * E.indicator (fun _ ↦ (1 : ℝ)) x = _
              exact mul_comm _ _
  have h1 := hint_ind hB₀ s; have h2 := hint_ind hA s
  have h3 := (hint_ind hB₀ 0).const_mul (Real.exp ε)
  have h4 := (hint_ind hA 0).const_mul (Real.exp ε)
  have hsplit : (fun x ↦ (B₀.indicator (fun _ ↦ (1 : ℝ)) x - A.indicator (fun _ ↦ (1 : ℝ)) x) *
        (multivariateGaussianPDFReal s S x - Real.exp ε * multivariateGaussianPDFReal 0 S x)) =
      fun x ↦ (B₀.indicator (fun _ ↦ (1 : ℝ)) x * multivariateGaussianPDFReal s S x -
        A.indicator (fun _ ↦ (1 : ℝ)) x * multivariateGaussianPDFReal s S x) -
        (Real.exp ε * (B₀.indicator (fun _ ↦ (1 : ℝ)) x * multivariateGaussianPDFReal 0 S x) -
          Real.exp ε * (A.indicator (fun _ ↦ (1 : ℝ)) x * multivariateGaussianPDFReal 0 S x)) := by
    ext x; ring
  have hdiff : 0 ≤ ∫ x, (B₀.indicator (fun _ ↦ (1 : ℝ)) x - A.indicator (fun _ ↦ (1 : ℝ)) x) *
      (multivariateGaussianPDFReal s S x - Real.exp ε * multivariateGaussianPDFReal 0 S x)
      ∂volume := integral_nonneg hpt
  have hsub0 := integral_sub (h1.sub h2) (h3.sub h4)
  have hsub1 := integral_sub h1 h2; have hsub2 := integral_sub h3 h4
  rw [hsplit] at hdiff
  change 0 ≤ ∫ x, ((fun y ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) y * multivariateGaussianPDFReal s S y) -
    (fun y ↦ A.indicator (fun _ ↦ (1 : ℝ)) y * multivariateGaussianPDFReal s S y)) x -
    ((fun y ↦ Real.exp ε * (B₀.indicator (fun _ ↦ (1 : ℝ)) y * multivariateGaussianPDFReal 0 S y)) -
    (fun y ↦ Real.exp ε * (A.indicator (fun _ ↦ (1 : ℝ)) y * multivariateGaussianPDFReal 0 S y))) x
    ∂volume at hdiff
  rw [hsub0] at hdiff
  change 0 ≤ (∫ x,
      (fun y ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) y * multivariateGaussianPDFReal s S y) x -
      (fun y ↦ A.indicator (fun _ ↦ (1 : ℝ)) y * multivariateGaussianPDFReal s S y) x ∂volume) -
    ∫ x,
      (fun y ↦ Real.exp ε *
        (B₀.indicator (fun _ ↦ (1 : ℝ)) y * multivariateGaussianPDFReal 0 S y)) x -
      (fun y ↦ Real.exp ε *
        (A.indicator (fun _ ↦ (1 : ℝ)) y * multivariateGaussianPDFReal 0 S y)) x
    ∂volume at hdiff
  rw [hsub1, hsub2, integral_const_mul, integral_const_mul,
    ← hreal_eq hB₀ s, ← hreal_eq hA s, ← hreal_eq hB₀ 0, ← hreal_eq hA 0] at hdiff
  linarith

/-- **Neyman–Pearson worst-case event bound (`L230`)**: for `0 ≤ ε`, `S.PosDef`, means
`m₁, m₂`, and any measurable event `A`,
`P(A) - e^ε Q(A) ≤ gaussianPrivacyProfile ε ⟪m₁ - m₂, S⁻¹ (m₁ - m₂)⟫`. -/
theorem measureReal_sub_exp_mul_le_gaussianPrivacyProfile
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (multivariateGaussian m₁ S).real A -
        Real.exp ε * (multivariateGaussian m₂ S).real A ≤
      gaussianPrivacyProfile ε ⟪m₁ - m₂, S⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [sub_self, map_zero, inner_zero_right, gaussianPrivacyProfile_zero]
    nlinarith [Real.one_le_exp hε, measureReal_nonneg (μ := multivariateGaussian m₁ S) (s := A)]
  let e := MeasurableEquiv.subRight m₂
  let s : EuclideanSpace ℝ (Fin d) := m₁ - m₂
  let A' : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' A
  have hA' : MeasurableSet A' := e.symm.measurable hA
  have hP_eq : (multivariateGaussian m₁ S).real A = (multivariateGaussian s S).real A' := by
    rw [← map_subRight_multivariateGaussian m₁ m₂ hS.posSemidef,
      map_measureReal_apply e.measurable hA']; congr 1; ext x; simp [A']
  have hQ_eq : (multivariateGaussian m₂ S).real A = (multivariateGaussian 0 S).real A' := by
    have h0 := map_subRight_multivariateGaussian m₂ m₂ hS.posSemidef
    rw [sub_self] at h0
    rw [← h0, map_measureReal_apply e.measurable hA']; congr 1; ext x; simp [A']
  rw [hP_eq, hQ_eq]
  let P := multivariateGaussian s S
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S
  let q : ℝ := ⟪s, S⁻¹.toEuclideanLin s⟫
  have hq_pos : 0 < q := inner_inv_pos_of_ne_zero hS (sub_ne_zero.mpr hm)
  let ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪S⁻¹.toEuclideanLin s, x⟫ - q / 2
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := {x | ε < ℓ x}
  have hB₀ : MeasurableSet B₀ := measurableSet_lt measurable_const (by dsimp [ℓ]; fun_prop)
  have hlog_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.log (multivariateGaussianPDFReal s S x / multivariateGaussianPDFReal 0 S x) = ℓ x := by
    intro x
    have hp_pos := multivariateGaussianPDFReal_pos hS.det_pos s x
    have hq₀_pos := multivariateGaussianPDFReal_pos hS.det_pos 0 x
    rw [Real.log_div hp_pos.ne' hq₀_pos.ne', multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def]
    dsimp only
    have hdet : 0 < S.det := hS.det_pos
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, sub_zero, map_sub, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_inv_comm hS x s]
    dsimp [ℓ, q]
    rw [inner_inv_comm hS s x, real_inner_comm x (S⁻¹.toEuclideanLin s)]
    ring
  have hratio_gt : ∀ x : EuclideanSpace ℝ (Fin d),
      x ∈ B₀ ↔ Real.exp ε < multivariateGaussianPDFReal s S x / multivariateGaussianPDFReal 0 S x :=
    fun x ↦ by
      have hp_pos := multivariateGaussianPDFReal_pos hS.det_pos s x
      have hq₀_pos := multivariateGaussianPDFReal_pos hS.det_pos 0 x
      change ε < ℓ x ↔ _
      rw [← hlog_eq x, Real.lt_log_iff_exp_lt (div_pos hp_pos hq₀_pos)]
  have hnp := neymanPearson_multivariateGaussian_event_le s hS hB₀ hA' fun x ↦ by
    have hq₀_pos := multivariateGaussianPDFReal_pos hS.det_pos 0 x
    by_cases hx : x ∈ B₀
    · refine mul_nonneg (by rw [Set.indicator_of_mem hx]; by_cases hxA : x ∈ A' <;> simp [hxA]) ?_
      have := (lt_div_iff₀ hq₀_pos).mp ((hratio_gt x).mp hx); linarith
    · refine mul_nonneg_of_nonpos_of_nonpos
        (by rw [Set.indicator_of_notMem hx]; by_cases hxA : x ∈ A' <;> simp [hxA]) ?_
      have := (div_le_iff₀ hq₀_pos).mp (not_lt.mp (mt (hratio_gt x).mpr hx)); linarith
  have hae_llr := llr_multivariateGaussian_ae_linear hS s
  have hB_P : P.real B₀ = P.real {x | ε < llr P Q x} := by
    refine measureReal_congr ?_
    filter_upwards [(multivariateGaussian_absolutelyContinuous_volume s hS).ae_le hae_llr]
      with x hx; change (ε < ℓ x) ↔ (ε < llr P Q x); rw [hx]
  have hB_Q : Q.real B₀ = Q.real {x | ε < llr P Q x} := by
    refine measureReal_congr ?_
    filter_upwards [(multivariateGaussian_absolutelyContinuous_volume 0 hS).ae_le hae_llr]
      with x hx; change (ε < ℓ x) ↔ (ε < llr P Q x); rw [hx]
  have hprof : P.real B₀ - Real.exp ε * Q.real B₀ = gaussianPrivacyProfile ε q := by
    rw [hB_P, hB_Q, measureReal_llr_gt_multivariateGaussian_left hS hq_pos ε,
      measureReal_llr_gt_multivariateGaussian_right hS hq_pos ε,
      gaussianPrivacyProfile_pos ε hq_pos]
  linarith

/-- **Exact pairwise Gaussian $(\varepsilon, \delta)$-indistinguishability (`L223–231`)**:
for `0 ≤ ε` and `S.PosDef`, `N(m₁, S)` and `N(m₂, S)` are `(ε, δ)`-indistinguishable if and only if
`gaussianPrivacyProfile ε ⟪m₁ - m₂, S⁻¹ (m₁ - m₂)⟫ ≤ δ`. -/
theorem isApproxIndistinguishable_multivariateGaussian_iff
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε δ : ℝ} (hε : 0 ≤ ε) :
    IsApproxIndistinguishable ε δ (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) ↔
      gaussianPrivacyProfile ε ⟪m₁ - m₂, S⁻¹.toEuclideanLin (m₁ - m₂)⟫ ≤ δ := by
  have hneg : ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ =
      ⟪m₁ - m₂, S⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by
    rw [show m₂ - m₁ = -(m₁ - m₂) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [isApproxIndistinguishable_iff_forall]
  constructor
  · intro hInd
    by_cases hm : m₁ = m₂
    · subst hm; simp only [sub_self, map_zero, inner_zero_right, gaussianPrivacyProfile_zero]
      simpa using (hInd ∅ MeasurableSet.empty).1
    · let e := MeasurableEquiv.subRight m₂
      let s : EuclideanSpace ℝ (Fin d) := m₁ - m₂
      have hq_pos : 0 < ⟪s, S⁻¹.toEuclideanLin s⟫ :=
        inner_inv_pos_of_ne_zero hS (sub_ne_zero.mpr hm)
      let P := multivariateGaussian s S
      let Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S
      let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ε < llr P Q x}
      have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_llr P Q)
      have hE := (hInd (e ⁻¹' B) (e.measurable hB)).1
      have h0 := map_subRight_multivariateGaussian m₂ m₂ hS.posSemidef
      rw [sub_self] at h0
      rw [← map_measureReal_apply e.measurable hB, ← map_measureReal_apply e.measurable hB,
        map_subRight_multivariateGaussian m₁ m₂ hS.posSemidef, h0] at hE
      rw [gaussianPrivacyProfile_pos ε hq_pos,
        ← measureReal_llr_gt_multivariateGaussian_left hS hq_pos ε,
        ← measureReal_llr_gt_multivariateGaussian_right hS hq_pos ε]
      change P.real B - Real.exp ε * Q.real B ≤ δ
      linarith
  · intro hle A hA
    have h1 := measureReal_sub_exp_mul_le_gaussianPrivacyProfile m₁ m₂ hS hε hA
    have h2 := measureReal_sub_exp_mul_le_gaussianPrivacyProfile m₂ m₁ hS hε hA
    rw [hneg] at h2
    exact ⟨by linarith, by linarith⟩

/-- **Exact Gaussian mechanism $(\varepsilon, \delta)$-DP calibration (`L231–232`)**: for `0 ≤ ε`,
`0 < δ < 1`, `S.PosDef`, and sensitivity set `𝒮` matching `{μ D - μ D' | adj D D'}` up to closed
symmetric convex hull, `(ε, δ)`-DP holds if and only if
`rhoStar S 𝒮 ≤ gaussianPrivacyProfileInv ε δ`. -/
theorem isApproxDP_gaussianMechanism_iff {𝒟 : Type*} (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ ({s | ∃ D D', adj D D' ∧ s = μ D - μ D'} ∪
        -{s | ∃ D D', adj D D' ∧ s = μ D - μ D'})) =
      closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsApproxDP (fun D ↦ multivariateGaussian (μ D) S) adj ε δ ↔
      rhoStar S 𝒮 ≤ gaussianPrivacyProfileInv ε δ := by
  let 𝒮_diff : Set (EuclideanSpace ℝ (Fin d)) := {s | ∃ D D', adj D D' ∧ s = μ D - μ D'}
  have hrho_eq : rhoStar S 𝒮 = rhoStar S 𝒮_diff :=
    rhoStar_closed_hull_eq hS.posSemidef hclosed.symm
  have hbdd_diff : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮_diff) :=
    bddAbove_mahalanobis_of_closure_convexHull_symm_eq hS.inv.posSemidef hclosed hbdd
  have hinv_nn := gaussianPrivacyProfileInv_nonneg ε hδ0.le hδ1
  rw [isApproxDP_iff]
  simp_rw [isApproxIndistinguishable_multivariateGaussian_iff _ _ hS hε]
  have hquad_nn : ∀ D D', 0 ≤ ⟪μ D - μ D', S⁻¹.toEuclideanLin (μ D - μ D')⟫ := fun D D' ↦ by
    by_cases hm : μ D - μ D' = 0
    · rw [hm]; simp
    · exact (inner_inv_pos_of_ne_zero hS hm).le
  have hiff : ∀ D D',
      gaussianPrivacyProfile ε ⟪μ D - μ D', S⁻¹.toEuclideanLin (μ D - μ D')⟫ ≤ δ ↔
        ⟪μ D - μ D', S⁻¹.toEuclideanLin (μ D - μ D')⟫ ≤ gaussianPrivacyProfileInv ε δ :=
    fun D D' ↦ gaussianPrivacyProfile_le_iff_le_inv hε (hquad_nn D D') hδ0.le hδ1
  simp_rw [hiff, hrho_eq, rhoStar_def]
  constructor
  · intro hAll
    rcases 𝒮_diff.eq_empty_or_nonempty with hemp | hne
    · simpa [hemp] using hinv_nn
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨s, ⟨D, D', hadj, rfl⟩, rfl⟩
      exact hAll D D' hadj
  · intro hle D D' hadj
    exact (le_csSup hbdd_diff ⟨μ D - μ D', ⟨D, D', hadj, rfl⟩, rfl⟩).trans hle

/-- Exact $(\varepsilon, \delta)$-DP calibration for `idealDenoiserMechanism` under add/remove
adjacency. -/
theorem isApproxDP_idealDenoiserMechanism_addRemove_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsApproxDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) ε δ ↔
      rhoStar S (addRemoveSensitivitySet σ g K) ≤ gaussianPrivacyProfileInv ε δ :=
  isApproxDP_gaussianMechanism_iff (posteriorMean σ g) (addRemoveAdjacent K) hS
    (closure_convexHull_symm_addRemoveSensitivitySet σ g K)
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹) hε hδ0 hδ1

/-- Exact $(\varepsilon, \delta)$-DP calibration for `idealDenoiserMechanism` under add/remove
adjacency in terms of two-record shifts `twoPointShift σ g x y`. -/
theorem isApproxDP_idealDenoiserMechanism_addRemove_twoPoint_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsApproxDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) ε δ ↔
      rhoStar S {t | ∃ x ∈ K, ∃ y ∈ K, t = twoPointShift σ g x y} ≤
        gaussianPrivacyProfileInv ε δ := by
  rw [isApproxDP_idealDenoiserMechanism_addRemove_iff σ g hK hS hε hδ0 hδ1,
    rhoStar_addRemoveSensitivitySet_eq_twoPointShift σ g K hS.posSemidef]

/-- Exact $(\varepsilon, \delta)$-DP calibration for `idealDenoiserMechanism` under replacement
adjacency. -/
theorem isApproxDP_idealDenoiserMechanism_replacement_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsApproxDP (idealDenoiserMechanism σ g S) (replacementAdjacent K) ε δ ↔
      rhoStar S (replacementSensitivitySet σ g K) ≤ gaussianPrivacyProfileInv ε δ :=
  isApproxDP_gaussianMechanism_iff (posteriorMean σ g) (replacementAdjacent K) hS
    (closure_convexHull_symm_replacementSensitivitySet σ g K)
    (bddAbove_mahalanobis_replacementSensitivitySet σ g hK S⁻¹) hε hδ0 hδ1

/-- **Pure-DP ($\delta = 0$) impossibility for distinct equal-covariance Gaussians (`L232–233`)**:
for `S.PosDef` and `m₁ ≠ m₂`, no finite `ε : ℝ` makes `N(m₁, S)` and `N(m₂, S)`
`(ε, 0)`-indistinguishable. -/
theorem not_isApproxIndistinguishable_multivariateGaussian_zero
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hm : m₁ ≠ m₂) (ε : ℝ) :
    ¬ IsApproxIndistinguishable ε 0 (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) := by
  intro hInd
  have hε0 : 0 ≤ ε := hInd.nonneg_of_zero
  have hle := (isApproxIndistinguishable_multivariateGaussian_iff m₁ m₂ hS hε0).mp hInd
  have hpos := gaussianPrivacyProfile_pos_of_pos hε0
    (inner_inv_pos_of_ne_zero hS (sub_ne_zero.mpr hm))
  linarith

/-- **Pure-DP ($\delta = 0$) impossibility for Gaussian mechanisms (`L232–233`)**: whenever
`0 < rhoStar S 𝒮`, no finite `ε : ℝ` makes the Gaussian mechanism `(ε, 0)`-DP. -/
theorem not_isApproxDP_gaussianMechanism_zero {𝒟 : Type*} (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ ({s | ∃ D D', adj D D' ∧ s = μ D - μ D'} ∪
        -{s | ∃ D D', adj D D' ∧ s = μ D - μ D'})) =
      closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hpos : 0 < rhoStar S 𝒮) (ε : ℝ) :
    ¬ IsApproxDP (fun D ↦ multivariateGaussian (μ D) S) adj ε 0 := by
  intro hDP
  let 𝒮_diff : Set (EuclideanSpace ℝ (Fin d)) := {s | ∃ D D', adj D D' ∧ s = μ D - μ D'}
  have hrho_pos : 0 < rhoStar S 𝒮_diff := by
    rwa [← rhoStar_closed_hull_eq hS.posSemidef hclosed.symm]
  have hex : ∃ D D', adj D D' ∧ μ D ≠ μ D' := by
    by_contra hall
    push Not at hall
    have hzero : ∀ y ∈ (fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮_diff, y ≤ 0 := by
      rintro _ ⟨s, ⟨D, D', hadj, rfl⟩, rfl⟩
      rw [hall D D' hadj]; simp
    have hle0 : rhoStar S 𝒮_diff ≤ 0 := by
      rw [rhoStar_def]
      rcases 𝒮_diff.eq_empty_or_nonempty with hemp | hne
      · simp [hemp]
      · exact csSup_le (hne.image _) hzero
    linarith
  obtain ⟨D, D', hadj, hne⟩ := hex
  exact not_isApproxIndistinguishable_multivariateGaussian_zero (μ D) (μ D') hS hne ε
    (hDP D D' hadj)

/-- **Pure-DP ($\delta = 0$) impossibility for `idealDenoiserMechanism`**: whenever
`0 < rhoStar S (addRemoveSensitivitySet σ g K)`, no finite `ε : ℝ` gives `(ε, 0)`-DP. -/
theorem not_isApproxDP_idealDenoiserMechanism_addRemove_zero (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d)))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hpos : 0 < rhoStar S (addRemoveSensitivitySet σ g K)) (ε : ℝ) :
    ¬ IsApproxDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) ε 0 :=
  not_isApproxDP_gaussianMechanism_zero (posteriorMean σ g) (addRemoveAdjacent K) hS
    (closure_convexHull_symm_addRemoveSensitivitySet σ g K) hpos ε

end ExactDPCalibration

end Papers.arxiv_2610_28991
