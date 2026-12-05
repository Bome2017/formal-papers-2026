module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.Construction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Two-Sided Force Rates and Exact Mixed-Norm Classification

Two-sided spatial $L^m(D)$ asymptotics `\eqref{eq:force-rate-m}` as $t \uparrow T$, exact mixed-norm
range $f \in L^\sigma(0, T; L^m(D)) \iff \alpha > 3 - 2/m - 2/\sigma$ (`\eqref{eq:force-iff}`), and
automatic energy-class forcing $f \in L^1(0, T; L^2(D))$ for every $0 < \alpha < 1$.

## Main declarations

* `eLpNorm_pureSwirlVec_toReal_rpow`: radial $L^m(D)^m$ integral identity for pure-swirl fields.
* `memLp_ofReal_Ioo_iff_integrableOn_rpow`: equivalence between $L^\sigma(0, T)$ membership and
  integrability of $|g(t)|^\sigma$ on $(0, T)$.
* `integrableOn_rpow_Ioo_iff`, `integrableOn_sub_rpow_Ioo_of_lt_iff`,
  `integrableOn_sub_rpow_Ioo_iff`: power integrability criteria on $(t_0, T)$ and $(0, T)$.
* `force_eLpNorm_upper`, `force_eLpNorm_lower`, `force_eLpNorm_rate`: two-sided $L^m(D)$ rates
  `\eqref{eq:force-rate-m}` for $1 \le m < \infty$.
* `force_memMixedLp_iff`, `force_memMixedLp_one_two`: exact mixed-norm classification
  `\eqref{eq:force-iff}` and $L^1(0, T; L^2(D))$ membership.

## Source correspondence (`main.tex`)

* Section 4, Lemma `\label{lem:force-rate}` (`\eqref{eq:force-rate-m}`--`\eqref{eq:F-outer}`):
  `force_eLpNorm_upper`, `force_eLpNorm_lower`, `force_eLpNorm_rate`, `force_memMixedLp_iff`,
  `force_memMixedLp_one_two`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open Filter IncompressibleNavierStokes MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Reusable radial $L^m(D)$, convexity, and 1D power-integral lemmas -/

/-- Exact $L^m(D)^m$ integral formula for a pure-swirl field $W(r)e_\theta$ when $1 \le m < \infty$
and $r \mapsto r |W(r)|^m$ is integrable on $(0, 1)$. -/
theorem eLpNorm_pureSwirlVec_toReal_rpow {W : ℝ → ℝ}
    (hW : AEStronglyMeasurable W (volume.restrict (Ioo (0 : ℝ) 1)))
    {m : ℝ} (hm : 1 ≤ m)
    (hint : IntegrableOn (fun r ↦ r * |W r| ^ m) (Ioo (0 : ℝ) 1) volume) :
    (eLpNorm (pureSwirlVec W) (ENNReal.ofReal m) cylDomainMeas).toReal ^ m =
      2 * Real.pi * ∫ r in (0 : ℝ)..1, r * |W r| ^ m := by
  have hm_pos : 0 < m := by linarith
  have hnonneg_Ioo : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ r * |W r| ^ m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg hr.1.le (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_nonneg : 0 ≤ 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |W r| ^ m :=
    mul_nonneg (by positivity [Real.pi_pos]) (integral_nonneg_of_ae hnonneg_Ioo)
  have hlint_eq : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ‖W r‖ₑ ^ m ∂volume =
      ENNReal.ofReal (∫ r in Ioo (0 : ℝ) 1, r * |W r| ^ m) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [ENNReal.ofReal_mul hr.1.le, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hm_pos.le]
  have hrpow_eq :
      ENNReal.ofReal (2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |W r| ^ m) ^ (1 / m) =
        ENNReal.ofReal ((2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |W r| ^ m) ^ (1 / m)) :=
    (ENNReal.ofReal_rpow_of_nonneg hint_nonneg (one_div_nonneg.mpr hm_pos.le))
  rw [eLpNorm_pureSwirlVec hW (ENNReal.ofReal m), eLpNorm_cylinderSet_radial hW hm, hlint_eq,
    ← ENNReal.ofReal_mul (by positivity [Real.pi_pos]), hrpow_eq,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nonneg _),
    ← Real.rpow_mul hint_nonneg,
    one_div_mul_cancel hm_pos.ne', Real.rpow_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Characterization of $L^\sigma(0, T)$ membership ($1 \le \sigma < \infty$) by integrability of
$|g(t)|^\sigma$ on $(0, T)$. -/
theorem memLp_ofReal_Ioo_iff_integrableOn_rpow {T σ : ℝ} (hσ : 1 ≤ σ) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (timeIntervalMeas T)) :
    MemLp g (ENNReal.ofReal σ) (timeIntervalMeas T) ↔
      IntegrableOn (fun t ↦ |g t| ^ σ) (Ioo 0 T) volume := by
  have hσ_pos : 0 < σ := by linarith
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ_pos).ne'
  have hσ_top : ENNReal.ofReal σ ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have haes_pow : AEStronglyMeasurable (fun t ↦ |g t| ^ σ) (timeIntervalMeas T) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hσ_pos.le).comp_aestronglyMeasurable hg
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hσ0 hσ_top hg, ENNReal.toReal_ofReal hσ_pos.le,
    ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hσ_pos)]
  have hlint : ∫⁻ t in Ioo 0 T, ‖g t‖ₑ ^ σ =
      ∫⁻ t in Ioo 0 T, ‖|g t| ^ σ‖ₑ := by
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg
      (abs_nonneg _) _), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hσ_pos.le]
  rw [timeIntervalMeas_def] at haes_pow ⊢
  rw [hlint, ← hasFiniteIntegral_iff_eNorm]
  exact ⟨fun hfin ↦ ⟨haes_pow, hfin⟩, fun hint ↦ hint.2⟩

/-- Elementary convexity bound $(u + v)^m \le 2^{m - 1}(u^m + v^m)$ for $u, v \ge 0$ and
$m \ge 1$. -/
theorem add_rpow_le_two_rpow_mul {u v m : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 1 ≤ m) :
    (u + v) ^ m ≤ 2 ^ (m - 1) * (u ^ m + v ^ m) := by
  have hconv := (convexOn_rpow hm).2 (mem_Ici.mpr hu) (mem_Ici.mpr hv)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
  rw [hhalf, Real.div_rpow (add_nonneg hu hv) zero_le_two] at hconv
  have h2m_pos : 0 < (2 : ℝ) ^ m := Real.rpow_pos_of_pos zero_lt_two m
  have hmul := mul_le_mul_of_nonneg_left hconv h2m_pos.le
  rw [mul_div_cancel₀ _ h2m_pos.ne'] at hmul
  have hsub : (2 : ℝ) ^ m * ((1 / 2 : ℝ) * u ^ m + (1 / 2 : ℝ) * v ^ m) =
      2 ^ (m - 1) * (u ^ m + v ^ m) := by
    rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg_one]
    ring
  rwa [hsub] at hmul

/-- Power integrability criterion on $(0, T)$: $s \mapsto s^p \in L^1(0, T) \iff p > -1$. -/
theorem integrableOn_rpow_Ioo_iff {T p : ℝ} (hT : 0 < T) :
    IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioo 0 T) volume ↔ -1 < p := by
  constructor
  · intro hint
    by_contra hle
    push Not at hle
    let δ : ℝ := min 1 T
    have hδ_pos : 0 < δ := lt_min zero_lt_one hT
    have hint_δ : IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioo 0 δ) volume :=
      hint.mono_set (Ioo_subset_Ioo_right (min_le_right 1 T))
    have hdom : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioo 0 δ) volume := by
      refine hint_δ.mono' (measurable_inv.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs1 : s ≤ 1 := hs.2.le.trans (min_le_left 1 T)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.1.le), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs1 hle
    have hlog_bdd : ∀ ε ∈ Ioo 0 δ,
        Real.log (δ / ε) ≤ ∫ s in Ioo 0 δ, s⁻¹ := by
      intro ε hε
      have hlog_eq : Real.log (δ / ε) = ∫ s in Ioo ε δ, s⁻¹ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε.2.le,
          integral_inv_of_pos hε.1 hδ_pos]
      rw [hlog_eq]
      exact setIntegral_mono_set hdom
        (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ inv_nonneg.mpr hs.1.le)
        (Eventually.of_forall (Ioo_subset_Ioo_left hε.1.le))
    let M : ℝ := max 0 (∫ s in Ioo 0 δ, s⁻¹)
    let ε : ℝ := δ * Real.exp (-(M + 1))
    have hε_pos : 0 < ε := mul_pos hδ_pos (Real.exp_pos _)
    have hε_lt : ε < δ := by
      have hexp_lt : Real.exp (-(M + 1)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [le_max_left 0 (∫ s in Ioo 0 δ, s⁻¹)])
      simpa [ε] using mul_lt_mul_of_pos_left hexp_lt hδ_pos
    have hcontr := hlog_bdd ε ⟨hε_pos, hε_lt⟩
    have hdiv_eq : δ / ε = Real.exp (M + 1) := by
      dsimp [ε]
      rw [div_mul_eq_div_div, div_self hδ_pos.ne', one_div, Real.exp_neg, inv_inv]
    rw [hdiv_eq, Real.log_exp] at hcontr
    linarith [le_max_right 0 (∫ s in Ioo 0 δ, s⁻¹)]
  · intro hp
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hp
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le,
      integrableOn_Ioc_iff_integrableOn_Ioo] at hi
    exact hi

/-- Shifted power integrability on $(t_0, T)$:
$t \mapsto (T - t)^p \in L^1(t_0, T) \iff p > -1$. -/
theorem integrableOn_sub_rpow_Ioo_of_lt_iff {t₀ T p : ℝ} (ht₀ : t₀ < T) :
    IntegrableOn (fun t : ℝ ↦ (T - t) ^ p) (Ioo t₀ T) volume ↔ -1 < p := by
  have hT_pos : 0 < T - t₀ := sub_pos.mpr ht₀
  let e : ℝ ≃ₜ ℝ := Homeomorph.subLeft T
  have he_meas : Measurable e := (measurable_const.sub measurable_id)
  have himg : e ⁻¹' Ioo 0 (T - t₀) = Ioo t₀ T := by
    ext t
    simp only [e, Homeomorph.subLeft_apply, mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hpres := Measure.measurePreserving_sub_left volume T
  rw [← integrableOn_rpow_Ioo_iff hT_pos]
  have hcomp := hpres.integrableOn_comp_preimage (s := Ioo 0 (T - t₀))
    (f := fun s : ℝ ↦ s ^ p) e.measurableEmbedding
  change (fun t ↦ T - t) ⁻¹' Ioo 0 (T - t₀) = Ioo t₀ T at himg
  rw [himg] at hcomp
  exact hcomp

/-- Shifted power integrability on $(0, T)$: $t \mapsto (T - t)^p \in L^1(0, T) \iff p > -1$. -/
theorem integrableOn_sub_rpow_Ioo_iff {T p : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ (T - t) ^ p) (Ioo 0 T) volume ↔ -1 < p :=
  integrableOn_sub_rpow_Ioo_of_lt_iff hT

/-- Endpoint power integral formula $\int_a^1 r^p\,dr = (1 - a^{p+1})/(p+1)$ for $0 < a \le 1$
and $p \ne -1$. -/
theorem integral_rpow_Ioo_to_one {a p : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hp : p ≠ -1) :
    ∫ r in Ioo a 1, r ^ p = (1 - a ^ (p + 1)) / (p + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha1,
    integral_rpow (Or.inr ⟨hp, notMem_uIcc_of_lt ha0 (by positivity)⟩), Real.one_rpow]

/-! ### 2. Two-sided spatial $L^m(D)$ force bounds (`\eqref{eq:force-rate-m}`) -/

private lemma continuous_scaledH_space (P : AnnularBump) (t : ℝ) :
    Continuous (fun r ↦ P.scaledH r t) := by
  have hfn : (fun r ↦ P.scaledH r t) = fun r ↦ P.k (r / P.rescaleR t) / P.rescaleR t ^ 3 :=
    funext fun _ ↦ P.scaledH_def _ t
  rw [hfn]
  exact (P.contDiff_k.continuous.comp (continuous_id.div_const _)).div_const _

private lemma continuousOn_forceAmp_Ioi (P : AnnularBump) (α : ℝ) {t : ℝ} (ht : t < P.T) :
    ContinuousOn (fun r ↦ forceAmp P α r t) (Ioi 0) := by
  have heq : EqOn (fun r ↦ forceAmp P α r t)
      (fun r ↦ -r ^ α * P.scaledH r t - α ^ 2 * r ^ (α - 2) * P.scaledPhi r t -
        2 * α * r ^ (α - 1) * (deriv P.phi0 (r / P.rescaleR t) / P.rescaleR t ^ 2)) (Ioi 0) := by
    intro r _
    dsimp only
    rw [forceAmp_def, P.deriv_r_scaledPhi ht]
  refine ContinuousOn.congr ?_ heq
  have hdphi_cont : Continuous (fun r ↦ deriv P.phi0 (r / P.rescaleR t) / P.rescaleR t ^ 2) :=
    ((contDiff_infty_iff_deriv.mp P.contDiff_phi0).2.continuous.comp
      (continuous_id.div_const _)).div_const _
  have hrpow (p : ℝ) : ContinuousOn (fun r : ℝ ↦ r ^ p) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ hr ↦ Or.inl hr.ne'
  exact (((hrpow α).neg.mul (continuous_scaledH_space P t).continuousOn).sub
    ((continuousOn_const.mul (hrpow (α - 2))).mul
      (contDiff_scaledPhi_space ht).continuous.continuousOn)).sub
    ((continuousOn_const.mul (hrpow (α - 1))).mul hdphi_cont.continuousOn)

private lemma continuousOn_forceAmp_Ioo (P : AnnularBump) (α : ℝ) {t : ℝ} (ht : t < P.T) :
    ContinuousOn (fun r ↦ forceAmp P α r t) (Ioo 0 1) :=
  (continuousOn_forceAmp_Ioi P α ht).mono Ioo_subset_Ioi_self

private lemma integrableOn_radial_forceAmp_rpow (P : AnnularBump) (α m : ℝ) {t : ℝ} (ht : t < P.T)
    (hm : 1 ≤ m) :
    IntegrableOn (fun r ↦ r * |forceAmp P α r t| ^ m) (Ioo 0 1) volume := by
  have hm_pos : 0 < m := by linarith
  have hcont_Ioi : ContinuousOn (fun r ↦ r * |forceAmp P α r t| ^ m) (Ioi 0) :=
    continuousOn_id.mul ((continuousOn_forceAmp_Ioi P α ht).abs.rpow_const
      fun _ _ ↦ Or.inr hm_pos.le)
  have hcont_Icc : ContinuousOn (fun r ↦ r * |forceAmp P α r t| ^ m) (Icc 0 1) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      let δ : ℝ := min (1 / 2) (P.a * P.rescaleR t)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (mul_pos P.a_pos (P.rescaleR_pos ht))
      have hev : (fun ρ ↦ ρ * |forceAmp P α ρ t| ^ m) =ᶠ[𝓝[Icc 0 1] 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [nhdsWithin_mono (0 : ℝ) Icc_subset_Ici_self
          (Icc_mem_nhdsGE hδ_pos)] with ρ hρ
        rw [forceAmp_inner ht (hρ.2.trans (min_le_right _ _)), abs_zero,
          Real.zero_rpow hm_pos.ne', mul_zero]
      exact (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) 0)
        |>.congr_of_eventuallyEq hev (by simp)
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      exact (hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hr_pos)).continuousWithinAt
  have hcont_uIcc : ContinuousOn (fun r ↦ r * |forceAmp P α r t| ^ m) (uIcc 0 1) := by
    rwa [uIcc_of_le zero_le_one]
  have hi : IntervalIntegrable (fun r ↦ r * |forceAmp P α r t| ^ m) volume 0 1 :=
    hcont_uIcc.intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  exact hi

private lemma abs_forceAmp_le (P : AnnularBump) (α : ℝ) (hα0 : 0 < α) :
    ∃ C > 0, ∀ t : ℝ, t < P.T → ∀ r : ℝ, 0 < r →
      |forceAmp P α r t| ≤
        r ^ α * |P.scaledH r t| +
          (if r ≤ P.a * P.rescaleR t then 0 else C * (r ^ (α - 1) / (r ^ 2 + (P.T - t)))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := P.scaledPhi_pointwise
  refine ⟨(α ^ 2 + 2 * α) * C₀, by positivity, fun t ht r hr ↦ ?_⟩
  by_cases hinner : r ≤ P.a * P.rescaleR t
  · rw [ite_eq_left hinner, forceAmp_inner ht hinner, abs_zero]
    positivity [Real.rpow_nonneg hr.le α]
  · rw [ite_eq_right hinner, forceAmp_def]
    obtain ⟨hb1, hb2⟩ := hC₀ r hr.le t ht
    have hden_pos : 0 < r ^ 2 + (P.T - t) := by positivity [show 0 < P.T - t by linarith]
    have hr_sub2 : r ^ (α - 2) * r = r ^ (α - 1) := by
      have heq : α - 1 = (α - 2) + 1 := by ring
      rw [heq, Real.rpow_add hr, Real.rpow_one]
    have ht1 : |-r ^ α * P.scaledH r t| = r ^ α * |P.scaledH r t| := by
      rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hr α)]
    have ht2 : |α ^ 2 * r ^ (α - 2) * P.scaledPhi r t| ≤
        α ^ 2 * C₀ * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hα0),
        abs_of_pos (Real.rpow_pos_of_pos hr (α - 2))]
      calc α ^ 2 * r ^ (α - 2) * |P.scaledPhi r t|
          ≤ α ^ 2 * r ^ (α - 2) * (C₀ * (r / (r ^ 2 + (P.T - t)))) := by gcongr
        _ = α ^ 2 * C₀ * ((r ^ (α - 2) * r) / (r ^ 2 + (P.T - t))) := by ring
        _ = α ^ 2 * C₀ * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) := by rw [hr_sub2]
    have ht3 : |2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r| ≤
        2 * α * C₀ * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_pos (Real.rpow_pos_of_pos hr (α - 1))]
      calc 2 * α * r ^ (α - 1) * |deriv (fun ρ ↦ P.scaledPhi ρ t) r|
          ≤ 2 * α * r ^ (α - 1) * (C₀ / (r ^ 2 + (P.T - t))) := by gcongr
        _ = 2 * α * C₀ * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) := by ring
    calc |-r ^ α * P.scaledH r t - α ^ 2 * r ^ (α - 2) * P.scaledPhi r t -
            2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r|
        ≤ |-r ^ α * P.scaledH r t - α ^ 2 * r ^ (α - 2) * P.scaledPhi r t| +
            |2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r| := abs_sub _ _
      _ ≤ |-r ^ α * P.scaledH r t| + |α ^ 2 * r ^ (α - 2) * P.scaledPhi r t| +
            |2 * α * r ^ (α - 1) * deriv (fun ρ ↦ P.scaledPhi ρ t) r| := by
          gcongr; exact abs_sub _ _
      _ ≤ r ^ α * |P.scaledH r t| + α ^ 2 * C₀ * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) +
            2 * α * C₀ * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) := by
          rw [ht1]; gcongr
      _ = r ^ α * |P.scaledH r t| +
            (α ^ 2 + 2 * α) * C₀ * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) := by ring

private lemma integral_h_term_upper (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ t : ℝ, t < P.T →
      ∫ r in (0 : ℝ)..1, r * (r ^ α * |P.scaledH r t|) ^ m ≤
        C * (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by
  have hm_pos : 0 < m := by linarith
  have hexp_pos : 0 < α * m + 1 := by linarith [mul_pos hα0 hm_pos]
  obtain ⟨Mk, hMk_pos, hMk⟩ : ∃ Mk > 0, ∀ ρ : ℝ, |P.k ρ| ≤ Mk := by
    have hsupp : HasCompactSupport P.k :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun ρ hρ ↦ by
        by_contra hnot
        exact hρ (P.k_eq_zero_of_notMem_Ioo fun h ↦ hnot ⟨h.1.le, h.2.le⟩)
    obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous P.contDiff_k.continuous
    exact ⟨max 1 M, by positivity, fun ρ ↦ (Real.norm_eq_abs _ ▸ hM ρ).trans (le_max_right 1 M)⟩
  let C : ℝ :=
    Mk ^ m * P.b ^ (α * m + 2) / (α * m + 2) * (2 : ℝ) ^ ((α * m + 2 - 3 * m) / 2)
  refine ⟨C, by positivity [P.b_pos], fun t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := by linarith
  have hR_pos : 0 < P.rescaleR t := P.rescaleR_pos ht
  let g : ℝ → ℝ := fun r ↦
    if r ≤ P.b * P.rescaleR t then (Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m + 1) else 0
  have hdom : ∀ r ∈ Icc (0 : ℝ) 1, r * (r ^ α * |P.scaledH r t|) ^ m ≤ g r := by
    rintro r ⟨hr0, _⟩
    by_cases h0 : r = 0
    · subst h0
      simp only [zero_mul, g]
      split_ifs <;> positivity
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
      dsimp only [g]
      split_ifs with hbr
      · have hH_le : |P.scaledH r t| ≤ Mk / P.rescaleR t ^ 3 := by
          rw [P.scaledH_def, abs_div, abs_of_pos (pow_pos hR_pos 3)]
          exact div_le_div_of_nonneg_right (hMk _) (pow_nonneg hR_pos.le 3)
        have hpow :
            (r ^ α * |P.scaledH r t|) ^ m ≤ (Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hr_pos.le α) (abs_nonneg _), mul_comm,
            ← Real.rpow_mul hr_pos.le]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) hH_le hm_pos.le) (Real.rpow_nonneg hr_pos.le _)
        have hr_mul : r * ((Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m)) =
            (Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m + 1) := by
          rw [Real.rpow_add hr_pos, Real.rpow_one]; ring
        calc r * (r ^ α * |P.scaledH r t|) ^ m
            ≤ r * ((Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m)) :=
              mul_le_mul_of_nonneg_left hpow hr_pos.le
          _ = (Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m + 1) := hr_mul
      · push Not at hbr
        obtain ⟨-, -, hh0⟩ := P.scaledPhi_outer ht hbr.le
        rw [hh0, abs_zero, mul_zero, Real.zero_rpow hm_pos.ne', mul_zero]
  have hint_lhs :
      IntervalIntegrable (fun r ↦ r * (r ^ α * |P.scaledH r t|) ^ m) volume 0 1 := by
    have hcont : ContinuousOn (fun r ↦ r * (r ^ α * |P.scaledH r t|) ^ m) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro r _
      exact (continuous_id.mul ((continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).mul
        (continuous_scaledH_space P t).abs |>.rpow_const
          fun _ ↦ Or.inr hm_pos.le)).continuousWithinAt
    exact hcont.intervalIntegrable
  have hint_rhs : IntervalIntegrable g volume 0 1 := by
    have hi_pow : IntervalIntegrable
        (fun r : ℝ ↦ (Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m + 1)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α * m + 1)).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi_pow ⊢
    exact hi_pow.indicator measurableSet_Iic
  have hle1 : ∫ r in (0 : ℝ)..1, r * (r ^ α * |P.scaledH r t|) ^ m ≤ ∫ r in (0 : ℝ)..1, g r :=
    intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hdom
  have hle2 : ∫ r in (0 : ℝ)..1, g r ≤
      ∫ r in (0 : ℝ)..(P.b * P.rescaleR t),
        (Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m + 1) := by
    have hbR_pos : 0 < P.b * P.rescaleR t := mul_pos P.b_pos hR_pos
    rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hbR_pos.le]
    have hg_ind : g = (Iic (P.b * P.rescaleR t)).indicator
        (fun r ↦ (Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m + 1)) := by
      ext r; simp [g, indicator]
    have hinter : Ioc (0 : ℝ) 1 ∩ Iic (P.b * P.rescaleR t) =
        Ioc (0 : ℝ) (min 1 (P.b * P.rescaleR t)) := by
      ext r; simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]; tauto
    rw [hg_ind, setIntegral_indicator measurableSet_Iic, hinter]
    refine setIntegral_mono_set
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α * m + 1)).const_mul _
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hbR_pos.le).mp)
      (ae_restrict_mem measurableSet_Ioc |>.mono fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hr.1.le _))
      (Eventually.of_forall (Ioc_subset_Ioc_right (min_le_right 1 _)))
  have hcalc : ∫ r in (0 : ℝ)..(P.b * P.rescaleR t),
      (Mk / P.rescaleR t ^ 3) ^ m * r ^ (α * m + 1) =
      C * (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < α * m + 1)),
      Real.zero_rpow (by linarith), sub_zero]
    have hR_pow : P.rescaleR t = (2 * (P.T - t)) ^ ((1 : ℝ) / 2) := by
      rw [P.rescaleR_def, Real.sqrt_eq_rpow]
    have h1 : (Mk / P.rescaleR t ^ 3) ^ m =
        Mk ^ m * (P.rescaleR t) ^ (-(3 * m)) := by
      rw [Real.div_rpow hMk_pos.le (pow_nonneg hR_pos.le 3), div_eq_mul_inv,
        ← Real.rpow_natCast (P.rescaleR t) 3, ← Real.rpow_mul hR_pos.le,
        ← Real.rpow_neg hR_pos.le]
      ring_nf
    have h2 : (P.b * P.rescaleR t) ^ (α * m + 1 + 1) =
        P.b ^ (α * m + 2) * P.rescaleR t ^ (α * m + 1 + 1) := by
      rw [Real.mul_rpow P.b_pos.le hR_pos.le]
      ring_nf
    rw [h1, h2, hR_pow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      Real.mul_rpow zero_le_two hs_pos.le, Real.mul_rpow zero_le_two hs_pos.le]
    have hcomb_s : (P.T - t) ^ (((1 : ℝ) / 2) * (-(3 * m))) *
        (P.T - t) ^ (((1 : ℝ) / 2) * (α * m + 1 + 1)) =
        (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by
      rw [← Real.rpow_add hs_pos]
      congr 1; ring
    have hcomb_2 : (2 : ℝ) ^ (((1 : ℝ) / 2) * (-(3 * m))) *
        (2 : ℝ) ^ (((1 : ℝ) / 2) * (α * m + 1 + 1)) =
        (2 : ℝ) ^ ((α * m + 2 - 3 * m) / 2) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1; ring
    calc Mk ^ m * (2 ^ ((1 / 2 : ℝ) * -(3 * m)) * (P.T - t) ^ ((1 / 2 : ℝ) * -(3 * m))) *
          (P.b ^ (α * m + 2) *
            (2 ^ ((1 / 2 : ℝ) * (α * m + 1 + 1)) * (P.T - t) ^ ((1 / 2 : ℝ) * (α * m + 1 + 1))) /
            (α * m + 1 + 1))
        = (Mk ^ m * P.b ^ (α * m + 2) / (α * m + 2) *
            (2 ^ ((1 / 2 : ℝ) * -(3 * m)) * 2 ^ ((1 / 2 : ℝ) * (α * m + 1 + 1)))) *
          ((P.T - t) ^ ((1 / 2 : ℝ) * -(3 * m)) *
            (P.T - t) ^ ((1 / 2 : ℝ) * (α * m + 1 + 1))) := by ring
      _ = C * (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by rw [hcomb_2, hcomb_s]
  exact (hle1.trans hle2).trans_eq hcalc

private lemma integral_rem_term_upper (P : AnnularBump) {α m : ℝ} (hα1 : α < 1) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ t : ℝ, t < P.T →
      ∫ r in Ioo (P.a * P.rescaleR t) 1,
        r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m ≤
        C * (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by
  have hm_pos : 0 < m := by linarith
  let p : ℝ := 1 + (α - 1) * m - 2 * m
  have hp_lt : p < -1 := by
    have h1 : (3 - α) * m > 2 := by nlinarith
    dsimp [p]; linarith
  have hp1_neg : p + 1 < 0 := by linarith
  have hp1_eq : p + 1 = -((3 - α) * m - 2) := by dsimp [p]; ring
  let C : ℝ := (P.a * Real.sqrt 2) ^ (p + 1) / (-(p + 1))
  have ha2_pos : 0 < P.a * Real.sqrt 2 := by positivity [P.a_pos]
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos ha2_pos _) (by linarith)
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := by linarith
  have hR_pos : 0 < P.rescaleR t := P.rescaleR_pos ht
  have haR_pos : 0 < P.a * P.rescaleR t := mul_pos P.a_pos hR_pos
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioi (P.a * P.rescaleR t)) volume :=
    integrableOn_Ioi_rpow_of_lt hp_lt haR_pos
  have hdom : ∀ r ∈ Ioo (P.a * P.rescaleR t) 1,
      r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m ≤ r ^ p := by
    intro r hr
    have hr_pos : 0 < r := lt_trans haR_pos hr.1
    have hden_ge : r ^ 2 ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_right hs_pos.le
    have hquot : r ^ (α - 1) / (r ^ 2 + (P.T - t)) ≤ r ^ (α - 1) / r ^ 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _) (sq_pos_of_pos hr_pos) hden_ge
    calc r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m
        ≤ r * (r ^ (α - 1) / r ^ 2) ^ m := by gcongr
      _ = r ^ p := by
          rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le _) (sq_nonneg r),
            ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le,
            div_eq_mul_inv, ← Real.rpow_neg hr_pos.le, ← mul_assoc, mul_comm r,
            ← Real.rpow_add_one hr_pos.ne', ← Real.rpow_add hr_pos]
          dsimp [p]; congr 1; ring
  have hint_Ioo : IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioo (P.a * P.rescaleR t) 1) volume :=
    hint_Ioi.mono_set Ioo_subset_Ioi_self
  have hle1 : ∫ r in Ioo (P.a * P.rescaleR t) 1,
      r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m ≤
      ∫ r in Ioo (P.a * P.rescaleR t) 1, r ^ p :=
    setIntegral_mono_on
      (hint_Ioo.mono' (measurable_id.mul ((measurable_id.pow_const _).div
        ((measurable_id.pow_const 2).add measurable_const) |>.pow_const m)).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦ by
          have hr_pos : 0 < r := lt_trans haR_pos hr.1
          rw [Real.norm_of_nonneg (by positivity)]
          exact hdom r hr))
      hint_Ioo measurableSet_Ioo hdom
  have hle2 : ∫ r in Ioo (P.a * P.rescaleR t) 1, r ^ p ≤
      ∫ r in Ioi (P.a * P.rescaleR t), r ^ p :=
    setIntegral_mono_set hint_Ioi
      (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦
        Real.rpow_nonneg (lt_trans haR_pos hr).le _)
      (Eventually.of_forall Ioo_subset_Ioi_self)
  have heval : ∫ r in Ioi (P.a * P.rescaleR t), r ^ p =
      C * (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by
    rw [integral_Ioi_rpow_of_lt hp_lt haR_pos]
    have haR_eq : P.a * P.rescaleR t = (P.a * Real.sqrt 2) * (P.T - t) ^ ((1 : ℝ) / 2) := by
      rw [P.rescaleR_def, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (P.T - t)]
      ring
    rw [haR_eq, Real.mul_rpow ha2_pos.le (Real.rpow_nonneg hs_pos.le _),
      ← Real.rpow_mul hs_pos.le]
    have hexp_s : ((1 : ℝ) / 2) * (p + 1) = -((3 - α) * m - 2) / 2 := by
      rw [hp1_eq]; ring
    rw [hexp_s]
    dsimp [C]
    field_simp [hp1_neg.ne]
  exact (hle1.trans hle2).trans_eq heval

/-- Upper spatial $L^m(D)$ bound in `\eqref{eq:force-rate-m}` for $0 < \alpha < 1$ and
$1 \le m < \infty$. -/
theorem force_eLpNorm_upper (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) :
    ∃ C > 0, ∀ t : ℝ, t < P.T →
      (eLpNorm (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤
        C * (P.T - t) ^ (-(3 - α) / 2 + 1 / m) := by
  have hm_pos : 0 < m := by linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_forceAmp_le P α hα0
  obtain ⟨Ch, hCh_pos, hCh⟩ := integral_h_term_upper P hα0 hm
  obtain ⟨Cr, hCr_pos, hCr⟩ := integral_rem_term_upper P hα1 hm
  let K : ℝ := 2 * Real.pi * (2 ^ (m - 1) * (Ch + C₁ ^ m * Cr))
  refine ⟨K ^ (1 / m), Real.rpow_pos_of_pos (by positivity [Real.pi_pos]) _, fun t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := by linarith
  have hF_aes : AEStronglyMeasurable (fun r ↦ forceAmp P α r t)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (continuousOn_forceAmp_Ioo P α ht).aestronglyMeasurable measurableSet_Ioo
  have hint_F := integrableOn_radial_forceAmp_rpow P α m ht hm
  have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow hF_aes hm hint_F
  let gRem : ℝ → ℝ := fun r ↦
    if r ≤ P.a * P.rescaleR t then 0
    else C₁ ^ m * (r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m)
  have hint_h : IntervalIntegrable (fun r ↦ r * (r ^ α * |P.scaledH r t|) ^ m) volume 0 1 := by
    have hcont : ContinuousOn (fun r ↦ r * (r ^ α * |P.scaledH r t|) ^ m) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro r _
      exact (continuous_id.mul ((continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).mul
        (continuous_scaledH_space P t).abs |>.rpow_const
          fun _ ↦ Or.inr hm_pos.le)).continuousWithinAt
    exact hcont.intervalIntegrable
  have hint_gRem : IntervalIntegrable gRem volume 0 1 := by
    let p : ℝ := 1 + (α - 1) * m - 2 * m
    have hp_lt : p < -1 := by
      have h1 : (3 - α) * m > 2 := by nlinarith
      dsimp [p]; linarith
    have haR_pos : 0 < P.a * P.rescaleR t := mul_pos P.a_pos (P.rescaleR_pos ht)
    have hint_Ioi : IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioi (P.a * P.rescaleR t)) volume :=
      integrableOn_Ioi_rpow_of_lt hp_lt haR_pos
    have hint_Ioi_mul : IntegrableOn
        (fun r ↦ C₁ ^ m * (r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m))
        (Ioi (P.a * P.rescaleR t)) volume := by
      refine (hint_Ioi.const_mul (C₁ ^ m)).mono'
        ((measurable_const.mul (measurable_id.mul ((measurable_id.pow_const _).div
          ((measurable_id.pow_const 2).add measurable_const) |>.pow_const m))).aestronglyMeasurable)
        (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦ ?_)
      have hr_pos : 0 < r := lt_trans haR_pos hr
      have hden_ge : r ^ 2 ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_right hs_pos.le
      have hquot : r ^ (α - 1) / (r ^ 2 + (P.T - t)) ≤ r ^ (α - 1) / r ^ 2 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _) (sq_pos_of_pos hr_pos) hden_ge
      rw [Real.norm_of_nonneg (by positivity)]
      calc C₁ ^ m * (r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m)
          ≤ C₁ ^ m * (r * (r ^ (α - 1) / r ^ 2) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hquot hm_pos.le) hr_pos.le) (by positivity)
        _ = C₁ ^ m * r ^ p := by
            congr 1
            rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le _) (sq_nonneg r),
              ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg hr_pos.le, ← mul_assoc, mul_comm r,
              ← Real.rpow_add_one hr_pos.ne', ← Real.rpow_add hr_pos]
            dsimp [p]; congr 1; ring
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
    have hint_ind : IntegrableOn
        ((Iic (P.a * P.rescaleR t))ᶜ.indicator
          (fun r ↦ C₁ ^ m * (r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m)))
        (Ioc 0 1) volume :=
      (integrableOn_indicator_iff (hs := measurableSet_Iic.compl.nullMeasurableSet)).mpr
        (hint_Ioi_mul.mono_set fun r hr ↦ not_le.mp hr.1)
    refine hint_ind.congr_fun (fun r _ ↦ ?_) measurableSet_Ioc
    by_cases hr : r ≤ P.a * P.rescaleR t <;> simp [gRem, Set.indicator, hr]
  have hpoint : ∀ r ∈ Icc (0 : ℝ) 1,
      r * |forceAmp P α r t| ^ m ≤
        2 ^ (m - 1) * (r * (r ^ α * |P.scaledH r t|) ^ m + gRem r) := by
    rintro r ⟨hr0, _⟩
    by_cases h0 : r = 0
    · subst h0
      simp only [zero_mul, gRem]
      split_ifs <;> positivity
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
      have hF_le := hC₁ t ht r hr_pos
      have hpow := (Real.rpow_le_rpow (abs_nonneg _) hF_le hm_pos.le).trans
        (add_rpow_le_two_rpow_mul (by positivity [Real.rpow_nonneg hr_pos.le α])
          (by split_ifs <;> positivity [Real.rpow_nonneg hr_pos.le (α - 1)]) hm)
      have hrem_pow :
          (if r ≤ P.a * P.rescaleR t then (0 : ℝ)
            else C₁ * (r ^ (α - 1) / (r ^ 2 + (P.T - t)))) ^ m * r = gRem r := by
        dsimp only [gRem]
        split_ifs
        · rw [Real.zero_rpow hm_pos.ne', zero_mul]
        · rw [Real.mul_rpow hC₁_pos.le (by positivity [Real.rpow_nonneg hr_pos.le (α - 1)])]
          ring
      calc r * |forceAmp P α r t| ^ m
          ≤ r * (2 ^ (m - 1) * ((r ^ α * |P.scaledH r t|) ^ m +
              (if r ≤ P.a * P.rescaleR t then 0
                else C₁ * (r ^ (α - 1) / (r ^ 2 + (P.T - t)))) ^ m)) :=
            mul_le_mul_of_nonneg_left hpow hr_pos.le
        _ = 2 ^ (m - 1) * (r * (r ^ α * |P.scaledH r t|) ^ m +
              (if r ≤ P.a * P.rescaleR t then 0
                else C₁ * (r ^ (α - 1) / (r ^ 2 + (P.T - t)))) ^ m * r) := by ring
        _ = 2 ^ (m - 1) * (r * (r ^ α * |P.scaledH r t|) ^ m + gRem r) := by rw [hrem_pow]
  have hint_F_ii : IntervalIntegrable (fun r ↦ r * |forceAmp P α r t| ^ m) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hint_F
  have hle_int1 := intervalIntegral.integral_mono_on zero_le_one hint_F_ii
    ((hint_h.add hint_gRem).const_mul (2 ^ (m - 1))) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hint_h hint_gRem] at hle_int1
  have hgRem_le : ∫ r in (0 : ℝ)..1, gRem r ≤
      C₁ ^ m * Cr * (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hsplit : ∫ r in Ioo (0 : ℝ) 1, gRem r ≤
        ∫ r in Ioo (P.a * P.rescaleR t) 1,
          C₁ ^ m * (r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m) := by
      have hg_eq : ∫ r in Ioo (0 : ℝ) 1, gRem r =
          ∫ r in Ioo (0 : ℝ) 1 ∩ (Iic (P.a * P.rescaleR t))ᶜ,
            C₁ ^ m * (r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m) := by
        have hg_ind : gRem = (Iic (P.a * P.rescaleR t))ᶜ.indicator
            (fun r ↦ C₁ ^ m * (r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m)) := by
          ext r
          by_cases hr : r ≤ P.a * P.rescaleR t <;> simp [gRem, Set.indicator, hr]
        rw [hg_ind, setIntegral_indicator measurableSet_Iic.compl]
      rw [hg_eq]
      have hsub : Ioo (0 : ℝ) 1 ∩ (Iic (P.a * P.rescaleR t))ᶜ ⊆
          Ioo (P.a * P.rescaleR t) 1 := by
        intro r hr; exact ⟨not_le.mp hr.2, hr.1.2⟩
      have hint_gRem_Ioo : IntegrableOn gRem (Ioo 0 1) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_gRem).mono_set
          Ioo_subset_Ioc_self
      have hint_big : IntegrableOn
          (fun r ↦ C₁ ^ m * (r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m))
          (Ioo (P.a * P.rescaleR t) 1) volume :=
        (hint_gRem_Ioo.mono_set (Ioo_subset_Ioo
          (mul_pos P.a_pos (P.rescaleR_pos ht)).le le_rfl)).congr_fun
          (fun r hr ↦ by dsimp only [gRem]; rw [ite_eq_right (not_le.mpr hr.1)]) measurableSet_Ioo
      exact setIntegral_mono_set hint_big
        (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦ by
          have hr_pos : 0 < r := lt_trans (mul_pos P.a_pos (P.rescaleR_pos ht)) hr.1
          positivity [Real.rpow_nonneg hr_pos.le (α - 1)])
        (Eventually.of_forall hsub)
    rw [integral_const_mul] at hsplit
    calc ∫ r in Ioo (0 : ℝ) 1, gRem r
        ≤ C₁ ^ m * ∫ r in Ioo (P.a * P.rescaleR t) 1,
            r * (r ^ (α - 1) / (r ^ 2 + (P.T - t))) ^ m := hsplit
      _ ≤ C₁ ^ m * (Cr * (P.T - t) ^ (-((3 - α) * m - 2) / 2)) :=
          mul_le_mul_of_nonneg_left (hCr t ht) (by positivity)
      _ = C₁ ^ m * Cr * (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by ring
  have hsum_le :
      2 * Real.pi * ∫ r in (0 : ℝ)..1, r * |forceAmp P α r t| ^ m ≤
        K * (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by
    calc 2 * Real.pi * ∫ r in (0 : ℝ)..1, r * |forceAmp P α r t| ^ m
        ≤ 2 * Real.pi * (2 ^ (m - 1) *
            ((∫ r in (0 : ℝ)..1, r * (r ^ α * |P.scaledH r t|) ^ m) +
              ∫ r in (0 : ℝ)..1, gRem r)) :=
          mul_le_mul_of_nonneg_left hle_int1 (by positivity [Real.pi_pos])
      _ ≤ 2 * Real.pi * (2 ^ (m - 1) *
            (Ch * (P.T - t) ^ (-((3 - α) * m - 2) / 2) +
              C₁ ^ m * Cr * (P.T - t) ^ (-((3 - α) * m - 2) / 2))) := by
          gcongr
          exact hCh t ht
      _ = K * (P.T - t) ^ (-((3 - α) * m - 2) / 2) := by dsimp [K]; ring
  have hbase_le :
      (eLpNorm (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ m ≤
        (K ^ (1 / m) * (P.T - t) ^ (-(3 - α) / 2 + 1 / m)) ^ m := by
    have hsw : (fun x ↦ swirlForce P α (x, t)) = pureSwirlVec (fun r ↦ forceAmp P α r t) := rfl
    rw [hsw, hnorm_pow, Real.mul_rpow (Real.rpow_nonneg (by positivity [Real.pi_pos]) _)
      (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul (by positivity [Real.pi_pos]),
      ← Real.rpow_mul hs_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hexp_eq : (-(3 - α) / 2 + 1 / m) * m = -((3 - α) * m - 2) / 2 := by
      field_simp [hm_pos.ne']
      ring
    rwa [hexp_eq]
  have h1 := Real.rpow_le_rpow
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) hbase_le (one_div_nonneg.mpr hm_pos.le)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hm_pos.ne', Real.rpow_one, Real.rpow_one] at h1
  exact h1

/-- Lower spatial $L^m(D)$ bound in `\eqref{eq:force-rate-m}` for $0 < \alpha < 1$ and
$1 \le m < \infty$ near $t \uparrow T$. -/
theorem force_eLpNorm_lower (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) :
    ∃ c > 0, ∃ tₘ < P.T, 0 ≤ tₘ ∧ ∀ t ∈ Ioo tₘ P.T,
      c * (P.T - t) ^ (-(3 - α) / 2 + 1 / m) ≤
        (eLpNorm (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal := by
  have hm_pos : 0 < m := by linarith
  let B : ℝ := ((3 - α) * m - 2) / 2
  have hB_pos : 0 < B := by
    have h1 : (3 - α) * m > 2 := by nlinarith
    dsimp [B]; linarith
  let tₘ : ℝ := max 0 (P.T - 1 / (32 * P.b ^ 2))
  have htₘ_lt : tₘ < P.T := by
    apply max_lt P.T_pos
    have hpos : 0 < 1 / (32 * P.b ^ 2) := by positivity [P.b_pos]
    linarith
  let κ : ℝ := 2 * Real.pi * (P.beta * α * (2 - α)) ^ m *
    ((1 - (2 : ℝ) ^ (-(2 * B))) / (2 * B)) * (P.b * Real.sqrt 2) ^ (-(2 * B))
  have hκ_pos : 0 < κ := by
    have h2B_gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * B) := Real.one_lt_rpow one_lt_two (by positivity)
    have h2B_inv_lt1 : (2 : ℝ) ^ (-(2 * B)) < 1 := by
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ h2B_gt1
    positivity [Real.pi_pos, P.beta_pos, P.b_pos, show 0 < 2 - α by linarith,
      show 0 < 1 - (2 : ℝ) ^ (-(2 * B)) by linarith]
  refine ⟨κ ^ (1 / m), Real.rpow_pos_of_pos hκ_pos _, tₘ, htₘ_lt, le_max_left _ _, fun t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
  have hR_pos : 0 < P.rescaleR t := P.rescaleR_pos ht.2
  let a₀ : ℝ := P.b * P.rescaleR t
  have ha₀_pos : 0 < a₀ := mul_pos P.b_pos hR_pos
  have ha₀_le_quarter : a₀ ≤ 1 / 4 := by
    have hs_lt : P.T - t < 1 / (32 * P.b ^ 2) := by
      have hge : P.T - 1 / (32 * P.b ^ 2) < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      linarith
    have hsq : a₀ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      dsimp [a₀]
      rw [mul_pow, P.rescaleR_sq ht.2.le]
      have hmul : P.b ^ 2 * (2 * (P.T - t)) ≤ P.b ^ 2 * (2 * (1 / (32 * P.b ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_lt.le zero_le_two) (sq_nonneg _)
      have hsimpl : P.b ^ 2 * (2 * (1 / (32 * P.b ^ 2))) = (1 / 4 : ℝ) ^ 2 := by
        field_simp [P.b_pos.ne']
        norm_num
      linarith
    nlinarith [ha₀_pos]
  have ha₀_le_half : a₀ ≤ 1 / 2 := ha₀_le_quarter.trans (by norm_num)
  have hF_aes : AEStronglyMeasurable (fun r ↦ forceAmp P α r t)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (continuousOn_forceAmp_Ioo P α ht.2).aestronglyMeasurable measurableSet_Ioo
  have hint_F := integrableOn_radial_forceAmp_rpow P α m ht.2 hm
  have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow hF_aes hm hint_F
  let p : ℝ := 1 - (3 - α) * m
  have hp_eq : p = -2 * B - 1 := by dsimp [p, B]; ring
  have hp1_eq : p + 1 = -(2 * B) := by dsimp [p, B]; ring
  have hp_ne : p ≠ -1 := by rw [hp_eq]; linarith
  have hsub_int : ∫ r in (0 : ℝ)..1, r * |forceAmp P α r t| ^ m ≥
      ∫ r in Ioo a₀ (1 / 2), (P.beta * α * (2 - α)) ^ m * r ^ p := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hsub_set : Ioo a₀ (1 / 2) ⊆ Ioo (0 : ℝ) 1 :=
      Ioo_subset_Ioo ha₀_pos.le (by norm_num)
    have hle1 : ∫ r in Ioo a₀ (1 / 2), r * |forceAmp P α r t| ^ m ≤
        ∫ r in Ioo (0 : ℝ) 1, r * |forceAmp P α r t| ^ m :=
      setIntegral_mono_set hint_F
        (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦
          mul_nonneg hr.1.le (Real.rpow_nonneg (abs_nonneg _) _))
        (Eventually.of_forall hsub_set)
    have hcongr : ∀ r ∈ Ioo a₀ (1 / 2),
        (P.beta * α * (2 - α)) ^ m * r ^ p = r * |forceAmp P α r t| ^ m := by
      intro r hr
      have hr_pos : 0 < r := lt_trans ha₀_pos hr.1
      rw [forceAmp_outer ht.2 hr.1.le]
      have habs : |-P.beta * α * (2 - α) * r ^ (α - 3)| =
          P.beta * α * (2 - α) * r ^ (α - 3) := by
        have hpos_val : 0 < P.beta * α * (2 - α) * r ^ (α - 3) := by
          positivity [P.beta_pos, show 0 < 2 - α by linarith, Real.rpow_pos_of_pos hr_pos (α - 3)]
        have hneg_eq : -P.beta * α * (2 - α) * r ^ (α - 3) =
            -(P.beta * α * (2 - α) * r ^ (α - 3)) := by ring
        rw [hneg_eq, abs_neg, abs_of_pos hpos_val]
      rw [habs, Real.mul_rpow (by positivity [P.beta_pos, show 0 < 2 - α by linarith])
        (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_mul hr_pos.le]
      calc (P.beta * α * (2 - α)) ^ m * r ^ p
          = (P.beta * α * (2 - α)) ^ m * (r * r ^ ((α - 3) * m)) := by
            congr 1
            rw [← Real.rpow_one_add' hr_pos.le (by linarith)]
            dsimp [p]; congr 1; ring
        _ = r * ((P.beta * α * (2 - α)) ^ m * r ^ ((α - 3) * m)) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    exact hle1
  have heval_sub : ∫ r in Ioo a₀ (1 / 2), (P.beta * α * (2 - α)) ^ m * r ^ p =
      (P.beta * α * (2 - α)) ^ m * ((a₀ ^ (-(2 * B)) - (1 / 2 : ℝ) ^ (-(2 * B))) / (2 * B)) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha₀_le_half,
      integral_rpow (Or.inr ⟨hp_ne, notMem_uIcc_of_lt ha₀_pos (by positivity)⟩), hp1_eq]
    congr 1
    field_simp [hB_pos.ne']
    ring
  have hhalf_le : (1 / 2 : ℝ) ^ (-(2 * B)) ≤ (2 : ℝ) ^ (-(2 * B)) * a₀ ^ (-(2 * B)) := by
    have hprod : (2 : ℝ) * a₀ ≤ 1 / 2 := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two ha₀_pos) hprod
      (by linarith : -(2 * B) ≤ 0)
    rwa [Real.mul_rpow zero_le_two ha₀_pos.le] at hpow
  have hdiff_ge : (1 - (2 : ℝ) ^ (-(2 * B))) * a₀ ^ (-(2 * B)) ≤
      a₀ ^ (-(2 * B)) - (1 / 2 : ℝ) ^ (-(2 * B)) := by linarith
  have ha₀_pow : a₀ ^ (-(2 * B)) =
      (P.b * Real.sqrt 2) ^ (-(2 * B)) * (P.T - t) ^ (-B) := by
    have ha₀_eq : a₀ = (P.b * Real.sqrt 2) * (P.T - t) ^ ((1 : ℝ) / 2) := by
      dsimp [a₀]
      rw [P.rescaleR_def, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (P.T - t)]
      ring
    rw [ha₀_eq, Real.mul_rpow (by positivity [P.b_pos]) (Real.rpow_nonneg hs_pos.le _),
      ← Real.rpow_mul hs_pos.le]
    congr 2; ring
  have hlow_pow :
      (κ ^ (1 / m) * (P.T - t) ^ (-(3 - α) / 2 + 1 / m)) ^ m ≤
        (eLpNorm (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ m := by
    have hsw : (fun x ↦ swirlForce P α (x, t)) = pureSwirlVec (fun r ↦ forceAmp P α r t) := rfl
    rw [hsw, hnorm_pow, Real.mul_rpow (Real.rpow_nonneg hκ_pos.le _)
      (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul hκ_pos.le,
      ← Real.rpow_mul hs_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hexp_eq : (-(3 - α) / 2 + 1 / m) * m = -B := by
      dsimp [B]; field_simp [hm_pos.ne']; ring
    rw [hexp_eq]
    have hc_nonneg : 0 ≤ (P.beta * α * (2 - α)) ^ m :=
      by positivity [P.beta_pos, show 0 < 2 - α by linarith]
    calc κ * (P.T - t) ^ (-B)
        = 2 * Real.pi * ((P.beta * α * (2 - α)) ^ m *
            (((1 - (2 : ℝ) ^ (-(2 * B))) * a₀ ^ (-(2 * B))) / (2 * B))) := by
          rw [ha₀_pow]; dsimp [κ]; ring
      _ ≤ 2 * Real.pi * ((P.beta * α * (2 - α)) ^ m *
            ((a₀ ^ (-(2 * B)) - (1 / 2 : ℝ) ^ (-(2 * B))) / (2 * B))) := by
          gcongr
      _ = 2 * Real.pi * ∫ r in Ioo a₀ (1 / 2), (P.beta * α * (2 - α)) ^ m * r ^ p := by
          rw [heval_sub]
      _ ≤ 2 * Real.pi * ∫ r in (0 : ℝ)..1, r * |forceAmp P α r t| ^ m :=
          mul_le_mul_of_nonneg_left hsub_int (by positivity [Real.pi_pos])
  have h1 := Real.rpow_le_rpow
    (Real.rpow_nonneg (by positivity) _) hlow_pow (one_div_nonneg.mpr hm_pos.le)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_one_div_cancel hm_pos.ne', Real.rpow_one, Real.rpow_one] at h1
  exact h1

/-- Two-sided spatial $L^m(D)$ force rate `\eqref{eq:force-rate-m}`:
$c_m (T - t)^{-(3-\alpha)/2 + 1/m} \le \|f(t)\|_{L^m(D)} \le C_m (T - t)^{-(3-\alpha)/2 + 1/m}$
for $t_m < t < T$. -/
theorem force_eLpNorm_rate (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) :
    ∃ c C tₘ : ℝ, 0 < c ∧ 0 < C ∧ tₘ < P.T ∧ 0 ≤ tₘ ∧ ∀ t ∈ Ioo tₘ P.T,
      c * (P.T - t) ^ (-(3 - α) / 2 + 1 / m) ≤
        (eLpNorm (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ∧
      (eLpNorm (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤
        C * (P.T - t) ^ (-(3 - α) / 2 + 1 / m) := by
  obtain ⟨C, hC, hup⟩ := force_eLpNorm_upper P hα0 hα1 hm
  obtain ⟨c, hc, tₘ, htₘ, htₘ0, hlow⟩ := force_eLpNorm_lower P hα0 hα1 hm
  exact ⟨c, C, tₘ, hc, hC, htₘ, htₘ0, fun t ht ↦ ⟨hlow t ht, hup t ht.2⟩⟩

/-! ### 3. Exact mixed-norm classification (`\eqref{eq:force-iff}`) -/

private lemma force_memLp_slice (P : AnnularBump) (α m : ℝ) {t : ℝ} (ht : t < P.T) (hm : 1 ≤ m) :
    MemLp (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas := by
  rw [show (fun x ↦ swirlForce P α (x, t)) = pureSwirlVec (fun r ↦ forceAmp P α r t) from rfl,
    memLp_pureSwirlVec_iff
      ((continuousOn_forceAmp_Ioo P α ht).aestronglyMeasurable measurableSet_Ioo) hm]
  exact integrableOn_radial_forceAmp_rpow P α m ht hm

private lemma aestronglyMeasurable_eLpNorm_force (P : AnnularBump) (α m : ℝ) (hm : 1 ≤ m) :
    AEStronglyMeasurable
      (fun t ↦ (eLpNorm (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal)
      (timeIntervalMeas P.T) := by
  have hm_pos : 0 < m := by linarith
  have hprod_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ q.1 * |forceAmp P α q.1 q.2| ^ m) (Ioo 0 1 ×ˢ Ioo 0 P.T) := by
    have hF_eq : EqOn (fun q : ℝ × ℝ ↦ forceAmp P α q.1 q.2)
        (fun q : ℝ × ℝ ↦ -q.1 ^ α * P.scaledH q.1 q.2 -
          α ^ 2 * q.1 ^ (α - 2) * P.scaledPhi q.1 q.2 -
          2 * α * q.1 ^ (α - 1) *
            (deriv P.phi0 (q.1 / P.rescaleR q.2) / P.rescaleR q.2 ^ 2))
        (Ioo 0 1 ×ˢ Ioo 0 P.T) := by
      intro q hq
      dsimp only
      rw [forceAmp_def, P.deriv_r_scaledPhi hq.2.2]
    have hR_cont : ContinuousOn (fun q : ℝ × ℝ ↦ P.rescaleR q.2) (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      P.contDiffOn_rescaleR.continuousOn.comp continuousOn_snd fun _ hq ↦ hq.2.2
    have harg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 / P.rescaleR q.2)
        (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      continuousOn_fst.div hR_cont fun _ hq ↦ (P.rescaleR_pos hq.2.2).ne'
    have hphi_cont : ContinuousOn (fun q : ℝ × ℝ ↦ P.scaledPhi q.1 q.2)
        (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      P.contDiff_phi0.continuous.comp_continuousOn harg_cont |>.div hR_cont
        fun _ hq ↦ (P.rescaleR_pos hq.2.2).ne'
    have hh_cont : ContinuousOn (fun q : ℝ × ℝ ↦ P.scaledH q.1 q.2)
        (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      P.contDiff_k.continuous.comp_continuousOn harg_cont |>.div (hR_cont.pow 3)
        fun _ hq ↦ pow_ne_zero 3 (P.rescaleR_pos hq.2.2).ne'
    have hdphi_cont : ContinuousOn
        (fun q : ℝ × ℝ ↦ deriv P.phi0 (q.1 / P.rescaleR q.2) / P.rescaleR q.2 ^ 2)
        (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      ((contDiff_infty_iff_deriv.mp P.contDiff_phi0).2.continuous.comp_continuousOn harg_cont).div
        (hR_cont.pow 2) fun _ hq ↦ pow_ne_zero 2 (P.rescaleR_pos hq.2.2).ne'
    have hrpow (p : ℝ) : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ p) (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      continuousOn_fst.rpow_const fun _ hq ↦ Or.inl hq.1.1.ne'
    have hF_cont : ContinuousOn (fun q : ℝ × ℝ ↦ forceAmp P α q.1 q.2)
        (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      ((((hrpow α).neg.mul hh_cont).sub
        ((continuousOn_const.mul (hrpow (α - 2))).mul hphi_cont)).sub
        ((continuousOn_const.mul (hrpow (α - 1))).mul hdphi_cont)).congr hF_eq
    exact continuousOn_fst.mul (hF_cont.abs.rpow_const fun _ _ ↦ Or.inr hm_pos.le)
  have haes_prod : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ q.2 * |forceAmp P α q.2 q.1| ^ m)
      ((volume.restrict (Ioo 0 P.T)).prod (volume.restrict (Ioo 0 1))) := by
    have hswap : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 * |forceAmp P α q.2 q.1| ^ m)
        (Ioo 0 P.T ×ˢ Ioo 0 1) :=
      hprod_cont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩
    have haes := hswap.aestronglyMeasurable (μ := volume)
      (measurableSet_Ioo.prod measurableSet_Ioo)
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at haes
  have hint_meas := haes_prod.integral_prod_right'
  have hpow_meas : AEStronglyMeasurable
      (fun t ↦ (2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |forceAmp P α r t| ^ m) ^ (1 / m))
      (timeIntervalMeas P.T) :=
    (continuous_id.rpow_const fun _ ↦
      Or.inr (one_div_nonneg.mpr hm_pos.le)).comp_aestronglyMeasurable
      (hint_meas.const_mul (2 * Real.pi))
  refine hpow_meas.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow
    ((continuousOn_forceAmp_Ioo P α ht.2).aestronglyMeasurable measurableSet_Ioo)
    hm (integrableOn_radial_forceAmp_rpow P α m ht.2 hm)
  have hsw : (fun x ↦ swirlForce P α (x, t)) = pureSwirlVec (fun r ↦ forceAmp P α r t) := rfl
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hnorm_pow
  rw [hsw, ← hnorm_pow, ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_one_div_cancel hm_pos.ne', Real.rpow_one]

/-- Exact mixed-norm range of the external force `\eqref{eq:force-iff}`:
for $0 < \alpha < 1$ and $1 \le \sigma, m < \infty$,
$f \in L^\sigma(0, T; L^m(D)) \iff \alpha > 3 - 2/m - 2/\sigma$. -/
theorem force_memMixedLp_iff (P : AnnularBump) {α σ m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : 1 ≤ σ) (hm : 1 ≤ m) :
    MeasureTheory.MemMixedLp (swirlForce P α) (ENNReal.ofReal m) (ENNReal.ofReal σ)
        cylDomainMeas (timeIntervalMeas P.T) ↔
      α > 3 - 2 / m - 2 / σ := by
  have hσ_pos : 0 < σ := by linarith
  have hm_pos : 0 < m := by linarith
  have haes_prod : AEStronglyMeasurable (swirlForce P α)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
    have hcont : ContinuousOn (swirlForce P α) (cylinderSet ×ˢ Ioo 0 P.T) := by
      intro z hz
      let T' : ℝ := (z.2 + P.T) / 2
      have hT'_lt : T' < P.T := by dsimp [T']; linarith [hz.2.2]
      have hz_lt : z.2 < T' := by dsimp [T']; linarith [hz.2.2]
      exact ((contDiffOn_swirlForce_spacetime α hT'_lt).continuousOn.continuousAt
        ((isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ _, hz_lt⟩)).continuousWithinAt
    have haes := hcont.aestronglyMeasurable (μ := volume)
      (measurableSet_cylinderSet.prod measurableSet_Ioo)
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at haes
  have hslice_ae : ∀ᵐ t ∂timeIntervalMeas P.T,
      MemLp (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact force_memLp_slice P α m ht.2 hm
  have hexp_iff : -1 < (-(3 - α) / 2 + 1 / m) * σ ↔ α > 3 - 2 / m - 2 / σ := by
    have h1 : (-(3 - α) / 2 + 1 / m) * σ - (-1) =
        (σ / 2) * (α - (3 - 2 / m - 2 / σ)) := by
      field_simp [hm_pos.ne', hσ_pos.ne']
      ring
    constructor <;> intro h <;> nlinarith [show 0 < σ / 2 by positivity]
  rw [memMixedLp_cyl_iff_of_ae_memLp haes_prod hslice_ae,
    memLp_ofReal_Ioo_iff_integrableOn_rpow hσ (aestronglyMeasurable_eLpNorm_force P α m hm)]
  rw [← hexp_iff]
  constructor
  · intro hint
    obtain ⟨c, hc, tₘ, htₘ_lt, htₘ0, hlow⟩ := force_eLpNorm_lower P hα0 hα1 hm
    have hint_sub := hint.mono_set (Ioo_subset_Ioo_left htₘ0)
    have hint_pow : IntegrableOn
        (fun t : ℝ ↦ (P.T - t) ^ ((-(3 - α) / 2 + 1 / m) * σ)) (Ioo tₘ P.T) volume := by
      have haes_t : AEStronglyMeasurable
          (fun t : ℝ ↦ (P.T - t) ^ ((-(3 - α) / 2 + 1 / m) * σ))
          (volume.restrict (Ioo tₘ P.T)) :=
        ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
      refine (hint_sub.const_mul (c ^ (-σ))).mono' haes_t
        (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
      have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _),
        abs_of_nonneg ENNReal.toReal_nonneg]
      have hpow := Real.rpow_le_rpow (by positivity) (hlow t ht) hσ_pos.le
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hs_pos.le] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hc.le (-σ))
      rwa [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    exact (integrableOn_sub_rpow_Ioo_of_lt_iff htₘ_lt).mp hint_pow
  · intro hexp
    obtain ⟨C, hC, hup⟩ := force_eLpNorm_upper P hα0 hα1 hm
    have hint_pow := (integrableOn_sub_rpow_Ioo_iff P.T_pos).mpr hexp
    have haes_pow : AEStronglyMeasurable
        (fun t ↦ |(eLpNorm (fun x ↦ swirlForce P α (x, t))
          (ENNReal.ofReal m) cylDomainMeas).toReal| ^ σ) (volume.restrict (Ioo 0 P.T)) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hσ_pos.le).comp_aestronglyMeasurable
        (aestronglyMeasurable_eLpNorm_force P α m hm)
    refine (hint_pow.const_mul (C ^ σ)).mono' haes_pow
      (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
    have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg ENNReal.toReal_nonneg]
    calc (eLpNorm (fun x ↦ swirlForce P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ σ
        ≤ (C * (P.T - t) ^ (-(3 - α) / 2 + 1 / m)) ^ σ :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg (hup t ht.2) hσ_pos.le
      _ = C ^ σ * (P.T - t) ^ ((-(3 - α) / 2 + 1 / m) * σ) := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul hs_pos.le]

/-- Energy-class forcing property (`lem:force-rate`):
$f \in L^1(0, T; L^2(D))$ for every $0 < \alpha < 1$. -/
theorem force_memMixedLp_one_two (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MeasureTheory.MemMixedLp (swirlForce P α) (ENNReal.ofReal 2) (ENNReal.ofReal 1)
      cylDomainMeas (timeIntervalMeas P.T) :=
  (force_memMixedLp_iff P hα0 hα1 le_rfl (by norm_num)).mpr (by linarith)

end Papers.arxiv_2608_11553
