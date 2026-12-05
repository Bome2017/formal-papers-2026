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

public import Papers.arxiv_2603_16037.Bounds

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Ordering, Divergence, Dispersion, and Asymptotic Bounds for CRIE (Section 4, Part 2A)

Formalization of Section 4 ordering, divergence, transformation, and dispersion bounds
(Propositions 6–7, Corollary 6, Remarks 7–8, Theorem 7) of Chadjiconstantinidis and Bozikas
(`arXiv:2603.16037`), together with the untruncated upper-endpoint limits from Section 1
(`ArXiv.tex` L146) and the reverse generalized failure rate ratio ordering from Lemma 4
(`ArXiv.tex` L414). `HazardComparisons.lean` covers Theorem 8 and Propositions 8–9.

## Main declarations

- `crie_le_of_isLikelihoodRatioDominated`: Proposition 6, likelihood ratio order upper bound.
- `crie_le_sub_dtMrl_of_isLikelihoodRatioDominated`, `crikl`, `crikl_nonneg`, `crikl_eq_zero_iff`:
  Remark 7(i)–(ii), CRIKL divergence nonnegativity and identity of indiscernibles.
- `dcre_le_of_hazardRateLe`: Corollary 6, hazard-rate order bound on dynamic CRE.
- `dcre_le_cond_sq_div_two_mul_mrl`: Remark 8 (corrected `2 * m_X(t)` denominator).
- `crie_le_crie_map_of_one_le_deriv`, `crie_map_le_crie_of_deriv_le_one`: Proposition 7(i)–(ii)
  (repaired inequality signs).
- `integral_abs_sub_dtMean_le_prod`, `integral_abs_sub_prod_le_two_mul_crie`: Theorem 7 (true
  conditional mean `dtMean μ τ₁ τ₂`).
- `tendsto_crie_atTop_dcre`, `tendsto_crie_zero_atTop_cre`: Section 1 limits as `τ₂ → ∞`.
- `antitoneOn_gfrRatio_of_genFailureRate_ge`, `genFailureRate_ge_of_antitoneOn_gfrRatio`:
  Lemma 4 `(≥)` equivalence.

## Source correspondence

- Section 1 (`arXiv:2603.16037`, `ArXiv.tex` L146), Section 2 (Lemma 4 `≥`), Section 4
  (Propositions 6–7, Corollary 6, Remarks 7–8, Theorem 7).

## Mathematical notes

- Remark 8 (`ArXiv.tex` L1002) prints denominator `2 * m_X^2(t)` instead of `2 * m_X(t)`.
- Proposition 7 (`ArXiv.tex` L1010–1011) prints reversed inequality signs.
- Theorem 7 (`ArXiv.tex` L1019) prints unconditional `E(X)` instead of `dtMean μ τ₁ τ₂`.
- Lemma 4 (`ArXiv.tex` L414) omits `(decreasing)` on the RHS of the `(≥)` equivalence.
Counterexamples for the published forms appear in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2603_16037

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Shared KL and survival-ratio helpers -/

section Helpers

private lemma negMulLog_le_add_self {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Real.negMulLog u ≤ Real.negMulLog v + v := by
  rcases (hu.trans huv).eq_or_lt with hv0 | hvp
  · simp [show u = 0 by linarith, hv0]
  · have := Real.mul_log_sub_mul_log_ge hvp hu
    have := mul_le_of_le_one_right (sub_nonneg.mpr huv)
      (by linarith [Real.log_nonpos hvp.le hv] : Real.log v + 1 ≤ 1)
    simp only [Real.negMulLog_def]; linarith

private lemma kl_mul_log_div_add_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) + (b - a) = b * klFun (a / b) ∧ a - b ≤ a * Real.log (a / b) :=
  ⟨by rw [klFun_apply]; field_simp [hb.ne']; ring,
    by linarith [mul_nonneg hb.le (klFun_nonneg (div_nonneg ha hb.le)),
      show a * Real.log (a / b) + (b - a) = b * klFun (a / b) by
        rw [klFun_apply]; field_simp [hb.ne']; ring]⟩

private lemma integral_mul_log_div_ge {a b : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (ha_nn : ∀ x ∈ s, 0 ≤ a x) (hb_nn : ∀ x ∈ s, 0 ≤ b x) (hab : ∀ x ∈ s, b x = 0 → a x = 0)
    (ha_int : IntegrableOn a s) (hb_int : IntegrableOn b s)
    (hlog_int : IntegrableOn (fun x ↦ a x * Real.log (a x / b x)) s)
    (ha_pos : 0 < ∫ x in s, a x) (hb_pos : 0 < ∫ x in s, b x) :
    (∫ x in s, a x) * Real.log ((∫ x in s, a x) / (∫ x in s, b x)) ≤
      ∫ x in s, a x * Real.log (a x / b x) := by
  set c := (∫ x in s, a x) / (∫ x in s, b x); have hc : 0 < c := div_pos ha_pos hb_pos
  have hm := setIntegral_mono_on (ha_int.sub (hb_int.const_mul c))
    (hlog_int.sub (ha_int.mul_const (Real.log c))) hs fun x hx ↦ by
      dsimp only [Pi.sub_apply]; rcases (ha_nn x hx).eq_or_lt with h0 | hax
      · simp [← h0, mul_nonneg hc.le (hb_nn x hx)]
      · have hbx := lt_of_le_of_ne (hb_nn x hx) fun h0 ↦ hax.ne' (hab x hx h0.symm)
        have hkl := (kl_mul_log_div_add_sub hax.le (mul_pos hbx hc)).2
        rw [div_mul_eq_div_div, Real.log_div (div_pos hax hbx).ne' hc.ne', mul_sub,
          mul_comm (b x) c] at hkl; linarith
  simp only [Pi.sub_apply] at hm
  rw [integral_sub ha_int (hb_int.const_mul c), integral_const_mul, integral_sub hlog_int
    (ha_int.mul_const (Real.log c)), integral_mul_const, show (∫ x in s, a x) - c *
    ∫ x in s, b x = 0 by dsimp [c]; rw [div_mul_cancel₀ _ hb_pos.ne', sub_self]] at hm; linarith

private lemma negMulLog_integral_le_of_le {U₁ U₂ : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hU1m : Measurable U₁) (hU2m : Measurable U₂)
    (h01 : ∀ x ∈ s, 0 ≤ U₁ x ∧ U₁ x ≤ U₂ x ∧ U₂ x ≤ 1)
    (h1_int : IntegrableOn U₁ s) (h2_int : IntegrableOn U₂ s)
    (h2_ent : IntegrableOn (fun x ↦ Real.negMulLog (U₂ x)) s)
    (hm1_pos : 0 < ∫ x in s, U₁ x) (hm2_pos : 0 < ∫ x in s, U₂ x) :
    IntegrableOn (fun x ↦ Real.negMulLog (U₁ x)) s ∧
      ∫ x in s, Real.negMulLog (U₁ x) ≤ (∫ x in s, Real.negMulLog (U₂ x)) -
        (∫ x in s, U₁ x) * Real.log ((∫ x in s, U₁ x) / (∫ x in s, U₂ x)) := by
  have h1_ent : IntegrableOn (fun x ↦ Real.negMulLog (U₁ x)) s := (h2_ent.add h2_int).mono'
    (Real.continuous_negMulLog.measurable.comp hU1m).aestronglyMeasurable
    (ae_restrict_of_forall_mem hs fun x hx ↦ by
      obtain ⟨h1, h12, h2⟩ := h01 x hx
      rw [Real.norm_of_nonneg (Real.negMulLog_nonneg h1 (h12.trans h2))]
      exact negMulLog_le_add_self h1 h12 h2)
  have hU1log : ∀ x ∈ s, U₁ x * (-Real.log (U₂ x)) ≤ Real.negMulLog (U₂ x) := fun x hx ↦ by
    obtain ⟨h1, h12, h2⟩ := h01 x hx; rw [Real.negMulLog_def]; dsimp; rw [neg_mul_comm]
    exact mul_le_mul_of_nonneg_right h12 (neg_nonneg.mpr (Real.log_nonpos (h1.trans h12) h2))
  have hi : IntegrableOn (fun x ↦ U₁ x * (-Real.log (U₂ x))) s :=
    h2_ent.mono' (hU1m.mul (Real.measurable_log.comp hU2m).neg).aestronglyMeasurable
      (ae_restrict_of_forall_mem hs fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (h01 x hx).1 (neg_nonneg.mpr (Real.log_nonpos
          ((h01 x hx).1.trans (h01 x hx).2.1) (h01 x hx).2.2)))]; exact hU1log x hx)
  have hpt_eq : EqOn (fun x ↦ U₁ x * (-Real.log (U₂ x)) - Real.negMulLog (U₁ x))
      (fun x ↦ U₁ x * Real.log (U₁ x / U₂ x)) s := fun x hx ↦ by
    dsimp only; rcases (h01 x hx).1.eq_or_lt with h0 | h1p
    · simp [← h0]
    · rw [Real.log_div h1p.ne' (h1p.trans_le (h01 x hx).2.1).ne', Real.negMulLog_def]; dsimp; ring
  have hm := integral_mul_log_div_ge hs (fun x hx ↦ (h01 x hx).1)
    (fun x hx ↦ (h01 x hx).1.trans (h01 x hx).2.1)
    (fun x hx hb ↦ le_antisymm ((h01 x hx).2.1.trans hb.le) (h01 x hx).1)
    h1_int h2_int ((hi.sub h1_ent).congr_fun hpt_eq hs) hm1_pos hm2_pos
  have heq := (integral_sub hi h1_ent).symm.trans (setIntegral_congr_fun hs hpt_eq)
  have := setIntegral_mono_on hi h2_ent hs hU1log; exact ⟨h1_ent, by linarith⟩

end Helpers

/-! ### Ordering, divergence, transformation, and dispersion bounds (Props 6–7, Cor 6, Rmk 7–8,
Thm 7) -/

section OrderingsAndTransformBounds

private lemma survivalFun_sub_eq_integral_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {a b : ℝ} (hab : a ≤ b) :
    survivalFun μ a - survivalFun μ b = ∫ t in Ioc a b, f t := by
  rw [survivalFun_def, survivalFun_def, sub_sub_sub_cancel_left,
    cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hfnn a b, intervalIntegral.integral_of_le hab]

private lemma stochOrderLe_trunc_of_lr {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hlr : IsLikelihoodRatioDominated f g) {τ₁ τ₂ : ℝ}
    (hμd : (τ₁, τ₂) ∈ intervalDomain μ) (hνd : (τ₁, τ₂) ∈ intervalDomain ν) :
    StochOrderLe (truncIntervalMeasure μ τ₁ τ₂) (truncIntervalMeasure ν τ₁ τ₂) := by
  obtain ⟨hf0, hg0, hmul⟩ := isLikelihoodRatioDominated_iff.mp hlr
  have hif := integrable_of_eq_withDensity hμ hfm (ae_of_all _ hf0)
  have hig := integrable_of_eq_withDensity hν hgm (ae_of_all _ hg0)
  rw [stochOrderLe_iff]; intro x
  rw [survivalFun_truncIntervalMeasure hμd x, survivalFun_truncIntervalMeasure hνd x]
  by_cases h1 : x ≤ τ₁; · simp [h1]
  simp only [h1, ↓reduceIte]; by_cases h2 : τ₂ ≤ x; · simp [h2]
  simp only [h2, ↓reduceIte]
  have h12 : (∫ v in Ioc x τ₂, f v) * ∫ u in Ioc τ₁ x, g u ≤
      (∫ u in Ioc τ₁ x, f u) * ∫ v in Ioc x τ₂, g v := by
    rw [← integral_const_mul, ← integral_mul_const]
    refine setIntegral_mono_on (hig.integrableOn.const_mul _) (hif.integrableOn.mul_const _)
      measurableSet_Ioc fun u hu ↦ ?_
    rw [← integral_mul_const, ← integral_const_mul]
    exact setIntegral_mono_on (hif.integrableOn.mul_const _) (hig.integrableOn.const_mul _)
      measurableSet_Ioc fun v hv ↦ by simpa [mul_comm] using hmul (hu.2.trans hv.1.le)
  rw [← survivalFun_sub_eq_integral_Ioc hμ hfm (ae_of_all _ hf0) (not_le.mp h2).le,
    ← survivalFun_sub_eq_integral_Ioc hν hgm (ae_of_all _ hg0) (not_le.mp h1).le,
    ← survivalFun_sub_eq_integral_Ioc hμ hfm (ae_of_all _ hf0) (not_le.mp h1).le,
    ← survivalFun_sub_eq_integral_Ioc hν hgm (ae_of_all _ hg0) (not_le.mp h2).le] at h12
  rw [div_le_div_iff₀ (survivalFun_sub_pos_of_mem_intervalDomain hμd)
    (survivalFun_sub_pos_of_mem_intervalDomain hνd)]; linarith

/-- Proposition 6 (`ArXiv.tex` L919–944): if `μ ≤_lr ν` (`IsLikelihoodRatioDominated f g`), then
for `(τ₁, τ₂) ∈ intervalDomain μ ∩ intervalDomain ν`,
`crie μ τ₁ τ₂ ≤ crie ν τ₁ τ₂ - dtMrl μ τ₁ τ₂ * Real.log (dtMrl μ τ₁ τ₂ / dtMrl ν τ₁ τ₂)`. -/
theorem crie_le_of_isLikelihoodRatioDominated {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hlr : IsLikelihoodRatioDominated f g) {τ₁ τ₂ : ℝ}
    (hμd : (τ₁, τ₂) ∈ intervalDomain μ) (hνd : (τ₁, τ₂) ∈ intervalDomain ν) :
    crie μ τ₁ τ₂ ≤ crie ν τ₁ τ₂ -
      dtMrl μ τ₁ τ₂ * Real.log (dtMrl μ τ₁ τ₂ / dtMrl ν τ₁ τ₂) := by
  have hst := stochOrderLe_iff.mp (stochOrderLe_trunc_of_lr hμ hfm hν hgm hlr hμd hνd)
  have hm := negMulLog_integral_le_of_le (s := Ioc τ₁ τ₂) measurableSet_Ioc
    (((measurable_survivalFun μ).sub_const _).div_const _)
    (((measurable_survivalFun ν).sub_const _).div_const _)
    (fun x hx ↦ ⟨(ratio_mem_Icc hμd ⟨hx.1.le, hx.2⟩).1, by
      simpa only [survivalFun_truncIntervalMeasure_of_mem_Icc hμd ⟨hx.1.le, hx.2⟩,
        survivalFun_truncIntervalMeasure_of_mem_Icc hνd ⟨hx.1.le, hx.2⟩] using hst x,
      (ratio_mem_Icc hνd ⟨hx.1.le, hx.2⟩).2⟩)
    (integrableOn_ratio_Ioc μ τ₁ τ₂) (integrableOn_ratio_Ioc ν τ₁ τ₂)
    (integrableOn_crie_integrand hνd)
    (by simpa only [← dtMrl_eq_integral_ratio hμd] using dtMrl_pos hμd)
    (by simpa only [← dtMrl_eq_integral_ratio hνd] using dtMrl_pos hνd)
  simpa only [← crie_def, ← dtMrl_eq_integral_ratio hμd, ← dtMrl_eq_integral_ratio hνd] using hm.2

/-- Remark 7(i) (`ArXiv.tex` L948–949): under `IsLikelihoodRatioDominated f g`,
`crie μ τ₁ τ₂ ≤ crie ν τ₁ τ₂ - (dtMrl μ τ₁ τ₂ - dtMrl ν τ₁ τ₂)`. -/
theorem crie_le_sub_dtMrl_of_isLikelihoodRatioDominated {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hlr : IsLikelihoodRatioDominated f g) {τ₁ τ₂ : ℝ}
    (hμd : (τ₁, τ₂) ∈ intervalDomain μ) (hνd : (τ₁, τ₂) ∈ intervalDomain ν) :
    crie μ τ₁ τ₂ ≤ crie ν τ₁ τ₂ - (dtMrl μ τ₁ τ₂ - dtMrl ν τ₁ τ₂) := by
  have hp6 := crie_le_of_isLikelihoodRatioDominated hμ hfm hν hgm hlr hμd hνd
  have hm1 := dtMrl_pos hμd
  have hlog := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos hm1 (dtMrl_pos hνd))) hm1.le
  rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hm1.ne'] at hlog; linarith

/-- Cumulative residual interval Kullback–Leibler (CRIKL) divergence from Remark 7(ii)
(`ArXiv.tex` L955). -/
noncomputable def crikl (μ ν : Measure ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  (∫ x in Set.Ioc τ₁ τ₂,
    ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) *
      Real.log (((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) /
        ((survivalFun ν x - survivalFun ν τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂)))) -
    (dtMrl μ τ₁ τ₂ - dtMrl ν τ₁ τ₂)

/-- Definitional expansion of `crikl`. -/
theorem crikl_def (μ ν : Measure ℝ) (τ₁ τ₂ : ℝ) :
    crikl μ ν τ₁ τ₂ =
      (∫ x in Set.Ioc τ₁ τ₂,
        ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) *
          Real.log (((survivalFun μ x - survivalFun μ τ₂) /
              (survivalFun μ τ₁ - survivalFun μ τ₂)) /
            ((survivalFun ν x - survivalFun ν τ₂) /
              (survivalFun ν τ₁ - survivalFun ν τ₂)))) -
        (dtMrl μ τ₁ τ₂ - dtMrl ν τ₁ τ₂) := by rfl

private lemma crikl_eq_integral_klFun {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {τ₁ τ₂ : ℝ} (hμ : (τ₁, τ₂) ∈ intervalDomain μ)
    (hν : (τ₁, τ₂) ∈ intervalDomain ν) (hpos : ∀ x ∈ Ioo τ₁ τ₂, survivalFun ν τ₂ < survivalFun ν x)
    (hint : IntegrableOn (fun x ↦
      ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) *
        Real.log (((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) /
          ((survivalFun ν x - survivalFun ν τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂))))
      (Ioc τ₁ τ₂)) :
    IntegrableOn (fun x ↦
      ((survivalFun ν x - survivalFun ν τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂)) *
        klFun (((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) /
          ((survivalFun ν x - survivalFun ν τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂))))
      (Ioo τ₁ τ₂) ∧
      crikl μ ν τ₁ τ₂ = ∫ x in Ioo τ₁ τ₂,
        ((survivalFun ν x - survivalFun ν τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂)) *
          klFun (((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) /
            ((survivalFun ν x - survivalFun ν τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂))) := by
  let U₁ : ℝ → ℝ := fun x ↦
    (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)
  let U₂ : ℝ → ℝ := fun x ↦
    (survivalFun ν x - survivalFun ν τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂)
  have hi1 := integrableOn_ratio_Ioc μ τ₁ τ₂; have hi2 := integrableOn_ratio_Ioc ν τ₁ τ₂
  change IntegrableOn (fun x ↦ U₁ x * Real.log (U₁ x / U₂ x)) (Ioc τ₁ τ₂) at hint
  have hcongr : EqOn (fun x ↦ U₁ x * Real.log (U₁ x / U₂ x) + (U₂ x - U₁ x))
      (fun x ↦ U₂ x * klFun (U₁ x / U₂ x)) (Ioo τ₁ τ₂) := fun x hx ↦
    (kl_mul_log_div_add_sub (ratio_mem_Icc hμ ⟨hx.1.le, hx.2.le⟩).1
      (div_pos (sub_pos.mpr (hpos x hx)) (survivalFun_sub_pos_of_mem_intervalDomain hν))).1
  refine ⟨((hint.add (hi2.sub hi1)).mono_set Ioo_subset_Ioc_self).congr_fun hcongr
      measurableSet_Ioo, ?_⟩
  have hadd : ∫ x in Ioc τ₁ τ₂, (U₁ x * Real.log (U₁ x / U₂ x) + (U₂ x - U₁ x)) =
      (∫ x in Ioc τ₁ τ₂, U₁ x * Real.log (U₁ x / U₂ x)) +
        ((∫ x in Ioc τ₁ τ₂, U₂ x) - ∫ x in Ioc τ₁ τ₂, U₁ x) := by
    rw [integral_add (f := fun x ↦ U₁ x * Real.log (U₁ x / U₂ x)) (g := fun x ↦ U₂ x - U₁ x)
      hint (hi2.sub hi1), integral_sub hi2 hi1]
  rw [crikl_def, dtMrl_eq_integral_ratio hμ, dtMrl_eq_integral_ratio hν,
    ← setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, hadd]
  ring

/-- Remark 7(ii), nonnegativity (`ArXiv.tex` L962): `0 ≤ crikl μ ν τ₁ τ₂`. -/
theorem crikl_nonneg {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ₁ τ₂ : ℝ} (hμ : (τ₁, τ₂) ∈ intervalDomain μ) (hν : (τ₁, τ₂) ∈ intervalDomain ν)
    (hpos : ∀ x ∈ Set.Ioo τ₁ τ₂, survivalFun ν τ₂ < survivalFun ν x)
    (hint : IntegrableOn (fun x ↦
      ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) *
        Real.log
          (((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) /
            ((survivalFun ν x - survivalFun ν τ₂) /
              (survivalFun ν τ₁ - survivalFun ν τ₂)))) (Set.Ioc τ₁ τ₂)) :
    0 ≤ crikl μ ν τ₁ τ₂ := by
  rw [(crikl_eq_integral_klFun hμ hν hpos hint).2]
  exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦ mul_nonneg
    (ratio_mem_Icc hν ⟨hx.1.le, hx.2.le⟩).1 (klFun_nonneg (div_nonneg
      (ratio_mem_Icc hμ ⟨hx.1.le, hx.2.le⟩).1
      (div_pos (sub_pos.mpr (hpos x hx)) (survivalFun_sub_pos_of_mem_intervalDomain hν)).le))

/-- Remark 7(ii), vanishing characterization (`ArXiv.tex` L962–964): for atomless `μ, ν`,
`crikl μ ν τ₁ τ₂ = 0` iff the doubly truncated survival functions coincide on `(τ₁, τ₂]`. -/
theorem crikl_eq_zero_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {τ₁ τ₂ : ℝ}
    (hμ : (τ₁, τ₂) ∈ intervalDomain μ) (hν : (τ₁, τ₂) ∈ intervalDomain ν)
    (hpos : ∀ x ∈ Set.Ioo τ₁ τ₂, survivalFun ν τ₂ < survivalFun ν x)
    (hint : IntegrableOn (fun x ↦
      ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) *
        Real.log
          (((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) /
            ((survivalFun ν x - survivalFun ν τ₂) /
              (survivalFun ν τ₁ - survivalFun ν τ₂)))) (Set.Ioc τ₁ τ₂)) :
    crikl μ ν τ₁ τ₂ = 0 ↔
      ∀ x ∈ Set.Ioc τ₁ τ₂,
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) x =
          survivalFun (truncIntervalMeasure ν τ₁ τ₂) x := by
  have hDν := survivalFun_sub_pos_of_mem_intervalDomain hν
  obtain ⟨hint_kl, heq⟩ := crikl_eq_integral_klFun hμ hν hpos hint
  let U₁ : ℝ → ℝ := fun x ↦
    (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)
  let U₂ : ℝ → ℝ := fun x ↦
    (survivalFun ν x - survivalFun ν τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂)
  let g : ℝ → ℝ := fun x ↦ U₂ x * klFun (U₁ x / U₂ x)
  have hklc : Continuous klFun := by
    rw [show klFun = fun u ↦ u * Real.log u + 1 - u from funext klFun_apply]
    exact (Real.continuous_mul_log.add continuous_const).sub continuous_id
  have hgc : ContinuousOn g (Ioo τ₁ τ₂) :=
    (((continuous_survivalFun_of_noAtoms ν).sub continuous_const).div_const _).continuousOn.mul
      (hklc.comp_continuousOn ((((continuous_survivalFun_of_noAtoms μ).sub
        continuous_const).div_const _).continuousOn.div (((continuous_survivalFun_of_noAtoms ν).sub
          continuous_const).div_const _).continuousOn
        fun x hx ↦ (div_pos (sub_pos.mpr (hpos x hx)) hDν).ne'))
  have hg_nn : ∀ x ∈ Ioo τ₁ τ₂, 0 ≤ g x := fun x hx ↦ mul_nonneg
    (ratio_mem_Icc hν ⟨hx.1.le, hx.2.le⟩).1 (klFun_nonneg (div_nonneg
      (ratio_mem_Icc hμ ⟨hx.1.le, hx.2.le⟩).1 (div_pos (sub_pos.mpr (hpos x hx)) hDν).le))
  constructor
  · intro h0 x hx
    rw [survivalFun_truncIntervalMeasure_of_mem_Icc hμ ⟨hx.1.le, hx.2⟩,
      survivalFun_truncIntervalMeasure_of_mem_Icc hν ⟨hx.1.le, hx.2⟩]
    rcases hx.2.eq_or_lt with rfl | hx_lt; · simp
    · have hU2p : 0 < U₂ x := div_pos (sub_pos.mpr (hpos x ⟨hx.1, hx_lt⟩)) hDν; by_contra hne
      have hklp : 0 < klFun (U₁ x / U₂ x) := lt_of_le_of_ne
        (klFun_nonneg (div_nonneg (ratio_mem_Icc hμ ⟨hx.1.le, hx.2⟩).1 hU2p.le)) fun h0k ↦ hne
          ((div_eq_one_iff_eq hU2p.ne').mp ((klFun_eq_zero_iff
            (div_nonneg (ratio_mem_Icc hμ ⟨hx.1.le, hx.2⟩).1 hU2p.le)).mp h0k.symm))
      have hpos_int : 0 < ∫ y in Ioo τ₁ τ₂, g y :=
        (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn) hint_kl).mpr
          (((hgc.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi).measure_pos volume
            ⟨x, ⟨hx.1, hx_lt⟩, mul_pos hU2p hklp⟩).trans_le
            (measure_mono fun y hy ↦ ⟨(mem_Ioi.mp hy.2).ne', hy.1⟩))
      change crikl μ ν τ₁ τ₂ = ∫ y in Ioo τ₁ τ₂, g y at heq; linarith
  · intro heq_s; rw [heq]; refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hUeq : U₁ x = U₂ x := by
      simpa only [U₁, U₂, survivalFun_truncIntervalMeasure_of_mem_Icc hμ ⟨hx.1.le, hx.2.le⟩,
        survivalFun_truncIntervalMeasure_of_mem_Icc hν ⟨hx.1.le, hx.2.le⟩] using
        heq_s x ⟨hx.1, hx.2.le⟩
    change U₂ x * klFun (U₁ x / U₂ x) = 0
    rw [hUeq, div_self (div_pos (sub_pos.mpr (hpos x hx)) hDν).ne', klFun_one, mul_zero]

/-- Corollary 6 (`ArXiv.tex` L968–982): if `μ ≤_hr ν` (`HazardRateLe μ ν`), then for `t ≥ 0`
with `0 < S_μ t`, `0 < S_ν t`, integrable `id`, and integrable DCRE of `ν`, `μ` has integrable
DCRE and `dcre μ t ≤ dcre ν t - meanResidualLife μ t * Real.log (meanResidualLife μ t /
meanResidualLife ν t)`. -/
theorem dcre_le_of_hazardRateLe {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hhr : HazardRateLe μ ν) (hintμ : Integrable id μ)
    (hintν : Integrable id ν) {t : ℝ} (ht : 0 ≤ t) (hSμ : 0 < survivalFun μ t)
    (hSν : 0 < survivalFun ν t)
    (hdcreν : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun ν x / survivalFun ν t))
      (Set.Ioi t)) :
    IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t)) (Set.Ioi t) ∧
      dcre μ t ≤ dcre ν t -
        meanResidualLife μ t * Real.log (meanResidualLife μ t / meanResidualLife ν t) := by
  have hm := negMulLog_integral_le_of_le measurableSet_Ioi
    ((measurable_survivalFun μ).div_const _) ((measurable_survivalFun ν).div_const _)
    (fun x hx ↦ ⟨div_nonneg (survivalFun_nonneg μ x) hSμ.le,
      (div_le_div_iff₀ hSμ hSν).mpr <| by
        simpa only [mul_comm (survivalFun μ t)] using hazardRateLe_iff.mp hhr ht (mem_Ioi.mp hx).le,
      (div_le_one hSν).mpr (antitone_survivalFun ν (mem_Ioi.mp hx).le)⟩)
    ((integrableOn_survivalFun_Ioi hintμ t).div_const _)
    ((integrableOn_survivalFun_Ioi hintν t).div_const _) hdcreν
    (by
      rw [integral_div, ← meanResidualLife_def]
      exact meanResidualLife_pos (hintμ.sup (integrable_const 0))
        (survivalFun_pos_iff_cdf_lt_one.mp hSμ))
    (by
      rw [integral_div, ← meanResidualLife_def]
      exact meanResidualLife_pos (hintν.sup (integrable_const 0))
        (survivalFun_pos_iff_cdf_lt_one.mp hSν))
  refine ⟨hm.1, ?_⟩; have hbd := hm.2
  rwa [← dcre_def, ← dcre_def, integral_div, integral_div, ← meanResidualLife_def,
    ← meanResidualLife_def] at hbd

private lemma integral_pos_of_ae_pos {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    (hg : Integrable g ν) (hpos : ∀ᵐ x ∂ν, 0 < g x) : 0 < ∫ x, g x ∂ν := by
  by_contra hle; push Not at hle
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hg).mp
    (le_antisymm hle (integral_nonneg_of_ae (hpos.mono fun _ h ↦ h.le)))
  obtain ⟨_, hx0, _⟩ := (h0.and hpos).exists; simp only [Pi.zero_apply] at hx0; linarith

private lemma tonelli_cond_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (hSt : 0 < survivalFun μ t) {w W : ℝ → ℝ} (hwm : Measurable w) (hWm : Measurable W)
    (hw_nn : ∀ u, t < u → 0 ≤ w u) (hW_nn : ∀ x, t < x → 0 ≤ W x)
    (hW_eq : ∀ x, t < x → ∫⁻ u in Ioo t x, ENNReal.ofReal (w u) = ENNReal.ofReal (W x))
    (hW_int : Integrable W (ProbabilityTheory.cond μ (Ioi t))) :
    IntegrableOn (fun u ↦ w u * (survivalFun μ u / survivalFun μ t)) (Ioi t) ∧
      ∫ u in Ioi t, w u * (survivalFun μ u / survivalFun μ t) =
        ∫ x, W x ∂(ProbabilityTheory.cond μ (Ioi t)) := by
  let μt := ProbabilityTheory.cond μ (Ioi t); let ν := volume.restrict (Ioi t)
  let μI := μ.restrict (Ioi t)
  let K : ℝ → ℝ → ℝ≥0∞ := fun u x ↦ if u < x then ENNReal.ofReal (w u) else 0
  have hKm : Measurable (uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((ENNReal.continuous_ofReal.measurable.comp hwm).comp measurable_fst) measurable_const
  have hμ_ioi : ∀ z, μ (Ioi z) = ENNReal.ofReal (survivalFun μ z) := fun z ↦ by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have h1 : (ENNReal.ofReal (survivalFun μ t))⁻¹ * ∫⁻ u, (∫⁻ x, K u x ∂μI) ∂ν =
      ∫⁻ u in Ioi t, ENNReal.ofReal (w u * (survivalFun μ u / survivalFun μ t)) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hSt).ne')]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [show (fun x ↦ K u x) = (Ioi u).indicator (fun _ ↦ ENNReal.ofReal (w u)) by
        ext x; simp [K, indicator_apply], lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hu.le),
      setLIntegral_const, hμ_ioi u, ← ENNReal.ofReal_inv_of_pos hSt,
      mul_comm (ENNReal.ofReal (w u)), ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hSt.le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hSt.le) (survivalFun_nonneg μ u)),
      div_eq_inv_mul, mul_comm (w u)]
  have h2 : (ENNReal.ofReal (survivalFun μ t))⁻¹ * ∫⁻ x, (∫⁻ u, K u x ∂ν) ∂μI =
      ∫⁻ x, ENNReal.ofReal (W x) ∂μt := by
    have hcr : ∫⁻ x, (∫⁻ u, K u x ∂ν) ∂μI = ∫⁻ x in Ioi t, ENNReal.ofReal (W x) ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
          dsimp [K]; by_cases hux : u < x <;> simp [hux, mem_Ioi.mp hu] :
          (fun u ↦ K u x) =ᵐ[ν] (Ioo t x).indicator (fun u ↦ ENNReal.ofReal (w u))),
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self, hW_eq x hx]
    rw [hcr]; dsimp only [μt, μI, ProbabilityTheory.cond]
    rw [lintegral_smul_measure, smul_eq_mul, hμ_ioi t]
  have h1_eq : ∫⁻ u in Ioi t, ENNReal.ofReal (w u * (survivalFun μ u / survivalFun μ t)) =
      ∫⁻ x, ENNReal.ofReal (W x) ∂μt := by
    rw [← h1, MeasureTheory.lintegral_lintegral_swap hKm.aemeasurable, h2]
  have hW_ae : 0 ≤ᵐ[μt] W := (ae_mem_Ioi_cond (μ := μ) (t := t)).mono hW_nn
  have hpm : AEStronglyMeasurable (fun u ↦ w u * (survivalFun μ u / survivalFun μ t))
      (volume.restrict (Ioi t)) :=
    (hwm.mul ((measurable_survivalFun μ).div_const _)).aestronglyMeasurable
  have hpnn : 0 ≤ᵐ[volume.restrict (Ioi t)] fun u ↦ w u * (survivalFun μ u / survivalFun μ t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (hw_nn u hu) (div_nonneg (survivalFun_nonneg μ u) hSt.le)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hpm hpnn).mp (h1_eq ▸
    (lintegral_ofReal_ne_top_iff_integrable hWm.aestronglyMeasurable hW_ae).mpr hW_int), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpnn hpm,
    integral_eq_lintegral_of_nonneg_ae hW_ae hWm.aestronglyMeasurable, h1_eq]

private lemma lintegral_Ioo_sub_eq {t x : ℝ} (hx : t < x) :
    ∫⁻ u in Ioo t x, ENNReal.ofReal (u - t) = ENNReal.ofReal ((x - t) ^ 2 / 2) := by
  have hval : ∫ u in Ioo t x, (u - t) = (x - t) ^ 2 / 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
        (((hasDerivAt_id' u).sub_const t).pow 2).div_const 2 |>.congr_deriv (by ring))
        ((continuous_sub_right t).intervalIntegrable t x)]; simp only [Pi.pow_apply]; ring
  rw [← hval, ofReal_integral_eq_lintegral_ofReal
    (((continuous_sub_right t).intervalIntegrable t x).1.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hu ↦ (sub_pos.mpr hu.1).le)]

/-- Remark 8 (`ArXiv.tex` L986–1004, sharp `2 * meanResidualLife μ t` denominator):
for any probability measure `μ` with `0 < survivalFun μ t` and finite conditional second
moment of `x - t` given `X > t`,
`dcre μ t ≤ (∫ x, (x - t) ^ 2 ∂(ProbabilityTheory.cond μ (Set.Ioi t))) /`
`(2 * meanResidualLife μ t)`. -/
theorem dcre_le_cond_sq_div_two_mul_mrl {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (hSt : 0 < survivalFun μ t)
    (hsq : Integrable (fun x ↦ (x - t) ^ 2) (ProbabilityTheory.cond μ (Set.Ioi t))) :
    dcre μ t ≤ (∫ x, (x - t) ^ 2 ∂(ProbabilityTheory.cond μ (Set.Ioi t))) /
        (2 * meanResidualLife μ t) := by
  let μt := ProbabilityTheory.cond μ (Ioi t)
  have : IsProbabilityMeasure μt := cond_isProbabilityMeasure (by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSt.ne')
  have hx_int : Integrable (fun x ↦ x - t) μt := ((integrable_const (1 : ℝ)).add hsq).mono'
    (measurable_id'.sub_const t).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; dsimp; nlinarith [sq_abs (x - t)])
  have hv_pos : 0 < ∫ x, (x - t) ^ 2 ∂μt := integral_pos_of_ae_pos hsq
    ((ae_mem_Ioi_cond (μ := μ) (t := t)).mono fun _ h ↦ pow_pos (sub_pos.mpr h) 2)
  have hm_pos : 0 < ∫ x, (x - t) ∂μt := integral_pos_of_ae_pos hx_int
    ((ae_mem_Ioi_cond (μ := μ) (t := t)).mono fun _ h ↦ sub_pos.mpr h)
  let U : ℝ → ℝ := fun u ↦ survivalFun μ u / survivalFun μ t
  have ht1 := tonelli_cond_Ioi hSt (w := fun _ ↦ 1) (W := fun x ↦ x - t) measurable_const
    (measurable_id'.sub_const t) (fun _ _ ↦ zero_le_one) (fun _ hx ↦ (sub_pos.mpr hx).le)
    (fun x hx ↦ by rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_one, one_mul]) hx_int
  have hm_eq : meanResidualLife μ t = ∫ x, (x - t) ∂μt := by
    simpa only [meanResidualLife_def, integral_div, one_mul] using ht1.2
  have ht2 := tonelli_cond_Ioi hSt (w := fun u ↦ u - t) (W := fun x ↦ (x - t) ^ 2 / 2)
    (measurable_id'.sub_const t) (((measurable_id'.sub_const t).pow_const 2).div_const 2)
    (fun _ hu ↦ (sub_pos.mpr hu).le) (fun _ _ ↦ div_nonneg (sq_nonneg _) zero_le_two)
    (fun _ hx ↦ lintegral_Ioo_sub_eq hx) (hsq.div_const 2)
  by_cases hdcre_int : IntegrableOn (fun u ↦ Real.negMulLog (U u)) (Ioi t)
  · set m := meanResidualLife μ t; set v := ∫ x, (x - t) ^ 2 ∂μt
    have hm' : 0 < m := hm_eq ▸ hm_pos; set lam := 2 * m / v
    have hlam : 0 < lam := div_pos (mul_pos two_pos hm') hv_pos
    let V : ℝ → ℝ := fun u ↦ Real.exp (-lam * (u - t))
    have hVeq : V = fun u ↦ Real.exp (lam * t) * Real.exp (-lam * u) :=
      funext fun u ↦ by dsimp [V]; rw [← Real.exp_add]; ring_nf
    have hVi : IntegrableOn V (Ioi t) :=
      hVeq ▸ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) t).const_mul _
    have hV_int : ∫ u in Ioi t, V u = 1 / lam := by
      rw [hVeq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) t,
        neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]; simp
    have hpt : ∀ u ∈ Ioi t,
        Real.negMulLog (U u) ≤ ((fun u ↦ lam * ((u - t) * U u)) + V - U) u := fun u _ ↦ by
      have hU0 : 0 ≤ U u := div_nonneg (survivalFun_nonneg μ u) hSt.le
      have hkl := (kl_mul_log_div_add_sub hU0 (Real.exp_pos (-lam * (u - t)))).2
      rcases hU0.eq_or_lt with h0 | hUp
      · dsimp; rw [← h0, Real.negMulLog_zero]
        simp only [mul_zero, zero_add, sub_zero]; exact (Real.exp_pos _).le
      · rw [Real.log_div hUp.ne' (Real.exp_pos _).ne', Real.log_exp] at hkl
        rw [Real.negMulLog_def]; dsimp [V] at hkl ⊢; linarith
    have hUi : IntegrableOn U (Ioi t) := by simpa only [one_mul] using ht1.1
    have hmono := setIntegral_mono_on hdcre_int (((ht2.1.const_mul lam).add hVi).sub hUi)
      measurableSet_Ioi hpt
    simp only [Pi.sub_apply] at hmono; rw [integral_sub ((ht2.1.const_mul lam).add hVi) hUi]
      at hmono; simp only [Pi.add_apply] at hmono
    have hUeq : ∫ u in Ioi t, U u = m := by simpa only [one_mul] using ht1.2.trans hm_eq.symm
    rw [integral_add (ht2.1.const_mul lam) hVi, integral_const_mul, ht2.2, integral_div, hV_int,
      hUeq, ← dcre_def] at hmono
    linarith [show lam * (v / 2) + 1 / lam - m = v / (2 * m) by
      dsimp [lam]; field_simp [hv_pos.ne', hm'.ne']; ring]
  · rw [dcre_def, integral_undef hdcre_int]; exact div_nonneg hv_pos.le (by linarith [hm_eq])

private lemma crie_map_bound_aux {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {φ φ' φ_inv : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Set.Ici 0)) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_meas : Measurable φ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ φ_inv τ₁) (hright₁ : φ (φ_inv τ₁) = τ₁)
    (hτ₂ : 0 ≤ φ_inv τ₂) (hright₂ : φ (φ_inv τ₂) = τ₂)
    (hφ_deriv : ∀ x ∈ Set.Ioc (φ_inv τ₁) (φ_inv τ₂),
      HasDerivWithinAt φ (φ' x) (Set.Ioc (φ_inv τ₁) (φ_inv τ₂)) x)
    (hdom : (φ_inv τ₁, φ_inv τ₂) ∈ intervalDomain μ) :
    let U : ℝ → ℝ := fun x ↦ (survivalFun μ x - survivalFun μ (φ_inv τ₂)) /
      (survivalFun μ (φ_inv τ₁) - survivalFun μ (φ_inv τ₂))
    IntegrableOn (fun x ↦ φ' x * Real.negMulLog (U x)) (Ioc (φ_inv τ₁) (φ_inv τ₂)) ∧
      crie (μ.map φ) τ₁ τ₂ = ∫ x in Ioc (φ_inv τ₁) (φ_inv τ₂), φ' x * Real.negMulLog (U x) := by
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have hS1 : survivalFun (μ.map φ) τ₁ = survivalFun μ (φ_inv τ₁) := by
    conv_lhs => rw [← hright₁]
    exact survivalFun_map_strictMonoOn_Ici h0 hφ hφ_meas hτ₁
  have hS2 : survivalFun (μ.map φ) τ₂ = survivalFun μ (φ_inv τ₂) := by
    conv_lhs => rw [← hright₂]
    exact survivalFun_map_strictMonoOn_Ici h0 hφ hφ_meas hτ₂
  have hdom' : (τ₁, τ₂) ∈ intervalDomain (μ.map φ) := by
    rw [mem_intervalDomain_iff] at hdom ⊢
    rw [survivalFun_def, survivalFun_def] at hS1 hS2
    linarith
  let g : ℝ → ℝ := fun y ↦ Real.negMulLog
    ((survivalFun (μ.map φ) y - survivalFun (μ.map φ) τ₂) /
      (survivalFun (μ.map φ) τ₁ - survivalFun (μ.map φ) τ₂))
  have hg_int : IntegrableOn g (φ '' Ioc (φ_inv τ₁) (φ_inv τ₂)) := by
    rw [image_Ioc_strictMonoOn_Ici hφ hφ_cont hτ₁ hτ₂, hright₁, hright₂]
    exact integrableOn_crie_integrand hdom'
  have hinj : InjOn φ (Ioc (φ_inv τ₁) (φ_inv τ₂)) :=
    hφ.injOn.mono fun _ hx ↦ hτ₁.trans hx.1.le
  have habs_int := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioc hφ_deriv hinj g).mp hg_int
  have hnonneg : ∀ x ∈ Ioc (φ_inv τ₁) (φ_inv τ₂), 0 ≤ φ' x := fun x hx ↦ by
    have hlt := (hasDerivWithinAt_iff_tendsto_slope.mp (hφ_deriv x hx)).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hx.1)
        fun z hz ↦ ⟨⟨hz.1, hz.2.le.trans hx.2⟩, hz.2.ne⟩))
    refine ge_of_tendsto hlt (eventually_of_mem (Ioo_mem_nhdsLT hx.1) fun z hz ↦ ?_)
    have hz0 : 0 ≤ z := hτ₁.trans hz.1.le
    have hx0 : 0 ≤ x := hτ₁.trans hx.1.le
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr ((hφ.le_iff_le hz0 hx0).mpr hz.2.le))
      (sub_nonpos.mpr hz.2.le)
  have hint : IntegrableOn (fun x ↦ φ' x * Real.negMulLog
      ((survivalFun μ x - survivalFun μ (φ_inv τ₂)) /
        (survivalFun μ (φ_inv τ₁) - survivalFun μ (φ_inv τ₂)))) (Ioc (φ_inv τ₁) (φ_inv τ₂)) := by
    refine habs_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    have hx0 : 0 ≤ x := hτ₁.trans hx.1.le
    dsimp only [g]
    rw [smul_eq_mul, abs_of_nonneg (hnonneg x hx),
      survivalFun_map_strictMonoOn_Ici h0 hφ hφ_meas hx0, hS1, hS2]
  exact ⟨hint, crie_map_eq_integral_deriv h0 hφ hφ_cont hφ_meas hτ₁ hright₁ hτ₂ hright₂ hφ_deriv⟩

/-- Proposition 7(i) (`ArXiv.tex` L1009–1012, repaired sign): if `X ≥ 0` a.s.
(`μ (Set.Iio 0) = 0`), `φ` is continuous and strictly increasing on `[0, ∞)`, differentiable on
`(φ_inv τ₁, φ_inv τ₂]` with `1 ≤ φ' x` there, then
`crie μ (φ_inv τ₁) (φ_inv τ₂) ≤ crie (μ.map φ) τ₁ τ₂`. -/
theorem crie_le_crie_map_of_one_le_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {φ φ' φ_inv : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Set.Ici 0)) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_meas : Measurable φ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ φ_inv τ₁) (hright₁ : φ (φ_inv τ₁) = τ₁)
    (hτ₂ : 0 ≤ φ_inv τ₂) (hright₂ : φ (φ_inv τ₂) = τ₂)
    (hφ_deriv : ∀ x ∈ Set.Ioc (φ_inv τ₁) (φ_inv τ₂),
      HasDerivWithinAt φ (φ' x) (Set.Ioc (φ_inv τ₁) (φ_inv τ₂)) x)
    (hdom : (φ_inv τ₁, φ_inv τ₂) ∈ intervalDomain μ)
    (hge : ∀ x ∈ Set.Ioc (φ_inv τ₁) (φ_inv τ₂), 1 ≤ φ' x) :
    crie μ (φ_inv τ₁) (φ_inv τ₂) ≤ crie (μ.map φ) τ₁ τ₂ := by
  obtain ⟨hi, heq⟩ := crie_map_bound_aux h0 hφ hφ_cont hφ_meas hτ₁ hright₁ hτ₂ hright₂ hφ_deriv
    hdom
  rw [crie_def, heq]
  exact setIntegral_mono_on (integrableOn_crie_integrand hdom) hi measurableSet_Ioc fun x hx ↦
    le_mul_of_one_le_left (Real.negMulLog_nonneg (ratio_mem_Icc hdom ⟨hx.1.le, hx.2⟩).1
      (ratio_mem_Icc hdom ⟨hx.1.le, hx.2⟩).2) (hge x hx)

/-- Proposition 7(ii) (`ArXiv.tex` L1009–1012, repaired sign): if `X ≥ 0` a.s.
(`μ (Set.Iio 0) = 0`), `φ` is continuous and strictly increasing on `[0, ∞)`, differentiable on
`(φ_inv τ₁, φ_inv τ₂]` with `φ' x ≤ 1` there, then
`crie (μ.map φ) τ₁ τ₂ ≤ crie μ (φ_inv τ₁) (φ_inv τ₂)`. -/
theorem crie_map_le_crie_of_deriv_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {φ φ' φ_inv : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Set.Ici 0)) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_meas : Measurable φ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ φ_inv τ₁) (hright₁ : φ (φ_inv τ₁) = τ₁)
    (hτ₂ : 0 ≤ φ_inv τ₂) (hright₂ : φ (φ_inv τ₂) = τ₂)
    (hφ_deriv : ∀ x ∈ Set.Ioc (φ_inv τ₁) (φ_inv τ₂),
      HasDerivWithinAt φ (φ' x) (Set.Ioc (φ_inv τ₁) (φ_inv τ₂)) x)
    (hdom : (φ_inv τ₁, φ_inv τ₂) ∈ intervalDomain μ)
    (hle : ∀ x ∈ Set.Ioc (φ_inv τ₁) (φ_inv τ₂), φ' x ≤ 1) :
    crie (μ.map φ) τ₁ τ₂ ≤ crie μ (φ_inv τ₁) (φ_inv τ₂) := by
  obtain ⟨hi, heq⟩ := crie_map_bound_aux h0 hφ hφ_cont hφ_meas hτ₁ hright₁ hτ₂ hright₂ hφ_deriv
    hdom
  rw [heq, crie_def]
  exact setIntegral_mono_on hi (integrableOn_crie_integrand hdom) measurableSet_Ioc fun x hx ↦
    mul_le_of_le_one_left (Real.negMulLog_nonneg (ratio_mem_Icc hdom ⟨hx.1.le, hx.2⟩).1
      (ratio_mem_Icc hdom ⟨hx.1.le, hx.2⟩).2) (hle x hx)

/-- Theorem 7, first inequality (`ArXiv.tex` L1019, true conditional mean `dtMean μ τ₁ τ₂`):
for `μ' = truncIntervalMeasure μ τ₁ τ₂`, `∫ x, |x - dtMean μ τ₁ τ₂| ∂μ' ≤
∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ'.prod μ')`. -/
theorem integral_abs_sub_dtMean_le_prod {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    let μ' := truncIntervalMeasure μ τ₁ τ₂
    ∫ x, |x - dtMean μ τ₁ τ₂| ∂μ' ≤ ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ'.prod μ') := by
  dsimp only; let μ' := truncIntervalMeasure μ τ₁ τ₂
  have := isProbabilityMeasure_truncIntervalMeasure h
  have hi : Integrable (id : ℝ → ℝ) μ' := (memLp_id_trunc h).integrable one_le_two
  have hi' : Integrable (fun y : ℝ ↦ y) μ' := hi
  have hprod : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (μ'.prod μ') :=
    ((hi.comp_fst μ').sub (hi.comp_snd μ')).abs
  rw [MeasureTheory.integral_prod _ hprod]
  refine integral_mono (hi.sub (integrable_const _)).abs hprod.integral_prod_left fun x ↦ ?_
  rw [show x - dtMean μ τ₁ τ₂ = ∫ y, (x - y) ∂μ' by
    rw [integral_sub (integrable_const x) hi', integral_const, probReal_univ, one_smul, dtMean_def]]
  exact abs_integral_le_integral_abs

/-- Theorem 7, second inequality (`ArXiv.tex` L1019): for `μ' = truncIntervalMeasure μ τ₁ τ₂`,
`∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ'.prod μ') ≤ 2 * crie μ τ₁ τ₂`. -/
theorem integral_abs_sub_prod_le_two_mul_crie {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    let μ' := truncIntervalMeasure μ τ₁ τ₂
    ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ'.prod μ') ≤ 2 * crie μ τ₁ τ₂ := by
  dsimp only; let μ' := truncIntervalMeasure μ τ₁ τ₂
  have := isProbabilityMeasure_truncIntervalMeasure h
  have hi : Integrable (id : ℝ → ℝ) μ' := (memLp_id_trunc h).integrable one_le_two
  have hprod : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (μ'.prod μ') :=
    ((hi.comp_fst μ').sub (hi.comp_snd μ')).abs
  let G : ℝ × ℝ → ℝ → ℝ≥0∞ := fun p z ↦ if min p.1 p.2 ≤ z ∧ z < max p.1 p.2 then 1 else 0
  have hGm : Measurable (uncurry G) := Measurable.ite
    ((measurableSet_le (measurable_fst.fst.min measurable_fst.snd) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.fst.max measurable_fst.snd)))
    measurable_const measurable_const
  have hlhs : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |p.1 - p.2| ∂(μ'.prod μ') =
      ∫⁻ p : ℝ × ℝ, (∫⁻ z, G p z) ∂(μ'.prod μ') := by
    refine lintegral_congr fun p ↦ ?_
    have habs : max p.1 p.2 - min p.1 p.2 = |p.1 - p.2| := by
      rcases le_total p.1 p.2 with hp | hp
      · rw [max_eq_right hp, min_eq_left hp, abs_of_nonpos (sub_nonpos.mpr hp)]; ring
      · rw [max_eq_left hp, min_eq_right hp, abs_of_nonneg (sub_nonneg.mpr hp)]
    rw [show (fun z ↦ G p z) = (Ico (min p.1 p.2) (max p.1 p.2)).indicator (fun _ ↦ 1) by
        ext z; simp [G, indicator_apply],
      lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, one_mul, habs]
  have hrhs : ∫⁻ z, (∫⁻ p : ℝ × ℝ, G p z ∂(μ'.prod μ')) =
      ∫⁻ z in Ioc τ₁ τ₂, ENNReal.ofReal (2 * (survivalFun μ' z * cdf μ' z)) := by
    have h1 : ∀ z : ℝ, ∫⁻ p : ℝ × ℝ, G p z ∂(μ'.prod μ') =
        ENNReal.ofReal (2 * (survivalFun μ' z * cdf μ' z)) := fun z ↦ by
      have hcongr : (fun p : ℝ × ℝ ↦ G p z) = fun p ↦
          (Iic z ×ˢ Ioi z).indicator (fun _ ↦ 1) p + (Ioi z ×ˢ Iic z).indicator (fun _ ↦ 1) p := by
        ext p; dsimp [G]
        rcases le_or_gt p.1 z with hx | hx <;> rcases le_or_gt p.2 z with hy | hy <;>
          simp [mem_prod, hx, hy, min_le_iff, lt_max_iff, not_le.mpr, not_lt.mpr]
      rw [hcongr, lintegral_add_left (Measurable.indicator measurable_const
          (measurableSet_Iic.prod measurableSet_Ioi)),
        lintegral_indicator (measurableSet_Iic.prod measurableSet_Ioi),
        lintegral_indicator (measurableSet_Ioi.prod measurableSet_Iic),
        setLIntegral_const, setLIntegral_const, Measure.prod_prod, Measure.prod_prod, one_mul,
        one_mul, show μ' (Iic z) = ENNReal.ofReal (cdf μ' z) by
          rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)],
        show μ' (Ioi z) = ENNReal.ofReal (survivalFun μ' z) by
          rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)],
        mul_comm (ENNReal.ofReal (cdf μ' z)), ← two_mul,
        ← ENNReal.ofReal_mul (survivalFun_nonneg μ' z),
        ← show ENNReal.ofReal 2 = 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun z ↦ ?_
    rw [h1 z]; by_cases hz : z ∈ Ioc τ₁ τ₂; · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; simp only [mem_Ioc, not_and, not_le] at hz
      have ht := survivalFun_truncIntervalMeasure h z
      by_cases h1z : z ≤ τ₁
      · rw [ite_eq_left h1z, survivalFun_def] at ht; simp [show cdf μ' z = 0 by linarith]
      · rw [ite_eq_right h1z, ite_eq_left (hz (not_le.mp h1z)).le] at ht
        simp [show survivalFun μ' z = 0 from ht]
  have hint_z : IntegrableOn (fun z ↦ 2 * (survivalFun μ' z * cdf μ' z)) (Ioc τ₁ τ₂) :=
    integrableOn_Ioc_bdd (C := 2) (((measurable_survivalFun μ').mul
      (monotone_cdf μ').measurable).const_mul 2 |>.aestronglyMeasurable) fun z _ ↦
      ⟨mul_nonneg zero_le_two (mul_nonneg (survivalFun_nonneg μ' z) (cdf_nonneg μ' z)),
        by nlinarith [survivalFun_le_one μ' z, cdf_le_one μ' z,
          survivalFun_nonneg μ' z, cdf_nonneg μ' z]⟩
  have hton : ∫⁻ p : ℝ × ℝ, (∫⁻ z, G p z) ∂(μ'.prod μ') =
      ∫⁻ z, (∫⁻ p : ℝ × ℝ, G p z ∂(μ'.prod μ')) :=
    (lintegral_prod (uncurry G) hGm.aemeasurable).symm.trans
      (lintegral_prod_symm (uncurry G) hGm.aemeasurable)
  rw [show ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ'.prod μ') =
      2 * ∫ z in Ioc τ₁ τ₂, survivalFun μ' z * cdf μ' z by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        hprod.aestronglyMeasurable, ← integral_const_mul,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ mul_nonneg zero_le_two
        (mul_nonneg (survivalFun_nonneg μ' z) (cdf_nonneg μ' z))) hint_z.aestronglyMeasurable,
      hlhs, hton, hrhs]]
  exact mul_le_mul_of_nonneg_left (integral_survivalFun_mul_cdf_truncIntervalMeasure_le_crie h)
    zero_le_two

end OrderingsAndTransformBounds

/-! ### Section 1 upper-endpoint limits (`τ₂ → ∞`) and Lemma 4 `(≥)` equivalence -/

section AsymptoticLimitsAndLemma4

/-- Section 1 upper-endpoint limit (`ArXiv.tex` L146):
`Tendsto (fun τ₂ ↦ crie μ t τ₂) atTop (𝓝 (dcre μ t))`. -/
theorem tendsto_crie_atTop_dcre {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (hSt : 0 < survivalFun μ t) (hint : Integrable id μ)
    (hdcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t)) :
    Tendsto (fun τ₂ ↦ crie μ t τ₂) atTop (𝓝 (dcre μ t)) := by
  let S := survivalFun μ
  have hS_eq : S = fun x ↦ 1 - cdf μ x := funext (survivalFun_def μ)
  have hSlim : Tendsto S atTop (𝓝 0) := by
    rw [hS_eq, show (0 : ℝ) = 1 - 1 by norm_num]
    exact tendsto_const_nhds.sub (ProbabilityTheory.tendsto_cdf_atTop (μ := μ))
  let F : ℝ → ℝ → ℝ := fun τ₂ x ↦
    if x ≤ τ₂ then Real.negMulLog ((S x - S τ₂) / (S t - S τ₂)) else 0
  let bound : ℝ → ℝ := fun x ↦ Real.negMulLog (S x / S t) + S x / S t
  have hF_meas : ∀ τ₂, AEStronglyMeasurable (F τ₂) (volume.restrict (Ioi t)) := fun τ₂ ↦
    ((Real.continuous_negMulLog.measurable.comp (((measurable_survivalFun μ).sub_const
      _).div_const _)).ite measurableSet_Iic measurable_const).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioi t)) :=
    hdcre.add ((integrableOn_survivalFun_Ioi hint t).div_const _)
  have h_ev : ∀ᶠ τ₂ in atTop, S τ₂ < S t := hSlim.eventually (Iio_mem_nhds hSt)
  have h_bd : ∀ᶠ τ₂ in atTop, ∀ᵐ x ∂(volume.restrict (Ioi t)), ‖F τ₂ x‖ ≤ bound x := by
    filter_upwards [h_ev] with τ₂ hτ
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have hx_le : S x ≤ S t := antitone_survivalFun μ (mem_Ioi.mp hx).le
    have hxt0 : 0 ≤ S x / S t := div_nonneg (survivalFun_nonneg μ x) hSt.le
    have hxt1 : S x / S t ≤ 1 := (div_le_one hSt).mpr hx_le
    have hb_nn : 0 ≤ bound x := add_nonneg (Real.negMulLog_nonneg hxt0 hxt1) hxt0
    by_cases hxτ : x ≤ τ₂
    · have hu0 : 0 ≤ (S x - S τ₂) / (S t - S τ₂) :=
        div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hxτ)) (sub_pos.mpr hτ).le
      have hu_le : (S x - S τ₂) / (S t - S τ₂) ≤ S x / S t := by
        rw [div_le_div_iff₀ (sub_pos.mpr hτ) hSt]
        nlinarith [mul_le_mul_of_nonneg_right hx_le (survivalFun_nonneg μ τ₂)]
      dsimp only [F]
      rw [ite_eq_left hxτ, Real.norm_of_nonneg (Real.negMulLog_nonneg hu0 (hu_le.trans hxt1))]
      exact negMulLog_le_add_self hu0 hu_le hxt1
    · dsimp only [F]
      rw [ite_eq_right hxτ, norm_zero]
      exact hb_nn
  have h_lim : ∀ᵐ x ∂(volume.restrict (Ioi t)),
      Tendsto (fun τ₂ ↦ F τ₂ x) atTop (𝓝 (Real.negMulLog (S x / S t))) := by
    refine ae_of_all _ fun x ↦ ?_
    have hratio : Tendsto (fun τ₂ ↦ (S x - S τ₂) / (S t - S τ₂)) atTop (𝓝 (S x / S t)) := by
      have h1 : Tendsto (fun τ₂ ↦ (S x - S τ₂) / (S t - S τ₂)) atTop
          (𝓝 ((S x - 0) / (S t - 0))) :=
        Tendsto.div (tendsto_const_nhds.sub hSlim) (tendsto_const_nhds.sub hSlim) (by linarith)
      simpa only [sub_zero] using h1
    refine (Real.continuous_negMulLog.continuousAt.tendsto.comp hratio).congr' ?_
    filter_upwards [eventually_ge_atTop x] with τ₂ hxτ
    dsimp only [F, Function.comp_apply]
    exact (ite_eq_left hxτ).symm
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hF_meas) h_bd hbound_int h_lim
  rw [dcre_def]
  refine htend.congr' ?_
  filter_upwards [h_ev] with τ₂ _
  rw [crie_def, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases h1 : t < x <;> by_cases h2 : x ≤ τ₂ <;> simp [F, S, h1, h2]

/-- Section 1 limit at `τ₁ = 0` (`ArXiv.tex` L146):
`Tendsto (fun τ₂ ↦ crie μ 0 τ₂) atTop (𝓝 (cre μ))`. -/
theorem tendsto_crie_zero_atTop_cre {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioi 0)) :
    Tendsto (fun τ₂ ↦ crie μ 0 τ₂) atTop (𝓝 (cre μ)) := by
  have hS0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  simpa only [hS0, div_one, dcre_zero_eq_cre hS0] using
    tendsto_crie_atTop_dcre (μ := μ) (t := 0) (by linarith) hint
      (by simpa only [hS0, div_one] using hcre)

/-- Lemma 4 `(≥)` forward direction (`ArXiv.tex` L414): if
`genFailureRate μ f t τ₂ ≤ genFailureRate ν g t τ₂` on `[τ₁, τ₂)`, then `gfrRatio μ ν · τ₁ τ₂` is
antitone on `[τ₁, τ₂)`. -/
theorem antitoneOn_gfrRatio_of_genFailureRate_ge {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ}
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    (hle : ∀ t ∈ Set.Ico τ₁ τ₂, genFailureRate μ f t τ₂ ≤ genFailureRate ν g t τ₂) :
    AntitoneOn (fun x ↦ gfrRatio μ ν x τ₁ τ₂) (Set.Ico τ₁ τ₂) := by
  have hmono := monotoneOn_gfrRatio_of_genFailureRate_le hν hgm hgnn hμ hfm hfnn
    (fun x hx ↦ (hdom x hx).symm) hle
  intro x₁ hx₁ x₂ hx₂ hx12
  dsimp only
  have hg1 : 0 < gfrRatio ν μ x₁ τ₁ τ₂ := by
    rw [gfrRatio_eq_exp_integral_sub hν hgm hgnn hμ hfm hfnn hx₁.1 (hdom x₁ hx₁).2
      (hdom x₁ hx₁).1]
    exact Real.exp_pos _
  have hg2 : 0 < gfrRatio ν μ x₂ τ₁ τ₂ := by
    rw [gfrRatio_eq_exp_integral_sub hν hgm hgnn hμ hfm hfnn hx₂.1 (hdom x₂ hx₂).2
      (hdom x₂ hx₂).1]
    exact Real.exp_pos _
  have hinv1 : gfrRatio μ ν x₁ τ₁ τ₂ = (gfrRatio ν μ x₁ τ₁ τ₂)⁻¹ := by
    simp only [gfrRatio_def, inv_div]
  have hinv2 : gfrRatio μ ν x₂ τ₁ τ₂ = (gfrRatio ν μ x₂ τ₁ τ₂)⁻¹ := by
    simp only [gfrRatio_def, inv_div]
  rw [hinv1, hinv2, inv_le_inv₀ hg2 hg1]
  exact hmono hx₁ hx₂ hx12

/-- Lemma 4 `(≥)` converse (`ArXiv.tex` L414, repaired with `AntitoneOn`): if `gfrRatio μ ν · τ₁ τ₂`
is antitone on `[τ₁, τ₂)` and densities `f, g` are continuous at `t ∈ (τ₁, τ₂)`, then
`genFailureRate μ f t τ₂ ≤ genFailureRate ν g t τ₂`. -/
theorem genFailureRate_ge_of_antitoneOn_gfrRatio {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ}
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    {t : ℝ} (ht : t ∈ Set.Ioo τ₁ τ₂) (hf_cont : ContinuousAt f t) (hg_cont : ContinuousAt g t)
    (hanti : AntitoneOn (fun x ↦ gfrRatio μ ν x τ₁ τ₂) (Set.Ico τ₁ τ₂)) :
    genFailureRate μ f t τ₂ ≤ genFailureRate ν g t τ₂ := by
  refine genFailureRate_le_of_monotoneOn_gfrRatio hν hgm hgnn hμ hfm hfnn
    (fun x hx ↦ (hdom x hx).symm) ht hg_cont hf_cont fun x₁ hx₁ x₂ hx₂ hx12 ↦ ?_
  dsimp only
  have hg1 : 0 < gfrRatio μ ν x₁ τ₁ τ₂ := by
    rw [gfrRatio_eq_exp_integral_sub hμ hfm hfnn hν hgm hgnn hx₁.1 (hdom x₁ hx₁).1
      (hdom x₁ hx₁).2]
    exact Real.exp_pos _
  have hg2 : 0 < gfrRatio μ ν x₂ τ₁ τ₂ := by
    rw [gfrRatio_eq_exp_integral_sub hμ hfm hfnn hν hgm hgnn hx₂.1 (hdom x₂ hx₂).1
      (hdom x₂ hx₂).2]
    exact Real.exp_pos _
  have hinv1 : gfrRatio ν μ x₁ τ₁ τ₂ = (gfrRatio μ ν x₁ τ₁ τ₂)⁻¹ := by
    simp only [gfrRatio_def, inv_div]
  have hinv2 : gfrRatio ν μ x₂ τ₁ τ₂ = (gfrRatio μ ν x₂ τ₁ τ₂)⁻¹ := by
    simp only [gfrRatio_def, inv_div]
  rw [hinv1, hinv2, inv_le_inv₀ hg1 hg2]
  exact hanti hx₁ hx₂ hx12

end AsymptoticLimitsAndLemma4

end Papers.arxiv_2603_16037
