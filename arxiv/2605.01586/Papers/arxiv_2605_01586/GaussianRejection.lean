module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Devroye, Joe R. Hill, "The Pearson IV
   distribution: Random variate generation and applications", arXiv:2605.01586,
   https://arxiv.org/abs/2605.01586. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_01586.Defs
public import Papers.arxiv_2605_01586.Basic
public import Papers.arxiv_2605_01586.GammaAndSmallA

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Gaussian Domination and Algorithm 4 (`§7`)

Formalizes Section 7 (Gaussian domination, `simplegaussian` Algorithm 4, Lemma 1, Figure
`arctan-pearson2.pdf`, and Case-1 Taylor-sign / algebraic simplification notes) of Devroye & Hill
(`arXiv:2605.01586`) under standard Lean axioms. Section 10 full parameter-space coverage lives
in `Coverage.lean`.
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal Topology NNReal

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set

section PrivateHelpers

private lemma map_tan_arctanPearsonIVMeasure' {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    (arctanPearsonIVMeasure a s).map Real.tan = pearsonIVLaw a s := by
  have htan : Measurable Real.tan := (show Real.tan = fun x ↦ sin x / cos x from funext
    tan_eq_sin_div_cos) ▸ continuous_sin.measurable.div continuous_cos.measurable
  rw [← map_arctan_pearsonIVLaw ha s, Measure.map_map htan continuous_arctan.measurable,
    show Real.tan ∘ Real.arctan = id from funext tan_arctan, Measure.map_id]
private lemma arctanMeasure_eq_withDensity' (a s : ℝ) : arctanPearsonIVMeasure a s =
    volume.withDensity (fun y ↦ ENNReal.ofReal (arctanPearsonIVPDFReal a s y)) :=
  (pearsonIVArctanMeasure_def a s).trans
    (congrArg volume.withDensity (funext (pearsonIVArctanPDF_apply a s)))
private lemma rejection_of_withDensity' {p q D : ℝ → ℝ} {M c : ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_meas : Measurable p) (hq_nn : ∀ x, 0 ≤ q x)
    (hq_meas : Measurable q) (hq_int : Integrable q) (hq_one : ∫ x, q x = 1)
    (hD_meas : Measurable D) (hD_nn : ∀ x, 0 ≤ D x) (hM_pos : 0 < M)
    (hEnv : ∀ x, D x ≤ M) (hc_pos : 0 < c) (hprod : ∀ᵐ x ∂volume, p x * D x = c * q x)
    [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x))] :
    let ν := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
    rejectionAcceptedLaw ν D M = volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) ∧
    rejectionAcceptProb ν D M = c / M := by
  intro ν; have hAE : IsAERejectionEnvelope ν D M :=
    ⟨hM_pos, ae_of_all _ fun x ↦ (abs_of_nonneg (hD_nn x)).symm ▸ hEnv x⟩
  have hL : ∀ {A : Set ℝ}, MeasurableSet A → ∫⁻ x in A, ENNReal.ofReal |D x| ∂ν =
      ENNReal.ofReal c * ∫⁻ x in A, ENNReal.ofReal (q x) := fun {A} hA ↦ by
    have hInd : Measurable (A.indicator fun x ↦ ENNReal.ofReal |D x|) :=
      (continuous_abs.measurable.comp hD_meas).ennreal_ofReal.indicator hA
    dsimp only [ν]; rw [← lintegral_indicator hA, ← lintegral_indicator hA,
      lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal hInd,
      ← lintegral_const_mul _ (hq_meas.ennreal_ofReal.indicator hA)]
    refine lintegral_congr_ae ?_; filter_upwards [hprod] with x hx; by_cases hxA : x ∈ A
    · simp only [Pi.mul_apply, indicator_of_mem hxA, abs_of_nonneg (hD_nn x),
        ← ENNReal.ofReal_mul (hp_nn x), hx, ENNReal.ofReal_mul hc_pos.le]
    · simp only [Pi.mul_apply, indicator_of_notMem hxA, mul_zero]
  have hL_univ : ∫⁻ x, ENNReal.ofReal |D x| ∂ν = ENNReal.ofReal c := by
    simpa only [Measure.restrict_univ, hq_one, ENNReal.ofReal_one, mul_one,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn)] using hL .univ
  refine ⟨?_, ?_⟩
  · rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure hD_meas hAE]; ext A hA
    rw [rejectionTargetMeasure_apply ν D hA, hL_univ, hL hA, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
      one_mul, withDensity_apply _ hA]
  · rw [rejectionAcceptProb_eq hD_meas hAE, (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ abs_nonneg _) hc_pos.le).mp ((ofReal_integral_eq_lintegral_ofReal
        (integrable_abs_of_isAERejectionEnvelope hD_meas hAE)
        (ae_of_all _ fun _ ↦ abs_nonneg _)).trans hL_univ), div_eq_inv_mul]
private lemma rejection_to_arctan' {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {ν : Measure ℝ}
    [IsFiniteMeasure ν] {p D : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_meas : Measurable p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (hD_meas : Measurable D)
    (hD_nn : ∀ x, 0 ≤ D x) (hD_le : ∀ x, D x ≤ 1) {c : ℝ} (hc_pos : 0 < c)
    (hprod : ∀ᵐ x ∂volume, p x * D x = c * arctanPearsonIVPDFReal a s x) :
    IsRejectionEnvelope Set.univ D 1 ∧ rejectionAcceptedLaw ν D 1 = arctanPearsonIVMeasure a s ∧
      (rejectionAcceptedLaw ν D 1).map Real.tan = pearsonIVLaw a s ∧
      rejectionAcceptProb ν D 1 = c := by
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := hν ▸ ‹_›
  have hres := rejection_of_withDensity' (D := D) hp_nn hp_meas (pearsonIVArctanPDFReal_nonneg a s)
    (measurable_pearsonIVArctanPDFReal a s) (integrable_pearsonIVArctanPDFReal a s)
    (integral_pearsonIVArctanPDFReal ha s) hD_meas hD_nn one_pos hD_le hc_pos hprod
  rw [← hν, ← arctanMeasure_eq_withDensity' a s, div_one] at hres
  exact ⟨⟨one_pos, fun y _ ↦ (abs_of_nonneg (hD_nn y)).symm ▸ hD_le y⟩,
    hres.1, hres.1 ▸ map_tan_arctanPearsonIVMeasure' ha s, hres.2⟩
private lemma arctanPDF_eq_zero_of_notMem_Ioo' {a : ℝ} (ha : 1 < a) (s : ℝ) {u : ℝ}
    (hu : u ∉ Ioo (-Real.pi / 2) (Real.pi / 2)) : arctanPearsonIVPDFReal a s u = 0 := by
  by_cases habs : |u| ≤ π / 2
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hu
    have hcos : cos u = 0 := by
      rcases abs_le.mp habs with ⟨_, _⟩; rcases hu with hu | hu
      · rw [show u = -π / 2 by linarith, neg_div, cos_neg, cos_pi_div_two]
      · rw [show u = π / 2 by linarith, cos_pi_div_two]
    change pearsonIVArctanPDFReal a s u = 0; rw [pearsonIVArctanPDFReal_of_mem
      (by linarith) s habs, hcos, zero_pow two_ne_zero, zero_rpow (by linarith), mul_zero]
  · exact pearsonIVArctanPDFReal_of_notMem s fun h' ↦ habs h'.2
private lemma arctanMode_eq_arctan_priv' {a : ℝ} (ha : 1 < a) (s : ℝ) :
    arctanMode a s = Real.arctan (arctanModeSlope a s) := by
  set m := arctanMode a s; set y₀ := arctan (arctanModeSlope a s)
  have ha12 : 1 / 2 < a := (by linarith)
  have hy₀_mem : y₀ ∈ Ioo (-π / 2) (π / 2) :=
    ⟨by linarith [neg_pi_div_two_lt_arctan (arctanModeSlope a s)], arctan_lt_pi_div_two _⟩
  have hm_mem : m ∈ Ioo (-π / 2) (π / 2) := by_contra fun hnot ↦ by
    linarith [(pearsonIVArctanPDFReal_pos ha12 s ⟨by linarith [pi_pos], by positivity⟩).trans_le
      (arctanPearsonIV_le_mode ha.le s 0), arctanPDF_eq_zero_of_notMem_Ioo' ha s hnot]
  have hlog_le : log (arctanPearsonIVPDFReal a s y₀) ≤ log (arctanPearsonIVPDFReal a s m) :=
    (log_le_log_iff (pearsonIVArctanPDFReal_pos ha12 s hy₀_mem)
      (pearsonIVArctanPDFReal_pos ha12 s hm_mem)).mpr (arctanPearsonIV_le_mode ha.le s y₀)
  have htan_y₀ : tan y₀ = s / (2 * (a - 1)) := (tan_arctan _).trans (arctanModeSlope_def a s)
  set g : ℝ → ℝ := fun t ↦ log (arctanPearsonIVPDFReal a s t)
  have hmvt : ∀ {u v : ℝ}, u ∈ Ioo (-π / 2) (π / 2) → v ∈ Ioo (-π / 2) (π / 2) → u < v →
      ∃ c ∈ Ioo u v, s - 2 * (a - 1) * tan c = (g v - g u) / (v - u) := fun hu hv huv ↦
    exists_hasDerivAt_eq_slope g (fun t ↦ s - 2 * (a - 1) * tan t) huv
      (fun t ht ↦ (hasDerivAt_log_arctanPearsonIV ha12 s
        ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hasDerivAt_log_arctanPearsonIV ha12 s ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)
  rcases lt_trichotomy m y₀ with hlt | heq | hgt
  · obtain ⟨c, hc, _⟩ := hmvt hm_mem hy₀_mem hlt
    have htan_lt := (strictMonoOn_tan ⟨by linarith [hm_mem.1, hc.1], hc.2.trans hy₀_mem.2⟩
      (by simpa [neg_div] using hy₀_mem) hc.2).trans_eq htan_y₀
    linarith [(lt_div_iff₀' (by linarith : 0 < 2 * (a - 1))).mp htan_lt,
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog_le) (sub_pos.mpr hlt).le]
  · exact heq
  · obtain ⟨c, hc, _⟩ := hmvt hy₀_mem hm_mem hgt
    have htan_gt := htan_y₀.symm.trans_lt (strictMonoOn_tan (by simpa [neg_div] using hy₀_mem)
      ⟨by linarith [hy₀_mem.1, hc.1], hc.2.trans hm_mem.2⟩ hc.1)
    linarith [(div_lt_iff₀' (by linarith : 0 < 2 * (a - 1))).mp htan_gt,
      div_nonneg (sub_nonneg.mpr hlog_le) (sub_pos.mpr hgt).le]
private lemma arctanMode_mem_Ioo' {a : ℝ} (ha : 1 < a) (s : ℝ) :
    arctanMode a s ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := (arctanMode_eq_arctan_priv' ha s).symm ▸
  ⟨by linarith [neg_pi_div_two_lt_arctan (arctanModeSlope a s)], arctan_lt_pi_div_two _⟩
private lemma arctanMode_nonneg' {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ arctanMode a s := by
  rw [arctanMode_eq_arctan_priv' ha s, arctan_nonneg, arctanModeSlope_def]; positivity
private lemma tan_arctanMode' {a : ℝ} (ha : 1 < a) (s : ℝ) :
    Real.tan (arctanMode a s) = arctanModeSlope a s :=
  (congrArg tan (arctanMode_eq_arctan_priv' ha s)).trans (tan_arctan _)
private lemma arctan_sub_le' {x y : ℝ} (hxy : x ≤ y) : Real.arctan y - Real.arctan x ≤ y - x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope arctan (fun t ↦ 1 / (1 + t ^ 2)) hlt
      continuous_arctan.continuousOn (fun t _ ↦ hasDerivAt_arctan t)
    have hc1 : 1 / (1 + c ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith [sq_nonneg c]) (by positivity)
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc; nlinarith [sub_pos.mpr hlt]

end PrivateHelpers

/-! ### 1. Gaussian Domination & Algorithm 4 (`§7` `simplegaussian`, Lemma 1) -/

section Section7

private lemma deriv_log_arctanMode_eq {a : ℝ} (ha : 1 < a) (s : ℝ) :
    deriv (fun t ↦ Real.log (arctanPearsonIVPDFReal a s t)) (arctanMode a s) = 0 := by
  rw [(hasDerivAt_log_arctanPearsonIV (by linarith : 1 / 2 < a) s
    (arctanMode_mem_Ioo' ha s)).deriv, tan_arctanMode' ha s, arctanModeSlope_def]
  field_simp [show a - 1 ≠ 0 by linarith]; ring
private lemma deriv2_log_arctanMode_eq {a : ℝ} (ha : 1 < a) (s : ℝ) :
    (deriv^[2] (fun t ↦ Real.log (arctanPearsonIVPDFReal a s t))) (arctanMode a s) =
      -2 * gaussianDomScale a s ^ 2 := by
  change deriv (deriv (fun t ↦ log (arctanPearsonIVPDFReal a s t))) (arctanMode a s) = _
  rw [(hasDerivAt_deriv_log_arctanPearsonIV (by linarith : 1 / 2 < a) s
    (arctanMode_mem_Ioo' ha s)).deriv, arctanMode_eq_arctan_priv' ha s, cos_arctan, one_div,
    inv_pow, sq_sqrt (by positivity), div_inv_eq_mul, gaussianDomScale_def,
    sq_sqrt (by positivity)]; ring
private lemma deriv3_log_arctanMode_eq {a : ℝ} (ha : 1 < a) (s : ℝ) :
    (deriv^[3] (fun t ↦ Real.log (arctanPearsonIVPDFReal a s t))) (arctanMode a s) =
      -4 * arctanModeSlope a s * gaussianDomScale a s ^ 2 := by
  change deriv (deriv^[2] (fun t ↦ log (arctanPearsonIVPDFReal a s t))) (arctanMode a s) = _
  rw [(hasDerivAt_deriv2_log_arctanPearsonIV (by linarith : 1 / 2 < a) s
    (arctanMode_mem_Ioo' ha s)).deriv, tan_arctanMode' ha s, arctanMode_eq_arctan_priv' ha s,
    cos_arctan, div_pow, one_pow, sq_sqrt (by positivity), div_div_eq_mul_div, div_one,
    gaussianDomScale_def, sq_sqrt (by positivity)]; ring
private lemma anti_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Icc a b, f' t ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ hle t (interior_subset ht))
private lemma mono_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hge : ∀ t ∈ Icc a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ hge t (interior_subset ht))
private lemma hd_sub_mul (m d t : ℝ) : HasDerivAt (fun u ↦ (u - m) * d) d t := by
  simpa using ((hasDerivAt_id t).sub_const m).mul_const d
private lemma hd_sub_sq (m d t : ℝ) : HasDerivAt (fun u ↦ (u - m) ^ 2 / 2 * d) ((t - m) * d) t :=
  by simpa using ((((hasDerivAt_id t).sub_const m).pow 2).div_const 2).mul_const d
private lemma arctanModeSlope_lt_quarter {a : ℝ} (ha : 1 < a) {s : ℝ}
    (htan : Real.tan (arctanMode a s) ≤ 3 / (4 * Real.pi)) : arctanModeSlope a s < 1 / 4 := by
  have := tan_arctanMode' ha s; linarith [(div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    (by linarith [pi_gt_three] : 3 * (4 : ℝ) < 1 * (4 * π))]

/-- Right-tail quadratic Taylor upper bound for `g = log h` on `[m, π / 2)` (`main.tex:702`). -/
theorem alg4_taylor_upper_right {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 ≤ s) {y : ℝ}
    (hmy : arctanMode a s ≤ y) (hy : y < Real.pi / 2) :
    Real.log (arctanPearsonIVPDFReal a s y) ≤
      Real.log (arctanPearsonIVPDFReal a s (arctanMode a s)) +
        (y - arctanMode a s) ^ 2 / 2 *
          (deriv^[2] (fun t ↦ Real.log (arctanPearsonIVPDFReal a s t)) (arctanMode a s)) := by
  set m := arctanMode a s; set g : ℝ → ℝ := fun t ↦ log (arctanPearsonIVPDFReal a s t)
  set d2 := (deriv^[2] g) m; let φ : ℝ → ℝ := fun t ↦ g t - g m - (t - m) ^ 2 / 2 * d2
  let φ' : ℝ → ℝ := fun t ↦ deriv g t - (t - m) * d2; have ha12 : 1 / 2 < a := (by linarith)
  have hm0 := arctanMode_nonneg' ha hs; have hm_mem := arctanMode_mem_Ioo' ha s
  have hIoo : ∀ t ∈ Icc m y, t ∈ Ioo (-π / 2) (π / 2) := fun _ ht ↦
    ⟨by linarith [pi_pos, ht.1, hm0], ht.2.trans_lt hy⟩
  have hφ'_anti : AntitoneOn φ' (Icc m y) := anti_of_deriv (fun t ht ↦
    let h := hasDerivAt_deriv_log_arctanPearsonIV ha12 s (hIoo t ht)
    (h.congr_deriv h.deriv.symm).sub (hd_sub_mul m d2 t)) fun t ht ↦ by
    have hm := hIoo t ht; change deriv (deriv g) t - deriv (deriv g) m ≤ 0
    rw [(hasDerivAt_deriv_log_arctanPearsonIV ha12 s hm).deriv,
      (hasDerivAt_deriv_log_arctanPearsonIV ha12 s hm_mem).deriv]
    have hct := cos_pos_of_mem_Ioo ⟨by linarith [hm.1], hm.2⟩
    have hcs := pow_le_pow_left₀ hct.le (strictAntiOn_cos.antitoneOn ⟨hm0, hm_mem.2.le.trans
      (by linarith [pi_pos])⟩ ⟨hm0.trans ht.1, ht.2.trans (by linarith [pi_pos])⟩ ht.1) 2
    linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ 2 * (a - 1)) (sq_pos_of_pos hct) hcs]
  have hle : φ y ≤ φ m := (anti_of_deriv (fun t ht ↦
    let h := hasDerivAt_log_arctanPearsonIV ha12 s (hIoo t ht)
    ((h.congr_deriv h.deriv.symm).sub_const _).sub (hd_sub_sq m d2 t)) fun t ht ↦
    (hφ'_anti ⟨le_rfl, hmy⟩ ht ht.1).trans_eq (by
      dsimp only [φ']; rw [deriv_log_arctanMode_eq ha s]; ring)) ⟨le_rfl, hmy⟩ ⟨hmy, le_rfl⟩ hmy
  dsimp only [φ] at hle; linarith

/-- Left-tail cubic Taylor upper bound for `g = log h` on `(-π / 2, m]` (`main.tex:703`, with the
corrected `+` sign on `(y - m) ^ 3 / 6 * g'''(m)`). -/
theorem alg4_taylor_upper_left {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 ≤ s) {y : ℝ}
    (hy : -Real.pi / 2 < y) (hym : y ≤ arctanMode a s) :
    Real.log (arctanPearsonIVPDFReal a s y) ≤
      Real.log (arctanPearsonIVPDFReal a s (arctanMode a s)) +
        (y - arctanMode a s) ^ 2 / 2 *
          (deriv^[2] (fun t ↦ Real.log (arctanPearsonIVPDFReal a s t)) (arctanMode a s)) +
        (y - arctanMode a s) ^ 3 / 6 *
          (deriv^[3] (fun t ↦ Real.log (arctanPearsonIVPDFReal a s t)) (arctanMode a s)) := by
  set m := arctanMode a s; set g : ℝ → ℝ := fun t ↦ log (arctanPearsonIVPDFReal a s t)
  set d2 := (deriv^[2] g) m; set d3 := (deriv^[3] g) m
  let ψ : ℝ → ℝ := fun t ↦ g t - g m - (t - m) ^ 2 / 2 * d2 - (t - m) ^ 3 / 6 * d3
  let ψ' : ℝ → ℝ := fun t ↦ deriv g t - (t - m) * d2 - (t - m) ^ 2 / 2 * d3
  let ψ'' : ℝ → ℝ := fun t ↦ (deriv^[2] g) t - d2 - (t - m) * d3
  have ha12 : 1 / 2 < a := (by linarith); have hm0 := arctanMode_nonneg' ha hs
  have hm_mem := arctanMode_mem_Ioo' ha s
  have hIoo : ∀ t ∈ Icc y m, t ∈ Ioo (-π / 2) (π / 2) := fun _ ht ↦
    ⟨hy.trans_le ht.1, ht.2.trans_lt hm_mem.2⟩
  have hψ''_mono : MonotoneOn ψ'' (Icc y m) := mono_of_deriv (fun t ht ↦
    let h := hasDerivAt_deriv2_log_arctanPearsonIV ha12 s (hIoo t ht)
    ((h.congr_deriv h.deriv.symm).sub_const d2).sub (hd_sub_mul m d3 t)) fun t ht ↦ by
    have hm := hIoo t ht; change 0 ≤ deriv (deriv^[2] g) t - deriv (deriv^[2] g) m
    rw [(hasDerivAt_deriv2_log_arctanPearsonIV ha12 s hm).deriv,
      (hasDerivAt_deriv2_log_arctanPearsonIV ha12 s hm_mem).deriv]
    have hct := cos_pos_of_mem_Ioo ⟨by linarith [hm.1], hm.2⟩
    have hcm := cos_pos_of_mem_Ioo ⟨by linarith [hm_mem.1], hm_mem.2⟩
    have htm := tan_nonneg_of_nonneg_of_le_pi_div_two hm0 hm_mem.2.le
    suffices hcmp : 4 * (a - 1) * tan t / cos t ^ 2 ≤ 4 * (a - 1) * tan m / cos m ^ 2 by linarith
    rcases le_or_gt 0 t with ht0 | ht0
    · have htl := strictMonoOn_tan.monotoneOn ⟨by linarith [hm.1], hm.2⟩
        ⟨by linarith [hm_mem.1], hm_mem.2⟩ ht.2
      have hcs := pow_le_pow_left₀ hcm.le (strictAntiOn_cos.antitoneOn ⟨ht0, hm.2.le.trans
        (by linarith [pi_pos])⟩ ⟨hm0, hm_mem.2.le.trans (by linarith [pi_pos])⟩ ht.2) 2
      rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left
        (div_le_div₀ htm htl (sq_pos_of_pos hcm) hcs) (by linarith)
    · have htn : tan t < 0 := tan_eq_sin_div_cos t ▸
        div_neg_of_neg_of_pos (sin_neg_of_neg_of_neg_pi_lt ht0 (by linarith [hm.1])) hct
      exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) htn)
        (sq_pos_of_pos hct)).le.trans (div_nonneg (mul_nonneg (by linarith) htm) (sq_nonneg _))
  have hψ'_anti : AntitoneOn ψ' (Icc y m) := anti_of_deriv (fun t ht ↦
    let h := hasDerivAt_deriv_log_arctanPearsonIV ha12 s (hIoo t ht)
    ((h.congr_deriv h.deriv.symm).sub (hd_sub_mul m d2 t)).sub (hd_sub_sq m d3 t)) fun t ht ↦
    (hψ''_mono ht ⟨hym, le_rfl⟩ ht.2).trans_eq (by dsimp only [ψ'']; ring)
  have hle : ψ y ≤ ψ m := (mono_of_deriv (fun t ht ↦
    let h := hasDerivAt_log_arctanPearsonIV ha12 s (hIoo t ht)
    (((h.congr_deriv h.deriv.symm).sub_const _).sub (hd_sub_sq m d2 t)).sub
      (((((hasDerivAt_id t).sub_const m).pow 3).div_const 6).mul_const d3 |>.congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat]; ring))) fun t ht ↦
    (by dsimp only [ψ']; rw [deriv_log_arctanMode_eq ha s]; ring : (0 : ℝ) = ψ' m) ▸
      (hψ'_anti ht ⟨hym, le_rfl⟩ ht.2)) ⟨le_rfl, hym⟩ ⟨hym, le_rfl⟩ hym
  dsimp only [ψ] at hle; linarith

/-- Case-1 sign-discrepancy counterexample (`main.tex:703`): at `(a, s, y) = (2, 2, 0)`, the literal
`-(y - m) ^ 3 / 6 * g'''(m)` expression is strictly smaller than `log h(0)` and therefore fails
as an upper bound. -/
theorem alg4_taylor_left_literal_sign_counterexample :
    let m := arctanMode 2 2
    let g : ℝ → ℝ := fun t ↦ Real.log (arctanPearsonIVPDFReal 2 2 t)
    g m + (0 - m) ^ 2 / 2 * (deriv^[2] g m) - (0 - m) ^ 3 / 6 * (deriv^[3] g m) < g 0 := by
  intro m g
  have ha : (1 : ℝ) < 2 := by norm_num
  have ha12 : (1 / 2 : ℝ) < 2 := by norm_num
  have hm_eq : m = π / 4 := by
    dsimp only [m]
    rw [arctanMode_eq_arctan_priv' ha 2, arctanModeSlope_def]
    norm_num [arctan_one]
  have hd2 : deriv^[2] g m = -4 := by
    dsimp only [g, m]; rw [deriv2_log_arctanMode_eq ha 2, gaussianDomScale_def, arctanModeSlope_def]
    norm_num
  have hd3 : deriv^[3] g m = -8 := by
    dsimp only [g, m]; rw [deriv3_log_arctanMode_eq ha 2, gaussianDomScale_def, arctanModeSlope_def]
    norm_num
  have hγ_pos : 0 < pearsonIVConst 2 2 := pearsonIVConst_pos ha12 2
  have h0_eq : g 0 = log (pearsonIVConst 2 2) := by
    dsimp only [g]
    change log (pearsonIVArctanPDFReal 2 2 0) = _
    rw [pearsonIVArctanPDFReal_of_mem ha12 2 (by simp only [abs_zero]; positivity)]
    simp
  have hm_val : arctanPearsonIVPDFReal 2 2 m = pearsonIVConst 2 2 * exp (π / 2) / 2 := by
    rw [hm_eq]
    change pearsonIVArctanPDFReal 2 2 (π / 4) = _
    rw [pearsonIVArctanPDFReal_of_mem ha12 2 (abs_of_pos (by positivity) |>.le.trans
      (by linarith [pi_pos])), cos_pi_div_four]
    have hcos2 : ((√2 / 2) ^ 2) ^ (2 - 1 : ℝ) = (1 / 2 : ℝ) := by
      rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    rw [hcos2, show (2 : ℝ) * (π / 4) = π / 2 by ring]; ring
  have hgm_eq : g m = log (pearsonIVConst 2 2) + π / 2 - log 2 := by
    dsimp only [g]
    rw [hm_val, log_div (mul_pos hγ_pos (exp_pos _)).ne' (by norm_num),
      log_mul hγ_pos.ne' (exp_pos _).ne', log_exp]
  rw [hd2, hd3, h0_eq, hgm_eq, hm_eq]
  have hpi_lo : (3 : ℝ) < π := pi_gt_three
  have hpi_hi : π < 3.15 := pi_lt_d2
  have hlog2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  nlinarith [sq_nonneg π]

/-- Asymmetric piecewise Gaussian envelope (`main.tex:706-709`, Figure `arctan-pearson2.pdf`)
for `1 < a`, `0 ≤ s`, `tan(m) ≤ 3 / (4 * π)`. -/
theorem alg4_asymmetric_envelope {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 ≤ s)
    (htan : Real.tan (arctanMode a s) ≤ 3 / (4 * Real.pi)) (y : ℝ) :
    let m := arctanMode a s
    let h := arctanPearsonIVPDFReal a s
    let τ := gaussianDomScale a s
    h y ≤ if m ≤ y then h m * Real.exp (-τ ^ 2 * (y - m) ^ 2)
      else h m * Real.exp (-τ ^ 2 * (y - m) ^ 2 / 2) := by
  intro m h τ; have ha12 : 1 / 2 < a := (by linarith)
  have hm_mem := arctanMode_mem_Ioo' ha s; have hm_pos := pearsonIVArctanPDFReal_pos ha12 s hm_mem
  have hlog_le : ∀ {u : ℝ}, u ∈ Ioo (-π / 2) (π / 2) → h u ≤ h m * exp (log (h u) - log (h m)) :=
    fun hu ↦ by rw [exp_sub, exp_log (pearsonIVArctanPDFReal_pos ha12 s hu), exp_log hm_pos,
      mul_div_cancel₀ _ hm_pos.ne']
  split_ifs with hmy
  · by_cases hy : y < π / 2
    · refine (hlog_le ⟨by linarith [arctanMode_nonneg' ha hs, pi_pos], hy⟩).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hm_pos.le)
      have ht := alg4_taylor_upper_right ha hs hmy hy; rw [deriv2_log_arctanMode_eq ha s] at ht
      linarith
    · dsimp only [h]; rw [arctanPDF_eq_zero_of_notMem_Ioo' ha s fun h' ↦ hy h'.2]; positivity
  · have hym : y ≤ m := (not_le.mp hmy).le; by_cases hy : -π / 2 < y
    · refine (hlog_le ⟨hy, hym.trans_lt hm_mem.2⟩).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hm_pos.le)
      have ht := alg4_taylor_upper_left ha hs hy hym
      rw [deriv2_log_arctanMode_eq ha s, deriv3_log_arctanMode_eq ha s] at ht
      have hDβ : (m - y) * arctanModeSlope a s ≤ 3 / 4 := (mul_le_mul (by linarith [hm_mem.2])
        (by rwa [← tan_arctanMode' ha s] : arctanModeSlope a s ≤ 3 / (4 * π))
        (by rw [arctanModeSlope_def]; positivity) pi_pos.le).trans_eq
        (by rw [mul_div_assoc', mul_comm π 3, mul_div_mul_right _ _ pi_ne_zero])
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg (y - m)) (sq_nonneg τ))
        (show 2 / 3 * ((m - y) * arctanModeSlope a s) - 1 / 2 ≤ 0 by linarith [hDβ]),
        (by ring : (y - m) ^ 2 / 2 * (-2 * τ ^ 2) + (y - m) ^ 3 / 6 * (-4 * arctanModeSlope a s *
          τ ^ 2) - (-τ ^ 2 * (y - m) ^ 2 / 2) =
          (y - m) ^ 2 * τ ^ 2 * (2 / 3 * ((m - y) * arctanModeSlope a s) - 1 / 2))]
    · dsimp only [h]; rw [arctanPDF_eq_zero_of_notMem_Ioo' ha s fun h' ↦ hy h'.1]; positivity

/-- Specialization of `alg4_asymmetric_envelope` to the Section 7 figure `arctan-pearson2.pdf`
(`a = 16`, `s = 6`, `main.tex:783-787`). -/
theorem alg4_asymmetric_envelope_16_6 (y : ℝ) :
    let m := arctanMode 16 6
    let h := arctanPearsonIVPDFReal 16 6
    let τ := gaussianDomScale 16 6
    h y ≤ if m ≤ y then h m * Real.exp (-τ ^ 2 * (y - m) ^ 2)
      else h m * Real.exp (-τ ^ 2 * (y - m) ^ 2 / 2) := by
  refine alg4_asymmetric_envelope (by norm_num) (by norm_num) ?_ y
  rw [tan_arctanMode' (by norm_num), arctanModeSlope_def,
    show (6 : ℝ) / (2 * (16 - 1)) = 1 / 5 by norm_num, le_div_iff₀ (by positivity)]
  linarith [pi_lt_d2]

/-- Symmetric Gaussian upper envelope `h(y) ≤ h(m) * exp(-τ ^ 2 * (y - m) ^ 2 / 2)` on all of `ℝ`
(`main.tex:724`). -/
theorem alg4_gaussian_envelope {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 ≤ s)
    (htan : Real.tan (arctanMode a s) ≤ 3 / (4 * Real.pi)) (y : ℝ) :
    let m := arctanMode a s
    let h := arctanPearsonIVPDFReal a s
    let τ := gaussianDomScale a s
    h y ≤ h m * Real.exp (-τ ^ 2 * (y - m) ^ 2 / 2) := by
  intro m h τ; have hasym := alg4_asymmetric_envelope ha hs htan y; dsimp only at hasym
  split_ifs at hasym with hmy
  · exact hasym.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (y - m))]))
      (pearsonIVArctanPDFReal_nonneg a s m))
  · exact hasym

/-- Exactness and expected iteration counts for both branches of Algorithm 4 (`simplegaussian`,
`main.tex:749-810`). -/
theorem alg4_exact {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 ≤ s)
    (htan : Real.tan (arctanMode a s) ≤ 3 / (4 * Real.pi)) :
    let m := arctanMode a s
    let h := arctanPearsonIVPDFReal a s
    let τ := gaussianDomScale a s
    let v : ℝ≥0 := ⟨1 / τ ^ 2, by positivity⟩
    let D₁ := fun y : ℝ ↦ h y / (h m * Real.exp (-τ ^ 2 * (y - m) ^ 2 / 2))
    let D₂ := fun y : ℝ ↦ h y / h m
    (gaussianReal 0 1).map (fun n ↦ m + n / τ) = gaussianReal m v ∧
      IsRejectionEnvelope Set.univ D₁ 1 ∧
      rejectionAcceptedLaw (gaussianReal m v) D₁ 1 = arctanPearsonIVMeasure a s ∧
      (rejectionAcceptedLaw (gaussianReal m v) D₁ 1).map Real.tan = pearsonIVLaw a s ∧
      (rejectionAcceptProb (gaussianReal m v) D₁ 1)⁻¹ = √(2 * Real.pi) * h m / τ ∧
      IsRejectionEnvelope Set.univ D₂ 1 ∧
      rejectionAcceptedLaw (TauCeti.Probability.uniformMeasure (-Real.pi / 2) (Real.pi / 2))
          D₂ 1 = arctanPearsonIVMeasure a s ∧
      (rejectionAcceptedLaw (TauCeti.Probability.uniformMeasure (-Real.pi / 2) (Real.pi / 2))
          D₂ 1).map Real.tan = pearsonIVLaw a s ∧
      (rejectionAcceptProb (TauCeti.Probability.uniformMeasure (-Real.pi / 2) (Real.pi / 2))
          D₂ 1)⁻¹ = Real.pi * h m := by
  intro m h τ v D₁ D₂; have ha12 : 1 / 2 < a := (by linarith)
  have hτ_pos : 0 < τ := (by dsimp only [τ]; rw [gaussianDomScale_def]; positivity)
  have hv_ne : v ≠ 0 := fun h0 ↦ (by positivity : (0 : ℝ) < 1 / τ ^ 2).ne'
    (congrArg NNReal.toReal h0)
  have hm_pos := pearsonIVArctanPDFReal_pos ha12 s (arctanMode_mem_Ioo' ha s)
  have hmap_gauss : (gaussianReal 0 1).map (fun n ↦ m + n / τ) = gaussianReal m v := by
    rw [show (fun n : ℝ ↦ m + n / τ) = (fun x ↦ x + m) ∘ (fun n ↦ τ⁻¹ * n) from funext fun n ↦
        by simp only [Function.comp_apply, div_eq_mul_inv]; ring, ← Measure.map_map (by fun_prop)
      (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_add_const]
    exact congrArg₂ gaussianReal (by simp) (Subtype.ext (by simp [v, inv_pow]))
  have hprod₁ : ∀ᵐ y ∂volume, gaussianPDFReal m v y * D₁ y = (τ / (√(2 * π) * h m)) * h y :=
    ae_of_all _ fun y ↦ by
      have hv_eq : (v : ℝ) = 1 / τ ^ 2 := rfl; rw [gaussianPDFReal_def]; dsimp only [D₁]
      rw [show √(2 * π * (v : ℝ)) = √(2 * π) / τ by
        rw [hv_eq, mul_one_div, sqrt_div (by positivity), sqrt_sq hτ_pos.le],
        show -(y - m) ^ 2 / (2 * (v : ℝ)) = -τ ^ 2 * (y - m) ^ 2 / 2 by
        rw [hv_eq]; field_simp [hτ_pos.ne'], inv_div]
      field_simp [hm_pos.ne', (exp_pos _).ne',
        (sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne', hτ_pos.ne']
  have hres₁ := rejection_to_arctan' ha12 s (gaussianPDFReal_nonneg m v)
    (by rw [gaussianPDFReal_def]; fun_prop)
    (by ext A hA; rw [gaussianReal_apply m hv_ne A, withDensity_apply _ hA]; congr 1)
    ((measurable_pearsonIVArctanPDFReal a s).div (by fun_prop))
    (fun y ↦ div_nonneg (pearsonIVArctanPDFReal_nonneg a s y) (by positivity))
    (fun y ↦ (div_le_one (by positivity)).mpr (alg4_gaussian_envelope ha hs htan y))
    (by positivity) hprod₁
  set uPDF := TauCeti.Probability.uniformPDFReal (-π / 2) (π / 2)
  have hprod₂ : ∀ᵐ y ∂volume, uPDF y * D₂ y = (π * h m)⁻¹ * h y := ae_of_all _ fun y ↦ by
    dsimp only [uPDF, D₂, h]; by_cases hy : y ∈ Ioc (-π / 2) (π / 2)
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hy, show π / 2 - -π / 2 = π by ring]
      field_simp [pi_ne_zero, hm_pos.ne']
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hy, zero_mul,
        arctanPDF_eq_zero_of_notMem_Ioo' ha s fun h' ↦ hy ⟨h'.1, h'.2.le⟩, mul_zero]
  have hu_nn : ∀ y, 0 ≤ uPDF y := fun y ↦ by
    dsimp only [uPDF]; by_cases hy : y ∈ Ioc (-π / 2) (π / 2)
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hy, inv_nonneg]; linarith [pi_pos]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hy]
  have hres₂ := rejection_to_arctan' ha12 s hu_nn TauCeti.Probability.measurable_uniformPDFReal
    (TauCeti.Probability.uniformMeasure_eq_withDensity.trans (congrArg volume.withDensity
      (funext TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal)))
    ((measurable_pearsonIVArctanPDFReal a s).div_const _)
    (fun y ↦ div_nonneg (pearsonIVArctanPDFReal_nonneg a s y) hm_pos.le)
    (fun y ↦ (div_le_one hm_pos).mpr (arctanPearsonIV_le_mode ha.le s y)) (by positivity) hprod₂
  exact ⟨hmap_gauss, hres₁.1, hres₁.2.1, hres₁.2.2.1,
    by rw [show rejectionAcceptProb (gaussianReal m v) D₁ 1 = τ / (√(2 * π) * h m) from
        hres₁.2.2.2]; field_simp [hτ_pos.ne', hm_pos.ne'],
    hres₂.1, hres₂.2.1, hres₂.2.2.1,
    by rw [show rejectionAcceptProb (TauCeti.Probability.uniformMeasure (-π / 2) (π / 2)) D₂ 1 =
        (π * h m)⁻¹ from hres₂.2.2.2, inv_inv]⟩

/-- Expected number of iterations of Algorithm 4 (`simplegaussian`, `main.tex:749-755`). -/
@[expose] def alg4ExpectedIter (a s : ℝ) : ℝ :=
  if √(2 / Real.pi) ≤ gaussianDomScale a s then
    √(2 * Real.pi) * arctanPearsonIVPDFReal a s (arctanMode a s) / gaussianDomScale a s
  else Real.pi * arctanPearsonIVPDFReal a s (arctanMode a s)

/-- Evaluation of `alg4ExpectedIter`. -/
@[simp] theorem alg4ExpectedIter_def (a s : ℝ) : alg4ExpectedIter a s =
    if √(2 / Real.pi) ≤ gaussianDomScale a s then
      √(2 * Real.pi) * arctanPearsonIVPDFReal a s (arctanMode a s) / gaussianDomScale a s
    else Real.pi * arctanPearsonIVPDFReal a s (arctanMode a s) := rfl

/-- Case-1 algebraic identity note (`main.tex:763`): `π * √(1 + 4 / π)` equals `√(π^2 + 4π)`
rather than `√(π^2 + 4)`. -/
theorem alg4_lemma1_pi_sqrt_identity :
    Real.pi * Real.sqrt (1 + 4 / Real.pi) = Real.sqrt (Real.pi ^ 2 + 4 * Real.pi) ∧
      Real.sqrt (Real.pi ^ 2 + 4) < Real.pi * Real.sqrt (1 + 4 / Real.pi) := by
  have hid : π * √(1 + 4 / π) = √(π ^ 2 + 4 * π) := by
    calc
      π * √(1 + 4 / π) = √(π ^ 2) * √(1 + 4 / π) := by rw [sqrt_sq pi_pos.le]
      _ = √(π ^ 2 * (1 + 4 / π)) := (sqrt_mul (sq_nonneg π) _).symm
      _ = √(π ^ 2 + 4 * π) := by congr 1; field_simp [pi_ne_zero]
  exact ⟨hid, hid ▸ sqrt_lt_sqrt (by positivity) (by nlinarith [pi_gt_three])⟩

private lemma one_add_inv_two_mul_rpow_ge {a : ℝ} (ha : 1 ≤ a) :
    (3 / 2 : ℝ) ≤ (1 + 1 / (2 * a)) ^ a := by
  have ha0 : a ≠ 0 := by linarith
  have h := geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / a)
    (sub_nonneg.mpr (div_le_one_of_le₀ ha (by linarith))) (by positivity) zero_le_one
    (add_sub_cancel _ _) (p₁ := (1 + 1 / (2 * a)) ^ a) (p₂ := 1)
  rw [← rpow_mul (by positivity), mul_one_div_cancel ha0, rpow_one, one_rpow,
    mul_one, mul_one] at h
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ a)
  rw [mul_add, mul_add, mul_sub, mul_one, ← mul_assoc, mul_one_div_cancel ha0, one_mul] at h2
  have : a * (1 / (2 * a)) = 1 / 2 := by field_simp [ha0]
  linarith

private lemma pearsonIVGamma_le_unif_plus {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    pearsonIVGamma a s ≤ pearsonIVGammaStar a s * (1 + 3 / (2 * Real.pi ^ 2)) ^ 2 := by
  have hup := pearsonIVGamma_le_pearsonIVGammaPlus ha s
  have h1 : 1 ≤ √(a ^ 2 + (s / 2) ^ 2) := one_le_sqrt.mpr (by nlinarith [sq_nonneg (s / 2)])
  have hboyd : 3 / (2 * π ^ 2 * √(a ^ 2 + (s / 2) ^ 2)) ≤ 3 / (2 * π ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [pi_pos])
  have hden : 1 ≤ √(1 + 1 / (6 * a)) * √(1 + 1 / (6 * (a + 1 / 2))) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_sqrt.mpr (by linarith [show 0 ≤ 1 / (6 * a) by positivity]))
      (one_le_sqrt.mpr (by linarith [show 0 ≤ 1 / (6 * (a + 1 / 2)) by positivity]))
  have hfac : (1 + 3 / (2 * π ^ 2 * √(a ^ 2 + (s / 2) ^ 2))) ^ 2 /
      (√(1 + 1 / (6 * a)) * √(1 + 1 / (6 * (a + 1 / 2)))) ≤ (1 + 3 / (2 * π ^ 2)) ^ 2 :=
    (div_le_self (by positivity) hden).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  exact hup.trans ((pearsonIVGammaPlus_def a s).symm ▸
    mul_le_mul_of_nonneg_left hfac (pearsonIVGammaStar_pos ha s).le)

private lemma arctanPearsonIV_mode_upper_bound {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 ≤ s)
    (htan : Real.tan (arctanMode a s) ≤ 3 / (4 * Real.pi)) :
    arctanPearsonIVPDFReal a s (arctanMode a s) ≤
      (49 / 45 : ℝ) * ((a - 1 / 2) / √a) * √(1 + arctanModeSlope a s ^ 2) := by
  set β := arctanModeSlope a s; have ha0 : 0 < a := (by linarith)
  have hβ_nn : 0 ≤ β := by dsimp only [β]; rw [arctanModeSlope_def]; positivity
  have hβ_lt4 := arctanModeSlope_lt_quarter ha htan
  have hle_slope : s / (2 * a) ≤ β := by
    dsimp only [β]; rw [arctanModeSlope_def]
    exact div_le_div_of_nonneg_left hs (by linarith) (by linarith)
  have hexp_diff : exp (s * (arctan β - arctan (s / (2 * a)))) ≤ 6 / 5 := by
    have hs_eq : s = 2 * (a - 1) * β := by
      dsimp only [β]; rw [arctanModeSlope_def]; field_simp [show a - 1 ≠ 0 by linarith]
    have hdiff : s * (β - s / (2 * a)) = 2 * ((a - 1) / a) * β ^ 2 := by
      rw [hs_eq]; field_simp [ha0.ne']; ring
    have : (a - 1) / a ≤ 1 := (div_le_one ha0).mpr (by linarith)
    have harg : s * (arctan β - arctan (s / (2 * a))) ≤ 1 / 8 := by
      have hle1 : s * (arctan β - arctan (s / (2 * a))) ≤ 2 * ((a - 1) / a) * β ^ 2 :=
        hdiff ▸ mul_le_mul_of_nonneg_left (arctan_sub_le' hle_slope) hs
      nlinarith [sq_nonneg β]
    exact (exp_le_exp.mpr harg).trans (lt_of_pow_lt_pow_left₀ 8 (by norm_num)
      (by rw [← exp_nat_mul]; norm_num; linarith [exp_one_lt_d9])).le
  have hboyd_lin : 1 + 3 / (2 * π ^ 2) ≤ 7 / 6 := by
    linarith [(div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by nlinarith [pi_gt_three] : (3 : ℝ) * 6 ≤ 1 * (2 * π ^ 2))]
  have hboyd : (1 + 3 / (2 * π ^ 2)) ^ 2 ≤ 49 / 36 :=
    (pow_le_pow_left₀ (by positivity) hboyd_lin 2).trans_eq (by norm_num)
  have hγ_simp : pearsonIVGammaStar a s * exp (s * arctan β) * (1 / (1 + β ^ 2)) ^ (a - 1) =
      ((a - 1 / 2) / √a) * (((1 + (s / (2 * a)) ^ 2) / (1 + β ^ 2)) ^ (a - 1) *
        √(1 + (s / (2 * a)) ^ 2)) * exp (s * (arctan β - arctan (s / (2 * a)))) *
      ((√(π / exp 1))⁻¹ * ((1 + 1 / (2 * a)) ^ a)⁻¹) := by
    have h1 : (1 / (1 + β ^ 2)) ^ (a - 1) = ((1 + β ^ 2) ^ (a - 1))⁻¹ := by
      rw [one_div, inv_rpow (by positivity)]
    have h2 : (1 + (s / (2 * a)) ^ 2) ^ (a - 1 / 2) = (1 + (s / (2 * a)) ^ 2) ^ (a - 1) *
        √(1 + (s / (2 * a)) ^ 2) := by
      rw [sqrt_eq_rpow, ← rpow_add (by positivity)]; congr 1; ring
    have h3 : exp (s * (arctan β - arctan (s / (2 * a)))) = exp (-s * arctan (s / (2 * a))) *
        exp (s * arctan β) := by rw [← exp_add]; congr 1; ring
    rw [pearsonIVGammaStar_def, h1, h2, div_rpow (by positivity) (by positivity),
      div_eq_mul_inv, h3]; ring
  have hbase : ((1 + (s / (2 * a)) ^ 2) / (1 + β ^ 2)) ^ (a - 1) ≤ 1 :=
    rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr
      (by linarith [pow_le_pow_left₀ (div_nonneg hs (by positivity)) hle_slope 2])) (by linarith)
  have hrt_b : √(1 + (s / (2 * a)) ^ 2) ≤ √(1 + β ^ 2) :=
    sqrt_le_sqrt (by linarith [pow_le_pow_left₀ (div_nonneg hs (by positivity)) hle_slope 2])
  have hpie : (√(π / exp 1))⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr <| Or.inr <|
    one_le_sqrt.mpr ((one_le_div (exp_pos 1)).mpr (by linarith [exp_one_lt_d9, pi_gt_d2]))
  have ha_inv : ((1 + 1 / (2 * a)) ^ a)⁻¹ ≤ 2 / 3 := (inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2)
    (one_add_inv_two_mul_rpow_ge ha.le)).trans_eq (by norm_num)
  have : 0 ≤ a - 1 / 2 := (by linarith)
  have hp3 : pearsonIVGammaStar a s * exp (s * arctan β) * (1 / (1 + β ^ 2)) ^ (a - 1) ≤
      ((a - 1 / 2) / √a) * (1 * √(1 + β ^ 2)) * (6 / 5) * (1 * (2 / 3)) :=
    hγ_simp ▸ mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hbase hrt_b
      (by positivity) zero_le_one) (by positivity)) hexp_diff (exp_pos _).le (by positivity))
      (mul_le_mul hpie ha_inv (by positivity) zero_le_one) (by positivity) (by positivity)
  rw [(arctanPearsonIV_mode_eq ha s).1]
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pearsonIVGamma_le_unif_plus
      ha.le s) (exp_pos _).le) (by positivity)).trans ((mul_le_mul hp3 hboyd
    (by positivity) (by positivity)).trans_eq' (by ring))).trans_eq (by ring)

/-- Section 7 Lemma 1 (`main.tex:740-746`): the expected number of iterations of Algorithm 4 is
at most `√(2 * π + π ^ 2)` uniformly for `1 < a`, `0 ≤ s`, `tan(m) ≤ 3 / (4 * π)`. -/
theorem alg4_expected_iter_le {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 ≤ s)
    (htan : Real.tan (arctanMode a s) ≤ 3 / (4 * Real.pi)) :
    alg4ExpectedIter a s ≤ √(2 * Real.pi + Real.pi ^ 2) := by
  have ha0 : 0 < a := (by linarith); have hmode := arctanPearsonIV_mode_upper_bound ha hs htan
  have hβ_nn : 0 ≤ arctanModeSlope a s := by rw [arctanModeSlope_def]; positivity
  have hβ_lt4 := arctanModeSlope_lt_quarter ha htan
  have h1β : 1 + arctanModeSlope a s ^ 2 < 17 / 16 := by nlinarith
  have hτ2 : (a - 1) * (1 + arctanModeSlope a s ^ 2) = gaussianDomScale a s ^ 2 := by
    rw [gaussianDomScale_def, sq_sqrt (mul_nonneg (by linarith) (by positivity))]
  rw [alg4ExpectedIter_def]; split_ifs with hτ
  · have hτ_pos : 0 < gaussianDomScale a s := lt_of_lt_of_le (sqrt_pos.mpr (by positivity)) hτ
    have hsq_tau : 2 / π ≤ gaussianDomScale a s ^ 2 :=
      (sq_sqrt (by positivity : 0 ≤ 2 / π)).symm ▸ pow_le_pow_left₀ (by positivity) hτ 2
    have hpi4 : 1 / 2 < 2 / π :=
      (div_lt_div_iff₀ (by norm_num) pi_pos).mpr (by linarith [pi_lt_four])
    have ha_sub : 8 / 17 < a - 1 := by
      linarith only [hsq_tau, hpi4, hτ2 ▸ mul_lt_mul_of_pos_left h1β (by linarith)]
    have hquad_a : (a - 1 / 2) ^ 2 / (a * (a - 1)) < 7 / 5 := (div_lt_iff₀
      (mul_pos ha0 (by linarith))).mpr (by nlinarith [show 5 / 2 < 4 * a * (a - 1) by nlinarith])
    have hdiv_bound : arctanPearsonIVPDFReal a s (arctanMode a s) / gaussianDomScale a s <
        49 / 45 * √(7 / 5) := by
      have hsq1β : √(1 + arctanModeSlope a s ^ 2) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      refine (div_le_div_of_nonneg_right hmode hτ_pos.le).trans_lt ?_
      rw [gaussianDomScale_def, sqrt_mul (by linarith), show 49 / 45 * ((a - 1 / 2) / √a) *
          √(1 + arctanModeSlope a s ^ 2) / (√(a - 1) * √(1 + arctanModeSlope a s ^ 2)) =
          49 / 45 * ((a - 1 / 2) / (√a * √(a - 1))) by field_simp [hsq1β],
        ← sqrt_mul ha0.le, ← sqrt_sq (by linarith : 0 ≤ a - 1 / 2), ← sqrt_div (sq_nonneg _)]
      gcongr
    have hsq_r := pow_lt_pow_left₀ hdiv_bound
      (div_nonneg (pearsonIVArctanPDFReal_nonneg a s _) hτ_pos.le) (by norm_num : 2 ≠ 0)
    rw [mul_pow, sq_sqrt (by norm_num)] at hsq_r; rw [mul_div_assoc]
    refine (lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg _) ?_).le
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    nlinarith [pi_gt_three, pi_pos]
  · have hτ_lt : gaussianDomScale a s ^ 2 < 2 / π := (pow_lt_pow_left₀ (not_le.mp hτ)
      (by rw [gaussianDomScale_def]; exact sqrt_nonneg _) (by norm_num : 2 ≠ 0)).trans_eq
      (sq_sqrt (by positivity))
    have ha_sub : a - 1 < 2 / π := (le_mul_of_one_le_right (by linarith)
      (le_add_of_nonneg_right (sq_nonneg _))).trans_lt (hτ2 ▸ hτ_lt)
    have h1 : (a - 1 / 2) ^ 2 / a < 11 / 12 := (div_lt_iff₀ ha0).mpr
      (by nlinarith [div_lt_div_of_pos_left two_pos (by norm_num) pi_gt_three])
    have hprod : ((a - 1 / 2) / √a * √(1 + arctanModeSlope a s ^ 2)) ^ 2 < (1 : ℝ) ^ 2 := by
      rw [one_pow, mul_pow, div_pow, sq_sqrt ha0.le, sq_sqrt (by positivity)]
      exact (mul_lt_mul h1 h1β.le (by positivity) (by norm_num)).trans (by norm_num)
    have hhm_lt : arctanPearsonIVPDFReal a s (arctanMode a s) < 49 / 45 :=
      hmode.trans_lt (by nlinarith [lt_of_pow_lt_pow_left₀ 2 zero_le_one hprod])
    have hA := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hhm_lt
      (pearsonIVArctanPDFReal_nonneg a s _) (by norm_num : 2 ≠ 0)) (sq_pos_of_pos pi_pos)
    have hC := mul_lt_mul_of_pos_left (show π * ((49 / 45 : ℝ) ^ 2 - 1) < 2 by
      nlinarith only [pi_lt_four]) pi_pos
    exact (lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg _)
      (by rw [sq_sqrt (by positivity), mul_pow]; linarith only [hA, hC])).le

end Section7

end Papers.arxiv_2605_01586
