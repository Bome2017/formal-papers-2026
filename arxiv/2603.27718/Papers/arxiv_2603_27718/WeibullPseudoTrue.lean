module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27718.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2603_27718.WeibullLocalPower

/-!
# Proportional Weibull Local Power: Pseudo-True Parameter and Score Root

Asymptotic Kullback--Leibler maximization, score-root characterization, finite-sample ratio
maximum-likelihood estimation, and local `O(ε)` consistency for the proportional Weibull local
power analysis in Section 2.3 (`exIntro`, `eqBC2020`, lines 207–209), Section 6.2
(`exampleTrueWeibull`, lines 597–620), and Appendix F.1 (`secWeibullDeriv`, `eqKL`, `eqSolution`,
`eqSolveX`, `inducedRepl20261115.tex`, lines 1122–1150) of H. S. Battey and N. Reid, *Induced
replication and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms:
`weibullExpectedLogLik`, `weibullPseudoTrue`, `weibullPseudoTrue_rpow`,
`hasDerivAt_weibullExpectedLogLik`, `weibullScore_mul_sub_one_pos_iff`,
`weibullScore_eq_iff_pseudoTrue`, `weibullExpectedLogLik_lt_pseudoTrue`,
`hasDerivAt_weibullPseudoTrue_one`, `isBigO_weibullPseudoTrue_sub`,
`weibullScore_integral_one_eq`, `weibullFirstOrder_iff_eqSolveX`, `strictConvexOn_eqSolveX`,
`ratioLogLik`, `existsUnique_ratioLogLik_max`, and `tendstoInMeasure_ratioMLE_weibull`.
-/

public section

namespace Papers.arxiv_2603_27718

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! #### Expected log-likelihood maximization and score root -/

/-- Expected log-likelihood objective `log ψ - 2 ∫_{(0, ∞)} log (1 + ψ z) f_Z(z) dz` of the
proportional exponential ratio model evaluated under the Weibull ratio law. -/
noncomputable def weibullExpectedLogLik (ς ψ_star ψ : ℝ) : ℝ :=
  Real.log ψ - 2 * ∫ z in Ioi 0, Real.log (1 + ψ * z) * weibullRatioPDF ς ψ_star z

theorem weibullExpectedLogLik_def (ς ψ_star : ℝ) :
    weibullExpectedLogLik ς ψ_star = fun ψ ↦
      Real.log ψ - 2 * ∫ z in Ioi 0, Real.log (1 + ψ * z) * weibullRatioPDF ς ψ_star z := by rfl

@[simp]
theorem weibullExpectedLogLik_apply (ς ψ_star ψ : ℝ) :
    weibullExpectedLogLik ς ψ_star ψ =
      Real.log ψ - 2 * ∫ z in Ioi 0, Real.log (1 + ψ * z) * weibullRatioPDF ς ψ_star z := by rfl

/-- Exact pseudo-true parameter `(ψ*) ^ (ς⁻¹)` maximizing `weibullExpectedLogLik ς ψ_star` on
`(0, ∞)`. -/
noncomputable def weibullPseudoTrue (ς ψ_star : ℝ) : ℝ := ψ_star ^ ς⁻¹

theorem weibullPseudoTrue_def (ς ψ_star : ℝ) :
    weibullPseudoTrue ς ψ_star = ψ_star ^ ς⁻¹ := by rfl

@[simp]
theorem weibullPseudoTrue_apply (ς ψ_star : ℝ) :
    weibullPseudoTrue ς ψ_star = ψ_star ^ ς⁻¹ := by rfl

private theorem rpow_sub_one_mul {x ς : ℝ} (hx : 0 < x) : x ^ (ς - 1) * x = x ^ ς := by
  rw [Real.rpow_sub hx, Real.rpow_one, div_mul_cancel₀ _ hx.ne']

private theorem image_inv_Ioi_zero : Inv.inv '' Ioi (0 : ℝ) = Ioi 0 := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ inv_pos.mpr hy, fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩

private theorem setIntegral_Ioi_inv (g : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ * g t⁻¹ := by
  nth_rw 1 [← image_inv_Ioi_zero]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (ht : 0 < t) ↦ (hasDerivAt_inv ht.ne').hasDerivWithinAt) inv_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp [smul_eq_mul, abs_neg, abs_of_pos (show 0 < (t ^ 2)⁻¹ by positivity)]

private theorem integrableOn_Ioi_inv_iff (g : ℝ → ℝ) :
    IntegrableOn g (Ioi (0 : ℝ)) ↔ IntegrableOn (fun t ↦ (t ^ 2)⁻¹ * g t⁻¹) (Ioi 0) := by
  nth_rw 1 [← image_inv_Ioi_zero]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t (ht : 0 < t) ↦ (hasDerivAt_inv ht.ne').hasDerivWithinAt) inv_injective.injOn]
  refine integrableOn_congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  simp [smul_eq_mul, abs_neg, abs_of_pos (show 0 < (t ^ 2)⁻¹ by positivity)]

private theorem weibullRatioPDF_inv_mul {ς ψ_star t : ℝ} (hψ : 0 < ψ_star) (ht : 0 < t) :
    (t ^ 2)⁻¹ * weibullRatioPDF ς ψ_star t⁻¹ = weibullRatioPDF ς ψ_star⁻¹ t := by
  rw [weibullRatioPDF_apply, weibullRatioPDF_apply,
    ite_eq_left_iff.mpr fun h ↦ (h (inv_pos.mpr ht)).elim,
    ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
  have htς1 : 0 < t ^ (ς - 1) := Real.rpow_pos_of_pos ht (ς - 1)
  have h1 : t⁻¹ ^ (ς - 1) = t / t ^ ς := by
    rw [Real.inv_rpow ht.le, Real.rpow_sub ht, Real.rpow_one, inv_div]
  rw [h1, Real.inv_rpow ht.le, ← rpow_sub_one_mul ht]
  have hd1 : 1 + ψ_star * (t ^ (ς - 1) * t)⁻¹ ≠ 0 := ne_of_gt (by positivity)
  have hd2 : 1 + ψ_star⁻¹ * (t ^ (ς - 1) * t) ≠ 0 := ne_of_gt (by positivity)
  field_simp [ht.ne', hψ.ne', htς1.ne', hd1, hd2]; ring

private theorem integrableOn_log_mul_weibullRatioPDF {ς ψ_star ψ : ℝ} (hς : 0 < ς)
    (hψ : 0 < ψ_star) (hψ₀ : 0 < ψ) :
    IntegrableOn (fun z ↦ Real.log (1 + ψ * z) * weibullRatioPDF ς ψ_star z) (Ioi 0) := by
  rw [integrableOn_Ioi_inv_iff]
  refine (integrableOn_log_inv_weibullRatioPDF hς (inv_pos.mpr hψ) (inv_pos.mpr hψ₀)).congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← mul_assoc, mul_comm ((t ^ 2)⁻¹), mul_assoc, weibullRatioPDF_inv_mul hψ ht,
    show (ψ⁻¹ * t)⁻¹ = ψ * t⁻¹ by rw [mul_inv, inv_inv]]

/-- Power identity `(weibullPseudoTrue ς ψ_star) ^ ς = ψ_star` for `0 < ς` and `0 < ψ_star`. -/
theorem weibullPseudoTrue_rpow {ς ψ_star : ℝ} (hς : 0 < ς) (hψ : 0 < ψ_star) :
    (weibullPseudoTrue ς ψ_star) ^ ς = ψ_star := by
  simp [weibullPseudoTrue_apply, ← Real.rpow_mul hψ.le, inv_mul_cancel₀ hς.ne']

/-- Differentiation under the integral sign of `weibullExpectedLogLik ς ψ_star` on `(0, ∞)`. -/
theorem hasDerivAt_weibullExpectedLogLik {ς ψ_star ψ : ℝ} (hς : 0 < ς) (hψ : 0 < ψ_star)
    (hψ₀ : 0 < ψ) :
    HasDerivAt (weibullExpectedLogLik ς ψ_star)
      (ψ⁻¹ - 2 * ψ_star * ς *
        ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z))) ψ := by
  let F : ℝ → ℝ → ℝ := fun w z ↦ Real.log (1 + w * z) * weibullRatioPDF ς ψ_star z
  let F' : ℝ → ℝ → ℝ := fun w z ↦ (z / (1 + w * z)) * weibullRatioPDF ς ψ_star z
  have hm_pdf := measurable_weibullRatioPDF ς ψ_star
  have hs : Ioo (ψ / 2) (2 * ψ) ∈ 𝓝 ψ := Ioo_mem_nhds (by linarith) (by linarith)
  have hderiv_int : HasDerivAt (fun w ↦ ∫ z in Ioi 0, F w z) (∫ z in Ioi 0, F' ψ z) ψ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall fun w ↦ ((Real.measurable_log.comp (measurable_const.add
        (measurable_id.const_mul w))).mul hm_pdf).aestronglyMeasurable)
      (integrableOn_log_mul_weibullRatioPDF hς hψ hψ₀)
      (((measurable_id.div (measurable_const.add (measurable_id.const_mul ψ))).mul
        hm_pdf).aestronglyMeasurable) ?_
      (((integrableOn_weibullRatioPDF_Ioi hς hψ).1).const_mul (2 / ψ)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z) w ⟨hw1, _⟩
      have hpdf := weibullRatioPDF_nonneg hς hψ z
      have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw1.le
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hpdf)]
      refine mul_le_mul_of_nonneg_right ?_ hpdf
      rw [div_le_div_iff₀ (by positivity) hψ₀]; nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z) w ⟨hw1, _⟩
      have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw1.le
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x * z) z w := by
        simpa using ((hasDerivAt_id w).mul_const z).const_add 1
      exact (hlin.log (ne_of_gt (by positivity))).mul_const (weibullRatioPDF ς ψ_star z)
  have hint_eq : 2 * ∫ z in Ioi 0, F' ψ z =
      2 * ψ_star * ς * ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z)) := by
    rw [show 2 * ψ_star * ς * ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z)) =
      2 * ∫ z in Ioi 0, ψ_star * ς * (z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z))) by
      rw [integral_const_mul]; ring]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    dsimp only [F']; rw [weibullRatioPDF_apply, ite_eq_left hz]
    have hzς1 : 0 < z ^ (ς - 1) := Real.rpow_pos_of_pos hz (ς - 1)
    have hd1 : (1 + ψ_star * z ^ ς) ^ 2 ≠ 0 := ne_of_gt (by positivity [Real.rpow_pos_of_pos hz ς])
    have hd2 : 1 + ψ * z ≠ 0 := ne_of_gt (by positivity)
    rw [show z / (1 + ψ * z) * (ψ_star * ς * z ^ (ς - 1) / (1 + ψ_star * z ^ ς) ^ 2) =
      ψ_star * ς * (z ^ (ς - 1) * z / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z))) by
      field_simp [hd1, hd2], rpow_sub_one_mul hz]
  rw [weibullExpectedLogLik_def, ← hint_eq]
  exact (Real.hasDerivAt_log hψ₀.ne').sub (hderiv_int.const_mul 2)

private theorem weibullScore_defect_identity {ς ψ_star ψ : ℝ} (hς : 0 < ς) (hψ : 0 < ψ_star)
    (hψ₀ : 0 < ψ) :
    let k := ψ / weibullPseudoTrue ς ψ_star
    (2 * ψ * ψ_star * ς * ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z))) - 1 =
      (k ^ 2 - 1) * ς * ∫ t in Ioi 0, t ^ ς / ((1 + t ^ ς) ^ 2 * (1 + k * t) * (t + k)) ∧
    0 < ς * ∫ t in Ioi 0, t ^ ς / ((1 + t ^ ς) ^ 2 * (1 + k * t) * (t + k)) := by
  intro k; let c := weibullPseudoTrue ς ψ_star; have hc : 0 < c := Real.rpow_pos_of_pos hψ _
  have hk : 0 < k := div_pos hψ₀ hc; have hc_pow := weibullPseudoTrue_rpow hς hψ
  have himg_c : (fun t : ℝ ↦ c⁻¹ * t) '' Ioi 0 = Ioi 0 := by
    ext z; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, htz⟩ ↦ htz ▸ mul_pos (inv_pos.mpr hc) ht,
      fun hz ↦ ⟨c * z, mul_pos hc hz, inv_mul_cancel_left₀ hc.ne' z⟩⟩
  have hscale : 2 * ψ * ψ_star * ς *
        ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z)) =
      2 * ς * ∫ t in Ioi 0, k * t ^ ς / ((1 + t ^ ς) ^ 2 * (1 + k * t)) := by
    nth_rw 1 [← himg_c]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t _ ↦ (by simpa using (hasDerivAt_id t).const_mul c⁻¹ :
          HasDerivAt (fun x : ℝ ↦ c⁻¹ * x) c⁻¹ t).hasDerivWithinAt)
        (mul_right_injective₀ (inv_ne_zero hc.ne')).injOn,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)]
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) ht.le, Real.inv_rpow hc.le, hc_pow,
      show ψ * (c⁻¹ * t) = k * t by dsimp only [k, c]; ring,
      show ψ = k * c by dsimp only [k, c]; rw [div_mul_cancel₀ _ hc.ne']]
    have htς : 0 < t ^ ς := Real.rpow_pos_of_pos ht ς
    field_simp [hc.ne', hψ.ne', ne_of_gt (by positivity : 0 < 1 + ψ_star * (ψ_star⁻¹ * t ^ ς)),
      ne_of_gt (by positivity : 0 < 1 + t ^ ς), ne_of_gt (by positivity : 0 < 1 + k * t)]
  let g₁ : ℝ → ℝ := fun t ↦ k * t ^ ς / ((1 + t ^ ς) ^ 2 * (1 + k * t))
  let g₂ : ℝ → ℝ := fun t ↦ k * t ^ (ς - 1) / ((1 + t ^ ς) ^ 2 * (t + k))
  let gJ : ℝ → ℝ := fun t ↦ t ^ ς / ((1 + t ^ ς) ^ 2 * (1 + k * t) * (t + k))
  have hpdf1 := integrableOn_weibullRatioPDF_Ioi hς zero_lt_one
  have hpdf_base : IntegrableOn (fun t : ℝ ↦ t ^ (ς - 1) / (1 + t ^ ς) ^ 2) (Ioi 0) :=
    IntegrableOn.congr_fun (hpdf1.1.const_mul ς⁻¹) (fun t (ht : 0 < t) ↦ by
      rw [weibullRatioPDF_apply, ite_eq_left ht]; field_simp [hς.ne']) measurableSet_Ioi
  have hg₁_int : IntegrableOn g₁ (Ioi 0) := by
    refine hpdf_base.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have htς1 : 0 < t ^ (ς - 1) := Real.rpow_pos_of_pos ht (ς - 1)
    have htς : 0 < t ^ ς := Real.rpow_pos_of_pos ht ς
    rw [Real.norm_of_nonneg (by dsimp only [g₁]; positivity)]; dsimp only [g₁]
    rw [show k * t ^ ς / ((1 + t ^ ς) ^ 2 * (1 + k * t)) =
        (t ^ (ς - 1) / (1 + t ^ ς) ^ 2) * (k * t / (1 + k * t)) by
      rw [div_mul_div_comm]; congr 1; rw [← rpow_sub_one_mul ht]; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hg₂_int : IntegrableOn g₂ (Ioi 0) := by
    refine hpdf_base.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have htς1 : 0 < t ^ (ς - 1) := Real.rpow_pos_of_pos ht (ς - 1)
    have htς : 0 < t ^ ς := Real.rpow_pos_of_pos ht ς
    rw [Real.norm_of_nonneg (by dsimp only [g₂]; positivity)]; dsimp only [g₂]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg htς1.le (sq_nonneg (1 + t ^ ς))]
  have hgJ_int : IntegrableOn gJ (Ioi 0) := by
    refine (hg₁_int.const_mul (k⁻¹ ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have htς : 0 < t ^ ς := Real.rpow_pos_of_pos ht ς
    rw [Real.norm_of_nonneg (by dsimp only [gJ]; positivity)]; dsimp only [gJ, g₁]
    rw [show k⁻¹ ^ 2 * (k * t ^ ς / ((1 + t ^ ς) ^ 2 * (1 + k * t))) =
      t ^ ς / ((1 + t ^ ς) ^ 2 * (1 + k * t) * k) by field_simp [hk.ne']]
    exact div_le_div_of_nonneg_left htς.le (by positivity) (by gcongr; linarith)
  have hinv_eq : ∫ t in Ioi 0, g₁ t = ∫ t in Ioi 0, g₂ t := by
    rw [setIntegral_Ioi_inv g₁]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [g₁, g₂]; have htς1 : 0 < t ^ (ς - 1) := Real.rpow_pos_of_pos ht (ς - 1)
    rw [Real.inv_rpow ht.le, ← rpow_sub_one_mul ht]
    field_simp [ht.ne', htς1.ne', ne_of_gt (by positivity : 0 < 1 + (t ^ (ς - 1) * t)⁻¹),
      ne_of_gt (by positivity : 0 < 1 + k * t⁻¹),
      ne_of_gt (by positivity : 0 < 1 + t ^ (ς - 1) * t),
      ne_of_gt (by positivity : 0 < t + k)]; ring
  have hsum : (2 * ς * ∫ t in Ioi 0, g₁ t) - 1 = (k ^ 2 - 1) * ς * ∫ t in Ioi 0, gJ t := by
    have htwo : 2 * ς * ∫ t in Ioi 0, g₁ t = ς * ((∫ t in Ioi 0, g₁ t) + ∫ t in Ioi 0, g₂ t) := by
      rw [← hinv_eq]; ring
    have hone : (1 : ℝ) = ς * ∫ t in Ioi 0, t ^ (ς - 1) / (1 + t ^ ς) ^ 2 := by
      rw [← integral_const_mul]; refine hpdf1.2.symm.trans (setIntegral_congr_fun measurableSet_Ioi
        fun t (ht : 0 < t) ↦ by rw [weibullRatioPDF_apply, ite_eq_left ht]; ring)
    have hdiff_eq : (2 * ς * ∫ t in Ioi 0, g₁ t) - 1 =
        ς * ∫ t in Ioi 0, (g₁ t + g₂ t - t ^ (ς - 1) / (1 + t ^ ς) ^ 2) := by
      let g₀ : ℝ → ℝ := fun t ↦ t ^ (ς - 1) / (1 + t ^ ς) ^ 2
      have hg₁₂_int : IntegrableOn (fun t ↦ g₁ t + g₂ t) (Ioi 0) := hg₁_int.add hg₂_int
      have hsub_int : (∫ t in Ioi 0, g₁ t) + (∫ t in Ioi 0, g₂ t) - ∫ t in Ioi 0, g₀ t =
          ∫ t in Ioi 0, (g₁ t + g₂ t - g₀ t) := by
        rw [← integral_add hg₁_int hg₂_int, ← integral_sub hg₁₂_int hpdf_base]
      dsimp only [g₀] at hsub_int
      calc (2 * ς * ∫ t in Ioi 0, g₁ t) - 1
          = ς * ((∫ t in Ioi 0, g₁ t) + ∫ t in Ioi 0, g₂ t) -
              ς * ∫ t in Ioi 0, t ^ (ς - 1) / (1 + t ^ ς) ^ 2 := by rw [htwo, ← hone]
        _ = ς * ((∫ t in Ioi 0, g₁ t) + (∫ t in Ioi 0, g₂ t) -
              ∫ t in Ioi 0, t ^ (ς - 1) / (1 + t ^ ς) ^ 2) := (mul_sub _ _ _).symm
        _ = ς * ∫ t in Ioi 0, (g₁ t + g₂ t - t ^ (ς - 1) / (1 + t ^ ς) ^ 2) :=
              congrArg (ς * ·) hsub_int
    rw [hdiff_eq, show (k ^ 2 - 1) * ς * ∫ t in Ioi 0, gJ t = ς * ∫ t in Ioi 0, (k ^ 2 - 1) * gJ t
      by rw [integral_const_mul]; ring]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [g₁, g₂, gJ]; rw [← rpow_sub_one_mul ht]
    field_simp [ne_of_gt (by positivity [Real.rpow_pos_of_pos ht (ς - 1)] :
        0 < (1 + t ^ (ς - 1) * t) ^ 2),
      ne_of_gt (by positivity : 0 < 1 + k * t), ne_of_gt (by positivity : 0 < t + k)]; ring
  have hJ_pos : 0 < ς * ∫ t in Ioi 0, gJ t := by
    refine mul_pos hς ((setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          dsimp only [gJ]; positivity [Real.rpow_pos_of_pos ht ς]) hgJ_int).mpr ?_)
    have hsub : Ioi (0 : ℝ) ⊆ Function.support gJ := fun t (ht : 0 < t) ↦
      ne_of_gt (by dsimp only [gJ]; positivity [Real.rpow_pos_of_pos ht ς])
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]
    simp
  exact ⟨by rw [hscale]; exact hsum, hJ_pos⟩

/-- Sign comparison for the normalized Weibull score integral relative to `weibullPseudoTrue`. -/
theorem weibullScore_mul_sub_one_pos_iff {ς ψ_star ψ : ℝ} (hς : 0 < ς) (hψ : 0 < ψ_star)
    (hψ₀ : 0 < ψ) :
    (0 < (2 * ψ * ψ_star * ς *
        ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z))) - 1 ↔
      weibullPseudoTrue ς ψ_star < ψ) ∧
    ((2 * ψ * ψ_star * ς *
        ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z))) - 1 < 0 ↔
      ψ < weibullPseudoTrue ς ψ_star) := by
  obtain ⟨hdef, hJ⟩ := weibullScore_defect_identity hς hψ hψ₀
  set c := weibullPseudoTrue ς ψ_star
  have hc : 0 < c := Real.rpow_pos_of_pos hψ _
  have hk : 0 < ψ / c := div_pos hψ₀ hc
  rw [hdef, mul_assoc]
  constructor
  · rw [mul_pos_iff_of_pos_right hJ, sub_pos, show (1 : ℝ) < (ψ / c) ^ 2 ↔ 1 < ψ / c by
        exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩, one_lt_div hc]
  · constructor
    · intro h
      have hneg : (ψ / c) ^ 2 - 1 < 0 := by
        by_contra hge; push Not at hge; linarith [mul_nonneg hge hJ.le]
      exact (div_lt_one hc).mp (by nlinarith)
    · intro h
      have hlt : ψ / c < 1 := (div_lt_one hc).mpr h
      exact mul_neg_of_neg_of_pos (by nlinarith) hJ

/-- On `(0, ∞)`, `weibullPseudoTrue ς ψ_star` is the unique root of the score equation for
`weibullExpectedLogLik ς ψ_star`. -/
theorem weibullScore_eq_iff_pseudoTrue {ς ψ_star ψ : ℝ} (hς : 0 < ς) (hψ : 0 < ψ_star)
    (hψ₀ : 0 < ψ) :
    (ψ⁻¹ = 2 * ψ_star * ς *
      ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z))) ↔
      ψ = weibullPseudoTrue ς ψ_star := by
  obtain ⟨hdef, hJ⟩ := weibullScore_defect_identity hς hψ hψ₀
  have hc : 0 < weibullPseudoTrue ς ψ_star := Real.rpow_pos_of_pos hψ _
  constructor
  · intro h; have hm1 := congr_arg (ψ * ·) h; rw [mul_inv_cancel₀ hψ₀.ne'] at hm1
    have hmul : (2 * ψ * ψ_star * ς *
        ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z))) - 1 = 0 := by linarith [hm1]
    rw [hdef] at hmul
    have hk2 : (ψ / weibullPseudoTrue ς ψ_star) ^ 2 - 1 = 0 :=
      (mul_eq_zero.mp (by simpa only [mul_assoc] using hmul)).resolve_right hJ.ne'
    have : 0 < ψ / weibullPseudoTrue ς ψ_star := div_pos hψ₀ hc
    exact (div_eq_one_iff_eq hc.ne').mp (by nlinarith)
  · rintro rfl; rw [div_self hc.ne', one_pow, sub_self, zero_mul, zero_mul] at hdef
    exact (eq_inv_of_mul_eq_one_right (by linarith [hdef])).symm

/-- Strict global maximization of `weibullExpectedLogLik ς ψ_star` on `(0, ∞)` at
`weibullPseudoTrue ς ψ_star`. -/
theorem weibullExpectedLogLik_lt_pseudoTrue {ς ψ_star ψ : ℝ} (hς : 0 < ς) (hψ : 0 < ψ_star)
    (hψ₀ : 0 < ψ) (hne : ψ ≠ weibullPseudoTrue ς ψ_star) :
    weibullExpectedLogLik ς ψ_star ψ <
      weibullExpectedLogLik ς ψ_star (weibullPseudoTrue ς ψ_star) := by
  let c := weibullPseudoTrue ς ψ_star; have hc : 0 < c := Real.rpow_pos_of_pos hψ _
  have hcont_Ioi : ContinuousOn (weibullExpectedLogLik ς ψ_star) (Ioi 0) :=
    fun x hx ↦ (hasDerivAt_weibullExpectedLogLik hς hψ hx).continuousAt.continuousWithinAt
  have hderiv_sign : ∀ x > 0, deriv (weibullExpectedLogLik ς ψ_star) x * x =
      (1 - (x / c) ^ 2) * (ς * ∫ t in Ioi 0,
        t ^ ς / ((1 + t ^ ς) ^ 2 * (1 + (x / c) * t) * (t + x / c))) := fun x hx ↦ by
    rw [(hasDerivAt_weibullExpectedLogLik hς hψ hx).deriv]
    obtain ⟨hdef, _⟩ := weibullScore_defect_identity hς hψ hx
    have hlhs : (x⁻¹ - 2 * ψ_star * ς *
        ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + x * z))) * x =
        -((2 * x * ψ_star * ς *
          ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + x * z))) - 1) := by
      rw [sub_mul, inv_mul_cancel₀ hx.ne']; ring
    rw [hlhs, hdef]; dsimp only [c]; ring
  rcases lt_trichotomy ψ c with hlt | heq | hgt
  · refine (strictMonoOn_of_deriv_pos (convex_Ioc 0 c) (hcont_Ioi.mono Ioc_subset_Ioi_self) ?_)
      ⟨hψ₀, hlt.le⟩ ⟨hc, le_rfl⟩ hlt
    rw [interior_Ioc]; intro x ⟨hx0, hxc⟩
    obtain ⟨_, hJ⟩ := weibullScore_defect_identity hς hψ hx0
    have : x / c < 1 := (div_lt_one hc).mpr hxc; have : 0 < x / c := div_pos hx0 hc
    exact pos_of_mul_pos_left ((hderiv_sign x hx0).symm ▸ mul_pos (by nlinarith) hJ) hx0.le
  · exact (hne heq).elim
  · refine (strictAntiOn_of_deriv_neg (convex_Ici c) (hcont_Ioi.mono (Ici_subset_Ioi.mpr hc)) ?_)
      self_mem_Ici hgt.le hgt
    rw [interior_Ici]; intro x (hxc : c < x); have hx0 : 0 < x := hc.trans hxc
    obtain ⟨_, hJ⟩ := weibullScore_defect_identity hς hψ hx0
    have : 1 < x / c := (one_lt_div hc).mpr hxc
    have : deriv (weibullExpectedLogLik ς ψ_star) x * x < 0 :=
      (hderiv_sign x hx0).symm ▸ mul_neg_of_neg_of_pos (by nlinarith) hJ
    nlinarith

/-- Local derivative of `ς ↦ weibullPseudoTrue ς ψ_star` at `ς = 1`. -/
theorem hasDerivAt_weibullPseudoTrue_one {ψ_star : ℝ} (hψ : 0 < ψ_star) :
    HasDerivAt (fun ς ↦ weibullPseudoTrue ς ψ_star) (-ψ_star * Real.log ψ_star) 1 := by
  have hf : (fun ς : ℝ ↦ weibullPseudoTrue ς ψ_star) = fun ς ↦ Real.exp (Real.log ψ_star * ς⁻¹) :=
    funext fun ς ↦ by rw [weibullPseudoTrue_apply, Real.rpow_def_of_pos hψ]
  have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log ψ_star * y⁻¹) (-(Real.log ψ_star)) 1 := by
    convert (hasDerivAt_inv one_ne_zero).const_mul (Real.log ψ_star) using 1; ring
  rw [hf]; convert hd1.exp using 1; simp [Real.exp_log hψ]

/-- Local `O(ε)` consistency of `weibullPseudoTrue (1 + ε) ψ_star` around `ε = 0`. -/
theorem isBigO_weibullPseudoTrue_sub {ψ_star : ℝ} (hψ : 0 < ψ_star) :
    (fun ε : ℝ ↦ weibullPseudoTrue (1 + ε) ψ_star - ψ_star) =O[𝓝 0] id := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ (1 : ℝ) + ε) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hd : HasDerivAt (fun ε : ℝ ↦ weibullPseudoTrue (1 + ε) ψ_star)
      (-ψ_star * Real.log ψ_star) 0 := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_weibullPseudoTrue_one hψ).comp_of_eq 0 h1 (by ring)
  have hbo : (fun ε : ℝ ↦ weibullPseudoTrue (1 + ε) ψ_star - ψ_star) =O[𝓝 0] fun ε ↦ ε - 0 := by
    simpa only [show weibullPseudoTrue (1 + 0) ψ_star = ψ_star by simp [weibullPseudoTrue_apply]]
      using hd.isBigO_sub
  exact hbo.congr' EventuallyEq.rfl (Eventually.of_forall fun ε ↦ by dsimp only [id]; ring)

/-- Partial-fractions closed form of the score integral at `ς = 1` for `ψ₀ ≠ ψ_star`. -/
theorem weibullScore_integral_one_eq {ψ_star ψ₀ : ℝ} (hψ : 0 < ψ_star) (hψ₀ : 0 < ψ₀)
    (hne : ψ₀ ≠ ψ_star) :
    2 * ψ_star * ∫ z in Ioi 0, z / ((1 + ψ_star * z) ^ 2 * (1 + ψ₀ * z)) =
      2 * (ψ_star * Real.log (ψ_star / ψ₀) + ψ₀ - ψ_star) / (ψ_star - ψ₀) ^ 2 := by
  have hsub : ψ_star - ψ₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  let G : ℝ → ℝ := fun z ↦
    Real.log ((1 + ψ_star * z) / (1 + ψ₀ * z)) / (ψ_star - ψ₀) ^ 2 -
      z / ((ψ_star - ψ₀) * (1 + ψ_star * z))
  let g : ℝ → ℝ := fun z ↦ z / ((1 + ψ_star * z) ^ 2 * (1 + ψ₀ * z))
  have hderiv : ∀ z ∈ Ici (0 : ℝ), HasDerivAt G (g z) z := fun z (hz : 0 ≤ z) ↦ by
    have hd1 : 1 + ψ_star * z ≠ 0 := ne_of_gt (by positivity)
    have hd2 : 1 + ψ₀ * z ≠ 0 := ne_of_gt (by positivity)
    have hl1 : HasDerivAt (fun w : ℝ ↦ 1 + ψ_star * w) ψ_star z := by
      simpa using ((hasDerivAt_id z).const_mul ψ_star).const_add 1
    have hl2 : HasDerivAt (fun w : ℝ ↦ 1 + ψ₀ * w) ψ₀ z := by
      simpa using ((hasDerivAt_id z).const_mul ψ₀).const_add 1
    refine ((((hl1.fun_div hl2 hd2).log (by positivity)).div_const ((ψ_star - ψ₀) ^ 2)).fun_sub
      ((hasDerivAt_id z).fun_div (hl1.const_mul (ψ_star - ψ₀))
        (mul_ne_zero hsub hd1))).congr_deriv ?_
    dsimp only [g, id]; field_simp [hsub, hd1, hd2]; ring
  have htend : Tendsto G atTop
      (𝓝 ((ψ_star * Real.log (ψ_star / ψ₀) + ψ₀ - ψ_star) / (ψ_star * (ψ_star - ψ₀) ^ 2))) := by
    have hrew1 : (fun z : ℝ ↦ (1 + ψ_star * z) / (1 + ψ₀ * z)) =ᶠ[atTop]
        fun z ↦ (z⁻¹ + ψ_star) / (z⁻¹ + ψ₀) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; field_simp [hz.ne']
    have hrew2 : (fun z : ℝ ↦ z / ((ψ_star - ψ₀) * (1 + ψ_star * z))) =ᶠ[atTop]
        fun z ↦ 1 / ((ψ_star - ψ₀) * (z⁻¹ + ψ_star)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; field_simp [hz.ne', hsub]
    have ht1 : Tendsto (fun z : ℝ ↦ (1 + ψ_star * z) / (1 + ψ₀ * z)) atTop (𝓝 (ψ_star / ψ₀)) := by
      rw [tendsto_congr' hrew1]
      have hdiv := (tendsto_inv_atTop_zero.add_const ψ_star).div
        (tendsto_inv_atTop_zero.add_const ψ₀) (by linarith : (0 : ℝ) + ψ₀ ≠ 0)
      change Tendsto (fun z : ℝ ↦ (z⁻¹ + ψ_star) / (z⁻¹ + ψ₀)) atTop (𝓝 ((0 + ψ_star) / (0 + ψ₀)))
        at hdiv
      simpa only [zero_add] using hdiv
    have ht2 : Tendsto (fun z : ℝ ↦ z / ((ψ_star - ψ₀) * (1 + ψ_star * z))) atTop
        (𝓝 (1 / ((ψ_star - ψ₀) * ψ_star))) := by
      rw [tendsto_congr' hrew2]
      have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.add_const ψ_star))
        (by rw [zero_add]; exact mul_ne_zero hsub hψ.ne')
      change Tendsto (fun z : ℝ ↦ 1 / ((ψ_star - ψ₀) * (z⁻¹ + ψ_star))) atTop
        (𝓝 (1 / ((ψ_star - ψ₀) * (0 + ψ_star)))) at hdiv
      simpa only [zero_add] using hdiv
    have hlim_eq : Real.log (ψ_star / ψ₀) / (ψ_star - ψ₀) ^ 2 - 1 / ((ψ_star - ψ₀) * ψ_star) =
        (ψ_star * Real.log (ψ_star / ψ₀) + ψ₀ - ψ_star) / (ψ_star * (ψ_star - ψ₀) ^ 2) := by
      field_simp [hψ.ne', hsub]; ring
    exact hlim_eq ▸ (((Real.continuousAt_log (div_pos hψ hψ₀).ne').tendsto.comp ht1).div_const
      ((ψ_star - ψ₀) ^ 2)).sub ht2
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun z (hz : 0 < z) ↦ by dsimp only [g]; positivity) htend
  rw [show G 0 = 0 by simp [G], sub_zero] at hint
  rw [show ∫ z in Ioi 0, z / ((1 + ψ_star * z) ^ 2 * (1 + ψ₀ * z)) = ∫ z in Ioi 0, g z from rfl,
    hint]
  field_simp [hψ.ne', hsub]

/-- Equivalence between the first-order Weibull score approximation and `(x - 1)² =
2 (1 + ε) x (log x + x⁻¹ - 1)` under `x = ψ_star / ψ₀`. -/
theorem weibullFirstOrder_iff_eqSolveX {ψ_star ψ₀ ε : ℝ} (hψ : 0 < ψ_star) (hψ₀ : 0 < ψ₀)
    (hne : ψ₀ ≠ ψ_star) :
    let x := ψ_star / ψ₀
    (ψ_star / ψ₀ = 2 * ψ_star * (1 + ε) *
        ((ψ_star * Real.log (ψ_star / ψ₀) + ψ₀ - ψ_star) / (ψ_star - ψ₀) ^ 2)) ↔
      (x - 1) ^ 2 = 2 * (1 + ε) * x * (Real.log x + x⁻¹ - 1) := by
  intro x; have hsub : ψ_star - ψ₀ ≠ 0 := sub_ne_zero.mpr hne.symm; dsimp only [x]
  constructor <;> intro h <;> field_simp [hψ.ne', hψ₀.ne', hsub] at h ⊢ <;> linear_combination h

/-- Both sides of `(x - 1)² = 2 (1 + ε) x (log x + x⁻¹ - 1)` (`-1 < ε`) are strictly convex on
`(0, ∞)` with unique global minimum `0` at `x = 1`. -/
theorem strictConvexOn_eqSolveX {ε : ℝ} (hε : -1 < ε) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x ↦ (x - 1) ^ 2) ∧
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x ↦ 2 * (1 + ε) * x * (Real.log x + x⁻¹ - 1)) ∧
    (∀ x ∈ Ioi (0 : ℝ), 0 ≤ (x - 1) ^ 2 ∧ ((x - 1) ^ 2 = 0 ↔ x = 1)) ∧
    (∀ x ∈ Ioi (0 : ℝ),
      0 ≤ 2 * (1 + ε) * x * (Real.log x + x⁻¹ - 1) ∧
        (2 * (1 + ε) * x * (Real.log x + x⁻¹ - 1) = 0 ↔ x = 1)) := by
  have hc1 : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ (x - 1) ^ 2) := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) (by fun_prop) ?_
    rw [interior_Ioi]; intro x _ y _ hxy
    have hd : ∀ z : ℝ, deriv (fun w : ℝ ↦ (w - 1) ^ 2) z = 2 * (z - 1) := fun z ↦ by simp
    rw [hd x, hd y]; linarith
  let c := 2 * (1 + ε); have hc_pos : 0 < c := by dsimp only [c]; linarith
  let g : ℝ → ℝ := fun x ↦ c * (x * Real.log x + 1 - x)
  have hg_deriv : ∀ x > 0, HasDerivAt g (c * Real.log x) x := fun x hx ↦ by
    have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.log y + 1 - y) (1 * Real.log x + x * x⁻¹ - 1) x :=
      (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).add_const 1).sub (hasDerivAt_id x)
    convert h2.const_mul c using 1; field_simp [hx.ne']; ring
  have hc2 : StrictConvexOn ℝ (Ioi (0 : ℝ))
      (fun x ↦ 2 * (1 + ε) * x * (Real.log x + x⁻¹ - 1)) := by
    refine (StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt) (by
        rw [interior_Ioi]; intro x hx y hy hxy
        rw [(hg_deriv x hx).deriv, (hg_deriv y hy).deriv]
        exact mul_lt_mul_of_pos_left (Real.log_lt_log hx hxy) hc_pos)).congr
      fun x (hx : 0 < x) ↦ by dsimp only [g, c]; field_simp [hx.ne']
  refine ⟨hc1, hc2, fun x _ ↦ ⟨sq_nonneg _, ⟨fun h ↦ by nlinarith, fun h ↦ by simp [h]⟩⟩,
    fun x (hx : 0 < x) ↦ ?_⟩
  by_cases hx1 : x = 1
  · subst hx1; simp
  · have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx) (inv_ne_one.mpr hx1)
    rw [Real.log_inv] at hlt
    have hpos : 0 < 2 * (1 + ε) * x * (Real.log x + x⁻¹ - 1) :=
      mul_pos (mul_pos hc_pos hx) (by linarith)
    exact ⟨hpos.le, ⟨fun h ↦ (hpos.ne' h).elim, fun h ↦ (hx1 h).elim⟩⟩

/-! #### Finite-sample ratio log-likelihood (`eqBC2020`) and MLE consistency -/

/-- Finite-sample log-likelihood `m log ψ - 2 ∑ j, log (1 + ψ * z j)` of the proportional
exponential ratio model (`eqBC2020`) evaluated at pairwise ratios `z : Fin m → ℝ`. -/
noncomputable def ratioLogLik {m : ℕ} (z : Fin m → ℝ) (ψ : ℝ) : ℝ :=
  (m : ℝ) * Real.log ψ - 2 * ∑ j, Real.log (1 + ψ * z j)

/-- Unapplied definitional equation for `ratioLogLik`. -/
theorem ratioLogLik_def {m : ℕ} (z : Fin m → ℝ) :
    ratioLogLik z = fun ψ ↦ (m : ℝ) * Real.log ψ - 2 * ∑ j, Real.log (1 + ψ * z j) := by rfl

/-- Pointwise definitional equation for `ratioLogLik`. -/
@[simp]
theorem ratioLogLik_apply {m : ℕ} (z : Fin m → ℝ) (ψ : ℝ) :
    ratioLogLik z ψ = (m : ℝ) * Real.log ψ - 2 * ∑ j, Real.log (1 + ψ * z j) := by rfl

private theorem hasDerivAt_ratioLogLik {m : ℕ} {z : Fin m → ℝ} (hz : ∀ j, 0 < z j)
    {ψ : ℝ} (hψ : 0 < ψ) :
    HasDerivAt (ratioLogLik z)
      (ψ⁻¹ * ((m : ℝ) - 2 * ∑ j, (ψ * z j / (1 + ψ * z j)))) ψ := by
  have hlog : HasDerivAt (fun w : ℝ ↦ (m : ℝ) * Real.log w) ((m : ℝ) * ψ⁻¹) ψ :=
    (Real.hasDerivAt_log hψ.ne').const_mul (m : ℝ)
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun w : ℝ ↦ Real.log (1 + w * z j)) (z j / (1 + ψ * z j)) ψ := fun j _ ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ 1 + w * z j) (z j) ψ := by
      simpa using ((hasDerivAt_id ψ).mul_const (z j)).const_add 1
    exact hlin.log (ne_of_gt (by positivity [hz j]))
  have hsum : HasDerivAt (fun w : ℝ ↦ ∑ j : Fin m, Real.log (1 + w * z j))
      (∑ j : Fin m, z j / (1 + ψ * z j)) ψ := HasDerivAt.fun_sum hterm
  rw [ratioLogLik_def]
  refine (hlog.sub (hsum.const_mul 2)).congr_deriv ?_
  have hterm_eq : ∀ j : Fin m, ψ⁻¹ * (ψ * z j / (1 + ψ * z j)) = z j / (1 + ψ * z j) := fun j ↦ by
    field_simp [hψ.ne', ne_of_gt (by positivity [hz j] : 0 < 1 + ψ * z j)]
  rw [mul_sub, mul_comm ψ⁻¹ (m : ℝ), mul_left_comm ψ⁻¹ 2]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hterm_eq j]

private theorem strictMonoOn_ratioScoreSum {m : ℕ} (hm : 1 ≤ m) {z : Fin m → ℝ}
    (hz : ∀ j, 0 < z j) :
    StrictMonoOn (fun ψ : ℝ ↦ 2 * ∑ j : Fin m, (ψ * z j / (1 + ψ * z j))) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_)
    two_pos
  have hzj := hz j
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For any positive sample `z : Fin m → ℝ` (`m ≥ 1`), the `eqBC2020` ratio log-likelihood
`ratioLogLik z` admits a unique global maximizer `ψ_hat ∈ (0, ∞)`, characterized by the exact
score equation `2 ∑ j, (ψ_hat * z j / (1 + ψ_hat * z j)) = m`. -/
theorem existsUnique_ratioLogLik_max {m : ℕ} (hm : 1 ≤ m) {z : Fin m → ℝ} (hz : ∀ j, 0 < z j) :
    (∃! ψ_hat : ℝ, 0 < ψ_hat ∧ ∀ ψ > 0, ratioLogLik z ψ ≤ ratioLogLik z ψ_hat) ∧
    ∀ ψ_hat > 0,
      (∀ ψ > 0, ratioLogLik z ψ ≤ ratioLogLik z ψ_hat) ↔
        2 * ∑ j, (ψ_hat * z j / (1 + ψ_hat * z j)) = m := by
  let h : ℝ → ℝ := fun ψ ↦ 2 * ∑ j : Fin m, (ψ * z j / (1 + ψ * z j))
  have hmono : StrictMonoOn h (Ici 0) := strictMonoOn_ratioScoreSum hm hz
  have hcont_h : ContinuousOn h (Ici 0) := by
    refine continuousOn_const.mul ?_
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun w (hw : 0 ≤ w) ↦
        ne_of_gt (by positivity [hz a])).add ih
  have hcont_L : ContinuousOn (ratioLogLik z) (Ioi 0) :=
    fun w hw ↦ (hasDerivAt_ratioLogLik hz hw).continuousAt.continuousWithinAt
  have hiff : ∀ ψ_hat > 0, (∀ ψ > 0, ratioLogLik z ψ ≤ ratioLogLik z ψ_hat) ↔ h ψ_hat = m := by
    intro ψ_hat hψ_hat
    constructor
    · intro hmax
      have hloc : IsLocalMax (ratioLogLik z) ψ_hat := by
        filter_upwards [Ioi_mem_nhds hψ_hat] with ψ hψ using hmax ψ hψ
      have hd0 := hloc.hasDerivAt_eq_zero (hasDerivAt_ratioLogLik hz hψ_hat)
      have hsub0 : (m : ℝ) - h ψ_hat = 0 :=
        (mul_eq_zero.mp hd0).resolve_left (inv_ne_zero hψ_hat.ne')
      linarith
    · intro hroot ψ hψ
      rcases lt_trichotomy ψ ψ_hat with hlt | rfl | hgt
      · refine (strictMonoOn_of_deriv_pos (convex_Ioc 0 ψ_hat)
          (hcont_L.mono Ioc_subset_Ioi_self) ?_ ⟨hψ, hlt.le⟩ ⟨hψ_hat, le_rfl⟩ hlt).le
        rw [interior_Ioc]; intro x ⟨hx0, hx1⟩
        rw [(hasDerivAt_ratioLogLik hz hx0).deriv]
        have hlt_h : h x < h ψ_hat := hmono hx0.le hψ_hat.le hx1
        exact mul_pos (inv_pos.mpr hx0) (by linarith)
      · exact le_rfl
      · refine (strictAntiOn_of_deriv_neg (convex_Ici ψ_hat)
          (hcont_L.mono (Ici_subset_Ioi.mpr hψ_hat)) ?_ self_mem_Ici hgt.le hgt).le
        rw [interior_Ici]; intro x (hx1 : ψ_hat < x)
        have hx0 : 0 < x := hψ_hat.trans hx1
        rw [(hasDerivAt_ratioLogLik hz hx0).deriv]
        have hgt_h : h ψ_hat < h x := hmono hψ_hat.le hx0.le hx1
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hx0) (by linarith)
  have htend_h : Tendsto h atTop (𝓝 (2 * (m : ℝ))) := by
    have hterm_tend : ∀ j : Fin m, Tendsto (fun w : ℝ ↦ w * z j / (1 + w * z j)) atTop (𝓝 1) :=
      fun j ↦ by
        have hrew : (fun w : ℝ ↦ w * z j / (1 + w * z j)) =ᶠ[atTop]
            fun w : ℝ ↦ 1 - (1 + w * z j)⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
          have hd : 1 + w * z j ≠ 0 := ne_of_gt (by positivity [hz j])
          field_simp [hd]; ring
        rw [tendsto_congr' hrew]
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (tendsto_const_nhds.add_atTop (Tendsto.atTop_mul_const (hz j) tendsto_id)))
    have hsum_tend : Tendsto (fun w : ℝ ↦ ∑ j : Fin m, w * z j / (1 + w * z j)) atTop
        (𝓝 (m : ℝ)) := by
      suffices ∀ s : Finset (Fin m),
          Tendsto (fun w : ℝ ↦ ∑ j ∈ s, w * z j / (1 + w * z j)) atTop (𝓝 (s.card : ℝ)) by
        simpa using this Finset.univ
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
          Nat.cast_one]
        simpa [add_comm] using (hterm_tend a).add ih
    exact hsum_tend.const_mul 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  obtain ⟨B, hB_gt, hB_pos⟩ :=
    ((htend_h.eventually (lt_mem_nhds (by linarith : (m : ℝ) < 2 * (m : ℝ)))).and
      (eventually_gt_atTop (0 : ℝ))).exists
  have hmem_Icc : (m : ℝ) ∈ Icc (h 0) (h B) := ⟨by simp [h, hm_pos.le], hB_gt.le⟩
  obtain ⟨ψ_star, hψ_Icc, hψ_eq⟩ :=
    intermediate_value_Icc hB_pos.le (hcont_h.mono fun _ hx ↦ hx.1) hmem_Icc
  have hψ_pos : 0 < ψ_star := lt_of_le_of_ne hψ_Icc.1 fun h0 ↦ by
    rw [← h0] at hψ_eq; simp [h] at hψ_eq; linarith
  refine ⟨⟨ψ_star, ⟨hψ_pos, (hiff ψ_star hψ_pos).mpr hψ_eq⟩, fun ψ' ⟨hψ'_pos, hψ'_max⟩ ↦ ?_⟩,
    hiff⟩
  exact hmono.injOn hψ'_pos.le hψ_pos.le (((hiff ψ' hψ'_pos).mp hψ'_max).trans hψ_eq.symm)

private theorem integral_propExpRatioCDF_weibull {ς γ ψ_star ψ : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ : 0 < ψ_star) (hψ₀ : 0 < ψ) :
    ∫ y, propExpRatioCDF ψ (ratioStat y) ∂weibullPairMeasure ς γ ψ_star =
      ψ * ψ_star * ς * ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z)) := by
  have _ := isProbabilityMeasure_weibullPairMeasure hς hγ hψ
  have hm_rat : Measurable ratioStat := ratioStat_def ▸ measurable_fst.div measurable_snd
  have hm_cdf : Measurable (propExpRatioCDF ψ) :=
    propExpRatioCDF_def ψ ▸ Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (by fun_prop) measurable_const
  rw [← integral_map hm_rat.aemeasurable hm_cdf.aestronglyMeasurable,
    map_ratioStat_weibull_eq_withDensity hς hγ hψ,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_weibullRatioPDF ς ψ_star).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun z hz ↦ by
      simp [propExpRatioCDF_apply, show ¬ 0 < z from hz]]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  rw [ENNReal.toReal_ofReal (weibullRatioPDF_nonneg hς hψ z), smul_eq_mul,
    weibullRatioPDF_apply, propExpRatioCDF_apply, ite_eq_left hz, ite_eq_left hz]
  have hd1 : (1 + ψ_star * z ^ ς) ^ 2 ≠ 0 := ne_of_gt (by positivity [Real.rpow_pos_of_pos hz ς])
  have hd2 : 1 + ψ * z ≠ 0 := ne_of_gt (by positivity)
  rw [show ψ_star * ς * z ^ (ς - 1) / (1 + ψ_star * z ^ ς) ^ 2 * (ψ * z / (1 + ψ * z)) =
      ψ * ψ_star * ς * (z ^ (ς - 1) * z / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ * z))) by
      field_simp [hd1, hd2], rpow_sub_one_mul hz]

private theorem tendsto_average_chebyshev_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ δ : ℝ} (hδ : 0 < δ)
    (hIndep : iIndepFun X P) (hmeas : ∀ j, AEMeasurable (X j) P)
    (hbdd : ∀ j ω, X j ω ∈ Icc (0 : ℝ) 1) (hmean : ∀ j, ∫ ω, X j ω ∂P = μ) :
    Tendsto (fun m : ℕ ↦ P {ω | δ ≤ |(m : ℝ)⁻¹ * (∑ j : Fin m, X j ω) - μ|}) atTop (𝓝 0) := by
  have hmem : ∀ j, MemLp (X j) 2 P := fun j ↦ MemLp.of_bound (hmeas j).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbdd j ω).1]; exact (hbdd j ω).2)
  have hμ_Icc : μ ∈ Icc (0 : ℝ) 1 := by
    rw [← hmean 0]
    refine ⟨integral_nonneg fun ω ↦ (hbdd 0 ω).1, ?_⟩
    calc ∫ ω, X 0 ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono ((hmem 0).integrable one_le_two) (integrable_const 1)
            fun ω ↦ (hbdd 0 ω).2
      _ = 1 := by simp
  have hvar_le : ∀ j, variance (X j) P ≤ 1 := fun j ↦ by
    rw [variance_eq_integral (hmeas j), hmean j]
    calc ∫ ω, (X j ω - μ) ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P := by
          refine integral_mono (((hmem j).sub (memLp_const μ)).integrable_sq) (integrable_const 1)
            fun ω ↦ ?_
          have h1 : |X j ω - μ| ≤ 1 := abs_le.mpr ⟨by linarith [(hbdd j ω).1, hμ_Icc.2],
            by linarith [(hbdd j ω).2, hμ_Icc.1]⟩
          nlinarith [sq_abs (X j ω - μ), abs_nonneg (X j ω - μ)]
      _ = 1 := by simp
  have hupper : ∀ m : ℕ, 1 ≤ m → P {ω | δ ≤ |(m : ℝ)⁻¹ * (∑ j : Fin m, X j ω) - μ|} ≤
      ENNReal.ofReal (1 / ((m : ℝ) * δ ^ 2)) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let S : Ω → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, X j ω
    have hsum_meas : AEMeasurable (∑ j : Fin m, X j.1) P :=
      Finset.aemeasurable_sum (Finset.univ : Finset (Fin m)) fun j _ ↦ hmeas j.1
    have hS_meas : AEMeasurable S P := by
      have hrew : S = fun ω ↦ (m : ℝ)⁻¹ * (∑ j : Fin m, X j.1) ω := by
        ext ω; simp [S, Finset.sum_apply]
      rw [hrew]; exact hsum_meas.const_mul (m : ℝ)⁻¹
    have hS_mem : MemLp S 2 P := MemLp.of_bound hS_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ S ω := mul_nonneg (inv_nonneg.mpr hm_pos.le)
          (Finset.sum_nonneg fun j _ ↦ (hbdd j.1 ω).1)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc (m : ℝ)⁻¹ * ∑ j : Fin m, X j ω
            ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hbdd j.1 ω).2)
                (inv_nonneg.mpr hm_pos.le)
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                inv_mul_cancel₀ hm_pos.ne'])
    have hsum_mean : ∫ ω, (∑ j : Fin m, X j ω) ∂P = (m : ℝ) * μ := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hmem j.1).integrable one_le_two]
      simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS_mean : ∫ ω, S ω ∂P = μ := by
      dsimp only [S]; rw [integral_const_mul, hsum_mean]; field_simp [hm_pos.ne']
    have hS_var_eq : variance S P = ((m : ℝ)⁻¹) ^ 2 * variance (∑ j : Fin m, X j.1) P := by
      rw [variance_eq_integral hS_meas, variance_eq_integral hsum_meas,
        hS_mean, show (∫ ω, (∑ j : Fin m, X j.1) ω ∂P) = (m : ℝ) * μ by
          simpa [Finset.sum_apply] using hsum_mean, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [S, Finset.sum_apply]
      have hfac : (m : ℝ)⁻¹ * (∑ j : Fin m, X j.1 ω) - μ =
          (m : ℝ)⁻¹ * ((∑ j : Fin m, X j.1 ω) - (m : ℝ) * μ) := by field_simp [hm_pos.ne']
      rw [hfac, mul_pow]
    have hS_var : variance S P ≤ (m : ℝ)⁻¹ := by
      rw [hS_var_eq,
        IndepFun.variance_sum (fun j _ ↦ hmem j.1)
          (fun i _ j _ hij ↦ hIndep.indepFun (Fin.val_ne_of_ne hij))]
      calc ((m : ℝ)⁻¹) ^ 2 * ∑ j : Fin m, variance (X j.1) P
          ≤ ((m : ℝ)⁻¹) ^ 2 * ∑ _j : Fin m, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hvar_le j.1) (sq_nonneg _)
        _ = (m : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            field_simp [hm_pos.ne']
    have hcheb := meas_ge_le_variance_div_sq hS_mem hδ
    rw [hS_mean] at hcheb
    refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
    calc variance S P / δ ^ 2 ≤ (m : ℝ)⁻¹ / δ ^ 2 := div_le_div_of_nonneg_right hS_var (sq_nonneg _)
      _ = 1 / ((m : ℝ) * δ ^ 2) := by field_simp [hm_pos.ne', hδ.ne']
  have htend_rhs : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) * δ ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) * δ ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Tendsto.atTop_mul_const (sq_pos_of_pos hδ) tendsto_natCast_atTop_atTop)
    simpa only [one_div] using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨1, hupper⟩)

/-- Consistency of the finite-sample proportional exponential ratio MLE (`eqBC2020`) under
independent matched pairs with `weibullPairMeasure ς (γ j) ψ_star` laws and arbitrary positive
pair-specific nuisance rates `γ j > 0`: `ψ_hat m →_P weibullPseudoTrue ς ψ_star = (ψ*) ^ (ς⁻¹)`.
-/
theorem tendstoInMeasure_ratioMLE_weibull {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ς ψ_star : ℝ} (hς : 0 < ς) (hψ : 0 < ψ_star)
    {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) {Y : ℕ → Ω → ℝ × ℝ}
    (hIndep : iIndepFun Y P)
    (hY : ∀ j, HasLaw (Y j) (weibullPairMeasure ς (γ j) ψ_star) P)
    {ψ_hat : ℕ → Ω → ℝ}
    (hmax : ∀ m ≥ 1, ∀ᵐ ω ∂P, 0 < ψ_hat m ω ∧
      ∀ ψ > 0, ratioLogLik (fun j : Fin m ↦ ratioStat (Y j ω)) ψ ≤
        ratioLogLik (fun j : Fin m ↦ ratioStat (Y j ω)) (ψ_hat m ω)) :
    TendstoInMeasure P ψ_hat atTop (fun _ ↦ weibullPseudoTrue ς ψ_star) := by
  let ψ₀ := weibullPseudoTrue ς ψ_star
  have hψ₀ : 0 < ψ₀ := Real.rpow_pos_of_pos hψ _
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let δ := min ε (ψ₀ / 2)
  have hδ_pos : 0 < δ := lt_min hε (half_pos hψ₀)
  have hδ_le : δ ≤ ε := min_le_left _ _
  let ψ_hi := ψ₀ + δ
  let ψ_lo := ψ₀ - δ
  have hψ_hi : 0 < ψ_hi := by dsimp only [ψ_hi]; linarith
  have hψ_lo : 0 < ψ_lo := by
    have : δ ≤ ψ₀ / 2 := min_le_right _ _
    dsimp only [ψ_lo]; linarith
  let μ_hi := ψ_hi * ψ_star * ς *
    ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ_hi * z))
  let μ_lo := ψ_lo * ψ_star * ς *
    ∫ z in Ioi 0, z ^ ς / ((1 + ψ_star * z ^ ς) ^ 2 * (1 + ψ_lo * z))
  have hμ_hi_gt : 1 / 2 < μ_hi := by
    have h := (weibullScore_mul_sub_one_pos_iff hς hψ hψ_hi).1.mpr (by dsimp only [ψ_hi]; linarith)
    dsimp only [μ_hi]; linarith
  have hμ_lo_lt : μ_lo < 1 / 2 := by
    have h := (weibullScore_mul_sub_one_pos_iff hς hψ hψ_lo).2.mpr (by dsimp only [ψ_lo]; linarith)
    dsimp only [μ_lo]; linarith
  have hm_rat : Measurable ratioStat := ratioStat_def ▸ measurable_fst.div measurable_snd
  have hm_cdf : ∀ w, Measurable (fun y : ℝ × ℝ ↦ propExpRatioCDF w (ratioStat y)) := fun w ↦
    (propExpRatioCDF_def w ▸ Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (by fun_prop) measurable_const).comp hm_rat
  have hbdd_cdf : ∀ {w : ℝ}, 0 < w → ∀ y, propExpRatioCDF w (ratioStat y) ∈ Icc (0 : ℝ) 1 :=
    fun {w} hw y ↦ by
      rw [propExpRatioCDF_apply]; split_ifs with hz
      · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have hmean_hi : ∀ j, ∫ ω, propExpRatioCDF ψ_hi (ratioStat (Y j ω)) ∂P = μ_hi := fun j ↦ by
    change ∫ ω, ((fun y ↦ propExpRatioCDF ψ_hi (ratioStat y)) ∘ Y j) ω ∂P = μ_hi
    rw [(hY j).integral_comp (hm_cdf ψ_hi).aestronglyMeasurable]
    exact integral_propExpRatioCDF_weibull hς (hγ j) hψ hψ_hi
  have hmean_lo : ∀ j, ∫ ω, propExpRatioCDF ψ_lo (ratioStat (Y j ω)) ∂P = μ_lo := fun j ↦ by
    change ∫ ω, ((fun y ↦ propExpRatioCDF ψ_lo (ratioStat y)) ∘ Y j) ω ∂P = μ_lo
    rw [(hY j).integral_comp (hm_cdf ψ_lo).aestronglyMeasurable]
    exact integral_propExpRatioCDF_weibull hς (hγ j) hψ hψ_lo
  have ht_hi := tendsto_average_chebyshev_bound (sub_pos.mpr hμ_hi_gt)
    (hIndep.comp (fun _ ↦ fun y ↦ propExpRatioCDF ψ_hi (ratioStat y)) (fun _ ↦ hm_cdf ψ_hi))
    (fun j ↦ (hm_cdf ψ_hi).comp_aemeasurable (hY j).aemeasurable)
    (fun j ω ↦ hbdd_cdf hψ_hi (Y j ω)) hmean_hi
  have ht_lo := tendsto_average_chebyshev_bound (sub_pos.mpr hμ_lo_lt)
    (hIndep.comp (fun _ ↦ fun y ↦ propExpRatioCDF ψ_lo (ratioStat y)) (fun _ ↦ hm_cdf ψ_lo))
    (fun j ↦ (hm_cdf ψ_lo).comp_aemeasurable (hY j).aemeasurable)
    (fun j ω ↦ hbdd_cdf hψ_lo (Y j ω)) hmean_lo
  have hpos_ae : ∀ j, ∀ᵐ ω ∂P, 0 < ratioStat (Y j ω) := fun j ↦ by
    have h := ae_map_iff (p := fun y : ℝ × ℝ ↦ y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (hY j).aemeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    rw [(hY j).map_eq] at h
    filter_upwards [h.mp (ae_pos_weibullPairMeasure ς (γ j) ψ_star hς (hγ j) hψ)] with ω ⟨h1, h2⟩
    rw [ratioStat_apply]; exact div_pos h1 h2
  have hle_ev : ∀ m ≥ 1,
      P {ω | ε ≤ ‖ψ_hat m ω - ψ₀‖} ≤
        P {ω | μ_hi - 1 / 2 ≤ |(m : ℝ)⁻¹ * (∑ j : Fin m, propExpRatioCDF ψ_hi (ratioStat (Y j ω))) -
            μ_hi|} +
        P {ω | 1 / 2 - μ_lo ≤ |(m : ℝ)⁻¹ * (∑ j : Fin m, propExpRatioCDF ψ_lo (ratioStat (Y j ω))) -
            μ_lo|} := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hae_m : ∀ᵐ ω ∂P, (∀ j : Fin m, 0 < ratioStat (Y j ω)) ∧ 0 < ψ_hat m ω ∧
        ∀ ψ > 0, ratioLogLik (fun j : Fin m ↦ ratioStat (Y j ω)) ψ ≤
          ratioLogLik (fun j : Fin m ↦ ratioStat (Y j ω)) (ψ_hat m ω) := by
      have hall : ∀ᵐ ω ∂P, ∀ j : Fin m, 0 < ratioStat (Y j ω) :=
        ae_all_iff.mpr fun j ↦ hpos_ae j.1
      filter_upwards [hall, hmax m hm] with ω h1 h2 using ⟨h1, h2⟩
    have hsub_ae : ({ω | ε ≤ ‖ψ_hat m ω - ψ₀‖} : Set Ω) ≤ᵐ[P]
        ({ω | μ_hi - 1 / 2 ≤ |(m : ℝ)⁻¹ * (∑ j : Fin m, propExpRatioCDF ψ_hi (ratioStat (Y j ω))) -
            μ_hi|} ∪
         {ω | 1 / 2 - μ_lo ≤ |(m : ℝ)⁻¹ * (∑ j : Fin m, propExpRatioCDF ψ_lo (ratioStat (Y j ω))) -
            μ_lo|}) := by
      filter_upwards [hae_m] with ω ⟨hz, hpos_hat, hmax_hat⟩
      intro hε_le
      rw [Real.norm_eq_abs] at hε_le
      have hδ_le' : δ ≤ |ψ_hat m ω - ψ₀| := hδ_le.trans hε_le
      have hroot : 2 * ∑ j : Fin m, (ψ_hat m ω * ratioStat (Y j ω) /
          (1 + ψ_hat m ω * ratioStat (Y j ω))) = m :=
        ((existsUnique_ratioLogLik_max hm hz).2 (ψ_hat m ω) hpos_hat).mp hmax_hat
      have hmono := strictMonoOn_ratioScoreSum hm hz
      rcases le_or_gt ψ_hi (ψ_hat m ω) with hge | hlt
      · left; rw [mem_ofPred_eq]
        have hsum_le : 2 * ∑ j : Fin m, (ψ_hi * ratioStat (Y j ω) /
            (1 + ψ_hi * ratioStat (Y j ω))) ≤ m :=
          (hmono.monotoneOn hψ_hi.le hpos_hat.le hge).trans_eq hroot
        have havg_le : (m : ℝ)⁻¹ * ∑ j : Fin m, propExpRatioCDF ψ_hi (ratioStat (Y j ω)) ≤
          1 / 2 := by
          have hrew : ∑ j : Fin m, propExpRatioCDF ψ_hi (ratioStat (Y j ω)) =
              ∑ j : Fin m, (ψ_hi * ratioStat (Y j ω) / (1 + ψ_hi * ratioStat (Y j ω))) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [propExpRatioCDF_apply, ite_eq_left (hz j)]
          rw [hrew, inv_mul_le_iff₀ hm_pos]; linarith
        have hge_diff : μ_hi - 1 / 2 ≤
            μ_hi - (m : ℝ)⁻¹ * ∑ j : Fin m, propExpRatioCDF ψ_hi (ratioStat (Y j ω)) := by linarith
        exact hge_diff.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
      · right; rw [mem_ofPred_eq]
        have hle_lo : ψ_hat m ω ≤ ψ_lo := by
          have hcase := le_abs.mp hδ_le'
          rcases hcase with h1 | h2
          · exfalso; dsimp only [ψ_hi] at hlt; linarith
          · dsimp only [ψ_lo]; linarith
        have hsum_ge : (m : ℝ) ≤ 2 * ∑ j : Fin m, (ψ_lo * ratioStat (Y j ω) /
            (1 + ψ_lo * ratioStat (Y j ω))) :=
          hroot.symm.trans_le (hmono.monotoneOn hpos_hat.le hψ_lo.le hle_lo)
        have havg_ge : 1 / 2 ≤
          (m : ℝ)⁻¹ * ∑ j : Fin m, propExpRatioCDF ψ_lo (ratioStat (Y j ω)) := by
          have hrew : ∑ j : Fin m, propExpRatioCDF ψ_lo (ratioStat (Y j ω)) =
              ∑ j : Fin m, (ψ_lo * ratioStat (Y j ω) / (1 + ψ_lo * ratioStat (Y j ω))) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [propExpRatioCDF_apply, ite_eq_left (hz j)]
          rw [hrew, le_inv_mul_iff₀ hm_pos]; linarith
        have hge_diff : 1 / 2 - μ_lo ≤
            (m : ℝ)⁻¹ * ∑ j : Fin m, propExpRatioCDF ψ_lo (ratioStat (Y j ω)) - μ_lo := by linarith
        exact hge_diff.trans (le_abs_self _)
    exact (measure_mono_ae hsub_ae).trans (measure_union_le _ _)
  have ht_sum : Tendsto (fun m : ℕ ↦
      P {ω | μ_hi - 1 / 2 ≤ |(m : ℝ)⁻¹ * (∑ j : Fin m, propExpRatioCDF ψ_hi (ratioStat (Y j ω))) -
          μ_hi|} +
      P {ω | 1 / 2 - μ_lo ≤ |(m : ℝ)⁻¹ * (∑ j : Fin m, propExpRatioCDF ψ_lo (ratioStat (Y j ω))) -
          μ_lo|}) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero] using ht_hi.add ht_lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_sum
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨1, hle_ev⟩)

end Papers.arxiv_2603_27718
