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

public import Papers.arxiv_2605_01586.Defs
public import Papers.arxiv_2605_01586.Basic
public import Papers.arxiv_2605_01586.GammaAndSmallA

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rejection Generators for the Pearson IV Distribution (`§3`, `§5`, `§6`)

Formalizes Algorithms 1–3 of Devroye & Hill (`arXiv:2605.01586`) under standard Lean axioms:
Student-$t$ rejection (§3), Devroye's log-concave and `γ⁻` generators (§5), and skewed-Cauchy
exponential rejection (§6). Algorithm 4 lives in `GaussianRejection.lean`, and Section 10 coverage
lives in `Coverage.lean`.
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal Topology NNReal

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set

section PrivateHelpers

private lemma map_tan_arctanPearsonIVMeasure {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    (arctanPearsonIVMeasure a s).map Real.tan = pearsonIVLaw a s := by
  have htan : Measurable Real.tan := (show Real.tan = fun x ↦ sin x / cos x from funext
    tan_eq_sin_div_cos) ▸ continuous_sin.measurable.div continuous_cos.measurable
  rw [← map_arctan_pearsonIVLaw ha s, Measure.map_map htan continuous_arctan.measurable,
    show Real.tan ∘ Real.arctan = id from funext tan_arctan, Measure.map_id]
private lemma arctanMeasure_eq_withDensity (a s : ℝ) : arctanPearsonIVMeasure a s =
    volume.withDensity (fun y ↦ ENNReal.ofReal (arctanPearsonIVPDFReal a s y)) :=
  (pearsonIVArctanMeasure_def a s).trans
    (congrArg volume.withDensity (funext (pearsonIVArctanPDF_apply a s)))
private lemma rejection_of_withDensity {p q D : ℝ → ℝ} {M c : ℝ}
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
private lemma rejection_to_arctan {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {ν : Measure ℝ}
    [IsFiniteMeasure ν] {p D : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_meas : Measurable p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (hD_meas : Measurable D)
    (hD_nn : ∀ x, 0 ≤ D x) (hD_le : ∀ x, D x ≤ 1) {c : ℝ} (hc_pos : 0 < c)
    (hprod : ∀ᵐ x ∂volume, p x * D x = c * arctanPearsonIVPDFReal a s x) :
    IsRejectionEnvelope Set.univ D 1 ∧ rejectionAcceptedLaw ν D 1 = arctanPearsonIVMeasure a s ∧
      (rejectionAcceptedLaw ν D 1).map Real.tan = pearsonIVLaw a s ∧
      rejectionAcceptProb ν D 1 = c := by
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := hν ▸ ‹_›
  have hres := rejection_of_withDensity (D := D) hp_nn hp_meas (pearsonIVArctanPDFReal_nonneg a s)
    (measurable_pearsonIVArctanPDFReal a s) (integrable_pearsonIVArctanPDFReal a s)
    (integral_pearsonIVArctanPDFReal ha s) hD_meas hD_nn one_pos hD_le hc_pos hprod
  rw [← hν, ← arctanMeasure_eq_withDensity a s, div_one] at hres
  exact ⟨⟨one_pos, fun y _ ↦ (abs_of_nonneg (hD_nn y)).symm ▸ hD_le y⟩,
    hres.1, hres.1 ▸ map_tan_arctanPearsonIVMeasure ha s, hres.2⟩
private lemma one_sub_boyd_corr_pos {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    0 < 1 - 3 / (2 * Real.pi ^ 2 * √(a ^ 2 + (s / 2) ^ 2)) := by
  have := one_le_sqrt.mpr (by nlinarith [sq_nonneg (s / 2)] : 1 ≤ a ^ 2 + (s / 2) ^ 2)
  linarith [(div_lt_one (by positivity)).mpr
    (by nlinarith [pi_gt_three] : 3 < 2 * π ^ 2 * √(a ^ 2 + (s / 2) ^ 2))]
private lemma gammaPlus_div_gammaMinus_eq {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    4 * pearsonIVGammaPlus a s / pearsonIVGammaMinus a s =
      4 * ((1 + 3 / (2 * Real.pi ^ 2 * √(a ^ 2 + (s / 2) ^ 2))) /
          (1 - 3 / (2 * Real.pi ^ 2 * √(a ^ 2 + (s / 2) ^ 2)))) ^ 2 *
        √((a + 177 / 1000) * (a + 677 / 1000) / ((a + 1 / 6) * (a + 2 / 3))) := by
  have hstep : ∀ P U₁ U₂ S₁ S₂ T₁ T₂ : ℝ, P ≠ 0 → U₂ ≠ 0 → S₁ ≠ 0 → S₂ ≠ 0 → T₁ ≠ 0 → T₂ ≠ 0 →
      4 * (P * (U₁ ^ 2 / (S₁ * S₂))) / (P * (U₂ ^ 2 / (T₁ * T₂))) =
        4 * (U₁ / U₂) ^ 2 * (T₁ * T₂ / (S₁ * S₂)) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by field_simp
  rw [pearsonIVGammaPlus_def, pearsonIVGammaMinus_def, hstep _ _ _ _ _ _ _
    (pearsonIVGammaStar_pos ha s).ne' (one_sub_boyd_corr_pos ha s).ne'
    (sqrt_pos.mpr (by positivity)).ne' (sqrt_pos.mpr (by positivity)).ne'
    (sqrt_pos.mpr (by positivity)).ne' (sqrt_pos.mpr (by positivity)).ne',
    ← sqrt_mul (by positivity), ← sqrt_mul (by positivity), ← sqrt_div (by positivity)]
  congr 2; field_simp [show a ≠ 0 by linarith, show a + 1 / 2 ≠ 0 by linarith]; ring

end PrivateHelpers

/-! ### 1. Rejection from Student-t Distribution (§3 Algorithm 1, `main.tex:316-360`) -/

section Section3

/-- Envelope inequalities for `f(x)` against `(1 + x ^ 2) ^ (-a)` when `1 / 2 < a` and `0 ≤ s`
(`main.tex:323, 353`). -/
theorem alg1_envelope_bound {a : ℝ} (ha : 1 / 2 < a) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    Real.exp (-s * Real.pi / 2) * pearsonIVGamma a s / (1 + x ^ 2) ^ a ≤ pearsonIVDensity a s x ∧
      pearsonIVDensity a s x ≤
        Real.exp (s * Real.pi / 2) * pearsonIVGamma a s / (1 + x ^ 2) ^ a := by
  rw [pearsonIVDensity_of_gt ha]; have hc := pearsonIVConst_nonneg a s
  have h1 : exp (-s * π / 2) ≤ exp (s * arctan x) :=
    exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (neg_pi_div_two_lt_arctan x).le hs])
  have h2 : exp (s * arctan x) ≤ exp (s * π / 2) :=
    exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two x).le hs])
  exact ⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc)
      (by positivity)).trans_eq' (by rw [mul_comm (exp (-s * π / 2))]),
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc)
      (by positivity)).trans_eq (by rw [mul_comm (exp (s * π / 2))])⟩

/-- Equivalence between uniform acceptance `U * exp(s * π / 2) ≤ exp(s * arctan x)` and
exponential acceptance `s * (π / 2 - arctan x) ≤ -log U` for `0 < U` (`main.tex:329-334, 344`).
-/
theorem alg1_acceptance_equiv {s U : ℝ} (hU : 0 < U) (x : ℝ) :
    U * Real.exp (s * Real.pi / 2) ≤ Real.exp (s * Real.arctan x) ↔
      s * (Real.pi / 2 - Real.arctan x) ≤ -Real.log U := by
  rw [← log_le_log_iff (mul_pos hU (exp_pos _)) (exp_pos _), log_mul hU.ne' (exp_pos _).ne',
    log_exp, log_exp]; constructor <;> intro h <;> linarith

/-- Exactness and acceptance probability of Algorithm 1 (`Pearson1`) using proposal
`P_{a, 0} =Law T_{2a-1} / √(2a-1)`, weight `exp(s * arctan x)`, and envelope `exp(s * π / 2)`
(`main.tex:325-348`). -/
theorem alg1_exact {a : ℝ} (ha : 1 / 2 < a) {s : ℝ} (hs : 0 ≤ s) :
    let D := fun x : ℝ ↦ Real.exp (s * Real.arctan x)
    let M := Real.exp (s * Real.pi / 2)
    rejectionAcceptedLaw (pearsonIVLaw a 0) D M = pearsonIVLaw a s ∧
      rejectionAcceptedLaw ((TauCeti.Probability.studentTMeasure (2 * a - 1)).map
          fun x ↦ x / √(2 * a - 1)) D M = pearsonIVLaw a s ∧
      rejectionAcceptProb (pearsonIVLaw a 0) D M =
        pearsonIVConst a 0 / pearsonIVConst a s * Real.exp (-s * Real.pi / 2) := by
  intro D M; have hwd : ∀ t : ℝ, pearsonIVLaw a t = volume.withDensity fun x ↦
      ENNReal.ofReal (pearsonIVPDFReal a t x) := fun t ↦ by
    change pearsonIVMeasure a t = _
    rw [pearsonIVMeasure_def]; congr 1; funext x; exact pearsonIVPDF_apply a t x
  have hprod : ∀ᵐ x ∂volume, pearsonIVPDFReal a 0 x * D x =
      (pearsonIVConst a 0 / pearsonIVConst a s) * pearsonIVPDFReal a s x := ae_of_all _ fun x ↦ by
    dsimp only [D]; rw [pearsonIVPDFReal_of_gt ha 0 x, pearsonIVPDFReal_of_gt ha s x,
      zero_mul, exp_zero, mul_one]
    have hne : pearsonIVConst a s ≠ 0 := (pearsonIVConst_pos ha s).ne'
    field_simp [hne]
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (pearsonIVPDFReal a 0 x)) :=
    (hwd 0) ▸ inferInstance
  have hEnv : ∀ x : ℝ, D x ≤ M := fun x ↦
    exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two x).le hs])
  have hres := rejection_of_withDensity (D := D) (M := M) (pearsonIVPDFReal_nonneg a 0)
    (measurable_pearsonIVPDFReal a 0) (pearsonIVPDFReal_nonneg a s)
    (measurable_pearsonIVPDFReal a s) (integrable_pearsonIVPDFReal a s)
    (integral_pearsonIVPDFReal ha s) (by fun_prop) (fun _ ↦ (exp_pos _).le) (exp_pos _) hEnv
    (div_pos (pearsonIVConst_pos ha 0) (pearsonIVConst_pos ha s)) hprod
  rw [← hwd 0, ← hwd s] at hres
  exact ⟨hres.1, by rw [studentT_rescaled_eq_pearsonIVLaw ha, hres.1],
    by rw [hres.2, div_eq_mul_inv, show -s * π / 2 = -(s * π / 2) by ring, exp_neg]⟩

/-- Exact expected number of iterations for Algorithm 1 (`main.tex:355`). -/
theorem alg1_expected_iter_eq {a : ℝ} (ha : 1 / 2 < a) {s : ℝ} (hs : 0 ≤ s) :
    (rejectionAcceptProb (pearsonIVLaw a 0) (fun x ↦ Real.exp (s * Real.arctan x))
        (Real.exp (s * Real.pi / 2)))⁻¹ =
      Real.exp (s * Real.pi / 2) * (pearsonIVConst a s / pearsonIVConst a 0) := by
  rw [(alg1_exact ha hs).2.2, mul_inv, inv_div,
    show -s * π / 2 = -(s * π / 2) by ring, exp_neg, inv_inv, mul_comm]

/-- Upper bound `E[N] ≤ exp(π * s)` on the expected iterations of Algorithm 1 (`main.tex:356`). -/
theorem alg1_expected_iter_le_exp_pi_s {a : ℝ} (ha : 1 / 2 < a) {s : ℝ} (hs : 0 ≤ s) :
    (rejectionAcceptProb (pearsonIVLaw a 0) (fun x ↦ Real.exp (s * Real.arctan x))
        (Real.exp (s * Real.pi / 2)))⁻¹ ≤ Real.exp (Real.pi * s) := by
  rw [alg1_expected_iter_eq ha hs]; have hγ0 := pearsonIVConst_pos ha 0
  have hint_le : ∫ x, exp (-s * π / 2) * (pearsonIVGamma a s / pearsonIVGamma a 0) *
      pearsonIVDensity a 0 x ≤ ∫ x, pearsonIVDensity a s x := by
    refine integral_mono ((integrable_pearsonIVPDFReal a 0).const_mul _)
      (integrable_pearsonIVPDFReal a s) fun x ↦ le_trans ?_ (alg1_envelope_bound ha hs x).1
    rw [pearsonIVDensity_of_gt ha 0 x]
    change exp (-s * π / 2) * (pearsonIVConst a s / pearsonIVConst a 0) *
        (pearsonIVConst a 0 * exp (0 * arctan x) / (1 + x ^ 2) ^ a) ≤ _
    rw [zero_mul, exp_zero, mul_one]; exact le_of_eq (by field_simp [hγ0.ne'])
  rw [integral_const_mul, integral_pearsonIVDensity_eq_one ha 0,
    integral_pearsonIVDensity_eq_one ha s, mul_one, show -s * π / 2 = -(s * π / 2) by ring,
    exp_neg, inv_mul_eq_div, div_le_one (exp_pos _)] at hint_le
  exact (mul_le_mul_of_nonneg_left hint_le (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

/-- Sharp lower bound `2 / (1 + exp(-π * s)) ≤ E[N]` (and `1 ≤ E[N]`) for Algorithm 1
(`main.tex:356` repaired). -/
theorem alg1_expected_iter_sharp_lower {a : ℝ} (ha : 1 / 2 < a) {s : ℝ} (hs : 0 ≤ s) :
    2 / (1 + Real.exp (-Real.pi * s)) ≤
        (rejectionAcceptProb (pearsonIVLaw a 0) (fun x ↦ Real.exp (s * Real.arctan x))
          (Real.exp (s * Real.pi / 2)))⁻¹ ∧
      1 ≤ (rejectionAcceptProb (pearsonIVLaw a 0) (fun x ↦ Real.exp (s * Real.arctan x))
        (Real.exp (s * Real.pi / 2)))⁻¹ := by
  rw [alg1_expected_iter_eq ha hs]
  have hγ0 := pearsonIVConst_pos ha 0; have hγs := pearsonIVConst_pos ha s
  let f : ℝ → ℝ := fun x ↦ pearsonIVDensity a 0 x * exp (s * arctan x)
  let g : ℝ → ℝ := fun x ↦ pearsonIVDensity a 0 x * exp (-s * arctan x)
  have heq_pos : ∀ x, f x = (pearsonIVConst a 0 / pearsonIVConst a s) * pearsonIVDensity a s x :=
    fun x ↦ by dsimp only [f]; rw [pearsonIVDensity_of_gt ha 0 x, pearsonIVDensity_of_gt ha s x,
      zero_mul, exp_zero, mul_one]; field_simp [hγs.ne']
  have hint_pos : Integrable f := ((integrable_pearsonIVPDFReal a s).const_mul _).congr
    (ae_of_all _ fun x ↦ (heq_pos x).symm)
  have heq_neg : ∀ x, f (-x) = g x := fun x ↦ by
    simp only [f, g, pearsonIVDensity_of_gt ha, neg_sq, zero_mul, exp_zero, arctan_neg, mul_neg,
      neg_mul]
  have hint_neg : Integrable g := hint_pos.comp_neg.congr (ae_of_all _ heq_neg)
  have hcosh_le : pearsonIVConst a 0 / pearsonIVConst a s ≤ cosh (s * π / 2) := by
    have hneg : ∫ x, f x = ∫ x, g x :=
      (integral_neg_eq_self f volume).symm.trans (integral_congr_ae (ae_of_all _ heq_neg))
    have hint_h : Integrable (fun x ↦ (1 / 2 : ℝ) * (f x + g x)) :=
      ((hint_pos.add hint_neg).const_mul (1 / 2)).congr (ae_of_all _ fun _ ↦ rfl)
    rw [show pearsonIVConst a 0 / pearsonIVConst a s = ∫ x, (1 / 2 : ℝ) * (f x + g x) by
      rw [integral_const_mul, integral_add hint_pos hint_neg, ← hneg]; simp_rw [heq_pos]
      rw [integral_const_mul, integral_pearsonIVDensity_eq_one ha s, mul_one]; ring]
    refine (integral_mono hint_h ((integrable_pearsonIVPDFReal a 0).mul_const _) fun x ↦ ?_)
      |>.trans_eq (by rw [integral_mul_const, integral_pearsonIVDensity_eq_one ha 0, one_mul])
    rw [show (1 / 2 : ℝ) * (f x + g x) = pearsonIVDensity a 0 x * cosh (s * arctan x) by
      simp only [f, g, cosh_eq, neg_mul]; ring]
    refine mul_le_mul_of_nonneg_left (cosh_le_cosh.mpr ?_) (pearsonIVPDFReal_nonneg a 0 x)
    rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg (by positivity : 0 ≤ s * π / 2)]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨(neg_pi_div_two_lt_arctan x).le, (arctan_lt_pi_div_two x).le⟩) hs]
  have hinv_le : (cosh (s * π / 2))⁻¹ ≤ pearsonIVConst a s / pearsonIVConst a 0 :=
    (inv_div (pearsonIVConst a 0) (pearsonIVConst a s)) ▸ inv_anti₀ (div_pos hγ0 hγs) hcosh_le
  have hexp_cosh : exp (s * π / 2) * (cosh (s * π / 2))⁻¹ = 2 / (1 + exp (-π * s)) := by
    rw [cosh_eq, show -(s * π / 2) = -(π * s) / 2 by ring]
    field_simp [(by positivity : 0 < exp (s * π / 2) + exp (-(π * s) / 2)).ne',
      (by positivity : 0 < 1 + exp (-π * s)).ne']
    rw [mul_add, mul_one, show exp (s * π / 2) * exp (-(s * π)) = exp (-(s * π / 2)) by
      rw [← exp_add]; congr 1; ring]
  have hsharp := hexp_cosh ▸ mul_le_mul_of_nonneg_left hinv_le (exp_pos _).le
  have hexp : exp (-π * s) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [pi_pos])
  exact ⟨hsharp, ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans hsharp⟩

/-- Case-1 counterexample (`main.tex:356`): at `(a, s) = (1, 4)`, the expected number of
iterations of Algorithm 1 is strictly smaller than `(1 / 2) * exp(π * 4 / 2)`. -/
theorem alg1_lower_bound_counterexample :
    (rejectionAcceptProb (pearsonIVLaw 1 0) (fun x ↦ Real.exp (4 * Real.arctan x))
        (Real.exp (4 * Real.pi / 2)))⁻¹ < (1 / 2 : ℝ) * Real.exp (Real.pi * 4 / 2) := by
  rw [alg1_expected_iter_eq (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 4),
    pearsonIVConst_one_left, pearsonIVConst_one_left, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : (4 : ℝ) ≠ 0), show (4 : ℝ) * π / 2 =
    2 * π by ring, show π * 4 / 2 = 2 * π by ring, div_inv_eq_mul, mul_comm (exp (2 * π))]
  refine mul_lt_mul_of_pos_right ?_ (exp_pos _)
  have h6 : (27 / 10 : ℝ) ^ 6 < exp 6 := (show (6 : ℝ) = (6 : ℕ) * 1 by norm_num) ▸
    exp_nat_mul 1 6 ▸ pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]) (by norm_num) (by norm_num)
  have he2p : 380 < exp (2 * π) := lt_trans (by norm_num)
    (h6.trans (exp_lt_exp.mpr (by linarith [pi_gt_three])))
  have hneg : exp (-(2 * π)) < 1 := exp_lt_one_iff.mpr (by linarith [pi_pos])
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith [pi_lt_four]

end Section3

/-! ### 2. Universal Log-Concave Method (§5 Algorithm 2 `LC`, `main.tex:496-661`) -/

section Section5Alg2

/-- Devroye's log-concave density envelope at the mode `m` for `1 ≤ a` (`main.tex:501`). -/
theorem alg2_devroye_envelope {a : ℝ} (ha : 1 ≤ a) (s x : ℝ) :
    let m := arctanMode a s
    let h := arctanPearsonIVPDFReal a s
    h x ≤ min (h m) (h m * Real.exp (1 - h m * |x - m|)) :=
  le_min_exp_mode_of_logConcave (pearsonIVArctanPDFReal_nonneg a s)
    (integrable_pearsonIVArctanPDFReal a s) (integral_pearsonIVArctanPDFReal (by linarith) s)
    (logConcave_arctanPearsonIV ha s) (arctanPearsonIV_le_mode ha s) x

/-- Devroye's lower-bound log-concave envelope for `L ≤ h(m)` (`main.tex:508`). -/
theorem alg2_devroye_L_envelope {a : ℝ} (ha : 1 ≤ a) (s : ℝ) {L : ℝ}
    (hL : L ≤ arctanPearsonIVPDFReal a s (arctanMode a s)) (x : ℝ) :
    let m := arctanMode a s
    let h := arctanPearsonIVPDFReal a s
    h x ≤ min (h m) (h m * Real.exp (1 - L * |x - m|)) :=
  le_min_exp_of_le_mode_of_logConcave (pearsonIVArctanPDFReal_nonneg a s)
    (integrable_pearsonIVArctanPDFReal a s) (integral_pearsonIVArctanPDFReal (by linarith) s)
    (logConcave_arctanPearsonIV ha s) (arctanPearsonIV_le_mode ha s) hL x

/-- Folded uniform transformation `V ↦ if V < -1 then -1 + log(V + 2) else if 1 < V then
1 - log(V - 1) else V` used in Algorithm 2 (`main.tex:592-597`). -/
@[expose] def alg2FoldedVar (v : ℝ) : ℝ :=
  if v < -1 then -1 + Real.log (v + 2) else if 1 < v then 1 - Real.log (v - 1) else v
/-- Definitional unfolding of `alg2FoldedVar`. -/
theorem alg2FoldedVar_def : alg2FoldedVar = fun v ↦
    if v < -1 then -1 + Real.log (v + 2) else if 1 < v then 1 - Real.log (v - 1) else v := rfl
/-- Pointwise evaluation of `alg2FoldedVar`. -/
@[simp] theorem alg2FoldedVar_apply (v : ℝ) : alg2FoldedVar v =
    if v < -1 then -1 + Real.log (v + 2) else if 1 < v then 1 - Real.log (v - 1) else v := rfl
private lemma measurable_alg2FoldedVar : Measurable alg2FoldedVar :=
  alg2FoldedVar_def ▸ Measurable.ite measurableSet_Iio ((measurable_log.comp
    (measurable_id.add_const 2)).const_add (-1)) (Measurable.ite measurableSet_Ioi
    ((measurable_log.comp (measurable_id.sub_const 1)).const_sub 1) measurable_id)
private lemma integrable_alg2_kernel :
    Integrable (fun v : ℝ ↦ (1 / 4 : ℝ) * min 1 (Real.exp (1 - |v|))) volume :=
  (integrable_min_exp_abs_sub (M := 1 / 4) (L := 1) (by norm_num) one_pos 0).congr
    (ae_of_all _ fun _ ↦ by
      simp only [sub_zero, one_mul]; rw [mul_min_of_nonneg _ _ (by norm_num), mul_one])
private lemma alg2_cdf_integral (t : ℝ) :
    ∫ v in Set.Iic t, (1 / 4 : ℝ) * min 1 (Real.exp (1 - |v|)) =
      if t ≤ -1 then (1 / 4 : ℝ) * Real.exp (1 + t)
      else if t ≤ 1 then (t + 2) / 4
      else 1 - (1 / 4 : ℝ) * Real.exp (1 - t) := by
  let f' : ℝ → ℝ := fun v ↦ (1 / 4 : ℝ) * min 1 (exp (1 - |v|))
  have hIic : ∀ {u}, u ≤ -1 → ∫ v in Iic u, f' v = (1 / 4 : ℝ) * exp (1 + u) := fun {u} hu ↦ by
    have heq : ∀ v ∈ Iic u, f' v = (1 / 4 : ℝ) * exp (1 + v) := fun v hv ↦ by
      dsimp only [f']; rw [abs_of_nonpos (by linarith [mem_Iic.mp hv]),
        min_eq_right (exp_le_one_iff.mpr (by linarith [mem_Iic.mp hv]))]; congr 2; ring
    have htend : Filter.Tendsto (fun x ↦ (1 / 4 : ℝ) * exp (1 + x)) Filter.atBot (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, id_eq] using (tendsto_exp_atBot.comp
        (Filter.tendsto_atBot_add_const_left _ 1 Filter.tendsto_id)).const_mul _
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_Iic_of_hasDerivAt_of_tendsto
      (f' := fun v : ℝ ↦ (1 / 4 : ℝ) * exp (1 + v)) (by fun_prop) (fun x _ ↦ by
        simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_add 1).exp.const_mul _)
      (integrable_alg2_kernel.integrableOn.congr_fun heq measurableSet_Iic) htend, sub_zero]
  have hmid : ∀ {b}, -1 ≤ b → b ≤ 1 → ∫ v in Ioc (-1) b, f' v = (b + 1) / 4 :=
    fun {b} hb0 hb1 ↦ by
      have heq : ∀ v ∈ Ioc (-1) b, f' v = 1 / 4 := fun v hv ↦ by
        dsimp only [f']
        have habs : |v| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1], hv.2.trans hb1⟩
        rw [min_eq_left (one_le_exp (by linarith)), mul_one]
      rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const,
        volume_real_Ioc_of_le hb0, smul_eq_mul]; ring
  have hun : ∀ {c d}, c ≤ d → ∫ v in Iic d, f' v = (∫ v in Iic c, f' v) + ∫ v in Ioc c d, f' v :=
    fun hcd ↦ (Iic_union_Ioc_eq_Iic hcd) ▸ setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc integrable_alg2_kernel.integrableOn integrable_alg2_kernel.integrableOn
  split_ifs with ht1 ht2
  · exact hIic ht1
  · rw [hun (le_of_not_ge ht1), hIic le_rfl, hmid (le_of_not_ge ht1) ht2]; norm_num; ring
  · have ht2' : 1 < t := lt_of_not_ge ht2
    have heq : ∀ v ∈ Ioc 1 t, f' v = (1 / 4 : ℝ) * exp (1 - v) := fun v hv ↦ by
      dsimp only [f']; rw [abs_of_pos (by linarith [hv.1]),
        min_eq_right (exp_le_one_iff.mpr (by linarith [hv.1]))]
    have hhi : ∫ v in Ioc 1 t, f' v = (1 - exp (1 - t)) / 4 := by
      rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le ht2'.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -(1 / 4 : ℝ) * exp (1 - u))
          (fun x _ ↦ (((hasDerivAt_id x).const_sub (1 : ℝ)).exp.const_mul
            (-(1 / 4 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
          (Continuous.intervalIntegrable (by fun_prop) _ _)]; norm_num; ring
    rw [hun ht2'.le, hun (by norm_num : (-1 : ℝ) ≤ 1), hIic le_rfl, hmid (by norm_num) le_rfl,
      hhi]; norm_num; ring

/-- Proposal density identity for Algorithm 2 (`main.tex:592-600`): transforming
`V ~ Uniform[-2, 2]` via `alg2FoldedVar` produces density `(1 / 4) * min 1 (exp(1 - |v|))` on `ℝ`.
-/
theorem alg2_proposal_cdf_identity :
    (TauCeti.Probability.uniformMeasure (-2) 2).map alg2FoldedVar =
      volume.withDensity (fun v ↦ ENNReal.ofReal (1 / 4 * min 1 (Real.exp (1 - |v|)))) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-2 : ℝ) < 2)
  have : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure (-2) 2).map alg2FoldedVar) :=
    (Measure.isProbabilityMeasure_map_iff measurable_alg2FoldedVar.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply measurable_alg2FoldedVar measurableSet_Iic, withDensity_apply _
    measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal integrable_alg2_kernel.integrableOn
      (ae_of_all _ fun _ ↦ by positivity), alg2_cdf_integral t,
    TauCeti.Probability.uniformMeasure_apply, show (2 : ℝ) - (-2) = 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
  split_ifs with ht1 ht2
  · have hexp1 : exp (t + 1) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hinter : (alg2FoldedVar ⁻¹' Iic t) ∩ Ioc (-2) 2 = Ioc (-2) (-2 + exp (t + 1)) := by
      ext v; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, alg2FoldedVar_apply]
      refine ⟨fun ⟨hv, hv2, _⟩ ↦ ⟨hv2, ?_⟩, fun ⟨hv2, hle⟩ ↦ ⟨?_, hv2, by linarith⟩⟩
      · split_ifs at hv with h1 h2
        · linarith [(log_le_iff_le_exp (by linarith : 0 < v + 2)).mp
            (by linarith : log (v + 2) ≤ t + 1)]
        · linarith [log_nonpos (by linarith : 0 ≤ v - 1) (by linarith : v - 1 ≤ 1)]
        · have : t = -1 := (by linarith); rw [this, neg_add_cancel, exp_zero]; linarith
      · split_ifs <;> try
          linarith [exp_injective (by linarith [exp_zero] : exp (t + 1) = exp 0)]
        linarith [(log_le_iff_le_exp (by linarith : 0 < v + 2)).mpr (by linarith)]
    rw [hinter, volume_Ioc, show -2 + exp (t + 1) - -2 = exp (t + 1) by ring,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4⁻¹)]; congr 1; ring
  · have hsub1 : Ioc (-2) t ⊆ (alg2FoldedVar ⁻¹' Iic t) ∩ Ioc (-2) 2 := fun v hv ↦ by
      refine ⟨?_, hv.1, hv.2.trans (ht2.trans (by norm_num))⟩
      simp only [mem_preimage, mem_Iic, alg2FoldedVar_apply]; split_ifs <;> try linarith [hv.2]
      linarith [(log_neg (by linarith [hv.1]) (by linarith) : log (v + 2) < 0)]
    have hsub2 : (alg2FoldedVar ⁻¹' Iic t) ∩ Ioc (-2) 2 ⊆ Ioc (-2) t ∪ {(2 : ℝ)} := by
      rintro v ⟨hv, hv2, _⟩; simp only [mem_preimage, mem_Iic, alg2FoldedVar_apply] at hv
      by_cases hvt : v ≤ t; · exact Or.inl ⟨hv2, hvt⟩
      · right; simp only [mem_singleton_iff]; split_ifs at hv <;> try linarith
        linarith [(log_nonneg_iff (by linarith : 0 < v - 1)).mp (by linarith)]
    have hvt2 : volume (Ioc (-2) t) = ENNReal.ofReal (t + 2) :=
      volume_Ioc.trans (congrArg ENNReal.ofReal (by ring))
    rw [le_antisymm (((measure_mono (μ := volume) hsub2).trans (measure_union_le _ _)).trans_eq
        (by rw [measure_singleton, add_zero, hvt2])) ((measure_mono (μ := volume) hsub1).trans_eq'
        hvt2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4⁻¹)]; congr 1; ring
  · have hinter : (alg2FoldedVar ⁻¹' Iic t) ∩ Ioc (-2) 2 =
        Ioc (-2) 1 ∪ Icc (1 + exp (1 - t)) 2 := by
      ext v; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioc, mem_Icc,
        alg2FoldedVar_apply]
      refine ⟨fun ⟨hv, hv2, hv2'⟩ ↦ ?_, ?_⟩
      · by_cases hv1 : v ≤ 1; · exact Or.inl ⟨hv2, hv1⟩
        right; split_ifs at hv <;> try linarith
        have hlv := (le_log_iff_exp_le (by linarith : 0 < v - 1)).mp
          (by linarith : 1 - t ≤ log (v - 1))
        exact ⟨by linarith, hv2'⟩
      · rintro (⟨hv2, hv1⟩ | ⟨hle, hv2'⟩)
        · refine ⟨?_, hv2, hv1.trans (by norm_num)⟩; split_ifs <;> try linarith
          linarith [(log_neg (by linarith) (by linarith) : log (v + 2) < 0)]
        · refine ⟨?_, by linarith [exp_pos (1 - t)], hv2'⟩
          split_ifs <;> try linarith [exp_pos (1 - t)]
          linarith [(le_log_iff_exp_le (by linarith : 0 < v - 1)).mpr (by linarith)]
    have hdisj : Disjoint (Ioc (-2) 1) (Icc (1 + exp (1 - t)) 2) :=
      disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1, exp_pos (1 - t)]
    rw [hinter, measure_union hdisj measurableSet_Icc, volume_Ioc, volume_Icc,
      ← ENNReal.ofReal_add (by norm_num)
        (by linarith [exp_lt_one_iff.mpr (by linarith : 1 - t < 0)]),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4⁻¹)]; congr 1; ring

/-- Exact density of the scaled Algorithm 2 proposal `m + alg2FoldedVar V / L`
(`main.tex:598`). -/
theorem alg2_scaled_proposal_density (m : ℝ) {L : ℝ} (hL : 0 < L) :
    (TauCeti.Probability.uniformMeasure (-2) 2).map (fun v ↦ m + alg2FoldedVar v / L) =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (L / 4 * min 1 (Real.exp (1 - L * |y - m|)))) := by
  have haff : Measurable (fun v : ℝ ↦ m + v / L) := (by fun_prop)
  rw [show (fun v ↦ m + alg2FoldedVar v / L) = (fun v ↦ m + v / L) ∘ alg2FoldedVar from rfl,
    ← Measure.map_map haff measurable_alg2FoldedVar, alg2_proposal_cdf_identity]
  ext A hA; rw [Measure.map_apply haff hA, withDensity_apply _ (haff hA), withDensity_apply _ hA,
    ← lintegral_indicator (haff hA), ← lintegral_indicator hA]
  set B := (fun w : ℝ ↦ m + w) ⁻¹' A
  have hg : Measurable (B.indicator fun w ↦ ENNReal.ofReal (1 / 4 * min 1 (exp (1 - L * |w|)))) :=
    Measurable.indicator (by fun_prop) ((measurable_id.const_add m) hA)
  have hl := lintegral_map (μ := volume) hg (by fun_prop : Measurable fun v : ℝ ↦ L⁻¹ * v)
  have hfn : (fun v ↦ B.indicator (fun w ↦ ENNReal.ofReal (1 / 4 * min 1 (exp (1 - L * |w|))))
        (L⁻¹ * v)) = ((fun v ↦ m + v / L) ⁻¹' A).indicator
      (fun v ↦ ENNReal.ofReal (1 / 4 * min 1 (exp (1 - |v|)))) := by
    ext v; have hm : L⁻¹ * v ∈ B ↔ v ∈ (fun v ↦ m + v / L) ⁻¹' A := by simp [B, div_eq_inv_mul]
    by_cases hv : v ∈ (fun v ↦ m + v / L) ⁻¹' A <;> simp [hm, hv, abs_mul,
      abs_of_pos (inv_pos.mpr hL), ← mul_assoc, mul_inv_cancel₀ hL.ne']
  rw [map_volume_mul_left (inv_ne_zero hL.ne'), inv_inv, abs_of_pos hL, lintegral_smul_measure,
    smul_eq_mul, ← lintegral_const_mul _ hg, hfn] at hl
  rw [hl.symm, ← (measurePreserving_add_left volume m).lintegral_comp
    (Measurable.indicator (by fun_prop) hA)]
  refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only; by_cases hw : w ∈ B
  · rw [indicator_of_mem hw, indicator_of_mem (mem_preimage.mp hw), ← ENNReal.ofReal_mul hL.le]
    congr 1; ring
  · simp [hw, mem_preimage.not.mp hw]

/-- Exactness, acceptance-condition equivalence, and expected iteration count `4 * h(m) / L` of
Algorithm 2 (`LC`) for `1 ≤ a` and `0 < L ≤ h(m)` (`main.tex:513, 586-606`). -/
theorem alg2_exact {a : ℝ} (ha : 1 ≤ a) (s : ℝ) {L : ℝ} (hL_pos : 0 < L)
    (hL_le : L ≤ arctanPearsonIVPDFReal a s (arctanMode a s)) :
    let m := arctanMode a s
    let h := arctanPearsonIVPDFReal a s
    let ν := (TauCeti.Probability.uniformMeasure (-2) 2).map fun v ↦ m + alg2FoldedVar v / L
    let D := fun y : ℝ ↦ h y / (h m * min 1 (Real.exp (1 - L * |y - m|)))
    IsRejectionEnvelope Set.univ D 1 ∧
      rejectionAcceptedLaw ν D 1 = arctanPearsonIVMeasure a s ∧
      (rejectionAcceptedLaw ν D 1).map Real.tan = pearsonIVLaw a s ∧
      (rejectionAcceptProb ν D 1)⁻¹ = 4 * h m / L ∧
      (∀ u : ℝ, 0 ≤ u → ∀ y : ℝ,
        u * min 1 (Real.exp (1 - L * |y - m|)) ≤ h y / h m ↔ u ≤ D y) := by
  intro m h ν D; have hm_pos : 0 < h m := lt_of_lt_of_le hL_pos hL_le
  have hden_pos : ∀ y : ℝ, 0 < h m * min 1 (exp (1 - L * |y - m|)) := fun y ↦
    mul_pos hm_pos (lt_min one_pos (exp_pos _))
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-2 : ℝ) < 2)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    ((measurable_alg2FoldedVar.div_const L).const_add m).aemeasurable).mpr inferInstance
  have hprod : ∀ᵐ y ∂volume, (L / 4 * min 1 (exp (1 - L * |y - m|))) * D y = (L / (4 * h m)) *
      h y := ae_of_all _ fun y ↦ by
    dsimp only [D]; field_simp [hm_pos.ne', (lt_min one_pos (exp_pos _)).ne']
  have hres := rejection_to_arctan (by linarith : 1 / 2 < a) s (fun y ↦ mul_nonneg (by positivity)
      (lt_min one_pos (exp_pos _)).le) (by fun_prop) (alg2_scaled_proposal_density m hL_pos)
    ((measurable_pearsonIVArctanPDFReal a s).div (by fun_prop))
    (fun y ↦ div_nonneg (pearsonIVArctanPDFReal_nonneg a s y) (hden_pos y).le)
    (fun y ↦ (div_le_one (hden_pos y)).mpr <| (alg2_devroye_L_envelope ha s hL_le y).trans_eq
      (by rw [mul_min_of_nonneg 1 (exp (1 - L * |y - m|)) hm_pos.le, mul_one]))
    (by positivity) hprod
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_, fun u _ y ↦ ?_⟩
  · have hprob : rejectionAcceptProb ν D 1 = L / (4 * h m) := hres.2.2.2
    rw [hprob]; field_simp [hL_pos.ne', hm_pos.ne']
  · dsimp only [D]; rw [le_div_iff₀ hm_pos, le_div_iff₀ (hden_pos y)]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Case-1 numerical note (`main.tex:656-657`): the uniform upper bound evaluates strictly above
`7.4` (and below `8`), contradicting the printed approximation `≈ 5.34`. -/
theorem alg2_gamma_minus_numeric_counterexample :
    74 / 10 < 4 * ((2 * Real.pi ^ 2 + 3) / (2 * Real.pi ^ 2 - 3)) ^ 2 *
          √((1 + 177 / 1000) * (1 + 677 / 1000) * 18 / 35) ∧
      4 * ((2 * Real.pi ^ 2 + 3) / (2 * Real.pi ^ 2 - 3)) ^ 2 *
          √((1 + 177 / 1000) * (1 + 677 / 1000) * 18 / 35) < 8 := by
  set R := √((1 + 177 / 1000) * (1 + 677 / 1000) * 18 / 35)
  have hden : 0 < 2 * π ^ 2 - 3 := (by nlinarith [pi_gt_three])
  have h1 := pow_lt_pow_left₀ ((lt_div_iff₀ hden).mpr (by nlinarith [pi_lt_d4, pi_pos] :
    (1358 / 1000 : ℝ) * (2 * π ^ 2 - 3) < 2 * π ^ 2 + 3)) (by norm_num) (by norm_num : 2 ≠ 0)
  have h2 := pow_lt_pow_left₀ ((div_lt_iff₀ hden).mpr (by nlinarith [pi_gt_d2] :
    2 * π ^ 2 + 3 < (136 / 100 : ℝ) * (2 * π ^ 2 - 3))) (by positivity) (by norm_num : 2 ≠ 0)
  have hr1 : (10069 / 10000 : ℝ) < R := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr2 : R < 101 / 100 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma boyd_ratio_anti {r₁ r₂ : ℝ} (h1 : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    (1 + 3 / (2 * Real.pi ^ 2 * r₂)) / (1 - 3 / (2 * Real.pi ^ 2 * r₂)) ≤
      (1 + 3 / (2 * Real.pi ^ 2 * r₁)) / (1 - 3 / (2 * Real.pi ^ 2 * r₁)) := by
  have hd : 3 / (2 * π ^ 2 * r₂) ≤ 3 / (2 * π ^ 2 * r₁) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [pi_pos])
  have hp : 0 < 1 - 3 / (2 * π ^ 2 * r₁) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith [pi_gt_three]))
  exact div_le_div₀ (by positivity) (by linarith) hp (by linarith)

/-- Explicit `γ⁻`-based universal Algorithm 2 correctness and uniform bound `< 8` over `1 ≤ a`,
`s : ℝ` (`main.tex:624-660`). -/
theorem alg2_gamma_minus_exact_and_uniform_bound {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    let m := arctanMode a s
    let Δ := Real.exp (s * m) * (Real.cos m ^ 2) ^ (a - 1)
    let L := pearsonIVGammaMinus a s * Δ
    let h := arctanPearsonIVPDFReal a s
    (0 < L ∧ L ≤ h m) ∧
      4 * h m / L = 4 * pearsonIVGamma a s / pearsonIVGammaMinus a s ∧
      4 * pearsonIVGamma a s / pearsonIVGammaMinus a s ≤
        4 * pearsonIVGammaPlus a s / pearsonIVGammaMinus a s ∧
      4 * pearsonIVGammaPlus a s / pearsonIVGammaMinus a s =
        4 * ((1 + 3 / (2 * Real.pi ^ 2 * √(a ^ 2 + (s / 2) ^ 2))) /
            (1 - 3 / (2 * Real.pi ^ 2 * √(a ^ 2 + (s / 2) ^ 2)))) ^ 2 *
          √((a + 177 / 1000) * (a + 677 / 1000) / ((a + 1 / 6) * (a + 2 / 3))) ∧
      4 * pearsonIVGammaPlus a s / pearsonIVGammaMinus a s ≤
        4 * ((2 * Real.pi ^ 2 + 3) / (2 * Real.pi ^ 2 - 3)) ^ 2 *
          √((1 + 177 / 1000) * (1 + 677 / 1000) * 18 / 35) ∧
      4 * pearsonIVGammaPlus a s / pearsonIVGammaMinus a s < 8 := by
  intro m Δ L h; have ha12 : 1 / 2 < a := (by linarith)
  have hgm_pos := pearsonIVGammaMinus_pos ha s
  have hm_abs : |m| ≤ π / 2 := by_contra fun hnot ↦ by
    have h0 : 0 < h m := (pearsonIVArctanPDFReal_pos ha12 s
      ⟨by linarith [pi_pos], by positivity⟩).trans_le (arctanPearsonIV_le_mode ha s 0)
    linarith [pearsonIVArctanPDFReal_of_notMem (a := a) s fun h' ↦ hnot h'.2]
  have hhm_eq : h m = pearsonIVGamma a s * Δ :=
    (pearsonIVArctanPDFReal_of_mem ha12 s hm_abs).trans (mul_assoc _ _ _)
  have hhm_pos : 0 < h m := (pearsonIVArctanPDFReal_pos ha12 s
    ⟨by linarith [pi_pos], by positivity⟩).trans_le (arctanPearsonIV_le_mode ha s 0)
  have hΔ_pos : 0 < Δ := pos_of_mul_pos_right (hhm_eq ▸ hhm_pos) (pearsonIVConst_nonneg a s)
  have hr_ge : 1 ≤ √(a ^ 2 + (s / 2) ^ 2) := one_le_sqrt.mpr (by nlinarith [sq_nonneg (s / 2)])
  have hboyd_mono : (1 + 3 / (2 * π ^ 2 * √(a ^ 2 + (s / 2) ^ 2))) /
      (1 - 3 / (2 * π ^ 2 * √(a ^ 2 + (s / 2) ^ 2))) ≤ (2 * π ^ 2 + 3) / (2 * π ^ 2 - 3) :=
    (boyd_ratio_anti le_rfl hr_ge).trans_eq (by field_simp [pi_ne_zero])
  have hsqrt_mono : √((a + 177 / 1000) * (a + 677 / 1000) / ((a + 1 / 6) * (a + 2 / 3))) ≤
      √((1 + 177 / 1000) * (1 + 677 / 1000) * 18 / 35) := by
    refine sqrt_le_sqrt ?_; rw [← div_mul_div_comm]
    have hq1 : (a + 177 / 1000) / (a + 1 / 6) ≤ (1 + 177 / 1000) * 6 / 7 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hq2 : (a + 677 / 1000) / (a + 2 / 3) ≤ (1 + 677 / 1000) * 3 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    exact (mul_le_mul hq1 hq2 (by positivity) (by positivity)).trans_eq (by ring)
  have hunif := (gammaPlus_div_gammaMinus_eq ha s) ▸ mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (by positivity) (one_sub_boyd_corr_pos ha s).le)
      hboyd_mono 2) (by norm_num)) hsqrt_mono (sqrt_nonneg _) (by positivity)
  refine ⟨⟨mul_pos hgm_pos hΔ_pos, hhm_eq ▸ mul_le_mul_of_nonneg_right
      (pearsonIVGammaMinus_le_pearsonIVGamma ha s) hΔ_pos.le⟩,
    by rw [hhm_eq]; dsimp only [L]; field_simp [hΔ_pos.ne', hgm_pos.ne'],
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pearsonIVGamma_le_pearsonIVGammaPlus ha s) (by norm_num))
      hgm_pos.le, gammaPlus_div_gammaMinus_eq ha s, hunif,
    hunif.trans_lt alg2_gamma_minus_numeric_counterexample.2⟩

/-- The expected iteration count `4 * γ(a, s) / γ⁻(a, s)` of the `γ⁻`-based Algorithm 2
converges to `4` as `a → ∞` (`main.tex:659`). -/
theorem alg2_gamma_minus_tendsto_four (s : ℝ) :
    Filter.Tendsto (fun a : ℝ ↦ 4 * pearsonIVGamma a s / pearsonIVGammaMinus a s)
      Filter.atTop (𝓝 4) := by
  let U : ℝ → ℝ := fun a ↦ 4 * ((1 + 3 / (2 * π ^ 2 * a)) / (1 - 3 / (2 * π ^ 2 * a))) ^ 2 *
    √((a + 177 / 1000) * (a + 677 / 1000) / ((a + 1 / 6) * (a + 2 / 3)))
  have h_le : ∀ᶠ a in Filter.atTop, 4 ≤ 4 * pearsonIVGamma a s / pearsonIVGammaMinus a s := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with a ha
    rw [le_div_iff₀ (pearsonIVGammaMinus_pos ha s)]
    nlinarith [pearsonIVGammaMinus_le_pearsonIVGamma ha s]
  have h_ge : ∀ᶠ a in Filter.atTop, 4 * pearsonIVGamma a s / pearsonIVGammaMinus a s ≤ U a := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with a ha
    have h1 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pearsonIVGamma_le_pearsonIVGammaPlus ha s) (by norm_num : (0 : ℝ) ≤ 4))
      (pearsonIVGammaMinus_pos ha s).le).trans_eq (gammaPlus_div_gammaMinus_eq ha s)
    have hr : a ≤ √(a ^ 2 + (s / 2) ^ 2) := (sqrt_sq (by linarith : 0 ≤ a)).symm.trans_le
      (sqrt_le_sqrt (by nlinarith [sq_nonneg (s / 2)]))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (by positivity) (one_sub_boyd_corr_pos ha s).le) (boyd_ratio_anti ha hr) 2)
      (by norm_num)) (sqrt_nonneg _))
  have h_tend : Filter.Tendsto U Filter.atTop (𝓝 4) := by
    have hq : ∀ c d : ℝ, Filter.Tendsto (fun a : ℝ ↦ (1 + c / a) / (1 + d / a))
        Filter.atTop (𝓝 1) := fun c d ↦ by
      have h1 : ∀ k : ℝ, Filter.Tendsto (fun a : ℝ ↦ 1 + k / a) Filter.atTop (𝓝 1) := fun k ↦ by
        simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      simpa only [Pi.div_def, div_one] using (h1 c).div (h1 d) one_ne_zero
    have hratio1 : Filter.Tendsto (fun a : ℝ ↦ (1 + 3 / (2 * π ^ 2 * a)) /
        (1 - 3 / (2 * π ^ 2 * a))) Filter.atTop (𝓝 1) := (hq (3 / (2 * π ^ 2))
      (-(3 / (2 * π ^ 2)))).congr' (Filter.eventually_atTop.mpr ⟨1, fun a _ ↦ by
        simp only [div_div, neg_div, ← sub_eq_add_neg]⟩)
    have hlin : ∀ c d : ℝ, Filter.Tendsto (fun a : ℝ ↦ (a + c) / (a + d)) Filter.atTop (𝓝 1) :=
      fun c d ↦ (hq c d).congr' (Filter.eventually_atTop.mpr ⟨1, fun a ha ↦ by
        field_simp [show a ≠ 0 by linarith]⟩)
    simpa only [one_pow, mul_one, div_mul_div_comm, sqrt_one] using ((tendsto_const_nhds
      (x := (4 : ℝ))).mul (hratio1.pow 2)).mul ((hlin (177 / 1000) (1 / 6)).mul
      (hlin (677 / 1000) (2 / 3))).sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend h_le h_ge

end Section5Alg2

/-! ### 3. Rejection from an Exponential for the Arctan-Mapped Density (§6 Algorithm 3) -/

section Section6

/-- Proposal identity for Algorithm 3 (`main.tex:674`): mapping `V ~ Uniform[0, 1]` by
`(1 / s) * log(V * exp(s * π / 2) + (1 - V) * exp(-s * π / 2))` yields `arctan(P_{1, s})`. -/
theorem alg3_proposal_eq_skewedCauchy {s : ℝ} (hs : 0 < s) :
    (TauCeti.Probability.uniformMeasure 0 1).map
        (fun v ↦ (1 / s) * Real.log (v * Real.exp (s * Real.pi / 2) +
          (1 - v) * Real.exp (-s * Real.pi / 2))) =
      arctanPearsonIVMeasure 1 s := by
  set f : ℝ → ℝ := fun v ↦ (1 / s) * log (v * exp (s * π / 2) + (1 - v) * exp (-s * π / 2))
  have : IsProbabilityMeasure (arctanPearsonIVMeasure 1 s) :=
    isProbabilityMeasure_pearsonIVArctanMeasure (by norm_num) s
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply (by fun_prop : Measurable f) measurableSet_Iic,
    arctanMeasure_eq_withDensity 1 s, withDensity_apply _ measurableSet_Iic,
    TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_pearsonIVArctanPDFReal 1 s).integrableOn
      (ae_of_all _ (pearsonIVArctanPDFReal_nonneg 1 s))]
  set A := exp (-s * π / 2); set B := exp (s * π / 2); set p := (exp (s * t) - A) / (B - A)
  have hBA : 0 < B - A := sub_pos.mpr (exp_lt_exp.mpr (by nlinarith [pi_pos]))
  have hinter : (f ⁻¹' Iic t) ∩ Ioc 0 1 = Ioc 0 (min p 1) := by
    ext v; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, f, le_min_iff]
    conv_rhs => rw [and_left_comm]
    refine and_congr_left fun hv ↦ ?_
    have hsum : v * B + (1 - v) * A = A + v * (B - A) := (by ring)
    rw [one_div, inv_mul_le_iff₀ hs, log_le_iff_le_exp (hsum ▸ add_pos (exp_pos _)
      (mul_pos hv.1 hBA)), hsum, le_div_iff₀ hBA]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  rw [hinter, volume_Ioc, sub_zero]; rcases le_total t (-π / 2) with ht1 | ht1
  · rw [ENNReal.ofReal_of_nonpos (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (exp_le_exp.mpr (by nlinarith))) hBA.le)), integral_Iic_eq_integral_Iio,
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ pearsonIVArctanPDFReal_of_notMem s
        fun h ↦ by linarith [(abs_le.mp h.2).1, show y < t from hy], ENNReal.ofReal_zero]
  · rcases le_total (π / 2) t with ht2 | ht2
    · have h1 : ∫ y in Iic t, arctanPearsonIVPDFReal 1 s y = ∫ y, arctanPearsonIVPDFReal 1 s y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
          pearsonIVArctanPDFReal_of_notMem s fun h ↦ hy ((abs_le.mp h.2).2.trans ht2)
      rw [min_eq_right ((one_le_div hBA).mpr
          (sub_le_sub_right (exp_le_exp.mpr (by nlinarith)) A)),
        h1, integral_pearsonIVArctanPDFReal (by norm_num) s]
    · have hcongr : ∫ y in Iic t, arctanPearsonIVPDFReal 1 s y =
          ∫ y in (-π / 2)..t, pearsonIVConst 1 s * exp (s * y) := by
        rw [intervalIntegral.integral_of_le ht1, ← integral_indicator measurableSet_Iic,
          ← integral_indicator measurableSet_Ioc]; refine integral_congr_ae ?_
        filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ y : ℝ, y ≠ -π / 2)] with y hy
        by_cases hy2 : y ≤ t
        · by_cases hy1 : -π / 2 < y
          · rw [indicator_of_mem hy2, indicator_of_mem (mem_Ioc.mpr ⟨hy1, hy2⟩)]
            exact (pearsonIVArctanPDFReal_of_mem (by norm_num) s
              (abs_le.mpr ⟨by linarith, hy2.trans ht2⟩)).trans (by simp)
          · rw [indicator_of_mem hy2, indicator_of_notMem fun h ↦ hy1 (mem_Ioc.mp h).1]
            exact pearsonIVArctanPDFReal_of_notMem s fun h ↦
              by linarith [(abs_le.mp h.2).1, lt_of_le_of_ne (not_lt.mp hy1) hy]
        · simp [hy2]
      have hftc : ∫ y in (-π / 2)..t, pearsonIVConst 1 s * exp (s * y) = p := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u ↦ (pearsonIVConst 1 s / s) * exp (s * u))
            (fun y _ ↦ (((hasDerivAt_id y).const_mul s).exp.const_mul
              (pearsonIVConst 1 s / s)).congr_deriv (by dsimp only [id_eq]; field_simp [hs.ne']))
            (Continuous.intervalIntegrable (by fun_prop) _ _), pearsonIVConst_one_left,
          ite_eq_right_iff.mpr fun h ↦ absurd h hs.ne',
          show exp (π * s / 2) = B from congrArg exp (by ring), show exp (-(π * s / 2)) = A from
          congrArg exp (by ring), show exp (s * (-π / 2)) = A from congrArg exp (by ring)]
        simp only [p]; field_simp [hs.ne', hBA.ne']
      rw [min_eq_left ((div_le_one hBA).mpr (sub_le_sub_right (exp_le_exp.mpr
        (by nlinarith [ht2])) A)), hcongr, hftc]

/-- Exactness and acceptance probability of Algorithm 3 (`expo-rejection`) for `1 ≤ a`
(`main.tex:669-686`). -/
theorem alg3_exact {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    let D := fun y : ℝ ↦ (Real.cos y ^ 2) ^ (a - 1)
    IsRejectionEnvelope Set.univ D 1 ∧
      rejectionAcceptedLaw (arctanPearsonIVMeasure 1 s) D 1 = arctanPearsonIVMeasure a s ∧
      (rejectionAcceptedLaw (arctanPearsonIVMeasure 1 s) D 1).map Real.tan = pearsonIVLaw a s ∧
      rejectionAcceptProb (arctanPearsonIVMeasure 1 s) D 1 =
        pearsonIVGamma 1 s / pearsonIVGamma a s := by
  intro D; have ha12 : 1 / 2 < a := (by linarith)
  refine rejection_to_arctan ha12 s (pearsonIVArctanPDFReal_nonneg 1 s)
    (measurable_pearsonIVArctanPDFReal 1 s) (arctanMeasure_eq_withDensity 1 s)
    ((continuous_cos.measurable.pow_const 2).pow_const _) (fun y ↦ rpow_nonneg (sq_nonneg _) _)
    (fun y ↦ rpow_le_one (sq_nonneg _) (cos_sq_le_one y) (by linarith))
    (div_pos (pearsonIVConst_pos (by norm_num) s) (pearsonIVConst_pos ha12 s))
    (ae_of_all _ fun y ↦ by
      change pearsonIVArctanPDFReal 1 s y * D y =
        (pearsonIVConst 1 s / pearsonIVConst a s) * pearsonIVArctanPDFReal a s y
      by_cases hy : |y| ≤ π / 2
      · dsimp only [D]
        rw [pearsonIVArctanPDFReal_of_mem (by norm_num) s hy, pearsonIVArctanPDFReal_of_mem ha12 s
          hy, sub_self, rpow_zero, mul_one]
        have hne : pearsonIVConst a s ≠ 0 := (pearsonIVConst_pos ha12 s).ne'
        field_simp [hne]
      · rw [pearsonIVArctanPDFReal_of_notMem s (fun h ↦ hy h.2),
          pearsonIVArctanPDFReal_of_notMem s (fun h ↦ hy h.2), zero_mul, mul_zero])

/-- Exact expected number of iterations `γ(a, s) / γ(1, s)` for Algorithm 3 (`main.tex:686`). -/
theorem alg3_expected_iter_eq {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    (rejectionAcceptProb (arctanPearsonIVMeasure 1 s) (fun y ↦ (Real.cos y ^ 2) ^ (a - 1)) 1)⁻¹ =
      pearsonIVGamma a s / pearsonIVGamma 1 s := by rw [(alg3_exact ha s).2.2.2, inv_div]

/-- Uniform boundedness of Algorithm 3 expected iterations on any compact rectangle
`[1, a_max] × [0, s_max]` (`main.tex:689`). -/
theorem alg3_uniform_compact_bound (a_max s_max : ℝ) :
    ∃ B : ℝ, ∀ {a s : ℝ}, a ∈ Set.Icc 1 a_max → s ∈ Set.Icc 0 s_max →
      (rejectionAcceptProb (arctanPearsonIVMeasure 1 s)
        (fun y ↦ (Real.cos y ^ 2) ^ (a - 1)) 1)⁻¹ ≤ B := by
  refine ⟨4 * 2 ^ (a_max - 1) * exp (s_max * π / 2), fun {a s} ha_mem hs_mem ↦ ?_⟩
  rw [alg3_expected_iter_eq ha_mem.1 s]; have ha12 : 1 / 2 < a := (by linarith [ha_mem.1])
  have hγa_le : pearsonIVGamma a s ≤ 4 / π * 2 ^ (a_max - 1) := by
    have hint1 : ∫ y in Ioc 0 (π / 4), pearsonIVGamma a s * (1 / 2 : ℝ) ^ (a_max - 1) ≤
        ∫ y, pearsonIVArctanPDFReal a s y := by
      refine (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (integrable_pearsonIVArctanPDFReal a s).integrableOn measurableSet_Ioc fun y hy ↦ ?_)
        |>.trans (setIntegral_le_integral (integrable_pearsonIVArctanPDFReal a s)
          (ae_of_all _ (pearsonIVArctanPDFReal_nonneg a s)))
      rw [pearsonIVArctanPDFReal_of_mem ha12 s
        (abs_le.mpr ⟨by linarith [hy.1, pi_pos], by linarith [hy.2, pi_pos]⟩)]
      have hcos_sq : (1 / 2 : ℝ) ≤ cos y ^ 2 := by
        have := strictAntiOn_cos.antitoneOn ⟨hy.1.le, by linarith [hy.2, pi_pos]⟩
          ⟨by positivity, by linarith [pi_pos]⟩ hy.2
        have h4 := cos_pi_div_four; have : 0 ≤ cos (π / 4) := by rw [h4]; positivity
        nlinarith [sq_nonneg (cos y - cos (π / 4)), sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h4]
      exact (mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (by linarith [ha_mem.2])).trans (rpow_le_rpow (by norm_num) hcos_sq
          (by linarith [ha_mem.1]))) (pearsonIVConst_nonneg a s)).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pearsonIVConst_nonneg a s)
          (one_le_exp (mul_nonneg hs_mem.1 hy.1.le))) (rpow_nonneg (sq_nonneg _) _))
    rw [integral_pearsonIVArctanPDFReal ha12 s, setIntegral_const, volume_real_Ioc_of_le
      (by positivity), sub_zero, smul_eq_mul, one_div, inv_rpow (by norm_num)] at hint1
    exact ((mul_le_mul_of_nonneg_right hint1 (by positivity)).trans_eq (one_mul _)).trans_eq'
      (by field_simp [pi_ne_zero])
  have hγ1_inv : (pearsonIVGamma 1 s)⁻¹ ≤ π * exp (s_max * π / 2) := by
    have hi : ∫ y, pearsonIVArctanPDFReal 1 s y =
        ∫ y in Icc (-π / 2) (π / 2), pearsonIVArctanPDFReal 1 s y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        pearsonIVArctanPDFReal_of_notMem s
          fun h ↦ hy (by rcases abs_le.mp h.2 with ⟨_, h2⟩; exact ⟨by linarith, h2⟩)).symm
    have hint2 : ∫ y, pearsonIVArctanPDFReal 1 s y ≤
        ∫ _ in Icc (-π / 2) (π / 2), pearsonIVGamma 1 s * exp (s_max * π / 2) := hi ▸
      setIntegral_mono_on (integrable_pearsonIVArctanPDFReal 1 s).integrableOn
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun y hy ↦ by
        rw [pearsonIVArctanPDFReal_of_mem (by norm_num) s (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩),
          sub_self, rpow_zero, mul_one]; exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left hy.2 hs_mem.1).trans (by nlinarith [hs_mem.2, pi_pos])))
          (pearsonIVConst_nonneg 1 s)
    rw [integral_pearsonIVArctanPDFReal (by norm_num) s, setIntegral_const,
      volume_real_Icc_of_le (by linarith [pi_pos]), smul_eq_mul,
      show π / 2 - -π / 2 = π by ring] at hint2
    exact (inv_le_iff_one_le_mul₀' (pearsonIVConst_pos (by norm_num) s)).mpr
      (hint2.trans_eq (by ring))
  exact (div_eq_mul_inv (pearsonIVGamma a s) (pearsonIVGamma 1 s) ▸ mul_le_mul hγa_le hγ1_inv
    (inv_nonneg.mpr (pearsonIVConst_nonneg 1 s)) (by positivity)).trans_eq
    (by field_simp [pi_ne_zero])

/-- Asymptotic `Θ(s ^ (2 * a - 2))` growth rate of Algorithm 3 expected iterations for fixed
`a ≥ 1` and `s ≥ 1` (`main.tex:688`). -/
theorem alg3_expected_iter_asymptotic {a : ℝ} (ha : 1 ≤ a) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {s : ℝ}, 1 ≤ s →
      c₁ * s ^ (2 * a - 2) ≤
          (rejectionAcceptProb (arctanPearsonIVMeasure 1 s)
            (fun y ↦ (Real.cos y ^ 2) ^ (a - 1)) 1)⁻¹ ∧
        (rejectionAcceptProb (arctanPearsonIVMeasure 1 s)
            (fun y ↦ (Real.cos y ^ 2) ^ (a - 1)) 1)⁻¹ ≤
          c₂ * s ^ (2 * a - 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hb⟩ := pearsonIVGamma_div_one_asymptotic ha
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun {s} hs ↦ ?_⟩
  rw [alg3_expected_iter_eq ha s]
  exact hb hs

end Section6

end Papers.arxiv_2605_01586
