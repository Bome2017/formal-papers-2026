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


public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2605_01586.Defs
public import Papers.arxiv_2605_01586.SmallASym

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Counterexamples for Literal Algorithm 5 (§9)

Formalizes the counterexamples (`literalSmallA_largeS_counterexample` at `a = 1, s = 1` and
`literalSmallA_smallS_counterexample` at `a = 3 / 4, s = 0`) showing why the literal printed
acceptance conditions in Section 9 of Luc Devroye and Joe R. Hill (`arXiv:2605.01586`) require
the missing hyperbolic and trigonometric factors, under standard Lean axioms.
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal Topology

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set Filter

private lemma sym_skew_Ioo_neg_one_one (s : ℝ) {μ : Measure ℝ}
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Ioo 0 (Real.pi / 2)) :
    (skewFlipKernel s ∘ₘ (symSignArctanKernel ∘ₘ μ)) (Set.Ioo (-1 : ℝ) 1) =
      μ (Set.Ioo (Real.pi / 4) (Real.pi / 2)) := by
  rw [Measure.bind_apply measurableSet_Ioo (skewFlipKernel s).measurable.aemeasurable,
    Measure.lintegral_bind symSignArctanKernel.measurable.aemeasurable
      ((skewFlipKernel s).measurable_coe measurableSet_Ioo).aemeasurable]
  have hskew : ∀ x : ℝ, skewFlipKernel s x (Set.Ioo (-1 : ℝ) 1) =
      (Set.Ioo (-1 : ℝ) 1).indicator 1 x := fun x ↦ by
    rw [skewFlipKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioo, Measure.dirac_apply' _ measurableSet_Ioo]
    have hneg : -x ∈ Set.Ioo (-1 : ℝ) 1 ↔ x ∈ Set.Ioo (-1 : ℝ) 1 := by
      simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hneg.mpr hx), Pi.one_apply,
        Pi.one_apply, mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← add_div, div_self (by positivity), ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hneg.mp hx),
        mul_zero, mul_zero, add_zero]
  have hstep : ∀ z ∈ Set.Ioo 0 (Real.pi / 2),
      (∫⁻ x, skewFlipKernel s x (Set.Ioo (-1 : ℝ) 1) ∂symSignArctanKernel z) =
      (Set.Ioo (Real.pi / 4) (Real.pi / 2)).indicator 1 z := fun z hz ↦ by
    rw [lintegral_congr hskew, symSignArctanKernel_apply, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_one.indicator measurableSet_Ioo),
      lintegral_dirac' _ (measurable_one.indicator measurableSet_Ioo)]
    have htan_iff : Real.tan (Real.pi / 2 - z) ∈ Set.Ioo (-1 : ℝ) 1 ↔
        z ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) := by
      have hy : Real.pi / 2 - z ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
        ⟨by linarith [hz.2, Real.pi_pos], by linarith [hz.1]⟩
      constructor
      · intro ht; have hlt := Real.arctan_strictMono ht.2
        rw [Real.arctan_tan (by linarith [hy.1]) hy.2, Real.arctan_one] at hlt
        exact ⟨by linarith, hz.2⟩
      · intro hz'
        have hpos : 0 < Real.tan (Real.pi / 2 - z) :=
          Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hz'.2])
            (by linarith [hz'.1, Real.pi_pos])
        have hlt := Real.strictMonoOn_tan (a := Real.pi / 2 - z) (b := Real.pi / 4)
          ⟨by linarith [hz'.2, Real.pi_pos], by linarith [hz'.1, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hz'.1])
        rw [Real.tan_pi_div_four] at hlt; exact ⟨by linarith, hlt⟩
    have hneg_iff : -Real.tan (Real.pi / 2 - z) ∈ Set.Ioo (-1 : ℝ) 1 ↔
        z ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) := by
      rw [← htan_iff]; simp only [Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hz' : z ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2)
    · rw [Set.indicator_of_mem (htan_iff.mpr hz'), Set.indicator_of_mem (hneg_iff.mpr hz'),
        Set.indicator_of_mem hz']
      simp only [Pi.one_apply, smul_eq_mul, mul_one, ENNReal.add_halves]
    · rw [Set.indicator_of_notMem (mt htan_iff.mp hz'),
        Set.indicator_of_notMem (mt hneg_iff.mp hz'), Set.indicator_of_notMem hz']
      simp only [smul_eq_mul, mul_zero, add_zero]
  rw [lintegral_congr_ae (hμ.mono hstep), lintegral_indicator measurableSet_Ioo]
  simp only [Pi.one_apply, setLIntegral_one]

/-- Counterexample showing the literal Algorithm 5 (`s ≥ 1`) acceptance test omits the
`(1 + exp (-2 * s * (π / 2 - z))) / 2` factor (`a = 1, s = 1`, `main.tex:1023, 1083`). -/
theorem literalSmallA_largeS_counterexample :
    (skewFlipKernel 1 ∘ₘ (symSignArctanKernel ∘ₘ
      rejectionAcceptedLaw (gammaMeasure (2 * (1 : ℝ) - 1) 1)
        (Set.indicator (Set.Ioo 0 (Real.pi / 2))
          fun z ↦ (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - (1 : ℝ)))) 1)) ≠
      pearsonIVLaw 1 1 := by
  intro heq
  set ν := gammaMeasure (2 * (1 : ℝ) - 1) 1
  set D : ℝ → ℝ := Set.indicator (Set.Ioo 0 (Real.pi / 2))
    fun z ↦ (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - (1 : ℝ)))
  have hD_eq : D = (Set.Ioo 0 (Real.pi / 2)).indicator (fun _ ↦ (1 : ℝ)) :=
    funext fun z ↦ by dsimp [D]; simp only [sub_self, mul_zero, Real.rpow_zero]
  have h1mE : 0 < 1 - Real.exp (-(Real.pi / 2)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
  set q : ℝ → ℝ := (Set.Ioo 0 (Real.pi / 2)).indicator
    (fun z ↦ (1 - Real.exp (-(Real.pi / 2)))⁻¹ * Real.exp (-z))
  have hq_nn : ∀ z, 0 ≤ q z := fun z ↦ by
    dsimp [q]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz]; positivity
    · rw [Set.indicator_of_notMem hz]
  have hq_meas : Measurable q := (by fun_prop : Measurable fun z ↦
    (1 - Real.exp (-(Real.pi / 2)))⁻¹ * Real.exp (-z)).indicator measurableSet_Ioo
  have hq_int : Integrable q :=
    ((by fun_prop : ContinuousOn (fun z : ℝ ↦ (1 - Real.exp (-(Real.pi / 2)))⁻¹ * Real.exp (-z))
      (Set.Icc 0 (Real.pi / 2))).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hint_exp_neg : ∀ a b : ℝ, ∫ z in a..b, Real.exp (-z) = Real.exp (-a) - Real.exp (-b) :=
    fun a b ↦ by rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp]
  have hq_one : ∫ z, q z = 1 := by
    dsimp [q]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
      hint_exp_neg, neg_zero, Real.exp_zero]; field_simp [h1mE.ne']
  have hν_eq : ν = volume.withDensity (fun z ↦ ENNReal.ofReal (gammaPDFReal 1 1 z)) := by
    dsimp [ν]; rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num]
    exact TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal 1 1
  have hacc : rejectionAcceptedLaw ν D 1 = volume.withDensity (fun z ↦ ENNReal.ofReal (q z)) := by
    have : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (gammaPDFReal 1 1 z)) :=
      (TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal 1 1) ▸
        ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
    rw [hν_eq]
    refine (smallA_rejection_of_withDensity (p := gammaPDFReal 1 1) (q := q) (D := D) (M := 1)
      (c := 1 - Real.exp (-(Real.pi / 2)))
      (fun x ↦ gammaPDFReal_nonneg zero_lt_one zero_lt_one x) (measurable_gammaPDFReal 1 1)
      hq_nn hq_meas hq_int hq_one (hD_eq ▸ measurable_const.indicator measurableSet_Ioo)
      (fun z ↦ by rw [hD_eq]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2) <;> simp [hz])
      zero_lt_one
      (fun z ↦ by rw [hD_eq]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2) <;> simp [hz])
      h1mE ?_).1
    refine ae_of_all _ fun z ↦ ?_; rw [hD_eq]; dsimp [q]
    by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_one,
        TauCeti.Probability.gammaPDFReal_of_nonneg hz.1.le]
      simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul, mul_one]
      field_simp [h1mE.ne']
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero, mul_zero]
  have hval := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioo (-1 : ℝ) 1)) heq
  rw [hacc, ← reconstruct_pearsonIVLaw (by norm_num : (1 / 2 : ℝ) < 1) 1] at hval
  have hq_ae : ∀ᵐ z ∂volume.withDensity (fun z ↦ ENNReal.ofReal (q z)),
      z ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ae_iff.mpr ?_; change (volume.withDensity _) (Set.Ioo 0 (Real.pi / 2))ᶜ = 0
    rw [withDensity_apply _ measurableSet_Ioo.compl]
    exact setLIntegral_eq_zero measurableSet_Ioo.compl fun z hz ↦ by
      dsimp [q]; rw [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  have hs_ae : ∀ᵐ z ∂smallASymMeasure 1 1, z ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ae_iff.mpr ?_; change smallASymMeasure 1 1 (Set.Ioo 0 (Real.pi / 2))ᶜ = 0
    rw [smallASymMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
    exact setLIntegral_eq_zero measurableSet_Ioo.compl fun z hz ↦ by
      rw [smallASymPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz, ENNReal.ofReal_zero]
      rfl
  rw [sym_skew_Ioo_neg_one_one 1 hq_ae, sym_skew_Ioo_neg_one_one 1 hs_ae,
    withDensity_apply _ measurableSet_Ioo, smallASymMeasure_def,
    withDensity_apply _ measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn (ae_of_all _ hq_nn),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_smallASymPDFReal 1 1).integrableOn
      (ae_of_all _ (smallASymPDFReal_nonneg 1 1))] at hval
  have hE4_pos : 0 < Real.exp (Real.pi / 4) := Real.exp_pos _
  have hE4_gt1 : 1 < Real.exp (Real.pi / 4) := Real.one_lt_exp_iff.mpr (by positivity)
  have hL : ∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), q z = (Real.exp (Real.pi / 4) + 1)⁻¹ := by
    have hL_int : ∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), q z =
        ∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2),
          (1 - Real.exp (-(Real.pi / 2)))⁻¹ * Real.exp (-z) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      dsimp [q]
      rw [Set.indicator_of_mem (show z ∈ Set.Ioo 0 (Real.pi / 2) from
        ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩)]
    rw [hL_int, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const_mul, hint_exp_neg]
    set E := Real.exp (Real.pi / 4)
    have hE_gt1 : 1 < E := hE4_gt1
    have hE_pos : 0 < E := hE4_pos
    have hsq : Real.exp (-(Real.pi / 2)) = E⁻¹ ^ 2 := by
      dsimp [E]; rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
    have hne : 1 - E⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ hE_gt1]
    rw [hsq, show Real.exp (-(Real.pi / 4)) = E⁻¹ by rw [Real.exp_neg]]
    rw [mul_comm, ← div_eq_mul_inv, div_eq_iff (by nlinarith : 1 - E⁻¹ ^ 2 ≠ 0)]
    field_simp [hE_pos.ne', show E + 1 ≠ 0 by linarith]
    ring
  have hR : ∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), smallASymPDFReal 1 1 z =
      (Real.exp (Real.pi / 4) + Real.exp (-(Real.pi / 4)))⁻¹ := by
    have hR_int : ∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), smallASymPDFReal 1 1 z =
        ∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2),
          (2 * pearsonIVGamma 1 1) * Real.cosh (Real.pi / 2 - z) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      rw [smallASymPDFReal_def, ite_eq_left_iff.mpr fun h ↦
        absurd ⟨by norm_num, ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩⟩ h]
      simp [sub_self, Real.rpow_zero]
    rw [hR_int, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left Real.cosh (Real.pi / 2),
      sub_self, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sinh x)
        (Real.continuous_cosh.intervalIntegrable _ _),
      Real.sinh_zero, sub_zero, Real.sinh_eq]
    change 2 * ProbabilityTheory.pearsonIVConst 1 1 * _ = _
    rw [ProbabilityTheory.pearsonIVConst_one_left,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
      mul_one]
    have hsq1 : Real.exp (Real.pi / 2) = Real.exp (Real.pi / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsq2 : Real.exp (-(Real.pi / 2)) = Real.exp (-(Real.pi / 4)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hdiff : Real.exp (Real.pi / 4) - Real.exp (-(Real.pi / 4)) ≠ 0 := by
      linarith [Real.exp_lt_one_iff.mpr (show -(Real.pi / 4) < 0 by linarith [Real.pi_pos])]
    rw [hsq1, hsq2]
    field_simp [show Real.exp (Real.pi / 4) ^ 2 - Real.exp (-(Real.pi / 4)) ^ 2 ≠ 0 by
      nlinarith [Real.exp_pos (-(Real.pi / 4))],
      show Real.exp (Real.pi / 4) + Real.exp (-(Real.pi / 4)) ≠ 0 by positivity]; ring
  rw [hL, hR] at hval
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hval
  have hinv := inv_injective hreal
  linarith [Real.exp_lt_one_iff.mpr (show -(Real.pi / 4) < 0 by linarith [Real.pi_pos])]

private lemma strictMonoOn_id_div_sin :
    StrictMonoOn (fun z : ℝ ↦ z / Real.sin z) (Set.Ioo 0 (Real.pi / 2)) := by
  have hsin_gt : ∀ z ∈ Set.Ioo 0 (Real.pi / 2), z * Real.cos z < Real.sin z := fun z hz ↦ by
    let φ : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
    have hd : ∀ t : ℝ, HasDerivAt φ (t * Real.sin t) t := fun t ↦ by
      convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)) using 1
      ring
    have hsm : StrictMonoOn φ (Set.Icc 0 (Real.pi / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
        (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hd t).deriv]
          exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
    have h0 := hsm ⟨le_rfl, by positivity⟩ ⟨hz.1.le, hz.2.le⟩ hz.1
    simp only [φ, Real.sin_zero, zero_mul, sub_zero] at h0; linarith
  have hd : ∀ z ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt (fun t ↦ t / Real.sin t) ((Real.sin z - z * Real.cos z) / Real.sin z ^ 2) z :=
    fun z hz ↦ by
      have hsin : Real.sin z ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])).ne'
      convert (hasDerivAt_id' z).div (Real.hasDerivAt_sin z) hsin using 1; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2))
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
  rw [interior_Ioo] at hz; rw [(hd z hz).deriv]
  exact div_pos (by linarith [hsin_gt z hz])
    (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])))

/-- Counterexample showing the literal Algorithm 5 (`0 ≤ s ≤ 1`) acceptance test omits the
trigonometric Jacobian factor (`a = 3 / 4, s = 0`, `main.tex:1067, 1088`). -/
theorem literalSmallA_smallS_counterexample :
    (skewFlipKernel 0 ∘ₘ (symSignArctanKernel ∘ₘ
      rejectionAcceptedLaw ((TauCeti.Probability.uniformMeasure 0 1).map
          fun v : ℝ ↦ v ^ (1 / (2 * (3 / 4 : ℝ) - 1)) * (Real.pi / 2))
        (Set.indicator (Set.Ioo 0 (Real.pi / 2)) fun z ↦ Real.exp (-(0 : ℝ) * z)) 1)) ≠
      pearsonIVLaw (3 / 4) 0 := by
  intro heq
  set ν := (TauCeti.Probability.uniformMeasure 0 1).map
    fun v : ℝ ↦ v ^ (1 / (2 * (3 / 4 : ℝ) - 1)) * (Real.pi / 2)
  set D : ℝ → ℝ := Set.indicator (Set.Ioo 0 (Real.pi / 2)) fun z ↦ Real.exp (-(0 : ℝ) * z)
  have hD_eq : D = (Set.Ioo 0 (Real.pi / 2)).indicator (fun _ ↦ (1 : ℝ)) :=
    funext fun z ↦ by dsimp [D]; simp only [neg_zero, zero_mul, Real.exp_zero]
  have ha12 : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hν_dens : ν = volume.withDensity (fun z ↦ ENNReal.ofReal
      ((Set.Ioo 0 (Real.pi / 2)).indicator
        (fun z ↦ (2 * (3 / 4 : ℝ) - 1) / (Real.pi / 2) ^ (2 * (3 / 4 : ℝ) - 1) *
          z ^ (2 * (3 / 4 : ℝ) - 2)) z)) := uniform_rpow_map_eq_withDensity ha12
  have hν_ae : ∀ᵐ z ∂ν, z ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ae_iff.mpr ?_; change ν (Set.Ioo 0 (Real.pi / 2))ᶜ = 0
    rw [hν_dens, withDensity_apply _ measurableSet_Ioo.compl]
    exact setLIntegral_eq_zero measurableSet_Ioo.compl fun z hz ↦ by
      rw [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]; rfl
  have hacc : rejectionAcceptedLaw ν D 1 = ν := by
    have hAE : IsAERejectionEnvelope ν D 1 :=
      ⟨zero_lt_one, ae_of_all _ fun z ↦ by
        rw [hD_eq]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2) <;> simp [hz]⟩
    rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure
      (hD_eq ▸ measurable_const.indicator measurableSet_Ioo) hAE]
    have hsupp : ∀ᵐ z ∂ν, ENNReal.ofReal |D z| = 1 :=
      hν_ae.mono fun z hz ↦ by rw [hD_eq, Set.indicator_of_mem hz, abs_one, ENNReal.ofReal_one]
    have hφ_meas : Measurable (fun v : ℝ ↦ v ^ (1 / (2 * (3 / 4 : ℝ) - 1)) * (Real.pi / 2)) := by
      fun_prop
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply hφ_meas .univ, Set.preimage_univ, measure_univ]⟩
    ext A hA
    rw [rejectionTargetMeasure_apply ν D hA, lintegral_congr_ae hsupp, lintegral_one, measure_univ,
      inv_one, one_mul, lintegral_congr_ae (ae_restrict_of_ae hsupp), setLIntegral_one]
  have hsmall_ae : ∀ᵐ z ∂smallASymMeasure (3 / 4) 0, z ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ae_iff.mpr ?_; change smallASymMeasure (3 / 4) 0 (Set.Ioo 0 (Real.pi / 2))ᶜ = 0
    rw [smallASymMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
    exact setLIntegral_eq_zero measurableSet_Ioo.compl fun z hz ↦ by
      rw [smallASymPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz, ENNReal.ofReal_zero]
      rfl
  have hval := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioo (-1 : ℝ) 1)) heq
  rw [hacc, ← reconstruct_pearsonIVLaw ha12 0, sym_skew_Ioo_neg_one_one 0 hν_ae,
    sym_skew_Ioo_neg_one_one 0 hsmall_ae] at hval
  set J₁ := ∫ z in Set.Ioo 0 (Real.pi / 4), z ^ (-(1 / 2 : ℝ))
  set J₂ := ∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), z ^ (-(1 / 2 : ℝ))
  set I₁ := ∫ z in Set.Ioo 0 (Real.pi / 4), Real.sin z ^ (-(1 / 2 : ℝ))
  set I₂ := ∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), Real.sin z ^ (-(1 / 2 : ℝ))
  have hJ_int : IntegrableOn (fun z : ℝ ↦ z ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 (Real.pi / 2)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).mono_set Set.Ioo_subset_Ioc_self
  have hI_int : IntegrableOn (fun z : ℝ ↦ Real.sin z ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 (Real.pi / 2))
    := by
    have h1 : IntegrableOn (fun z ↦ (2 * pearsonIVGamma (3 / 4) 0)⁻¹ *
        smallASymPDFReal (3 / 4) 0 z) (Set.Ioo 0 (Real.pi / 2)) :=
      (integrable_smallASymPDFReal (3 / 4) 0).integrableOn.const_mul _
    refine h1.congr_fun (fun z hz ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [smallASymPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha12, hz⟩ h, zero_mul,
      Real.cosh_zero, mul_one, ← mul_assoc, ← mul_assoc,
      mul_assoc (2 * pearsonIVGamma (3 / 4) 0)⁻¹,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero
        (ProbabilityTheory.pearsonIVConst_pos ha12 0).ne'), one_mul]
    norm_num
  have hsplit_ioo : ∀ {f : ℝ → ℝ}, IntegrableOn f (Set.Ioo 0 (Real.pi / 2)) →
      ∫ z in Set.Ioo 0 (Real.pi / 2), f z =
        (∫ z in Set.Ioo 0 (Real.pi / 4), f z) + (∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), f z) :=
    fun {f} hf ↦ by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by positivity),
        ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 4)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mpr
            (hf.mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith [Real.pi_pos]))))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mpr
            (hf.mono_set (Set.Ioo_subset_Ioo (by positivity) le_rfl))),
        intervalIntegral.integral_of_le (by positivity), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hJ_tot : ∫ z in Set.Ioo 0 (Real.pi / 2), z ^ (-(1 / 2 : ℝ)) = J₁ + J₂ := hsplit_ioo hJ_int
  have hI_tot : ∫ z in Set.Ioo 0 (Real.pi / 2), Real.sin z ^ (-(1 / 2 : ℝ)) = I₁ + I₂ :=
    hsplit_ioo hI_int
  have hJ1_pos : 0 < J₁ := by
    dsimp [J₁]; rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by positivity), integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]; positivity
  have hJ2_pos : 0 < J₂ := by
    dsimp [J₂]; rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_rpow (Or.inl (by norm_num))]
    norm_num
    linarith [Real.rpow_lt_rpow (by positivity) (show Real.pi / 4 < Real.pi / 2 by
      linarith [Real.pi_pos]) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hL_eval : ν (Set.Ioo (Real.pi / 4) (Real.pi / 2)) = ENNReal.ofReal (J₂ / (J₁ + J₂)) := by
    rw [← hJ_tot, hν_dens, withDensity_apply _ measurableSet_Ioo]
    have hcoeff : (2 * (3 / 4 : ℝ) - 1) / (Real.pi / 2) ^ (2 * (3 / 4 : ℝ) - 1) =
        (∫ w in Set.Ioo 0 (Real.pi / 2), w ^ (-(1 / 2 : ℝ)))⁻¹ := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by positivity), integral_rpow (Or.inl (by norm_num))]
      norm_num [Real.zero_rpow]
    have hcg : ∫⁻ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), ENNReal.ofReal
        ((Set.Ioo 0 (Real.pi / 2)).indicator
          (fun z ↦ (2 * (3 / 4 : ℝ) - 1) / (Real.pi / 2) ^ (2 * (3 / 4 : ℝ) - 1) *
            z ^ (2 * (3 / 4 : ℝ) - 2)) z) =
        ∫⁻ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), ENNReal.ofReal
          ((∫ w in Set.Ioo 0 (Real.pi / 2), w ^ (-(1 / 2 : ℝ)))⁻¹ * z ^ (-(1 / 2 : ℝ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      rw [Set.indicator_of_mem (show z ∈ Set.Ioo 0 (Real.pi / 2) from
        ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩), hcoeff]; norm_num
    rw [hcg, ← ofReal_integral_eq_lintegral_ofReal
        ((hJ_int.mono_set (Set.Ioo_subset_Ioo (by positivity) le_rfl)).const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦
          mul_nonneg (inv_nonneg.mpr (by linarith [hJ_tot]))
            (Real.rpow_nonneg (by linarith [hz.1, Real.pi_pos]) _)),
      integral_const_mul, inv_mul_eq_div]
  have hR_eval : smallASymMeasure (3 / 4) 0 (Set.Ioo (Real.pi / 4) (Real.pi / 2)) =
      ENNReal.ofReal (I₂ / (I₁ + I₂)) := by
    rw [← hI_tot]
    have h2γ_eq : (2 * pearsonIVGamma (3 / 4) 0) *
        (∫ z in Set.Ioo 0 (Real.pi / 2), Real.sin z ^ (-(1 / 2 : ℝ))) = 1 := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
      have heq1 : (Set.Ioo 0 (Real.pi / 2)).indicator
          (fun z ↦ 2 * pearsonIVGamma (3 / 4) 0 * Real.sin z ^ (-(1 / 2 : ℝ))) =
          smallASymPDFReal (3 / 4) 0 := funext fun z ↦ by
        by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
        · rw [Set.indicator_of_mem hz, smallASymPDFReal_def,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha12, hz⟩ h, zero_mul, Real.cosh_zero, mul_one]
          norm_num
        · rw [Set.indicator_of_notMem hz, smallASymPDFReal_def,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz]
      rw [heq1, integral_smallASymPDFReal_eq_one ha12 0]
    rw [smallASymMeasure_def, withDensity_apply _ measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_smallASymPDFReal (3 / 4) 0).integrableOn
        (ae_of_all _ (smallASymPDFReal_nonneg (3 / 4) 0))]
    congr 1
    have hsub : ∫ z in Set.Ioo (Real.pi / 4) (Real.pi / 2), smallASymPDFReal (3 / 4) 0 z =
        2 * pearsonIVGamma (3 / 4) 0 * I₂ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      rw [smallASymPDFReal_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha12, ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩⟩ h,
        zero_mul, Real.cosh_zero, mul_one]; norm_num
    rw [hsub]
    have hIpos : ∫ z in Set.Ioo 0 (Real.pi / 2), Real.sin z ^ (-(1 / 2 : ℝ)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h2γ_eq; norm_num at h2γ_eq
    rw [eq_div_iff hIpos]
    calc 2 * pearsonIVGamma (3 / 4) 0 * I₂ *
          (∫ z in Set.Ioo 0 (Real.pi / 2), Real.sin z ^ (-(1 / 2 : ℝ)))
        = I₂ * ((2 * pearsonIVGamma (3 / 4) 0) *
            (∫ z in Set.Ioo 0 (Real.pi / 2), Real.sin z ^ (-(1 / 2 : ℝ)))) := by ring
      _ = I₂ := by rw [h2γ_eq, mul_one]
  rw [hL_eval, hR_eval] at hval
  set M := ((Real.pi / 4) / Real.sin (Real.pi / 4)) ^ (1 / 2 : ℝ)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos
    (div_pos (by positivity)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))) _
  have hratio_eq : ∀ z ∈ Set.Ioo 0 (Real.pi / 2),
      Real.sin z ^ (-(1 / 2 : ℝ)) = (z / Real.sin z) ^ (1 / 2 : ℝ) * z ^ (-(1 / 2 : ℝ)) :=
    fun z hz ↦ by
      have hsin : 0 < Real.sin z :=
        Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])
      rw [Real.div_rpow hz.1.le hsin.le, div_mul_eq_mul_div, ← Real.rpow_add hz.1,
        add_neg_cancel, Real.rpow_zero, Real.rpow_neg hsin.le, ← one_div]
  have hI1_lt : I₁ < M * J₁ := by
    rw [← integral_const_mul]
    have hle : ∀ z ∈ Set.Ioo 0 (Real.pi / 4),
        Real.sin z ^ (-(1 / 2 : ℝ)) ≤ M * z ^ (-(1 / 2 : ℝ)) := fun z hz ↦ by
      have hz0 : 0 < z := hz.1
      have hsin : 0 < Real.sin z :=
        Real.sin_pos_of_pos_of_lt_pi hz0 (by linarith [hz.2, Real.pi_pos])
      rw [hratio_eq z ⟨hz0, by linarith [hz.2, Real.pi_pos]⟩]
      have hpos_z : 0 ≤ z / Real.sin z := div_nonneg hz0.le hsin.le
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos_z
        (strictMonoOn_id_div_sin ⟨hz0, by linarith [hz.2, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hz.2).le (by norm_num))
        (Real.rpow_nonneg hz0.le _)
    have hgap : Real.sin (Real.pi / 7) ^ (-(1 / 2 : ℝ)) < M * (Real.pi / 7) ^ (-(1 / 2 : ℝ)) := by
      have hz0 : 0 < Real.pi / 7 := by positivity
      have hsin : 0 < Real.sin (Real.pi / 7) :=
        Real.sin_pos_of_pos_of_lt_pi hz0 (by linarith [Real.pi_pos])
      rw [hratio_eq (Real.pi / 7) ⟨hz0, by linarith [Real.pi_pos]⟩]
      exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (by positivity)
        (strictMonoOn_id_div_sin ⟨hz0, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])) (by norm_num))
        (Real.rpow_pos_of_pos hz0 _)
    have hpos_sub : 0 < ∫ z in Set.Ioo (Real.pi / 8) (Real.pi / 6),
        (M * z ^ (-(1 / 2 : ℝ)) - Real.sin z ^ (-(1 / 2 : ℝ))) := by
      have hcont : ContinuousOn (fun z : ℝ ↦ M * z ^ (-(1 / 2 : ℝ)) - Real.sin z ^ (-(1 / 2 : ℝ)))
          (Set.Icc (Real.pi / 8) (Real.pi / 6)) :=
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
          Or.inl (show z ≠ 0 by linarith [hz.1, Real.pi_pos]))).sub
        (ContinuousOn.rpow_const Real.continuous_sin.continuousOn fun z hz ↦ Or.inl
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hz.1, Real.pi_pos])
            (by linarith [hz.2, Real.pi_pos])).ne')
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith [Real.pi_pos]) continuousOn_const hcont
        (fun z hz ↦ sub_nonneg.mpr (hle z ⟨by linarith [hz.1, Real.pi_pos], by linarith [hz.2,
          Real.pi_pos]⟩))
        ⟨Real.pi / 7, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, sub_pos.mpr hgap⟩
    have hsub_le := setIntegral_mono_set (s := Set.Ioo (Real.pi / 8) (Real.pi / 6))
      (t := Set.Ioo 0 (Real.pi / 4))
      (((hJ_int.mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith [Real.pi_pos]))).const_mul M).sub
        (hI_int.mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith [Real.pi_pos]))))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ sub_nonneg.mpr (hle z hz))
      (Eventually.of_forall (Set.Ioo_subset_Ioo (by positivity) (by linarith [Real.pi_pos])))
    dsimp only [Pi.sub_apply] at hsub_le
    rw [integral_sub
      ((hJ_int.mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith [Real.pi_pos]))).const_mul M)
      (hI_int.mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith [Real.pi_pos])))] at hsub_le
    linarith
  have hI2_ge : M * J₂ ≤ I₂ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((hJ_int.mono_set (Set.Ioo_subset_Ioo (by positivity) le_rfl)).const_mul M)
      (hI_int.mono_set (Set.Ioo_subset_Ioo (by positivity) le_rfl)) measurableSet_Ioo fun z hz ↦ ?_
    have hz0 : 0 < z := by linarith [hz.1, Real.pi_pos]
    rw [hratio_eq z ⟨hz0, hz.2⟩]
    have hpos_pi : 0 ≤ (Real.pi / 4) / Real.sin (Real.pi / 4) :=
      div_nonneg (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos_pi
      (strictMonoOn_id_div_sin ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨hz0, hz.2⟩ hz.1).le
      (by norm_num)) (Real.rpow_nonneg hz0.le _)
  have hI1_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioo fun z hz ↦
    Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])).le _
  have hI2_pos : 0 < I₂ := lt_of_lt_of_le (mul_pos hM_pos hJ2_pos) hI2_ge
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg hJ2_pos.le (by linarith))
    (div_nonneg hI2_pos.le (by linarith))).mp hval
  rw [div_eq_div_iff (by linarith) (by linarith)] at hreal
  nlinarith [hI1_lt, hI2_ge, hJ1_pos, hJ2_pos]


end Papers.arxiv_2605_01586
