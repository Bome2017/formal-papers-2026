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
public import Papers.arxiv_2605_01586.GammaBounds
public import Papers.arxiv_2605_01586.SmallACounterexamples
public import Papers.arxiv_2605_01586.SmallASym

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Repaired Algorithm 5 (`small-a`) Exactness and Uniform Time Bounds (§9)

Formalizes exactness (`repairedSmallA_largeS_exact`, `repairedSmallA_smallS_exact`) and uniform
expected-iteration bounds (`repairedSmallA_largeS_expected_iter_le`,
`repairedSmallA_smallS_expected_iter_le`) for the repaired Section 9 generator of Luc Devroye
and Joe R. Hill (`arXiv:2605.01586`), while re-exporting `GammaBounds`, `SmallASym`, and
`SmallACounterexamples`, under standard Lean axioms.
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal Topology

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set Filter

private lemma cosh_factor_eq_exp_mul (s z : ℝ) :
    Real.exp (-s * z) * ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) =
      Real.exp (-s * Real.pi / 2) * Real.cosh (s * (Real.pi / 2 - z)) := by
  rw [Real.cosh_eq, mul_div_assoc', mul_add, mul_one, ← Real.exp_add, mul_div_assoc',
    mul_add, ← Real.exp_add, ← Real.exp_add]
  congr 2 <;> congr 1 <;> ring

private lemma smallAAcceptRatioLargeS_mem_Icc {a : ℝ} (ha1 : a ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) {z : ℝ} (hz : z ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 ≤ smallAAcceptRatioLargeS a s z ∧ smallAAcceptRatioLargeS a s z ≤ 1 := by
  rw [smallAAcceptRatioLargeS_def]
  have hz0 : 0 < z := hz.1
  have hsin : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz0 (by linarith [hz.2, Real.pi_pos])
  have h1_le : (1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2 ≤ 1 := by
    linarith [Real.exp_le_one_iff.mpr (show -2 * s * (Real.pi / 2 - z) ≤ 0 by nlinarith [hz.2])]
  have hjordan : 2 * z / (Real.pi * Real.sin z) ≤ 1 := by
    rw [div_le_one (mul_pos Real.pi_pos hsin)]
    have hmul := mul_le_mul_of_nonneg_left (Real.mul_le_sin hz0.le hz.2.le) Real.pi_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero] at hmul
  have h2_nn : 0 ≤ (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) :=
    Real.rpow_nonneg (div_nonneg (by positivity) (mul_pos Real.pi_pos hsin).le) _
  have h2_le : (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (by positivity) (mul_pos Real.pi_pos hsin).le)
      hjordan (by linarith)
  exact ⟨mul_nonneg (by positivity) h2_nn,
    (mul_le_mul h1_le h2_le h2_nn zero_le_one).trans_eq (mul_one 1)⟩

/-- Exactness of repaired Algorithm 5 in the `s ≥ 1` branch (`main.tex:1012-1025, 1080-1083`). -/
theorem repairedSmallA_largeS_exact {a : ℝ} (ha : 1 / 2 < a) (ha1 : a ≤ 1) {s : ℝ} (hs : 1 ≤ s) :
    rejectionAcceptedLaw (gammaMeasure (2 * a - 1) s)
        (Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioLargeS a s)) 1 =
      smallASymMeasure a s := by
  have h2a : 0 < 2 * a - 1 := by linarith
  have hs0 : 0 < s := by linarith
  set D : ℝ → ℝ := (Set.Ioo 0 (Real.pi / 2)).indicator (smallAAcceptRatioLargeS a s)
  set c : ℝ := s ^ (2 * a - 1) * (2 / Real.pi) ^ (2 * (1 - a)) * Real.exp (-s * Real.pi / 2) /
    (2 * pearsonIVGamma a s * Real.Gamma (2 * a - 1))
  have hc_pos : 0 < c := by
    have := ProbabilityTheory.pearsonIVConst_pos ha s
    have := Real.Gamma_pos_of_pos h2a; positivity
  have hD_meas : Measurable D := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    rw [show smallAAcceptRatioLargeS a s = fun z ↦
      ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) *
        (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) from
      funext (smallAAcceptRatioLargeS_def a s)]; fun_prop
  have hD_bounds : ∀ z, 0 ≤ D z ∧ D z ≤ 1 := fun z ↦ by
    dsimp [D]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz]; exact smallAAcceptRatioLargeS_mem_Icc ha1 hs0.le hz
    · rw [Set.indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩
  have hγ_eq := TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal (2 * a - 1) s
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal (2 * a -
    1) s x)) :=
    hγ_eq ▸ ProbabilityTheory.isProbabilityMeasure_gammaMeasure h2a hs0
  rw [hγ_eq, smallASymMeasure_def]
  refine (smallA_rejection_of_withDensity (p := gammaPDFReal (2 * a - 1) s)
    (q := smallASymPDFReal a s) (D := D) (M := 1) (c := c)
    (fun x ↦ gammaPDFReal_nonneg h2a hs0 x) (measurable_gammaPDFReal (2 * a - 1) s)
    (smallASymPDFReal_nonneg a s) (measurable_smallASymPDFReal a s)
    (integrable_smallASymPDFReal a s) (integral_smallASymPDFReal_eq_one ha s)
    hD_meas (fun z ↦ (hD_bounds z).1) zero_lt_one (fun z ↦ (hD_bounds z).2) hc_pos ?_).1
  refine ae_of_all _ fun z ↦ ?_; dsimp [D]
  by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
  · rw [Set.indicator_of_mem hz, TauCeti.Probability.gammaPDFReal_of_nonneg hz.1.le,
      smallAAcceptRatioLargeS_def, smallASymPDFReal_def,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hz⟩ h]
    have hz0 : 0 < z := hz.1
    have hsin : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz0 (by linarith [hz.2, Real.pi_pos])
    have hrpow : z ^ (2 * a - 1 - 1) * (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) =
        (2 / Real.pi) ^ (2 * (1 - a)) * Real.sin z ^ (2 * (a - 1)) := by
      rw [show 2 * z / (Real.pi * Real.sin z) = (2 / Real.pi) * z / Real.sin z by ring,
        Real.div_rpow (by positivity) hsin.le, Real.mul_rpow (by positivity) hz0.le,
        mul_div_assoc', ← mul_assoc, mul_comm (z ^ (2 * a - 1 - 1)), mul_assoc,
        ← Real.rpow_add hz0, show 2 * a - 1 - 1 + 2 * (1 - a) = 0 by ring, Real.rpow_zero,
        mul_one, div_eq_mul_inv, ← Real.rpow_neg hsin.le,
        show -(2 * (1 - a)) = 2 * (a - 1) by ring]
    calc s ^ (2 * a - 1) / Real.Gamma (2 * a - 1) * z ^ (2 * a - 1 - 1) * Real.exp (-(s * z)) *
          ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2 *
            (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)))
        = s ^ (2 * a - 1) / Real.Gamma (2 * a - 1) *
            (Real.exp (-s * z) * ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2)) *
            (z ^ (2 * a - 1 - 1) * (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a))) := by
          rw [neg_mul]
          ring_nf
      _ = c * (2 * pearsonIVGamma a s * Real.cosh (s * (Real.pi / 2 - z)) *
            Real.sin z ^ (2 * (a - 1))) := by
          rw [cosh_factor_eq_exp_mul, hrpow]; dsimp [c]
          have hγ_ne : pearsonIVGamma a s ≠ 0 := (ProbabilityTheory.pearsonIVConst_pos ha s).ne'
          field_simp [hγ_ne, (Real.Gamma_pos_of_pos h2a).ne']
  · rw [Set.indicator_of_notMem hz, smallASymPDFReal_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz, mul_zero, mul_zero]

/-- Uniform expected-iteration bound `(π ^ 2) / (π - 2)` for repaired Algorithm 5 (`s ≥ 1`,
`main.tex:1026-1042`). -/
theorem repairedSmallA_largeS_expected_iter_le {a : ℝ} (ha : 1 / 2 < a) (ha1 : a ≤ 1)
    {s : ℝ} (hs : 1 ≤ s) :
    (rejectionAcceptProb (gammaMeasure (2 * a - 1) s)
        (Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioLargeS a s)) 1)⁻¹ ≤
      Real.pi ^ 2 / (Real.pi - 2) := by
  have h2a : 0 < 2 * a - 1 := by linarith
  have hs0 : 0 < s := by linarith
  set ν := gammaMeasure (2 * a - 1) s
  have : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasure_gammaMeasure h2a hs0
  set D : ℝ → ℝ := (Set.Ioo 0 (Real.pi / 2)).indicator (smallAAcceptRatioLargeS a s)
  have hD_meas : Measurable D := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    rw [show smallAAcceptRatioLargeS a s = fun z ↦
      ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) *
        (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) from
      funext (smallAAcceptRatioLargeS_def a s)]; fun_prop
  have hD_bounds : ∀ z, 0 ≤ D z ∧ D z ≤ 1 := fun z ↦ by
    dsimp [D]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz]; exact smallAAcceptRatioLargeS_mem_Icc ha1 hs0.le hz
    · rw [Set.indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩
  have hAE : IsAERejectionEnvelope ν D 1 :=
    ⟨zero_lt_one, ae_of_all _ fun z ↦ by rw [abs_of_nonneg (hD_bounds z).1]; exact (hD_bounds z).2⟩
  have hD_ge : ∀ z, (Set.Ioo 0 (Real.pi / 2)).indicator (fun _ ↦ (1 / Real.pi : ℝ)) z ≤ |D z| :=
    fun z ↦ by
      rw [abs_of_nonneg (hD_bounds z).1]; dsimp [D]
      by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, smallAAcceptRatioLargeS_def]
        have hz0 : 0 < z := hz.1
        have hsin : 0 < Real.sin z :=
          Real.sin_pos_of_pos_of_lt_pi hz0 (by linarith [hz.2, Real.pi_pos])
        have h1 : (1 / 2 : ℝ) ≤ (1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2 := by
          linarith [Real.exp_pos (-2 * s * (Real.pi / 2 - z))]
        have hjordan : 2 * z / (Real.pi * Real.sin z) ≤ 1 := by
          rw [div_le_one (mul_pos Real.pi_pos hsin)]
          have hmul := mul_le_mul_of_nonneg_left (Real.mul_le_sin hz0.le hz.2.le) Real.pi_pos.le
          rwa [← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero] at hmul
        have h2pi_le : 2 / Real.pi ≤ 2 * z / (Real.pi * Real.sin z) := by
          rw [div_le_div_iff₀ Real.pi_pos (mul_pos Real.pi_pos hsin)]
          nlinarith [Real.sin_le hz0.le, Real.pi_pos]
        have hrpow_ge : 2 / Real.pi ≤ (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) :=
          h2pi_le.trans ((Real.rpow_one _).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_ge (by positivity) hjordan (by linarith)))
        calc 1 / Real.pi = (1 / 2) * (2 / Real.pi) := by ring
          _ ≤ ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) *
                (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) :=
              mul_le_mul h1 hrpow_ge (by positivity) (by positivity)
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  have hprob_ge : (1 / Real.pi) * ν.real (Set.Ioo 0 (Real.pi / 2)) ≤ rejectionAcceptProb ν D 1 := by
    rw [rejectionAcceptProb_eq hD_meas hAE, inv_one, one_mul]
    have hmono := integral_mono ((integrable_const _).indicator measurableSet_Ioo)
      (integrable_abs_of_isAERejectionEnvelope hD_meas hAE) hD_ge
    rwa [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_comm] at hmono
  have hmarkov : ν.real (Set.Ici (Real.pi / 2)) ≤ 2 / Real.pi := by
    have hmul := mul_meas_ge_le_integral_of_nonneg (μ := ν)
      ((TauCeti.Probability.ae_pos_gammaMeasure (2 * a - 1) s).mono fun _ h ↦ h.le)
      (by simpa using TauCeti.Probability.integrable_pow_gammaMeasure h2a hs0 1) (Real.pi / 2)
    rw [TauCeti.Probability.integral_id_gammaMeasure h2a hs0] at hmul
    have h1 : Real.pi / 2 * ν.real (Set.Ici (Real.pi / 2)) ≤ 1 :=
      hmul.trans ((div_le_one hs0).mpr (by linarith))
    rw [le_div_iff₀ Real.pi_pos]; linarith
  have hIoo_ge : (Real.pi - 2) / Real.pi ≤ ν.real (Set.Ioo 0 (Real.pi / 2)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 (Real.pi / 2) ∪ Set.Ici (Real.pi / 2) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun hx ↦ (lt_or_ge x (Real.pi / 2)).imp (fun h ↦ ⟨hx, h⟩) id,
        fun h ↦ h.elim And.left fun h' ↦ by linarith [Real.pi_pos]⟩
    have hIoi : ν.real (Set.Ioi 0) = 1 := by
      have h0 : ν (Set.Ioi 0)ᶜ = 0 :=
        ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure (2 * a - 1) s)
      have h1 : ν (Set.Ioi 0) = 1 := by
        have htot := measure_add_measure_compl (μ := ν) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
        rwa [h0, add_zero, measure_univ] at htot
      simp [Measure.real, h1]
    have hadd : ν.real (Set.Ioi 0) =
        ν.real (Set.Ioo 0 (Real.pi / 2)) + ν.real (Set.Ici (Real.pi / 2)) := by
      rw [hunion, measureReal_union (s₁ := Set.Ioo 0 (Real.pi / 2)) (s₂ := Set.Ici (Real.pi / 2))
        (Set.disjoint_left.mpr fun x h1 h2 ↦ not_le_of_gt h1.2 h2)
        measurableSet_Ici (measure_ne_top ν _) (measure_ne_top ν _)]
    have hsub : 1 - 2 / Real.pi = (Real.pi - 2) / Real.pi := by field_simp [Real.pi_ne_zero]
    linarith
  have hpi_gt : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hprob_lb : (Real.pi - 2) / Real.pi ^ 2 ≤ rejectionAcceptProb ν D 1 :=
    (show (Real.pi - 2) / Real.pi ^ 2 = (1 / Real.pi) * ((Real.pi - 2) / Real.pi) by ring) ▸
      (mul_le_mul_of_nonneg_left hIoo_ge (by positivity)).trans hprob_ge
  exact (inv_anti₀ (by positivity) hprob_lb).trans_eq (inv_div _ _)

private lemma repairedSmallA_smallS_both {a : ℝ} (ha : 1 / 2 < a) (ha1 : a ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) :
    let ν := (TauCeti.Probability.uniformMeasure 0 1).map fun v : ℝ ↦
      v ^ (1 / (2 * a - 1)) * (Real.pi / 2)
    let D := Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioSmallS a s)
    rejectionAcceptedLaw ν D 1 = smallASymMeasure a s ∧
      rejectionAcceptProb ν D 1 =
        (2 * a - 1) * Real.exp (-s * Real.pi / 2) / (Real.pi * pearsonIVGamma a s) := by
  intro ν D
  have h2a : 0 < 2 * a - 1 := by linarith
  set p : ℝ → ℝ := (Set.Ioo 0 (Real.pi / 2)).indicator
    (fun z ↦ (2 * a - 1) / (Real.pi / 2) ^ (2 * a - 1) * z ^ (2 * a - 2))
  set c : ℝ := (2 * a - 1) * Real.exp (-s * Real.pi / 2) / (Real.pi * pearsonIVGamma a s)
  have hc_pos : 0 < c := by have := ProbabilityTheory.pearsonIVConst_pos ha s; positivity
  have hν_eq : ν = volume.withDensity (fun z ↦ ENNReal.ofReal (p z)) :=
    uniform_rpow_map_eq_withDensity ha
  have hφ_meas : Measurable (fun v : ℝ ↦ v ^ (1 / (2 * a - 1)) * (Real.pi / 2)) := by fun_prop
  have : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) :=
    hν_eq ▸ ⟨by rw [Measure.map_apply hφ_meas .univ, Set.preimage_univ, measure_univ]⟩
  have hp_nn : ∀ z, 0 ≤ p z := fun z ↦ by
    dsimp [p]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz]; have hz0 : 0 ≤ z := hz.1.le; positivity
    · rw [Set.indicator_of_notMem hz]
  have hp_meas : Measurable p :=
    (by fun_prop : Measurable fun z : ℝ ↦
      (2 * a - 1) / (Real.pi / 2) ^ (2 * a - 1) * z ^ (2 * a - 2)).indicator measurableSet_Ioo
  have hD_meas : Measurable D := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    rw [show smallAAcceptRatioSmallS a s = fun z ↦
      Real.exp (-s * z) * ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) *
        (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) from
      funext (smallAAcceptRatioSmallS_def a s)]; fun_prop
  have hD_bounds : ∀ z, 0 ≤ D z ∧ D z ≤ 1 := fun z ↦ by
    dsimp [D]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz, smallAAcceptRatioSmallS_def]
      have hlarge := smallAAcceptRatioLargeS_mem_Icc ha1 hs hz
      rw [smallAAcceptRatioLargeS_def] at hlarge
      have hexp_le : Real.exp (-s * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hz.1])
      rw [mul_assoc]
      exact ⟨mul_nonneg (Real.exp_pos _).le hlarge.1,
        (mul_le_mul hexp_le hlarge.2 hlarge.1 zero_le_one).trans_eq (mul_one 1)⟩
    · rw [Set.indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩
  rw [hν_eq, smallASymMeasure_def]
  have hres := smallA_rejection_of_withDensity (p := p) (q := smallASymPDFReal a s) (D := D)
    (M := 1) (c := c) hp_nn hp_meas (smallASymPDFReal_nonneg a s)
    (measurable_smallASymPDFReal a s) (integrable_smallASymPDFReal a s)
    (integral_smallASymPDFReal_eq_one ha s) hD_meas (fun z ↦ (hD_bounds z).1) zero_lt_one
    (fun z ↦ (hD_bounds z).2) hc_pos ?_
  · simpa only [div_one] using hres
  · refine ae_of_all _ fun z ↦ ?_; dsimp [p, D]
    by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, smallAAcceptRatioSmallS_def,
        smallASymPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hz⟩ h]
      have hz0 : 0 < z := hz.1
      have hsin : 0 < Real.sin z :=
        Real.sin_pos_of_pos_of_lt_pi hz0 (by linarith [hz.2, Real.pi_pos])
      have hpi_pow : ((Real.pi / 2) ^ (2 * a - 1))⁻¹ * (2 / Real.pi) ^ (2 * (1 - a)) =
        2 / Real.pi := by
        rw [← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_add (by positivity),
          show 2 * a - 1 + 2 * (1 - a) = 1 by ring, Real.rpow_one]
      have hrpow : ((Real.pi / 2) ^ (2 * a - 1))⁻¹ * z ^ (2 * a - 2) *
          (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) =
          2 / Real.pi * Real.sin z ^ (2 * (a - 1)) := by
        rw [show 2 * z / (Real.pi * Real.sin z) = (2 / Real.pi) * z / Real.sin z by ring,
          Real.div_rpow (by positivity) hsin.le, Real.mul_rpow (by positivity) hz0.le]
        have hsin_inv : (Real.sin z ^ (2 * (1 - a)))⁻¹ = Real.sin z ^ (2 * (a - 1)) := by
          rw [← Real.rpow_neg hsin.le, show -(2 * (1 - a)) = 2 * (a - 1) by ring]
        calc ((Real.pi / 2) ^ (2 * a - 1))⁻¹ * z ^ (2 * a - 2) *
              ((2 / Real.pi) ^ (2 * (1 - a)) * z ^ (2 * (1 - a)) / Real.sin z ^ (2 * (1 - a)))
            = (((Real.pi / 2) ^ (2 * a - 1))⁻¹ * (2 / Real.pi) ^ (2 * (1 - a))) *
                (z ^ (2 * a - 2) * z ^ (2 * (1 - a))) * (Real.sin z ^ (2 * (1 - a)))⁻¹ := by
              rw [div_eq_mul_inv]; ring
          _ = 2 / Real.pi * Real.sin z ^ (2 * (a - 1)) := by
              rw [hpi_pow, ← Real.rpow_add hz0, show 2 * a - 2 + 2 * (1 - a) = 0 by ring,
                Real.rpow_zero, mul_one, hsin_inv]
      calc (2 * a - 1) / (Real.pi / 2) ^ (2 * a - 1) * z ^ (2 * a - 2) *
            (Real.exp (-s * z) * ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) *
              (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)))
          = (2 * a - 1) *
              (Real.exp (-s * z) * ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2)) *
              (((Real.pi / 2) ^ (2 * a - 1))⁻¹ * z ^ (2 * a - 2) *
                (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a))) := by ring
        _ = c * (2 * pearsonIVGamma a s * Real.cosh (s * (Real.pi / 2 - z)) *
              Real.sin z ^ (2 * (a - 1))) := by
            rw [cosh_factor_eq_exp_mul, hrpow]; dsimp [c]
            have hγ_ne : pearsonIVGamma a s ≠ 0 := (ProbabilityTheory.pearsonIVConst_pos ha s).ne'
            field_simp [hγ_ne, Real.pi_ne_zero]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, smallASymPDFReal_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz, mul_zero, mul_zero]

/-- Exactness of repaired Algorithm 5 in the `0 ≤ s` branch (`main.tex:1057-1069, 1084-1088`). -/
theorem repairedSmallA_smallS_exact {a : ℝ} (ha : 1 / 2 < a) (ha1 : a ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    rejectionAcceptedLaw
        ((TauCeti.Probability.uniformMeasure 0 1).map fun v : ℝ ↦
          v ^ (1 / (2 * a - 1)) * (Real.pi / 2))
        (Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioSmallS a s)) 1 =
      smallASymMeasure a s :=
  (repairedSmallA_smallS_both ha ha1 hs).1

/-- Uniform expected-iteration bound `(π / 2) * exp (π / 2)` for repaired Algorithm 5
(`0 ≤ s ≤ 1`, `main.tex:1070-1073`). -/
theorem repairedSmallA_smallS_expected_iter_le {a : ℝ} (ha : 1 / 2 < a) (ha1 : a ≤ 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (rejectionAcceptProb
        ((TauCeti.Probability.uniformMeasure 0 1).map fun v : ℝ ↦
          v ^ (1 / (2 * a - 1)) * (Real.pi / 2))
        (Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioSmallS a s)) 1)⁻¹ ≤
      (Real.pi / 2) * Real.exp (Real.pi / 2) := by
  have h2a : 0 < 2 * a - 1 := by linarith
  rw [(repairedSmallA_smallS_both ha ha1 hs0).2]
  have hγ_le : 2 * pearsonIVGamma a s / (2 * a - 1) ≤ 1 := by
    have hlow_int : IntegrableOn (fun z : ℝ ↦ 2 * pearsonIVGamma a s * z ^ (2 * (a - 1)))
        (Set.Ioo 0 (Real.pi / 2)) :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)).mono_set
        Set.Ioo_subset_Ioc_self)
    have hmono : ∫ z in Set.Ioo 0 (Real.pi / 2), 2 * pearsonIVGamma a s * z ^ (2 * (a - 1)) ≤
        ∫ z in Set.Ioo 0 (Real.pi / 2), smallASymPDFReal a s z := by
      refine setIntegral_mono_on hlow_int (integrable_smallASymPDFReal a s).integrableOn
        measurableSet_Ioo fun z hz ↦ ?_
      rw [smallASymPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hz⟩ h]
      have hsin : 0 < Real.sin z :=
        Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])
      have hrpow := Real.rpow_le_rpow_of_nonpos hsin (Real.sin_le hz.1.le) (by linarith : 2 * (a -
        1) ≤ 0)
      have h2γ : 0 ≤ 2 * pearsonIVGamma a s :=
        mul_nonneg zero_le_two (ProbabilityTheory.pearsonIVConst_nonneg a s)
      calc 2 * pearsonIVGamma a s * z ^ (2 * (a - 1))
          = (2 * pearsonIVGamma a s * 1) * z ^ (2 * (a - 1)) := by ring
        _ ≤ (2 * pearsonIVGamma a s * Real.cosh (s * (Real.pi / 2 - z))) *
              Real.sin z ^ (2 * (a - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.one_le_cosh _) h2γ) hrpow
              (Real.rpow_nonneg hz.1.le _) (mul_nonneg h2γ (Real.cosh_pos _).le)
    have hR : ∫ z in Set.Ioo 0 (Real.pi / 2), smallASymPDFReal a s z = 1 := by
      have heq : smallASymPDFReal a s =
        (Set.Ioo 0 (Real.pi / 2)).indicator (smallASymPDFReal a s) :=
        funext fun z ↦ by
          by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, smallASymPDFReal_def,
              ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz]
      rw [← integral_indicator measurableSet_Ioo, ← heq, integral_smallASymPDFReal_eq_one ha s]
    have hL : ∫ z in Set.Ioo 0 (Real.pi / 2), 2 * pearsonIVGamma a s * z ^ (2 * (a - 1)) =
        2 * pearsonIVGamma a s / (2 * a - 1) * (Real.pi / 2) ^ (2 * a - 1) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        show 2 * (a - 1) + 1 = 2 * a - 1 by ring, Real.zero_rpow h2a.ne', sub_zero]; ring
    have hpi_pow : 1 ≤ (Real.pi / 2) ^ (2 * a - 1) :=
      Real.one_le_rpow (by linarith [Real.pi_gt_three]) h2a.le
    rw [hL, hR] at hmono
    have h2γ_nn : 0 ≤ 2 * pearsonIVGamma a s / (2 * a - 1) :=
      div_nonneg (mul_nonneg zero_le_two (ProbabilityTheory.pearsonIVConst_nonneg a s)) h2a.le
    nlinarith
  have hinv : ((2 * a - 1) * Real.exp (-s * Real.pi / 2) / (Real.pi * pearsonIVGamma a s))⁻¹ =
      (Real.pi / 2) * (2 * pearsonIVGamma a s / (2 * a - 1)) * Real.exp (s * Real.pi / 2) := by
    rw [inv_div, show -s * Real.pi / 2 = -(s * Real.pi / 2) by ring, Real.exp_neg]
    field_simp [h2a.ne', (Real.exp_pos (s * Real.pi / 2)).ne']
  rw [hinv]
  calc (Real.pi / 2) * (2 * pearsonIVGamma a s / (2 * a - 1)) * Real.exp (s * Real.pi / 2)
      ≤ (Real.pi / 2) * 1 * Real.exp (Real.pi / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hγ_le (by positivity))
          (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (Real.exp_pos _).le (by positivity)
    _ = (Real.pi / 2) * Real.exp (Real.pi / 2) := by rw [mul_one]


end Papers.arxiv_2605_01586
