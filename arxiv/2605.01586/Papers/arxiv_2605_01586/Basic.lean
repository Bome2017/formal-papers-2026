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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Foundations of the Pearson IV Distribution, Student-t Laws, and Arctan-Mapped Density

Formalizes Sections 1, 2, 4, and 5 of Luc Devroye and Joe R. Hill, *"The Pearson IV
distribution: Random variate generation and applications"* (`arXiv:2605.01586`), under standard
Lean axioms:

* **Section 1**: Duplication formula for `pearsonIVGamma`, density normalization, probability
  measure instance, and reflection symmetry `P_{a, s} =Law -P_{a, -s}`.
* **Section 2**: Identification of rescaled Student-$t$ `T_{2a-1} / √(2a-1)` with `P_{a, 0}`,
  normal-gamma representation, beta-prime quotient, Bailey's (1994) polar generator, and explicit
  inversion laws for Cauchy (`a = 1`) and `t_2` (`a = 2`).
* **Section 4**: Mean, variance, unique global mode `s / (2a)`, first and second log-density
  derivatives, log-concavity on `[m - √(1 + m^2), m + √(1 + m^2)]`, and log-convexity outside.
* **Section 5**: Arctan-mapped density `h(y)` on `[-π / 2, π / 2]`, four antitone log-derivatives
  on `[0, π / 2)`, log-concavity for `1 ≤ a`, global mode formulas, trigamma variance identity and
  sharp bounds (plus explicit counterexample at `(a, s) = (1, 2)`), Dharmadhikari–Joag-Dev /
  Fradelizi / Ibragimov mode-variance inequalities (plus asymmetric counterexamples at `Exp(1)` and
  `(a, s) = (1, 10)`), the mode height lower bound, the skewed Cauchy quantile law, and the
  normalization integral of the Section 5 `a = 5` TikZ figure.
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal Topology

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set

/-! ### 1. The Pearson IV distribution (§1, `main.tex:231-267`) -/

section Section1

/-- Legendre duplication formula for the Pearson IV normalizing constant `γ(a, s)`
(`main.tex:243-245`). -/
theorem pearsonIVGamma_eq_duplication {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    pearsonIVGamma a s =
      ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 /
        (Real.Gamma a * Real.Gamma (a - 1 / 2) * Real.Gamma (1 / 2)) :=
  ProbabilityTheory.pearsonIVConst_eq_duplication ha s

/-- Closed-form Gamma formula for `γ(a, s)` when `1 / 2 < a` (`main.tex:245`). -/
theorem pearsonIVGamma_of_gt {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    pearsonIVGamma a s =
      4 ^ (a - 1) * ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 /
        (Real.pi * Real.Gamma (2 * a - 1)) :=
  ProbabilityTheory.pearsonIVConst_of_gt ha s

/-- Explicit formula for the Pearson IV density `f(x)` for `1 / 2 < a` (`main.tex:238-240`). -/
theorem pearsonIVDensity_of_gt {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    pearsonIVDensity a s x =
      pearsonIVGamma a s * Real.exp (s * Real.arctan x) / (1 + x ^ 2) ^ a :=
  ProbabilityTheory.pearsonIVPDFReal_of_gt ha s x

/-- The Pearson IV density integrates to `1` over `ℝ` for `1 / 2 < a`. -/
theorem integral_pearsonIVDensity_eq_one {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ∫ x, pearsonIVDensity a s x = 1 :=
  ProbabilityTheory.integral_pearsonIVPDFReal ha s

/-- For `1 / 2 < a`, `pearsonIVLaw a s` is a probability measure. -/
theorem isProbabilityMeasure_pearsonIVLaw {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    IsProbabilityMeasure (pearsonIVLaw a s) :=
  ProbabilityTheory.isProbabilityMeasure_pearsonIVMeasure ha s

/-- Negating `pearsonIVLaw a s` gives `pearsonIVLaw a (-s)` (`main.tex:250`). -/
theorem pearsonIVLaw_map_neg (a s : ℝ) :
    (pearsonIVLaw a s).map Neg.neg = pearsonIVLaw a (-s) :=
  ProbabilityTheory.pearsonIVMeasure_map_neg a s

/-- Reflection symmetry at the random-variable level: if `X ~ P_{a, s}`, then `-X ~ P_{a, -s}`
(`main.tex:250`). -/
theorem hasLaw_neg_pearsonIVLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a s : ℝ} (hX : HasLaw X (pearsonIVLaw a s) P) :
    HasLaw (-X) (pearsonIVLaw a (-s)) P :=
  HasLaw.fun_comp (Y := Neg.neg) ⟨measurable_neg.aemeasurable, pearsonIVLaw_map_neg a s⟩ hX

end Section1

/-! ### 2. Student-t distribution and polar/inversion laws (§2, `main.tex:274-313`) -/

section Section2

/-- Rescaled Student-$t$ identity `T_{2a-1} / √(2a-1) ~ P_{a, 0}` for `1 / 2 < a`
(`main.tex:284`). -/
theorem studentT_rescaled_eq_pearsonIVLaw {a : ℝ} (ha : 1 / 2 < a) :
    (TauCeti.Probability.studentTMeasure (2 * a - 1)).map
      (fun x ↦ x / Real.sqrt (2 * a - 1)) = pearsonIVLaw a 0 :=
  ProbabilityTheory.pearsonIVMeasure_zero_eq_map_studentTMeasure ha

/-- Random-variable form of `T_{2a-1} / √(2a-1) ~ P_{a, 0}` (`main.tex:284`). -/
theorem hasLaw_studentT_rescaled_pearsonIVLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} {a : ℝ} (ha : 1 / 2 < a)
    (hT : HasLaw T (TauCeti.Probability.studentTMeasure (2 * a - 1)) P) :
    HasLaw (fun ω ↦ T ω / Real.sqrt (2 * a - 1)) (pearsonIVLaw a 0) P :=
  HasLaw.fun_comp
    ⟨(measurable_id.div_const _).aemeasurable, studentT_rescaled_eq_pearsonIVLaw ha⟩ hT

/-- Normal–gamma representation of the Student-$t$ distribution: `N / √(G / (a / 2)) ~ t_a`
(`main.tex:288`). -/
theorem hasLaw_studentT_normal_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N G : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hNG : IndepFun N G P)
    (hN : HasLaw N (gaussianReal 0 1) P) (hG : HasLaw G (gammaMeasure (a / 2) 1) P) :
    HasLaw (fun ω ↦ N ω / Real.sqrt (G ω / (a / 2)))
      (TauCeti.Probability.studentTMeasure a) P :=
  ProbabilityTheory.hasLaw_studentT_of_gaussian_gamma ha hNG hN hG

/-- Rescaled normal–gamma representation of `P_{a, 0}`: `N / √(2 * G) ~ P_{a, 0}` when
`G ~ Gamma(a - 1 / 2, 1)` is independent of `N ~ N(0, 1)` (`main.tex:284, 288`). -/
theorem hasLaw_pearsonIV_zero_of_gaussian_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N G : Ω → ℝ} {a : ℝ} (ha : 1 / 2 < a) (hNG : IndepFun N G P)
    (hN : HasLaw N (gaussianReal 0 1) P) (hG : HasLaw G (gammaMeasure (a - 1 / 2) 1) P) :
    HasLaw (fun ω ↦ N ω / Real.sqrt (2 * G ω)) (pearsonIVLaw a 0) P := by
  have ha' : 0 < 2 * a - 1 := by linarith
  have hG' : HasLaw G (gammaMeasure ((2 * a - 1) / 2) 1) P := by
    rwa [show (2 * a - 1) / 2 = a - 1 / 2 by ring]
  have hP := hasLaw_studentT_rescaled_pearsonIVLaw ha (hasLaw_studentT_normal_gamma ha' hNG hN hG')
  have hposG : ∀ᵐ ω ∂P, 0 < G ω := by
    have hmeas : P (G ⁻¹' (Set.Ioi (0 : ℝ))ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hG.aemeasurable measurableSet_Ioi.compl, hG.map_eq]
      exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure (a - 1 / 2) 1)
    exact ae_iff.mpr hmeas
  refine hP.congr ?_
  filter_upwards [hposG] with ω hω
  rw [div_div, ← Real.sqrt_mul (div_nonneg hω.le (by positivity))]
  congr 2
  have h2a : (2 * a - 1) / 2 ≠ 0 := by linarith
  field_simp [h2a]

/-- Squared Student-$t$ beta-prime law: `T_a ^ 2 / a ~ BetaPrime(1 / 2, a / 2)`
(`main.tex:295-296`). -/
theorem hasLaw_studentT_sq_div_betaPrime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hT : HasLaw T (TauCeti.Probability.studentTMeasure a) P) :
    HasLaw (fun ω ↦ T ω ^ 2 / a) (TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2)) P :=
  ProbabilityTheory.hasLaw_sq_div_of_hasLaw_studentT ha hT

/-- Beta times beta-prime product law: `B_{1/2, 1/2} * H_{1, a/2} ~ BetaPrime(1 / 2, a / 2)`
(`main.tex:297`). -/
theorem hasLaw_studentT_polar_beta_betaPrime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B H : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hBH : IndepFun B H P)
    (hB : HasLaw B (betaMeasure (1 / 2) (1 / 2)) P)
    (hH : HasLaw H (TauCeti.Probability.betaPrimeMeasure 1 (a / 2)) P) :
    HasLaw (fun ω ↦ B ω * H ω) (TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2)) P :=
  ProbabilityTheory.hasLaw_mul_of_beta_half_betaPrime ha hBH hB hH

/-- Trigonometric-power representation of `T_a ^ 2 / a` (`main.tex:298`). -/
theorem hasLaw_studentT_polar_sin_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U U' : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hUU' : IndepFun U U' P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hU' : HasLaw U' (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.sin (Real.pi * U' ω) ^ 2 * (U ω ^ (-(2 / a)) - 1))
      ((TauCeti.Probability.studentTMeasure a).map (fun x : ℝ ↦ x ^ 2 / a)) P :=
  ProbabilityTheory.hasLaw_sin_pi_sq_mul_rpow_of_uniform ha hUU' hU hU'

/-- Bailey's (1994) polar method for Student-$t$ (`main.tex:304`, eq. `student`). -/
theorem hasLaw_studentT_bailey {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U U' : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hUU' : IndepFun U U' P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hU' : HasLaw U' (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.sqrt a * Real.sin (2 * Real.pi * U' ω) *
        Real.sqrt (U ω ^ (-(2 / a)) - 1))
      (TauCeti.Probability.studentTMeasure a) P :=
  ProbabilityTheory.hasLaw_studentT_bailey_polar ha hUU' hU hU'

/-- Inversion method for `t_1`: `tan (π * (U - 1 / 2)) ~ t_1` (`main.tex:309`). -/
theorem hasLaw_studentT_one_tan_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.tan (Real.pi * (U ω - 1 / 2)))
      (TauCeti.Probability.studentTMeasure 1) P :=
  ProbabilityTheory.hasLaw_studentT_one_of_uniform hU

/-- Inversion method for the standard Cauchy distribution (`main.tex:309`). -/
theorem hasLaw_cauchy_tan_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.tan (Real.pi * (U ω - 1 / 2))) (cauchyMeasure 0 1) P :=
  ProbabilityTheory.hasLaw_cauchy_of_uniform hU

/-- Closed-form CDF of the Student-$t$ distribution with 2 degrees of freedom (`main.tex:311`). -/
theorem cdf_studentT_two_eq (x : ℝ) :
    cdf (TauCeti.Probability.studentTMeasure 2) x = (1 + x / Real.sqrt (x ^ 2 + 2)) / 2 :=
  ProbabilityTheory.cdf_studentTMeasure_two x

/-- Inversion method for `t_2`: `(2 * U - 1) / √(2 * U * (1 - U)) ~ t_2` (`main.tex:311`). -/
theorem hasLaw_studentT_two_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ (2 * U ω - 1) / Real.sqrt (2 * U ω * (1 - U ω)))
      (TauCeti.Probability.studentTMeasure 2) P :=
  ProbabilityTheory.hasLaw_studentT_two_of_uniform hU

end Section2

/-! ### 3. The Pearson IV density, moments, mode, and log-concavity (§4, `main.tex:369-397`) -/

section Section4

/-- Mean of the Pearson IV distribution for `1 < a` (`main.tex:373`). -/
theorem pearsonIV_mean {a : ℝ} (ha : 1 < a) (s : ℝ) :
    ∫ x, x ∂pearsonIVLaw a s = s / (2 * (a - 1)) :=
  ProbabilityTheory.integral_id_pearsonIVMeasure ha s

/-- Variance of the Pearson IV distribution for `3 / 2 < a` (`main.tex:377`). -/
theorem pearsonIV_variance {a : ℝ} (ha : 3 / 2 < a) (s : ℝ) :
    Var[id; pearsonIVLaw a s] =
      (s ^ 2 + 4 * (a - 1) ^ 2) / (4 * (a - 1) ^ 2 * (2 * a - 3)) :=
  ProbabilityTheory.variance_id_pearsonIVMeasure ha s

/-- Mode bound for the Pearson IV density at `m = s / (2 * a)` (`main.tex:382`). -/
theorem pearsonIV_mode_le {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    pearsonIVDensity a s x ≤ pearsonIVDensity a s (s / (2 * a)) :=
  ProbabilityTheory.pearsonIVPDFReal_le_mode ha s x

/-- Uniqueness of the mode `m = s / (2 * a)` (`main.tex:380-382`). -/
theorem pearsonIV_mode_lt_of_ne {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {x : ℝ}
    (hx : x ≠ s / (2 * a)) :
    pearsonIVDensity a s x < pearsonIVDensity a s (s / (2 * a)) :=
  ProbabilityTheory.pearsonIVPDFReal_lt_mode_of_ne ha s hx

/-- Explicit formula for the Pearson IV log-density (`main.tex:386`). -/
theorem log_pearsonIVDensity {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    Real.log (pearsonIVDensity a s x) =
      Real.log (pearsonIVGamma a s) + s * Real.arctan x - a * Real.log (1 + x ^ 2) :=
  ProbabilityTheory.log_pearsonIVPDFReal ha s x

/-- First derivative of the Pearson IV log-density (`main.tex:390`). -/
theorem hasDerivAt_log_pearsonIVDensity {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (pearsonIVDensity a s t))
      ((s - 2 * a * x) / (1 + x ^ 2)) x :=
  ProbabilityTheory.hasDerivAt_log_pearsonIVPDFReal ha s x

/-- Second derivative of the Pearson IV log-density (`main.tex:391`). -/
theorem hasDerivAt_deriv_log_pearsonIVDensity {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    HasDerivAt (deriv fun t ↦ Real.log (pearsonIVDensity a s t))
      ((2 * a * x ^ 2 - 2 * s * x - 2 * a) / (1 + x ^ 2) ^ 2) x :=
  ProbabilityTheory.hasDerivAt_deriv_log_pearsonIVPDFReal ha s x

/-- Log-concavity of the Pearson IV density on `{x | |x - m| ≤ √(1 + m ^ 2)}` for `m = s / (2a)`
(`main.tex:395`). -/
theorem logConcaveOn_pearsonIVDensity {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    let m := s / (2 * a)
    let D := Real.sqrt (1 + m ^ 2)
    Convex.LogConcaveOn {x : ℝ | |x - m| ≤ D} (pearsonIVDensity a s) := by
  intro m D
  have hset : {x : ℝ | |x - m| ≤ D} = Set.Icc (m - D) (m + D) := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hset]
  exact ProbabilityTheory.logConcaveOn_pearsonIVPDFReal ha s

/-- Log-convexity of the Pearson IV density on `(-∞, m - √(1 + m ^ 2)]` (`main.tex:397`). -/
theorem logConvexOn_pearsonIVDensity_Iic {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    let m := s / (2 * a)
    let D := Real.sqrt (1 + m ^ 2)
    Convex.LogConvexOn (Set.Iic (m - D)) (pearsonIVDensity a s) :=
  ProbabilityTheory.logConvexOn_pearsonIVPDFReal_Iic ha s

/-- Log-convexity of the Pearson IV density on `[m + √(1 + m ^ 2), ∞)` (`main.tex:397`). -/
theorem logConvexOn_pearsonIVDensity_Ici {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    let m := s / (2 * a)
    let D := Real.sqrt (1 + m ^ 2)
    Convex.LogConvexOn (Set.Ici (m + D)) (pearsonIVDensity a s) :=
  ProbabilityTheory.logConvexOn_pearsonIVPDFReal_Ici ha s

end Section4

/-! ### 4. The arctan-mapped density (§5, `main.tex:415-580`) -/

section Section5

private lemma arctanPearsonIVMeasure_eq_withDensity (a s : ℝ) :
    arctanPearsonIVMeasure a s =
      volume.withDensity (fun y ↦ ENNReal.ofReal (arctanPearsonIVPDFReal a s y)) := by
  change ProbabilityTheory.pearsonIVArctanMeasure a s = _
  rw [ProbabilityTheory.pearsonIVArctanMeasure_def]
  congr 1
  funext y
  exact ProbabilityTheory.pearsonIVArctanPDF_apply a s y

private lemma pearsonIVArctanPDFReal_le_arctan {a : ℝ} (ha : 1 < a) (s y : ℝ) :
    arctanPearsonIVPDFReal a s y ≤
      arctanPearsonIVPDFReal a s (Real.arctan (arctanModeSlope a s)) := by
  have ha12 : 1 / 2 < a := by linarith
  by_cases hy : |y| ≤ Real.pi / 2
  · by_cases hy0 : y ∈ Ioo (-Real.pi / 2) (Real.pi / 2)
    · set m := Real.arctan (arctanModeSlope a s)
      have hm0 : m ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan (arctanModeSlope a s)],
          Real.arctan_lt_pi_div_two _⟩
      set g : ℝ → ℝ := fun t ↦ Real.log (arctanPearsonIVPDFReal a s t)
      suffices hlog : g y ≤ g m from
        (Real.log_le_log_iff (ProbabilityTheory.pearsonIVArctanPDFReal_pos ha12 s hy0)
          (ProbabilityTheory.pearsonIVArctanPDFReal_pos ha12 s hm0)).mp hlog
      have ha2 : 0 < 2 * (a - 1) := by linarith
      have htanm : Real.tan m = s / (2 * (a - 1)) := by
        dsimp [m]
        rw [Real.tan_arctan, arctanModeSlope_def]
      rcases le_total y m with hym | hmy
      · rcases eq_or_lt_of_le hym with rfl | hlt
        · exact le_rfl
        · obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope g
            (fun t ↦ s - 2 * (a - 1) * Real.tan t) hlt
            (fun t ht ↦ (ProbabilityTheory.hasDerivAt_log_pearsonIVArctanPDFReal ha12 s
              ⟨lt_of_lt_of_le hy0.1 ht.1,
                lt_of_le_of_lt ht.2 hm0.2⟩).continuousAt.continuousWithinAt)
            (fun t ht ↦ ProbabilityTheory.hasDerivAt_log_pearsonIVArctanPDFReal ha12 s
              ⟨lt_trans hy0.1 ht.1, lt_trans ht.2 hm0.2⟩)
          have hc0 : c ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
            ⟨lt_trans hy0.1 hc.1, lt_trans hc.2 hm0.2⟩
          have htan_lt : Real.tan c < s / (2 * (a - 1)) :=
            (Real.strictMonoOn_tan (by simpa [neg_div] using hc0)
              (by simpa [neg_div] using hm0) hc.2).trans_eq htanm
          have hnum : 0 ≤ s - 2 * (a - 1) * Real.tan c := by
            linarith [(lt_div_iff₀' ha2).mp htan_lt]
          have hslope : 0 ≤ (g m - g y) / (m - y) := hcm ▸ hnum
          have hmul := mul_nonneg hslope (sub_pos.mpr hlt).le
          rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
          linarith
      · rcases eq_or_lt_of_le hmy with rfl | hlt
        · exact le_rfl
        · obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope g
            (fun t ↦ s - 2 * (a - 1) * Real.tan t) hlt
            (fun t ht ↦ (ProbabilityTheory.hasDerivAt_log_pearsonIVArctanPDFReal ha12 s
              ⟨lt_of_lt_of_le hm0.1 ht.1,
                lt_of_le_of_lt ht.2 hy0.2⟩).continuousAt.continuousWithinAt)
            (fun t ht ↦ ProbabilityTheory.hasDerivAt_log_pearsonIVArctanPDFReal ha12 s
              ⟨lt_trans hm0.1 ht.1, lt_trans ht.2 hy0.2⟩)
          have hc0 : c ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
            ⟨lt_trans hm0.1 hc.1, lt_trans hc.2 hy0.2⟩
          have htan_lt : s / (2 * (a - 1)) < Real.tan c :=
            htanm.symm.trans_lt (Real.strictMonoOn_tan (by simpa [neg_div] using hm0)
              (by simpa [neg_div] using hc0) hc.1)
          have hnum : s - 2 * (a - 1) * Real.tan c ≤ 0 := by
            linarith [(div_lt_iff₀' ha2).mp htan_lt]
          have hslope : (g y - g m) / (y - m) ≤ 0 := hcm ▸ hnum
          have hmul := mul_nonpos_of_nonpos_of_nonneg hslope (sub_pos.mpr hlt).le
          rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
          linarith
    · have hy_end : y = -Real.pi / 2 ∨ y = Real.pi / 2 := by
        rcases abs_le.mp hy with ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with h1eq | h1lt
        · left; linarith
        · right
          rcases eq_or_lt_of_le h2 with h2eq | h2lt
          · exact h2eq
          · exact absurd ⟨by linarith, h2lt⟩ hy0
      have hzero : arctanPearsonIVPDFReal a s y = 0 := by
        change ProbabilityTheory.pearsonIVArctanPDFReal a s y = 0
        rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_mem ha12 s hy]
        rcases hy_end with rfl | rfl
        · have hcos : Real.cos (-Real.pi / 2) = 0 := by
            rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
          rw [hcos, zero_pow two_ne_zero, Real.zero_rpow (by linarith), mul_zero]
        · rw [Real.cos_pi_div_two, zero_pow two_ne_zero, Real.zero_rpow (by linarith), mul_zero]
      rw [hzero]
      exact ProbabilityTheory.pearsonIVArctanPDFReal_nonneg a s _
  · change ProbabilityTheory.pearsonIVArctanPDFReal a s y ≤ _
    rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_notMem s (fun h ↦ hy h.2)]
    exact ProbabilityTheory.pearsonIVArctanPDFReal_nonneg a s _

/-- Pushforward of `pearsonIVLaw a s` under `Real.arctan` (`main.tex:417`). -/
theorem map_arctan_pearsonIVLaw {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    (pearsonIVLaw a s).map Real.arctan = arctanPearsonIVMeasure a s :=
  ProbabilityTheory.map_arctan_pearsonIVMeasure ha s

/-- First derivative of `log h` on `(-π / 2, π / 2)` (`main.tex:428`). -/
theorem hasDerivAt_log_arctanPearsonIV {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (fun t ↦ Real.log (arctanPearsonIVPDFReal a s t))
      (s - 2 * (a - 1) * Real.tan y) y :=
  ProbabilityTheory.hasDerivAt_log_pearsonIVArctanPDFReal ha s hy

/-- Second derivative of `log h` on `(-π / 2, π / 2)` (`main.tex:429`). -/
theorem hasDerivAt_deriv_log_arctanPearsonIV {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (deriv fun t ↦ Real.log (arctanPearsonIVPDFReal a s t))
      (-(2 * (a - 1) / Real.cos y ^ 2)) y :=
  ProbabilityTheory.hasDerivAt_deriv_log_pearsonIVArctanPDFReal ha s hy

/-- Third derivative of `log h` on `(-π / 2, π / 2)` (`main.tex:430`). -/
theorem hasDerivAt_deriv2_log_arctanPearsonIV {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (deriv^[2] fun t ↦ Real.log (arctanPearsonIVPDFReal a s t))
      (-(4 * (a - 1) * Real.tan y / Real.cos y ^ 2)) y :=
  ProbabilityTheory.hasDerivAt_deriv2_log_pearsonIVArctanPDFReal ha s hy

/-- Fourth derivative of `log h` on `(-π / 2, π / 2)` (`main.tex:431`). -/
theorem hasDerivAt_deriv3_log_arctanPearsonIV {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (deriv^[3] fun t ↦ Real.log (arctanPearsonIVPDFReal a s t))
      (-(4 * (a - 1) * (1 + 2 * Real.sin y ^ 2) / Real.cos y ^ 4)) y :=
  ProbabilityTheory.hasDerivAt_deriv3_log_pearsonIVArctanPDFReal ha s hy

/-- All four derivatives of `log h` are decreasing on `[0, π / 2)` for `1 ≤ a`
(`main.tex:426-432`). -/
theorem antitoneOn_derivs_log_arctanPearsonIV {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    AntitoneOn (deriv fun t ↦ Real.log (arctanPearsonIVPDFReal a s t)) (Ico 0 (Real.pi / 2)) ∧
      AntitoneOn (deriv^[2] fun t ↦ Real.log (arctanPearsonIVPDFReal a s t))
        (Ico 0 (Real.pi / 2)) ∧
      AntitoneOn (deriv^[3] fun t ↦ Real.log (arctanPearsonIVPDFReal a s t))
        (Ico 0 (Real.pi / 2)) ∧
      AntitoneOn (deriv^[4] fun t ↦ Real.log (arctanPearsonIVPDFReal a s t))
        (Ico 0 (Real.pi / 2)) :=
  ProbabilityTheory.antitoneOn_derivs_log_pearsonIVArctanPDFReal ha s

/-- Log-concavity of the arctan-mapped density `h` on `ℝ` for `1 ≤ a` (`main.tex:417`). -/
theorem logConcave_arctanPearsonIV {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    TauCeti.LogConcave (fun y ↦ ENNReal.ofReal (arctanPearsonIVPDFReal a s y)) :=
  ProbabilityTheory.logConcave_pearsonIVArctanPDFReal ha s

/-- Global mode bound `h(y) ≤ h(m)` for `1 ≤ a` (`main.tex:433-437`). -/
theorem arctanPearsonIV_le_mode {a : ℝ} (ha : 1 ≤ a) (s y : ℝ) :
    arctanPearsonIVPDFReal a s y ≤ arctanPearsonIVPDFReal a s (arctanMode a s) :=
  ProbabilityTheory.pearsonIVArctanPDFReal_le_mode ha s y

/-- Mode height formulas for `1 < a` (`main.tex:578-580`). -/
theorem arctanPearsonIV_mode_eq {a : ℝ} (ha : 1 < a) (s : ℝ) :
    let β := arctanModeSlope a s
    arctanPearsonIVPDFReal a s (arctanMode a s) =
        pearsonIVGamma a s * Real.exp (s * Real.arctan β) * (1 / (1 + β ^ 2)) ^ (a - 1) ∧
      arctanPearsonIVPDFReal a s (arctanMode a s) =
        pearsonIVGamma a s * (Real.exp (2 * β * Real.arctan β) / (1 + β ^ 2)) ^ (a - 1) := by
  intro β
  have hβ : β = s / (2 * (a - 1)) := arctanModeSlope_def a s
  have hm_eq : arctanPearsonIVPDFReal a s (arctanMode a s) =
      arctanPearsonIVPDFReal a s (Real.arctan (s / (2 * (a - 1)))) := by
    have hle := pearsonIVArctanPDFReal_le_arctan ha s (arctanMode a s)
    rw [arctanModeSlope_def] at hle
    exact le_antisymm hle (arctanPearsonIV_le_mode ha.le s _)
  have h2_raw := hm_eq.trans (ProbabilityTheory.pearsonIVArctanPDFReal_mode_eq ha s)
  have h2 : arctanPearsonIVPDFReal a s (arctanMode a s) =
      pearsonIVGamma a s * (Real.exp (2 * β * Real.arctan β) / (1 + β ^ 2)) ^ (a - 1) := by
    rw [hβ]
    exact h2_raw
  have hs : s = 2 * β * (a - 1) := by
    rw [hβ]
    have ha' : a - 1 ≠ 0 := by linarith
    field_simp [ha']
  have h1 : pearsonIVGamma a s * Real.exp (s * Real.arctan β) * (1 / (1 + β ^ 2)) ^ (a - 1) =
      pearsonIVGamma a s * (Real.exp (2 * β * Real.arctan β) / (1 + β ^ 2)) ^ (a - 1) := by
    have hb1 : 0 < 1 + β ^ 2 := by positivity
    have he1 : 0 < Real.exp (2 * β * Real.arctan β) := Real.exp_pos _
    rw [Real.div_rpow he1.le hb1.le, one_div, Real.inv_rpow hb1.le, ← Real.exp_mul,
      ← div_eq_mul_inv, mul_div_assoc]
    congr 3
    rw [hs]
    ring
  exact ⟨h2.trans h1.symm, h2⟩

/-- Mode height at `a = 1`: `h(m) = γ(1, s) * exp (|s| * π / 2)` (`main.tex:437, 561`). -/
theorem arctanPearsonIV_mode_one (s : ℝ) :
    arctanPearsonIVPDFReal 1 s (arctanMode 1 s) =
      pearsonIVGamma 1 s * Real.exp (|s| * Real.pi / 2) := by
  have ha12 : (1 / 2 : ℝ) < 1 := by norm_num
  have hle : arctanPearsonIVPDFReal 1 s (arctanMode 1 s) ≤
      pearsonIVGamma 1 s * Real.exp (|s| * Real.pi / 2) := by
    by_cases hm : |arctanMode 1 s| ≤ Real.pi / 2
    · change ProbabilityTheory.pearsonIVArctanPDFReal 1 s (arctanMode 1 s) ≤ _
      rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_mem ha12 s hm,
        sub_self, Real.rpow_zero, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (ProbabilityTheory.pearsonIVConst_nonneg 1 s)
      calc
        s * arctanMode 1 s ≤ |s * arctanMode 1 s| := le_abs_self _
        _ = |s| * |arctanMode 1 s| := abs_mul _ _
        _ ≤ |s| * (Real.pi / 2) := mul_le_mul_of_nonneg_left hm (abs_nonneg s)
        _ = |s| * Real.pi / 2 := by ring
    · change ProbabilityTheory.pearsonIVArctanPDFReal 1 s (arctanMode 1 s) ≤ _
      rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_notMem s (fun h ↦ hm h.2)]
      exact mul_nonneg (ProbabilityTheory.pearsonIVConst_nonneg 1 s) (Real.exp_pos _).le
  have hge : pearsonIVGamma 1 s * Real.exp (|s| * Real.pi / 2) ≤
      arctanPearsonIVPDFReal 1 s (arctanMode 1 s) := by
    rcases le_total 0 s with hs | hs
    · have hpi : |(Real.pi / 2 : ℝ)| ≤ Real.pi / 2 := abs_of_pos (div_pos Real.pi_pos two_pos) |>.le
      have hval : ProbabilityTheory.pearsonIVArctanPDFReal 1 s (Real.pi / 2) ≤
          arctanPearsonIVPDFReal 1 s (arctanMode 1 s) :=
        arctanPearsonIV_le_mode le_rfl s (Real.pi / 2)
      rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_mem ha12 s hpi,
        sub_self, Real.rpow_zero, mul_one] at hval
      rwa [abs_of_nonneg hs, mul_div_assoc]
    · have hpi : |(-Real.pi / 2 : ℝ)| ≤ Real.pi / 2 := by
        rw [abs_div, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos two_pos]
      have hval : ProbabilityTheory.pearsonIVArctanPDFReal 1 s (-Real.pi / 2) ≤
          arctanPearsonIVPDFReal 1 s (arctanMode 1 s) :=
        arctanPearsonIV_le_mode le_rfl s (-Real.pi / 2)
      rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_mem ha12 s hpi,
        sub_self, Real.rpow_zero, mul_one] at hval
      rwa [show |s| * Real.pi / 2 = s * (-Real.pi / 2) by rw [abs_of_nonpos hs]; ring]
  exact le_antisymm hle hge

/-- Trigamma variance formula for the arctan-mapped Pearson IV distribution (`main.tex:442`). -/
theorem arctanPearsonIV_variance_trigamma {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ((Var[id; arctanPearsonIVMeasure a s] : ℝ) : ℂ) =
      (Complex.polygamma 1 ((a : ℂ) + (s / 2 : ℝ) * Complex.I) +
        Complex.polygamma 1 ((a : ℂ) - (s / 2 : ℝ) * Complex.I)) / 4 :=
  ProbabilityTheory.variance_id_pearsonIVArctanMeasure_eq_add_conj ha s

/-- Upper variance bound `Var[id; arctan(P_{a, s})] ≤ 2(a + 1) / (s^2 + 4a^2)` for `1 / 2 < a`
(`main.tex:444`). -/
theorem arctanPearsonIV_variance_le {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    Var[id; arctanPearsonIVMeasure a s] ≤ 2 * (a + 1) / (s ^ 2 + 4 * a ^ 2) :=
  ProbabilityTheory.variance_id_pearsonIVArctanMeasure_le ha s

/-- Sharp global lower variance bound `(2a - 1) / (s^2 + 4a^2) ≤ Var[id; arctan(P_{a, s})]` for
`1 ≤ a` (`main.tex:444`). -/
theorem le_arctanPearsonIV_variance {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    (2 * a - 1) / (s ^ 2 + 4 * a ^ 2) ≤ Var[id; arctanPearsonIVMeasure a s] :=
  ProbabilityTheory.le_variance_id_pearsonIVArctanMeasure ha s

/-- Lower variance bound `2a / (s^2 + 4a^2) ≤ Var[id; arctan(P_{a, s})]` on `1 ≤ a`,
`|s| ≤ a / 2` (`main.tex:444`). -/
theorem le_arctanPearsonIV_variance_of_abs_le {a : ℝ} (ha : 1 ≤ a) {s : ℝ} (hs : |s| ≤ a / 2) :
    2 * a / (s ^ 2 + 4 * a ^ 2) ≤ Var[id; arctanPearsonIVMeasure a s] :=
  ProbabilityTheory.two_mul_div_le_variance_id_pearsonIVArctanMeasure ha hs

/-- Counterexample to the global lower bound `2a / (s^2 + 4a^2)` of `main.tex:444` at
`(a, s) = (1, 2)`. -/
theorem arctanPearsonIV_variance_one_two_counterexample :
    Var[id; arctanPearsonIVMeasure 1 2] < 2 * 1 / (2 ^ 2 + 4 * 1 ^ 2) :=
  ProbabilityTheory.variance_id_pearsonIVArctanMeasure_one_two_lt

/-- Dharmadhikari–Joag-Dev mode–variance lower bound `1 / (2e) ≤ h(m) * √Var` for `1 ≤ a`
(`main.tex:457-459`). -/
theorem arctanPearsonIV_dharmadhikari_lower {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    1 / (2 * Real.exp 1) ≤
      arctanPearsonIVPDFReal a s (arctanMode a s) *
        Real.sqrt (Var[id; arctanPearsonIVMeasure a s]) := by
  have ha12 : 1 / 2 < a := by linarith
  rw [arctanPearsonIVMeasure_eq_withDensity]
  exact ProbabilityTheory.inv_two_exp_one_le_mul_sqrt_variance_of_logConcave
    (ProbabilityTheory.pearsonIVArctanPDFReal_nonneg a s)
    (ProbabilityTheory.integrable_pearsonIVArctanPDFReal a s)
    (ProbabilityTheory.integral_pearsonIVArctanPDFReal ha12 s)
    (logConcave_arctanPearsonIV ha s)
    (arctanPearsonIV_le_mode ha s)

/-- Fradelizi mode–variance lower bound `1 / √12 ≤ h(m) * √Var` for `1 ≤ a` (`main.tex:462`). -/
theorem arctanPearsonIV_fradelizi_lower {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    1 / Real.sqrt 12 ≤
      arctanPearsonIVPDFReal a s (arctanMode a s) *
        Real.sqrt (Var[id; arctanPearsonIVMeasure a s]) := by
  have ha12 : 1 / 2 < a := by linarith
  rw [arctanPearsonIVMeasure_eq_withDensity]
  exact ProbabilityTheory.inv_sqrt_twelve_le_mul_sqrt_variance_of_logConcave
    (ProbabilityTheory.pearsonIVArctanPDFReal_nonneg a s)
    (ProbabilityTheory.integrable_pearsonIVArctanPDFReal a s)
    (ProbabilityTheory.integral_pearsonIVArctanPDFReal ha12 s)
    (logConcave_arctanPearsonIV ha s)
    (arctanPearsonIV_le_mode ha s)

/-- Ibragimov mode–variance upper bound `h(m) * √Var ≤ 1` for `1 ≤ a` (`main.tex:464`). -/
theorem arctanPearsonIV_ibragimov_upper {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    arctanPearsonIVPDFReal a s (arctanMode a s) *
        Real.sqrt (Var[id; arctanPearsonIVMeasure a s]) ≤ 1 := by
  have ha12 : 1 / 2 < a := by linarith
  rw [arctanPearsonIVMeasure_eq_withDensity]
  exact ProbabilityTheory.mul_sqrt_variance_le_one_of_logConcave
    (ProbabilityTheory.pearsonIVArctanPDFReal_nonneg a s)
    (ProbabilityTheory.integrable_pearsonIVArctanPDFReal a s)
    (ProbabilityTheory.integral_pearsonIVArctanPDFReal ha12 s)
    (logConcave_arctanPearsonIV ha s)
    (arctanMode a s)

/-- Symmetric specialization of the Fradelizi upper bound: when `s = 0` and `1 ≤ a`,
`h(m) * √Var ≤ 1 / √2` (`main.tex:462`). -/
theorem arctanPearsonIV_symmetric_mode_var_upper {a : ℝ} (ha : 1 ≤ a) :
    arctanPearsonIVPDFReal a 0 (arctanMode a 0) *
        Real.sqrt (Var[id; arctanPearsonIVMeasure a 0]) ≤ 1 / Real.sqrt 2 := by
  have ha12 : 1 / 2 < a := by linarith
  have hmode0 : arctanPearsonIVPDFReal a 0 (arctanMode a 0) = arctanPearsonIVPDFReal a 0 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha1
    · rw [arctanPearsonIV_mode_one, abs_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
      have h0 : |(0 : ℝ)| ≤ Real.pi / 2 := by rw [abs_zero]; positivity
      change _ = ProbabilityTheory.pearsonIVArctanPDFReal 1 0 0
      rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_mem ha12 0 h0]
      simp
    · have hle := pearsonIVArctanPDFReal_le_arctan ha1 0 (arctanMode a 0)
      rw [arctanModeSlope_def, zero_div, Real.arctan_zero] at hle
      exact le_antisymm hle (by simpa using arctanPearsonIV_le_mode ha 0 0)
  rw [hmode0, arctanPearsonIVMeasure_eq_withDensity]
  refine ProbabilityTheory.mul_sqrt_variance_le_inv_sqrt_two_of_logConcave_symmetric
    (ProbabilityTheory.pearsonIVArctanPDFReal_nonneg a 0)
    (ProbabilityTheory.integrable_pearsonIVArctanPDFReal a 0)
    (ProbabilityTheory.integral_pearsonIVArctanPDFReal ha12 0)
    (logConcave_arctanPearsonIV ha 0) ?_
  intro t
  simp only [zero_sub, zero_add]
  change ProbabilityTheory.pearsonIVArctanPDFReal a 0 (-t) =
    ProbabilityTheory.pearsonIVArctanPDFReal a 0 t
  rw [ProbabilityTheory.pearsonIVArctanPDFReal_def,
    ProbabilityTheory.pearsonIVArctanPDFReal_def]
  simp only [abs_neg, zero_mul, Real.cos_neg]

/-- General counterexample to the asymmetric `1 / √2` mode–variance upper bound (`main.tex:462`):
there exists a 1D log-concave probability density with `1 / √2 < f(m) * √Var`. -/
theorem fradelizi_general_logConcave_counterexample :
    ∃ (f : ℝ → ℝ) (m : ℝ), (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ (∫ x, f x = 1) ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)) ∧ (∀ x, f x ≤ f m) ∧
      1 / Real.sqrt 2 <
        f m * Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) :=
  ProbabilityTheory.exists_logConcave_mode_mul_sqrt_variance_gt_inv_sqrt_two

/-- The standard exponential density `Exp(1)` satisfies `f(0) * √Var = 1 > 1 / √2`. -/
theorem exponentialPDFReal_one_mode_mul_sqrt_variance :
    (∀ x : ℝ, 0 ≤ exponentialPDFReal 1 x) ∧
    Integrable (exponentialPDFReal 1) volume ∧
    (∫ x : ℝ, exponentialPDFReal 1 x = 1) ∧
    TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) ∧
    (∀ x : ℝ, exponentialPDFReal 1 x ≤ exponentialPDFReal 1 0) ∧
    exponentialPDFReal 1 0 *
      Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal 1 x))) =
      1 :=
  ProbabilityTheory.exponentialPDFReal_one_mode_mul_sqrt_variance

/-- Concrete Pearson IV counterexample to the asymmetric `1 / √2` bound in `main.tex:462`:
at `(a, s) = (1, 10)`, `1 / √2 < h(m) * √Var`. -/
theorem arctanPearsonIV_fradelizi_counterexample :
    1 / Real.sqrt 2 <
      arctanPearsonIVPDFReal 1 10 (arctanMode 1 10) *
        Real.sqrt (Var[id; arctanPearsonIVMeasure 1 10]) := by
  have hmode : 10 < arctanPearsonIVPDFReal 1 10 (arctanMode 1 10) := by
    rw [arctanPearsonIV_mode_one, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    change 10 < ProbabilityTheory.pearsonIVConst 1 10 * Real.exp (10 * Real.pi / 2)
    rw [ProbabilityTheory.pearsonIVConst_one_left]
    simp only [show (10 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    have hE : 0 < Real.exp (Real.pi * 10 / 2) := Real.exp_pos _
    have hEm : 0 < Real.exp (-(Real.pi * 10 / 2)) := Real.exp_pos _
    have hlt : Real.exp (-(Real.pi * 10 / 2)) < Real.exp (Real.pi * 10 / 2) := by
      exact Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
    have hden_pos : 0 < Real.exp (Real.pi * 10 / 2) - Real.exp (-(Real.pi * 10 / 2)) := by
      linarith
    have hden_lt : Real.exp (Real.pi * 10 / 2) - Real.exp (-(Real.pi * 10 / 2)) <
        Real.exp (Real.pi * 10 / 2) := by linarith
    calc
      (10 : ℝ) = (10 : ℝ) / Real.exp (Real.pi * 10 / 2) * Real.exp (10 * Real.pi / 2) := by
        rw [show 10 * Real.pi / 2 = Real.pi * 10 / 2 by ring, div_mul_cancel₀ _ hE.ne']
      _ < (10 : ℝ) / (Real.exp (Real.pi * 10 / 2) - Real.exp (-(Real.pi * 10 / 2))) *
            Real.exp (10 * Real.pi / 2) := by
        refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
        exact div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt
  have hvar : (1 / 104 : ℝ) ≤ Var[id; arctanPearsonIVMeasure 1 10] := by
    have h := le_arctanPearsonIV_variance (a := 1) le_rfl 10
    norm_num at h
    exact h
  have hsqrt_var : Real.sqrt (1 / 104) ≤ Real.sqrt (Var[id; arctanPearsonIVMeasure 1 10]) :=
    Real.sqrt_le_sqrt hvar
  have hbase : 1 / Real.sqrt 2 < 10 * Real.sqrt (1 / 104) := by
    have hsq : (1 / Real.sqrt 2) ^ 2 < (10 * Real.sqrt (1 / 104)) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 / 104 : ℝ),
      show (0 : ℝ) < 1 / Real.sqrt 2 by positivity,
      show (0 : ℝ) < 10 * Real.sqrt (1 / 104) by positivity]
  calc
    1 / Real.sqrt 2 < 10 * Real.sqrt (1 / 104) := hbase
    _ < arctanPearsonIVPDFReal 1 10 (arctanMode 1 10) * Real.sqrt (1 / 104) :=
      mul_lt_mul_of_pos_right hmode (Real.sqrt_pos.mpr (by norm_num))
    _ ≤ arctanPearsonIVPDFReal 1 10 (arctanMode 1 10) *
        Real.sqrt (Var[id; arctanPearsonIVMeasure 1 10]) :=
      mul_le_mul_of_nonneg_left hsqrt_var (ProbabilityTheory.pearsonIVArctanPDFReal_nonneg 1 10 _)

/-- Explicit lower bound `√((4a^2 + s^2) / (24(a + 1))) ≤ h(m)` for `1 ≤ a` (`main.tex:469`). -/
theorem arctanPearsonIV_mode_lower {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    Real.sqrt ((4 * a ^ 2 + s ^ 2) / (24 * (a + 1))) ≤
      arctanPearsonIVPDFReal a s (arctanMode a s) := by
  have ha12 : 1 / 2 < a := by linarith
  have hfrad := arctanPearsonIV_fradelizi_lower ha s
  have hvar := arctanPearsonIV_variance_le ha12 s
  have hhm_nn : 0 ≤ arctanPearsonIVPDFReal a s (arctanMode a s) :=
    ProbabilityTheory.pearsonIVArctanPDFReal_nonneg a s _
  have hvar_nn : 0 ≤ Var[id; arctanPearsonIVMeasure a s] := variance_nonneg _ _
  have hsq1 : (1 / 12 : ℝ) ≤
      arctanPearsonIVPDFReal a s (arctanMode a s) ^ 2 * Var[id; arctanPearsonIVMeasure a s] := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 12) hfrad 2
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt hvar_nn] at hsq
    exact hsq
  have hsq2 : (1 / 12 : ℝ) ≤
      arctanPearsonIVPDFReal a s (arctanMode a s) ^ 2 * (2 * (a + 1) / (s ^ 2 + 4 * a ^ 2)) :=
    hsq1.trans (mul_le_mul_of_nonneg_left hvar (sq_nonneg _))
  have hden : 0 < 2 * (a + 1) / (s ^ 2 + 4 * a ^ 2) := by positivity
  have hsq3 : (4 * a ^ 2 + s ^ 2) / (24 * (a + 1)) ≤
      arctanPearsonIVPDFReal a s (arctanMode a s) ^ 2 := by
    have hdiv := (div_le_iff₀ hden).mpr hsq2
    calc
      (4 * a ^ 2 + s ^ 2) / (24 * (a + 1))
          = (1 / 12 : ℝ) / (2 * (a + 1) / (s ^ 2 + 4 * a ^ 2)) := by
            have ha1 : a + 1 ≠ 0 := by linarith
            have hs4 : s ^ 2 + 4 * a ^ 2 ≠ 0 := by positivity
            field_simp [ha1, hs4]
            ring
      _ ≤ arctanPearsonIVPDFReal a s (arctanMode a s) ^ 2 := hdiv
  calc
    Real.sqrt ((4 * a ^ 2 + s ^ 2) / (24 * (a + 1)))
        ≤ Real.sqrt (arctanPearsonIVPDFReal a s (arctanMode a s) ^ 2) := Real.sqrt_le_sqrt hsq3
    _ = arctanPearsonIVPDFReal a s (arctanMode a s) := Real.sqrt_sq hhm_nn

/-- Skewed Cauchy quantile law (`a = 1`, `0 ≤ s`): `tan (W) ~ P_{1, s}` (`main.tex:563-569`). -/
theorem skewedCauchy_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.tan (skewedCauchyMap s (U ω))) (pearsonIVLaw 1 s) P :=
  ProbabilityTheory.hasLaw_tan_skewedCauchyQuantile hs hU

/-- Standard Cauchy quantile specialization (`a = 1, s = 0`): `tan (π (U - 1 / 2)) ~ P_{1, 0}`
(`main.tex:571`). -/
theorem cauchy_one_zero_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.tan (Real.pi * (U ω - 1 / 2))) (pearsonIVLaw 1 0) P :=
  ProbabilityTheory.hasLaw_tan_pi_mul_sub_half hU

/-- Normalization integral for the `a = 5` TikZ figure density (`main.tex:524-557`):
`∫ y in (-π / 2)..(π / 2), γ(5, s) * exp(s * y) * cos(y) ^ 8 = 1` for every `s : ℝ`. -/
theorem tikz_cos8_integral_eq_one (s : ℝ) :
    ∫ y in (-Real.pi / 2)..(Real.pi / 2),
      pearsonIVGamma 5 s * Real.exp (s * y) * Real.cos y ^ 8 = 1 := by
  have ha12 : (1 / 2 : ℝ) < 5 := by norm_num
  have hint := ProbabilityTheory.integral_pearsonIVArctanPDFReal ha12 s
  have hsupp : ∫ y, ProbabilityTheory.pearsonIVArctanPDFReal 5 s y =
      ∫ y in Set.Ioc (-Real.pi / 2) (Real.pi / 2),
        ProbabilityTheory.pearsonIVArctanPDFReal 5 s y := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext y
    by_cases hy : y ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2)
    · rw [indicator_of_mem hy]
    · have hy_not : ¬ |y| ≤ Real.pi / 2 ∨ y = -Real.pi / 2 := by
        by_cases heq : y = -Real.pi / 2
        · exact Or.inr heq
        · left
          intro habs
          rcases abs_le.mp habs with ⟨h1, h2⟩
          exact hy ⟨lt_of_le_of_ne (by linarith) (Ne.symm heq), h2⟩
      rcases hy_not with hy_not | rfl
      · rw [indicator_of_notMem hy,
          ProbabilityTheory.pearsonIVArctanPDFReal_of_notMem s (fun h ↦ hy_not h.2)]
      · rw [indicator_of_notMem hy,
          ProbabilityTheory.pearsonIVArctanPDFReal_of_mem ha12 s
            (by rw [abs_div, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos two_pos])]
        have hcos : Real.cos (-Real.pi / 2) = 0 := by
          rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
        rw [hcos, zero_pow two_ne_zero, Real.zero_rpow (by norm_num), mul_zero]
  rw [hsupp, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hint
  rw [← hint]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  have hy_abs : |y| ≤ Real.pi / 2 := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hy
    exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_mem ha12 s hy_abs]
  have hcos8 : Real.cos y ^ 8 = (Real.cos y ^ 2) ^ ((5 : ℝ) - 1) := by
    rw [show (5 : ℝ) - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul]
  rw [hcos8]

/-- Exact normalizing constant for `a = 5, s = 0` (`128 / (35 * π) ≈ 1.1641`), matching the `s = 0`
entry in the Section 5 TikZ plot (`main.tex:542`). -/
theorem tikz_cos8_s0_gamma :
    pearsonIVGamma 5 0 = 128 / (35 * Real.pi) ∧
      11640 / 10000 < pearsonIVGamma 5 0 ∧ pearsonIVGamma 5 0 < 11642 / 10000 := by
  have h5 : pearsonIVGamma 5 0 = 128 / (35 * Real.pi) := by
    rw [pearsonIVGamma_of_gt (by norm_num : (1 / 2 : ℝ) < 5) 0]
    simp only [zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
    rw [show ((5 : ℝ) : ℂ) = ((4 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial,
      show (2 * (5 : ℝ) - 1) = ((8 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
    ring
  refine ⟨h5, ?_, ?_⟩
  · rw [h5, lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4]
  · rw [h5, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d4]

end Section5

end Papers.arxiv_2605_01586
