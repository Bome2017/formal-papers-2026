module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "Distribution-Dependent Improvements of McDiarmid's
   Inequality via Rényi Divergence", arXiv:2610.17736 (v1), https://arxiv.org/abs/2610.17736.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17736.AdditiveConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2610_17736.RefinedGilardoni
import TauCeti.Probability.Density

/-!
# Continuous Truncated Exponential Example (`ex:continuous`)

Formalization of Example 1 (`ex:continuous`, lines 868–874) of
*Distribution-Dependent Improvements of McDiarmid's Inequality via Rényi Divergence*
(`arXiv:2610.17736v1`): for i.i.d. random variables on $[0, 1]$ with density
$h(x) = \frac{12 e^{-12 x}}{1 - e^{-12}} \mathbf{1}_{[0, 1]}(x)$ and upper tail event
$\overline{X}_n \ge 1 / 2$, Theorem 2 at $\alpha = 9 / 10$, $\lambda = 13$ achieves exponential rate
$> 2.921$ (`≈ 2.92173`), strictly improving the KL rate `< 2.50004` and yielding a $> 67\times$
("approximately $68$ times smaller") upper-bound improvement at $n = 10$.

## Main declarations

* `truncExpDensity`, `truncExpMeasure`, `truncExpMean_eq`: truncated exponential density on
  $[0, 1]$, its probability law, and exact mean.
* `mgf_truncExpMeasure`, `cgf_truncExpMeasure`,
  `renyiCorrection_truncExpMeasure_nine_tenths_thirteen`: exact MGF/CGF and Rényi tilt
  correction at $\alpha = 9 / 10$, $\lambda = 13$.
* `truncExpKLRate`, `truncExpKLRate_lt`: KL rate (`< 2.50004`).
* `coordTransportConst_nine_tenths_truncExpMeasure_le`,
  `truncExpRenyiRateAt_nine_tenths_thirteen_gt`, `truncExpKLRate_lt_truncExpRenyiRateAt`:
  certified Rényi coordinate constant, Rényi rate (`> 2.921`), and strict rate improvement
  over KL.
* `measureReal_sampleMean_truncExpMeasure_ge_half_le`, `truncExp_ten_bound_ratio_gt`: tail
  bounds on $\overline{X}_n \ge 1 / 2$ and certified $> 67\times$ bound reduction at $n = 10$.

## Source correspondence

* `main.tex` (`arXiv:2610.17736v1`, Example 1 `ex:continuous`,
  lines 868–874): all declarations in this module.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_17736

/-! ### 1. Truncated exponential density, probability measure, and unit-interval support -/

section MeasureAndSupport

/-- **Truncated exponential density**
$h(x) = \frac{12 e^{-12 x}}{1 - e^{-12}} \mathbf{1}_{[0, 1]}(x)$
from Example 1 (`ex:continuous`, line 871). -/
noncomputable def truncExpDensity (x : ℝ) : ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun y ↦ 12 * Real.exp (-12 * y) / (1 - Real.exp (-12))) x

/-- Definitional unfolding of `truncExpDensity`. -/
theorem truncExpDensity_def (x : ℝ) :
    truncExpDensity x =
      (Icc (0 : ℝ) 1).indicator (fun y ↦ 12 * Real.exp (-12 * y) / (1 - Real.exp (-12))) x := by
  rfl

private lemma one_sub_exp_neg_twelve_pos : 0 < 1 - Real.exp (-12) := by
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-12 : ℝ) < 0)]

/-- Nonnegativity of `truncExpDensity`. -/
theorem truncExpDensity_nonneg (x : ℝ) : 0 ≤ truncExpDensity x :=
  indicator_nonneg (fun _ _ ↦ div_nonneg (by positivity) one_sub_exp_neg_twelve_pos.le) x

/-- Measurability of `truncExpDensity`. -/
theorem measurable_truncExpDensity : Measurable truncExpDensity :=
  (((measurable_id.const_mul (-12)).exp.const_mul 12).div_const _).indicator measurableSet_Icc

/-- **Truncated exponential law** on `ℝ` with Lebesgue density `truncExpDensity`. -/
noncomputable def truncExpMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (truncExpDensity x)

/-- Definitional unfolding of `truncExpMeasure`. -/
theorem truncExpMeasure_def :
    truncExpMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (truncExpDensity x) := by rfl

private lemma integral_truncExpMeasure_eq {g : ℝ → ℝ} :
    ∫ x, g x ∂truncExpMeasure =
      (∫ x in (0 : ℝ)..1, g x * (12 * Real.exp (-12 * x))) / (1 - Real.exp (-12)) := by
  rw [truncExpMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    measurable_truncExpDensity.aemeasurable (ae_of_all _ truncExpDensity_nonneg)]
  have hpt (x : ℝ) : truncExpDensity x • g x = (Icc (0 : ℝ) 1).indicator
      (fun y ↦ g y * (12 * Real.exp (-12 * y)) / (1 - Real.exp (-12))) x := by
    rw [smul_eq_mul, truncExpDensity_def]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Icc, integral_div, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- `truncExpMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureTruncExpMeasure : IsProbabilityMeasure truncExpMeasure := by
  constructor
  rw [truncExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · have heq := integral_truncExpMeasure_eq (g := fun _ ↦ (1 : ℝ))
    rw [truncExpMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      measurable_truncExpDensity.aemeasurable (ae_of_all _ truncExpDensity_nonneg)] at heq
    simp only [smul_eq_mul, mul_one, one_mul] at heq
    have hint : ∫ x in (0 : ℝ)..1, 12 * Real.exp (-12 * x) = 1 - Real.exp (-12) := by
      have hd (x : ℝ) : HasDerivAt (fun y ↦ -Real.exp (-12 * y)) (12 * Real.exp (-12 * x)) x :=
        (((hasDerivAt_id x).const_mul (-12)).exp.neg).congr_deriv (by simp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        ((by fun_prop : Continuous fun x : ℝ ↦ 12 * Real.exp (-12 * x)).intervalIntegrable 0 1)]
      norm_num; ring
    rw [heq, hint, div_self one_sub_exp_neg_twelve_pos.ne', ENNReal.ofReal_one]
  · rw [funext truncExpDensity_def, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop : Continuous fun y : ℝ ↦
      12 * Real.exp (-12 * y) / (1 - Real.exp (-12))).continuousOn.integrableOn_Icc
  · exact ae_of_all _ truncExpDensity_nonneg

/-- `truncExpMeasure` assigns zero mass to `(Set.Icc 0 1)ᶜ`. -/
theorem truncExpMeasure_compl_Icc : truncExpMeasure (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [truncExpMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp measurable_truncExpDensity)).mpr ?_
  exact (ae_restrict_mem measurableSet_Icc.compl).mono fun x hx ↦ by
    simp [truncExpDensity_def, indicator_of_notMem hx]

/-- Every measure `ρ ≪ truncExpMeasure` is supported a.e. on `Set.Icc 0 1`. -/
theorem ae_mem_Icc_of_ac_truncExpMeasure {ρ : Measure ℝ} (hρ : ρ ≪ truncExpMeasure) :
    ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]; exact hρ truncExpMeasure_compl_Icc

private def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clampUnit_def (x : ℝ) : clampUnit x = max 0 (min 1 x) := by rfl

private lemma measurable_clampUnit : Measurable clampUnit :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma clampUnit_eq_self_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clampUnit x = x := by
  rw [clampUnit_def, min_eq_right hx.2, max_eq_right hx.1]

private lemma clampUnit_ae_eq_id_of_ac {ρ : Measure ℝ} (hρ : ρ ≪ truncExpMeasure) :
    clampUnit =ᵐ[ρ] id :=
  (ae_mem_Icc_of_ac_truncExpMeasure hρ).mono fun _ hx ↦ clampUnit_eq_self_of_mem_Icc hx

private lemma integral_clampUnit_of_ac {ρ : Measure ℝ} (hρ : ρ ≪ truncExpMeasure) :
    ∫ x, clampUnit x ∂ρ = ∫ x, x ∂ρ :=
  integral_congr_ae (clampUnit_ae_eq_id_of_ac hρ)

private lemma tilted_truncExpMeasure_clampUnit (l : ℝ) :
    truncExpMeasure.tilted (fun x ↦ l * clampUnit x) = truncExpMeasure.tilted (fun x ↦ l * x) :=
  MeasureTheory.tilted_congr ((clampUnit_ae_eq_id_of_ac Measure.AbsolutelyContinuous.rfl).mono
    fun _ hx ↦ congrArg (l * ·) hx)

private lemma coordTransportConst_truncExpMeasure_clampUnit (α : ℝ) :
    coordTransportConst α truncExpMeasure clampUnit = coordTransportConst α truncExpMeasure id := by
  rw [coordTransportConst_def, coordTransportConst_def]
  congr 2; ext y; simp only [mem_image]
  refine exists_congr fun ρ ↦ and_congr_right fun hρ ↦ ?_
  rw [integral_clampUnit_of_ac hρ.2.1, integral_clampUnit_of_ac Measure.AbsolutelyContinuous.rfl]
  rfl

private lemma renyiCorrection_truncExpMeasure_clampUnit (α l : ℝ) :
    renyiCorrection α truncExpMeasure clampUnit l = renyiCorrection α truncExpMeasure id l := by
  rw [renyiCorrection_def, renyiCorrection_def, tilted_truncExpMeasure_clampUnit]; rfl

end MeasureAndSupport

/-! ### 2. Exact closed forms for mean, MGF, CGF, and Rényi correction -/

section ClosedForms

/-- **Mean of the truncated exponential distribution** `truncExpMeasure`. -/
noncomputable def truncExpMean : ℝ := ∫ x, x ∂truncExpMeasure

/-- Definitional unfolding of `truncExpMean`. -/
theorem truncExpMean_def : truncExpMean = ∫ x, x ∂truncExpMeasure := by rfl

/-- **Exact closed-form mean**:
`truncExpMean = (1 / 12 - 13 / 12 * Real.exp (-12)) / (1 - Real.exp (-12))`. -/
theorem truncExpMean_eq :
    truncExpMean = (1 / 12 - 13 / 12 * Real.exp (-12)) / (1 - Real.exp (-12)) := by
  rw [truncExpMean_def, integral_truncExpMeasure_eq]; congr 1
  have hd (x : ℝ) : HasDerivAt (fun y ↦ -(y + 1 / 12) * Real.exp (-12 * y))
      (x * (12 * Real.exp (-12 * x))) x := by
    have hd1 : HasDerivAt (fun y ↦ -(y + 1 / 12)) (-1) x :=
      ((hasDerivAt_id x).add_const (1 / 12)).neg
    have hd2 : HasDerivAt (fun y ↦ Real.exp (-12 * y)) (-12 * Real.exp (-12 * x)) x := by
      simpa [id_eq, mul_comm] using ((hasDerivAt_id x).const_mul (-12)).exp
    exact (hd1.mul hd2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun x : ℝ ↦ x * (12 * Real.exp (-12 * x))).intervalIntegrable 0 1)]
  norm_num; ring

/-- Simplified difference form `truncExpMean = 1 / 12 - Real.exp (-12) / (1 - Real.exp (-12))`. -/
theorem truncExpMean_eq_sub :
    truncExpMean = 1 / 12 - Real.exp (-12) / (1 - Real.exp (-12)) := by
  rw [truncExpMean_eq]; have hZ := one_sub_exp_neg_twelve_pos.ne'; field_simp [hZ]; ring

/-- Exact second raw moment of `truncExpMeasure`. -/
theorem integral_sq_truncExpMeasure :
    ∫ x, x ^ 2 ∂truncExpMeasure =
      (1 / 72 - 85 / 72 * Real.exp (-12)) / (1 - Real.exp (-12)) := by
  rw [integral_truncExpMeasure_eq]; congr 1
  have hd (x : ℝ) : HasDerivAt (fun y ↦ -(y ^ 2 + y / 6 + 1 / 72) * Real.exp (-12 * y))
      (x ^ 2 * (12 * Real.exp (-12 * x))) x := by
    have hd1 : HasDerivAt (fun y ↦ -(y ^ 2 + y / 6 + 1 / 72)) (-(2 * x + 1 / 6)) x :=
      (((((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).div_const 6)).add_const (1 / 72)).neg
        ).congr_deriv (by simp only [id_eq]; ring)
    have hd2 : HasDerivAt (fun y ↦ Real.exp (-12 * y)) (-12 * Real.exp (-12 * x)) x := by
      simpa [id_eq, mul_comm] using ((hasDerivAt_id x).const_mul (-12)).exp
    exact (hd1.mul hd2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun x : ℝ ↦
      x ^ 2 * (12 * Real.exp (-12 * x))).intervalIntegrable 0 1)]
  norm_num; ring

/-- **Exact moment-generating function** of `truncExpMeasure` at every `t : ℝ`. -/
theorem mgf_truncExpMeasure (t : ℝ) :
    ProbabilityTheory.mgf id truncExpMeasure t =
      if t = 12 then 12 / (1 - Real.exp (-12))
      else 12 * (1 - Real.exp (t - 12)) / ((1 - Real.exp (-12)) * (12 - t)) := by
  change ∫ x, Real.exp (t * x) ∂truncExpMeasure = _
  rw [integral_truncExpMeasure_eq]
  have hc (x : ℝ) : Real.exp (t * x) * (12 * Real.exp (-12 * x)) = 12 * Real.exp ((t - 12) * x) :=
    by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  simp_rw [hc]
  by_cases ht : t = 12
  · subst ht; rw [ite_eq_left rfl]; simp [intervalIntegral.integral_const]
  · rw [ite_eq_right ht]
    have h12t : 12 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    have hd (x : ℝ) : HasDerivAt (fun y ↦ -12 / (12 - t) * Real.exp ((t - 12) * y))
        (12 * Real.exp ((t - 12) * x)) x :=
      ((((hasDerivAt_id x).const_mul (t - 12)).exp).const_mul (-12 / (12 - t))).congr_deriv
        (by simp only [id_eq]; field_simp [h12t]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      ((by fun_prop : Continuous fun x : ℝ ↦ 12 * Real.exp ((t - 12) * x)).intervalIntegrable 0 1)]
    have hZ := one_sub_exp_neg_twelve_pos.ne'
    simp only [mul_one, mul_zero, Real.exp_zero]; field_simp [h12t, hZ]; ring

/-- **Exact cumulant-generating function** of `truncExpMeasure` at every `t : ℝ`. -/
theorem cgf_truncExpMeasure (t : ℝ) :
    ProbabilityTheory.cgf id truncExpMeasure t =
      Real.log (if t = 12 then 12 / (1 - Real.exp (-12))
        else 12 * (1 - Real.exp (t - 12)) / ((1 - Real.exp (-12)) * (12 - t))) := by
  rw [ProbabilityTheory.cgf, mgf_truncExpMeasure]

/-- Tilted expectation of `truncExpMeasure` at `λ = 13` equals `1 / (Real.exp 1 - 1)`. -/
theorem integral_tilted_truncExpMeasure_thirteen :
    ∫ x, x ∂(truncExpMeasure.tilted (fun x ↦ 13 * x)) = 1 / (Real.exp 1 - 1) := by
  rw [MeasureTheory.integral_tilted]
  change ∫ x, (Real.exp (13 * x) / ProbabilityTheory.mgf id truncExpMeasure 13) * x
    ∂truncExpMeasure = _
  have hZ := one_sub_exp_neg_twelve_pos.ne'
  have hexp1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hmgf13 : ProbabilityTheory.mgf id truncExpMeasure 13 =
      12 * (Real.exp 1 - 1) / (1 - Real.exp (-12)) := by
    rw [mgf_truncExpMeasure, ite_eq_right (by norm_num : (13 : ℝ) ≠ 12),
      show (13 : ℝ) - 12 = 1 by norm_num]
    field_simp [hZ]; ring
  have hnum : ∫ x, Real.exp (13 * x) * x ∂truncExpMeasure = 12 / (1 - Real.exp (-12)) := by
    rw [integral_truncExpMeasure_eq]
    have hpt (x : ℝ) : Real.exp (13 * x) * x * (12 * Real.exp (-12 * x)) = 12 * (x * Real.exp x) :=
      by rw [show Real.exp (13 * x) * x * (12 * Real.exp (-12 * x)) =
          12 * x * (Real.exp (13 * x) * Real.exp (-12 * x)) by ring, ← Real.exp_add]
         ring_nf
    simp_rw [hpt]
    have hd (x : ℝ) : HasDerivAt (fun y ↦ 12 * ((y - 1) * Real.exp y))
        (12 * (x * Real.exp x)) x :=
      ((((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).const_mul 12).congr_deriv
        (by simp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      ((by fun_prop : Continuous fun x : ℝ ↦ 12 * (x * Real.exp x)).intervalIntegrable 0 1)]
    simp
  rw [show (fun x ↦ Real.exp (13 * x) / ProbabilityTheory.mgf id truncExpMeasure 13 * x) =
      fun x ↦ (Real.exp (13 * x) * x) / ProbabilityTheory.mgf id truncExpMeasure 13 by ext; ring,
    integral_div, hnum, hmgf13]
  field_simp [hZ, hexp1.ne']

/-- **Exact closed form of `renyiCorrection` at `α = 9 / 10`, `λ = 13` (`ex:continuous`)**. -/
theorem renyiCorrection_truncExpMeasure_nine_tenths_thirteen :
    renyiCorrection (9 / 10) truncExpMeasure id 13 =
      13 / (Real.exp 1 - 1) -
        10 * Real.log (3 * (Real.exp 1 - 1) / (10 * (1 - Real.exp (-3 / 10)))) := by
  rw [← renyiCorrection_truncExpMeasure_clampUnit]
  have hint (u : ℝ) : u ∈ interior (ProbabilityTheory.integrableExpSet clampUnit truncExpMeasure) :=
    mem_interior_integrableExpSet_of_mem_Icc measurable_clampUnit clampUnit_mem_Icc u
  rw [renyiCorrection_eq_cgf (by norm_num) (by norm_num) (hint 13)
    (interior_subset (hint (9 / 10 * 13))), ← integral_tilted_eq_deriv_cgf (hint 13),
    tilted_truncExpMeasure_clampUnit,
    integral_clampUnit_of_ac (tilted_absolutelyContinuous truncExpMeasure _),
    integral_tilted_truncExpMeasure_thirteen]
  have hcgf_eq (u : ℝ) :
      ProbabilityTheory.cgf clampUnit truncExpMeasure u =
        ProbabilityTheory.cgf id truncExpMeasure u := by
    simp only [ProbabilityTheory.cgf]; congr 1
    exact integral_congr_ae ((clampUnit_ae_eq_id_of_ac Measure.AbsolutelyContinuous.rfl).mono
      fun _ hx ↦ congrArg (fun y ↦ Real.exp (u * y)) hx)
  rw [hcgf_eq 13, hcgf_eq (9 / 10 * 13)]
  have hexp1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hexp03 : 0 < 1 - Real.exp (-3 / 10) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 / 10 : ℝ) < 0)]
  have hZ := one_sub_exp_neg_twelve_pos
  have hM13 : ProbabilityTheory.mgf id truncExpMeasure 13 =
      12 * (Real.exp 1 - 1) / (1 - Real.exp (-12)) := by
    rw [mgf_truncExpMeasure, ite_eq_right (by norm_num : (13 : ℝ) ≠ 12),
      show (13 : ℝ) - 12 = 1 by norm_num]
    field_simp [hZ.ne']; ring
  have hM117 : ProbabilityTheory.mgf id truncExpMeasure (9 / 10 * 13) =
      40 * (1 - Real.exp (-3 / 10)) / (1 - Real.exp (-12)) := by
    rw [mgf_truncExpMeasure, ite_eq_right (by norm_num : (9 / 10 * 13 : ℝ) ≠ 12),
      show (9 / 10 * 13 : ℝ) - 12 = -3 / 10 by norm_num]
    field_simp [hZ.ne']; ring
  change 13 * (1 / (Real.exp 1 - 1)) -
      (Real.log (ProbabilityTheory.mgf id truncExpMeasure 13) -
        Real.log (ProbabilityTheory.mgf id truncExpMeasure (9 / 10 * 13))) / (1 - 9 / 10) = _
  rw [hM13, hM117, ← Real.log_div (div_pos (mul_pos (by norm_num) hexp1) hZ).ne'
    (div_pos (mul_pos (by norm_num) hexp03) hZ).ne',
    show 12 * (Real.exp 1 - 1) / (1 - Real.exp (-12)) /
      (40 * (1 - Real.exp (-3 / 10)) / (1 - Real.exp (-12))) =
      3 * (Real.exp 1 - 1) / (10 * (1 - Real.exp (-3 / 10))) by
        field_simp [hZ.ne', hexp03.ne']; ring]
  ring

end ClosedForms

/-! ### 3. KL constant lower bound and certified KL rate (`< 2.50004`) -/

section KLRate

/-- **KL quadratic rate** $I_D = \frac{(1 / 2 - \mathbb{E} X)^2}{2 \kappa_1}$ for the event
$\overline{X}_n \ge 1 / 2$ (`ex:continuous`, line 873). -/
noncomputable def truncExpKLRate : ℝ :=
  (1 / 2 - truncExpMean) ^ 2 / (2 * coordTransportConst 1 truncExpMeasure id)

/-- Definitional unfolding of `truncExpKLRate`. -/
theorem truncExpKLRate_def :
    truncExpKLRate =
      (1 / 2 - truncExpMean) ^ 2 / (2 * coordTransportConst 1 truncExpMeasure id) := by rfl

private lemma one_sub_two_truncExpMean_eq :
    1 - 2 * truncExpMean = 5 / 6 + 2 * Real.exp (-12) / (1 - Real.exp (-12)) := by
  rw [truncExpMean_eq_sub]; ring

private lemma one_sub_two_truncExpMean_pos : 0 < 1 - 2 * truncExpMean := by
  rw [one_sub_two_truncExpMean_eq]; have := one_sub_exp_neg_twelve_pos; positivity

private lemma exp_neg_twelve_bounds :
    614421234 / 10 ^ 14 < Real.exp (-12) ∧ Real.exp (-12) < 614421236 / 10 ^ 14 := by
  have he12_gt : (2.7182818283 : ℝ) ^ 12 < Real.exp 12 := by
    calc (2.7182818283 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := by gcongr; exact Real.exp_one_gt_d9
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have he12_lt : Real.exp 12 < (2.7182818286 : ℝ) ^ 12 := by
    calc Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2.7182818286 : ℝ) ^ 12 := by gcongr; exact Real.exp_one_lt_d9
  rw [Real.exp_neg 12]
  exact ⟨(lt_inv_comm₀ (by norm_num) (Real.exp_pos 12)).mpr (he12_lt.trans (by norm_num)),
    (inv_lt_comm₀ (Real.exp_pos 12) (by norm_num)).mpr
      ((by norm_num : ((614421236 : ℝ) / 10 ^ 14)⁻¹ < 2.7182818283 ^ 12).trans he12_gt)⟩

private lemma truncExpMean_bounds :
    833271890 / 10 ^ 10 < truncExpMean ∧ truncExpMean < 833271892 / 10 ^ 10 := by
  obtain ⟨hlo, hhi⟩ := exp_neg_twelve_bounds
  have hZ := one_sub_exp_neg_twelve_pos
  rw [truncExpMean_eq_sub]
  refine ⟨?_, ?_⟩
  · have hdiv : Real.exp (-12) / (1 - Real.exp (-12)) <
        (614421236 / 10 ^ 14) / (1 - 614421236 / 10 ^ 14) := by
      rw [div_lt_div_iff₀ hZ (by norm_num)]; nlinarith
    linarith
  · have hdiv : (614421234 / 10 ^ 14) / (1 - 614421234 / 10 ^ 14) <
        Real.exp (-12) / (1 - Real.exp (-12)) := by
      rw [div_lt_div_iff₀ (by norm_num) hZ]; nlinarith
    linarith

/-- Lower bound on `coordTransportConst 1 truncExpMeasure id` via the reflection tilt `t = 24`. -/
theorem coordTransportConst_one_truncExpMeasure_ge :
    (1 - 2 * truncExpMean) / 24 ≤ coordTransportConst 1 truncExpMeasure id := by
  rw [← coordTransportConst_truncExpMeasure_clampUnit]
  let ν₂₄ : Measure ℝ := truncExpMeasure.tilted (fun x ↦ 24 * clampUnit x)
  have hint24 : 24 ∈ interior (ProbabilityTheory.integrableExpSet clampUnit truncExpMeasure) :=
    mem_interior_integrableExpSet_of_mem_Icc measurable_clampUnit clampUnit_mem_Icc 24
  have _ : IsProbabilityMeasure ν₂₄ := isProbabilityMeasure_tilted (interior_subset hint24)
  have hac : ν₂₄ ≪ truncExpMeasure := tilted_absolutelyContinuous truncExpMeasure _
  have hfin : InformationTheory.renyiDiv (ENNReal.ofReal 1) ν₂₄ truncExpMeasure ≠ ∞ := by
    simpa using klDiv_tilted_ne_top hint24
  have hexp12 : Real.exp 12 * Real.exp (-12) = 1 := by rw [← Real.exp_add]; norm_num
  have hZ := one_sub_exp_neg_twelve_pos.ne'
  have hM24 : ProbabilityTheory.mgf id truncExpMeasure 24 = Real.exp 12 := by
    rw [mgf_truncExpMeasure, ite_eq_right (by norm_num : (24 : ℝ) ≠ 12),
      show (24 : ℝ) - 12 = 12 by norm_num,
      show 1 - Real.exp 12 = -Real.exp 12 * (1 - Real.exp (-12)) by linarith]
    field_simp [hZ]; ring
  have hcgf24 : ProbabilityTheory.cgf clampUnit truncExpMeasure 24 = 12 := by
    have heq : ProbabilityTheory.cgf clampUnit truncExpMeasure 24 =
        Real.log (ProbabilityTheory.mgf id truncExpMeasure 24) := by
      simp only [ProbabilityTheory.cgf]; congr 1
      exact integral_congr_ae ((clampUnit_ae_eq_id_of_ac Measure.AbsolutelyContinuous.rfl).mono
        fun _ hx ↦ congrArg (fun y ↦ Real.exp (24 * y)) hx)
    rw [heq, hM24, Real.log_exp]
  have hmean24 : ∫ x, clampUnit x ∂ν₂₄ = 1 - truncExpMean := by
    dsimp [ν₂₄]
    rw [tilted_truncExpMeasure_clampUnit, integral_clampUnit_of_ac
      (tilted_absolutelyContinuous truncExpMeasure _), MeasureTheory.integral_tilted]
    change ∫ x, (Real.exp (24 * x) / ProbabilityTheory.mgf id truncExpMeasure 24) * x
      ∂truncExpMeasure = _
    have hnum : ∫ x, Real.exp (24 * x) * x ∂truncExpMeasure =
        (11 / 12 * Real.exp 12 + 1 / 12) / (1 - Real.exp (-12)) := by
      rw [integral_truncExpMeasure_eq]; congr 1
      have hpt (x : ℝ) : Real.exp (24 * x) * x * (12 * Real.exp (-12 * x)) =
          12 * x * Real.exp (12 * x) := by
        calc Real.exp (24 * x) * x * (12 * Real.exp (-12 * x))
            = 12 * x * (Real.exp (24 * x) * Real.exp (-12 * x)) := by ring
          _ = 12 * x * Real.exp (12 * x) := by rw [← Real.exp_add]; congr 2; ring
      simp_rw [hpt]
      have hd (x : ℝ) : HasDerivAt (fun y ↦ (y - 1 / 12) * Real.exp (12 * y))
          (12 * x * Real.exp (12 * x)) x :=
        (((hasDerivAt_id x).sub_const (1 / 12)).mul
          (((hasDerivAt_id x).const_mul 12).exp)).congr_deriv (by simp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        ((by fun_prop : Continuous fun x : ℝ ↦ 12 * x * Real.exp (12 * x)).intervalIntegrable 0 1)]
      norm_num
    rw [show (fun x ↦ Real.exp (24 * x) / ProbabilityTheory.mgf id truncExpMeasure 24 * x) =
        fun x ↦ (Real.exp (24 * x) * x) / ProbabilityTheory.mgf id truncExpMeasure 24 by ext; ring,
      integral_div, hnum, hM24, truncExpMean_eq]
    field_simp [hZ, (Real.exp_pos 12).ne']; nlinarith [hexp12]
  have hkl24 : (InformationTheory.renyiDiv (ENNReal.ofReal 1) ν₂₄ truncExpMeasure).toReal =
      12 * (1 - 2 * truncExpMean) := by
    rw [show (InformationTheory.renyiDiv (ENNReal.ofReal 1) ν₂₄ truncExpMeasure).toReal =
      (InformationTheory.klDiv ν₂₄ truncExpMeasure).toReal by simp]
    dsimp [ν₂₄]
    rw [toReal_klDiv_tilted hint24, ← integral_tilted_eq_deriv_cgf hint24, hmean24, hcgf24]; ring
  have hsq := sq_integral_sub_le_two_mul_coordTransportConst hac one_pos hfin measurable_clampUnit
    clampUnit_mem_Icc
  rw [hmean24, integral_clampUnit_of_ac Measure.AbsolutelyContinuous.rfl, ← truncExpMean_def,
    hkl24, show 1 - truncExpMean - truncExpMean = 1 - 2 * truncExpMean by ring] at hsq
  nlinarith [one_sub_two_truncExpMean_pos]

/-- Certified upper bound `truncExpKLRate < 2.50004` matching Example 1 (`2.50004`). -/
theorem truncExpKLRate_lt : truncExpKLRate < 2.50004 := by
  have hpos_d := one_sub_two_truncExpMean_pos
  have hk_ge := coordTransportConst_one_truncExpMeasure_ge
  have hk_pos : 0 < coordTransportConst 1 truncExpMeasure id :=
    lt_of_lt_of_le (by positivity) hk_ge
  have hrate_le : truncExpKLRate ≤ 3 * (1 - 2 * truncExpMean) := by
    rw [truncExpKLRate_def, div_le_iff₀ (mul_pos two_pos hk_pos),
      show (1 / 2 - truncExpMean) ^ 2 = (1 - 2 * truncExpMean) ^ 2 / 4 by ring]
    nlinarith
  have hen12_lt := exp_neg_twelve_bounds.2
  refine lt_of_le_of_lt hrate_le ?_
  rw [show 3 * (1 - 2 * truncExpMean) = 5 / 2 + 6 * Real.exp (-12) / (1 - Real.exp (-12)) by
    rw [one_sub_two_truncExpMean_eq]; ring]
  have hfrac : 6 * Real.exp (-12) / (1 - Real.exp (-12)) < 0.00004 := by
    rw [div_lt_iff₀ one_sub_exp_neg_twelve_pos]; nlinarith
  linarith

/-- Corollary bound `truncExpKLRate < 2.50005`. -/
theorem truncExpKLRate_lt' : truncExpKLRate < 2.50005 := truncExpKLRate_lt.trans (by norm_num)

end KLRate

/-! ### 4. Certified upper bound on `coordTransportConst (9 / 10) truncExpMeasure id` -/

section RenyiTransportBound

private lemma integrable_clampUnit (η : Measure ℝ) [IsFiniteMeasure η] : Integrable clampUnit η :=
  integrable_of_mem_Icc measurable_clampUnit (a := 0) (b := 1) clampUnit_mem_Icc

private lemma renyiDiv_nine_tenths_ge_of_pos_weight {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ truncExpMeasure) {w : ℝ → ℝ} (hw : Measurable w) {m_lo m_hi : ℝ} (hlo : 0 < m_lo)
    (hmem : ∀ x, w x ∈ Icc m_lo m_hi) :
    -9 * Real.log (∫ x, w x ∂ρ) - Real.log (∫ x, (w x)⁻¹ ^ 9 ∂truncExpMeasure) ≤
      (InformationTheory.renyiDiv (ENNReal.ofReal (9 / 10)) ρ truncExpMeasure).toReal := by
  let g : ℝ → ℝ := fun x ↦ Real.log (w x)
  have hpos (x : ℝ) : 0 < w x := lt_of_lt_of_le hlo (hmem x).1
  have hab (x : ℝ) : g x ∈ Icc (Real.log m_lo) (Real.log m_hi) :=
    ⟨Real.log_le_log hlo (hmem x).1, Real.log_le_log (hpos x) (hmem x).2⟩
  have hvar := renyiDiv_div_ge_variational_test hρ (α := 9 / 10) (by norm_num) (g := g)
    (Real.measurable_log.comp hw) hab (-10)
  have h1 (x : ℝ) : Real.exp ((9 / 10 - 1) * (-10) * g x) = w x := by
    dsimp [g]; rw [show (9 / 10 - 1) * (-10) * Real.log (w x) = Real.log (w x) by ring,
      Real.exp_log (hpos x)]
  have h2 (x : ℝ) : Real.exp (9 / 10 * (-10) * g x) = (w x)⁻¹ ^ 9 := by
    dsimp [g]; rw [← Real.exp_log (pow_pos (inv_pos.mpr (hpos x)) 9), Real.log_pow, Real.log_inv]
    congr 1; ring
  simp_rw [h1, h2] at hvar; linarith

private lemma neg_log_one_sub_tangent {y y₀ : ℝ} (hy : y < 1) (hy₀ : y₀ < 1) :
    -Real.log (1 - y₀) + (y - y₀) / (1 - y₀) ≤ -Real.log (1 - y) := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy
  have h1y₀ : 0 < 1 - y₀ := sub_pos.mpr hy₀
  have hlog := Real.log_le_sub_one_of_pos (div_pos h1y h1y₀)
  rw [Real.log_div h1y.ne' h1y₀.ne',
    show (1 - y) / (1 - y₀) - 1 = -((y - y₀) / (1 - y₀)) by field_simp [h1y₀.ne']; ring] at hlog
  linarith

private lemma sum_pow_div_le_neg_log_one_sub {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    ∑ k ∈ Finset.range 8, w ^ (k + 1) / (k + 1 : ℝ) ≤ -Real.log (1 - w) := by
  let F : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - ∑ k ∈ Finset.range 8, x ^ (k + 1) / (k + 1 : ℝ)
  have hderiv : ∀ x ∈ uIcc 0 w, HasDerivAt F (x ^ 8 / (1 - x)) x := by
    intro x hx; rw [uIcc_of_le hw₀] at hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y ↦ -Real.log (1 - y)) ((1 - x)⁻¹) x := by
      have hl : HasDerivAt (fun y ↦ 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (hl.log h1x.ne').neg.congr_deriv (by field_simp [h1x.ne'])
    have hd_poly (n : ℕ) :
        HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range n, y ^ (k + 1) / (k + 1 : ℝ))
          (∑ k ∈ Finset.range n, x ^ k) x := by
      induction n with
      | zero => simp [hasDerivAt_const]
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        refine (ih.add (((hasDerivAt_id x).pow (n + 1)).div_const (n + 1 : ℝ))).congr_deriv ?_
        have hn : (n + 1 : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, id_eq, mul_one]; push_cast; field_simp [hn]
    refine (hd1.sub (hd_poly 8)).congr_deriv ?_
    have hgeom : (1 - x) * ∑ k ∈ Finset.range 8, x ^ k = 1 - x ^ 8 := by
      norm_num [Finset.sum_range_succ]; ring
    field_simp [h1x.ne']; linarith
  have hcont : ContinuousOn (fun x ↦ x ^ 8 / (1 - x)) (Icc 0 w) :=
    (continuousOn_pow 8).div (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ (sub_pos.mpr (lt_of_le_of_lt hx.2 hw₁)).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hw₀).mpr hcont.integrableOn_Icc)
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..w, x ^ 8 / (1 - x) :=
    intervalIntegral.integral_nonneg hw₀ fun x hx ↦
      div_nonneg (pow_nonneg hx.1 8) (sub_nonneg.mpr (hx.2.trans hw₁.le))
  rw [hint] at hnn; dsimp [F] at hnn
  have hF0 : -Real.log (1 - 0) - ∑ k ∈ Finset.range 8, (0 : ℝ) ^ (k + 1) / (k + 1 : ℝ) = 0 := by
    norm_num [Finset.sum_range_succ]
  linarith

private lemma inv_pow_nine_le_quad {u : ℝ} (hu : u ≤ 1 / 4) :
    (1 - u)⁻¹ ^ 9 ≤ 1 + 9 * u + 165 * u ^ 2 := by
  have hpos : 0 < 1 - u := by linarith
  rw [inv_pow, ← one_div, div_le_iff₀ (pow_pos hpos 9)]
  set v : ℝ := 1 / 4 - u
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hid : (1 + 9 * u + 165 * u ^ 2) * (1 - u) ^ 9 - 1 =
      u ^ 2 * (165 * v ^ 9 + 4419 / 4 * v ^ 8 + 13117 / 4 * v ^ 7 + 90503 / 16 * v ^ 6 +
        797883 / 128 * v ^ 5 + 2319125 / 512 * v ^ 4 + 2198297 / 1024 * v ^ 3 +
        2542659 / 4096 * v ^ 2 + 5763469 / 65536 * v + 76907 / 262144) := by dsimp [v]; ring
  have hnn : 0 ≤ (1 + 9 * u + 165 * u ^ 2) * (1 - u) ^ 9 - 1 := by rw [hid]; positivity
  linarith

private lemma near_mean_transport_bound {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ truncExpMeasure) (hm : ∫ x, clampUnit x ∂ρ ∈ Icc (0 : ℝ) (3 / 20)) :
    (∫ x, clampUnit x ∂ρ - truncExpMean) ^ 2 ≤
      2 * (37699 / 1000000) *
        (InformationTheory.renyiDiv (ENNReal.ofReal (9 / 10)) ρ truncExpMeasure).toReal := by
  set m : ℝ := ∫ x, clampUnit x ∂ρ
  set d : ℝ := m - truncExpMean
  by_cases hd0 : d = 0
  · rw [hd0, sq, zero_mul]; exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  obtain ⟨hμ_lo, hμ_hi⟩ := truncExpMean_bounds
  set s : ℝ := 3 * d
  let w : ℝ → ℝ := fun x ↦ 1 - s * (clampUnit x - truncExpMean)
  have hw_meas : Measurable w :=
    measurable_const.sub ((measurable_clampUnit.sub_const _).const_mul s)
  have hu_le (x : ℝ) : s * (clampUnit x - truncExpMean) ≤ 1 / 4 := by
    have hx := clampUnit_mem_Icc x
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · have : -(833271892 / 10 ^ 10) ≤ d := by dsimp [d]; linarith [hm.1]
      nlinarith [hx.1, show s < 0 by dsimp [s]; linarith]
    · have : d ≤ 3 / 20 - 833271890 / 10 ^ 10 := by dsimp [d]; linarith [hm.2]
      nlinarith [hx.2, show 0 < s by dsimp [s]; linarith]
  have hu_ge (x : ℝ) : -(1 / 2) ≤ s * (clampUnit x - truncExpMean) := by
    have hx := clampUnit_mem_Icc x
    have hd1 : -(833271892 / 10 ^ 10) ≤ d := by dsimp [d]; linarith [hm.1]
    have hd2 : d ≤ 3 / 20 - 833271890 / 10 ^ 10 := by dsimp [d]; linarith [hm.2]
    rcases le_or_gt 0 s <;> nlinarith [hx.1, hx.2]
  have hw_mem (x : ℝ) : w x ∈ Icc (3 / 4 : ℝ) (3 / 2) :=
    ⟨by dsimp [w]; linarith [hu_le x], by dsimp [w]; linarith [hu_ge x]⟩
  have hvar := renyiDiv_nine_tenths_ge_of_pos_weight hρ hw_meas (by norm_num) hw_mem
  have hint_sub (η : Measure ℝ) [IsFiniteMeasure η] :
      Integrable (fun x ↦ clampUnit x - truncExpMean) η :=
    integrable_of_mem_Icc (measurable_clampUnit.sub_const _) (a := -1) (b := 1) fun x ↦
      ⟨by linarith [(clampUnit_mem_Icc x).1], by linarith [(clampUnit_mem_Icc x).2]⟩
  have hint_w_ρ : ∫ x, w x ∂ρ = 1 - 3 * d ^ 2 := by
    dsimp [w]
    rw [integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ s * (clampUnit x - truncExpMean))
        (integrable_const 1) ((hint_sub ρ).const_mul s),
      integral_const, integral_const_mul,
      integral_sub (f := clampUnit) (g := fun _ ↦ truncExpMean) (integrable_clampUnit ρ)
        (integrable_const _),
      integral_const, probReal_univ, one_smul]
    dsimp [s, d, m]; ring
  have hint_sq : Integrable (fun x ↦ (clampUnit x - truncExpMean) ^ 2) truncExpMeasure :=
    integrable_of_mem_Icc ((measurable_clampUnit.sub_const _).pow_const 2) (a := 0) (b := 1)
      fun x ↦ ⟨sq_nonneg _, by nlinarith [(clampUnit_mem_Icc x).1, (clampUnit_mem_Icc x).2]⟩
  have hvar_μ : ∫ x, (clampUnit x - truncExpMean) ^ 2 ∂truncExpMeasure < 7 / 1000 := by
    have hint_c2 : Integrable (fun x ↦ clampUnit x ^ 2) truncExpMeasure :=
      integrable_of_mem_Icc (measurable_clampUnit.pow_const 2) (a := 0) (b := 1) fun x ↦
        ⟨sq_nonneg _, by nlinarith [(clampUnit_mem_Icc x).1, (clampUnit_mem_Icc x).2]⟩
    have hexpand : (fun x ↦ (clampUnit x - truncExpMean) ^ 2) =
        fun x ↦ (clampUnit x ^ 2 - 2 * truncExpMean * clampUnit x) + truncExpMean ^ 2 := by
      ext x; ring
    have hc2_eq : ∫ x, clampUnit x ^ 2 ∂truncExpMeasure = ∫ x, x ^ 2 ∂truncExpMeasure :=
      integral_congr_ae ((clampUnit_ae_eq_id_of_ac Measure.AbsolutelyContinuous.rfl).mono
        fun _ hx ↦ congrArg (· ^ 2) hx)
    rw [hexpand,
      integral_add (f := fun x ↦ clampUnit x ^ 2 - 2 * truncExpMean * clampUnit x)
        (g := fun _ ↦ truncExpMean ^ 2)
        (hint_c2.sub ((integrable_clampUnit truncExpMeasure).const_mul _)) (integrable_const _),
      integral_sub (f := fun x ↦ clampUnit x ^ 2) (g := fun x ↦ 2 * truncExpMean * clampUnit x)
        hint_c2 ((integrable_clampUnit truncExpMeasure).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hc2_eq,
      integral_clampUnit_of_ac Measure.AbsolutelyContinuous.rfl, ← truncExpMean_def,
      integral_sq_truncExpMeasure]
    have hsq_lt : (1 / 72 - 85 / 72 * Real.exp (-12)) / (1 - Real.exp (-12)) < 1 / 72 := by
      rw [div_lt_iff₀ one_sub_exp_neg_twelve_pos]; linarith [Real.exp_pos (-12)]
    nlinarith
  have hint_w9 : Integrable (fun x ↦ (w x)⁻¹ ^ 9) truncExpMeasure :=
    integrable_of_mem_Icc ((hw_meas.inv).pow_const 9) (a := 0) (b := (4 / 3) ^ 9) fun x ↦
      ⟨pow_nonneg (inv_nonneg.mpr (by linarith [(hw_mem x).1])) 9, by
        have hi : (w x)⁻¹ ≤ 4 / 3 := by
          simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) (hw_mem x).1
        exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [(hw_mem x).1])) hi 9⟩
  have hint_w9_μ : ∫ x, (w x)⁻¹ ^ 9 ∂truncExpMeasure ≤ 1 + 10395 / 1000 * d ^ 2 := by
    let Maj : ℝ → ℝ := fun x ↦
      (1 + 9 * s * (clampUnit x - truncExpMean)) + 165 * s ^ 2 * (clampUnit x - truncExpMean) ^ 2
    have hpt (x : ℝ) : (w x)⁻¹ ^ 9 ≤ Maj x := by
      dsimp [w, Maj]
      linarith [inv_pow_nine_le_quad (hu_le x),
        show (s * (clampUnit x - truncExpMean)) ^ 2 = s ^ 2 * (clampUnit x - truncExpMean) ^ 2 by
          ring]
    refine (integral_mono hint_w9 (((integrable_const 1).add
      ((hint_sub truncExpMeasure).const_mul _)).add (hint_sq.const_mul _)) hpt).trans ?_
    dsimp [Maj]
    rw [integral_add (f := fun x ↦ 1 + 9 * s * (clampUnit x - truncExpMean))
        (g := fun x ↦ 165 * s ^ 2 * (clampUnit x - truncExpMean) ^ 2)
        ((integrable_const 1).add ((hint_sub truncExpMeasure).const_mul _))
        (hint_sq.const_mul _),
      integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ 9 * s * (clampUnit x - truncExpMean))
        (integrable_const 1) ((hint_sub truncExpMeasure).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_sub (f := clampUnit) (g := fun _ ↦ truncExpMean)
        (integrable_clampUnit truncExpMeasure) (integrable_const _),
      integral_const, probReal_univ, one_smul,
      integral_clampUnit_of_ac Measure.AbsolutelyContinuous.rfl, ← truncExpMean_def,
      sub_self, mul_zero, add_zero]
    dsimp [s]; nlinarith [hvar_μ, sq_nonneg d]
  have hd2_lt : 3 * d ^ 2 < 1 / 4 := by
    have hd1 : -(833271892 / 10 ^ 10) ≤ d := by dsimp [d]; linarith [hm.1]
    have hd2 : d ≤ 3 / 20 - 833271890 / 10 ^ 10 := by dsimp [d]; linarith [hm.2]
    nlinarith
  have hlog1 : 27 * d ^ 2 ≤ -9 * Real.log (∫ x, w x ∂ρ) := by
    rw [hint_w_ρ]
    have ht := neg_log_one_sub_tangent (y := 3 * d ^ 2) (y₀ := 0) (hd2_lt.trans (by norm_num))
      (by norm_num)
    simp only [sub_zero, Real.log_one, neg_zero, div_one, zero_add] at ht; linarith
  have hpos_int : 0 < ∫ x, (w x)⁻¹ ^ 9 ∂truncExpMeasure := by
    have hge : (2 / 3 : ℝ) ^ 9 ≤ ∫ x, (w x)⁻¹ ^ 9 ∂truncExpMeasure :=
      (by simp : (2 / 3 : ℝ) ^ 9 = ∫ _, (2 / 3 : ℝ) ^ 9 ∂truncExpMeasure).trans_le
        (integral_mono (integrable_const _) hint_w9 fun x ↦
          pow_le_pow_left₀ (by norm_num) (by
            simpa using inv_anti₀ (by linarith [(hw_mem x).1]) (hw_mem x).2) 9)
    exact lt_of_lt_of_le (by positivity) hge
  have hlog2 : Real.log (∫ x, (w x)⁻¹ ^ 9 ∂truncExpMeasure) ≤ 10395 / 1000 * d ^ 2 := by
    linarith [Real.log_le_log hpos_int hint_w9_μ,
      Real.log_le_sub_one_of_pos (show 0 < 1 + 10395 / 1000 * d ^ 2 by positivity)]
  change d ^ 2 ≤ _
  nlinarith [hvar, hlog1, hlog2, sq_nonneg d]

private lemma intervalIntegral_le_simpson_of_deriv4_nonneg {f f1 f2 f3 f4 : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Icc a b, HasDerivAt f1 (f2 x) x) (hf2 : ∀ x ∈ Icc a b, HasDerivAt f2 (f3 x) x)
    (hf3 : ∀ x ∈ Icc a b, HasDerivAt f3 (f4 x) x) (hf_cont : ContinuousOn f (Icc a b))
    (hf4_cont : ContinuousOn f4 (Icc a b)) (hf4_nn : ∀ x ∈ Icc a b, 0 ≤ f4 x) :
    ∫ x in a..b, f x ≤ (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
  set c : ℝ := (a + b) / 2
  set h : ℝ := (b - a) / 2
  have hh : 0 ≤ h := by dsimp [h]; linarith
  let g : ℝ → ℝ := fun u ↦ f (c + u) + f (c - u)
  let g1 : ℝ → ℝ := fun u ↦ f1 (c + u) - f1 (c - u)
  let g2 : ℝ → ℝ := fun u ↦ f2 (c + u) + f2 (c - u)
  let g3 : ℝ → ℝ := fun u ↦ f3 (c + u) - f3 (c - u)
  let g4 : ℝ → ℝ := fun u ↦ f4 (c + u) + f4 (c - u)
  let K : ℝ → ℝ := fun u ↦ (h - u) ^ 3 * (3 * u + h) / 72
  let K1 : ℝ → ℝ := fun u ↦ -(h - u) ^ 2 * u / 6
  let K2 : ℝ → ℝ := fun u ↦ (h - u) * (3 * u - h) / 6
  let K3 : ℝ → ℝ := fun u ↦ (2 * h - 3 * u) / 3
  let Φ : ℝ → ℝ := fun u ↦ K u * g3 u - K1 u * g2 u + K2 u * g1 u - K3 u * g u
  have hmp {u : ℝ} (hu : u ∈ Icc 0 h) : c + u ∈ Icc a b :=
    ⟨by dsimp [c, h] at *; linarith [hu.1], by dsimp [c, h] at *; linarith [hu.2]⟩
  have hmm {u : ℝ} (hu : u ∈ Icc 0 h) : c - u ∈ Icc a b :=
    ⟨by dsimp [c, h] at *; linarith [hu.2], by dsimp [c, h] at *; linarith [hu.1]⟩
  have hΦ_deriv : ∀ u ∈ uIcc 0 h, HasDerivAt Φ (g u + K u * g4 u) u := by
    intro u hu; rw [uIcc_of_le hh] at hu
    have hdp : HasDerivAt (fun v ↦ c + v) 1 u :=
      ((hasDerivAt_const u c).add (hasDerivAt_id u)).congr_deriv (by ring)
    have hdm : HasDerivAt (fun v ↦ c - v) (-1) u :=
      ((hasDerivAt_const u c).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hdg : HasDerivAt g (g1 u) u :=
      (((hf _ (hmp hu)).comp u hdp).add ((hf _ (hmm hu)).comp u hdm)).congr_deriv
        (by dsimp [g1]; ring)
    have hdg1 : HasDerivAt g1 (g2 u) u :=
      (((hf1 _ (hmp hu)).comp u hdp).sub ((hf1 _ (hmm hu)).comp u hdm)).congr_deriv
        (by dsimp [g2]; ring)
    have hdg2 : HasDerivAt g2 (g3 u) u :=
      (((hf2 _ (hmp hu)).comp u hdp).add ((hf2 _ (hmm hu)).comp u hdm)).congr_deriv
        (by dsimp [g3]; ring)
    have hdg3 : HasDerivAt g3 (g4 u) u :=
      (((hf3 _ (hmp hu)).comp u hdp).sub ((hf3 _ (hmm hu)).comp u hdm)).congr_deriv
        (by dsimp [g4]; ring)
    have hdK : HasDerivAt K (K1 u) u :=
      ((((hasDerivAt_const u h).sub (hasDerivAt_id u)).pow 3).mul
        (((hasDerivAt_id u).const_mul 3).add (hasDerivAt_const u h)) |>.div_const 72).congr_deriv
        (by dsimp only [K1, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]; ring)
    have hdK1 : HasDerivAt K1 (K2 u) u :=
      (((((hasDerivAt_const u h).sub (hasDerivAt_id u)).pow 2).neg).mul
        (hasDerivAt_id u) |>.div_const 6).congr_deriv
        (by dsimp only [K2, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply, id_eq]; ring)
    have hdK2 : HasDerivAt K2 (K3 u) u :=
      (((hasDerivAt_const u h).sub (hasDerivAt_id u)).mul
        (((hasDerivAt_id u).const_mul 3).sub (hasDerivAt_const u h)) |>.div_const 6).congr_deriv
        (by dsimp only [K3, Pi.sub_apply, id_eq]; ring)
    have hdK3 : HasDerivAt K3 (-1) u :=
      (((hasDerivAt_const u (2 * h)).sub ((hasDerivAt_id u).const_mul 3)).div_const 3).congr_deriv
        (by ring)
    exact ((((hdK.mul hdg3).sub (hdK1.mul hdg2)).add (hdK2.mul hdg1)).sub
      (hdK3.mul hdg)).congr_deriv (by ring)
  have hg_int : IntervalIntegrable g volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
      ((hf_cont.comp (continuousOn_const.add continuousOn_id) fun _ hu ↦ hmp hu).add
        (hf_cont.comp (continuousOn_const.sub continuousOn_id) fun _ hu ↦ hmm hu)).integrableOn_Icc
  have hKg4_int : IntervalIntegrable (fun u ↦ K u * g4 u) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
      (((by dsimp [K]; fun_prop : ContinuousOn K (Icc 0 h))).mul
        ((hf4_cont.comp (continuousOn_const.add continuousOn_id) fun _ hu ↦ hmp hu).add
          (hf4_cont.comp (continuousOn_const.sub continuousOn_id)
            fun _ hu ↦ hmm hu))).integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hg_int.add hKg4_int)
  rw [intervalIntegral.integral_add hg_int hKg4_int] at hftc
  have hrem_nn : 0 ≤ ∫ u in (0 : ℝ)..h, K u * g4 u :=
    intervalIntegral.integral_nonneg hh fun u hu ↦ mul_nonneg
      (by dsimp [K]; exact div_nonneg (mul_nonneg (pow_nonneg (by linarith [hu.2]) 3)
        (by linarith [hu.1])) (by norm_num))
      (add_nonneg (hf4_nn _ (hmp hu)) (hf4_nn _ (hmm hu)))
  have hsplit : ∫ x in a..b, f x = ∫ u in (0 : ℝ)..h, g u := by
    have hac : IntervalIntegrable f volume a c :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by dsimp [c]; linarith)).mpr
        (hf_cont.mono (Icc_subset_Icc_right (by dsimp [c]; linarith))).integrableOn_Icc
    have hcb : IntervalIntegrable f volume c b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by dsimp [c]; linarith)).mpr
        (hf_cont.mono (Icc_subset_Icc_left (by dsimp [c]; linarith))).integrableOn_Icc
    rw [← intervalIntegral.integral_add_adjacent_intervals hac hcb]
    have h1 : ∫ u in (0 : ℝ)..h, f (c + u) = ∫ x in c..b, f x := by
      have hc1 := intervalIntegral.integral_comp_add_right f c (a := 0) (b := h)
      simp only [add_comm _ c] at hc1
      rwa [show c + 0 = c by ring, show c + h = b by dsimp [c, h]; ring] at hc1
    have h2 : ∫ u in (0 : ℝ)..h, f (c - u) = ∫ x in a..c, f x := by
      have hc2 := intervalIntegral.integral_comp_sub_left f c (a := 0) (b := h)
      rwa [show c - h = a by dsimp [c, h]; ring, show c - 0 = c by ring] at hc2
    have hi1 : IntervalIntegrable (fun u ↦ f (c + u)) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
        (hf_cont.comp (continuousOn_const.add continuousOn_id) fun _ hu ↦ hmp hu).integrableOn_Icc
    have hi2 : IntervalIntegrable (fun u ↦ f (c - u)) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
        (hf_cont.comp (continuousOn_const.sub continuousOn_id) fun _ hu ↦ hmm hu).integrableOn_Icc
    dsimp [g]; rw [intervalIntegral.integral_add hi1 hi2, h1, h2, add_comm]
  have hΦ_diff : Φ h - Φ 0 = (b - a) / 6 * (f a + 4 * f c + f b) := by
    dsimp [Φ, K, K1, K2, K3, g, g1, g2, g3]
    rw [show c + h = b by dsimp [c, h]; ring, show c - h = a by dsimp [c, h]; ring]
    simp only [add_zero, sub_zero, mul_zero, zero_add]; dsimp [h]; ring
  linarith

private lemma hasDerivAt_inv_pow_mul_exp {t x : ℝ} (hx : 1 - t * x ≠ 0) (k : ℕ) :
    HasDerivAt (fun y ↦ (1 - t * y)⁻¹ ^ k * (12 * Real.exp (-12 * y)))
      (((k : ℝ) * t * (1 - t * x)⁻¹ ^ (k + 1) - 12 * (1 - t * x)⁻¹ ^ k) *
        (12 * Real.exp (-12 * x))) x := by
  have hlin : HasDerivAt (fun y ↦ 1 - t * y) (-t) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul t)).congr_deriv (by ring)
  have hd_inv : HasDerivAt (fun y ↦ (1 - t * y)⁻¹) (t * (1 - t * x)⁻¹ ^ 2) x :=
    (hlin.inv hx).congr_deriv (by field_simp [hx])
  have hd_pow : HasDerivAt (fun y ↦ (1 - t * y)⁻¹ ^ k)
      ((k : ℝ) * t * (1 - t * x)⁻¹ ^ (k + 1)) x := by
    refine (hd_inv.pow k).congr_deriv ?_
    cases k with
    | zero => simp
    | succ m => push_cast; ring
  have hd_exp : HasDerivAt (fun y ↦ 12 * Real.exp (-12 * y)) (-12 * (12 * Real.exp (-12 * x))) x :=
    (((hasDerivAt_id x).const_mul (-12)).exp.const_mul 12).congr_deriv (by simp only [id_eq]; ring)
  exact (hd_pow.mul hd_exp).congr_deriv (by ring)

private lemma simpson16_truncExp_weight_le {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    ∫ x, (1 - t * clampUnit x)⁻¹ ^ 9 ∂truncExpMeasure ≤
      ((1 + (1 - t)⁻¹ ^ 9 * (4978707 / 10 ^ 8) ^ 4 +
        4 * ∑ k ∈ Finset.range 16,
          (1 - t * ((2 * k + 1 : ℕ) : ℝ) / 32)⁻¹ ^ 9 *
            ((4978707 / 10 ^ 8) ^ ((2 * k + 1) / 8) * (6872893 / 10 ^ 7) ^ ((2 * k + 1) % 8)) +
        2 * ∑ k ∈ Finset.range 15,
          (1 - t * ((2 * (k + 1) : ℕ) : ℝ) / 32)⁻¹ ^ 9 *
            ((4978707 / 10 ^ 8) ^ ((2 * (k + 1)) / 8) *
              (6872893 / 10 ^ 7) ^ ((2 * (k + 1)) % 8))) / 8) /
        (1 - 614421236 / 10 ^ 14) := by
  let E : ℝ → ℝ := fun x ↦ 12 * Real.exp (-12 * x)
  let f : ℝ → ℝ := fun x ↦ (1 - t * x)⁻¹ ^ 9 * E x
  let f1 : ℝ → ℝ := fun x ↦ (9 * t * (1 - t * x)⁻¹ ^ 10 - 12 * (1 - t * x)⁻¹ ^ 9) * E x
  let f2 : ℝ → ℝ := fun x ↦
    (90 * t ^ 2 * (1 - t * x)⁻¹ ^ 11 - 216 * t * (1 - t * x)⁻¹ ^ 10 + 144 * (1 - t * x)⁻¹ ^ 9) * E x
  let f3 : ℝ → ℝ := fun x ↦
    (990 * t ^ 3 * (1 - t * x)⁻¹ ^ 12 - 3240 * t ^ 2 * (1 - t * x)⁻¹ ^ 11 +
      3888 * t * (1 - t * x)⁻¹ ^ 10 - 1728 * (1 - t * x)⁻¹ ^ 9) * E x
  let f4 : ℝ → ℝ := fun x ↦
    (11880 * t ^ 4 * (1 - t * x)⁻¹ ^ 13 - 47520 * t ^ 3 * (1 - t * x)⁻¹ ^ 12 +
      77760 * t ^ 2 * (1 - t * x)⁻¹ ^ 11 - 62208 * t * (1 - t * x)⁻¹ ^ 10 +
      20736 * (1 - t * x)⁻¹ ^ 9) * E x
  have hpos_1tx : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 - t * x := fun x hx ↦ by nlinarith [hx.2]
  have hf_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f1 x) x := fun x hx ↦
    (hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 9).congr_deriv (by norm_num [f1, E])
  have hf1_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f2 x) x := fun x hx ↦
    (((hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 10).const_mul (9 * t)).sub
      ((hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 9).const_mul 12)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [f1, E]; ring)
      |>.congr_deriv (by dsimp [f2, E]; ring)
  have hf2_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f2 (f3 x) x := fun x hx ↦
    ((((hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 11).const_mul (90 * t ^ 2)).sub
      ((hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 10).const_mul (216 * t))).add
      ((hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 9).const_mul 144)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [f2, E]; ring)
      |>.congr_deriv (by dsimp [f3, E]; ring)
  have hf3_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f3 (f4 x) x := fun x hx ↦
    (((((hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 12).const_mul (990 * t ^ 3)).sub
      ((hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 11).const_mul (3240 * t ^ 2))).add
      ((hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 10).const_mul (3888 * t))).sub
      ((hasDerivAt_inv_pow_mul_exp (hpos_1tx x hx).ne' 9).const_mul 1728)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [f3, E]; ring)
      |>.congr_deriv (by dsimp [f4, E]; ring)
  have hinv_c : ContinuousOn (fun x ↦ (1 - t * x)⁻¹) (Icc 0 1) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
      fun x hx ↦ (hpos_1tx x hx).ne'
  have hf_cont : ContinuousOn f (Icc 0 1) := (hinv_c.pow 9).mul (by dsimp [E]; fun_prop)
  have hf4_cont : ContinuousOn f4 (Icc 0 1) :=
    ((((((continuousOn_const.mul (hinv_c.pow 13)).sub
      (continuousOn_const.mul (hinv_c.pow 12))).add
      (continuousOn_const.mul (hinv_c.pow 11))).sub
      (continuousOn_const.mul (hinv_c.pow 10))).add
      (continuousOn_const.mul (hinv_c.pow 9))).mul (by dsimp [E]; fun_prop))
  have hf4_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f4 x := fun x hx ↦ by
    set b : ℝ := 1 - t * x
    have hb : 0 < b := hpos_1tx x hx
    have hid : f4 x = b⁻¹ ^ 13 * E x *
        ((144 * b ^ 2 - 216 * t * b + 90 * t ^ 2) ^ 2 +
          36 * t ^ 2 * (12 * b - 10 * t) ^ 2 + 180 * t ^ 4) := by
      dsimp [f4, b]; field_simp [hb.ne']; ring
    rw [hid]; have hE : 0 < E x := by dsimp [E]; positivity
    positivity
  have hsub_k (k : ℕ) (hk : k < 16) : Icc ((k : ℝ) / 16) (((k + 1 : ℕ) : ℝ) / 16) ⊆ Icc 0 1 := by
    have hk1 : ((k + 1 : ℕ) : ℝ) / 16 ≤ 1 :=
      (div_le_one (by norm_num)).mpr (by exact_mod_cast (show k + 1 ≤ 16 from hk))
    exact fun y hy ↦ ⟨le_trans (by positivity) hy.1, hy.2.trans hk1⟩
  have hpanel (k : ℕ) (hk : k < 16) :
      ∫ x in ((k : ℝ) / 16)..(((k + 1 : ℕ) : ℝ) / 16), f x ≤
        (1 / 96 : ℝ) * (f ((2 * k : ℕ) / 32) + 4 * f ((2 * k + 1 : ℕ) / 32) +
          f ((2 * (k + 1) : ℕ) / 32)) := by
    have hsub := hsub_k k hk
    refine (intervalIntegral_le_simpson_of_deriv4_nonneg (by push_cast; linarith)
      (fun x hx ↦ hf_d x (hsub hx)) (fun x hx ↦ hf1_d x (hsub hx))
      (fun x hx ↦ hf2_d x (hsub hx)) (fun x hx ↦ hf3_d x (hsub hx))
      (hf_cont.mono hsub) (hf4_cont.mono hsub) (fun x hx ↦ hf4_nn x (hsub hx))).trans_eq ?_
    rw [show (((k + 1 : ℕ) : ℝ) / 16 - (k : ℝ) / 16) / 6 = 1 / 96 by push_cast; ring,
      show ((k : ℝ) / 16 + ((k + 1 : ℕ) : ℝ) / 16) / 2 = ((2 * k + 1 : ℕ) : ℝ) / 32 by
        push_cast; ring,
      show (k : ℝ) / 16 = ((2 * k : ℕ) : ℝ) / 32 by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) / 16 = ((2 * (k + 1) : ℕ) : ℝ) / 32 by push_cast; ring]
  have hsum_eq : ∫ x in (0 : ℝ)..1, f x =
      ∑ k ∈ Finset.range 16, ∫ x in ((k : ℝ) / 16)..(((k + 1 : ℕ) : ℝ) / 16), f x := by
    simpa using (intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) / 16) (n := 16) fun k hk ↦
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by push_cast; linarith)).mpr
          (hf_cont.mono (hsub_k k hk)).integrableOn_Icc).symm
  have he3_le : Real.exp (-3) ≤ 4978707 / 10 ^ 8 := by
    have he3_gt : (2.7182818283 : ℝ) ^ 3 < Real.exp 3 := by
      calc (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr; exact Real.exp_one_gt_d9
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) he3_gt.le).trans (by norm_num)
  have hr_le : Real.exp (-3 / 8) ≤ 6872893 / 10 ^ 7 := by
    have hgt : (10 ^ 7 / 6872893 : ℝ) ≤ Real.exp (3 / 8) :=
      (by norm_num [Finset.sum_range_succ, Nat.factorial] :
        (10 ^ 7 / 6872893 : ℝ) ≤ ∑ i ∈ Finset.range 8, (3 / 8 : ℝ) ^ i / i.factorial).trans
        (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    rw [show (-3 / 8 : ℝ) = -(3 / 8) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity) hgt).trans (by norm_num)
  have hnode (j : ℕ) (hj : j ≤ 32) :
      f ((j : ℝ) / 32) ≤ 12 * ((1 - t * (j : ℝ) / 32)⁻¹ ^ 9 *
        ((4978707 / 10 ^ 8) ^ (j / 8) * (6872893 / 10 ^ 7) ^ (j % 8))) := by
    have h1tj : 0 < 1 - t * (j : ℝ) / 32 := by
      have : (j : ℝ) ≤ 32 := by exact_mod_cast hj
      nlinarith
    have hexp_eq : Real.exp (-12 * ((j : ℝ) / 32)) =
        Real.exp (-3) ^ (j / 8) * Real.exp (-3 / 8) ^ (j % 8) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      have hdivR : (8 : ℝ) * ((j / 8 : ℕ) : ℝ) + ((j % 8 : ℕ) : ℝ) = (j : ℝ) := by
        exact_mod_cast Nat.div_add_mod j 8
      linarith
    dsimp [f, E]
    rw [show t * ((j : ℝ) / 32) = t * (j : ℝ) / 32 by ring, hexp_eq,
      show (1 - t * (j : ℝ) / 32)⁻¹ ^ 9 * (12 * (Real.exp (-3) ^ (j / 8) *
        Real.exp (-3 / 8) ^ (j % 8))) =
        12 * ((1 - t * (j : ℝ) / 32)⁻¹ ^ 9 *
          (Real.exp (-3) ^ (j / 8) * Real.exp (-3 / 8) ^ (j % 8))) by ring]
    gcongr
  have hint_eq : ∫ x, (1 - t * clampUnit x)⁻¹ ^ 9 ∂truncExpMeasure =
      (∫ x in (0 : ℝ)..1, f x) / (1 - Real.exp (-12)) := by
    rw [integral_truncExpMeasure_eq]; congr 1
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx; rw [clampUnit_eq_self_of_mem_Icc hx]
  have hsum_f : ∑ k ∈ Finset.range 16,
      (1 / 96 : ℝ) * (f ((2 * k : ℕ) / 32) + 4 * f ((2 * k + 1 : ℕ) / 32) +
        f ((2 * (k + 1) : ℕ) / 32)) =
      (1 / 96 : ℝ) * (f ((0 : ℕ) / 32) + f ((32 : ℕ) / 32) +
        4 * ∑ k ∈ Finset.range 16, f ((2 * k + 1 : ℕ) / 32) +
        2 * ∑ k ∈ Finset.range 15, f ((2 * (k + 1) : ℕ) / 32)) := by
    norm_num [Finset.sum_range_succ]; ring
  have hint_le : ∫ x in (0 : ℝ)..1, f x ≤
      (1 + (1 - t)⁻¹ ^ 9 * (4978707 / 10 ^ 8) ^ 4 +
        4 * ∑ k ∈ Finset.range 16,
          (1 - t * ((2 * k + 1 : ℕ) : ℝ) / 32)⁻¹ ^ 9 *
            ((4978707 / 10 ^ 8) ^ ((2 * k + 1) / 8) * (6872893 / 10 ^ 7) ^ ((2 * k + 1) % 8)) +
        2 * ∑ k ∈ Finset.range 15,
          (1 - t * ((2 * (k + 1) : ℕ) : ℝ) / 32)⁻¹ ^ 9 *
            ((4978707 / 10 ^ 8) ^ ((2 * (k + 1)) / 8) *
              (6872893 / 10 ^ 7) ^ ((2 * (k + 1)) % 8))) / 8 := by
    rw [hsum_eq]
    refine (Finset.sum_le_sum fun k hk ↦ hpanel k (Finset.mem_range.mp hk)).trans ?_
    rw [hsum_f]
    have hn0 : f ((0 : ℕ) / 32) ≤ 12 := (hnode 0 (by omega)).trans_eq (by norm_num)
    have hn32 : f ((32 : ℕ) / 32) ≤ 12 * ((1 - t)⁻¹ ^ 9 * (4978707 / 10 ^ 8) ^ 4) :=
      (hnode 32 (by omega)).trans_eq (by
        rw [show (32 : ℕ) / 8 = 4 by norm_num, show (32 : ℕ) % 8 = 0 by norm_num]
        push_cast; ring)
    have hs_odd : ∑ k ∈ Finset.range 16, f ((2 * k + 1 : ℕ) / 32) ≤
        ∑ k ∈ Finset.range 16, 12 * ((1 - t * ((2 * k + 1 : ℕ) : ℝ) / 32)⁻¹ ^ 9 *
          ((4978707 / 10 ^ 8) ^ ((2 * k + 1) / 8) * (6872893 / 10 ^ 7) ^ ((2 * k + 1) % 8))) :=
      Finset.sum_le_sum fun k hk ↦ hnode (2 * k + 1) (by have := Finset.mem_range.mp hk; omega)
    have hs_even : ∑ k ∈ Finset.range 15, f ((2 * (k + 1) : ℕ) / 32) ≤
        ∑ k ∈ Finset.range 15, 12 * ((1 - t * ((2 * (k + 1) : ℕ) : ℝ) / 32)⁻¹ ^ 9 *
          ((4978707 / 10 ^ 8) ^ ((2 * (k + 1)) / 8) *
            (6872893 / 10 ^ 7) ^ ((2 * (k + 1)) % 8))) :=
      Finset.sum_le_sum fun k hk ↦ hnode (2 * (k + 1)) (by have := Finset.mem_range.mp hk; omega)
    rw [← Finset.mul_sum] at hs_odd hs_even
    linarith
  rw [hint_eq]
  have hZ_gt : 1 - (614421236 : ℝ) / 10 ^ 14 < 1 - Real.exp (-12) := by
    linarith [exp_neg_twelve_bounds.2]
  have hnum_nn : 0 ≤ ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (hpos_1tx x hx).le) 9) (by dsimp [E]; positivity)
  exact (div_le_div_of_nonneg_left hnum_nn (by norm_num) hZ_gt.le).trans
    (div_le_div_of_nonneg_right hint_le (by norm_num))

private lemma log_le_of_dyadic {I B CB : ℝ} (jB : ℕ) (hI_pos : 0 < I) (hIB : I ≤ B)
    (hw₀ : 0 ≤ 1 - B / 2 ^ jB) (hw₁ : 1 - B / 2 ^ jB < 1)
    (hCB : (jB : ℝ) * 0.6931471808 -
      ∑ k ∈ Finset.range 8, (1 - B / 2 ^ jB) ^ (k + 1) / (k + 1 : ℝ) ≤ CB) :
    Real.log I ≤ CB := by
  have hlogI : Real.log I ≤ Real.log B := Real.log_le_log hI_pos hIB
  have hBeq : B = (2 : ℝ) ^ jB * (1 - (1 - B / 2 ^ jB)) := by
    have h2 : (2 : ℝ) ^ jB ≠ 0 := by positivity
    field_simp [h2]; ring
  have hlogB : Real.log B = (jB : ℝ) * Real.log 2 - (-Real.log (1 - (1 - B / 2 ^ jB))) := by
    conv_lhs => rw [hBeq]
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]; ring
  linarith [sum_pow_div_le_neg_log_one_sub hw₀ hw₁,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg jB)]

private lemma weight_integral_pos {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    0 < ∫ x, (1 - t * clampUnit x)⁻¹ ^ 9 ∂truncExpMeasure := by
  have hint : Integrable (fun x ↦ (1 - t * clampUnit x)⁻¹ ^ 9) truncExpMeasure :=
    integrable_of_mem_Icc
      ((((measurable_const.sub (measurable_clampUnit.const_mul t)).inv).pow_const 9))
      (a := 0) (b := (1 - t)⁻¹ ^ 9) fun x ↦ by
        have hx := clampUnit_mem_Icc x
        have hpos : 0 < 1 - t * clampUnit x := by nlinarith [hx.2]
        exact ⟨pow_nonneg (inv_nonneg.mpr hpos.le) 9,
          pow_le_pow_left₀ (inv_nonneg.mpr hpos.le)
            (inv_anti₀ (sub_pos.mpr ht₁) (by nlinarith [hx.2])) 9⟩
  have hlow : (1 : ℝ) ≤ ∫ x, (1 - t * clampUnit x)⁻¹ ^ 9 ∂truncExpMeasure :=
    (by simp : (1 : ℝ) = ∫ _, (1 : ℝ) ∂truncExpMeasure).trans_le
      (integral_mono (integrable_const 1) hint fun x ↦ by
        have hx := clampUnit_mem_Icc x
        exact one_le_pow₀ ((one_le_inv₀ (by nlinarith [hx.2])).mpr (by nlinarith [hx.1])))
  linarith

private lemma log_weight_le_half :
    Real.log (∫ x, (1 - 1 / 2 * clampUnit x)⁻¹ ^ 9 ∂truncExpMeasure) ≤ 26107 / 50000 :=
  log_le_of_dyadic (B := 1685629 / 1000000) 1 (weight_integral_pos (by norm_num) (by norm_num))
    ((simpson16_truncExp_weight_le (by norm_num) (by norm_num)).trans
      (by norm_num [Finset.sum_range_succ]))
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma log_weight_le_three_quarters :
    Real.log (∫ x, (1 - 3 / 4 * clampUnit x)⁻¹ ^ 9 ∂truncExpMeasure) ≤ 1524493 / 1000000 :=
  log_le_of_dyadic (B := 2296211 / 500000) 3 (weight_integral_pos (by norm_num) (by norm_num))
    ((simpson16_truncExp_weight_le (by norm_num) (by norm_num)).trans
      (by norm_num [Finset.sum_range_succ]))
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma log_weight_le_313_400 :
    Real.log (∫ x, (1 - 313 / 400 * clampUnit x)⁻¹ ^ 9 ∂truncExpMeasure) ≤ 1018739 / 500000 :=
  log_le_of_dyadic (B := 7671229 / 1000000) 3 (weight_integral_pos (by norm_num) (by norm_num))
    ((simpson16_truncExp_weight_le (by norm_num) (by norm_num)).trans
      (by norm_num [Finset.sum_range_succ]))
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma log_weight_le_four_fifths :
    Real.log (∫ x, (1 - 4 / 5 * clampUnit x)⁻¹ ^ 9 ∂truncExpMeasure) ≤ 1217703 / 500000 :=
  log_le_of_dyadic (B := 2284083 / 200000) 4 (weight_integral_pos (by norm_num) (by norm_num))
    ((simpson16_truncExp_weight_le (by norm_num) (by norm_num)).trans
      (by norm_num [Finset.sum_range_succ]))
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma panel_transport_bound {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ truncExpMeasure) {a b t CB : ℝ} (jy : ℕ)
    (ha : 3 / 20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hlogW : Real.log (∫ x, (1 - t * clampUnit x)⁻¹ ^ 9 ∂truncExpMeasure) ≤ CB)
    (hwy₀ : 0 ≤ 1 - (2 : ℝ) ^ jy * (1 - t * ((a + b) / 2)))
    (hwy₁ : 1 - (2 : ℝ) ^ jy * (1 - t * ((a + b) / 2)) < 1)
    (hqa : (a - 833271890 / 10 ^ 10) ^ 2 ≤ 2 * (37699 / 1000000) *
      (9 * ((jy : ℝ) * 0.6931471803 +
        (∑ k ∈ Finset.range 8,
          (1 - (2 : ℝ) ^ jy * (1 - t * ((a + b) / 2))) ^ (k + 1) / (k + 1 : ℝ)) +
        (t * a - t * ((a + b) / 2)) / (1 - t * ((a + b) / 2))) - CB))
    (hqb : (b - 833271890 / 10 ^ 10) ^ 2 ≤ 2 * (37699 / 1000000) *
      (9 * ((jy : ℝ) * 0.6931471803 +
        (∑ k ∈ Finset.range 8,
          (1 - (2 : ℝ) ^ jy * (1 - t * ((a + b) / 2))) ^ (k + 1) / (k + 1 : ℝ)) +
        (t * b - t * ((a + b) / 2)) / (1 - t * ((a + b) / 2))) - CB))
    (hm : ∫ x, clampUnit x ∂ρ ∈ Icc a b) :
    (∫ x, clampUnit x ∂ρ - truncExpMean) ^ 2 ≤
      2 * (37699 / 1000000) *
        (InformationTheory.renyiDiv (ENNReal.ofReal (9 / 10)) ρ truncExpMeasure).toReal := by
  let m : ℝ := ∫ x, clampUnit x ∂ρ
  let y₀ : ℝ := t * ((a + b) / 2)
  let wy : ℝ := 1 - (2 : ℝ) ^ jy * (1 - y₀)
  let nl : ℝ := (jy : ℝ) * 0.6931471803 + ∑ k ∈ Finset.range 8, wy ^ (k + 1) / (k + 1 : ℝ)
  let L : ℝ → ℝ := fun u ↦ 9 * (nl + (t * u - y₀) / (1 - y₀)) - CB
  let Q : ℝ → ℝ := fun u ↦ (u - 833271890 / 10 ^ 10) ^ 2 - 2 * (37699 / 1000000) * L u
  have hy₀_lt : y₀ < 1 := by dsimp [y₀]; nlinarith
  have htm_lt : t * m < 1 := by nlinarith [show m ≤ b from hm.2]
  let w : ℝ → ℝ := fun x ↦ 1 - t * clampUnit x
  have hw_meas : Measurable w := measurable_const.sub (measurable_clampUnit.const_mul t)
  have hvar := renyiDiv_nine_tenths_ge_of_pos_weight (w := w) (m_lo := 1 - t) (m_hi := 1) hρ
    hw_meas (sub_pos.mpr ht₁) fun x ↦
      ⟨by dsimp [w]; nlinarith [(clampUnit_mem_Icc x).2],
       by dsimp [w]; nlinarith [(clampUnit_mem_Icc x).1]⟩
  have hint_w_ρ : ∫ x, w x ∂ρ = 1 - t * m := by
    dsimp [w, m]
    rw [integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ t * clampUnit x) (integrable_const 1)
      ((integrable_clampUnit ρ).const_mul t), integral_const, probReal_univ, one_smul,
      integral_const_mul]
  have h1y₀_eq : 1 - y₀ = ((2 : ℝ) ^ jy)⁻¹ * (1 - wy) := by
    have h2 : (2 : ℝ) ^ jy ≠ 0 := by positivity
    dsimp [wy]; field_simp [h2]; ring
  have h1wy_pos : 0 < 1 - wy := sub_pos.mpr hwy₁
  have hnl_y₀ : nl ≤ -Real.log (1 - y₀) := by
    have hlog_eq : -Real.log (1 - y₀) = (jy : ℝ) * Real.log 2 + (-Real.log (1 - wy)) := by
      rw [h1y₀_eq, Real.log_mul (by positivity) h1wy_pos.ne', Real.log_inv, Real.log_pow]; ring
    dsimp [nl]
    linarith [sum_pow_div_le_neg_log_one_sub hwy₀ hwy₁, hlog_eq,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg jy)]
  have hD_ge : L m ≤
      (InformationTheory.renyiDiv (ENNReal.ofReal (9 / 10)) ρ truncExpMeasure).toReal := by
    rw [hint_w_ρ] at hvar; dsimp [L, w] at hvar ⊢
    linarith [hvar, hlogW, neg_log_one_sub_tangent htm_lt hy₀_lt, hnl_y₀]
  obtain ⟨hμ_lo, hμ_hi⟩ := truncExpMean_bounds
  have hm_sq : (m - truncExpMean) ^ 2 ≤ (m - 833271890 / 10 ^ 10) ^ 2 := by
    have : 0 ≤ m - truncExpMean := by linarith [show a ≤ m from hm.1]
    have : m - truncExpMean ≤ m - 833271890 / 10 ^ 10 := by linarith
    nlinarith
  have hQa : Q a ≤ 0 := by dsimp [Q, L, nl, wy, y₀]; linarith [hqa]
  have hQb : Q b ≤ 0 := by dsimp [Q, L, nl, wy, y₀]; linarith [hqb]
  have hQ_le : Q m ≤ 0 := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hma : m = a := le_antisymm hm.2 hm.1
      rwa [hma]
    · set θ : ℝ := (m - a) / (b - a)
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hlt.le)
      have hθ1 : 0 ≤ 1 - θ := by
        dsimp [θ]; rw [one_sub_div hba]; exact div_nonneg (by linarith [hm.2]) (by linarith)
      have hm_comb : m = (1 - θ) * a + θ * b := by dsimp [θ]; field_simp [hba]; ring
      have hQ_ident : Q m = (1 - θ) * Q a + θ * Q b - θ * (1 - θ) * (b - a) ^ 2 := by
        rw [hm_comb]; dsimp [Q, L]; ring
      have hq4 : 0 ≤ θ * (1 - θ) * (b - a) ^ 2 := mul_nonneg (mul_nonneg hθ0 hθ1) (sq_nonneg _)
      rw [hQ_ident]
      linarith [mul_nonpos_of_nonneg_of_nonpos hθ1 hQa, mul_nonpos_of_nonneg_of_nonpos hθ0 hQb]
  dsimp [Q] at hQ_le; linarith

/-- **Certified upper bound on `coordTransportConst (9 / 10) truncExpMeasure id`**:
`coordTransportConst (9 / 10) truncExpMeasure id ≤ 37699 / 1000000` (true value `≈ 0.0376915`). -/
theorem coordTransportConst_nine_tenths_truncExpMeasure_le :
    coordTransportConst (9 / 10) truncExpMeasure id ≤ 37699 / 1000000 := by
  rw [← coordTransportConst_truncExpMeasure_clampUnit]
  refine coordTransportConst_le_of_forall (by norm_num) fun ρ hρ hρ_ac _ _ ↦ ?_
  have _ : IsProbabilityMeasure ρ := hρ
  have hm_Icc : ∫ x, clampUnit x ∂ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨(by simp : (0 : ℝ) = ∫ _, (0 : ℝ) ∂ρ).trans_le
      (integral_mono (integrable_const 0) (integrable_clampUnit ρ) fun x ↦ (clampUnit_mem_Icc x).1),
     (integral_mono (integrable_clampUnit ρ) (integrable_const 1)
      fun x ↦ (clampUnit_mem_Icc x).2).trans_eq (by simp)⟩
  rw [integral_clampUnit_of_ac Measure.AbsolutelyContinuous.rfl, ← truncExpMean_def]
  set m : ℝ := ∫ x, clampUnit x ∂ρ
  rcases le_total m (3 / 20) with h0 | h0
  · exact near_mean_transport_bound hρ_ac ⟨hm_Icc.1, h0⟩
  rcases le_total m (87 / 200) with h1 | h1
  · exact panel_transport_bound hρ_ac 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_half (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h0, h1⟩
  rcases le_total m (69 / 100) with h2 | h2
  · exact panel_transport_bound hρ_ac 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_three_quarters (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h1, h2⟩
  rcases le_total m (151 / 200) with h3 | h3
  · exact panel_transport_bound hρ_ac 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_313_400 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h2, h3⟩
  rcases le_total m (157 / 200) with h4 | h4
  · exact panel_transport_bound hρ_ac 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_313_400 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h3, h4⟩
  rcases le_total m (4 / 5) with h5 | h5
  · exact panel_transport_bound hρ_ac 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_313_400 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h4, h5⟩
  rcases le_total m (81 / 100) with h6 | h6
  · exact panel_transport_bound hρ_ac 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_313_400 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h5, h6⟩
  rcases le_total m (41 / 50) with h7 | h7
  · exact panel_transport_bound hρ_ac 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_313_400 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h6, h7⟩
  rcases le_total m (83 / 100) with h8 | h8
  · exact panel_transport_bound hρ_ac 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_313_400 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h7, h8⟩
  rcases le_total m (17 / 20) with h9 | h9
  · exact panel_transport_bound hρ_ac 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_313_400 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h8, h9⟩
  rcases le_total m (9 / 10) with h10 | h10
  · exact panel_transport_bound hρ_ac 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_four_fifths (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h9, h10⟩
  · exact panel_transport_bound hρ_ac 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) log_weight_le_four_fifths (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) ⟨h10, hm_Icc.2⟩

end RenyiTransportBound

/-! ### 5. Rényi rate, Theorem 2 sample-mean tail bound, and $n = 10$ ($> 67\times$) improvement -/

section TailImprovement

/-- **Per-sample Rényi exponential rate** at order `α` and tilt `l` for the event
$\overline{X}_n \ge 1 / 2$ in Theorem 2 (`ex:continuous`, lines 872–874). -/
noncomputable def truncExpRenyiRateAt (α l : ℝ) : ℝ :=
  l * (1 / 2 - truncExpMean) -
    coordTransportConst α truncExpMeasure id * l ^ 2 / 2 +
    renyiCorrection α truncExpMeasure id l

/-- Definitional unfolding of `truncExpRenyiRateAt`. -/
theorem truncExpRenyiRateAt_def (α l : ℝ) :
    truncExpRenyiRateAt α l =
      l * (1 / 2 - truncExpMean) -
        coordTransportConst α truncExpMeasure id * l ^ 2 / 2 +
        renyiCorrection α truncExpMeasure id l := by rfl

/-- **Certified lower bound `2.921 < truncExpRenyiRateAt (9 / 10) 13`** matching Example 1
(`ex:continuous`, true value `≈ 2.92173`). -/
theorem truncExpRenyiRateAt_nine_tenths_thirteen_gt :
    2.921 < truncExpRenyiRateAt (9 / 10) 13 := by
  rw [truncExpRenyiRateAt_def, renyiCorrection_truncExpMeasure_nine_tenths_thirteen]
  have hk_le := coordTransportConst_nine_tenths_truncExpMeasure_le
  have hμ_hi := truncExpMean_bounds.2
  have he1_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he03_le : Real.exp (-3 / 10) ≤ 740818222 / 10 ^ 9 := by
    have hgt : (10 ^ 9 / 740818222 : ℝ) ≤ Real.exp (3 / 10) :=
      (by norm_num [Finset.sum_range_succ, Nat.factorial] :
        (10 ^ 9 / 740818222 : ℝ) ≤ ∑ i ∈ Finset.range 8, (3 / 10 : ℝ) ^ i / i.factorial).trans
        (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    rw [show (-3 / 10 : ℝ) = -(3 / 10) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity) hgt).trans (by norm_num)
  have hexp03_pos : 0 < 1 - Real.exp (-3 / 10) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 / 10 : ℝ) < 0)]
  set R : ℝ := 3 * (Real.exp 1 - 1) / (10 * (1 - Real.exp (-3 / 10)))
  have hR_pos : 0 < R := by dsimp [R]; exact div_pos (by linarith) (by positivity)
  set R_hi : ℝ := 3 * (2.7182818286 - 1) / (10 * (1 - 740818222 / 10 ^ 9))
  have hR_le : R ≤ R_hi := by
    dsimp [R, R_hi]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set w : ℝ := 1 - R / 2
  set w_lo : ℝ := 1 - R_hi / 2
  have hw_lo_pos : 0 < w_lo := by dsimp [w_lo, R_hi]; norm_num
  have hw_ge : w_lo ≤ w := sub_le_sub_left (div_le_div_of_nonneg_right hR_le zero_le_two) 1
  have hw_nn : 0 ≤ w := hw_lo_pos.le.trans hw_ge
  have hw_lt1 : w < 1 := by dsimp [w]; linarith [hR_pos]
  have hlogR : Real.log R ≤ 0.6931471808 - (w_lo + w_lo ^ 2 / 2) := by
    have hsplit : Real.log R = Real.log 2 + Real.log (1 - w) := by
      have hw_eq : 1 - w = R / 2 := by dsimp [w]; ring
      rw [hw_eq, ← Real.log_mul two_pos.ne' (div_pos hR_pos two_pos).ne',
        mul_div_cancel₀ _ two_pos.ne']
    have hsum := sum_pow_div_le_neg_log_one_sub hw_nn hw_lt1
    have hquad : w_lo + w_lo ^ 2 / 2 ≤ ∑ k ∈ Finset.range 8, w ^ (k + 1) / (k + 1 : ℝ) := by
      have hsq : w_lo ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hw_lo_pos.le hw_ge 2
      have h2 : w_lo + w_lo ^ 2 / 2 ≤ w + w ^ 2 / 2 :=
        add_le_add hw_ge (div_le_div_of_nonneg_right hsq zero_le_two)
      have htail : 0 ≤ w ^ 3 / 3 + w ^ 4 / 4 + w ^ 5 / 5 + w ^ 6 / 6 + w ^ 7 / 7 + w ^ 8 / 8 := by
        positivity
      have hrest : w + w ^ 2 / 2 ≤ ∑ k ∈ Finset.range 8, w ^ (k + 1) / (k + 1 : ℝ) := by
        have hexpand : ∑ k ∈ Finset.range 8, w ^ (k + 1) / (k + 1 : ℝ) =
            (w + w ^ 2 / 2) +
              (w ^ 3 / 3 + w ^ 4 / 4 + w ^ 5 / 5 + w ^ 6 / 6 + w ^ 7 / 7 + w ^ 8 / 8) := by
          norm_num [Finset.sum_range_succ]; ring
        rw [hexpand]
        exact le_add_of_nonneg_right htail
      exact h2.trans hrest
    linarith [Real.log_two_lt_d9, hsplit, hsum, hquad]
  have h13_ge : 13 / (2.7182818286 - 1 : ℝ) ≤ 13 / (Real.exp 1 - 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  dsimp [w_lo, R_hi] at hlogR
  norm_num at hk_le hμ_hi hlogR h13_ge
  linarith

/-- **Strict rate improvement** of Theorem 2 at `α = 9 / 10, λ = 13` over the KL rate:
`truncExpKLRate < truncExpRenyiRateAt (9 / 10) 13`. -/
theorem truncExpKLRate_lt_truncExpRenyiRateAt :
    truncExpKLRate < truncExpRenyiRateAt (9 / 10) 13 :=
  truncExpKLRate_lt.trans (lt_trans (by norm_num) truncExpRenyiRateAt_nine_tenths_thirteen_gt)

private lemma sampleMean_event_measureReal_eq_clampUnit (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ truncExpMeasure).real
      {x : Fin n → ℝ | 1 / 2 ≤ (∑ i : Fin n, x i) / (n : ℝ)} =
    (Measure.pi fun _ : Fin n ↦ truncExpMeasure).real
      {x : Fin n → ℝ | 1 / 2 ≤ (∑ i : Fin n, clampUnit (x i)) / (n : ℝ)} := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ truncExpMeasure
  have hae_all : ∀ᵐ x ∂P, ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ truncExpMeasure) i
    rw [ae_iff]
    change P ((Function.eval i) ⁻¹' (Icc (0 : ℝ) 1)ᶜ) = 0
    rw [hmp.measure_preimage measurableSet_Icc.compl.nullMeasurableSet, truncExpMeasure_compl_Icc]
  have hae_set :
      ({x : Fin n → ℝ | 1 / 2 ≤ (∑ i : Fin n, x i) / (n : ℝ)} : Set (Fin n → ℝ)) =ᵐ[P]
        {x : Fin n → ℝ | 1 / 2 ≤ (∑ i : Fin n, clampUnit (x i)) / (n : ℝ)} :=
    hae_all.mono fun x hx ↦ by
      simp [Finset.sum_congr rfl fun i _ ↦ clampUnit_eq_self_of_mem_Icc (hx i)]
  rw [measureReal_def, measure_congr hae_set, ← measureReal_def]

/-- **Theorem 2 sample-mean tail bound** for `n` i.i.d. coordinates drawn from `truncExpMeasure`
at any `0 < α` and `0 ≤ l`. -/
theorem measureReal_sampleMean_truncExpMeasure_ge_half_le_renyi (n : ℕ) {α l : ℝ}
    (hα : 0 < α) (hl : 0 ≤ l) :
    (Measure.pi fun _ : Fin n ↦ truncExpMeasure).real
      {x : Fin n → ℝ | 1 / 2 ≤ (∑ i : Fin n, x i) / (n : ℝ)} ≤
      Real.exp (-(n : ℝ) * truncExpRenyiRateAt α l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sampleMean_event_measureReal_eq_clampUnit n]
    let μ : Fin n → Measure ℝ := fun _ ↦ truncExpMeasure
    let fc : Fin n → ℝ → ℝ := fun _ x ↦ clampUnit x - truncExpMean
    have hfc_meas (i : Fin n) : Measurable (fc i) := measurable_clampUnit.sub_const _
    have hfc_Icc (i : Fin n) (x : ℝ) : fc i x ∈ Icc (-truncExpMean) (1 - truncExpMean) :=
      ⟨by dsimp [fc]; linarith [(clampUnit_mem_Icc x).1],
       by dsimp [fc]; linarith [(clampUnit_mem_Icc x).2]⟩
    have hmean_fc : ∫ x, additiveSum fc x ∂Measure.pi μ = 0 := by
      rw [integral_additiveSum_pi μ hfc_meas hfc_Icc]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp [fc, μ]
      rw [integral_sub (f := clampUnit) (g := fun _ ↦ truncExpMean)
        (integrable_clampUnit truncExpMeasure) (integrable_const _),
        integral_const, probReal_univ, one_smul,
        integral_clampUnit_of_ac Measure.AbsolutelyContinuous.rfl, ← truncExpMean_def, sub_self]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hset_eq : {x : Fin n → ℝ | 1 / 2 ≤ (∑ i : Fin n, clampUnit (x i)) / (n : ℝ)} =
        {x : Fin n → ℝ | (n : ℝ) * (1 / 2 - truncExpMean) ≤ additiveSum fc x} := by
      ext x
      simp only [mem_ofPred_eq, additiveSum_apply, fc, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_div_iff₀ hn_pos]
      constructor <;> intro h <;> linarith
    have hC_eq :
        totalTransportConst α μ fc = (n : ℝ) * coordTransportConst α truncExpMeasure id := by
      rw [totalTransportConst_def]
      have hcoord (i : Fin n) : coordTransportConst α (μ i) (fc i) =
          coordTransportConst α truncExpMeasure id := by
        dsimp [μ, fc]
        rw [show (fun x ↦ clampUnit x - truncExpMean) = fun x ↦ clampUnit x + (-truncExpMean) by
          ext; ring,
          coordTransportConst_add_const_of_mem_Icc α truncExpMeasure measurable_clampUnit
            clampUnit_mem_Icc,
          coordTransportConst_truncExpMeasure_clampUnit]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hE_eq : renyiCorrection α (Measure.pi μ) (additiveSum fc) l =
        (n : ℝ) * renyiCorrection α truncExpMeasure id l := by
      rw [renyiCorrection_additiveSum_pi μ hα hfc_meas hfc_Icc l]
      have hi (i : Fin n) : renyiCorrection α (μ i) (fc i) l =
          renyiCorrection α truncExpMeasure id l := by
        dsimp [μ, fc]; rw [renyiCorrection_sub_const, renyiCorrection_truncExpMeasure_clampUnit]
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hset_eq]
    refine (measureReal_additiveSum_ge_le_exp_of_pos μ hα hfc_meas hfc_Icc hmean_fc
      ((n : ℝ) * (1 / 2 - truncExpMean)) hl).trans_eq ?_
    rw [hC_eq, hE_eq, truncExpRenyiRateAt_def]; congr 1; ring

/-- **Example 1 (`ex:continuous`) Theorem 2 tail bound** at `α = 9 / 10`, `λ = 13`. -/
theorem measureReal_sampleMean_truncExpMeasure_ge_half_le (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ truncExpMeasure).real
      {x : Fin n → ℝ | 1 / 2 ≤ (∑ i : Fin n, x i) / (n : ℝ)} ≤
      Real.exp (-(n : ℝ) * truncExpRenyiRateAt (9 / 10) 13) :=
  measureReal_sampleMean_truncExpMeasure_ge_half_le_renyi n (by norm_num) (by norm_num)

/-- **KL quadratic tail bound** for `n` i.i.d. coordinates drawn from `truncExpMeasure`. -/
theorem measureReal_sampleMean_truncExpMeasure_ge_half_le_kl (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ truncExpMeasure).real
      {x : Fin n → ℝ | 1 / 2 ≤ (∑ i : Fin n, x i) / (n : ℝ)} ≤
      Real.exp (-(n : ℝ) * truncExpKLRate) := by
  have hk_pos : 0 < coordTransportConst 1 truncExpMeasure id :=
    lt_of_lt_of_le (div_pos one_sub_two_truncExpMean_pos (by norm_num))
      coordTransportConst_one_truncExpMeasure_ge
  let l₀ : ℝ := (1 / 2 - truncExpMean) / coordTransportConst 1 truncExpMeasure id
  have hl₀ : 0 ≤ l₀ := div_nonneg (by linarith [one_sub_two_truncExpMean_pos]) hk_pos.le
  refine (measureReal_sampleMean_truncExpMeasure_ge_half_le_renyi n one_pos hl₀).trans_eq ?_
  rw [truncExpRenyiRateAt_def, renyiCorrection_one, truncExpKLRate_def]
  dsimp [l₀]; congr 1; field_simp [hk_pos.ne']; ring

/-- **Example 1 (`ex:continuous`) $n = 10$ quantitative improvement (`> 67×`, "approximately 68
times smaller")**: the KL upper bound divided by the Theorem 2 Rényi upper bound at `n = 10`,
`α = 9 / 10`, `λ = 13` strictly exceeds `67`. -/
theorem truncExp_ten_bound_ratio_gt :
    67 < Real.exp (-10 * truncExpKLRate) /
      Real.exp (-10 * truncExpRenyiRateAt (9 / 10) 13) := by
  rw [← Real.exp_sub]
  have hdiff : 4 + 209 / 1000 <
      -10 * truncExpKLRate - (-10 * truncExpRenyiRateAt (9 / 10) 13) := by
    linarith [truncExpKLRate_lt, truncExpRenyiRateAt_nine_tenths_thirteen_gt]
  have he4 : (2.7182818283 : ℝ) ^ 4 < Real.exp 4 := by
    calc (2.7182818283 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr; exact Real.exp_one_gt_d9
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have he209 : 1 + 209 / 1000 + (209 / 1000 : ℝ) ^ 2 / 2 ≤ Real.exp (209 / 1000) :=
    (by norm_num [Finset.sum_range_succ, Nat.factorial] :
      1 + 209 / 1000 + (209 / 1000 : ℝ) ^ 2 / 2 ≤
        ∑ i ∈ Finset.range 3, (209 / 1000 : ℝ) ^ i / i.factorial).trans
      (Real.sum_le_exp_of_nonneg (by norm_num) 3)
  have hprod : 67 < Real.exp (4 + 209 / 1000) := by
    rw [Real.exp_add]
    exact (by norm_num : (67 : ℝ) < (2.7182818283 : ℝ) ^ 4 *
      (1 + 209 / 1000 + (209 / 1000 : ℝ) ^ 2 / 2)).trans_le
      (mul_le_mul he4.le he209 (by norm_num) (Real.exp_nonneg 4))
  exact hprod.trans (Real.exp_lt_exp.mpr hdiff)

end TailImprovement

end Papers.arxiv_2610_17736
