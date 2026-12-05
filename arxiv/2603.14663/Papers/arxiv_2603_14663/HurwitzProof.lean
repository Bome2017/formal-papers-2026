module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miraj Samarakkody, "Formalizing the
   Classical Isoperimetric Inequality in the Two-Dimensional Case", arXiv:2603.14663,
   https://arxiv.org/abs/2603.14663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14663.EnclosedAreaIsoperimetric
public import Papers.arxiv_2603_14663.ParsevalWirtinger
public import Papers.arxiv_2603_14663.PlanarCurves

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hurwitz's Analytic Proof of the Planar Isoperimetric Inequality and Circle Equality

This module completes the formalization under standard Lean axioms of Adolf Hurwitz's Fourier
series proof of the classical two-dimensional isoperimetric inequality from `arXiv:2603.14663`
(Section 5, Section 7 Steps 4–5, and the main theorem), together with the complete analytic
characterization of the equality case and its bridge to the geometric enclosed Lebesgue area.

Unlike the conditional Lean listings in the source preprint that take the Parseval and Wirtinger
series identities for `fParm γ` as external hypotheses, every result here is proved
unconditionally for arbitrary unit-speed `SimpleClosedC1Curve 2` curves with continuous velocity:
centroid translation shifts `fParm γ` to zero mean without altering `area` or velocity, the
classical Fourier expansion and `L²` Parseval–Wirtinger theorems from `ParsevalWirtinger`
establish the harmonic comparison, and tracing equality backward through Hurwitz's chain
characterizes circles `Metric.sphere c (γ.length / (2π))` as the unique extremizers.

## Main declarations

- `Papers.arxiv_2603_14663.fParm_parseval_wirtinger_identities`: discharges the Fourier series
  representation, Parseval identity, derivative Parseval identity, and weighted `ℓ²` summability
  for zero-mean `fParm γ`.
- `Papers.arxiv_2603_14663.apply_wirtingers_ineq`,
  `Papers.arxiv_2603_14663.apply_wirtingers_eq_iff`: unconditional Wirtinger inequality and
  first-harmonic equality characterization for zero-mean `fParm γ`.
- `Papers.arxiv_2603_14663.exists_zero_mean_translateCurve`: horizontal centroid translation
  making `∫ θ in 0..(2π), fParm (translateCurve γ v) θ = 0` while preserving period, velocity,
  unit-speed parametrization, and shoelace area.
- `Papers.arxiv_2603_14663.addition_ineq`,
  `Papers.arxiv_2603_14663.apply_fParm_gParm_deriv_sq_sum`,
  `Papers.arxiv_2603_14663.isoperimetric_inequality`: unconditional Step 4 bound, Step 5
  arc-length substitution, and main Hurwitz shoelace isoperimetric theorem
  `area γ 0 γ.length ≤ γ.length ^ 2 / (4 * Real.pi)`.
- `Papers.arxiv_2603_14663.reverseCurve`,
  `Papers.arxiv_2603_14663.isoperimetric_inequality_abs`: orientation reversal of a simple
  closed `C¹` curve and the orientation-independent Hurwitz bound
  `|area γ 0 γ.length| ≤ γ.length ^ 2 / (4 * Real.pi)`.
- `Papers.arxiv_2603_14663.hurwitz_area_eq_imp_circle`,
  `Papers.arxiv_2603_14663.hurwitz_isoperimetric_eq_iff_circle`,
  `Papers.arxiv_2603_14663.hurwitz_enclosedArea_eq_iff_circle`,
  `Papers.arxiv_2603_14663.circleCurve_isoperimetric_eq`,
  `Papers.arxiv_2603_14663.circleCurve_benchmark_witness`: analytic circle characterization of
  equality in Hurwitz's proof, its geometric enclosed-area corollary, and canonical `circleCurve`
  verification.

## Source correspondence

All source citations refer to `main.tex`:

- Classical isoperimetric theorem and circle equality (`main.tex:150-159`):
  `isoperimetric_inequality_abs`, `hurwitz_isoperimetric_eq_iff_circle`,
  `hurwitz_enclosedArea_eq_iff_circle`, `circleCurve_isoperimetric_eq`,
  `circleCurve_benchmark_witness`.
- Lemma `apply_Wirtingers_ineq` (`main.tex:796-816`) and closing the Parseval–Wirtinger
  hypotheses (`main.tex:1272-1282`, `main.tex:1365-1371`):
  `fParm_parseval_wirtinger_identities`, `apply_wirtingers_ineq`, `apply_wirtingers_eq_iff`.
- Step 4 centroid translation and Equation `eq:after-wirtinger` (`main.tex:1122-1162`):
  `exists_zero_mean_translateCurve`, `addition_ineq`.
- Step 5 arc-length substitution (`main.tex:1164-1191`): `apply_fParm_gParm_deriv_sq_sum`.
- Theorem `thm:main` (`main.tex:1193-1223`): `isoperimetric_inequality`, `reverseCurve`.
- Equality case via AM–GM and Wirtinger (`main.tex:1373-1378`):
  `hurwitz_area_eq_imp_circle`, `hurwitz_isoperimetric_eq_iff_circle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14663

/-! ### Wirtinger's Inequality and Fourier Identities for `fParm γ` -/

private lemma integral_neg_pi_to_pi_eq_zero_to_two_pi {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (-Real.pi)..Real.pi, g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
  rwa [h1, h2] at hshift

private lemma memLp_two_Ioc_of_continuous' {g : ℝ → ℝ} (hg : Continuous g) :
    MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
  (MeasureTheory.memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (hg.pow 2).integrableOn_Ioc

private lemma periodic_deriv_of_periodic {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (deriv g) (2 * Real.pi) := by
  intro θ
  rw [← deriv_comp_add_const g (2 * Real.pi) θ, funext hper]

/-- For a simple closed planar curve `γ` with continuous derivative whose `[0, 2π]`-reparametrized
first coordinate `fParm γ` has zero mean on `[0, 2π]`, `fParm γ` coincides pointwise with its
classical Fourier series and satisfies both the `L²` Parseval identity and the derivative Parseval
identity on `[0, 2π]` with summable weighted harmonic squares. -/
theorem fParm_parseval_wirtinger_identities (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ θ = 0) :
    (∀ θ : ℝ,
      fourierSeries (fourierCosCoeff (fParm γ)) (fourierSinCoeff (fParm γ)) θ = fParm γ θ) ∧
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ 2 * ((fourierCosCoeff (fParm γ) n) ^ 2 + (fourierSinCoeff (fParm γ) n) ^ 2)) ∧
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (fParm γ θ) ^ 2 =
      Real.pi * ∑' n : ℕ+,
        ((fourierCosCoeff (fParm γ) n) ^ 2 + (fourierSinCoeff (fParm γ) n) ^ 2) ∧
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (fParm γ) θ) ^ 2 =
      Real.pi * ∑' n : ℕ+,
        ((n : ℝ) ^ 2 *
          ((fourierCosCoeff (fParm γ) n) ^ 2 + (fourierSinCoeff (fParm γ) n) ^ 2)) := by
  set f := fParm γ
  have hper : Function.Periodic f (2 * Real.pi) := fParm_periodic γ
  have hf : Differentiable ℝ f := differentiable_fParm γ
  have hf' : Continuous (deriv f) := continuous_deriv_fParm γ hdc
  have ha0 : fourierCosCoeff f 0 = 0 := by
    rw [fourierCosCoeff_zero, integral_neg_pi_to_pi_eq_zero_to_two_pi hper, hmean, mul_zero]
  obtain ⟨_, heq_f⟩ := parseval_fourierCoeff f (memLp_two_Ioc_of_continuous' hf.continuous)
  rw [ha0] at heq_f
  obtain ⟨hsum_d, heq_d⟩ := parseval_fourierCoeff (deriv f) (memLp_two_Ioc_of_continuous' hf')
  rw [fourierCosCoeff_deriv_zero f hper hf hf'] at heq_d
  have hterm : ∀ n : ℕ+,
      (fourierCosCoeff (deriv f) n) ^ 2 + (fourierSinCoeff (deriv f) n) ^ 2 =
        (n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := fun n ↦ by
    rw [fourierCosCoeff_deriv_pnat f hper hf hf' n, fourierSinCoeff_deriv_pnat f hf hf' n]
    ring
  simp_rw [hterm] at hsum_d heq_d
  have hper_f2 : Function.Periodic (fun θ ↦ (f θ) ^ 2) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [hper θ]
  have hper_df : Function.Periodic (deriv f) (2 * Real.pi) := periodic_deriv_of_periodic hper
  have hper_df2 : Function.Periodic (fun θ ↦ (deriv f θ) ^ 2) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [hper_df θ]
  rw [integral_neg_pi_to_pi_eq_zero_to_two_pi hper_f2] at heq_f
  rw [integral_neg_pi_to_pi_eq_zero_to_two_pi hper_df2] at heq_d
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨fourierSeries_fourierCoeff_eq f hper hf hf', hsum_d, ?_, ?_⟩
  · calc
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ) ^ 2
        = Real.pi * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ) ^ 2) := by
            field_simp [hpi]
      _ = Real.pi * ∑' n : ℕ+, ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := by
            rw [heq_f]; ring
  · calc
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv f θ) ^ 2
        = Real.pi * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv f θ) ^ 2) := by
            field_simp [hpi]
      _ = Real.pi * ∑' n : ℕ+,
            ((n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)) := by
            rw [heq_d]; ring

/-- Wirtinger's inequality applied unconditionally to the reparametrized first coordinate `fParm γ`
of a simple closed `C¹` planar curve with zero mean on `[0, 2π]`. -/
theorem apply_wirtingers_ineq (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (fParm γ θ) ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (fParm γ) θ) ^ 2 :=
  wirtinger_inequality (fParm γ) (fParm_periodic γ) (differentiable_fParm γ)
    (continuous_deriv_fParm γ hdc) hmean

/-- Equality in Wirtinger's inequality for a zero-mean reparametrized coordinate `fParm γ` holds
if and only if `fParm γ` is a pure first-harmonic trigonometric polynomial `a₁ cos θ + b₁ sin θ`. -/
theorem apply_wirtingers_eq_iff (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (fParm γ θ) ^ 2 =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (fParm γ) θ) ^ 2 ↔
      ∃ a₁ b₁ : ℝ, ∀ θ : ℝ, fParm γ θ = a₁ * Real.cos θ + b₁ * Real.sin θ :=
  wirtinger_eq_iff (fParm γ) (fParm_periodic γ) (differentiable_fParm γ)
    (continuous_deriv_fParm γ hdc) hmean

/-! ### Horizontal Centroid Translation -/

private noncomputable def xCentroidShift (γ : SimpleClosedC1Curve 2) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-((∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ θ) / (2 * Real.pi)), 0]

private lemma xCentroidShift_zero (γ : SimpleClosedC1Curve 2) :
    xCentroidShift γ 0 = -((∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ θ) / (2 * Real.pi)) :=
  rfl

private lemma integral_fParm_xCentroidShift (γ : SimpleClosedC1Curve 2) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm (translateCurve γ (xCentroidShift γ)) θ = 0 := by
  simp_rw [fParm_translateCurve, xCentroidShift_zero]
  have hint : IntervalIntegrable (fParm γ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_fParm γ).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

/-- Every simple closed `C¹` planar curve admits a rigid horizontal translation `translateCurve γ v`
whose reparametrized first coordinate has zero mean over `[0, 2π]`, while preserving enclosed
shoelace area, period length, continuity of velocity, and unit-speed parametrization. -/
theorem exists_zero_mean_translateCurve (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm (translateCurve γ v) θ = 0 ∧
      area (translateCurve γ v) 0 (translateCurve γ v).length = area γ 0 γ.length ∧
      (translateCurve γ v).length = γ.length ∧
      Continuous (deriv (translateCurve γ v).curve) ∧
      (IsArcLengthParametrized (translateCurve γ v) ↔ IsArcLengthParametrized γ) := by
  refine ⟨xCentroidShift γ, integral_fParm_xCentroidShift γ,
    area_translateCurve γ hdc (xCentroidShift γ), translateCurve_length γ (xCentroidShift γ), ?_,
    isArcLengthParametrized_translateCurve γ (xCentroidShift γ)⟩
  simpa only [deriv_translateCurve_curve] using hdc

/-! ### Hurwitz's Steps 4–5 and the Unconditional Main Theorem -/

private lemma integral_fParm_sq_add_deriv_gParm_sq_le (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ θ = 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ((fParm γ t) ^ 2 + (deriv (gParm γ) t) ^ 2) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), ((deriv (fParm γ) t) ^ 2 + (deriv (gParm γ) t) ^ 2) := by
  have hf2 : IntervalIntegrable (fun t ↦ (fParm γ t) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_fParm γ).pow 2).intervalIntegrable _ _
  have hdf2 : IntervalIntegrable (fun t ↦ (deriv (fParm γ) t) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_deriv_fParm γ hdc).pow 2).intervalIntegrable _ _
  have hdg2 : IntervalIntegrable (fun t ↦ (deriv (gParm γ) t) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_deriv_gParm γ hdc).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hf2 hdg2, intervalIntegral.integral_add hdf2 hdg2]
  linarith [apply_wirtingers_ineq γ hdc hmean]

/-- Step 4 of Hurwitz's proof: for any simple closed planar curve `γ` with continuous velocity,
`area γ 0 γ.length ≤ (1 / 2) * ∫ t in 0..(2π), (f'(t)² + g'(t)²)`, established unconditionally by
translating `γ` to zero `x`-mean and combining the AM–GM area bound with Wirtinger's inequality. -/
theorem addition_ineq (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) :
    area γ 0 γ.length ≤
      (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((deriv (fParm γ) t) ^ 2 + (deriv (gParm γ) t) ^ 2) := by
  set γ₀ := translateCurve γ (xCentroidShift γ)
  have hdc₀ : Continuous (deriv γ₀.curve) := by
    simpa only [γ₀, deriv_translateCurve_curve] using hdc
  have hmean₀ : ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ₀ θ = 0 :=
    integral_fParm_xCentroidShift γ
  have hderiv_eq : ∀ t : ℝ,
      (deriv (fParm γ₀) t) ^ 2 + (deriv (gParm γ₀) t) ^ 2 =
        (deriv (fParm γ) t) ^ 2 + (deriv (gParm γ) t) ^ 2 := fun t ↦ by
    rw [deriv_fParm_translateCurve, deriv_gParm_translateCurve]
  calc
    area γ 0 γ.length = area γ₀ 0 γ₀.length :=
      (area_translateCurve γ hdc (xCentroidShift γ)).symm
    _ ≤ (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ((fParm γ₀ t) ^ 2 + (deriv (gParm γ₀) t) ^ 2) :=
      area_inequality γ₀ hdc₀
    _ ≤ (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ((deriv (fParm γ₀) t) ^ 2 + (deriv (gParm γ₀) t) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (integral_fParm_sq_add_deriv_gParm_sq_le γ₀ hdc₀ hmean₀) (by positivity)
    _ = (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ((deriv (fParm γ) t) ^ 2 + (deriv (gParm γ) t) ^ 2) := by
      simp_rw [hderiv_eq]

private lemma integral_deriv_sq_sum_eq_const (γ : SimpleClosedC1Curve 2)
    (h_arc : IsArcLengthParametrized γ) :
    (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((deriv (fParm γ) t) ^ 2 + (deriv (gParm γ) t) ^ 2) =
      (1 / 2) * ∫ _ in (0 : ℝ)..(2 * Real.pi), (γ.length ^ 2 / (4 * Real.pi ^ 2)) := by
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [fParm_gParm_deriv_eq_sum_const γ h_arc t]
  ring

private lemma half_integral_length_sq_div_four_pi_sq (L : ℝ) :
    (1 / 2) * ∫ _ in (0 : ℝ)..(2 * Real.pi), (L ^ 2 / (4 * Real.pi ^ 2)) =
      L ^ 2 / (4 * Real.pi) := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Step 5 of Hurwitz's proof: substituting the unit-speed constraint
`f'(θ)² + g'(θ)² = γ.length² / (4π²)` into the derivative Dirichlet energy bound yields
`area γ 0 γ.length ≤ (1 / 2) * ∫ _ in 0..(2π), (γ.length² / (4π²))`. -/
theorem apply_fParm_gParm_deriv_sq_sum (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (h_arc : IsArcLengthParametrized γ) :
    area γ 0 γ.length ≤
      (1 / 2) * ∫ _ in (0 : ℝ)..(2 * Real.pi), (γ.length ^ 2 / (4 * Real.pi ^ 2)) :=
  (addition_ineq γ hdc).trans_eq (integral_deriv_sq_sum_eq_const γ h_arc)

/-- **Hurwitz's planar isoperimetric inequality**: for every unit-speed simple closed `C¹` curve
`γ` in `ℝ²` with continuous velocity, its shoelace enclosed area over `[0, γ.length]` is at most
`γ.length ^ 2 / (4 * Real.pi)`. -/
theorem isoperimetric_inequality (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (h_arc : IsArcLengthParametrized γ) :
    area γ 0 γ.length ≤ γ.length ^ 2 / (4 * Real.pi) :=
  (apply_fParm_gParm_deriv_sq_sum γ hdc h_arc).trans_eq
    (half_integral_length_sq_div_four_pi_sq γ.length)

/-! ### Orientation Reversal and Absolute-Area Hurwitz Bound -/

private lemma hasDerivAt_reverseCurve_aux {n : ℕ} (γ : SimpleClosedC1Curve n) (t : ℝ) :
    HasDerivAt (fun s ↦ γ.curve (γ.length - s)) (-deriv γ.curve (γ.length - t)) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ γ.length - s) (-1 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_sub γ.length
  have hcomp := (hasDerivAt_curve γ (γ.length - t)).scomp t hsub
  simpa only [Function.comp_def, neg_one_smul] using hcomp

/-- Orientation reversal `t ↦ γ.curve (γ.length - t)` of a simple closed `C¹` curve in `ℝⁿ`. -/
@[expose]
def reverseCurve {n : ℕ} (γ : SimpleClosedC1Curve n) : SimpleClosedC1Curve n where
  curve t := γ.curve (γ.length - t)
  length := γ.length
  length_pos := by exact γ.length_pos
  continuous := by exact γ.continuous.comp (continuous_const.sub continuous_id)
  has_deriv t := by exact ⟨-deriv γ.curve (γ.length - t), hasDerivAt_reverseCurve_aux γ t⟩
  closed := by
    simp only [sub_zero, sub_self]
    exact γ.closed.symm
  periodic t := by
    have hshift : γ.length - t = (γ.length - (t + γ.length)) + γ.length := by ring
    conv_rhs => rw [hshift, γ.periodic]
  simple t s ht hs hts := by
    have ht' : γ.length - t ∈ Set.Ioo 0 γ.length := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hs' : γ.length - s ∈ Set.Ioo 0 γ.length := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    linarith [γ.simple (γ.length - t) (γ.length - s) ht' hs' hts]

/-- Orientation reversal preserves the fundamental period `γ.length`. -/
@[simp, grind =]
lemma reverseCurve_length {n : ℕ} (γ : SimpleClosedC1Curve n) :
    (reverseCurve γ).length = γ.length :=
  rfl

/-- Pointwise evaluation of the reversed parametrization `reverseCurve γ`. -/
@[simp, grind =]
lemma reverseCurve_curve_apply {n : ℕ} (γ : SimpleClosedC1Curve n) (t : ℝ) :
    (reverseCurve γ).curve t = γ.curve (γ.length - t) :=
  rfl

private lemma deriv_reverseCurve_curve_apply {n : ℕ} (γ : SimpleClosedC1Curve n) (t : ℝ) :
    deriv (reverseCurve γ).curve t = -deriv γ.curve (γ.length - t) :=
  (hasDerivAt_reverseCurve_aux γ t).deriv

/-- Continuity of `deriv γ.curve` is preserved under orientation reversal. -/
lemma continuous_deriv_reverseCurve {n : ℕ} (γ : SimpleClosedC1Curve n)
    (hdc : Continuous (deriv γ.curve)) :
    Continuous (deriv (reverseCurve γ).curve) := by
  have heq : deriv (reverseCurve γ).curve = fun t ↦ -deriv γ.curve (γ.length - t) :=
    funext (deriv_reverseCurve_curve_apply γ)
  rw [heq]
  exact (hdc.comp (continuous_const.sub continuous_id)).neg

/-- Unit-speed parametrization is preserved under orientation reversal. -/
@[simp high, grind =]
lemma isArcLengthParametrized_reverseCurve {n : ℕ} (γ : SimpleClosedC1Curve n) :
    IsArcLengthParametrized (reverseCurve γ) ↔ IsArcLengthParametrized γ := by
  simp only [isArcLengthParametrized_iff]
  constructor
  · intro h t
    have h' := h (γ.length - t)
    rw [deriv_reverseCurve_curve_apply, norm_neg, sub_sub_cancel] at h'
    exact h'
  · intro h t
    rw [deriv_reverseCurve_curve_apply, norm_neg]
    exact h (γ.length - t)

/-- Orientation reversal preserves the global trace `Set.range γ.curve`. -/
@[simp, grind =]
lemma range_reverseCurve {n : ℕ} (γ : SimpleClosedC1Curve n) :
    Set.range (reverseCurve γ).curve = Set.range γ.curve := by
  ext p
  simp only [Set.mem_range, reverseCurve_curve_apply]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨γ.length - t, ht⟩, fun ⟨s, hs⟩ ↦ ⟨γ.length - s, by simpa using hs⟩⟩

/-- Orientation reversal negates the shoelace signed area over `[0, γ.length]`. -/
lemma area_reverseCurve (γ : SimpleClosedC1Curve 2) :
    area (reverseCurve γ) 0 (reverseCurve γ).length = -area γ 0 γ.length := by
  rw [reverseCurve_length, area_def, area_def]
  let F : ℝ → ℝ := fun s ↦ γ.curve s 0 * deriv γ.curve s 1 - γ.curve s 1 * deriv γ.curve s 0
  have hpt : ∀ t : ℝ,
      (reverseCurve γ).curve t 0 * deriv (reverseCurve γ).curve t 1 -
          (reverseCurve γ).curve t 1 * deriv (reverseCurve γ).curve t 0 =
        -F (γ.length - t) := fun t ↦ by
    rw [reverseCurve_curve_apply, deriv_reverseCurve_curve_apply]
    simp only [PiLp.neg_apply, F]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left F γ.length,
    sub_self, sub_zero]
  ring

/-- **Orientation-independent Hurwitz isoperimetric inequality**: for every unit-speed simple
closed `C¹` planar curve `γ` with continuous velocity, the absolute shoelace area satisfies
`|area γ 0 γ.length| ≤ γ.length ^ 2 / (4 * Real.pi)`. -/
theorem isoperimetric_inequality_abs (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (h_arc : IsArcLengthParametrized γ) :
    |area γ 0 γ.length| ≤ γ.length ^ 2 / (4 * Real.pi) := by
  rw [abs_le]
  refine ⟨?_, isoperimetric_inequality γ hdc h_arc⟩
  have hrev := isoperimetric_inequality (reverseCurve γ)
    (continuous_deriv_reverseCurve γ hdc)
    ((isArcLengthParametrized_reverseCurve γ).mpr h_arc)
  rw [area_reverseCurve, reverseCurve_length] at hrev
  linarith

/-! ### Analytic Characterization of the Circle Equality Case -/

private lemma eq_zero_of_continuous_periodic_integral_sq_zero {d : ℝ → ℝ}
    (hd_cont : Continuous d) (hd_per : Function.Periodic d (2 * Real.pi))
    (hd_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (d θ) ^ 2 = 0) (θ : ℝ) :
    d θ = 0 := by
  have hsq_cont : Continuous (fun t ↦ (d t) ^ 2) := hd_cont.pow 2
  have hsq_per : Function.Periodic (fun t ↦ (d t) ^ 2) (2 * Real.pi) :=
    fun t ↦ by dsimp only; rw [hd_per t]
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, (d t) ^ 2
  have hF_per : Function.Periodic F (2 * Real.pi) := by
    intro x
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hsq_cont.intervalIntegrable 0 x) (hsq_cont.intervalIntegrable x (x + 2 * Real.pi))]
    have hshift := hsq_per.intervalIntegral_add_eq x 0
    rw [zero_add, hd_int] at hshift
    rw [hshift, add_zero]
  have hF_Icc : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), F x = 0 := by
    intro x hx
    have hnn1 : 0 ≤ F x :=
      intervalIntegral.integral_nonneg hx.1 (fun t _ ↦ sq_nonneg (d t))
    have hnn2 : 0 ≤ ∫ t in x..(2 * Real.pi), (d t) ^ 2 :=
      intervalIntegral.integral_nonneg hx.2 (fun t _ ↦ sq_nonneg (d t))
    have hsum : F x + ∫ t in x..(2 * Real.pi), (d t) ^ 2 = 0 := by
      dsimp only [F]
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hsq_cont.intervalIntegrable 0 x) (hsq_cont.intervalIntegrable x (2 * Real.pi)), hd_int]
    linarith
  have hF_zero : F = fun _ ↦ 0 := by
    ext x
    have hmem : F x ∈ F '' Set.Icc 0 (2 * Real.pi) := by
      have himg : Set.range F = F '' Set.Icc 0 (2 * Real.pi) := by
        simpa only [zero_add] using
          (Function.Periodic.image_Icc hF_per (by positivity) (0 : ℝ)).symm
      rw [← himg]
      exact Set.mem_range_self x
    rcases hmem with ⟨y, hy, hyx⟩
    rw [← hyx, hF_Icc y hy]
  have hderiv_F : HasDerivAt F ((d θ) ^ 2) θ :=
    intervalIntegral.integral_hasDerivAt_right
      (hsq_cont.intervalIntegrable 0 θ)
      (hsq_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds θ))
      hsq_cont.continuousAt
  have hderiv_zero : HasDerivAt F 0 θ := by
    rw [hF_zero]
    exact hasDerivAt_const θ (0 : ℝ)
  exact sq_eq_zero_iff.mp (hderiv_F.unique hderiv_zero)

private lemma harmonic_circle_range_eq_sphere
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L a₁ b₁ : ℝ}
    (c : EuclideanSpace ℝ (Fin 2)) (hL : 0 < L)
    (hab : a₁ ^ 2 + b₁ ^ 2 = (L / (2 * Real.pi)) ^ 2)
    (hx : ∀ t : ℝ, γ t 0 =
      c 0 + a₁ * Real.cos (2 * Real.pi * t / L) + b₁ * Real.sin (2 * Real.pi * t / L))
    (hy : ∀ t : ℝ, γ t 1 =
      c 1 + a₁ * Real.sin (2 * Real.pi * t / L) - b₁ * Real.cos (2 * Real.pi * t / L)) :
    Set.range γ = Metric.sphere c (L / (2 * Real.pi)) := by
  set r : ℝ := L / (2 * Real.pi)
  have hr : 0 < r := div_pos hL (by positivity)
  ext p
  simp only [Set.mem_range, Metric.mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨t, rfl⟩
    set θ : ℝ := 2 * Real.pi * t / L
    have hsq : ‖γ t - c‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      rw [hx t, hy t]
      have htrig := Real.cos_sq_add_sin_sq θ
      linear_combination (a₁ ^ 2 + b₁ ^ 2) * htrig + hab
    nlinarith [norm_nonneg (γ t - c)]
  · intro hp
    let w : ℂ := ⟨a₁, -b₁⟩
    let z : ℂ := ⟨(p - c) 0, (p - c) 1⟩
    have hw_norm : ‖w‖ = r := by
      rw [Complex.norm_def, Complex.normSq_mk]
      have hsq : a₁ * a₁ + -b₁ * -b₁ = r ^ 2 := by linear_combination hab
      rw [hsq, Real.sqrt_sq hr.le]
    have hz_norm : ‖z‖ = r := by
      have hp_sq : (p - c) 0 ^ 2 + (p - c) 1 ^ 2 = r ^ 2 := by
        have hnorm := EuclideanSpace.real_norm_sq_eq (p - c)
        rw [Fin.sum_univ_two, hp] at hnorm
        exact hnorm.symm
      rw [Complex.norm_def, Complex.normSq_mk]
      have hsq : (p - c) 0 * (p - c) 0 + (p - c) 1 * (p - c) 1 = r ^ 2 := by
        linear_combination hp_sq
      rw [hsq, Real.sqrt_sq hr.le]
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, norm_zero] at hw_norm
      linarith
    let q : ℂ := z / w
    have hq_norm : ‖q‖ = 1 := by
      simp only [q, norm_div, hw_norm, hz_norm, div_self hr.ne']
    let θ : ℝ := Complex.arg q
    have hq_cos : Real.cos θ = q.re := by
      simpa only [hq_norm, one_mul, θ] using Complex.norm_mul_cos_arg q
    have hq_sin : Real.sin θ = q.im := by
      simpa only [hq_norm, one_mul, θ] using Complex.norm_mul_sin_arg q
    have hqw : w * (⟨Real.cos θ, Real.sin θ⟩ : ℂ) = z := by
      have hunit : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) = q := by
        apply Complex.ext <;> simp [hq_cos, hq_sin]
      rw [hunit]
      exact mul_div_cancel₀ z hw_ne
    have hre := congr_arg Complex.re hqw
    have him := congr_arg Complex.im hqw
    simp only [Complex.mul_re, Complex.mul_im, w, z] at hre him
    refine ⟨r * θ, ?_⟩
    have harg : 2 * Real.pi * (r * θ) / L = θ := by
      have hL_ne : L ≠ 0 := hL.ne'
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      dsimp only [r]
      field_simp [hL_ne, hpi_ne]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, hx, harg]
      simp only [PiLp.sub_apply, Fin.isValue] at hre
      linarith
    · simp only [Fin.mk_one, hy, harg]
      simp only [PiLp.sub_apply, Fin.isValue] at him
      linarith

/-- If a unit-speed simple closed `C¹` planar curve `γ` with continuous velocity achieves equality
`area γ 0 γ.length = γ.length ^ 2 / (4 * Real.pi)` in Hurwitz's shoelace bound, tracing equality
through Wirtinger's inequality and the pointwise AM–GM step forces `Set.range γ.curve` to be a
Euclidean circle of radius `γ.length / (2 * Real.pi)`. -/
theorem hurwitz_area_eq_imp_circle (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (h_arc : IsArcLengthParametrized γ)
    (heq : area γ 0 γ.length = γ.length ^ 2 / (4 * Real.pi)) :
    ∃ c : EuclideanSpace ℝ (Fin 2),
      Set.range γ.curve = Metric.sphere c (γ.length / (2 * Real.pi)) := by
  set v₀ := xCentroidShift γ
  set γ₀ := translateCurve γ v₀
  have hdc₀ : Continuous (deriv γ₀.curve) := by
    simpa only [γ₀, deriv_translateCurve_curve] using hdc
  have h_arc₀ : IsArcLengthParametrized γ₀ :=
    (isArcLengthParametrized_translateCurve γ v₀).mpr h_arc
  have hmean₀ : ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ₀ θ = 0 :=
    integral_fParm_xCentroidShift γ
  have harea₀ : area γ₀ 0 γ₀.length = γ₀.length ^ 2 / (4 * Real.pi) := by
    rw [area_translateCurve γ hdc v₀, translateCurve_length, heq]
  have hI12 : area γ₀ 0 γ₀.length ≤
      (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), ((fParm γ₀ t) ^ 2 + (deriv (gParm γ₀) t) ^ 2) :=
    area_inequality γ₀ hdc₀
  have hI23 : (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((fParm γ₀ t) ^ 2 + (deriv (gParm γ₀) t) ^ 2) ≤
      (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((deriv (fParm γ₀) t) ^ 2 + (deriv (gParm γ₀) t) ^ 2) :=
    mul_le_mul_of_nonneg_left
      (integral_fParm_sq_add_deriv_gParm_sq_le γ₀ hdc₀ hmean₀) (by positivity)
  have hI34 : (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((deriv (fParm γ₀) t) ^ 2 + (deriv (gParm γ₀) t) ^ 2) =
      γ₀.length ^ 2 / (4 * Real.pi) :=
    (integral_deriv_sq_sum_eq_const γ₀ h_arc₀).trans
      (half_integral_length_sq_div_four_pi_sq γ₀.length)
  have hf2_int : IntervalIntegrable (fun t ↦ (fParm γ₀ t) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_fParm γ₀).pow 2).intervalIntegrable _ _
  have hdf2_int : IntervalIntegrable (fun t ↦ (deriv (fParm γ₀) t) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_deriv_fParm γ₀ hdc₀).pow 2).intervalIntegrable _ _
  have hdg2_int : IntervalIntegrable (fun t ↦ (deriv (gParm γ₀) t) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_deriv_gParm γ₀ hdc₀).pow 2).intervalIntegrable _ _
  have hwirt_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), (fParm γ₀ θ) ^ 2 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (fParm γ₀) θ) ^ 2 := by
    have h23_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), ((fParm γ₀ t) ^ 2 + (deriv (gParm γ₀) t) ^ 2) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ((deriv (fParm γ₀) t) ^ 2 + (deriv (gParm γ₀) t) ^ 2) := by
      linarith
    rw [intervalIntegral.integral_add hf2_int hdg2_int,
      intervalIntegral.integral_add hdf2_int hdg2_int] at h23_eq
    linarith
  obtain ⟨a₁, b₁, hf₀⟩ := (apply_wirtingers_eq_iff γ₀ hdc₀ hmean₀).mp hwirt_eq
  have hamgm_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (fParm γ₀ θ - deriv (gParm γ₀) θ) ^ 2 = 0 := by
    have h12_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ₀ θ * deriv (gParm γ₀) θ =
        (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((fParm γ₀ θ) ^ 2 + (deriv (gParm γ₀) θ) ^ 2) := by
      rw [← area_simplified γ₀ hdc₀]
      linarith
    have hfg_int : IntervalIntegrable (fun θ ↦ 2 * (fParm γ₀ θ * deriv (gParm γ₀) θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        ((continuous_fParm γ₀).mul (continuous_deriv_gParm γ₀ hdc₀))).intervalIntegrable _ _
    have hexp : ∀ θ : ℝ, (fParm γ₀ θ - deriv (gParm γ₀) θ) ^ 2 =
        ((fParm γ₀ θ) ^ 2 + (deriv (gParm γ₀) θ) ^ 2) -
          2 * (fParm γ₀ θ * deriv (gParm γ₀) θ) := fun _ ↦ by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_sub (hf2_int.add hdg2_int) hfg_int,
      intervalIntegral.integral_const_mul]
    linarith
  have hd_per : Function.Periodic (fun θ ↦ fParm γ₀ θ - deriv (gParm γ₀) θ) (2 * Real.pi) := by
    have hdg_per := periodic_deriv_of_periodic (gParm_periodic γ₀)
    intro θ
    dsimp only
    rw [fParm_periodic γ₀ θ, hdg_per θ]
  have hfg_eq : ∀ θ : ℝ, deriv (gParm γ₀) θ = a₁ * Real.cos θ + b₁ * Real.sin θ := by
    intro θ
    have hsub0 : fParm γ₀ θ - deriv (gParm γ₀) θ = 0 :=
      eq_zero_of_continuous_periodic_integral_sq_zero
        ((continuous_fParm γ₀).sub (continuous_deriv_gParm γ₀ hdc₀)) hd_per hamgm_int θ
    linarith [hf₀ θ]
  have hdf₀_zero : deriv (fParm γ₀) 0 = b₁ := by
    have hd : HasDerivAt (fParm γ₀) (-a₁ * Real.sin 0 + b₁ * Real.cos 0) 0 := by
      rw [funext hf₀]
      have hc : HasDerivAt (fun t ↦ a₁ * Real.cos t) (a₁ * -Real.sin 0) 0 :=
        (Real.hasDerivAt_cos 0).const_mul a₁
      have hs : HasDerivAt (fun t ↦ b₁ * Real.sin t) (b₁ * Real.cos 0) 0 :=
        (Real.hasDerivAt_sin 0).const_mul b₁
      exact (hc.add hs).congr_deriv (by ring)
    simpa using hd.deriv
  have hab : a₁ ^ 2 + b₁ ^ 2 = (γ.length / (2 * Real.pi)) ^ 2 := by
    have hsum0 := fParm_gParm_deriv_eq_sum_const γ₀ h_arc₀ 0
    have hdg0 : deriv (gParm γ₀) 0 = a₁ := by simpa using hfg_eq 0
    rw [hdf₀_zero, hdg0, translateCurve_length] at hsum0
    linarith
  let G : ℝ → ℝ := fun θ ↦ gParm γ₀ θ - (a₁ * Real.sin θ - b₁ * Real.cos θ)
  have hG_hasDeriv : ∀ θ : ℝ, HasDerivAt G 0 θ := by
    intro θ
    have htrig : HasDerivAt (fun t ↦ a₁ * Real.sin t - b₁ * Real.cos t)
        (a₁ * Real.cos θ + b₁ * Real.sin θ) θ := by
      have hs : HasDerivAt (fun t ↦ a₁ * Real.sin t) (a₁ * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul a₁
      have hc : HasDerivAt (fun t ↦ b₁ * Real.cos t) (b₁ * -Real.sin θ) θ :=
        (Real.hasDerivAt_cos θ).const_mul b₁
      exact (hs.sub hc).congr_deriv (by ring)
    have hg : HasDerivAt (gParm γ₀) (a₁ * Real.cos θ + b₁ * Real.sin θ) θ := by
      rw [← hfg_eq θ]
      exact (differentiable_gParm γ₀ θ).hasDerivAt
    exact (hg.sub htrig).congr_deriv (by ring)
  have hG_const : ∀ θ : ℝ, G θ = G 0 := by
    intro θ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := θ) (fun t _ ↦ hG_hasDeriv t) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hscale : ∀ t : ℝ, γ.length * (2 * Real.pi * t / γ.length) / (2 * Real.pi) = t := by
    intro t
    have hL : γ.length ≠ 0 := γ.length_pos.ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hL, hpi]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v₀ 0, G 0 - v₀ 1]
  refine ⟨c, harmonic_circle_range_eq_sphere c γ.length_pos hab (fun t ↦ ?_) (fun t ↦ ?_)⟩
  · set θ : ℝ := 2 * Real.pi * t / γ.length
    have hft := hf₀ θ
    rw [fParm_translateCurve, fParm_def, hscale t, xCoord_apply] at hft
    change γ.curve t 0 = -v₀ 0 + a₁ * Real.cos θ + b₁ * Real.sin θ
    linarith
  · set θ : ℝ := 2 * Real.pi * t / γ.length
    have hgt := hG_const θ
    dsimp only [G] at hgt
    rw [gParm_translateCurve, gParm_def, hscale t, yCoord_apply] at hgt
    change γ.curve t 1 = (G 0 - v₀ 1) + a₁ * Real.sin θ - b₁ * Real.cos θ
    linarith

private lemma circle_range_imp_hurwitz_abs_area_eq (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (h_arc : IsArcLengthParametrized γ)
    (c : EuclideanSpace ℝ (Fin 2))
    (hrange : Set.range γ.curve = Metric.sphere c (γ.length / (2 * Real.pi))) :
    |area γ 0 γ.length| = γ.length ^ 2 / (4 * Real.pi) := by
  set r : ℝ := γ.length / (2 * Real.pi)
  have hr : 0 < r := div_pos γ.length_pos (by positivity)
  let u : ℝ → ℝ := fun t ↦ γ.curve t 0 - c 0
  let v : ℝ → ℝ := fun t ↦ γ.curve t 1 - c 1
  let u' : ℝ → ℝ := fun t ↦ deriv γ.curve t 0
  let v' : ℝ → ℝ := fun t ↦ deriv γ.curve t 1
  let W : ℝ → ℝ := fun t ↦ u t * v' t - v t * u' t
  have huv_sq : ∀ t : ℝ, u t ^ 2 + v t ^ 2 = r ^ 2 := by
    intro t
    have hmem : γ.curve t ∈ Metric.sphere c r := by
      rw [← hrange]
      exact Set.mem_range_self t
    rw [Metric.mem_sphere, dist_eq_norm] at hmem
    have hnorm := EuclideanSpace.real_norm_sq_eq (γ.curve t - c)
    rw [Fin.sum_univ_two, hmem] at hnorm
    exact hnorm.symm
  have huv_orth : ∀ t : ℝ, u t * u' t + v t * v' t = 0 := by
    intro t
    have hu : HasDerivAt u (u' t) t := (hasDerivAt_xCoord γ t).sub_const (c 0)
    have hv : HasDerivAt v (v' t) t := (hasDerivAt_yCoord γ t).sub_const (c 1)
    have hd1 : HasDerivAt (fun s ↦ u s ^ 2 + v s ^ 2) (2 * u t * u' t + 2 * v t * v' t) t := by
      have hu2 : HasDerivAt (fun s ↦ u s ^ 2) (2 * u t ^ (2 - 1) * u' t) t := hu.pow 2
      have hv2 : HasDerivAt (fun s ↦ v s ^ 2) (2 * v t ^ (2 - 1) * v' t) t := hv.pow 2
      exact (hu2.add hv2).congr_deriv (by ring)
    have hd0 : HasDerivAt (fun s ↦ u s ^ 2 + v s ^ 2) 0 t := by
      rw [funext huv_sq]
      exact hasDerivAt_const t (r ^ 2)
    linarith [hd1.unique hd0]
  have huv'_sq : ∀ t : ℝ, u' t ^ 2 + v' t ^ 2 = 1 := by
    intro t
    have hnorm := EuclideanSpace.real_norm_sq_eq (deriv γ.curve t)
    rw [Fin.sum_univ_two, (isArcLengthParametrized_iff γ).mp h_arc t, one_pow] at hnorm
    exact hnorm.symm
  have hW_sq : ∀ t : ℝ, W t ^ 2 = r ^ 2 := by
    intro t
    have hlagrange : W t ^ 2 + (u t * u' t + v t * v' t) ^ 2 =
        (u t ^ 2 + v t ^ 2) * (u' t ^ 2 + v' t ^ 2) := by
      dsimp only [W]
      ring
    rw [huv_orth t, huv_sq t, huv'_sq t] at hlagrange
    linarith
  have hW_cont : Continuous W := by
    have hu_c : Continuous u := ((PiLp.continuous_apply 2 _ 0).comp γ.continuous).sub
      continuous_const
    have hv_c : Continuous v := ((PiLp.continuous_apply 2 _ 1).comp γ.continuous).sub
      continuous_const
    have hu'_c : Continuous u' := (PiLp.continuous_apply 2 _ 0).comp hdc
    have hv'_c : Continuous v' := (PiLp.continuous_apply 2 _ 1).comp hdc
    exact (hu_c.mul hv'_c).sub (hv_c.mul hu'_c)
  have hW_const : ∀ t : ℝ, W t = W 0 := by
    intro t
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hW_sq t).trans (hW_sq 0).symm) with heq | hneg
    · exact heq
    · exfalso
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (W 0) (W t) := by
        rw [hneg, Set.mem_uIcc]
        rcases le_total 0 (W 0) with h0 | h0
        · exact Or.inr ⟨by linarith, h0⟩
        · exact Or.inl ⟨h0, by linarith⟩
      obtain ⟨s, _, hs0⟩ := intermediate_value_uIcc hW_cont.continuousOn h0_mem
      have hsq_s := hW_sq s
      rw [hs0, zero_pow two_ne_zero] at hsq_s
      nlinarith
  have harea_eq : area γ 0 γ.length = (1 / 2) * γ.length * W 0 := by
    rw [← area_translateCurve γ hdc (-c), translateCurve_length, area_def]
    have hpt : ∀ t : ℝ,
        (translateCurve γ (-c)).curve t 0 * deriv (translateCurve γ (-c)).curve t 1 -
          (translateCurve γ (-c)).curve t 1 * deriv (translateCurve γ (-c)).curve t 0 = W 0 := by
      intro t
      rw [← hW_const t, translateCurve_curve_apply, deriv_translateCurve_curve]
      simp only [PiLp.add_apply, PiLp.neg_apply, sub_eq_add_neg, W, u, v, u', v']
    simp_rw [hpt]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have habs_W0 : |W 0| = r := by
    have h := sq_abs (W 0)
    rw [hW_sq 0] at h
    nlinarith [abs_nonneg (W 0)]
  rw [harea_eq, abs_mul, abs_mul, habs_W0,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos γ.length_pos]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [r]
  field_simp [hpi]
  ring

/-- **Hurwitz equality characterization**: for every unit-speed simple closed `C¹` planar curve `γ`
with continuous velocity, equality `|area γ 0 γ.length| = γ.length ^ 2 / (4 * Real.pi)` holds if
and only if the trace `Set.range γ.curve` is a Euclidean circle of radius
`γ.length / (2 * Real.pi)`. -/
theorem hurwitz_isoperimetric_eq_iff_circle (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (h_arc : IsArcLengthParametrized γ) :
    |area γ 0 γ.length| = γ.length ^ 2 / (4 * Real.pi) ↔
      ∃ c : EuclideanSpace ℝ (Fin 2),
        Set.range γ.curve = Metric.sphere c (γ.length / (2 * Real.pi)) := by
  constructor
  · intro habs
    rcases abs_cases (area γ 0 γ.length) with ⟨heq, _⟩ | ⟨hneg, _⟩
    · exact hurwitz_area_eq_imp_circle γ hdc h_arc (heq.symm.trans habs)
    · have hrev_area : area (reverseCurve γ) 0 (reverseCurve γ).length =
          (reverseCurve γ).length ^ 2 / (4 * Real.pi) := by
        rw [area_reverseCurve, reverseCurve_length]
        linarith
      obtain ⟨c, hc⟩ := hurwitz_area_eq_imp_circle (reverseCurve γ)
        (continuous_deriv_reverseCurve γ hdc)
        ((isArcLengthParametrized_reverseCurve γ).mpr h_arc) hrev_area
      rw [range_reverseCurve, reverseCurve_length] at hc
      exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact circle_range_imp_hurwitz_abs_area_eq γ hdc h_arc c hc

/-! ### Geometric Enclosed-Area Bridge and Canonical Circle Benchmark -/

/-- **Geometric circle equality via Hurwitz's proof**: for a unit-speed simple closed `C¹` planar
curve `γ` with continuous velocity that is injective on `[0, γ.length)`, equality
`perimeter γ ^ 2 = 4 * Real.pi * enclosedArea (Set.range γ.curve)` holds if and only if
`Set.range γ.curve` is a Euclidean circle of radius `perimeter γ / (2 * Real.pi)`. -/
theorem hurwitz_enclosedArea_eq_iff_circle (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (h_arc : IsArcLengthParametrized γ)
    (hinj : Set.InjOn γ.curve (Set.Ico 0 γ.length)) :
    perimeter γ ^ 2 = 4 * Real.pi * enclosedArea (Set.range γ.curve) ↔
      ∃ c : EuclideanSpace ℝ (Fin 2),
        Set.range γ.curve = Metric.sphere c (perimeter γ / (2 * Real.pi)) := by
  rw [perimeter_eq_length γ h_arc, enclosedArea_range_eq_abs_area γ hdc hinj,
    ← hurwitz_isoperimetric_eq_iff_circle γ hdc h_arc]
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    field_simp [hpi]
    linarith
  · intro h
    rw [h]
    field_simp [hpi]

/-- Every canonical circle curve `circleCurve c r hr` of positive radius `r > 0` achieves exact
equality in Hurwitz's planar isoperimetric inequality. -/
theorem circleCurve_isoperimetric_eq (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    area (circleCurve c r hr) 0 (circleCurve c r hr).length =
      (circleCurve c r hr).length ^ 2 / (4 * Real.pi) := by
  rw [circleCurve_area c r hr, circleCurve_length c r hr]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Concrete non-degenerate joint benchmark witness verifying simultaneous satisfiability of all
hypotheses and conclusions of `isoperimetric_inequality`, `hurwitz_isoperimetric_eq_iff_circle`,
`hurwitz_enclosedArea_eq_iff_circle`, and `simpleClosedC1Curve_isoperimetric_inequality` on the
circle centered at `(1, -2)` of radius `3`. -/
theorem circleCurve_benchmark_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let hr : (0 : ℝ) < 3 := by norm_num
    let γ : SimpleClosedC1Curve 2 := circleCurve c 3 hr
    Continuous (deriv γ.curve) ∧
      IsArcLengthParametrized γ ∧
      Set.InjOn γ.curve (Set.Ico 0 γ.length) ∧
      0 < γ.length ∧
      0 < area γ 0 γ.length ∧
      area γ 0 γ.length = γ.length ^ 2 / (4 * Real.pi) ∧
      perimeter γ ^ 2 = 4 * Real.pi * enclosedArea (Set.range γ.curve) ∧
      Set.range γ.curve = Metric.sphere c (γ.length / (2 * Real.pi)) := by
  intro c hr γ
  have hdc : Continuous (deriv γ.curve) := circleCurve_continuous_deriv c 3 hr
  have harc : IsArcLengthParametrized γ := circleCurve_isArcLengthParametrized c 3 hr
  have hinj : Set.InjOn γ.curve (Set.Ico 0 γ.length) := circleCurve_injOn_Ico c 3 hr
  have harea_pos : 0 < area γ 0 γ.length := by
    rw [circleCurve_area c 3 hr]
    positivity
  have heq : area γ 0 γ.length = γ.length ^ 2 / (4 * Real.pi) :=
    circleCurve_isoperimetric_eq c 3 hr
  have hrad : γ.length / (2 * Real.pi) = 3 := by
    rw [circleCurve_length c 3 hr]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  have hrange : Set.range γ.curve = Metric.sphere c (γ.length / (2 * Real.pi)) := by
    rw [hrad]
    exact circleCurve_range c 3 hr
  have henc : perimeter γ ^ 2 = 4 * Real.pi * enclosedArea (Set.range γ.curve) := by
    rw [(hurwitz_enclosedArea_eq_iff_circle γ hdc harc hinj)]
    refine ⟨c, ?_⟩
    rwa [perimeter_eq_length γ harc]
  exact ⟨hdc, harc, hinj, γ.length_pos, harea_pos, heq, henc, hrange⟩

end Papers.arxiv_2603_14663

end
