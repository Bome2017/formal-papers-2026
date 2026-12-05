module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Aksamit, Małgorzata M. O'Reilly,
   Zbigniew Palmowski, "Sensitivity analysis of Stochastic Fluid Models: Stationary and
   transient quantities with applications", arXiv:2605.21209, https://arxiv.org/abs/2605.21209.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21209.TransientPosStart
public import Papers.arxiv_2605_21209.Stationary

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Section 5.1: Simple Two-Phase Stochastic Fluid Model Example

Complete formalization of Subsection 5.1 (`L3733-4381`) of `arXiv:2605.21209`
(`sens_sfms_2024_v32.tex`): the two-phase on--off fluid model `twoPhaseGen a b` on
`S = {1, 2} = Unit ⊕ Unit` (`S_+ = {1}`, `S_- = {2}`, `S_0 = Empty`) with rates `c_1 = 1`,
`c_2 = -1`, and stability condition `0 < b < a`.

## Main declarations

* Stationary `s = 0` quantities (`L3752-3825`): `simpleRatesPos`, `simpleRatesNeg`,
  `simpleSfm_drift_neg`, `simpleSfm_isFluidRiccatiSolReal_zero`,
  `simpleSfm_isFluidDualRiccatiSolReal_zero`, `simpleSfm_stationaryDensityPos_eq`,
  `simpleSfm_stationaryDensityNeg_eq`.
* Remark 1 normalization (`Notes`, `L3829-3862`): `simpleSfm_stationaryMassNeg`,
  `simpleSfm_stationaryMassPos`.
* Stationary sensitivities and sign equivalences (`L3867-3947`):
  `simpleSfm_boundaryProb_paramDeriv_a`, `simpleSfm_boundaryProb_paramDeriv_b`,
  `simpleSfm_stationaryDensityPos_paramDeriv_a`,
  `simpleSfm_stationaryDensityPos_paramDeriv_a_pos_iff`,
  `simpleSfm_stationaryDensityPos_paramDeriv_b`,
  `simpleSfm_stationaryDensityPos_paramDeriv_b_pos_iff`,
  `simpleSfm_stationaryDensityNeg_paramDeriv_eq`.
* Transient `s > 0` closed forms and sensitivities (`L3954-4314`):
  `simpleDisc`, `simplePsiReal`, `simpleDReal`, `simpleXiReal`, `simpleUReal`,
  `simplePsiReal_isFluidRiccatiSolReal`, `simpleXiReal_isFluidDualRiccatiSolReal`,
  `simpleSfm_fluidDOf_and_JOf_eq`, `simpleSfm_fluidUOf_and_KOf_eq`,
  `simplePsiReal_and_DReal_hasDerivAt`, `simpleSfm_transientBoundaryProb_eq`,
  `simpleSfm_transientBoundaryProb_hasDerivAt`, `simpleSfm_transientDensity_eq`.
* Remark 2 busy-period limit (`Notes`, `L4149-4239`): `simplePsiReal_hasDerivAt_s`,
  `simplePsiReal_deriv_tendsto_zero`, `simpleSfm_meanBusyPeriod_derivs`.

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 5.1 (`L3733-4381`): `\label{ex:small}` and Remarks 1--2 (`Notes`).

## Source discrepancies

1. In Remark 1 (`L3855`), `\int_{x=0}^\infty` is printed twice before the integrand.
2. In `L3924`, the sign equivalence for `∂_a π_+(x; θ) > 0` writes `x < 2 / (a^2 - b^2)` (omitting
   the factor `b` in the numerator, which vanishes when `b = 1`); the exact equivalence is
   `x < 2 b / (a^2 - b^2)`, proved in `simpleSfm_stationaryDensityPos_paramDeriv_a_pos_iff`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Stationary `s = 0` Quantities and Remark 1 (`L3736-3862`) -/

section SimpleStationary

/-- Positive-phase fluid rate `c_1 = 1` for Subsection 5.1. -/
def simpleRatesPos : Unit → ℝ := fun _ ↦ 1

/-- Negative-phase fluid rate `c_2 = -1` for Subsection 5.1. -/
def simpleRatesNeg : Unit → ℝ := fun _ ↦ -1

lemma simpleRatesPos_def : simpleRatesPos = fun _ : Unit ↦ (1 : ℝ) := by unfold simpleRatesPos; rfl
lemma simpleRatesNeg_def : simpleRatesNeg = fun _ : Unit ↦ (-1 : ℝ) := by unfold simpleRatesNeg; rfl

/-- Stability condition `0 < b < a` yields strictly negative stationary drift
`μ = (b - a) / (a + b) < 0` (`L3752`). -/
theorem simpleSfm_drift_neg {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    sfmDrift (sfmRateVec simpleRatesPos simpleRatesNeg) (twoPhaseStationary a b) =
      (b - a) / (a + b) ∧
    sfmDrift (sfmRateVec simpleRatesPos simpleRatesNeg) (twoPhaseStationary a b) < 0 := by
  have heq : sfmDrift (sfmRateVec simpleRatesPos simpleRatesNeg) (twoPhaseStationary a b) =
      (b - a) / (a + b) := by
    rw [simpleRatesPos_def, simpleRatesNeg_def, sfmDrift_twoPhaseStationary]
  refine ⟨heq, heq ▸ div_neg_of_neg_of_pos (by linarith) (by linarith)⟩

/-- At `s = 0`, `Ψ = (1)` solves the real fluid Riccati equation for `twoPhaseGen a b` (`L3757`). -/
theorem simpleSfm_isFluidRiccatiSolReal_zero (a b : ℝ) :
    IsFluidRiccatiSolReal (twoPhaseGen a b) simpleRatesPos simpleRatesNeg 0
      (1 : Matrix Unit Unit ℝ) := by
  rw [isFluidRiccatiSolReal_iff, sfmRiccatiResidualReal_def, fluidQppReal_of_isEmpty,
    fluidQpmReal_of_isEmpty, fluidQmmReal_of_isEmpty, fluidQmpReal_of_isEmpty]
  ext ⟨⟩ ⟨⟩
  simp [simpleRatesPos_def, simpleRatesNeg_def]

/-- At `s = 0`, `ξ = (1)` solves the real dual fluid Riccati equation (`L3757`). -/
theorem simpleSfm_isFluidDualRiccatiSolReal_zero (a b : ℝ) :
    IsFluidDualRiccatiSolReal (twoPhaseGen a b) simpleRatesPos simpleRatesNeg 0
      (1 : Matrix Unit Unit ℝ) := by
  rw [isFluidDualRiccatiSolReal_iff, fluidQppReal_of_isEmpty, fluidQpmReal_of_isEmpty,
    fluidQmmReal_of_isEmpty, fluidQmpReal_of_isEmpty]
  ext ⟨⟩ ⟨⟩
  simp [simpleRatesPos_def, simpleRatesNeg_def]

/-- Stationary density `π_+(x; a, b) = ((a - b)/(a + b)) * b * exp((b - a) * x)` (`L3804-3825`). -/
theorem simpleSfm_stationaryDensityPos_eq {a b : ℝ} (hb : 0 < b) (hba : b < a) (x : ℝ) :
    stationaryDensityPos x (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
      (1 : Matrix Unit Unit ℝ)
      (stationaryFluidK (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
        (1 : Matrix Unit Unit ℝ))
      (1 : Matrix Unit Unit ℝ) () () =
      ((a - b) / (a + b)) * b * Real.exp ((b - a) * x) := by
  rw [simpleRatesPos_def, simpleRatesNeg_def, twoPhase_stationaryDensityPos hb hba x]
  have hba_eq : -(a - b) * x = (b - a) * x := by ring
  rw [hba_eq]
  ring

/-- Pointwise identity `π_-(x; a, b) = π_+(x; a, b)` for all `a, b, x`. -/
lemma simpleSfm_stationaryDensityNeg_eq_pos (a b x : ℝ) :
    stationaryDensityNeg x (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
      (1 : Matrix Unit Unit ℝ)
      (stationaryFluidK (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
        (1 : Matrix Unit Unit ℝ))
      (1 : Matrix Unit Unit ℝ) () () =
      stationaryDensityPos x (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
        (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
          (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () () := by
  simp only [stationaryDensityNeg_apply, stationaryDensityPos_apply,
    stationaryDensityActive_def, Matrix.mul_apply, Fintype.sum_unique,
    stationaryDensityFactor_apply_inr, stationaryDensityFactor_apply_inl]
  simp [simpleRatesPos_def, simpleRatesNeg_def]

/-- Stationary density `π_-(x; a, b) = ((a - b)/(a + b)) * b * exp((b - a) * x)` (`L3804-3825`). -/
theorem simpleSfm_stationaryDensityNeg_eq {a b : ℝ} (hb : 0 < b) (hba : b < a) (x : ℝ) :
    stationaryDensityNeg x (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
      (1 : Matrix Unit Unit ℝ)
      (stationaryFluidK (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
        (1 : Matrix Unit Unit ℝ))
      (1 : Matrix Unit Unit ℝ) () () =
      ((a - b) / (a + b)) * b * Real.exp ((b - a) * x) := by
  rw [simpleSfm_stationaryDensityNeg_eq_pos, simpleSfm_stationaryDensityPos_eq hb hba x]

private lemma integral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) = r⁻¹ := by
  let F : ℝ → ℝ := fun x ↦ -r⁻¹ * Real.exp (-r * x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-r * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -r * t) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    refine (h1.exp.const_mul (-r⁻¹)).congr_deriv ?_
    field_simp [hr.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ -r * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id
    simpa [F] using (Real.tendsto_exp_atBot.comp hlim).const_mul (-r⁻¹)
  simpa [F] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun x _ ↦ (Real.exp_pos _).le) htend

/-- Remark 1 (`Notes`, `L3832-3848`):
`p_-(θ) + ∫_{x=0}^∞ π_-(x; θ) dx = (a - b)/(a + b) + b/(a + b) = a/(a + b) = ν_2`. -/
theorem simpleSfm_stationaryMassNeg {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    stationaryBoundaryProb (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
        (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
          (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () (.inl ()) +
      ∫ x in Set.Ioi (0 : ℝ), stationaryDensityNeg x (twoPhaseGen a b)
        simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
          (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () () =
      twoPhaseStationary a b (.inl (.inr ())) := by
  have hab : 0 < a - b := sub_pos.mpr hba
  have hapb : a + b ≠ 0 := by linarith
  have hp : stationaryBoundaryProb (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
      (1 : Matrix Unit Unit ℝ)
      (stationaryFluidK (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
        (1 : Matrix Unit Unit ℝ))
      (1 : Matrix Unit Unit ℝ) () (.inl ()) = (a - b) / (a + b) := by
    rw [simpleRatesPos_def, simpleRatesNeg_def, twoPhase_stationaryBoundaryProb hb hba]
  have hint : ∫ x in Set.Ioi (0 : ℝ), stationaryDensityNeg x (twoPhaseGen a b)
      simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
      (stationaryFluidK (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
        (1 : Matrix Unit Unit ℝ))
      (1 : Matrix Unit Unit ℝ) () () = b / (a + b) := by
    simp_rw [simpleSfm_stationaryDensityNeg_eq hb hba,
      show ∀ x : ℝ, (b - a) * x = -(a - b) * x by intro x; ring]
    rw [integral_const_mul, integral_Ioi_exp_neg_mul hab]
    field_simp [hab.ne', hapb]
  rw [hp, hint, twoPhaseStationary_neg]
  field_simp [hapb]; ring

/-- Remark 1 (`Notes`, `L3850-3859`): `∫_{x=0}^∞ π_+(x; θ) dx = b/(a + b) = ν_1`. -/
theorem simpleSfm_stationaryMassPos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∫ x in Set.Ioi (0 : ℝ), stationaryDensityPos x (twoPhaseGen a b)
        simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen a b) simpleRatesPos simpleRatesNeg
          (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () () =
      twoPhaseStationary a b (.inl (.inl ())) := by
  have hab : 0 < a - b := sub_pos.mpr hba
  have hapb : a + b ≠ 0 := by linarith
  simp_rw [simpleSfm_stationaryDensityPos_eq hb hba,
    show ∀ x : ℝ, (b - a) * x = -(a - b) * x by intro x; ring]
  rw [integral_const_mul, integral_Ioi_exp_neg_mul hab, twoPhaseStationary_pos]
  field_simp [hab.ne', hapb]

end SimpleStationary

/-! ### 2. Stationary Sensitivities and Sign Equivalences (`L3867-3947`) -/

section SimpleStationarySensitivity

/-- `∂_a p_-(a, b) = 2 b / (a + b)^2 > 0` (`L3883-3890`). -/
theorem simpleSfm_boundaryProb_paramDeriv_a {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryBoundaryProb (twoPhaseGen (θ' 0) (θ' 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1))
            simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] 0 () (.inl ()) = 2 * b / (a + b) ^ 2 ∧
      0 < 2 * b / (a + b) ^ 2 := by
  have h1 := twoPhase_boundaryProb_paramDeriv hb hba
  rw [paramDeriv_apply_eq_coordMatrixDeriv, ← simpleRatesPos_def, ← simpleRatesNeg_def] at h1
  refine ⟨h1, div_pos (by linarith) (sq_pos_of_pos (by linarith))⟩

/-- `∂_b p_-(a, b) = -2 a / (a + b)^2 < 0` (`L3892-3899`). -/
theorem simpleSfm_boundaryProb_paramDeriv_b {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryBoundaryProb (twoPhaseGen (θ' 0) (θ' 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1))
            simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] 1 () (.inl ()) = -2 * a / (a + b) ^ 2 ∧
      -2 * a / (a + b) ^ 2 < 0 := by
  have hapb0 : a + b ≠ 0 := by linarith
  have hev : (fun t : ℝ ↦
      stationaryBoundaryProb (twoPhaseGen (Function.update ![a, b] 1 t 0)
        (Function.update ![a, b] 1 t 1))
        simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen (Function.update ![a, b] 1 t 0)
          (Function.update ![a, b] 1 t 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () (.inl ())) =ᶠ[𝓝 b]
      fun t : ℝ ↦ (a - t) / (a + t) := by
    filter_upwards [eventually_gt_nhds hb, eventually_lt_nhds hba] with t ht0 hta
    simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne,
      Matrix.cons_val_zero, simpleRatesPos_def, simpleRatesNeg_def]
    exact twoPhase_stationaryBoundaryProb ht0 hta
  have hd : HasDerivAt (fun t : ℝ ↦ (a - t) / (a + t)) (-2 * a / (a + b) ^ 2) b := by
    refine (((hasDerivAt_id b).const_sub a).div
      ((hasDerivAt_id b).const_add a) hapb0).congr_deriv ?_
    simp only [id_eq]; ring
  simp only [coordMatrixDeriv_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  refine ⟨(hd.congr_of_eventuallyEq hev).deriv, div_neg_of_neg_of_pos (by linarith)
    (sq_pos_of_pos (by linarith))⟩

/-- Exact formula for `∂_a π_+(x; a, b)` (`L3917-3922`). -/
theorem simpleSfm_stationaryDensityPos_paramDeriv_a {a b : ℝ} (hb : 0 < b) (hba : b < a) (x : ℝ) :
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryDensityPos x (twoPhaseGen (θ' 0) (θ' 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1))
            simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] 0 () () =
      2 * b / (a + b) ^ 2 * b * Real.exp ((b - a) * x) -
        (a - b) / (a + b) * b * Real.exp ((b - a) * x) * x := by
  have hapb0 : a + b ≠ 0 := by linarith
  have hev : (fun t : ℝ ↦
      stationaryDensityPos x (twoPhaseGen (Function.update ![a, b] 0 t 0)
        (Function.update ![a, b] 0 t 1))
        simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen (Function.update ![a, b] 0 t 0)
          (Function.update ![a, b] 0 t 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () ()) =ᶠ[𝓝 a]
      fun t : ℝ ↦ ((t - b) / (t + b)) * (b * Real.exp ((b - t) * x)) := by
    filter_upwards [eventually_gt_nhds hba] with t ht
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [simpleSfm_stationaryDensityPos_eq hb ht x]; ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t - b) / (t + b)) (2 * b / (a + b) ^ 2) a := by
    refine (((hasDerivAt_id a).sub_const b).div
      ((hasDerivAt_id a).add_const b) hapb0).congr_deriv ?_
    simp only [id_eq]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ b * Real.exp ((b - t) * x))
      (b * (Real.exp ((b - a) * x) * (-x))) a := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (b - t) * x) (-x) a := by
      simpa using ((hasDerivAt_id a).const_sub b).mul_const x
    exact (hlin.exp).const_mul b
  simp only [coordMatrixDeriv_apply, Matrix.cons_val_zero]
  rw [((hd1.mul hd2).congr_of_eventuallyEq hev).deriv]; ring

/-- Sign equivalence for `∂_a π_+(x; a, b) > 0` (`L3923-3924`, with exact factor `2 b`). -/
theorem simpleSfm_stationaryDensityPos_paramDeriv_a_pos_iff {a b : ℝ} (hb : 0 < b)
    (hba : b < a) (x : ℝ) :
    0 < coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryDensityPos x (twoPhaseGen (θ' 0) (θ' 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1))
            simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] 0 () () ↔
      x < 2 * b / (a ^ 2 - b ^ 2) := by
  rw [simpleSfm_stationaryDensityPos_paramDeriv_a hb hba x]
  have hapb : 0 < a + b := by linarith
  have hamb : 0 < a - b := sub_pos.mpr hba
  have ha2b2 : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hfac : 0 < b * Real.exp ((b - a) * x) / (a + b) ^ 2 :=
    div_pos (mul_pos hb (Real.exp_pos _)) (sq_pos_of_pos hapb)
  have hrewrite : 2 * b / (a + b) ^ 2 * b * Real.exp ((b - a) * x) -
      (a - b) / (a + b) * b * Real.exp ((b - a) * x) * x =
      (b * Real.exp ((b - a) * x) / (a + b) ^ 2) * (2 * b - (a ^ 2 - b ^ 2) * x) := by
    field_simp [hapb.ne']; ring
  rw [hrewrite, mul_pos_iff_of_pos_left hfac, sub_pos, lt_div_iff₀' ha2b2]

/-- Exact formula for `∂_b π_+(x; a, b)` (`L3927-3933`). -/
theorem simpleSfm_stationaryDensityPos_paramDeriv_b {a b : ℝ} (hb : 0 < b) (hba : b < a) (x : ℝ) :
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryDensityPos x (twoPhaseGen (θ' 0) (θ' 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1))
            simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] 1 () () =
      -2 * a / (a + b) ^ 2 * b * Real.exp ((b - a) * x) +
        (a - b) / (a + b) * (Real.exp ((b - a) * x) + b * Real.exp ((b - a) * x) * x) := by
  have hapb0 : a + b ≠ 0 := by linarith
  have hev : (fun t : ℝ ↦
      stationaryDensityPos x (twoPhaseGen (Function.update ![a, b] 1 t 0)
        (Function.update ![a, b] 1 t 1))
        simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
        (stationaryFluidK (twoPhaseGen (Function.update ![a, b] 1 t 0)
          (Function.update ![a, b] 1 t 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
        (1 : Matrix Unit Unit ℝ) () ()) =ᶠ[𝓝 b]
      fun t : ℝ ↦ ((a - t) / (a + t)) * (t * Real.exp ((t - a) * x)) := by
    filter_upwards [eventually_gt_nhds hb, eventually_lt_nhds hba] with t ht0 hta
    simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne,
      Matrix.cons_val_zero]
    rw [simpleSfm_stationaryDensityPos_eq ht0 hta x]; ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ (a - t) / (a + t)) (-2 * a / (a + b) ^ 2) b := by
    refine (((hasDerivAt_id b).const_sub a).div
      ((hasDerivAt_id b).const_add a) hapb0).congr_deriv ?_
    simp only [id_eq]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp ((t - a) * x))
      (1 * Real.exp ((b - a) * x) + b * (Real.exp ((b - a) * x) * x)) b := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - a) * x) x b := by
      simpa using ((hasDerivAt_id b).sub_const a).mul_const x
    exact (hasDerivAt_id b).mul hlin.exp
  simp only [coordMatrixDeriv_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [((hd1.mul hd2).congr_of_eventuallyEq hev).deriv]; ring

/-- Sign equivalence for `∂_b π_+(x; a, b) > 0` (`L3934-3936`). -/
theorem simpleSfm_stationaryDensityPos_paramDeriv_b_pos_iff {a b : ℝ} (hb : 0 < b)
    (hba : b < a) (x : ℝ) :
    0 < coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryDensityPos x (twoPhaseGen (θ' 0) (θ' 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1))
            simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] 1 () () ↔
      2 * a / (a ^ 2 - b ^ 2) - 1 / b < x := by
  rw [simpleSfm_stationaryDensityPos_paramDeriv_b hb hba x]
  have hapb : 0 < a + b := by linarith
  have hamb : 0 < a - b := sub_pos.mpr hba
  have ha2b2 : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hfac : 0 < Real.exp ((b - a) * x) / (a + b) ^ 2 :=
    div_pos (Real.exp_pos _) (sq_pos_of_pos hapb)
  have hrewrite : -2 * a / (a + b) ^ 2 * b * Real.exp ((b - a) * x) +
      (a - b) / (a + b) * (Real.exp ((b - a) * x) + b * Real.exp ((b - a) * x) * x) =
      (Real.exp ((b - a) * x) / (a + b) ^ 2) *
        ((a ^ 2 - b ^ 2) * b * x - (2 * a * b - (a ^ 2 - b ^ 2))) := by
    field_simp [hapb.ne']; ring
  rw [hrewrite, mul_pos_iff_of_pos_left hfac, sub_pos]
  have h1 : (2 * a / (a ^ 2 - b ^ 2) - 1 / b) * ((a ^ 2 - b ^ 2) * b) =
      2 * a * b - (a ^ 2 - b ^ 2) := by
    field_simp [ha2b2.ne', hb.ne']
  have h2 : x * ((a ^ 2 - b ^ 2) * b) = (a ^ 2 - b ^ 2) * b * x := by ring
  conv_rhs => rw [← mul_lt_mul_iff_of_pos_right (mul_pos ha2b2 hb), h1, h2]

/-- Since `C_+⁻¹ = Ψ |C_-|⁻¹ = 1`, `∂_θ π_-(x; θ) = ∂_θ π_+(x; θ)` (`L3942-3946`). -/
theorem simpleSfm_stationaryDensityNeg_paramDeriv_eq (a b x : ℝ) (k : Fin 2) :
    coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryDensityNeg x (twoPhaseGen (θ' 0) (θ' 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1))
            simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] k () () =
      coordMatrixDeriv (fun θ' : Fin 2 → ℝ ↦
        stationaryDensityPos x (twoPhaseGen (θ' 0) (θ' 1))
          simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ)
          (stationaryFluidK (twoPhaseGen (θ' 0) (θ' 1))
            simpleRatesPos simpleRatesNeg (1 : Matrix Unit Unit ℝ))
          (1 : Matrix Unit Unit ℝ)) ![a, b] k () () := by
  simp only [coordMatrixDeriv_apply, simpleSfm_stationaryDensityNeg_eq_pos]

end SimpleStationarySensitivity

/-! ### 3. Transient `s > 0` Closed Forms, Sensitivities, and Remark 2 (`L3954-4314`) -/

section SimpleTransient

/-- Discriminant `(a + b + 2s)^2 - 4ab` (`L3958`). -/
def simpleDisc (a b s : ℝ) : ℝ := (a + b + 2 * s) ^ 2 - 4 * a * b

/-- Closed-form `Ψ(s; a, b)` (`L3956-3958`). -/
def simplePsiReal (a b s : ℝ) : ℝ :=
  ((a + b + 2 * s) - Real.sqrt (simpleDisc a b s)) / (2 * b)

/-- Closed-form `D(s; a, b)` (`L3960-3964`). -/
def simpleDReal (a b s : ℝ) : ℝ :=
  -b - s + ((a + b + 2 * s) - Real.sqrt (simpleDisc a b s)) / 2

/-- Closed-form `Ξ(s; a, b)` (`L3966-3968`). -/
def simpleXiReal (a b s : ℝ) : ℝ :=
  ((a + b + 2 * s) - Real.sqrt (simpleDisc a b s)) / (2 * a)

/-- Closed-form `U(s; a, b)` (`L3970-3974`). -/
def simpleUReal (a b s : ℝ) : ℝ :=
  -a - s + ((a + b + 2 * s) - Real.sqrt (simpleDisc a b s)) / 2

/-- `1 × 1` complex matrix form of `Ψ(s; a, b)`. -/
def simplePsiMat (a b s : ℝ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (simplePsiReal a b s : ℂ)

/-- `1 × 1` complex matrix form of `D(s; a, b)`. -/
def simpleDMat (a b s : ℝ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (simpleDReal a b s : ℂ)

/-- `1 × 1` complex matrix form of `Ξ(s; a, b)`. -/
def simpleXiMat (a b s : ℝ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (simpleXiReal a b s : ℂ)

/-- `1 × 1` complex matrix form of `U(s; a, b)`. -/
def simpleUMat (a b s : ℝ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (simpleUReal a b s : ℂ)

lemma simpleDisc_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    0 < simpleDisc a b s := by
  unfold simpleDisc; nlinarith [sq_nonneg (a - b)]

/-- `Ψ(s; a, b)` solves the fluid Riccati equation (`L3956-3958`). -/
theorem simplePsiReal_isFluidRiccatiSolReal {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    IsFluidRiccatiSolReal (twoPhaseGen a b) simpleRatesPos simpleRatesNeg s
      (Matrix.of fun _ _ ↦ simplePsiReal a b s) := by
  rw [← isFluidRiccatiSol_map_ofReal_iff, isFluidRiccatiSol_iff, sfmRiccatiResidual_def,
    simpleRatesPos_def, simpleRatesNeg_def, fluidQpp_twoPhaseGen, fluidQpm_twoPhaseGen,
    fluidQmm_twoPhaseGen, fluidQmp_twoPhaseGen]
  ext ⟨⟩ ⟨⟩
  simp only [simplePsiReal, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.of_apply, Matrix.zero_apply]
  norm_cast
  have hd : 0 ≤ simpleDisc a b s := by unfold simpleDisc; nlinarith [sq_nonneg (a - b)]
  have hr2 : Real.sqrt (simpleDisc a b s) ^ 2 = simpleDisc a b s := Real.sq_sqrt hd
  have hb2 : 2 * b ≠ 0 := by linarith
  field_simp [hb2]
  ring_nf; rw [hr2]; unfold simpleDisc; ring

/-- `Ξ(s; a, b)` solves the dual fluid Riccati equation (`L3966-3968`). -/
theorem simpleXiReal_isFluidDualRiccatiSolReal {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    IsFluidDualRiccatiSolReal (twoPhaseGen a b) simpleRatesPos simpleRatesNeg s
      (Matrix.of fun _ _ ↦ simpleXiReal a b s) := by
  have hd : 0 ≤ simpleDisc a b s := by unfold simpleDisc; nlinarith [sq_nonneg (a - b)]
  have hr2 : Real.sqrt (simpleDisc a b s) ^ 2 = simpleDisc a b s := Real.sq_sqrt hd
  have ha2 : 2 * a ≠ 0 := by linarith
  rw [isFluidDualRiccatiSolReal_iff, fluidQppReal_of_isEmpty, fluidQpmReal_of_isEmpty,
    fluidQmmReal_of_isEmpty, fluidQmpReal_of_isEmpty]
  ext ⟨⟩ ⟨⟩
  simp only [simpleXiReal, simpleRatesPos_def, simpleRatesNeg_def, inv_subsingleton,
    fluidAbsCNeg_diag, Ring.inverse_eq_inv', fluidCPos_diag, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq, Matrix.of_apply, Matrix.zero_apply, Fintype.sum_unique,
    sfmBlockPP_apply, sfmBlockPM_apply, sfmBlockMM_apply, sfmBlockMP_apply,
    twoPhaseGen_pos_pos, twoPhaseGen_pos_neg, twoPhaseGen_neg_pos, twoPhaseGen_neg_neg,
    smul_eq_mul, mul_one]
  field_simp [ha2]
  ring_nf; rw [hr2]; unfold simpleDisc; ring

/-- `D(s; θ) = Q_{--}(s) + Q_{-+}(s) Ψ(s)` and `J(s; θ) = D(s; θ)` (`L3960-3964`, `L4249-4253`). -/
theorem simpleSfm_fluidDOf_and_JOf_eq {a b s : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    fluidDOf (twoPhaseGen a b) simpleRatesNeg (s : ℂ) (simplePsiMat a b s) = simpleDMat a b s ∧
      fluidJOf (twoPhaseGen a b) simpleRatesPos simpleRatesNeg (s : ℂ) (simpleXiMat a b s) =
        simpleDMat a b s := by
  refine ⟨?_, ?_⟩ <;>
    · ext ⟨⟩ ⟨⟩
      simp only [fluidDOf_def, fluidJOf_def, simpleRatesPos_def, simpleRatesNeg_def,
        fluidQmm_twoPhaseGen, fluidQmp_twoPhaseGen, fluidQpm_twoPhaseGen, simplePsiMat,
        simpleXiMat, simpleDMat, simplePsiReal, simpleXiReal, simpleDReal, Matrix.add_apply,
        Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply]
      norm_cast; field_simp [ha, hb]; ring

/-- `U(s; θ) = Q_{++}(s) + Q_{+-}(s) Ξ(s)` and `K(s; θ) = U(s; θ)` (`L3970-3974`, `L4243-4247`). -/
theorem simpleSfm_fluidUOf_and_KOf_eq {a b s : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    fluidUOf (twoPhaseGen a b) simpleRatesPos (s : ℂ) (simpleXiMat a b s) = simpleUMat a b s ∧
      fluidKOf (twoPhaseGen a b) simpleRatesPos simpleRatesNeg (s : ℂ) (simplePsiMat a b s) =
        simpleUMat a b s := by
  refine ⟨?_, ?_⟩ <;>
    · ext ⟨⟩ ⟨⟩
      simp only [fluidUOf_def, fluidKOf_def, simpleRatesPos_def, simpleRatesNeg_def,
        fluidQpp_twoPhaseGen, fluidQpm_twoPhaseGen, fluidQmp_twoPhaseGen, simplePsiMat,
        simpleXiMat, simpleUMat, simplePsiReal, simpleXiReal, simpleUReal, Matrix.add_apply,
        Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply]
      norm_cast; field_simp [ha, hb]; ring

private lemma hasDerivAt_simpleDisc_a (a b s : ℝ) :
    HasDerivAt (fun a' : ℝ ↦ simpleDisc a' b s) (2 * (a + b + 2 * s) - 4 * b) a := by
  have h1 : HasDerivAt (fun a' : ℝ ↦ (a' + b + 2 * s) ^ 2) (2 * (a + b + 2 * s) ^ 1 * 1) a :=
    (((hasDerivAt_id a).add_const b).add_const (2 * s)).pow 2
  have h2 : HasDerivAt (fun a' : ℝ ↦ 4 * a' * b) (4 * b) a := by
    simpa using ((hasDerivAt_id a).const_mul 4).mul_const b
  refine (h1.sub h2).congr_deriv ?_; ring

private lemma hasDerivAt_simpleDisc_b (a b s : ℝ) :
    HasDerivAt (fun b' : ℝ ↦ simpleDisc a b' s) (2 * (a + b + 2 * s) - 4 * a) b := by
  have h1 : HasDerivAt (fun b' : ℝ ↦ (a + b' + 2 * s) ^ 2) (2 * (a + b + 2 * s) ^ 1 * 1) b :=
    (((hasDerivAt_id b).const_add a).add_const (2 * s)).pow 2
  have h2 : HasDerivAt (fun b' : ℝ ↦ 4 * a * b') (4 * a) b := by
    simpa using (hasDerivAt_id b).const_mul (4 * a)
  refine (h1.sub h2).congr_deriv ?_; ring

/-- Partial derivatives `∂_a Ψ(s; θ)`, `∂_b Ψ(s; θ)`, `∂_a D(s; θ)`, `∂_b D(s; θ)`
(`L4085-4139`). -/
theorem simplePsiReal_and_DReal_hasDerivAt {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    HasDerivAt (fun a' ↦ simplePsiReal a' b s)
        ((1 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ * (2 * (a + b + 2 * s) - 4 * b)) /
          (2 * b)) a ∧
      HasDerivAt (fun b' ↦ simplePsiReal a b' s)
        (((1 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ * (2 * (a + b + 2 * s) - 4 * a)) *
            (2 * b) - ((a + b + 2 * s) - Real.sqrt (simpleDisc a b s)) * 2) / (4 * b ^ 2)) b ∧
      HasDerivAt (fun a' ↦ simpleDReal a' b s)
        ((1 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ * (2 * (a + b + 2 * s) - 4 * b)) / 2) a ∧
      HasDerivAt (fun b' ↦ simpleDReal a b' s)
        (-1 + (1 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ * (2 * (a + b + 2 * s) - 4 * a)) /
          2) b := by
  have hd : simpleDisc a b s ≠ 0 := (simpleDisc_pos ha hb hs).ne'
  have hb2 : 2 * b ≠ 0 := by linarith
  have hsq_a := (hasDerivAt_simpleDisc_a a b s).sqrt hd
  have hsq_b := (hasDerivAt_simpleDisc_b a b s).sqrt hd
  have hlin_a : HasDerivAt (fun a' : ℝ ↦ a' + b + 2 * s) 1 a := by
    simpa using ((hasDerivAt_id a).add_const b).add_const (2 * s)
  have hlin_b : HasDerivAt (fun b' : ℝ ↦ a + b' + 2 * s) 1 b := by
    simpa using ((hasDerivAt_id b).const_add a).add_const (2 * s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((hlin_a.sub hsq_a).div_const (2 * b)).congr_deriv ?_; ring
  · refine ((hlin_b.sub hsq_b).div ((hasDerivAt_id b).const_mul 2) hb2).congr_deriv ?_
    simp only [id_eq, Pi.sub_apply]; field_simp [hb.ne']; ring
  · refine (((hlin_a.sub hsq_a).div_const 2).const_add (-b - s)).congr_deriv ?_; ring
  · have h1 : HasDerivAt (fun b' : ℝ ↦ -b' - s) (-1) b := by
      simpa using (hasDerivAt_id b).neg.sub_const s
    refine (h1.add ((hlin_b.sub hsq_b).div_const 2)).congr_deriv ?_; ring

lemma simplePsiReal_lt_one {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    simplePsiReal a b s < 1 := by
  unfold simplePsiReal
  rw [div_lt_one (by linarith)]
  have hlt : a - b + 2 * s < Real.sqrt (simpleDisc a b s) := by
    by_cases hnonneg : a - b + 2 * s ≤ 0
    · exact hnonneg.trans_lt (Real.sqrt_pos.mpr (simpleDisc_pos ha hb hs))
    · push Not at hnonneg
      rw [← Real.sqrt_sq hnonneg.le]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      unfold simpleDisc; nlinarith
  linarith

/-- Transient boundary probability `\tilde{p}(s; θ) = e^{D(s; θ) z} (b + s - b Ψ(s; θ))⁻¹`
for `g_- = 1` and `s > 0` (`L3988-4032`). -/
theorem simpleSfm_transientBoundaryProb_eq {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (z : ℝ) :
    transientBoundaryProb (Matrix.of fun _ _ ↦ (1 : ℂ)) (twoPhaseGen a b)
        (simpleDMat a b s) (simplePsiMat a b s) z (s : ℂ) () (.inl ()) =
      Complex.exp ((simpleDReal a b s * z : ℝ)) *
        ((b + s - b * simplePsiReal a b s : ℝ) : ℂ)⁻¹ := by
  have hbs_pos : 0 < b + s := by linarith
  have hden_pos : 0 < b + s - b * simplePsiReal a b s := by
    nlinarith [simplePsiReal_lt_one ha hb hs]
  have hres_inv : transientThetaThetaResolvent (twoPhaseGen a b) (s : ℂ) =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (((b + s : ℝ) : ℂ))⁻¹) 0 0 0 := by
    rw [transientThetaThetaResolvent_def]
    refine Matrix.inv_eq_right_inv ?_
    ext (u | e) (v | e')
    · cases u; cases v
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_empty,
        add_zero, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, sfmBlockThetaTheta_apply_inl_inl,
        sfmBlockMM_apply, twoPhaseGen_neg_neg, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      norm_cast; field_simp [hbs_pos.ne']; ring
    · cases e'
    · cases e
    · cases e
  have hret_eq : transientBoundaryReturnMat (twoPhaseGen a b) (simplePsiMat a b s) (s : ℂ) =
      Matrix.of fun _ _ ↦ (((b + s - b * simplePsiReal a b s) / (b + s) : ℝ) : ℂ) := by
    rw [transientBoundaryReturnMat_def, hres_inv]
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_empty, add_zero, sfmZeroRowSelector_apply_inl, ite_true,
      Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, sfmBlockThetaPos_apply_inl, sfmBlockMP_apply, twoPhaseGen_neg_pos,
      simplePsiMat]
    norm_cast; field_simp [hbs_pos.ne']
  have hret_inv :
      (transientBoundaryReturnMat (twoPhaseGen a b) (simplePsiMat a b s) (s : ℂ))⁻¹ =
        Matrix.of fun _ _ ↦ (((b + s) / (b + s - b * simplePsiReal a b s) : ℝ) : ℂ) := by
    rw [hret_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq]
    norm_cast; field_simp [hbs_pos.ne', hden_pos.ne']
  have hexp : NormedSpace.exp (z • simpleDMat a b s) =
      Matrix.of fun _ _ ↦ Complex.exp ((simpleDReal a b s * z : ℝ)) := by
    have hsmul : z • simpleDMat a b s =
        Matrix.diagonal (fun _ : Unit ↦ ((simpleDReal a b s * z : ℝ) : ℂ)) := by
      ext ⟨⟩ ⟨⟩; simp [simpleDMat, mul_comm]
    rw [hsmul, Matrix.exp_diagonal]
    ext ⟨⟩ ⟨⟩; simp [Complex.exp_eq_exp_ℂ]
  rw [transientBoundaryProb_def, hret_inv, hres_inv, hexp]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_empty,
    add_zero, Matrix.of_apply, sfmZeroRowSelector_apply_inl, ite_true, Matrix.fromBlocks_apply₁₁]
  norm_cast; field_simp [hbs_pos.ne', hden_pos.ne']

/-- Exact partial derivatives `∂_a \tilde{p}(s; θ)` and `∂_b \tilde{p}(s; θ)` (`L4034-4082`). -/
theorem simpleSfm_transientBoundaryProb_hasDerivAt {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (z : ℝ) :
    let dPsiA := (1 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ *
      (2 * (a + b + 2 * s) - 4 * b)) / (2 * b)
    let dPsiB := ((1 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ *
      (2 * (a + b + 2 * s) - 4 * a)) * (2 * b) -
      ((a + b + 2 * s) - Real.sqrt (simpleDisc a b s)) * 2) / (4 * b ^ 2)
    let dDA := (1 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ *
      (2 * (a + b + 2 * s) - 4 * b)) / 2
    let dDB := -1 + (1 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ *
      (2 * (a + b + 2 * s) - 4 * a)) / 2
    HasDerivAt (fun a' : ℝ ↦ Real.exp (simpleDReal a' b s * z) *
        (b + s - b * simplePsiReal a' b s)⁻¹)
      ((Real.exp (simpleDReal a b s * z) * (dDA * z)) * (b + s - b * simplePsiReal a b s)⁻¹ -
        Real.exp (simpleDReal a b s * z) * ((b + s - b * simplePsiReal a b s) ^ 2)⁻¹ *
          (-b * dPsiA)) a ∧
    HasDerivAt (fun b' : ℝ ↦ Real.exp (simpleDReal a b' s * z) *
        (b' + s - b' * simplePsiReal a b' s)⁻¹)
      ((Real.exp (simpleDReal a b s * z) * (dDB * z)) * (b + s - b * simplePsiReal a b s)⁻¹ -
        Real.exp (simpleDReal a b s * z) * ((b + s - b * simplePsiReal a b s) ^ 2)⁻¹ *
          (1 - simplePsiReal a b s - b * dPsiB)) b := by
  intro dPsiA dPsiB dDA dDB
  obtain ⟨hPsiA, hPsiB, hDA, hDB⟩ := simplePsiReal_and_DReal_hasDerivAt ha hb hs
  have hden0 : b + s - b * simplePsiReal a b s ≠ 0 := by
    nlinarith [simplePsiReal_lt_one ha hb hs]
  have hexpA : HasDerivAt (fun a' : ℝ ↦ Real.exp (simpleDReal a' b s * z))
      (Real.exp (simpleDReal a b s * z) * (dDA * z)) a := (hDA.mul_const z).exp
  have hexpB : HasDerivAt (fun b' : ℝ ↦ Real.exp (simpleDReal a b' s * z))
      (Real.exp (simpleDReal a b s * z) * (dDB * z)) b := (hDB.mul_const z).exp
  have hdenA : HasDerivAt (fun a' : ℝ ↦ b + s - b * simplePsiReal a' b s) (-b * dPsiA) a := by
    refine ((hasDerivAt_const a (b + s)).sub (hPsiA.const_mul b)).congr_deriv ?_; ring
  have hdenB : HasDerivAt (fun b' : ℝ ↦ b' + s - b' * simplePsiReal a b' s)
      (1 - simplePsiReal a b s - b * dPsiB) b := by
    refine (((hasDerivAt_id b).add_const s).sub ((hasDerivAt_id b).mul hPsiB)).congr_deriv ?_
    simp only [id_eq]; ring
  refine ⟨?_, ?_⟩
  · refine (hexpA.mul (hdenA.inv hden0)).congr_deriv ?_; simp only [Pi.inv_apply]; ring
  · refine (hexpB.mul (hdenB.inv hden0)).congr_deriv ?_; simp only [Pi.inv_apply]; ring

/-- Transient level density transforms `\tilde{f}_+(x, s; θ)` and `\tilde{f}_-(x, s; θ)`
for `C_+ = |C_-| = 1` (`L4256-4314`). -/
theorem simpleSfm_transientDensity_eq (a b s z x : ℝ) :
    let gNeg : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ 1
    let Ptilde := transientBoundaryProb gNeg (twoPhaseGen a b) (simpleDMat a b s)
      (simplePsiMat a b s) z (s : ℂ)
    let HmpX := sfmFirstPassageHmp (simpleDMat a b s) (simpleUMat a b s)
      (simplePsiMat a b s) (simpleXiMat a b s) x x
    let HmpZ := sfmFirstPassageHmp (simpleDMat a b s) (simpleUMat a b s)
      (simplePsiMat a b s) (simpleXiMat a b s) z z
    let HppZX := sfmFirstPassageHpp (simpleDMat a b s) (simpleUMat a b s)
      (simplePsiMat a b s) (simpleXiMat a b s) z x
    (transientDensityPos gNeg (twoPhaseGen a b) simpleRatesPos (simpleDMat a b s)
        (simpleUMat a b s) (simplePsiMat a b s) (simpleXiMat a b s) (simpleUMat a b s)
        z x (s : ℂ) =
      Ptilde * (sfmBlockThetaPos (twoPhaseGen a b)).map Complex.ofRealHom *
          NormedSpace.exp (x • simpleUMat a b s) +
        if x ≤ z then
          gNeg * NormedSpace.exp ((z - x) • simpleDMat a b s) *
            ((1 : Matrix Unit Unit ℂ) - HmpX * simplePsiMat a b s)⁻¹ * HmpX
        else
          gNeg * HmpZ * HppZX * ((1 : Matrix Unit Unit ℂ) - simplePsiMat a b s * HmpX)⁻¹) ∧
    (transientDensityNeg gNeg (twoPhaseGen a b) simpleRatesNeg (simpleDMat a b s)
        (simpleUMat a b s) (simplePsiMat a b s) (simpleXiMat a b s) (simpleUMat a b s)
        z x (s : ℂ) =
      Ptilde * (sfmBlockThetaPos (twoPhaseGen a b)).map Complex.ofRealHom *
          NormedSpace.exp (x • simpleUMat a b s) * simplePsiMat a b s +
        if x ≤ z then
          gNeg * NormedSpace.exp ((z - x) • simpleDMat a b s) *
            ((1 : Matrix Unit Unit ℂ) - HmpX * simplePsiMat a b s)⁻¹
        else
          gNeg * HmpZ * HppZX * ((1 : Matrix Unit Unit ℂ) - simplePsiMat a b s * HmpX)⁻¹ *
            simplePsiMat a b s) := by
  have hcPos1 : ((fluidCPos simpleRatesPos).map Complex.ofRealHom)⁻¹ = 1 := by
    have h1 : (fluidCPos simpleRatesPos).map Complex.ofRealHom = 1 := by
      ext ⟨⟩ ⟨⟩; simp [simpleRatesPos_def, fluidCPos_def]
    rw [h1, inv_one]
  have hcNeg1 : ((fluidAbsCNeg simpleRatesNeg).map Complex.ofRealHom)⁻¹ = 1 := by
    have h1 : (fluidAbsCNeg simpleRatesNeg).map Complex.ofRealHom = 1 := by
      ext ⟨⟩ ⟨⟩; simp [simpleRatesNeg_def, fluidAbsCNeg_def]
    rw [h1, inv_one]
  refine ⟨?_, ?_⟩
  · rw [transientDensityPos_def, hcPos1]; simp only [Matrix.mul_one]
  · rw [transientDensityNeg_def, hcNeg1]; simp only [Matrix.mul_one]

/-- Remark 2 (`Notes`, `L4184-4201`): derivative `∂_s Ψ(s; θ)` for `s > 0`. -/
theorem simplePsiReal_hasDerivAt_s {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    HasDerivAt (fun s' ↦ simplePsiReal a b s')
      ((2 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ * (2 * (a + b + 2 * s) * 2)) / (2 * b))
      s := by
  have hd : simpleDisc a b s ≠ 0 := (simpleDisc_pos ha hb hs).ne'
  have hdisc : HasDerivAt (fun s' ↦ simpleDisc a b s') (2 * (a + b + 2 * s) * 2) s := by
    have h1 : HasDerivAt (fun s' : ℝ ↦ a + b + 2 * s') 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_add (a + b)
    refine ((h1.pow 2).sub_const (4 * a * b)).congr_deriv ?_; ring
  have hlin : HasDerivAt (fun s' : ℝ ↦ a + b + 2 * s') 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_add (a + b)
  refine ((hlin.sub (hdisc.sqrt hd)).div_const (2 * b)).congr_deriv ?_; ring

/-- Remark 2 (`Notes`, `L4203-4215`): `lim_{s ↓ 0} ∂_s Ψ(s; θ) = -2 / (a - b)` for `0 < b < a`. -/
theorem simplePsiReal_deriv_tendsto_zero {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    Tendsto (fun s ↦ deriv (fun s' ↦ simplePsiReal a b s') s) (𝓝[>] 0) (𝓝 (-2 / (a - b))) := by
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.mpr hba
  have hev : (fun s ↦ deriv (fun s' ↦ simplePsiReal a b s') s) =ᶠ[𝓝[>] 0]
      fun s ↦
        (2 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ * (2 * (a + b + 2 * s) * 2)) / (2 * b) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact (simplePsiReal_hasDerivAt_s ha hb hs).deriv
  rw [tendsto_congr' hev]
  have hdisc_lim : Tendsto (fun s ↦ simpleDisc a b s) (𝓝[>] 0) (𝓝 ((a - b) ^ 2)) := by
    have hcont : Continuous (fun s ↦ simpleDisc a b s) := by unfold simpleDisc; fun_prop
    have heq : simpleDisc a b 0 = (a - b) ^ 2 := by unfold simpleDisc; ring
    simpa [heq] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsqrt_lim : Tendsto (fun s ↦ Real.sqrt (simpleDisc a b s)) (𝓝[>] 0) (𝓝 (a - b)) := by
    have h1 := (Real.continuous_sqrt.tendsto ((a - b) ^ 2)).comp hdisc_lim
    simpa [Function.comp_def, Real.sqrt_sq hab.le] using h1
  have hlin_lim : Tendsto (fun s : ℝ ↦ 2 * (a + b + 2 * s) * 2) (𝓝[>] 0)
      (𝓝 (2 * (a + b) * 2)) := by
    have hcont : Continuous (fun s : ℝ ↦ 2 * (a + b + 2 * s) * 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnum_lim : Tendsto
      (fun s ↦ (2 - (1 / 2) * (Real.sqrt (simpleDisc a b s))⁻¹ * (2 * (a + b + 2 * s) * 2)) /
        (2 * b))
      (𝓝[>] 0)
      (𝓝 ((2 - (1 / 2) * (a - b)⁻¹ * (2 * (a + b) * 2)) / (2 * b))) :=
    (tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul (hsqrt_lim.inv₀ hab.ne')).mul hlin_lim)).div_const (2 * b)
  have hval : (2 - (1 / 2) * (a - b)⁻¹ * (2 * (a + b) * 2)) / (2 * b) = -2 / (a - b) := by
    field_simp [hb.ne', hab.ne']; ring
  rwa [hval] at hnum_lim

/-- Remark 2 (`Notes`, `L4216-4237`): mean busy period `2 / (a - b)` has `∂_a = -2 / (a - b)^2 < 0`
and `∂_b = 2 / (a - b)^2 > 0`. -/
theorem simpleSfm_meanBusyPeriod_derivs {a b : ℝ} (hba : b < a) :
    HasDerivAt (fun a' ↦ 2 / (a' - b)) (-2 / (a - b) ^ 2) a ∧
      -2 / (a - b) ^ 2 < 0 ∧
      HasDerivAt (fun b' ↦ 2 / (a - b')) (2 / (a - b) ^ 2) b ∧
      0 < 2 / (a - b) ^ 2 := by
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
  have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero hab
  refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) hsq, ?_, div_pos (by norm_num) hsq⟩
  · refine (((hasDerivAt_id a).sub_const b).inv hab |>.const_mul 2).congr_deriv ?_
    simp only [id_eq]; ring
  · refine (((hasDerivAt_id b).const_sub a).inv hab |>.const_mul 2).congr_deriv ?_
    simp only [id_eq]; ring

end SimpleTransient

end Papers.arxiv_2605_21209
