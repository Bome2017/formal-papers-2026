module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Vladimirov, "Discover the GLM and
   pseudo-Lagrangian equations of fluid dynamics on four pages", arXiv:2601.13237 (v1),
   https://arxiv.org/abs/2601.13237. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_13237/README.md.
-/

public import Papers.arxiv_2601_13237.AsymptoticGLM

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Explicit 3D Fluid-Wave Ensemble Witness

Constructs a concrete, smooth, globally invertible 3D incompressible hyperbolic stagnation-wave
ensemble `waveActualMotion ε ω` over a two-point symmetric probability space `(Bool, μ)` and
proves that it jointly and non-trivially satisfies every main system of V. A. Vladimirov,
*"Discover the GLM and pseudo-Lagrangian equations of fluid dynamics on four pages"*
(`arXiv:2601.13237v1`):
- Eulerian incompressible Euler equations (`IncompressibleEulerEqs`, `\eqref{EulerEqn}`) and
  pseudo-Lagrangian Euler equations (`PseudoLagrangianEulerEqs`, `\eqref{Pseudo-Eqn}`).
- Repaired semi-Lagrangian momentum (`RepairedSemiLagrangianMomentumEqs`, `\eqref{Euler-full}`)
  and exact semi-Lagrangian continuity (`SemiLagrangianContinuityEqs`, `\eqref{cont-A}`).
- Exact GLM momentum (`GLMMomentumEqs`, `\eqref{Euler=GLM}`), exact GLM continuity in both
  `η^ξ` and `(I + ∇ξ̃)⁻¹` forms (`GLMContinuityEqs`, `GLMContinuityInvEqs`, `\eqref{cont-av}`),
  and prescribed-displacement closure (`PrescribedWaveGLMSystem`).
- Non-vanishing mean velocity divergence `∇·ū ≠ 0` and wave distortion tensor `Ā ≠ 0` at `ε = 1`.

## Main declarations

* `waveEnsembleMeasure`, `isProbabilityMeasure_waveEnsembleMeasure`: symmetric two-point
  ensemble probability measure on `Bool`.
* `waveActualMotion`, `waveActualVelocity`, `waveActualPressure`, `waveMeanMotion`,
  `waveMeanVelocity`, `waveForwardDisp`, `waveBackwardDisp`, `waveModifiedPressure`: explicit
  3D fluid-wave ensemble family indexed by amplitude `ε : ℝ`.
* `waveMeanVelocity_divergence_ne_zero`, `waveEnsemble_glmBarA_ne_zero`,
  `waveWitness_satisfies_all_equations`: joint satisfiability and non-triviality theorems across
  Sections 2–5.

## Source correspondence

* `main.tex` (`arXiv:2601.13237v1`), Sections 2–5:
  joint non-vacuity witness for `\eqref{EulerEqn}`, `\eqref{Pseudo-Eqn}`, `\eqref{Euler-full}`,
  `\eqref{cont-A}`, `\eqref{Euler=GLM}`, `\eqref{cont-av}`, and `\eqref{weak}`.

## Formalization Notes

None (uses the repaired semi-Lagrangian momentum formulation `RepairedSemiLagrangianMomentumEqs`).
-/

public section

open PaperLib
open MeasureTheory Filter Asymptotics
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2601_13237

/-! ### Symmetric two-point ensemble probability space -/

/-- Symmetric two-point ensemble probability measure `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
noncomputable def waveEnsembleMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem isProbabilityMeasure_waveEnsembleMeasure : IsProbabilityMeasure waveEnsembleMeasure := by
  rw [isProbabilityMeasure_iff, waveEnsembleMeasure]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  simp [ENNReal.inv_two_add_inv_two]

/-- Ensemble sign `σ(true) = 1`, `σ(false) = -1`. -/
@[expose] def waveSign (ω : Bool) : ℝ :=
  if ω then 1 else -1

@[simp]
theorem waveSign_true : waveSign true = 1 := rfl

@[simp]
theorem waveSign_false : waveSign false = -1 := rfl

theorem waveSign_sq (ω : Bool) : waveSign ω * waveSign ω = 1 := by
  cases ω <;> norm_num

theorem waveEnsemble_integrable (f : Bool → ℝ) : Integrable f waveEnsembleMeasure := by
  rw [waveEnsembleMeasure]
  exact integrable_add_measure.mpr
    ⟨(integrable_dirac (by simp)).smul_measure (by norm_num),
     (integrable_dirac (by simp)).smul_measure (by norm_num)⟩

theorem waveEnsemble_integral (f : Bool → ℝ) :
    ∫ ω, f ω ∂waveEnsembleMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [waveEnsembleMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private theorem waveEnsemble_partialT_comm {φ : Bool → ScalarField} {x : Coord3} {t : ℝ}
    (h_true : DifferentiableAt ℝ (fun s ↦ φ true x s) t)
    (h_false : DifferentiableAt ℝ (fun s ↦ φ false x s) t) :
    ensembleAvg waveEnsembleMeasure (fun ω ↦ partialT (φ ω)) x t =
      partialT (ensembleAvg waveEnsembleMeasure φ) x t := by
  have hfn : (fun s ↦ ensembleAvg waveEnsembleMeasure φ x s) =
      fun s ↦ (1 / 2 : ℝ) * φ true x s + (1 / 2 : ℝ) * φ false x s := by
    funext s
    rw [ensembleAvg_apply, waveEnsemble_integral]
  have hd : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * φ true x s + (1 / 2 : ℝ) * φ false x s)
      ((1 / 2 : ℝ) * deriv (fun s ↦ φ true x s) t +
        (1 / 2 : ℝ) * deriv (fun s ↦ φ false x s) t) t :=
    (h_true.hasDerivAt.const_mul (1 / 2 : ℝ)).add (h_false.hasDerivAt.const_mul (1 / 2 : ℝ))
  rw [partialT_def, hfn, hd.deriv, ensembleAvg_apply, waveEnsemble_integral,
    partialT_def, partialT_def]

private theorem waveEnsemble_partialX_comm {φ : Bool → ScalarField} {x : Coord3} {t : ℝ}
    (h_true : DifferentiableAt ℝ (fun y ↦ φ true y t) x)
    (h_false : DifferentiableAt ℝ (fun y ↦ φ false y t) x) (i : Fin 3) :
    ensembleAvg waveEnsembleMeasure (fun ω ↦ partialX i (φ ω)) x t =
      partialX i (ensembleAvg waveEnsembleMeasure φ) x t := by
  have hfn : (fun y ↦ ensembleAvg waveEnsembleMeasure φ y t) =
      fun y ↦ (1 / 2 : ℝ) * φ true y t + (1 / 2 : ℝ) * φ false y t := by
    funext y
    rw [ensembleAvg_apply, waveEnsemble_integral]
  rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv, hfn]
  have hfd := ((h_true.hasFDerivAt.const_mul (1 / 2 : ℝ)).fun_add
    (h_false.hasFDerivAt.const_mul (1 / 2 : ℝ))).fderiv
  rw [hfd, ensembleAvg_apply, waveEnsemble_integral, partialX_def, partialX_def,
    Curvilinear.partialDeriv_eq_fderiv, Curvilinear.partialDeriv_eq_fderiv]
  simp

private theorem waveEnsemble_materialDeriv_comm {uBar : VectorField} {φ : Bool → ScalarField}
    {x : Coord3} {t : ℝ}
    (h_true : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ φ true q.1 q.2) (x, t))
    (h_false : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ φ false q.1 q.2) (x, t)) :
    ensembleAvg waveEnsembleMeasure (fun ω ↦ materialDeriv uBar (φ ω)) x t =
      materialDeriv uBar (ensembleAvg waveEnsembleMeasure φ) x t :=
  (materialDeriv_ensembleAvg (μ := waveEnsembleMeasure) (uBar := uBar) (φ := φ)
    (waveEnsemble_integrable _) (fun _ ↦ waveEnsemble_integrable _)
    (waveEnsemble_partialT_comm (differentiableAt_time_of_prod (φ := fun y s ↦ φ true y s) h_true)
      (differentiableAt_time_of_prod (φ := fun y s ↦ φ false y s) h_false)).symm
    (fun m ↦ (waveEnsemble_partialX_comm
      (differentiableAt_space_of_prod (φ := fun y s ↦ φ true y s) h_true)
      (differentiableAt_space_of_prod (φ := fun y s ↦ φ false y s) h_false) m).symm)).symm

/-! ### 3D hyperbolic stagnation-wave ensemble family -/

/-- Actual Lagrangian-to-Eulerian motion `x(X, t, ω)` of amplitude `ε` (`\eqref{Lagr-Eul}`):
`x = (exp(σ(ω) ε sin t) X_1, exp(-σ(ω) ε sin t) X_2, X_3)`. -/
noncomputable def waveActualMotion (ε : ℝ) (ω : Bool) : VectorField :=
  fun X t ↦ WithLp.toLp 2
    ![Real.exp (waveSign ω * ε * Real.sin t) * X 0,
      Real.exp (-waveSign ω * ε * Real.sin t) * X 1,
      X 2]

/-- Inverse Eulerian-to-Lagrangian motion `X(x, t, ω)` (`\eqref{Lagr-Eul}`). -/
noncomputable def waveActualMotionInv (ε : ℝ) (ω : Bool) : VectorField :=
  fun x t ↦ WithLp.toLp 2
    ![Real.exp (-waveSign ω * ε * Real.sin t) * x 0,
      Real.exp (waveSign ω * ε * Real.sin t) * x 1,
      x 2]

/-- Actual Eulerian velocity `u(x, t, ω) = (σ(ω) ε cos t x_1, -σ(ω) ε cos t x_2, 0)`. -/
noncomputable def waveActualVelocity (ε : ℝ) (ω : Bool) : VectorField :=
  fun x t ↦ WithLp.toLp 2
    ![waveSign ω * ε * Real.cos t * x 0,
      -waveSign ω * ε * Real.cos t * x 1,
      0]

/-- Actual Eulerian pressure `p(x, t, ω)` solving `D u_i = -∂p/∂x_i` (`\eqref{EulerEqn}`). -/
noncomputable def waveActualPressure (ε : ℝ) (ω : Bool) : ScalarField :=
  fun x t ↦
    -((-waveSign ω * ε * Real.sin t + (ε * Real.cos t) ^ 2) / 2) * (x 0 * x 0) -
      ((waveSign ω * ε * Real.sin t + (ε * Real.cos t) ^ 2) / 2) * (x 1 * x 1)

/-- Ensemble-averaged mean motion
`x̄(X, t) = ⟨x(X, t, ·)⟩ = (cosh(ε sin t) X_1, cosh(ε sin t) X_2, X_3)` (`\eqref{average}`). -/
noncomputable def waveMeanMotion (ε : ℝ) : VectorField :=
  fun X t ↦ WithLp.toLp 2
    ![Real.cosh (ε * Real.sin t) * X 0,
      Real.cosh (ε * Real.sin t) * X 1,
      X 2]

/-- Inverse mean motion `X(x̄, t)` (`\eqref{Lagr-Marker}`). -/
noncomputable def waveMeanMotionInv (ε : ℝ) : VectorField :=
  fun xbar t ↦ WithLp.toLp 2
    ![(Real.cosh (ε * Real.sin t))⁻¹ * xbar 0,
      (Real.cosh (ε * Real.sin t))⁻¹ * xbar 1,
      xbar 2]

/-- Mean velocity `ū(x̄, t) = tanh(ε sin t) (ε cos t) (x̄_1, x̄_2, 0)` (`\eqref{assign}`). -/
noncomputable def waveMeanVelocity (ε : ℝ) : VectorField :=
  fun xbar t ↦ WithLp.toLp 2
    ![(Real.sinh (ε * Real.sin t) / Real.cosh (ε * Real.sin t)) * (ε * Real.cos t) * xbar 0,
      (Real.sinh (ε * Real.sin t) / Real.cosh (ε * Real.sin t)) * (ε * Real.cos t) * xbar 1,
      0]

/-- Zero-mean forward Lagrangian displacement `ξ̃(x̄, t, ω)` (`\eqref{split-alpha}`). -/
noncomputable def waveForwardDisp (ε : ℝ) (ω : Bool) : VectorField :=
  fun xbar t ↦ WithLp.toLp 2
    ![waveSign ω * (Real.sinh (ε * Real.sin t) / Real.cosh (ε * Real.sin t)) * xbar 0,
      -waveSign ω * (Real.sinh (ε * Real.sin t) / Real.cosh (ε * Real.sin t)) * xbar 1,
      0]

/-- Backward Lagrangian displacement `η(x, t, ω) = x̄(x, t) - x` (`\eqref{split}`). -/
noncomputable def waveBackwardDisp (ε : ℝ) (ω : Bool) : VectorField :=
  fun x t ↦ WithLp.toLp 2
    ![(Real.cosh (ε * Real.sin t) * Real.exp (-waveSign ω * ε * Real.sin t) - 1) * x 0,
      (Real.cosh (ε * Real.sin t) * Real.exp (waveSign ω * ε * Real.sin t) - 1) * x 1,
      0]

/-- Modified pressure `p^*(x̄, t, ω) = p^ξ - (1/2) |u^ξ|^2` (`\eqref{Euler-full}`). -/
noncomputable def waveModifiedPressure (ε : ℝ) (ω : Bool) : ScalarField :=
  modifiedPressure (xiPullback (waveForwardDisp ε ω) (waveActualPressure ε ω))
    (xiPullbackVec (waveForwardDisp ε ω) (waveActualVelocity ε ω))

/-! ### Exact kinematic, Eulerian, semi-Lagrangian, and GLM identities -/

private theorem waveActualMotion_left_inv (ε : ℝ) (ω : Bool) (X : Coord3) (t : ℝ) :
    waveActualMotionInv ε ω (waveActualMotion ε ω X t) t = X := by
  ext i
  fin_cases i <;>
    simp [waveActualMotion, waveActualMotionInv, ← mul_assoc, ← Real.exp_add]

private theorem waveActualMotion_right_inv (ε : ℝ) (ω : Bool) (x : Coord3) (t : ℝ) :
    waveActualMotion ε ω (waveActualMotionInv ε ω x t) t = x := by
  ext i
  fin_cases i <;>
    simp [waveActualMotion, waveActualMotionInv, ← mul_assoc, ← Real.exp_add]

private theorem waveMeanMotion_left_inv (ε : ℝ) (X : Coord3) (t : ℝ) :
    waveMeanMotionInv ε (waveMeanMotion ε X t) t = X := by
  have hcosh : Real.cosh (ε * Real.sin t) ≠ 0 := (Real.cosh_pos _).ne'
  ext i
  fin_cases i <;> simp [waveMeanMotion, waveMeanMotionInv, hcosh]

private theorem waveMeanMotion_right_inv (ε : ℝ) (xbar : Coord3) (t : ℝ) :
    waveMeanMotion ε (waveMeanMotionInv ε xbar t) t = xbar := by
  have hcosh : Real.cosh (ε * Real.sin t) ≠ 0 := (Real.cosh_pos _).ne'
  ext i
  fin_cases i <;> simp [waveMeanMotion, waveMeanMotionInv, hcosh]

private theorem one_add_sign_tanh (ω : Bool) (θ : ℝ) :
    1 + waveSign ω * (Real.sinh θ / Real.cosh θ) = Real.exp (waveSign ω * θ) / Real.cosh θ := by
  have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  cases ω
  · simp only [waveSign_false, neg_one_mul]
    rw [← sub_eq_add_neg, one_sub_div hcosh, Real.cosh_sub_sinh]
  · simp only [waveSign_true, one_mul]
    rw [one_add_div hcosh, Real.cosh_add_sinh]

private theorem one_sub_sign_tanh (ω : Bool) (θ : ℝ) :
    1 + -waveSign ω * (Real.sinh θ / Real.cosh θ) = Real.exp (-waveSign ω * θ) / Real.cosh θ := by
  have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  cases ω
  · simp only [waveSign_false, neg_neg, one_mul]
    rw [one_add_div hcosh, Real.cosh_add_sinh]
  · simp only [waveSign_true, neg_one_mul]
    rw [← sub_eq_add_neg, one_sub_div hcosh, Real.cosh_sub_sinh]

theorem actualFromDisp_waveForwardDisp_eq (ε : ℝ) (ω : Bool) :
    actualFromDisp (waveForwardDisp ε ω) =
      inducedActualToRef (waveActualMotion ε ω) (waveMeanMotionInv ε) := by
  funext xbar t
  ext i
  fin_cases i
  · simp only [actualFromDisp_apply, waveForwardDisp, inducedActualToRef_apply, waveActualMotion,
      waveMeanMotionInv, PiLp.add_apply, Matrix.cons_val_zero]
    calc
      xbar 0 + waveSign ω * (Real.sinh (ε * Real.sin t) / Real.cosh (ε * Real.sin t)) * xbar 0
          = (1 + waveSign ω * (Real.sinh (ε * Real.sin t) / Real.cosh (ε * Real.sin t))) *
              xbar 0 := by ring
      _ = (Real.exp (waveSign ω * (ε * Real.sin t)) / Real.cosh (ε * Real.sin t)) * xbar 0 := by
            rw [one_add_sign_tanh]
      _ = Real.exp (waveSign ω * ε * Real.sin t) *
            ((Real.cosh (ε * Real.sin t))⁻¹ * xbar 0) := by
            rw [div_eq_mul_inv, mul_assoc, mul_assoc]
  · simp only [actualFromDisp_apply, waveForwardDisp, inducedActualToRef_apply, waveActualMotion,
      waveMeanMotionInv, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    calc
      xbar 1 + -waveSign ω * (Real.sinh (ε * Real.sin t) / Real.cosh (ε * Real.sin t)) * xbar 1
          = (1 + -waveSign ω * (Real.sinh (ε * Real.sin t) / Real.cosh (ε * Real.sin t))) *
              xbar 1 := by ring
      _ = (Real.exp (-waveSign ω * (ε * Real.sin t)) / Real.cosh (ε * Real.sin t)) * xbar 1 := by
            rw [one_sub_sign_tanh]
      _ = Real.exp (-waveSign ω * ε * Real.sin t) *
            ((Real.cosh (ε * Real.sin t))⁻¹ * xbar 1) := by
            rw [div_eq_mul_inv, mul_assoc, mul_assoc]
  · simp [actualFromDisp_apply, waveForwardDisp, inducedActualToRef_apply, waveActualMotion,
      waveMeanMotionInv]

theorem refFromDisp_waveBackwardDisp_eq (ε : ℝ) (ω : Bool) :
    refFromDisp (waveBackwardDisp ε ω) =
      inducedActualToRef (waveMeanMotion ε) (waveActualMotionInv ε ω) := by
  funext x t
  ext i
  fin_cases i <;>
    simp [refFromDisp_apply, waveBackwardDisp, inducedActualToRef_apply, waveMeanMotion,
      waveActualMotionInv] <;>
    ring

/-- The ensemble average of `waveActualMotion ε` equals `waveMeanMotion ε` (`\eqref{average}`). -/
theorem ensembleAvgVec_waveActualMotion (ε : ℝ) (X : Coord3) (t : ℝ) :
    ensembleAvgVec waveEnsembleMeasure (waveActualMotion ε) X t = waveMeanMotion ε X t := by
  ext i
  rw [ensembleAvgVec_apply, waveEnsemble_integral]
  fin_cases i <;>
    simp [waveActualMotion, waveMeanMotion, waveSign_true, waveSign_false, Real.cosh_eq] <;>
    ring

/-- The forward displacement `waveForwardDisp ε` has zero ensemble average (`\eqref{split-alpha}`).
-/
theorem ensembleAvgVec_waveForwardDisp (ε : ℝ) (xbar : Coord3) (t : ℝ) :
    ensembleAvgVec waveEnsembleMeasure (waveForwardDisp ε) xbar t = 0 := by
  ext i
  rw [ensembleAvgVec_apply, waveEnsemble_integral]
  fin_cases i <;>
    simp [waveForwardDisp, waveSign_true, waveSign_false]

private theorem hasDerivAt_theta (ε t : ℝ) :
    HasDerivAt (fun s ↦ ε * Real.sin s) (ε * Real.cos t) t := by
  simpa using (Real.hasDerivAt_sin t).const_mul ε

/-- Exact Eulerian incompressible Euler equations hold for `waveActualVelocity` and
`waveActualPressure` everywhere (`\eqref{EulerEqn}`). -/
theorem waveActual_incompressibleEulerEqs (ε : ℝ) (ω : Bool) (x : Coord3) (t : ℝ) :
    IncompressibleEulerEqs (waveActualVelocity ε ω) (waveActualPressure ε ω) x t := by
  rw [incompressibleEulerEqs_iff]
  let e0 : Coord3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let e1 : Coord3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  have hpx_u : ∀ i k : Fin 3,
      partialX k (fun y s ↦ waveActualVelocity ε ω y s i) x t =
        if i = k then (if i = 0 then waveSign ω * ε * Real.cos t
          else if i = 1 then -waveSign ω * ε * Real.cos t else 0) else 0 := by
    intro i k
    rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv]
    fin_cases i
    · change (fderiv ℝ (fun y : Coord3 ↦ waveActualVelocity ε ω y t 0) x)
          (EuclideanSpace.single k 1) =
        if (0 : Fin 3) = k then waveSign ω * ε * Real.cos t else 0
      have hfn : (fun y : Coord3 ↦ waveActualVelocity ε ω y t 0) =
          fun y ↦ (waveSign ω * ε * Real.cos t) * e0 y := rfl
      rw [hfn, (e0.hasFDerivAt.const_mul _).fderiv]
      fin_cases k <;> simp [e0]
    · change (fderiv ℝ (fun y : Coord3 ↦ waveActualVelocity ε ω y t 1) x)
          (EuclideanSpace.single k 1) =
        if (1 : Fin 3) = k then -waveSign ω * ε * Real.cos t else 0
      have hfn : (fun y : Coord3 ↦ waveActualVelocity ε ω y t 1) =
          fun y ↦ (-waveSign ω * ε * Real.cos t) * e1 y := rfl
      rw [hfn, (e1.hasFDerivAt.const_mul _).fderiv]
      fin_cases k <;> simp [e1]
    · fin_cases k <;> simp [waveActualVelocity]
  have hpt_u : ∀ i : Fin 3,
      partialT (fun y s ↦ waveActualVelocity ε ω y s i) x t =
        if i = 0 then -waveSign ω * ε * Real.sin t * x 0
        else if i = 1 then waveSign ω * ε * Real.sin t * x 1 else 0 := by
    intro i
    rw [partialT_def]
    fin_cases i <;> dsimp only
    · have hd : HasDerivAt (fun s ↦ waveSign ω * ε * Real.cos s * x 0)
          (-waveSign ω * ε * Real.sin t * x 0) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Real.hasDerivAt_cos t).const_mul (waveSign ω * ε)).mul_const (x 0)
      exact hd.deriv
    · have hd : HasDerivAt (fun s ↦ -waveSign ω * ε * Real.cos s * x 1)
          (waveSign ω * ε * Real.sin t * x 1) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Real.hasDerivAt_cos t).const_mul (-waveSign ω * ε)).mul_const (x 1)
      exact hd.deriv
    · simp [waveActualVelocity]
  have hpx_p : ∀ i : Fin 3,
      partialX i (waveActualPressure ε ω) x t =
        if i = 0 then -((-waveSign ω * ε * Real.sin t + (ε * Real.cos t) ^ 2)) * x 0
        else if i = 1 then -((waveSign ω * ε * Real.sin t + (ε * Real.cos t) ^ 2)) * x 1
        else 0 := by
    intro i
    rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv]
    let c0 : ℝ := -((-waveSign ω * ε * Real.sin t + (ε * Real.cos t) ^ 2) / 2)
    let c1 : ℝ := -((waveSign ω * ε * Real.sin t + (ε * Real.cos t) ^ 2) / 2)
    have hfn : (fun y : Coord3 ↦ waveActualPressure ε ω y t) =
        fun y ↦ c0 * (e0 y * e0 y) + c1 * (e1 y * e1 y) := by
      funext y
      simp [waveActualPressure, c0, c1, e0, e1]
      ring
    have hfd := ((e0.hasFDerivAt (x := x)).fun_mul (e0.hasFDerivAt (x := x))).const_mul c0
      |>.fun_add (((e1.hasFDerivAt (x := x)).fun_mul (e1.hasFDerivAt (x := x))).const_mul c1)
    rw [hfn, hfd.fderiv]
    fin_cases i <;> simp [c0, c1, e0, e1] <;> ring
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [materialDeriv_def, Fin.sum_univ_three]
    have hsq := waveSign_sq ω
    fin_cases i
    · change partialT (fun y s ↦ waveActualVelocity ε ω y s 0) x t +
          (waveActualVelocity ε ω x t 0 *
              partialX 0 (fun y s ↦ waveActualVelocity ε ω y s 0) x t +
            waveActualVelocity ε ω x t 1 *
              partialX 1 (fun y s ↦ waveActualVelocity ε ω y s 0) x t +
            waveActualVelocity ε ω x t 2 *
              partialX 2 (fun y s ↦ waveActualVelocity ε ω y s 0) x t) =
          -partialX 0 (waveActualPressure ε ω) x t
      rw [hpt_u 0, hpx_u 0 0, hpx_u 0 1, hpx_u 0 2, hpx_p 0]
      simp only [waveActualVelocity, Matrix.cons_val_zero, ↓reduceIte, zero_ne_one, Fin.isValue,
        Fin.reduceEq, mul_zero, add_zero]
      calc
        -waveSign ω * ε * Real.sin t * x 0 +
            waveSign ω * ε * Real.cos t * x 0 * (waveSign ω * ε * Real.cos t)
            = -waveSign ω * ε * Real.sin t * x 0 +
                (waveSign ω * waveSign ω) * (ε * Real.cos t) ^ 2 * x 0 := by ring
        _ = -(-((-waveSign ω * ε * Real.sin t + (ε * Real.cos t) ^ 2)) * x 0) := by
              rw [hsq]; ring
    · change partialT (fun y s ↦ waveActualVelocity ε ω y s 1) x t +
          (waveActualVelocity ε ω x t 0 *
              partialX 0 (fun y s ↦ waveActualVelocity ε ω y s 1) x t +
            waveActualVelocity ε ω x t 1 *
              partialX 1 (fun y s ↦ waveActualVelocity ε ω y s 1) x t +
            waveActualVelocity ε ω x t 2 *
              partialX 2 (fun y s ↦ waveActualVelocity ε ω y s 1) x t) =
          -partialX 1 (waveActualPressure ε ω) x t
      rw [hpt_u 1, hpx_u 1 0, hpx_u 1 1, hpx_u 1 2, hpx_p 1]
      simp only [waveActualVelocity, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte,
        one_ne_zero, Fin.isValue, Fin.reduceEq, mul_zero, zero_add, add_zero]
      calc
        waveSign ω * ε * Real.sin t * x 1 +
            -waveSign ω * ε * Real.cos t * x 1 * (-waveSign ω * ε * Real.cos t)
            = waveSign ω * ε * Real.sin t * x 1 +
                (waveSign ω * waveSign ω) * (ε * Real.cos t) ^ 2 * x 1 := by ring
        _ = -(-((waveSign ω * ε * Real.sin t + (ε * Real.cos t) ^ 2)) * x 1) := by
              rw [hsq]; ring
    · change partialT (fun y s ↦ waveActualVelocity ε ω y s 2) x t +
          (waveActualVelocity ε ω x t 0 *
              partialX 0 (fun y s ↦ waveActualVelocity ε ω y s 2) x t +
            waveActualVelocity ε ω x t 1 *
              partialX 1 (fun y s ↦ waveActualVelocity ε ω y s 2) x t +
            waveActualVelocity ε ω x t 2 *
              partialX 2 (fun y s ↦ waveActualVelocity ε ω y s 2) x t) =
          -partialX 2 (waveActualPressure ε ω) x t
      rw [hpt_u 2, hpx_u 2 0, hpx_u 2 1, hpx_u 2 2, hpx_p 2]
      simp
  · rw [divergence3_def, Fin.sum_univ_three, hpx_u 0 0, hpx_u 1 1, hpx_u 2 2]
    simp

private theorem waveActual_lagrangianVelocity (ε : ℝ) (ω : Bool) (X : Coord3) (t : ℝ) :
    waveActualVelocity ε ω (waveActualMotion ε ω X t) t =
      lagrangianVelocity (waveActualMotion ε ω) X t := by
  ext i
  rw [lagrangianVelocity_apply, partialT_def]
  fin_cases i
  · change (waveActualVelocity ε ω (waveActualMotion ε ω X t) t).ofLp 0 =
      deriv (fun s ↦ (waveActualMotion ε ω X s).ofLp 0) t
    simp only [waveActualVelocity, waveActualMotion, Matrix.cons_val_zero]
    have hd : HasDerivAt (fun s ↦ Real.exp (waveSign ω * ε * Real.sin s) * X 0)
        (Real.exp (waveSign ω * ε * Real.sin t) * (waveSign ω * ε * Real.cos t) * X 0) t := by
      have harg : HasDerivAt (fun s ↦ waveSign ω * ε * Real.sin s)
          (waveSign ω * ε * Real.cos t) t := by
        simpa [mul_assoc] using (hasDerivAt_theta ε t).const_mul (waveSign ω)
      exact harg.exp.mul_const (X 0)
    rw [hd.deriv]
    ring
  · change (waveActualVelocity ε ω (waveActualMotion ε ω X t) t).ofLp 1 =
      deriv (fun s ↦ (waveActualMotion ε ω X s).ofLp 1) t
    simp only [waveActualVelocity, waveActualMotion, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hd : HasDerivAt (fun s ↦ Real.exp (-waveSign ω * ε * Real.sin s) * X 1)
        (Real.exp (-waveSign ω * ε * Real.sin t) * (-waveSign ω * ε * Real.cos t) * X 1) t := by
      have harg : HasDerivAt (fun s ↦ -waveSign ω * ε * Real.sin s)
          (-waveSign ω * ε * Real.cos t) t := by
        simpa [mul_assoc] using (hasDerivAt_theta ε t).const_mul (-waveSign ω)
      exact harg.exp.mul_const (X 1)
    rw [hd.deriv]
    ring
  · simp [waveActualVelocity, waveActualMotion]

private theorem waveMean_lagrangianVelocity (ε : ℝ) (X : Coord3) (t : ℝ) :
    waveMeanVelocity ε (waveMeanMotion ε X t) t = lagrangianVelocity (waveMeanMotion ε) X t := by
  have hcosh : Real.cosh (ε * Real.sin t) ≠ 0 := (Real.cosh_pos _).ne'
  ext i
  rw [lagrangianVelocity_apply, partialT_def]
  fin_cases i
  · change (waveMeanVelocity ε (waveMeanMotion ε X t) t).ofLp 0 =
      deriv (fun s ↦ (waveMeanMotion ε X s).ofLp 0) t
    simp only [waveMeanVelocity, waveMeanMotion, Matrix.cons_val_zero]
    have hd : HasDerivAt (fun s ↦ Real.cosh (ε * Real.sin s) * X 0)
        (Real.sinh (ε * Real.sin t) * (ε * Real.cos t) * X 0) t :=
      (hasDerivAt_theta ε t).cosh.mul_const (X 0)
    rw [hd.deriv]
    field_simp [hcosh]
  · change (waveMeanVelocity ε (waveMeanMotion ε X t) t).ofLp 1 =
      deriv (fun s ↦ (waveMeanMotion ε X s).ofLp 1) t
    simp only [waveMeanVelocity, waveMeanMotion, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hd : HasDerivAt (fun s ↦ Real.cosh (ε * Real.sin s) * X 1)
        (Real.sinh (ε * Real.sin t) * (ε * Real.cos t) * X 1) t :=
      (hasDerivAt_theta ε t).cosh.mul_const (X 1)
    rw [hd.deriv]
    field_simp [hcosh]
  · simp [waveMeanVelocity, waveMeanMotion]

/-- Non-vanishing divergence of the mean velocity `ū`: `∇·ū = 2 tanh(ε sin t) ε cos t ≠ 0` at
`t = π/4, ε = 1` (confirming Section 3/4's remark that `ū` is compressible). -/
theorem waveMeanVelocity_divergence_ne_zero (xbar : Coord3) :
    divergence3 (waveMeanVelocity 1) xbar (Real.pi / 4) ≠ 0 := by
  let e0 : Coord3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let e1 : Coord3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  rw [divergence3_def, Fin.sum_univ_three]
  have hpx0 : partialX 0 (fun y s ↦ waveMeanVelocity 1 y s 0) xbar (Real.pi / 4) =
      (Real.sinh (1 * Real.sin (Real.pi / 4)) / Real.cosh (1 * Real.sin (Real.pi / 4))) *
        (1 * Real.cos (Real.pi / 4)) := by
    rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv]
    have hfn : (fun y : Coord3 ↦ waveMeanVelocity 1 y (Real.pi / 4) 0) =
        fun y ↦ ((Real.sinh (1 * Real.sin (Real.pi / 4)) /
          Real.cosh (1 * Real.sin (Real.pi / 4))) *
          (1 * Real.cos (Real.pi / 4))) * e0 y := rfl
    rw [hfn, (e0.hasFDerivAt.const_mul _).fderiv]
    simp [e0]
  have hpx1 : partialX 1 (fun y s ↦ waveMeanVelocity 1 y s 1) xbar (Real.pi / 4) =
      (Real.sinh (1 * Real.sin (Real.pi / 4)) / Real.cosh (1 * Real.sin (Real.pi / 4))) *
        (1 * Real.cos (Real.pi / 4)) := by
    rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv]
    have hfn : (fun y : Coord3 ↦ waveMeanVelocity 1 y (Real.pi / 4) 1) =
        fun y ↦ ((Real.sinh (1 * Real.sin (Real.pi / 4)) /
          Real.cosh (1 * Real.sin (Real.pi / 4))) *
          (1 * Real.cos (Real.pi / 4))) * e1 y := rfl
    rw [hfn, (e1.hasFDerivAt.const_mul _).fderiv]
    simp [e1]
  have hpx2 : partialX 2 (fun y s ↦ waveMeanVelocity 1 y s 2) xbar (Real.pi / 4) = 0 := by
    simp [waveMeanVelocity]
  rw [hpx0, hpx1, hpx2, add_zero, ← two_mul]
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hsinh_ne : Real.sinh (1 * Real.sin (Real.pi / 4)) ≠ 0 := by
    rw [one_mul]
    exact (Real.sinh_pos_iff.mpr hsin_pos).ne'
  have hcosh_ne : Real.cosh (1 * Real.sin (Real.pi / 4)) ≠ 0 := (Real.cosh_pos _).ne'
  have hcos1_ne : (1 : ℝ) * Real.cos (Real.pi / 4) ≠ 0 := by
    rw [one_mul]
    exact hcos_pos.ne'
  exact mul_ne_zero two_ne_zero (mul_ne_zero (div_ne_zero hsinh_ne hcosh_ne) hcos1_ne)

/-- Non-vanishing wave distortion tensor `Ā_{00} = -tanh²(sin(π/4)) ≠ 0` at `xbar = (1, 0, 0)`,
`t = π/4`, `ε = 1`. -/
theorem waveEnsemble_glmBarA_ne_zero :
    glmBarA waveEnsembleMeasure (waveForwardDisp 1) (EuclideanSpace.single 0 1)
      (Real.pi / 4) 0 0 ≠ 0 := by
  let e0 : Coord3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let e1 : Coord3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let c : ℝ := Real.sinh (1 * Real.sin (Real.pi / 4)) / Real.cosh (1 * Real.sin (Real.pi / 4))
  have hpx : ∀ ω : Bool, ∀ m : Fin 3,
      partialX 0 (fun y s ↦ waveForwardDisp 1 ω y s m) (EuclideanSpace.single 0 1)
        (Real.pi / 4) = if m = 0 then waveSign ω * c else 0 := by
    intro ω m
    rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv]
    fin_cases m
    · change (fderiv ℝ (fun y : Coord3 ↦ waveForwardDisp 1 ω y (Real.pi / 4) 0)
          (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) =
        if (0 : Fin 3) = 0 then waveSign ω * c else 0
      have hfn : (fun y : Coord3 ↦ waveForwardDisp 1 ω y (Real.pi / 4) 0) =
          fun y ↦ (waveSign ω * c) * e0 y := rfl
      rw [hfn, (e0.hasFDerivAt.const_mul _).fderiv]
      simp [e0]
    · change (fderiv ℝ (fun y : Coord3 ↦ waveForwardDisp 1 ω y (Real.pi / 4) 1)
          (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) =
        if (1 : Fin 3) = 0 then waveSign ω * c else 0
      have hfn : (fun y : Coord3 ↦ waveForwardDisp 1 ω y (Real.pi / 4) 1) =
          fun y ↦ (-waveSign ω * c) * e1 y := rfl
      rw [hfn, (e1.hasFDerivAt.const_mul _).fderiv]
      simp [e1]
    · simp [waveForwardDisp]
  rw [glmBarA_apply, ensembleAvg_apply, waveEnsemble_integral]
  simp only [Fin.sum_univ_three, hpx, ↓reduceIte, one_ne_zero, Fin.isValue, Fin.reduceEq,
    mul_zero, add_zero, waveSign_true, waveSign_false, one_mul, neg_one_mul]
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have hsinh_ne : Real.sinh (1 * Real.sin (Real.pi / 4)) ≠ 0 := by
    rw [one_mul]
    exact (Real.sinh_pos_iff.mpr hsin_pos).ne'
  have hcosh_ne : Real.cosh (1 * Real.sin (Real.pi / 4)) ≠ 0 := (Real.cosh_pos _).ne'
  have hc_ne : c ≠ 0 := div_ne_zero hsinh_ne hcosh_ne
  intro h0
  have hsq : c * c = 0 := by linarith
  rcases mul_eq_zero.mp hsq with h | h <;> exact hc_ne h

/-- Joint satisfiability theorem across Sections 2–5: for every amplitude `ε`, realization `ω`,
point `xbar`, and time `t`, the 3D hyperbolic stagnation-wave ensemble solves the Eulerian,
pseudo-Lagrangian, repaired semi-Lagrangian, and GLM governing equations simultaneously. -/
theorem waveWitness_satisfies_all_equations (ε : ℝ) (ω : Bool) (xbar : Coord3) (t : ℝ) :
    IncompressibleEulerEqs (waveActualVelocity ε ω) (waveActualPressure ε ω)
      (actualFromDisp (waveForwardDisp ε ω) xbar t) t ∧
    PseudoLagrangianEulerEqs (actualFromDisp (waveForwardDisp ε ω)) (waveMeanVelocity ε)
      (xiPullbackVec (waveForwardDisp ε ω) (waveActualVelocity ε ω))
      (xiPullback (waveForwardDisp ε ω) (waveActualPressure ε ω)) xbar t ∧
    RepairedSemiLagrangianMomentumEqs (waveMeanVelocity ε) (waveForwardDisp ε ω)
      (waveModifiedPressure ε ω) xbar t ∧
    SemiLagrangianContinuityEqs (waveMeanVelocity ε) (waveForwardDisp ε ω)
      (waveBackwardDisp ε ω) xbar t ∧
    GLMMomentumEqs waveEnsembleMeasure (waveMeanVelocity ε) (waveForwardDisp ε)
      (waveModifiedPressure ε) xbar t ∧
    GLMContinuityEqs waveEnsembleMeasure (waveMeanVelocity ε) (waveForwardDisp ε)
      (waveBackwardDisp ε) xbar t ∧
    GLMContinuityInvEqs waveEnsembleMeasure (waveMeanVelocity ε) (waveForwardDisp ε) xbar t ∧
    PrescribedWaveGLMSystem waveEnsembleMeasure (waveForwardDisp ε) (waveMeanVelocity ε)
      (waveModifiedPressure ε) xbar t := by
  have : IsProbabilityMeasure waveEnsembleMeasure := isProbabilityMeasure_waveEnsembleMeasure
  let e0 : Coord3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let e1 : Coord3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  have hcosh_ne : ∀ s : ℝ, Real.cosh (ε * Real.sin s) ≠ 0 := fun s ↦ (Real.cosh_pos _).ne'
  have hSmooth_coeff : ContDiff ℝ 3
      (fun s : ℝ ↦ Real.sinh (ε * Real.sin s) / Real.cosh (ε * Real.sin s)) := by
    have hnum : ContDiff ℝ 3 (fun s : ℝ ↦ Real.sinh (ε * Real.sin s)) :=
      Real.contDiff_sinh.comp (contDiff_const.mul Real.contDiff_sin)
    have hden : ContDiff ℝ 3 (fun s : ℝ ↦ Real.cosh (ε * Real.sin s)) :=
      Real.contDiff_cosh.comp (contDiff_const.mul Real.contDiff_sin)
    exact hnum.div hden hcosh_ne
  have hxi_smooth3 : ∀ ω' : Bool, ∀ i : Fin 3, ∀ y s,
      ContDiffAt ℝ 3 (fun q : Coord3 × ℝ ↦ waveForwardDisp ε ω' q.1 q.2 i) (y, s) := by
    intro ω' i y s
    fin_cases i
    · change ContDiffAt ℝ 3 (fun q : Coord3 × ℝ ↦ waveForwardDisp ε ω' q.1 q.2 0) (y, s)
      have hfn : (fun q : Coord3 × ℝ ↦ waveForwardDisp ε ω' q.1 q.2 0) =
          fun q ↦ (waveSign ω' *
            (Real.sinh (ε * Real.sin q.2) / Real.cosh (ε * Real.sin q.2))) * e0 q.1 := rfl
      rw [hfn]
      exact (contDiffAt_const.mul
          (hSmooth_coeff.contDiffAt.comp (y, s) contDiff_snd.contDiffAt)).mul
        (e0.contDiff.contDiffAt.comp (y, s) contDiff_fst.contDiffAt)
    · change ContDiffAt ℝ 3 (fun q : Coord3 × ℝ ↦ waveForwardDisp ε ω' q.1 q.2 1) (y, s)
      have hfn : (fun q : Coord3 × ℝ ↦ waveForwardDisp ε ω' q.1 q.2 1) =
          fun q ↦ (-waveSign ω' *
            (Real.sinh (ε * Real.sin q.2) / Real.cosh (ε * Real.sin q.2))) * e1 q.1 := rfl
      rw [hfn]
      exact (contDiffAt_const.mul
          (hSmooth_coeff.contDiffAt.comp (y, s) contDiff_snd.contDiffAt)).mul
        (e1.contDiff.contDiffAt.comp (y, s) contDiff_fst.contDiffAt)
    · exact contDiffAt_const
  have hxi_smooth : ∀ ω' : Bool, ∀ i : Fin 3, ∀ y s,
      ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ waveForwardDisp ε ω' q.1 q.2 i) (y, s) :=
    fun ω' i y s ↦ (hxi_smooth3 ω' i y s).of_le (by norm_num)
  have huBar_smooth2 : ∀ i : Fin 3, ∀ y s,
      ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ waveMeanVelocity ε q.1 q.2 i) (y, s) := by
    intro i y s
    have hcos : ContDiff ℝ 2 (fun r : ℝ ↦ ε * Real.cos r) := contDiff_const.mul Real.contDiff_cos
    fin_cases i
    · change ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ waveMeanVelocity ε q.1 q.2 0) (y, s)
      have hfn : (fun q : Coord3 × ℝ ↦ waveMeanVelocity ε q.1 q.2 0) =
          fun q ↦ ((Real.sinh (ε * Real.sin q.2) / Real.cosh (ε * Real.sin q.2)) *
            (ε * Real.cos q.2)) * e0 q.1 := rfl
      rw [hfn]
      exact (((hSmooth_coeff.of_le (by norm_num)).contDiffAt.comp (y, s)
          contDiff_snd.contDiffAt).mul
        (hcos.contDiffAt.comp (y, s) contDiff_snd.contDiffAt)).mul
        (e0.contDiff.contDiffAt.comp (y, s) contDiff_fst.contDiffAt)
    · change ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ waveMeanVelocity ε q.1 q.2 1) (y, s)
      have hfn : (fun q : Coord3 × ℝ ↦ waveMeanVelocity ε q.1 q.2 1) =
          fun q ↦ ((Real.sinh (ε * Real.sin q.2) / Real.cosh (ε * Real.sin q.2)) *
            (ε * Real.cos q.2)) * e1 q.1 := rfl
      rw [hfn]
      exact (((hSmooth_coeff.of_le (by norm_num)).contDiffAt.comp (y, s)
          contDiff_snd.contDiffAt).mul
        (hcos.contDiffAt.comp (y, s) contDiff_snd.contDiffAt)).mul
        (e1.contDiff.contDiffAt.comp (y, s) contDiff_fst.contDiffAt)
    · exact contDiffAt_const
  have huBar_smooth : ∀ i : Fin 3, ∀ y s,
      ContDiffAt ℝ 1 (fun q : Coord3 × ℝ ↦ waveMeanVelocity ε q.1 q.2 i) (y, s) :=
    fun i y s ↦ (huBar_smooth2 i y s).of_le (by norm_num)
  have heta_diff : ∀ ω' : Bool, ∀ z s,
      DifferentiableAt ℝ (fun y ↦ waveBackwardDisp ε ω' y s) z := by
    intro ω' z s
    refine differentiableAt_coord3 fun i ↦ ?_
    fin_cases i <;> dsimp only
    · exact (differentiableAt_const _).mul e0.differentiableAt
    · exact (differentiableAt_const _).mul e1.differentiableAt
    · exact differentiableAt_const 0
  have hLeft_all : ∀ ω' : Bool, ∀ y s,
      refFromDisp (waveBackwardDisp ε ω') (actualFromDisp (waveForwardDisp ε ω') y s) s = y := by
    intro ω' y s
    rw [refFromDisp_waveBackwardDisp_eq, actualFromDisp_waveForwardDisp_eq]
    simp only [inducedActualToRef_apply, waveActualMotion_left_inv, waveMeanMotion_right_inv]
  have hRight_all : ∀ ω' : Bool, ∀ z s,
      actualFromDisp (waveForwardDisp ε ω') (refFromDisp (waveBackwardDisp ε ω') z s) s = z := by
    intro ω' z s
    rw [refFromDisp_waveBackwardDisp_eq, actualFromDisp_waveForwardDisp_eq]
    simp only [inducedActualToRef_apply, waveMeanMotion_left_inv, waveActualMotion_right_inv]
  have hp_diff : ∀ ω' : Bool, ∀ z s,
      DifferentiableAt ℝ (fun y ↦ waveActualPressure ε ω' y s) z := by
    intro ω' z s
    let c0 : ℝ := -((-waveSign ω' * ε * Real.sin s + (ε * Real.cos s) ^ 2) / 2)
    let c1 : ℝ := -((waveSign ω' * ε * Real.sin s + (ε * Real.cos s) ^ 2) / 2)
    have hfn : (fun y : Coord3 ↦ waveActualPressure ε ω' y s) =
        fun y ↦ c0 * (e0 y * e0 y) + c1 * (e1 y * e1 y) := by
      funext y
      simp [waveActualPressure, c0, c1, e0, e1]
      ring
    rw [hfn]
    exact (((e0.differentiableAt.mul e0.differentiableAt).const_mul c0).add
      ((e1.differentiableAt.mul e1.differentiableAt).const_mul c1))
  have hu_diff : ∀ ω' : Bool, ∀ z s, ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ waveActualVelocity ε ω' y s i) z := by
    intro ω' z s i
    fin_cases i <;> dsimp only
    · exact (differentiableAt_const _).mul e0.differentiableAt
    · exact (differentiableAt_const _).mul e1.differentiableAt
    · exact differentiableAt_const 0
  have hu_prod_diff : ∀ ω' : Bool, ∀ i : Fin 3, ∀ z s,
      DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ waveActualVelocity ε ω' q.1 q.2 i) (z, s) := by
    intro ω' i z s
    fin_cases i
    · change DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ waveActualVelocity ε ω' q.1 q.2 0) (z, s)
      have hfn : (fun q : Coord3 × ℝ ↦ waveActualVelocity ε ω' q.1 q.2 0) =
          fun q ↦ (waveSign ω' * ε * Real.cos q.2) * e0 q.1 := rfl
      rw [hfn]
      exact (((differentiableAt_const _).mul
          (Real.differentiable_cos.differentiableAt.comp (z, s) differentiableAt_snd)).mul
        (e0.differentiableAt.comp (z, s) differentiableAt_fst))
    · change DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ waveActualVelocity ε ω' q.1 q.2 1) (z, s)
      have hfn : (fun q : Coord3 × ℝ ↦ waveActualVelocity ε ω' q.1 q.2 1) =
          fun q ↦ (-waveSign ω' * ε * Real.cos q.2) * e1 q.1 := rfl
      rw [hfn]
      exact (((differentiableAt_const _).mul
          (Real.differentiable_cos.differentiableAt.comp (z, s) differentiableAt_snd)).mul
        (e1.differentiableAt.comp (z, s) differentiableAt_fst))
    · exact differentiableAt_const 0
  have hMat_all : ∀ ω' : Bool, ∀ y s, ∀ i : Fin 3,
      materialDeriv (waveMeanVelocity ε)
        (fun z r ↦ xiPullbackVec (waveForwardDisp ε ω') (waveActualVelocity ε ω') z r i) y s =
        materialDeriv (waveActualVelocity ε ω') (fun z r ↦ waveActualVelocity ε ω' z r i)
          (actualFromDisp (waveForwardDisp ε ω') y s) s := by
    intro ω' y s i
    let X0 := waveMeanMotionInv ε y s
    have hX0 : waveMeanMotion ε X0 s = y := waveMeanMotion_right_inv ε y s
    have hRel : ∀ r, actualFromDisp (waveForwardDisp ε ω') (waveMeanMotion ε X0 r) r =
        waveActualMotion ε ω' X0 r := fun r ↦ by
      rw [actualFromDisp_waveForwardDisp_eq, inducedActualToRef_apply, waveMeanMotion_left_inv]
    have hxAct_t : DifferentiableAt ℝ (fun r ↦ waveActualMotion ε ω' X0 r) s := by
      refine differentiableAt_coord3 fun j ↦ ?_
      fin_cases j <;> dsimp only
      · have harg : HasDerivAt (fun r ↦ waveSign ω' * ε * Real.sin r)
            (waveSign ω' * ε * Real.cos s) s := by
          simpa only [mul_assoc] using (hasDerivAt_theta ε s).const_mul (waveSign ω')
        exact harg.differentiableAt.exp.mul_const (X0 0)
      · have harg : HasDerivAt (fun r ↦ -waveSign ω' * ε * Real.sin r)
            (-waveSign ω' * ε * Real.cos s) s := by
          simpa only [mul_assoc] using (hasDerivAt_theta ε s).const_mul (-waveSign ω')
        exact harg.differentiableAt.exp.mul_const (X0 1)
      · exact differentiableAt_const (X0 2)
    have hxMean_t : DifferentiableAt ℝ (fun r ↦ waveMeanMotion ε X0 r) s := by
      refine differentiableAt_coord3 fun j ↦ ?_
      fin_cases j <;> dsimp only
      · exact (hasDerivAt_theta ε s).differentiableAt.cosh.mul_const (X0 0)
      · exact (hasDerivAt_theta ε s).differentiableAt.cosh.mul_const (X0 1)
      · exact differentiableAt_const (X0 2)
    have hxMap_prod : DifferentiableAt ℝ
        (fun q : Coord3 × ℝ ↦ actualFromDisp (waveForwardDisp ε ω') q.1 q.2) (y, s) := by
      refine differentiableAt_coord3 fun j ↦ ?_
      have hj := ((hxi_smooth ω' j y s).differentiableAt (by norm_num))
      have hcoord : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ q.1 j) (y, s) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (y, s) differentiableAt_fst
      have hfn : (fun q : Coord3 × ℝ ↦ actualFromDisp (waveForwardDisp ε ω') q.1 q.2 j) =
          fun q ↦ q.1 j + waveForwardDisp ε ω' q.1 q.2 j := by
        funext q
        rw [actualFromDisp_apply, PiLp.add_apply]
      rw [hfn]
      exact hcoord.add hj
    have hPull_prod : DifferentiableAt ℝ
        (fun q : Coord3 × ℝ ↦ pullbackScalar (actualFromDisp (waveForwardDisp ε ω'))
          (fun z r ↦ waveActualVelocity ε ω' z r i) q.1 q.2) (waveMeanMotion ε X0 s, s) := by
      rw [hX0]
      have hcomp : (fun q : Coord3 × ℝ ↦ pullbackScalar (actualFromDisp (waveForwardDisp ε ω'))
          (fun z r ↦ waveActualVelocity ε ω' z r i) q.1 q.2) =
          (fun p : Coord3 × ℝ ↦ waveActualVelocity ε ω' p.1 p.2 i) ∘
            fun q : Coord3 × ℝ ↦ (actualFromDisp (waveForwardDisp ε ω') q.1 q.2, q.2) := by
        funext q
        simp [pullbackScalar_apply]
      rw [hcomp]
      exact (hu_prod_diff ω' i _ s).comp (y, s) (hxMap_prod.prodMk differentiableAt_snd)
    have hm := materialDeriv_eulerian_eq_ref (Φ := fun z r ↦ waveActualVelocity ε ω' z r i)
      (xAct := waveActualMotion ε ω') (xRef := waveMeanMotion ε)
      (xMap := actualFromDisp (waveForwardDisp ε ω'))
      (u := waveActualVelocity ε ω') (uHat := waveMeanVelocity ε)
      (X := X0) (t := s)
      (hu_prod_diff ω' i (waveActualMotion ε ω' X0 s) s) hPull_prod hxAct_t hxMean_t hRel
      (waveActual_lagrangianVelocity ε ω' X0 s) (waveMean_lagrangianVelocity ε X0 s)
    have hpull_eq :
        (fun z r ↦ xiPullbackVec (waveForwardDisp ε ω') (waveActualVelocity ε ω') z r i) =
          pullbackScalar (actualFromDisp (waveForwardDisp ε ω'))
            (fun z r ↦ waveActualVelocity ε ω' z r i) := by
      funext z r
      simp [xiPullbackVec_apply, pullbackScalar_apply]
    rw [hpull_eq, ← hX0, hRel s]
    exact hm.symm
  have huPull_all : ∀ ω' : Bool, ∀ y s, ∀ i : Fin 3,
      xiPullbackVec (waveForwardDisp ε ω') (waveActualVelocity ε ω') y s i =
        waveMeanVelocity ε y s i +
          materialDeriv (waveMeanVelocity ε) (fun z r ↦ waveForwardDisp ε ω' z r i) y s := by
    intro ω' y s i
    let X0 := waveMeanMotionInv ε y s
    have hxi_eq : ∀ z r, waveForwardDisp ε ω' z r =
        inducedActualToRef (waveActualMotion ε ω') (waveMeanMotionInv ε) z r - z := by
      intro z r
      rw [← actualFromDisp_waveForwardDisp_eq]
      ext j
      simp [actualFromDisp_apply]
    have hxAct_t : DifferentiableAt ℝ (fun r ↦ waveActualMotion ε ω' X0 r) s := by
      refine differentiableAt_coord3 fun j ↦ ?_
      fin_cases j <;> dsimp only
      · have harg : HasDerivAt (fun r ↦ waveSign ω' * ε * Real.sin r)
            (waveSign ω' * ε * Real.cos s) s := by
          simpa only [mul_assoc] using (hasDerivAt_theta ε s).const_mul (waveSign ω')
        exact harg.differentiableAt.exp.mul_const (X0 0)
      · have harg : HasDerivAt (fun r ↦ -waveSign ω' * ε * Real.sin r)
            (-waveSign ω' * ε * Real.cos s) s := by
          simpa only [mul_assoc] using (hasDerivAt_theta ε s).const_mul (-waveSign ω')
        exact harg.differentiableAt.exp.mul_const (X0 1)
      · exact differentiableAt_const (X0 2)
    have hxMean_t : DifferentiableAt ℝ (fun r ↦ waveMeanMotion ε X0 r) s := by
      refine differentiableAt_coord3 fun j ↦ ?_
      fin_cases j <;> dsimp only
      · exact (hasDerivAt_theta ε s).differentiableAt.cosh.mul_const (X0 0)
      · exact (hasDerivAt_theta ε s).differentiableAt.cosh.mul_const (X0 1)
      · exact differentiableAt_const (X0 2)
    have hmd := materialDeriv_xi_eq_uPull_sub_uHat (xAct := waveActualMotion ε ω')
      (xRef := waveMeanMotion ε) (xRefInv := waveMeanMotionInv ε)
      (u := waveActualVelocity ε ω') (uHat := waveMeanVelocity ε)
      (xi := waveForwardDisp ε ω') (xhat := y) (t := s)
      (waveMeanMotion_left_inv ε) (waveMeanMotion_right_inv ε) hxi_eq hxAct_t hxMean_t
      (fun j ↦ differentiableAt_space_of_prod (φ := fun q1 q2 ↦ waveForwardDisp ε ω' q1 q2 j)
        ((hxi_smooth ω' j y s).differentiableAt (by norm_num)))
      (fun j ↦ (hxi_smooth ω' j y s).differentiableAt (by norm_num))
      (waveActual_lagrangianVelocity ε ω') (waveMean_lagrangianVelocity ε) i
    linarith
  have hDxi_prod : ∀ ω' : Bool, ∀ i : Fin 3, ∀ y s,
      DifferentiableAt ℝ
        (fun q : Coord3 × ℝ ↦
          materialDeriv (waveMeanVelocity ε) (fun z r ↦ waveForwardDisp ε ω' z r i) q.1 q.2)
        (y, s) :=
    fun ω' i y s ↦ differentiableAt_materialDeriv_prod
      (fun j ↦ (huBar_smooth j y s).differentiableAt (by norm_num)) (hxi_smooth ω' i y s)
  have hPi_diff : ∀ ω' : Bool, ∀ i : Fin 3,
      DifferentiableAt ℝ
        (fun q : Coord3 × ℝ ↦
          (waveMeanVelocity ε q.1 q.2 i) -
            pseudomomentum (waveMeanVelocity ε) (waveForwardDisp ε ω') q.1 q.2 i)
        (xbar, t) := by
    intro ω' i
    have hneg : DifferentiableAt ℝ
        (fun q : Coord3 × ℝ ↦
          -pseudomomentum (waveMeanVelocity ε) (waveForwardDisp ε ω') q.1 q.2 i) (xbar, t) := by
      have hfn : (fun q : Coord3 × ℝ ↦
          -pseudomomentum (waveMeanVelocity ε) (waveForwardDisp ε ω') q.1 q.2 i) =
          fun q ↦ ∑ k : Fin 3,
            partialX i (fun z r ↦ waveForwardDisp ε ω' z r k) q.1 q.2 *
              materialDeriv (waveMeanVelocity ε)
                (fun z r ↦ waveForwardDisp ε ω' z r k) q.1 q.2 := by
        funext q
        rw [pseudomomentum_apply, neg_neg]
      rw [hfn]
      exact DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_partialX_prod (hxi_smooth ω' k xbar t) i).mul (hDxi_prod ω' k xbar t)
    have hsub_fn : (fun q : Coord3 × ℝ ↦
        waveMeanVelocity ε q.1 q.2 i -
          pseudomomentum (waveMeanVelocity ε) (waveForwardDisp ε ω') q.1 q.2 i) =
        fun q ↦ waveMeanVelocity ε q.1 q.2 i +
          (-pseudomomentum (waveMeanVelocity ε) (waveForwardDisp ε ω') q.1 q.2 i) := by
      funext q
      ring
    rw [hsub_fn]
    exact ((huBar_smooth i xbar t).differentiableAt (by norm_num)).add hneg
  have hSemi : ∀ ω' : Bool, ∀ y s,
      RepairedSemiLagrangianMomentumEqs (waveMeanVelocity ε) (waveForwardDisp ε ω')
        (waveModifiedPressure ε ω') y s ∧
      SemiLagrangianContinuityEqs (waveMeanVelocity ε) (waveForwardDisp ε ω')
        (waveBackwardDisp ε ω') y s := by
    intro ω' y s
    have heul := waveActual_incompressibleEulerEqs ε ω'
      (actualFromDisp (waveForwardDisp ε ω') y s) s
    exact (repairedSemiLagrangianEqs_iff_incompressibleEulerEqs
      (fun i ↦ hxi_smooth ω' i y s) (fun i ↦ huBar_smooth i y s)
      (by simpa [actualFromDisp_apply] using
        heta_diff ω' (actualFromDisp (waveForwardDisp ε ω') y s) s)
      (Eventually.of_forall fun z ↦ hLeft_all ω' z s)
      (Eventually.of_forall fun z ↦ hRight_all ω' z s)
      (hp_diff ω' (actualFromDisp (waveForwardDisp ε ω') y s) s)
      (hu_diff ω' (actualFromDisp (waveForwardDisp ε ω') y s) s)
      (hMat_all ω' y s)
      (fun i ↦ Eventually.of_forall fun q ↦ huPull_all ω' q.1 q.2 i)).mp heul
  have hGLM_mom : GLMMomentumEqs waveEnsembleMeasure (waveMeanVelocity ε) (waveForwardDisp ε)
      (waveModifiedPressure ε) xbar t := by
    refine glmMomentumEqs_of_repairedSemiLagrangian
      (Eventually.of_forall fun ω' ↦ (hSemi ω' xbar t).1)
      (ensembleAvgVec_waveForwardDisp ε)
      (fun k ↦ Eventually.of_forall fun _ ↦ waveEnsemble_integrable _)
      (fun k ↦ Eventually.of_forall fun q ↦ waveEnsemble_materialDeriv_comm
        ((hxi_smooth true k q.1 q.2).differentiableAt (by norm_num))
        ((hxi_smooth false k q.1 q.2).differentiableAt (by norm_num)))
      (fun i ↦ waveEnsemble_integrable _)
      (fun i ↦ waveEnsemble_materialDeriv_comm (hDxi_prod true i xbar t) (hDxi_prod false i xbar t))
      (fun k i ↦ waveEnsemble_integrable _)
      (fun k i ↦ waveEnsemble_partialX_comm
        (differentiableAt_space_of_prod (φ := fun y s ↦ waveForwardDisp ε true y s k)
          ((hxi_smooth true k xbar t).differentiableAt (by norm_num)))
        (differentiableAt_space_of_prod (φ := fun y s ↦ waveForwardDisp ε false y s k)
          ((hxi_smooth false k xbar t).differentiableAt (by norm_num))) i)
      (fun k ↦ Eventually.of_forall fun _ ↦ waveEnsemble_integrable _)
      (fun i ↦ waveEnsemble_integrable _)
      (fun i ↦ waveEnsemble_materialDeriv_comm (hPi_diff true i) (hPi_diff false i))
      (fun i ↦ waveEnsemble_integrable _)
      (fun i ↦ waveEnsemble_partialX_comm
        (DifferentiableAt.fun_sum fun k _ ↦
          (differentiableAt_space_of_prod (φ := fun q1 q2 ↦ waveMeanVelocity ε q1 q2 k)
            ((huBar_smooth k xbar t).differentiableAt (by norm_num))).mul
            (differentiableAt_space_of_prod
              (φ := fun q1 q2 ↦
                materialDeriv (waveMeanVelocity ε) (fun z r ↦ waveForwardDisp ε true z r k) q1 q2)
              (hDxi_prod true k xbar t)))
        (DifferentiableAt.fun_sum fun k _ ↦
          (differentiableAt_space_of_prod (φ := fun q1 q2 ↦ waveMeanVelocity ε q1 q2 k)
            ((huBar_smooth k xbar t).differentiableAt (by norm_num))).mul
            (differentiableAt_space_of_prod
              (φ := fun q1 q2 ↦
                materialDeriv (waveMeanVelocity ε) (fun z r ↦ waveForwardDisp ε false z r k) q1 q2)
              (hDxi_prod false k xbar t))) i)
  have hGLM_cont : GLMContinuityEqs waveEnsembleMeasure (waveMeanVelocity ε) (waveForwardDisp ε)
      (waveBackwardDisp ε) xbar t := by
    refine glmContinuityEqs_of_semiLagrangian
      (Eventually.of_forall fun ω' ↦ (hSemi ω' xbar t).2)
      (ensembleAvgVec_waveForwardDisp ε)
      (fun i ↦ waveEnsemble_integrable _)
      (fun i ↦ waveEnsemble_materialDeriv_comm
        (differentiableAt_partialX_prod ((hxi_smooth3 true i xbar t).of_le (by norm_num)) i)
        (differentiableAt_partialX_prod ((hxi_smooth3 false i xbar t).of_le (by norm_num)) i))
      (fun i y s ↦ waveEnsemble_partialX_comm
        (differentiableAt_space_of_prod (φ := fun z r ↦ waveForwardDisp ε true z r i)
          ((hxi_smooth true i y s).differentiableAt (by norm_num)))
        (differentiableAt_space_of_prod (φ := fun z r ↦ waveForwardDisp ε false z r i)
          ((hxi_smooth false i y s).differentiableAt (by norm_num))) i)
      (waveEnsemble_integrable _)
  have hGLM_cont_inv : GLMContinuityInvEqs waveEnsembleMeasure (waveMeanVelocity ε)
      (waveForwardDisp ε) xbar t :=
    (glmContinuityEqs_iff_inv
      (Eventually.of_forall fun ω' ↦ differentiableAt_coord3 fun j ↦
        differentiableAt_space_of_prod (φ := fun q1 q2 ↦ waveForwardDisp ε ω' q1 q2 j)
          ((hxi_smooth ω' j xbar t).differentiableAt (by norm_num)))
      (Eventually.of_forall fun ω' ↦ heta_diff ω' (xbar + waveForwardDisp ε ω' xbar t) t)
      (Eventually.of_forall fun ω' ↦ Eventually.of_forall fun y ↦ hLeft_all ω' y t)).mp hGLM_cont
  have hPrescribed : PrescribedWaveGLMSystem waveEnsembleMeasure (waveForwardDisp ε)
      (waveMeanVelocity ε) (waveModifiedPressure ε) xbar t := by
    rw [prescribedWaveGLMSystem_iff]
    exact ⟨ensembleAvgVec_waveForwardDisp ε xbar t, hGLM_mom, hGLM_cont_inv⟩
  refine ⟨waveActual_incompressibleEulerEqs ε ω _ t, ?_, (hSemi ω xbar t).1, (hSemi ω xbar t).2,
    hGLM_mom, hGLM_cont, hGLM_cont_inv, hPrescribed⟩
  · have hleft_x : ∀ y, refFromDisp (waveBackwardDisp ε ω)
        (actualFromDisp (waveForwardDisp ε ω) y t) t = y := fun y ↦ hLeft_all ω y t
    have hpPull_diff : DifferentiableAt ℝ
        (fun y ↦ xiPullback (waveForwardDisp ε ω) (waveActualPressure ε ω) y t) xbar := by
      have hfn : (fun y ↦ xiPullback (waveForwardDisp ε ω) (waveActualPressure ε ω) y t) =
          (fun y ↦ waveActualPressure ε ω y t) ∘
            fun y ↦ actualFromDisp (waveForwardDisp ε ω) y t := by
        funext y
        simp only [xiPullback_apply, actualFromDisp_apply, Function.comp_apply]
      rw [hfn]
      exact (hp_diff ω (actualFromDisp (waveForwardDisp ε ω) xbar t) t).comp xbar
        (differentiableAt_actualFromDisp (differentiableAt_coord3 fun j ↦
          differentiableAt_space_of_prod (φ := fun q1 q2 ↦ waveForwardDisp ε ω q1 q2 j)
            ((hxi_smooth ω j xbar t).differentiableAt (by norm_num))))
    have h0 := (repairedSemiLagrangianMomentum_iff_pseudoLagrangianMomentum
      (fun i ↦ hxi_smooth ω i xbar t) (fun i ↦ huBar_smooth i xbar t) hpPull_diff
      (fun i ↦ Eventually.of_forall fun q ↦ huPull_all ω q.1 q.2 i)).mpr (hSemi ω xbar t).1
    have h1 := (semiLagrangianContinuity_iff_pseudoLagrangianContinuity
      (fun i ↦ hxi_smooth ω i xbar t)
      (fun i ↦ differentiableAt_space_of_prod (φ := fun q1 q2 ↦ waveMeanVelocity ε q1 q2 i)
        ((huBar_smooth i xbar t).differentiableAt (by norm_num)))
      (heta_diff ω (xbar + waveForwardDisp ε ω xbar t) t)
      (Eventually.of_forall hleft_x)
      (fun i ↦ Eventually.of_forall fun y ↦ huPull_all ω y t i)).mpr (hSemi ω xbar t).2
    rw [pseudoLagrangianEulerEqs_iff]
    exact ⟨h0, h1⟩

end Papers.arxiv_2601_13237
