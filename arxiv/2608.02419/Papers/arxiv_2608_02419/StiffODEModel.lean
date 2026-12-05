module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02419.AdaptiveStrategies

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Stiff ODE Model with Time-Dependent Spectra

Formalization of Section 6.1 of `GPI_Scheme.tex`:
- Vector field `stiffODEField`, exact `2 × 2` Jacobian `stiffJacobian`, and `HasFDerivAt` proof.
- Exact Jacobian eigenvalues `stiffEigSlow`, `stiffEigFast`, characteristic equations, asymptotic
  limits `tendsto_stiffEigSlow`, `tendsto_stiffEigFast_add`, `tendsto_stiffEigFast_div`, and
  finite-`f` non-exactness counterexample `stiff_asymptotic_eig_ne_exact_at_init`.
- Reduced slow-manifold ODE `stiffReducedField` and `[0, 1]^2` invariant box
  `stiffODE_invariant_box`.
- Effective burst-length decrease threshold `exp 1 / ΔT` (`hasDerivAt_relaxBurstDiv`,
  `strictAntiOn_relaxBurstDiv`, `stiffBurstThreshold_bounds`) and adaptive micro-step Euler
  stability for `f(t) = 10 ^ t`.

## Main declarations

  - `stiffODEField`, `stiffJacobian`, `stiffJacobianCLM`, `hasFDerivAt_stiffODEField`: nonlinear
    stiff vector field and Fréchet derivative.
  - `stiffEigSlow`, `stiffEigFast`, `stiffEigSlow_mul_stiffEigFast`, `tendsto_stiffEigSlow`,
    `tendsto_stiffEigFast_add`, `tendsto_stiffEigFast_div`,
    `stiff_asymptotic_eig_ne_exact_at_init`: exact spectrum, asymptotic behavior, and finite-`f`
    counterexample.
  - `stiffReducedField`, `stiffODEField_slowManifold`, `stiffODE_invariant_box`,
    `hasDerivAt_relaxBurstDiv`, `strictAntiOn_relaxBurstDiv`, `stiffBurstThreshold_bounds`,
    `stiffBurstThreshold_printed_lt`, `stiffExp10_adaptiveMicroSteps_euler_stable`: slow-manifold
    reduction, `[0, 1]^2` box invariance, and `f(t) = 10 ^ t` burst/micro-step bounds.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:NonLinear_Stiff_ODE_Increase_Stiffness}` and
    `\label{eqn:Nonlinear_Effective_ODE_Increase_Stiffness}`.

## Formalization Notes

- In `\label{subsec:Non_Linear_Stiff_variable_Stiffness}`, the text writes
  `λ_slow = -(u₂ + 2α u₁ + u₁ sin(2 u₁))` with an equality sign;
  `stiff_asymptotic_eig_ne_exact_at_init` shows at `(u₁, u₂) = (1, 0)`, `α = 1/5` that
  `det(λ₀ I - J) = (2/5 + sin 2) sin 2 > 0` for all finite `f : ℝ`, so `λ₀` is the `f → +∞`
  asymptotic limit rather than an exact finite-`f` eigenvalue.
- In `\label{subsubsec:Non_Linear_Increasing_Stiffness}`, the text writes
  `exp(1) / ΔT ≈ 54.35` for `ΔT = 5e-2 = 1 / 20`, whereas exact evaluation satisfies
  `exp(1) / (1 / 20) ∈ (54.365, 54.366)` (`stiffBurstThreshold_bounds`,
  `stiffBurstThreshold_printed_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2608_02419

open Filter Set
open scoped Matrix Topology

section StiffNonlinearODE

/-- Vector field `(-u₁ u₂ - α u₁², f(t)(-u₂ + sin² u₁))` of the nonlinear stiff ODE system. -/
noncomputable def stiffODEField (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (-u.1 * u.2 - α * u.1 ^ 2, f t * (-u.2 + Real.sin u.1 ^ 2))

lemma stiffODEField_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (u : ℝ × ℝ) :
    stiffODEField α f t u = (-u.1 * u.2 - α * u.1 ^ 2, f t * (-u.2 + Real.sin u.1 ^ 2)) := rfl

@[simp, grind =] lemma stiffODEField_apply (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (u : ℝ × ℝ) :
    stiffODEField α f t u = (-u.1 * u.2 - α * u.1 ^ 2, f t * (-u.2 + Real.sin u.1 ^ 2)) := rfl

/-- Exact `2 × 2` Jacobian matrix of `stiffODEField` at `(u₁, u₂)` with stiffness `f`. -/
noncomputable def stiffJacobian (α f u₁ u₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-u₂ - 2 * α * u₁, -u₁], ![f * Real.sin (2 * u₁), -f]]

lemma stiffJacobian_def (α f u₁ u₂ : ℝ) :
    stiffJacobian α f u₁ u₂ =
      Matrix.of ![![-u₂ - 2 * α * u₁, -u₁], ![f * Real.sin (2 * u₁), -f]] := rfl

@[simp, grind =] lemma stiffJacobian_apply (α f u₁ u₂ : ℝ) (i j : Fin 2) :
    stiffJacobian α f u₁ u₂ i j =
      ![![-u₂ - 2 * α * u₁, -u₁], ![f * Real.sin (2 * u₁), -f]] i j := rfl

/-- Continuous linear map on `ℝ × ℝ` induced by `stiffJacobian α c u₁ u₂`. -/
noncomputable def stiffJacobianCLM (α c u₁ u₂ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦
        let v := (stiffJacobian α c u₁ u₂).mulVec ![h.1, h.2]
        (v 0, v 1)
      map_add' := fun h₁ h₂ ↦ by
        ext <;> simp [Matrix.mulVec] <;> ring
      map_smul' := fun r h ↦ by
        ext <;> simp [Matrix.mulVec] <;> ring }

lemma stiffJacobianCLM_apply (α c u₁ u₂ : ℝ) (h : ℝ × ℝ) :
    stiffJacobianCLM α c u₁ u₂ h =
      ((stiffJacobian α c u₁ u₂).mulVec ![h.1, h.2] 0,
       (stiffJacobian α c u₁ u₂).mulVec ![h.1, h.2] 1) := rfl

/-- Fréchet differentiability of `stiffODEField α f t` matching `stiffJacobian`. -/
theorem hasFDerivAt_stiffODEField (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (stiffODEField α f t) (stiffJacobianCLM α (f t) u.1 u.2) u := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hf1 : HasFDerivAt (fun x : ℝ × ℝ ↦ -x.1 * x.2 - α * x.1 ^ 2)
      ((-u.2 - 2 * α * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-u.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    refine ((h1.neg.mul h2).sub ((h1.pow 2).const_mul α)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h; simp; ring
  have hsin : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.sin x.1)
      (Real.cos u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (Real.hasDerivAt_sin u.1).comp_hasFDerivAt u h1
  have hf2 : HasFDerivAt (fun x : ℝ × ℝ ↦ f t * (-x.2 + Real.sin x.1 ^ 2))
      ((f t * Real.sin (2 * u.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-f t) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    refine ((h2.neg.add (hsin.pow 2)).const_mul (f t)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h
    simp [Real.sin_two_mul]; ring
  refine (hf1.prodMk hf2).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro h
  ext <;> simp [stiffJacobianCLM_apply, Matrix.mulVec]

/-- Exact trace of `stiffJacobian α f u₁ u₂`. -/
@[simp, grind =] theorem trace_stiffJacobian (α f u₁ u₂ : ℝ) :
    Matrix.trace (stiffJacobian α f u₁ u₂) = -f - (u₂ + 2 * α * u₁) := by
  simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- Exact determinant of `stiffJacobian α f u₁ u₂`. -/
@[simp, grind =] theorem det_stiffJacobian (α f u₁ u₂ : ℝ) :
    Matrix.det (stiffJacobian α f u₁ u₂) =
      f * (u₂ + 2 * α * u₁ + u₁ * Real.sin (2 * u₁)) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Characteristic discriminant `tr^2 - 4 det` of `stiffJacobian α f u₁ u₂`. -/
noncomputable def stiffDiscriminant (α f u₁ u₂ : ℝ) : ℝ :=
  (Matrix.trace (stiffJacobian α f u₁ u₂)) ^ 2 - 4 * Matrix.det (stiffJacobian α f u₁ u₂)

lemma stiffDiscriminant_def (α f u₁ u₂ : ℝ) :
    stiffDiscriminant α f u₁ u₂ =
      (Matrix.trace (stiffJacobian α f u₁ u₂)) ^ 2 - 4 * Matrix.det (stiffJacobian α f u₁ u₂) :=
  rfl

/-- Expanded algebraic form of `stiffDiscriminant`. -/
theorem stiffDiscriminant_eq (α f u₁ u₂ : ℝ) :
    stiffDiscriminant α f u₁ u₂ =
      (f - (u₂ + 2 * α * u₁)) ^ 2 - 4 * f * (u₁ * Real.sin (2 * u₁)) := by
  rw [stiffDiscriminant_def, trace_stiffJacobian, det_stiffJacobian]; ring

/-- Exact slow eigenvalue branch `(tr + √Δ) / 2` of `stiffJacobian`. -/
noncomputable def stiffEigSlow (α f u₁ u₂ : ℝ) : ℝ :=
  (Matrix.trace (stiffJacobian α f u₁ u₂) + Real.sqrt (stiffDiscriminant α f u₁ u₂)) / 2

/-- Exact fast eigenvalue branch `(tr - √Δ) / 2` of `stiffJacobian`. -/
noncomputable def stiffEigFast (α f u₁ u₂ : ℝ) : ℝ :=
  (Matrix.trace (stiffJacobian α f u₁ u₂) - Real.sqrt (stiffDiscriminant α f u₁ u₂)) / 2

lemma stiffEigSlow_def (α f u₁ u₂ : ℝ) :
    stiffEigSlow α f u₁ u₂ =
      (Matrix.trace (stiffJacobian α f u₁ u₂) + Real.sqrt (stiffDiscriminant α f u₁ u₂)) / 2 :=
  rfl

lemma stiffEigFast_def (α f u₁ u₂ : ℝ) :
    stiffEigFast α f u₁ u₂ =
      (Matrix.trace (stiffJacobian α f u₁ u₂) - Real.sqrt (stiffDiscriminant α f u₁ u₂)) / 2 :=
  rfl

/-- Sum of the fast and slow eigenvalues equals the Jacobian trace for all parameters. -/
theorem stiffEigSlow_add_stiffEigFast (α f u₁ u₂ : ℝ) :
    stiffEigSlow α f u₁ u₂ + stiffEigFast α f u₁ u₂ = Matrix.trace (stiffJacobian α f u₁ u₂) := by
  rw [stiffEigSlow_def, stiffEigFast_def]; ring

/-- Product of the fast and slow eigenvalues equals the Jacobian determinant when `Δ ≥ 0`. -/
theorem stiffEigSlow_mul_stiffEigFast {α f u₁ u₂ : ℝ}
    (hΔ : 0 ≤ stiffDiscriminant α f u₁ u₂) :
    stiffEigSlow α f u₁ u₂ * stiffEigFast α f u₁ u₂ =
      Matrix.det (stiffJacobian α f u₁ u₂) := by
  have hsq : Real.sqrt (stiffDiscriminant α f u₁ u₂) ^ 2 = stiffDiscriminant α f u₁ u₂ :=
    Real.sq_sqrt hΔ
  rw [stiffEigSlow_def, stiffEigFast_def]
  linear_combination -(hsq + stiffDiscriminant_def α f u₁ u₂) / 4

private lemma stiff_char_eq_det (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) =
      lam ^ 2 - Matrix.trace A * lam + Matrix.det A := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- When `0 ≤ stiffDiscriminant α f u₁ u₂`, `stiffEigSlow` satisfies the characteristic equation. -/
theorem stiffEigSlow_charPoly {α f u₁ u₂ : ℝ} (hΔ : 0 ≤ stiffDiscriminant α f u₁ u₂) :
    stiffEigSlow α f u₁ u₂ ^ 2 -
        Matrix.trace (stiffJacobian α f u₁ u₂) * stiffEigSlow α f u₁ u₂ +
        Matrix.det (stiffJacobian α f u₁ u₂) = 0 ∧
      Matrix.det (stiffEigSlow α f u₁ u₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        stiffJacobian α f u₁ u₂) = 0 := by
  have hsq : Real.sqrt (stiffDiscriminant α f u₁ u₂) ^ 2 = stiffDiscriminant α f u₁ u₂ :=
    Real.sq_sqrt hΔ
  have h0 : stiffEigSlow α f u₁ u₂ ^ 2 -
      Matrix.trace (stiffJacobian α f u₁ u₂) * stiffEigSlow α f u₁ u₂ +
      Matrix.det (stiffJacobian α f u₁ u₂) = 0 := by
    rw [stiffEigSlow_def]
    linear_combination (hsq + stiffDiscriminant_def α f u₁ u₂) / 4
  exact ⟨h0, by rw [stiff_char_eq_det, h0]⟩

/-- When `0 ≤ stiffDiscriminant α f u₁ u₂`, `stiffEigFast` satisfies the characteristic equation. -/
theorem stiffEigFast_charPoly {α f u₁ u₂ : ℝ} (hΔ : 0 ≤ stiffDiscriminant α f u₁ u₂) :
    stiffEigFast α f u₁ u₂ ^ 2 -
        Matrix.trace (stiffJacobian α f u₁ u₂) * stiffEigFast α f u₁ u₂ +
        Matrix.det (stiffJacobian α f u₁ u₂) = 0 ∧
      Matrix.det (stiffEigFast α f u₁ u₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        stiffJacobian α f u₁ u₂) = 0 := by
  have hsq : Real.sqrt (stiffDiscriminant α f u₁ u₂) ^ 2 = stiffDiscriminant α f u₁ u₂ :=
    Real.sq_sqrt hΔ
  have h0 : stiffEigFast α f u₁ u₂ ^ 2 -
      Matrix.trace (stiffJacobian α f u₁ u₂) * stiffEigFast α f u₁ u₂ +
      Matrix.det (stiffJacobian α f u₁ u₂) = 0 := by
    rw [stiffEigFast_def]
    linear_combination (hsq + stiffDiscriminant_def α f u₁ u₂) / 4
  exact ⟨h0, by rw [stiff_char_eq_det, h0]⟩

/-- For sufficiently large stiffness `f`, the Jacobian discriminant is strictly positive. -/
theorem stiffDiscriminant_pos_of_le {α f u₁ u₂ : ℝ}
    (hf : 2 * |u₂ + 2 * α * u₁| + 4 * |u₁| + 1 ≤ f) :
    f ≤ stiffDiscriminant α f u₁ u₂ := by
  set s := u₂ + 2 * α * u₁
  set k := u₁ * Real.sin (2 * u₁)
  have hk : |k| ≤ |u₁| := by
    simpa [k, abs_mul] using mul_le_of_le_one_right (abs_nonneg u₁) (Real.abs_sin_le_one _)
  have hlin : 2 * (s + 2 * k) ≤ 2 * |s| + 4 * |u₁| := by
    have hs : s ≤ |s| := le_abs_self s
    have hk' : k ≤ |k| := le_abs_self k
    linarith
  have hf0 : 0 ≤ f := by linarith [abs_nonneg s, abs_nonneg u₁]
  have hgap : 1 ≤ f - 2 * (s + 2 * k) := by linarith
  rw [stiffDiscriminant_eq]
  nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_left hgap hf0]

/-- Asymptotic limit of the slow eigenvalue as `f → +∞`:
`stiffEigSlow α f u₁ u₂ → -(u₂ + 2α u₁ + u₁ sin(2u₁))`. -/
theorem tendsto_stiffEigSlow (α u₁ u₂ : ℝ) :
    Tendsto (fun f ↦ stiffEigSlow α f u₁ u₂) atTop
      (𝓝 (-(u₂ + 2 * α * u₁ + u₁ * Real.sin (2 * u₁)))) := by
  set s := u₂ + 2 * α * u₁
  set k := u₁ * Real.sin (2 * u₁)
  let M : ℝ := 2 * |s| + 4 * |u₁| + 1
  have hrat : ∀ f : ℝ, M ≤ f →
      stiffEigSlow α f u₁ u₂ =
        -s - 2 * k / (Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) + (1 - s / f)) := by
    intro f hf
    have hf0 : 0 < f := by linarith [abs_nonneg s, abs_nonneg u₁]
    have hΔ : 0 < stiffDiscriminant α f u₁ u₂ :=
      lt_of_lt_of_le hf0 (stiffDiscriminant_pos_of_le hf)
    have hfs : 0 < f - s := by linarith [le_abs_self s, abs_nonneg s, abs_nonneg u₁]
    have hsqrt_eq : Real.sqrt (stiffDiscriminant α f u₁ u₂) / f =
        Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) := by
      calc
        Real.sqrt (stiffDiscriminant α f u₁ u₂) / f
          = Real.sqrt (stiffDiscriminant α f u₁ u₂) / Real.sqrt (f ^ 2) := by
            rw [Real.sqrt_sq hf0.le]
        _ = Real.sqrt (stiffDiscriminant α f u₁ u₂ / f ^ 2) := (Real.sqrt_div hΔ.le _).symm
        _ = Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) := by
            rw [stiffDiscriminant_eq]; congr 1; field_simp [hf0.ne']; ring
    have hden_pos : 0 < Real.sqrt (stiffDiscriminant α f u₁ u₂) + (f - s) := by
      linarith [Real.sqrt_nonneg (stiffDiscriminant α f u₁ u₂)]
    have hden_div : (Real.sqrt (stiffDiscriminant α f u₁ u₂) + (f - s)) / f =
        Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) + (1 - s / f) := by
      rw [add_div, hsqrt_eq, sub_div, div_self hf0.ne']
    have hsq : Real.sqrt (stiffDiscriminant α f u₁ u₂) ^ 2 = (f - s) ^ 2 - 4 * f * k := by
      rw [Real.sq_sqrt hΔ.le, stiffDiscriminant_eq]
    have halg : stiffEigSlow α f u₁ u₂ + s =
        -2 * f * k / (Real.sqrt (stiffDiscriminant α f u₁ u₂) + (f - s)) := by
      rw [stiffEigSlow_def, trace_stiffJacobian, eq_div_iff hden_pos.ne']
      calc
        (((-f - s + Real.sqrt (stiffDiscriminant α f u₁ u₂)) / 2 + s) *
            (Real.sqrt (stiffDiscriminant α f u₁ u₂) + (f - s)))
          = (Real.sqrt (stiffDiscriminant α f u₁ u₂) ^ 2 - (f - s) ^ 2) / 2 := by ring
        _ = -2 * f * k := by rw [hsq]; ring
    have hscale : -2 * f * k / (Real.sqrt (stiffDiscriminant α f u₁ u₂) + (f - s)) =
        -2 * k / (Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) + (1 - s / f)) := by
      rw [← hden_div]
      field_simp [hf0.ne', hden_pos.ne']
    calc
      stiffEigSlow α f u₁ u₂ = (stiffEigSlow α f u₁ u₂ + s) - s := by ring
      _ = -s - 2 * k / (Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) + (1 - s / f)) := by
        rw [halg.trans hscale]; ring
  have hid : Tendsto (id : ℝ → ℝ) atTop atTop := tendsto_id
  have h1 : Tendsto (fun f : ℝ ↦ 1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) atTop (𝓝 1) := by
    have ht1 : Tendsto (fun f : ℝ ↦ 2 * (s + 2 * k) / f) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hid
    have ht2 : Tendsto (fun f : ℝ ↦ s ^ 2 / f ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht1).add ht2
  have h2 : Tendsto (fun f : ℝ ↦ Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2))
      atTop (𝓝 1) := by
    simpa using h1.sqrt
  have h3 : Tendsto (fun f : ℝ ↦ 1 - s / f) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hid)
  have hden : Tendsto
      (fun f : ℝ ↦ Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) + (1 - s / f))
      atTop (𝓝 2) := by
    simpa [one_add_one_eq_two] using h2.add h3
  have hlim : Tendsto
      (fun f : ℝ ↦ -s - 2 * k /
        (Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) + (1 - s / f)))
      atTop (𝓝 (-s - 2 * k / 2)) :=
    (tendsto_const_nhds (x := -s)).sub (tendsto_const_nhds.div hden (by norm_num))
  have hlim' : Tendsto
      (fun f : ℝ ↦ -s - 2 * k /
        (Real.sqrt (1 - 2 * (s + 2 * k) / f + s ^ 2 / f ^ 2) + (1 - s / f)))
      atTop (𝓝 (-(s + k))) := by
    convert hlim using 2; ring
  exact hlim'.congr' (eventually_ge_atTop M |>.mono fun f hf ↦ (hrat f hf).symm)

/-- Asymptotic limit of the fast-eigenvalue offset:
`stiffEigFast α f u₁ u₂ + f → u₁ * sin (2 * u₁)` as `f → +∞`. -/
theorem tendsto_stiffEigFast_add (α u₁ u₂ : ℝ) :
    Tendsto (fun f ↦ stiffEigFast α f u₁ u₂ + f) atTop (𝓝 (u₁ * Real.sin (2 * u₁))) := by
  have heq : (fun f ↦ stiffEigFast α f u₁ u₂ + f) =
      fun f ↦ -(u₂ + 2 * α * u₁) - stiffEigSlow α f u₁ u₂ := by
    funext f
    have hsum := stiffEigSlow_add_stiffEigFast α f u₁ u₂
    rw [trace_stiffJacobian] at hsum
    linarith
  rw [heq]
  have h := (tendsto_const_nhds (x := -(u₂ + 2 * α * u₁))).sub (tendsto_stiffEigSlow α u₁ u₂)
  convert h using 2
  ring

/-- Asymptotic ratio of the fast eigenvalue: `stiffEigFast α f u₁ u₂ / f → -1` as `f → +∞`. -/
theorem tendsto_stiffEigFast_div (α u₁ u₂ : ℝ) :
    Tendsto (fun f ↦ stiffEigFast α f u₁ u₂ / f) atTop (𝓝 (-1)) := by
  have heq : ∀ᶠ f in atTop, stiffEigFast α f u₁ u₂ / f =
      -1 + (stiffEigFast α f u₁ u₂ + f) / f := by
    refine (eventually_gt_atTop 0).mono fun f hf ↦ ?_
    field_simp [hf.ne']
    ring
  have hdiv : Tendsto (fun f ↦ (stiffEigFast α f u₁ u₂ + f) / f) atTop (𝓝 0) := by
    simpa using (tendsto_stiffEigFast_add α u₁ u₂).div_atTop tendsto_id
  have hlim : Tendsto (fun f ↦ -1 + (stiffEigFast α f u₁ u₂ + f) / f) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add hdiv
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-- Exact characteristic determinant at the asymptotic slow eigenvalue
`lam₀ = -(u₂ + 2α u₁ + u₁ sin(2u₁))`, showing independence of `f`. -/
theorem det_stiffJacobian_asymptotic_eig (α f u₁ u₂ : ℝ) :
    let lam₀ := -(u₂ + 2 * α * u₁ + u₁ * Real.sin (2 * u₁))
    Matrix.det (lam₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - stiffJacobian α f u₁ u₂) =
      (u₂ + 2 * α * u₁ + u₁ * Real.sin (2 * u₁)) * (u₁ * Real.sin (2 * u₁)) := by
  dsimp only
  rw [stiff_char_eq_det, trace_stiffJacobian, det_stiffJacobian]
  ring

/-- Counterexample showing `lam₀ = -(u₂ + 2α u₁ + u₁ sin(2u₁))` is not an exact eigenvalue for
finite stiffness `f`: at `(u₁, u₂) = (1, 0)`, `α = 1/5`, `det(lam₀ I - J) = (2/5 + sin 2) sin 2 > 0`
for every `f : ℝ`. -/
theorem stiff_asymptotic_eig_ne_exact_at_init (f : ℝ) :
    let lam₀ := -(2 / 5 + Real.sin 2)
    Matrix.det (lam₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - stiffJacobian (1 / 5) f 1 0) =
        (2 / 5 + Real.sin 2) * Real.sin 2 ∧
      0 < (2 / 5 + Real.sin 2) * Real.sin 2 := by
  have hdet := det_stiffJacobian_asymptotic_eig (1 / 5) f 1 0
  have h2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hsin : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) h2
  refine ⟨?_, mul_pos (by linarith) hsin⟩
  calc
    Matrix.det ((-(2 / 5 + Real.sin 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        stiffJacobian (1 / 5) f 1 0)
      = Matrix.det ((-(0 + 2 * (1 / 5 : ℝ) * 1 + 1 * Real.sin (2 * 1))) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) - stiffJacobian (1 / 5) f 1 0) := by
          norm_num
    _ = (0 + 2 * (1 / 5 : ℝ) * 1 + 1 * Real.sin (2 * 1)) * (1 * Real.sin (2 * 1)) := hdet
    _ = (2 / 5 + Real.sin 2) * Real.sin 2 := by norm_num

/-- Reduced slow vector field `-U sin^2(U) - α U^2` on the slow manifold `u₂ = sin^2(u₁)`. -/
noncomputable def stiffReducedField (α U : ℝ) : ℝ := -U * Real.sin U ^ 2 - α * U ^ 2

lemma stiffReducedField_def (α U : ℝ) :
    stiffReducedField α U = -U * Real.sin U ^ 2 - α * U ^ 2 := rfl

@[simp, grind =] lemma stiffReducedField_apply (α U : ℝ) :
    stiffReducedField α U = -U * Real.sin U ^ 2 - α * U ^ 2 := rfl

/-- Along the slow manifold `u₂ = sin^2(u₁)`, `du₂/dt = 0` and `du₁/dt` equals
`stiffReducedField α u₁`. -/
theorem stiffODEField_slowManifold (α : ℝ) (f : ℝ → ℝ) (t u₁ : ℝ) :
    stiffODEField α f t (u₁, Real.sin u₁ ^ 2) = (stiffReducedField α u₁, 0) := by
  simp [stiffODEField_apply, stiffReducedField_apply]

/-- Derivative of the reduced vector field matches the asymptotic slow eigenvalue on
`u₂ = sin^2(u₁)`. -/
theorem hasDerivAt_stiffReducedField (α u₁ : ℝ) :
    HasDerivAt (stiffReducedField α)
      (-(Real.sin u₁ ^ 2 + 2 * α * u₁ + u₁ * Real.sin (2 * u₁))) u₁ := by
  have hsin : HasDerivAt (fun x ↦ Real.sin x ^ 2) (Real.sin (2 * u₁)) u₁ := by
    refine ((Real.hasDerivAt_sin u₁).pow 2).congr_deriv ?_
    rw [Real.sin_two_mul]
    ring
  have hd := ((hasDerivAt_id u₁).neg.mul hsin).sub ((hasDerivAt_pow 2 u₁).const_mul α)
  refine hd.congr_deriv ?_
  dsimp only [Pi.neg_apply, id_eq]
  ring

private lemma hasDerivAt_fst {u : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun τ ↦ (u τ).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu

private lemma hasDerivAt_snd {u : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun τ ↦ (u τ).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu

private lemma intervalIntegral_hasDerivAt_of_continuousOn {g : ℝ → ℝ} {t₀ T t : ℝ}
    (hg : ContinuousOn g (Set.Icc t₀ T)) (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun τ ↦ ∫ s in t₀..τ, g s) (g t) t := by
  have hint : IntervalIntegrable g MeasureTheory.volume t₀ t :=
    (hg.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hsm : StronglyMeasurableAtFilter g (𝓝 t) MeasureTheory.volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Set.Ioo_subset_Icc_self) t ht
  exact intervalIntegral.integral_hasDerivAt_right
    hint hsm (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma continuousOn_intervalIntegral_of_continuousOn {g : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) (hg : ContinuousOn g (Set.Icc t₀ T)) :
    ContinuousOn (fun τ ↦ ∫ s in t₀..τ, g s) (Set.Icc t₀ T) := by
  have hint : MeasureTheory.IntegrableOn g (Set.uIcc t₀ T) := by
    rw [Set.uIcc_of_le ht₀T]; exact hg.integrableOn_Icc
  simpa [Set.uIcc_of_le ht₀T] using intervalIntegral.continuousOn_primitive_interval hint

private lemma monotoneOn_Icc_of_exists_hasDerivAt_nonneg {w : ℝ → ℝ} {t₀ T : ℝ}
    (hw_cont : ContinuousOn w (Set.Icc t₀ T))
    (hw_deriv : ∀ τ ∈ Set.Ioo t₀ T, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt w d τ) :
    MonotoneOn w (Set.Icc t₀ T) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) hw_cont
    (fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      rcases hw_deriv τ hτ with ⟨_, _, hd⟩
      exact hd.differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      rcases hw_deriv τ hτ with ⟨d, hd0, hd⟩
      rwa [hd.deriv])

private lemma eq_left_on_Icc_of_hasDerivAt_zero {w : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) (hw_cont : ContinuousOn w (Set.Icc t₀ T))
    (hw_deriv : ∀ τ ∈ Set.Ioo t₀ T, HasDerivAt w 0 τ)
    {s : ℝ} (hs : s ∈ Set.Icc t₀ T) : w s = w t₀ := by
  have hmono : MonotoneOn w (Set.Icc t₀ T) :=
    monotoneOn_Icc_of_exists_hasDerivAt_nonneg hw_cont (fun τ hτ ↦ ⟨0, le_rfl, hw_deriv τ hτ⟩)
  have hanti : AntitoneOn w (Set.Icc t₀ T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ T) hw_cont
      (fun τ hτ ↦ by
        rw [interior_Icc] at hτ; exact (hw_deriv τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by rw [interior_Icc] at hτ; rw [(hw_deriv τ hτ).deriv])
  exact le_antisymm (hanti (Set.left_mem_Icc.mpr ht₀T) hs hs.1)
    (hmono (Set.left_mem_Icc.mpr ht₀T) hs hs.1)

/-- `[0, 1]^2` invariant box for solutions of the stiff nonlinear ODE on `[t₀, T]` with `0 ≤ α`,
`f ≥ 0`, and `(u₁(t₀), u₂(t₀)) ∈ [0, 1]^2`. -/
theorem stiffODE_invariant_box {α t₀ T : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ × ℝ}
    (ht₀T : t₀ ≤ T) (hα : 0 ≤ α) (hf_cont : ContinuousOn f (Set.Icc t₀ T))
    (hf_nonneg : ∀ t ∈ Set.Icc t₀ T, 0 ≤ f t)
    (hu_cont : ContinuousOn u (Set.Icc t₀ T))
    (hu_ode : ∀ t ∈ Set.Ioo t₀ T, HasDerivAt u (stiffODEField α f t (u t)) t)
    (hu₁₀ : (u t₀).1 ∈ Set.Icc (0 : ℝ) 1) (hu₂₀ : (u t₀).2 ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    (u t).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (u t).2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le ht₀T with rfl | _
  · obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
    exact ⟨hu₁₀, hu₂₀⟩
  have hu₁_cont : ContinuousOn (fun s ↦ (u s).1) (Set.Icc t₀ T) :=
    continuous_fst.comp_continuousOn hu_cont
  have hu₂_cont : ContinuousOn (fun s ↦ (u s).2) (Set.Icc t₀ T) :=
    continuous_snd.comp_continuousOn hu_cont
  have hI₂_cont : ContinuousOn (fun τ ↦ ∫ s in t₀..τ, f s) (Set.Icc t₀ T) :=
    continuousOn_intervalIntegral_of_continuousOn ht₀T hf_cont
  let w₂ : ℝ → ℝ := fun τ ↦ (u τ).2 * Real.exp (∫ s in t₀..τ, f s)
  let g₂ : ℝ → ℝ := fun τ ↦ (1 - (u τ).2) * Real.exp (∫ s in t₀..τ, f s)
  have hw₂_mono : MonotoneOn w₂ (Set.Icc t₀ T) := by
    refine monotoneOn_Icc_of_exists_hasDerivAt_nonneg
      (hu₂_cont.mul (Real.continuous_exp.comp_continuousOn hI₂_cont)) fun τ hτ ↦ ?_
    have hI := intervalIntegral_hasDerivAt_of_continuousOn hf_cont hτ
    refine ⟨(f τ * Real.sin ((u τ).1) ^ 2) * Real.exp (∫ s in t₀..τ, f s), ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg (hf_nonneg τ (Set.Ioo_subset_Icc_self hτ)) (sq_nonneg _))
        (Real.exp_pos _).le
    · refine ((hasDerivAt_snd (hu_ode τ hτ)).mul hI.exp).congr_deriv ?_
      simp [stiffODEField_apply]; ring
  have hg₂_mono : MonotoneOn g₂ (Set.Icc t₀ T) := by
    refine monotoneOn_Icc_of_exists_hasDerivAt_nonneg
      ((continuousOn_const.sub hu₂_cont).mul (Real.continuous_exp.comp_continuousOn hI₂_cont))
      fun τ hτ ↦ ?_
    have hI := intervalIntegral_hasDerivAt_of_continuousOn hf_cont hτ
    refine ⟨(f τ * (1 - Real.sin ((u τ).1) ^ 2)) * Real.exp (∫ s in t₀..τ, f s), ?_, ?_⟩
    · exact mul_nonneg
        (mul_nonneg (hf_nonneg τ (Set.Ioo_subset_Icc_self hτ))
          (sub_nonneg.mpr (Real.sin_sq_le_one _)))
        (Real.exp_pos _).le
    · refine (((hasDerivAt_snd (hu_ode τ hτ)).const_sub 1).mul hI.exp).congr_deriv ?_
      simp [stiffODEField_apply]; ring
  have hu₂_box : ∀ s ∈ Set.Icc t₀ T, (u s).2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    have hw_le := hw₂_mono (Set.left_mem_Icc.mpr ht₀T) hs hs.1
    have hg_le := hg₂_mono (Set.left_mem_Icc.mpr ht₀T) hs hs.1
    simp only [w₂, g₂, intervalIntegral.integral_same, Real.exp_zero, mul_one] at hw_le hg_le
    have hexp : 0 < Real.exp (∫ r in t₀..s, f r) := Real.exp_pos _
    exact ⟨nonneg_of_mul_nonneg_left (hu₂₀.1.trans hw_le) hexp,
      sub_nonneg.mp (nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hu₂₀.2).trans hg_le) hexp)⟩
  let p : ℝ → ℝ := fun s ↦ (u s).2 + α * (u s).1
  have hp_cont : ContinuousOn p (Set.Icc t₀ T) :=
    hu₂_cont.add (continuousOn_const.mul hu₁_cont)
  have hI₁_cont : ContinuousOn (fun τ ↦ ∫ s in t₀..τ, p s) (Set.Icc t₀ T) :=
    continuousOn_intervalIntegral_of_continuousOn ht₀T hp_cont
  let w₁ : ℝ → ℝ := fun τ ↦ (u τ).1 * Real.exp (∫ s in t₀..τ, p s)
  have hw₁_cont : ContinuousOn w₁ (Set.Icc t₀ T) :=
    hu₁_cont.mul (Real.continuous_exp.comp_continuousOn hI₁_cont)
  have hw₁_deriv : ∀ τ ∈ Set.Ioo t₀ T, HasDerivAt w₁ 0 τ := by
    intro τ hτ
    have hI := intervalIntegral_hasDerivAt_of_continuousOn hp_cont hτ
    refine ((hasDerivAt_fst (hu_ode τ hτ)).mul hI.exp).congr_deriv ?_
    simp only [stiffODEField_apply, p]; ring
  have hu₁_eq : ∀ s ∈ Set.Icc t₀ T, (u s).1 = (u t₀).1 * Real.exp (-∫ r in t₀..s, p r) := by
    intro s hs
    have hcs : w₁ s = (u t₀).1 := by
      simpa [w₁] using eq_left_on_Icc_of_hasDerivAt_zero ht₀T hw₁_cont hw₁_deriv hs
    calc
      (u s).1 = w₁ s * Real.exp (-∫ r in t₀..s, p r) := by
        simp [w₁, mul_assoc, ← Real.exp_add]
      _ = (u t₀).1 * Real.exp (-∫ r in t₀..s, p r) := by rw [hcs]
  have hu₁_nonneg : ∀ s ∈ Set.Icc t₀ T, 0 ≤ (u s).1 := fun s hs ↦ by
    rw [hu₁_eq s hs]
    exact mul_nonneg hu₁₀.1 (Real.exp_pos _).le
  have hp_nonneg : ∀ s ∈ Set.Icc t₀ T, 0 ≤ p s := fun s hs ↦
    add_nonneg (hu₂_box s hs).1 (mul_nonneg hα (hu₁_nonneg s hs))
  have hint_nonneg : 0 ≤ ∫ r in t₀..t, p r :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hp_nonneg s ⟨hs.1, hs.2.trans ht.2⟩
  have hexp_le : Real.exp (-∫ r in t₀..t, p r) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nonneg)
  have hu₁_le : (u t).1 ≤ 1 := by
    rw [hu₁_eq t ht]
    calc
      (u t₀).1 * Real.exp (-∫ r in t₀..t, p r) ≤ 1 * 1 :=
        mul_le_mul hu₁₀.2 hexp_le (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  exact ⟨⟨hu₁_nonneg t ht, hu₁_le⟩, hu₂_box t ht⟩

/-- Derivative of the constant-spectrum relaxation burst bound `λ ↦ log (dT * λ) / λ` for
`0 < dT` and `0 < lam`. -/
theorem hasDerivAt_relaxBurstDiv {dT lam : ℝ} (hdT : 0 < dT) (hlam : 0 < lam) :
    HasDerivAt (fun x : ℝ ↦ Real.log (dT * x) / x)
      ((1 - Real.log (dT * lam)) / lam ^ 2) lam := by
  have hmul : HasDerivAt (fun x : ℝ ↦ dT * x) dT lam := by
    simpa using (hasDerivAt_id lam).const_mul dT
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (dT * x)) (1 / lam) lam := by
    refine ((Real.hasDerivAt_log (mul_pos hdT hlam).ne').comp lam hmul).congr_deriv ?_
    field_simp [hdT.ne', hlam.ne']
  refine (hlog.div (hasDerivAt_id lam) hlam.ne').congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hlam.ne']

/-- For `0 < dT`, the relaxation burst-length bound `λ ↦ log (dT * λ) / λ` is strictly
decreasing on `[exp 1 / dT, ∞)`. -/
theorem strictAntiOn_relaxBurstDiv {dT : ℝ} (hdT : 0 < dT) :
    StrictAntiOn (fun x : ℝ ↦ Real.log (dT * x) / x) (Set.Ici (Real.exp 1 / dT)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (dT * x) / x) (Set.Ici (Real.exp 1 / dT)) := by
    have hexp_pos : 0 < Real.exp 1 / dT := div_pos (Real.exp_pos 1) hdT
    refine ContinuousOn.div
      (Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id) fun x hx ↦
        (mul_pos hdT (hexp_pos.trans_le hx)).ne')
      continuousOn_id fun x hx ↦ (hexp_pos.trans_le hx).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ici _) hcont fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hx_pos : 0 < x := (div_pos (Real.exp_pos 1) hdT).trans hx
  rw [(hasDerivAt_relaxBurstDiv hdT hx_pos).deriv]
  have hprod : Real.exp 1 < dT * x := (div_lt_iff₀' hdT).mp hx
  have hlog : 1 < Real.log (dT * x) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hprod
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hx_pos.ne')

/-- For `ΔT = 0.05 = 1 / 20`, the relaxation-decrease threshold `exp 1 / ΔT` lies in
`(54.365, 54.366)` (improving the printed value `54.35` in `GPI_Scheme.tex:2185`). -/
theorem stiffBurstThreshold_bounds :
    (54.365 : ℝ) < Real.exp 1 / (1 / 20 : ℝ) ∧ Real.exp 1 / (1 / 20 : ℝ) < 54.366 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have heq : Real.exp 1 / (1 / 20 : ℝ) = 20 * Real.exp 1 := by ring
  rw [heq]
  exact ⟨by linarith, by linarith⟩

/-- Discrepancy witness for `GPI_Scheme.tex:2185`: the printed approximation `54.35` is strictly
smaller than the exact threshold `exp 1 / (1 / 20) ≈ 54.3656`. -/
theorem stiffBurstThreshold_printed_lt : (54.35 : ℝ) < Real.exp 1 / (1 / 20 : ℝ) := by
  linarith [stiffBurstThreshold_bounds.1]

/-- For the exponentially increasing stiffness `f(t) = 10 ^ t` from `t₀ = 2` with `ΔT = 0.05`:
each adaptive micro step is Forward Euler stable (`|1 - 10^{T_j} δT_j| ≤ 1`), the micro steps are
monotone non-increasing, and the effective burst bound `log((1/20) * 10^t) / 10^t` is strictly
decreasing on `[2, ∞)`. -/
theorem stiffExp10_adaptiveMicroSteps_euler_stable (j : ℕ) :
    |1 - (10 : ℝ) ^ adaptiveMicroTimes (fun t : ℝ ↦ (10 : ℝ) ^ t) 2 j *
        adaptiveMicroSteps (fun t : ℝ ↦ (10 : ℝ) ^ t) 2 j| ≤ 1 ∧
      Antitone (adaptiveMicroSteps (fun t : ℝ ↦ (10 : ℝ) ^ t) 2) ∧
      StrictAntiOn (fun t : ℝ ↦ Real.log ((1 / 20 : ℝ) * (10 : ℝ) ^ t) / (10 : ℝ) ^ t)
        (Set.Ici (2 : ℝ)) := by
  have hpos : ∀ t ≥ (2 : ℝ), 0 < (10 : ℝ) ^ t := fun t _ ↦ Real.rpow_pos_of_pos (by norm_num) t
  have hmono : MonotoneOn (fun t : ℝ ↦ (10 : ℝ) ^ t) (Set.Ici (2 : ℝ)) := fun _ _ _ _ hle ↦
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  refine ⟨adaptiveMicroSteps_euler_stable hpos hmono j, antitone_adaptiveMicroSteps hpos hmono,
    fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩
  have ht_ge : ∀ t ∈ Set.Ici (2 : ℝ), Real.exp 1 / (1 / 20 : ℝ) ≤ (10 : ℝ) ^ t := fun t ht ↦ by
    have h100 : (100 : ℝ) ≤ (10 : ℝ) ^ t := by
      calc (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (10 : ℝ) ^ t := hmono le_rfl ht ht
    linarith [stiffBurstThreshold_bounds.2]
  have hstrict : (10 : ℝ) ^ t₁ < (10 : ℝ) ^ t₂ :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  exact strictAntiOn_relaxBurstDiv (by norm_num : (0 : ℝ) < 1 / 20)
    (ht_ge t₁ ht₁) (ht_ge t₂ ht₂) hstrict

end StiffNonlinearODE

end Papers.arxiv_2608_02419
