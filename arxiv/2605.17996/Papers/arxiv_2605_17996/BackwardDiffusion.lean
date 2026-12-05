module

/- Source paper attribution (adapted work):
   Adapted from Jeongbin Jo (https://arxiv.org/abs/2605.17996v1); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2605_17996/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeongbin Jo,
"McLachlan-projected reduced dynamics for ill-posed Schrödingerized backward diffusion",
arXiv:2605.17996 (v1), https://arxiv.org/abs/2605.17996v1.
Original paper copyright (c) 2026 Jeongbin Jo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2605_17996/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Semidiscrete Backward Diffusion, Classical Regularizers, and Schrödingerized Lift Realizations

This module formalizes Section II (`Problem setting and lifted realization`) and the concrete
1D model instantiation of Section VI (`Numerical Experiments`) of Jeongbin Jo,
*McLachlan-projected reduced dynamics for ill-posed Schrödingerized backward diffusion*
(`arXiv:2605.17996v1`).

## Main declarations

* **Semidiscrete linear PDEs and spatial discretization error**:
  `Papers.arxiv_2605_17996.semidiscreteFlow`,
  `Papers.arxiv_2605_17996.hasDerivAt_semidiscreteFlow`,
  `Papers.arxiv_2605_17996.eq_semidiscreteFlow_of_hasDerivAt`,
  `Papers.arxiv_2605_17996.inhomogeneousSemidiscreteFlow`,
  `Papers.arxiv_2605_17996.hasDerivAt_inhomogeneousSemidiscreteFlow`,
  `Papers.arxiv_2605_17996.eq_inhomogeneousSemidiscreteFlow_of_hasDerivAt`,
  `Papers.arxiv_2605_17996.spaceDiscretizationError`, and
  `Papers.arxiv_2605_17996.norm_sub_reconstr_le_spaceDiscretizationError_add`.
* **1D backward diffusion, modal blow-up, and fair classical regularizers**:
  `Papers.arxiv_2605_17996.interiorLaplacian1D`, `Papers.arxiv_2605_17996.backwardDiffusionGen`,
  `Papers.arxiv_2605_17996.dstOneUnitary`, `Papers.arxiv_2605_17996.backwardDiffusionEig`,
  `Papers.arxiv_2605_17996.dstModeVec`,
  `Papers.arxiv_2605_17996.semidiscreteFlow_backwardDiffusionGen_dstMode`,
  `Papers.arxiv_2605_17996.exists_unit_mode_backwardDiffusion_norm_gt`,
  `Papers.arxiv_2605_17996.spectralLowPassProj`,
  `Papers.arxiv_2605_17996.spectralLowPassPropagator`,
  `Papers.arxiv_2605_17996.norm_spectralLowPassPropagator_le`,
  `Papers.arxiv_2605_17996.tikhonovBackwardFilter`,
  `Papers.arxiv_2605_17996.posDef_tikhonovBackwardFilter`,
  and `Papers.arxiv_2605_17996.norm_tikhonovBackwardFilter_le_one`.
* **Schrödingerized lift–recovery interface and concrete Fourier realization**:
  `Papers.arxiv_2605_17996.liftedInitialState`, `Papers.arxiv_2605_17996.liftedState`,
  `Papers.arxiv_2605_17996.hasDerivAt_liftedState`,
  `Papers.arxiv_2605_17996.norm_liftedState_eq`,
  `Papers.arxiv_2605_17996.IsLiftRealization`, `Papers.arxiv_2605_17996.fourierLiftHamiltonian`,
  `Papers.arxiv_2605_17996.fourierLiftInject`, `Papers.arxiv_2605_17996.fourierLiftRecover`,
  `Papers.arxiv_2605_17996.fourierLiftRecover_liftedState_eq`,
  `Papers.arxiv_2605_17996.fourierModalLiftError`,
  `Papers.arxiv_2605_17996.isLiftRealization_backwardDiffusion_fourierLift`,
  `Papers.arxiv_2605_17996.warpedFourierFreq`, `Papers.arxiv_2605_17996.warpedFourierProfile`,
  `Papers.arxiv_2605_17996.warpedFourierRecoverWeight`, and
  `Papers.arxiv_2605_17996.isLiftRealization_benchmark_N7_Q16`.

## Source correspondence

* `main.tex`:
  * `\label{sec:problem}` (Section II.A): `\label{eq:semidiscrete}`,
    `\label{eq:inhomogeneous-semidiscrete}`.
  * `\label{sec:problem}` (Section II.B): `\label{eq:backward-semidiscrete}` and fair classical
    spectral low-pass and Tikhonov regularizers (lines 117–119 & 509).
  * `\label{sec:problem}` (Section II.C) and `\label{sec:numerics}` (Section VI):
    `\label{ass:lift}`, and the
    concrete $(N_x = 7,\, Q = 16,\, \nu = 0.05,\, T = 0.3)$ warped-phase Fourier benchmark model.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Papers.arxiv_2605_17996

/-! ### 1. Semidiscrete Linear PDE Flows and Spatial Discretization Error -/

section MatrixExpHelpers

@[simp]
private lemma ofLp_toEuclideanLin {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℂ n) : (1 : Matrix n n ℂ).toEuclideanLin x = x := by
  ext i; simp

private noncomputable def toEuclideanCLMReal (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →L[ℝ] (EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).restrictScalars ℝ
      map_add' := fun M N ↦ by ext x; simp [map_add]
      map_smul' := fun r M ↦ by
        rw [← Complex.coe_smul r M, map_smul]
        ext x; simp }
    1
    fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).le_opNorm)

section FixedDim

variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp]
private lemma toEuclideanCLMReal_apply (M : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    toEuclideanCLMReal n M v = M.toEuclideanLin v := rfl

private lemma hasDerivAt_exp_const_mul_smul (c : ℂ) (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * (s : ℂ)) • A))
      ((c • A) * NormedSpace.exp ((c * (t : ℂ)) • A)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul c
  have hexp := hasDerivAt_exp_smul_const' A (c * (t : ℂ))
  refine ((hexp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv ?_
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_mul_assoc]

private lemma hasDerivAt_exp_const_mul_smul_right (c : ℂ) (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * (s : ℂ)) • A))
      (NormedSpace.exp ((c * (t : ℂ)) • A) * (c • A)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul c
  have hexp := hasDerivAt_exp_smul_const A (c * (t : ℂ))
  refine ((hexp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv ?_
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    mul_smul_comm]

private lemma hasDerivAt_toEuclideanCLMReal_exp (c : ℂ) (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ toEuclideanCLMReal n (NormedSpace.exp ((c * (s : ℂ)) • A)))
      (toEuclideanCLMReal n ((c • A) * NormedSpace.exp ((c * (t : ℂ)) • A))) t :=
  (toEuclideanCLMReal n).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_const_mul_smul c A t)

private lemma hasDerivAt_toEuclideanCLMReal_exp_right (c : ℂ) (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ toEuclideanCLMReal n (NormedSpace.exp ((c * (s : ℂ)) • A)))
      (toEuclideanCLMReal n (NormedSpace.exp ((c * (t : ℂ)) • A) * (c • A))) t :=
  (toEuclideanCLMReal n).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_const_mul_smul_right c A t)

end FixedDim

end MatrixExpHelpers

section SemidiscretePDE

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Homogeneous semidiscrete linear PDE trajectory $u_h(t) = e^{t A_h} u_0$ solving
$\dot u_h(t) = A_h u_h(t)$ with initial state $u_h(0) = u_0$ on $\mathbb{C}^n$. -/
noncomputable def semidiscreteFlow (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) (t : ℝ) :
    EuclideanSpace ℂ n :=
  (NormedSpace.exp (t • A_h)).toEuclideanLin u₀

/-- Definitional unfolding of `Papers.arxiv_2605_17996.semidiscreteFlow`. -/
theorem semidiscreteFlow_def (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) (t : ℝ) :
    semidiscreteFlow A_h u₀ t = (NormedSpace.exp (t • A_h)).toEuclideanLin u₀ := rfl

@[simp, grind =]
theorem ofLp_semidiscreteFlow (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) (t : ℝ) :
    (semidiscreteFlow A_h u₀ t).ofLp = NormedSpace.exp (t • A_h) *ᵥ u₀.ofLp := rfl

@[simp, grind =]
theorem semidiscreteFlow_zero (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) :
    semidiscreteFlow A_h u₀ 0 = u₀ := by simp [semidiscreteFlow_def]

@[simp, grind =]
theorem semidiscreteFlow_zero_state (A_h : Matrix n n ℂ) (t : ℝ) :
    semidiscreteFlow A_h 0 t = 0 := by simp [semidiscreteFlow_def]

/-- Semigroup property of `Papers.arxiv_2605_17996.semidiscreteFlow`: advancing by `t` and then
`s`
coincides with advancing by `s + t`. -/
theorem semidiscreteFlow_add (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) (s t : ℝ) :
    semidiscreteFlow A_h u₀ (s + t) = semidiscreteFlow A_h (semidiscreteFlow A_h u₀ t) s := by
  have hcomm : Commute (s • A_h) (t • A_h) := by
    rw [← Complex.coe_smul s A_h, ← Complex.coe_smul t A_h]
    exact ((Commute.refl A_h).smul_left (s : ℂ)).smul_right (t : ℂ)
  rw [semidiscreteFlow_def, semidiscreteFlow_def, semidiscreteFlow_def, toEuclideanLin_mul_apply,
    add_smul, Matrix.exp_add_of_commute _ _ hcomm]

/-- `Papers.arxiv_2605_17996.semidiscreteFlow A_h u₀` solves the homogeneous semidiscrete ODE
$\dot u_h(t) = A_h u_h(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_semidiscreteFlow (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt (semidiscreteFlow A_h u₀)
      (A_h.toEuclideanLin (semidiscreteFlow A_h u₀ t)) t := by
  have hfun : semidiscreteFlow A_h u₀ =
      fun s : ℝ ↦ toEuclideanCLMReal n (NormedSpace.exp (((1 : ℂ) * (s : ℂ)) • A_h)) u₀ := by
    funext s; simp [semidiscreteFlow_def]
  rw [hfun]
  refine ((hasDerivAt_toEuclideanCLMReal_exp 1 A_h t).clm_apply
    (hasDerivAt_const t u₀)).congr_deriv ?_
  dsimp only
  rw [map_zero, add_zero, toEuclideanCLMReal_apply, toEuclideanCLMReal_apply, one_smul,
    ← toEuclideanLin_mul_apply]

/-- Global initial-value uniqueness for $\dot u(t) = A_h u(t)$ on $\mathbb{R}$: any differentiable
trajectory satisfying $u(0) = u_0$ and $\dot u(t) = A_h u(t)$ everywhere coincides with
`semidiscreteFlow A_h u₀`. -/
theorem eq_semidiscreteFlow_of_hasDerivAt (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n)
    {u : ℝ → EuclideanSpace ℂ n} (hu₀ : u 0 = u₀)
    (hu : ∀ t : ℝ, HasDerivAt u (A_h.toEuclideanLin (u t)) t) (t : ℝ) :
    u t = semidiscreteFlow A_h u₀ t := by
  let g : ℝ → EuclideanSpace ℂ n :=
    fun s ↦ toEuclideanCLMReal n (NormedSpace.exp (((-1 : ℂ) * (s : ℂ)) • A_h)) (u s)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    refine ((hasDerivAt_toEuclideanCLMReal_exp_right (-1) A_h s).clm_apply (hu s)).congr_deriv ?_
    rw [toEuclideanCLMReal_apply, toEuclideanCLMReal_apply, toEuclideanLin_mul_apply,
      neg_one_smul, Matrix.mul_neg, map_neg, LinearMap.neg_apply, neg_add_cancel]
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hg0 : g 0 = u₀ := by simpa [g] using hu₀
  have hinv : (NormedSpace.exp (t • A_h)).toEuclideanLin (g t) = u t := by
    have hsmul : ((-1 : ℂ) * (t : ℂ)) • A_h = -(t • A_h) := by simp [neg_smul]
    dsimp [g]
    rw [toEuclideanLin_mul_apply, hsmul, Matrix.exp_mul_exp_neg, toEuclideanLin_one_apply]
  rw [semidiscreteFlow_def, ← hg0, ← hconst, hinv]

/-- Variation-of-constants (Duhamel) trajectory
$u_h(t) = e^{t A_h}\bigl(u_0 + \int_0^t e^{-s A_h} b_h(s)\,ds\bigr)$ for the inhomogeneous
semidiscrete linear system $\dot u_h(t) = A_h u_h(t) + b_h(t)$. -/
noncomputable def inhomogeneousSemidiscreteFlow (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n)
    (b_h : ℝ → EuclideanSpace ℂ n) (t : ℝ) : EuclideanSpace ℂ n :=
  (NormedSpace.exp (t • A_h)).toEuclideanLin
    (u₀ + ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • A_h)).toEuclideanLin (b_h s))

/-- Definitional unfolding of `Papers.arxiv_2605_17996.inhomogeneousSemidiscreteFlow`. -/
theorem inhomogeneousSemidiscreteFlow_def (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n)
    (b_h : ℝ → EuclideanSpace ℂ n) (t : ℝ) :
    inhomogeneousSemidiscreteFlow A_h u₀ b_h t =
      (NormedSpace.exp (t • A_h)).toEuclideanLin
        (u₀ + ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • A_h)).toEuclideanLin (b_h s)) := rfl

@[simp, grind =]
theorem inhomogeneousSemidiscreteFlow_zero (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n)
    (b_h : ℝ → EuclideanSpace ℂ n) :
    inhomogeneousSemidiscreteFlow A_h u₀ b_h 0 = u₀ := by simp [inhomogeneousSemidiscreteFlow_def]

@[simp, grind =]
theorem inhomogeneousSemidiscreteFlow_zero_forcing (A_h : Matrix n n ℂ)
    (u₀ : EuclideanSpace ℂ n) (t : ℝ) :
    inhomogeneousSemidiscreteFlow A_h u₀ 0 t = semidiscreteFlow A_h u₀ t := by
  simp [inhomogeneousSemidiscreteFlow_def, semidiscreteFlow_def]

/-- For continuous forcing $b_h$, `inhomogeneousSemidiscreteFlow A_h u₀ b_h` solves the
inhomogeneous semidiscrete system $\dot u_h(t) = A_h u_h(t) + b_h(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_inhomogeneousSemidiscreteFlow (A_h : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n)
    {b_h : ℝ → EuclideanSpace ℂ n} (hb : Continuous b_h) (t : ℝ) :
    HasDerivAt (inhomogeneousSemidiscreteFlow A_h u₀ b_h)
      (A_h.toEuclideanLin (inhomogeneousSemidiscreteFlow A_h u₀ b_h t) + b_h t) t := by
  let g : ℝ → EuclideanSpace ℂ n :=
    fun s ↦ (NormedSpace.exp ((-s) • A_h)).toEuclideanLin (b_h s)
  have hg_eq : g = fun s : ℝ ↦
      toEuclideanCLMReal n (NormedSpace.exp (((-1 : ℂ) * (s : ℂ)) • A_h)) (b_h s) := by
    funext s; simp [g, neg_smul]
  have hg_cont : Continuous g := by
    rw [hg_eq]
    have hexp_cont : Continuous (fun s : ℝ ↦
        toEuclideanCLMReal n (NormedSpace.exp (((-1 : ℂ) * (s : ℂ)) • A_h))) :=
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_toEuclideanCLMReal_exp (-1) A_h s).continuousAt
    exact hexp_cont.clm_apply hb
  have hint : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hg_cont.continuousAt
  have hduhamel : HasDerivAt
      (fun r : ℝ ↦ toEuclideanCLMReal n (NormedSpace.exp (((1 : ℂ) * (r : ℂ)) • A_h))
        (∫ s in (0 : ℝ)..r, g s))
      (A_h.toEuclideanLin ((NormedSpace.exp (t • A_h)).toEuclideanLin (∫ s in (0 : ℝ)..t, g s)) +
        b_h t) t := by
    refine ((hasDerivAt_toEuclideanCLMReal_exp 1 A_h t).clm_apply hint).congr_deriv ?_
    have hsmul1 : ((1 : ℂ) * (t : ℂ)) • A_h = t • A_h := by simp
    have hsmul2 : (-t) • A_h = -(t • A_h) := neg_smul t A_h
    simp only [toEuclideanCLMReal_apply, g, hsmul1, hsmul2, one_smul]
    rw [← toEuclideanLin_mul_apply, toEuclideanLin_mul_apply (NormedSpace.exp (t • A_h)),
      Matrix.exp_mul_exp_neg, toEuclideanLin_one_apply]
  have hsplit : inhomogeneousSemidiscreteFlow A_h u₀ b_h = fun r : ℝ ↦
      semidiscreteFlow A_h u₀ r +
        toEuclideanCLMReal n (NormedSpace.exp (((1 : ℂ) * (r : ℂ)) • A_h))
          (∫ s in (0 : ℝ)..r, g s) := by
    funext r; simp [inhomogeneousSemidiscreteFlow_def, semidiscreteFlow_def, g, map_add]
  rw [hsplit]
  refine ((hasDerivAt_semidiscreteFlow A_h u₀ t).fun_add hduhamel).congr_deriv ?_
  simp only [toEuclideanCLMReal_apply, one_mul, Complex.coe_smul, map_add, add_assoc]

/-- Global initial-value uniqueness for the inhomogeneous semidiscrete ODE
$\dot u(t) = A_h u(t) + b_h(t)$ under continuous forcing $b_h$. -/
theorem eq_inhomogeneousSemidiscreteFlow_of_hasDerivAt (A_h : Matrix n n ℂ)
    (u₀ : EuclideanSpace ℂ n) {b_h u : ℝ → EuclideanSpace ℂ n} (hb : Continuous b_h)
    (hu₀ : u 0 = u₀)
    (hu : ∀ t : ℝ, HasDerivAt u (A_h.toEuclideanLin (u t) + b_h t) t) (t : ℝ) :
    u t = inhomogeneousSemidiscreteFlow A_h u₀ b_h t := by
  let w : ℝ → EuclideanSpace ℂ n := fun s ↦ u s - inhomogeneousSemidiscreteFlow A_h u₀ b_h s
  have hw₀ : w 0 = 0 := by simp [w, hu₀]
  have hw : ∀ s : ℝ, HasDerivAt w (A_h.toEuclideanLin (w s)) s := fun s ↦ by
    refine ((hu s).sub (hasDerivAt_inhomogeneousSemidiscreteFlow A_h u₀ hb s)).congr_deriv ?_
    simp [w, map_sub, add_sub_add_right_eq_sub]
  have hzero := eq_semidiscreteFlow_of_hasDerivAt A_h 0 hw₀ hw t
  rw [semidiscreteFlow_zero_state] at hzero
  exact sub_eq_zero.mp hzero

end SemidiscretePDE

section SpaceDiscretizationError

/-- Spatial discretization error $\varepsilon_{\mathrm{space}}(h, t) =
\lVert u(t) - \mathcal{I}_h u_h(t)\rVert_X$ comparing the continuum state $u(t) \in X$ against a
bounded linear spatial reconstruction $\mathcal{I}_h u_h(t)$ of $u_h(t) \in \mathbb{C}^n$. -/
noncomputable def spaceDiscretizationError {n X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : ℝ → X) (I_h : EuclideanSpace ℂ n →L[ℂ] X) (u_h : ℝ → EuclideanSpace ℂ n) (t : ℝ) : ℝ :=
  ‖u t - I_h (u_h t)‖

/-- Definitional unfolding of `Papers.arxiv_2605_17996.spaceDiscretizationError`. -/
theorem spaceDiscretizationError_def {n X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : ℝ → X) (I_h : EuclideanSpace ℂ n →L[ℂ] X) (u_h : ℝ → EuclideanSpace ℂ n) (t : ℝ) :
    spaceDiscretizationError u I_h u_h t = ‖u t - I_h (u_h t)‖ := rfl

@[simp, grind =]
theorem spaceDiscretizationError_self {n X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (I_h : EuclideanSpace ℂ n →L[ℂ] X) (u_h : ℝ → EuclideanSpace ℂ n) (t : ℝ) :
    spaceDiscretizationError (fun s ↦ I_h (u_h s)) I_h u_h t = 0 := by
  simp [spaceDiscretizationError_def]

/-- `Papers.arxiv_2605_17996.spaceDiscretizationError` is everywhere nonnegative. -/
theorem spaceDiscretizationError_nonneg {n X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : ℝ → X) (I_h : EuclideanSpace ℂ n →L[ℂ] X) (u_h : ℝ → EuclideanSpace ℂ n) (t : ℝ) :
    0 ≤ spaceDiscretizationError u I_h u_h t :=
  norm_nonneg _

/-- Triangle-inequality bridge separating continuum-to-mesh reconstruction error from any
discrete approximation discrepancy $\lVert u_h(t) - v\rVert_2$:
$\lVert u(t) - \mathcal{I}_h v\rVert_X \le \varepsilon_{\mathrm{space}}(h, t) +
\lVert \mathcal{I}_h\rVert \, \lVert u_h(t) - v\rVert_2$. -/
theorem norm_sub_reconstr_le_spaceDiscretizationError_add {n X : Type*} [Fintype n]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : ℝ → X) (I_h : EuclideanSpace ℂ n →L[ℂ] X)
    (u_h : ℝ → EuclideanSpace ℂ n) (v : EuclideanSpace ℂ n) (t : ℝ) :
    ‖u t - I_h v‖ ≤ spaceDiscretizationError u I_h u_h t + ‖I_h‖ * ‖u_h t - v‖ := by
  have hsplit : u t - I_h v = (u t - I_h (u_h t)) + I_h (u_h t - v) := by rw [map_sub]; abel
  rw [hsplit, spaceDiscretizationError_def]
  linarith [norm_add_le (u t - I_h (u_h t)) (I_h (u_h t - v)), I_h.le_opNorm (u_h t - v)]

end SpaceDiscretizationError

/-! ### 2. 1D Backward Diffusion, Spectral Blow-Up, and Fair Classical Regularizers -/

section BackwardDiffusion1D

/-- Complexified 1D finite-difference interior Dirichlet Laplacian $D_h = -L_{N_x, h} \preceq 0$
on $N_x$ interior grid points with spacing $h$. -/
noncomputable def interiorLaplacian1D (N_x : ℕ) (h : ℝ) : Matrix (Fin N_x) (Fin N_x) ℂ :=
  -((Matrix.dirichletLaplacian1D N_x h).map Complex.ofReal)

/-- Definitional unfolding of `Papers.arxiv_2605_17996.interiorLaplacian1D`. -/
theorem interiorLaplacian1D_def (N_x : ℕ) (h : ℝ) :
    interiorLaplacian1D N_x h = -((Matrix.dirichletLaplacian1D N_x h).map Complex.ofReal) := rfl

@[simp, grind =]
theorem interiorLaplacian1D_apply (N_x : ℕ) (h : ℝ) (i j : Fin N_x) :
    interiorLaplacian1D N_x h i j = -((Matrix.dirichletLaplacian1D N_x h i j : ℝ) : ℂ) := rfl

/-- Semidiscrete 1D backward diffusion generator $A_h = -\nu D_h$ on $N_x$ interior unknowns with
diffusivity $\nu$ and grid spacing $h$. -/
noncomputable def backwardDiffusionGen (ν : ℝ) (N_x : ℕ) (h : ℝ) :
    Matrix (Fin N_x) (Fin N_x) ℂ :=
  -(ν : ℂ) • interiorLaplacian1D N_x h

/-- Definitional unfolding of `Papers.arxiv_2605_17996.backwardDiffusionGen`. -/
theorem backwardDiffusionGen_def (ν : ℝ) (N_x : ℕ) (h : ℝ) :
    backwardDiffusionGen ν N_x h = -(ν : ℂ) • interiorLaplacian1D N_x h := rfl

@[simp, grind =]
theorem backwardDiffusionGen_apply (ν : ℝ) (N_x : ℕ) (h : ℝ) (i j : Fin N_x) :
    backwardDiffusionGen ν N_x h i j =
      (ν : ℂ) * ((Matrix.dirichletLaplacian1D N_x h i j : ℝ) : ℂ) := by
  simp [backwardDiffusionGen_def, interiorLaplacian1D_def]

/-- `backwardDiffusionGen ν N_x h` equals `(ν : ℂ)` times the complexified 1D Dirichlet
Laplacian. -/
theorem backwardDiffusionGen_eq_smul_map_dirichletLaplacian1D (ν : ℝ) (N_x : ℕ) (h : ℝ) :
    backwardDiffusionGen ν N_x h =
      (ν : ℂ) • (Matrix.dirichletLaplacian1D N_x h).map Complex.ofReal := by
  rw [backwardDiffusionGen_def, interiorLaplacian1D_def, smul_neg, neg_smul, neg_neg]

/-- Complexified $N_x \times N_x$ Discrete Sine Transform Type I (DST-I) unitary matrix. -/
noncomputable def dstOneUnitary (N_x : ℕ) : Matrix (Fin N_x) (Fin N_x) ℂ :=
  (Matrix.dstOneMatrix N_x).map Complex.ofReal

/-- Definitional unfolding of `Papers.arxiv_2605_17996.dstOneUnitary`. -/
theorem dstOneUnitary_def (N_x : ℕ) :
    dstOneUnitary N_x = (Matrix.dstOneMatrix N_x).map Complex.ofReal := rfl

@[simp, grind =]
theorem dstOneUnitary_apply (N_x : ℕ) (i j : Fin N_x) :
    dstOneUnitary N_x i j = ((Matrix.dstOneMatrix N_x i j : ℝ) : ℂ) := rfl

/-- `dstOneUnitary N_x` is Hermitian (`Qᴴ = Q`). -/
theorem isHermitian_dstOneUnitary (N_x : ℕ) : (dstOneUnitary N_x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  have hsym := congrArg (fun M : Matrix (Fin N_x) (Fin N_x) ℝ ↦ M j i)
    (Matrix.isSymm_dstOneMatrix N_x).eq
  rw [Matrix.transpose_apply] at hsym
  rw [dstOneUnitary_apply, dstOneUnitary_apply, hsym.symm, RCLike.star_def, Complex.conj_ofReal]

@[simp]
theorem dstOneUnitary_conjTranspose (N_x : ℕ) :
    (dstOneUnitary N_x)ᴴ = dstOneUnitary N_x :=
  (isHermitian_dstOneUnitary N_x).eq

/-- `dstOneUnitary N_x` is an involution (`Q * Q = 1`). -/
@[simp]
theorem dstOneUnitary_mul_self (N_x : ℕ) :
    dstOneUnitary N_x * dstOneUnitary N_x = 1 := by
  have hmap : dstOneUnitary N_x = Complex.ofRealHom.mapMatrix (Matrix.dstOneMatrix N_x) := rfl
  rw [hmap, ← map_mul, Matrix.dstOneMatrix_mul_self, map_one]

/-- `dstOneUnitary N_x` belongs to the complex unitary group $\mathrm{U}(N_x)$. -/
theorem dstOneUnitary_mem_unitaryGroup (N_x : ℕ) :
    dstOneUnitary N_x ∈ Matrix.unitaryGroup (Fin N_x) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, dstOneUnitary_conjTranspose,
    dstOneUnitary_mul_self]

/-- `dstOneUnitary N_x` is an invertible matrix (`IsUnit`). -/
theorem isUnit_dstOneUnitary (N_x : ℕ) : IsUnit (dstOneUnitary N_x) :=
  ⟨⟨dstOneUnitary N_x, dstOneUnitary N_x, dstOneUnitary_mul_self N_x,
    dstOneUnitary_mul_self N_x⟩, rfl⟩

@[simp]
theorem dstOneUnitary_inv (N_x : ℕ) : (dstOneUnitary N_x)⁻¹ = dstOneUnitary N_x :=
  Matrix.inv_eq_right_inv (dstOneUnitary_mul_self N_x)

private lemma mulVec_dstOneUnitary_injective (N_x : ℕ) :
    Function.Injective (dstOneUnitary N_x).mulVec := fun u v huv ↦ by
  have h := congrArg (dstOneUnitary N_x).mulVec huv
  simpa only [Matrix.mulVec_mulVec, dstOneUnitary_mul_self, Matrix.one_mulVec] using h

private lemma dstOneUnitary_conj_mul_conj (N_x : ℕ) (d₁ d₂ : Fin N_x → ℂ) :
    (dstOneUnitary N_x * Matrix.diagonal d₁ * dstOneUnitary N_x) *
      (dstOneUnitary N_x * Matrix.diagonal d₂ * dstOneUnitary N_x) =
    dstOneUnitary N_x * Matrix.diagonal (fun k ↦ d₁ k * d₂ k) * dstOneUnitary N_x := by
  calc _ = dstOneUnitary N_x *
        (Matrix.diagonal d₁ * (dstOneUnitary N_x * dstOneUnitary N_x) * Matrix.diagonal d₂) *
        dstOneUnitary N_x := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [dstOneUnitary_mul_self, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

private lemma isHermitian_dstOneUnitary_conj_diagonal (N_x : ℕ) (d : Fin N_x → ℝ) :
    (dstOneUnitary N_x * Matrix.diagonal (fun k ↦ (d k : ℂ)) * dstOneUnitary N_x).IsHermitian := by
  have hd : (Matrix.diagonal (fun k : Fin N_x ↦ (d k : ℂ))).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    dstOneUnitary_conjTranspose, hd.eq, Matrix.mul_assoc]

private lemma posSemidef_dstOneUnitary_conj_diagonal (N_x : ℕ) {d : Fin N_x → ℝ}
    (hd : ∀ k, 0 ≤ d k) :
    (dstOneUnitary N_x * Matrix.diagonal (fun k ↦ (d k : ℂ)) * dstOneUnitary N_x).PosSemidef := by
  have hd' : ∀ k : Fin N_x, (0 : ℂ) ≤ (d k : ℂ) := fun k ↦ by exact_mod_cast hd k
  simpa only [dstOneUnitary_conjTranspose] using
    (Matrix.PosSemidef.diagonal hd').conjTranspose_mul_mul_same (dstOneUnitary N_x)

private lemma posDef_dstOneUnitary_conj_diagonal (N_x : ℕ) {d : Fin N_x → ℝ}
    (hd : ∀ k, 0 < d k) :
    (dstOneUnitary N_x * Matrix.diagonal (fun k ↦ (d k : ℂ)) * dstOneUnitary N_x).PosDef := by
  have hd' : ∀ k : Fin N_x, (0 : ℂ) < (d k : ℂ) := fun k ↦ by exact_mod_cast hd k
  simpa only [dstOneUnitary_conjTranspose] using
    (Matrix.PosDef.diagonal hd').conjTranspose_mul_mul_same (mulVec_dstOneUnitary_injective N_x)

/-- The $k$-th eigenvalue $\lambda_k = \nu h^{-2} \lambda_k(T_{N_x})$ of the semidiscrete 1D
backward diffusion generator `backwardDiffusionGen ν N_x h`. -/
noncomputable def backwardDiffusionEig (ν : ℝ) (N_x : ℕ) (h : ℝ) (k : Fin N_x) : ℝ :=
  ν * h⁻¹ ^ 2 * Matrix.poissonTridiagEig N_x k

/-- Definitional unfolding of `Papers.arxiv_2605_17996.backwardDiffusionEig`. -/
theorem backwardDiffusionEig_def (ν : ℝ) (N_x : ℕ) (h : ℝ) (k : Fin N_x) :
    backwardDiffusionEig ν N_x h k = ν * h⁻¹ ^ 2 * Matrix.poissonTridiagEig N_x k := rfl

/-- Every eigenvalue `backwardDiffusionEig ν N_x h k` is nonnegative when $\nu \ge 0$. -/
theorem backwardDiffusionEig_nonneg {ν : ℝ} (hν : 0 ≤ ν) (N_x : ℕ) (h : ℝ) (k : Fin N_x) :
    0 ≤ backwardDiffusionEig ν N_x h k :=
  mul_nonneg (mul_nonneg hν (sq_nonneg h⁻¹)) (Matrix.poissonTridiagEig_pos N_x k).le

/-- Every eigenvalue `backwardDiffusionEig ν N_x h k` is strictly positive when $\nu > 0$ and
$h > 0$. -/
theorem backwardDiffusionEig_pos {ν : ℝ} (hν : 0 < ν) (N_x : ℕ) {h : ℝ} (hh : 0 < h)
    (k : Fin N_x) : 0 < backwardDiffusionEig ν N_x h k :=
  mul_pos (mul_pos hν (pow_pos (inv_pos.mpr hh) 2)) (Matrix.poissonTridiagEig_pos N_x k)

/-- Exact DST-I spectral diagonalization of `-interiorLaplacian1D N_x h`. -/
theorem neg_interiorLaplacian1D_eq_dstOneUnitary_mul_diagonal (N_x : ℕ) (h : ℝ) :
    -interiorLaplacian1D N_x h =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k ↦ ((h⁻¹ ^ 2 * Matrix.poissonTridiagEig N_x k : ℝ) : ℂ)) *
        dstOneUnitary N_x := by
  rw [interiorLaplacian1D_def, neg_neg]
  change Complex.ofRealHom.mapMatrix (Matrix.dirichletLaplacian1D N_x h) = _
  rw [Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, map_mul, map_mul]
  congr 1; congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp [one_div, inv_pow]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The 1D interior Laplacian `interiorLaplacian1D N_x h` is Hermitian. -/
theorem isHermitian_interiorLaplacian1D (N_x : ℕ) (h : ℝ) :
    (interiorLaplacian1D N_x h).IsHermitian := by
  have hneg : (-interiorLaplacian1D N_x h).IsHermitian := by
    rw [neg_interiorLaplacian1D_eq_dstOneUnitary_mul_diagonal]
    exact isHermitian_dstOneUnitary_conj_diagonal N_x _
  simpa only [neg_neg] using hneg.neg

/-- `-interiorLaplacian1D N_x h` is positive semidefinite for all $N_x$ and $h$. -/
theorem neg_interiorLaplacian1D_posSemidef (N_x : ℕ) (h : ℝ) :
    (-interiorLaplacian1D N_x h).PosSemidef := by
  rw [neg_interiorLaplacian1D_eq_dstOneUnitary_mul_diagonal]
  exact posSemidef_dstOneUnitary_conj_diagonal N_x fun k ↦
    mul_nonneg (sq_nonneg h⁻¹) (Matrix.poissonTridiagEig_pos N_x k).le

/-- `-interiorLaplacian1D N_x h` is strictly positive definite whenever $h > 0$. -/
theorem neg_interiorLaplacian1D_posDef (N_x : ℕ) {h : ℝ} (hh : 0 < h) :
    (-interiorLaplacian1D N_x h).PosDef := by
  rw [neg_interiorLaplacian1D_eq_dstOneUnitary_mul_diagonal]
  exact posDef_dstOneUnitary_conj_diagonal N_x fun k ↦
    mul_pos (pow_pos (inv_pos.mpr hh) 2) (Matrix.poissonTridiagEig_pos N_x k)

/-- Exact complex DST-I spectral diagonalization of `backwardDiffusionGen ν N_x h`:
$A_h = Q \, \mathrm{diag}(\lambda_k) \, Q$ with $\lambda_k = \nu h^{-2} \lambda_k(T_{N_x})$. -/
theorem backwardDiffusionGen_eq_dstOneUnitary_mul_diagonal (ν : ℝ) (N_x : ℕ) (h : ℝ) :
    backwardDiffusionGen ν N_x h =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k ↦ (backwardDiffusionEig ν N_x h k : ℂ)) *
        dstOneUnitary N_x := by
  have hneg : backwardDiffusionGen ν N_x h = (ν : ℂ) • (-interiorLaplacian1D N_x h) := by
    rw [backwardDiffusionGen_def, smul_neg, neg_smul]
  rw [hneg, neg_interiorLaplacian1D_eq_dstOneUnitary_mul_diagonal, ← smul_mul_assoc,
    ← mul_smul_comm, ← Matrix.diagonal_smul]
  congr 2; ext k j
  by_cases hkj : k = j
  · subst hkj; simp [backwardDiffusionEig_def, mul_assoc]
  · simp [Matrix.diagonal_apply_ne _ hkj]

/-- `backwardDiffusionGen ν N_x h` is Hermitian for all $\nu, N_x, h$. -/
theorem isHermitian_backwardDiffusionGen (ν : ℝ) (N_x : ℕ) (h : ℝ) :
    (backwardDiffusionGen ν N_x h).IsHermitian := by
  rw [backwardDiffusionGen_eq_dstOneUnitary_mul_diagonal]
  exact isHermitian_dstOneUnitary_conj_diagonal N_x _

/-- `backwardDiffusionGen ν N_x h` is positive semidefinite ($A_h \succeq 0$) when $\nu \ge 0$. -/
theorem posSemidef_backwardDiffusionGen {ν : ℝ} (hν : 0 ≤ ν) (N_x : ℕ) (h : ℝ) :
    (backwardDiffusionGen ν N_x h).PosSemidef := by
  rw [backwardDiffusionGen_eq_dstOneUnitary_mul_diagonal]
  exact posSemidef_dstOneUnitary_conj_diagonal N_x (backwardDiffusionEig_nonneg hν N_x h)

/-- `backwardDiffusionGen ν N_x h` is strictly positive definite ($A_h \succ 0$) whenever $\nu > 0$
and $h > 0$. -/
theorem posDef_backwardDiffusionGen {ν : ℝ} (hν : 0 < ν) (N_x : ℕ) {h : ℝ} (hh : 0 < h) :
    (backwardDiffusionGen ν N_x h).PosDef := by
  rw [backwardDiffusionGen_eq_dstOneUnitary_mul_diagonal]
  exact posDef_dstOneUnitary_conj_diagonal N_x (backwardDiffusionEig_pos hν N_x hh)

/-- Complex scalar matrix-exponential diagonalization of `backwardDiffusionGen ν N_x h`. -/
theorem exp_complex_smul_backwardDiffusionGen (z : ℂ) (ν : ℝ) (N_x : ℕ) (h : ℝ) :
    NormedSpace.exp (z • backwardDiffusionGen ν N_x h) =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k ↦ Complex.exp (z * (backwardDiffusionEig ν N_x h k : ℂ))) *
        dstOneUnitary N_x := by
  have hdiag : z • backwardDiffusionGen ν N_x h =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k ↦ z * (backwardDiffusionEig ν N_x h k : ℂ)) *
        (dstOneUnitary N_x)⁻¹ := by
    rw [backwardDiffusionGen_eq_dstOneUnitary_mul_diagonal, dstOneUnitary_inv,
      ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]; rfl
  rw [hdiag, Matrix.exp_conj _ _ (isUnit_dstOneUnitary N_x), dstOneUnitary_inv,
    Matrix.exp_diagonal]
  congr 2
  exact congrArg Matrix.diagonal (funext fun k ↦ by rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ])

/-- Real-time matrix-exponential diagonalization of `backwardDiffusionGen ν N_x h`:
$\exp(t A_h) = Q \, \mathrm{diag}(e^{t \lambda_k}) \, Q$. -/
theorem exp_smul_backwardDiffusionGen (ν : ℝ) (N_x : ℕ) (h t : ℝ) :
    NormedSpace.exp (t • backwardDiffusionGen ν N_x h) =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k ↦ (Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ)) *
        dstOneUnitary N_x := by
  rw [← Complex.coe_smul t, exp_complex_smul_backwardDiffusionGen]
  congr 2
  exact congrArg Matrix.diagonal
    (funext fun k ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_exp])

/-- The $k$-th normalized DST-I discrete sine mode in $\mathbb{C}^{N_x}$, given by the $k$-th
column of `dstOneUnitary N_x`. -/
noncomputable def dstModeVec (N_x : ℕ) (k : Fin N_x) : EuclideanSpace ℂ (Fin N_x) :=
  (dstOneUnitary N_x).toEuclideanLin (EuclideanSpace.single k 1)

/-- Definitional unfolding of `Papers.arxiv_2605_17996.dstModeVec`. -/
theorem dstModeVec_def (N_x : ℕ) (k : Fin N_x) :
    dstModeVec N_x k = (dstOneUnitary N_x).toEuclideanLin (EuclideanSpace.single k 1) := rfl

@[simp, grind =]
theorem dstModeVec_apply (N_x : ℕ) (k i : Fin N_x) :
    (dstModeVec N_x k).ofLp i = dstOneUnitary N_x i k := by simp [dstModeVec_def]

private lemma conj_dstOneUnitary_diagonal_dstModeVec (N_x : ℕ) (d : Fin N_x → ℂ) (k : Fin N_x) :
    (dstOneUnitary N_x * Matrix.diagonal d * dstOneUnitary N_x).toEuclideanLin
      (dstModeVec N_x k) = d k • dstModeVec N_x k := by
  rw [dstModeVec_def, toEuclideanLin_mul_apply]
  have hmul : dstOneUnitary N_x * Matrix.diagonal d * dstOneUnitary N_x * dstOneUnitary N_x =
      dstOneUnitary N_x * Matrix.diagonal d := by
    rw [Matrix.mul_assoc, dstOneUnitary_mul_self, Matrix.mul_one]
  rw [hmul, ← toEuclideanLin_mul_apply]
  have hdiag : (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single k 1) =
      d k • EuclideanSpace.single k 1 := by
    ext j; simp [Pi.single_apply]
  rw [hdiag, map_smul]

/-- Every discrete sine mode `dstModeVec N_x k` has unit Euclidean norm. -/
@[simp]
theorem norm_dstModeVec (N_x : ℕ) (k : Fin N_x) : ‖dstModeVec N_x k‖ = 1 := by
  have hsq : ‖dstModeVec N_x k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin N_x, ‖(dstModeVec N_x k).ofLp i‖ ^ 2 =
        Matrix.dstOneMatrix N_x i k * Matrix.dstOneMatrix N_x k i := fun i ↦ by
      have hsym := congrArg (fun M : Matrix (Fin N_x) (Fin N_x) ℝ ↦ M i k)
        (Matrix.isSymm_dstOneMatrix N_x).eq
      simp only [Matrix.transpose_apply] at hsym
      rw [dstModeVec_apply, dstOneUnitary_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq,
        hsym]
    simp_rw [hterm]
    have hdiag := congrArg (fun M : Matrix (Fin N_x) (Fin N_x) ℝ ↦ M k k)
      (Matrix.dstOneMatrix_mul_self N_x)
    simpa only [Matrix.mul_apply, Matrix.one_apply_eq,
      (Matrix.isSymm_dstOneMatrix N_x).apply k] using hdiag
  nlinarith [norm_nonneg (dstModeVec N_x k)]

/-- `dstModeVec N_x k` is an eigenvector of `backwardDiffusionGen ν N_x h` with eigenvalue
`backwardDiffusionEig ν N_x h k`. -/
theorem backwardDiffusionGen_toEuclideanLin_dstModeVec (ν : ℝ) (N_x : ℕ) (h : ℝ) (k : Fin N_x) :
    (backwardDiffusionGen ν N_x h).toEuclideanLin (dstModeVec N_x k) =
      (backwardDiffusionEig ν N_x h k : ℂ) • dstModeVec N_x k := by
  rw [backwardDiffusionGen_eq_dstOneUnitary_mul_diagonal]
  exact conj_dstOneUnitary_diagonal_dstModeVec N_x _ k

/-- Exact modal exponential amplification of the $k$-th DST-I mode under semidiscrete backward
diffusion: $e^{t A_h} \phi_k = e^{t \lambda_k} \phi_k$. -/
theorem semidiscreteFlow_backwardDiffusionGen_dstMode (ν : ℝ) (N_x : ℕ) (h : ℝ) (k : Fin N_x)
    (t : ℝ) :
    semidiscreteFlow (backwardDiffusionGen ν N_x h) (dstModeVec N_x k) t =
      (Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ) • dstModeVec N_x k := by
  rw [semidiscreteFlow_def, exp_smul_backwardDiffusionGen]
  exact conj_dstOneUnitary_diagonal_dstModeVec N_x _ k

/-- Exact Euclidean norm growth of the $k$-th DST-I mode under semidiscrete backward diffusion:
$\lVert e^{t A_h} \phi_k\rVert_2 = e^{t \lambda_k}$. -/
theorem norm_semidiscreteFlow_backwardDiffusionGen_dstMode (ν : ℝ) (N_x : ℕ) (h : ℝ) (k : Fin N_x)
    (t : ℝ) :
    ‖semidiscreteFlow (backwardDiffusionGen ν N_x h) (dstModeVec N_x k) t‖ =
      Real.exp (t * backwardDiffusionEig ν N_x h k) := by
  rw [semidiscreteFlow_backwardDiffusionGen_dstMode, norm_smul, norm_dstModeVec, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- **Continuum-limit ill-posedness of semidiscrete backward diffusion**: for any diffusivity
$\nu > 0$, interval length $L > 0$, time $t > 0$, and amplification threshold $B > 0$, there exist
a grid size $N_x \ge 1$ and a unit initial state $v \in \mathbb{C}^{N_x}$ ($\lVert v\rVert_2 = 1$)
such that with mesh spacing $h = L / (N_x + 1)$, the backward-diffusion trajectory exceeds $B$ in
Euclidean norm at time $t$. -/
theorem exists_unit_mode_backwardDiffusion_norm_gt {ν L t B : ℝ}
    (hν : 0 < ν) (hL : 0 < L) (ht : 0 < t) (hB : 0 < B) :
    ∃ (N_x : ℕ) (v : EuclideanSpace ℂ (Fin N_x)),
      1 ≤ N_x ∧ ‖v‖ = 1 ∧
        B < ‖semidiscreteFlow (backwardDiffusionGen ν N_x (L / (N_x + 1 : ℝ))) v t‖ := by
  let c : ℝ := 2 * t * ν / L ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (Real.log B / c))
  have hm1 : 1 ≤ m := by
    have hm_gt : 1 < m := by exact_mod_cast (le_max_left 1 (Real.log B / c)).trans_lt hm
    omega
  let k_max : Fin m := ⟨m - 1, by omega⟩
  refine ⟨m, dstModeVec m k_max, hm1, norm_dstModeVec m k_max, ?_⟩
  rw [norm_semidiscreteFlow_backwardDiffusionGen_dstMode, ← Real.exp_log hB, Real.exp_lt_exp]
  have hcos_nonpos :
      Real.cos (((k_max.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1)) ≤ 0 := by
    have hk_eq : (k_max.1 + 1 : ℝ) = (m : ℝ) := by
      dsimp [k_max]; exact_mod_cast Nat.sub_add_cancel hm1
    rw [hk_eq]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [div_le_div_iff₀ two_pos (by positivity)]
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith [Real.pi_pos]
    · have hle1 : ((m : ℝ) * Real.pi) / ((m : ℝ) + 1) ≤ Real.pi := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
  have heig_ge_two : 2 ≤ Matrix.poissonTridiagEig m k_max := by
    rw [Matrix.poissonTridiagEig_eq_two_sub_two_cos]; linarith
  have hm_sq : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hprod : c * (m : ℝ) ≤
      t * backwardDiffusionEig ν m (L / ((m : ℝ) + 1)) k_max := by
    rw [backwardDiffusionEig_def, inv_div, div_pow]
    have hc_eq : c * (m : ℝ) = 2 * t * ν * (m : ℝ) / L ^ 2 := by dsimp [c]; ring
    rw [hc_eq]
    have h1 : 2 * t * ν * (m : ℝ) / L ^ 2 ≤
        t * (ν * (((m : ℝ) + 1) ^ 2 / L ^ 2) * 2) := by
      rw [div_le_iff₀ (pow_pos hL 2)]
      calc 2 * t * ν * (m : ℝ)
          ≤ 2 * t * ν * ((m : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hm_sq (by positivity)
        _ = t * (ν * (((m : ℝ) + 1) ^ 2 / L ^ 2) * 2) * L ^ 2 := by
            have hLne : L ^ 2 ≠ 0 := (pow_pos hL 2).ne'
            field_simp
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left heig_ge_two (by positivity)) ht.le)
  have hlog_lt : Real.log B < c * (m : ℝ) := by
    have hdiv_lt : Real.log B / c < m := (le_max_right 1 (Real.log B / c)).trans_lt hm
    rwa [div_lt_iff₀ hc, mul_comm] at hdiv_lt
  exact hlog_lt.trans_le hprod

/-! #### Fair Classical Regularizers on the Same Mesh -/

/-- Orthogonal spectral low-pass cutoff projector $P_{k_\star}$ on $\mathbb{C}^{N_x}$, retaining
the DST-I modes with index $k < k_\star$ and annihilating higher modes. -/
noncomputable def spectralLowPassProj (N_x k_star : ℕ) : Matrix (Fin N_x) (Fin N_x) ℂ :=
  dstOneUnitary N_x *
    Matrix.diagonal (fun k : Fin N_x ↦ if k.1 < k_star then (1 : ℂ) else 0) *
    dstOneUnitary N_x

/-- Definitional unfolding of `Papers.arxiv_2605_17996.spectralLowPassProj`. -/
theorem spectralLowPassProj_def (N_x k_star : ℕ) :
    spectralLowPassProj N_x k_star =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k : Fin N_x ↦ if k.1 < k_star then (1 : ℂ) else 0) *
        dstOneUnitary N_x := rfl

/-- `spectralLowPassProj N_x k_star` is Hermitian. -/
theorem isHermitian_spectralLowPassProj (N_x k_star : ℕ) :
    (spectralLowPassProj N_x k_star).IsHermitian := by
  have hcast : (fun k : Fin N_x ↦ if k.1 < k_star then (1 : ℂ) else 0) =
      fun k : Fin N_x ↦ ((if k.1 < k_star then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    funext k; split_ifs <;> simp
  rw [spectralLowPassProj_def, hcast]
  exact isHermitian_dstOneUnitary_conj_diagonal N_x _

/-- `spectralLowPassProj N_x k_star` is idempotent ($P_{k_\star}^2 = P_{k_\star}$). -/
@[simp]
theorem spectralLowPassProj_mul_self (N_x k_star : ℕ) :
    spectralLowPassProj N_x k_star * spectralLowPassProj N_x k_star =
      spectralLowPassProj N_x k_star := by
  rw [spectralLowPassProj_def, dstOneUnitary_conj_mul_conj]
  congr 2
  exact congrArg Matrix.diagonal (funext fun k ↦ by split_ifs <;> ring)

/-- `spectralLowPassProj N_x k_star` acts as the identity on every retained low mode
$k < k_\star$. -/
theorem spectralLowPassProj_toEuclideanLin_dstModeVec_of_lt {N_x k_star : ℕ} {k : Fin N_x}
    (hk : k.1 < k_star) :
    (spectralLowPassProj N_x k_star).toEuclideanLin (dstModeVec N_x k) = dstModeVec N_x k := by
  rw [spectralLowPassProj_def, conj_dstOneUnitary_diagonal_dstModeVec]
  simp [hk]

/-- `spectralLowPassProj N_x k_star` annihilates every high mode $k \ge k_\star$. -/
theorem spectralLowPassProj_toEuclideanLin_dstModeVec_of_le {N_x k_star : ℕ} {k : Fin N_x}
    (hk : k_star ≤ k.1) :
    (spectralLowPassProj N_x k_star).toEuclideanLin (dstModeVec N_x k) = 0 := by
  have hnot : ¬ k.1 < k_star := not_lt.mpr hk
  rw [spectralLowPassProj_def, conj_dstOneUnitary_diagonal_dstModeVec]
  simp [hnot]

/-- Spectrally truncated backward-diffusion propagator retaining DST-I modes $k < k_\star$ and
filtering out higher modes. -/
noncomputable def spectralLowPassPropagator (ν : ℝ) (N_x k_star : ℕ) (h t : ℝ) :
    Matrix (Fin N_x) (Fin N_x) ℂ :=
  dstOneUnitary N_x *
    Matrix.diagonal (fun k : Fin N_x ↦
      if k.1 < k_star then (Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ) else 0) *
    dstOneUnitary N_x

/-- Definitional unfolding of `Papers.arxiv_2605_17996.spectralLowPassPropagator`. -/
theorem spectralLowPassPropagator_def (ν : ℝ) (N_x k_star : ℕ) (h t : ℝ) :
    spectralLowPassPropagator ν N_x k_star h t =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k : Fin N_x ↦
          if k.1 < k_star then (Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ) else 0) *
        dstOneUnitary N_x := rfl

@[simp, grind =]
theorem spectralLowPassPropagator_zero (ν : ℝ) (N_x k_star : ℕ) (h : ℝ) :
    spectralLowPassPropagator ν N_x k_star h 0 = spectralLowPassProj N_x k_star := by
  simp [spectralLowPassPropagator_def, spectralLowPassProj_def]

/-- `spectralLowPassPropagator` equals the low-pass projector composed with the exact backward
diffusion propagator $\exp(t A_h)$. -/
theorem spectralLowPassPropagator_eq_proj_mul_exp (ν : ℝ) (N_x k_star : ℕ) (h t : ℝ) :
    spectralLowPassPropagator ν N_x k_star h t =
      spectralLowPassProj N_x k_star * NormedSpace.exp (t • backwardDiffusionGen ν N_x h) := by
  rw [spectralLowPassPropagator_def, spectralLowPassProj_def, exp_smul_backwardDiffusionGen,
    dstOneUnitary_conj_mul_conj]
  congr 2
  exact congrArg Matrix.diagonal (funext fun k ↦ by split_ifs <;> ring)

/-- Exactness of `spectralLowPassPropagator` on low modes $k < k_\star$: its action coincides with
the unfiltered backward-diffusion flow `semidiscreteFlow`. -/
theorem spectralLowPassPropagator_toEuclideanLin_dstModeVec_of_lt (ν : ℝ) {N_x k_star : ℕ}
    (h t : ℝ) {k : Fin N_x} (hk : k.1 < k_star) :
    (spectralLowPassPropagator ν N_x k_star h t).toEuclideanLin (dstModeVec N_x k) =
      semidiscreteFlow (backwardDiffusionGen ν N_x h) (dstModeVec N_x k) t := by
  rw [spectralLowPassPropagator_def, conj_dstOneUnitary_diagonal_dstModeVec,
    semidiscreteFlow_backwardDiffusionGen_dstMode]
  simp [hk]

/-- High-frequency suppression of `spectralLowPassPropagator` on modes $k \ge k_\star$. -/
theorem spectralLowPassPropagator_toEuclideanLin_dstModeVec_of_le (ν : ℝ) {N_x k_star : ℕ}
    (h t : ℝ) {k : Fin N_x} (hk : k_star ≤ k.1) :
    (spectralLowPassPropagator ν N_x k_star h t).toEuclideanLin (dstModeVec N_x k) = 0 := by
  have hnot : ¬ k.1 < k_star := not_lt.mpr hk
  rw [spectralLowPassPropagator_def, conj_dstOneUnitary_diagonal_dstModeVec]
  simp [hnot]

/-- **Mesh-independent spectral-norm stability bound for the spectral low-pass propagator**:
for $\nu \ge 0$, $L > 0$, and $t \ge 0$ on uniform mesh $h = L / (N_x + 1)$,
$\lVert S_{k_\star}(t)\rVert_2 \le \exp(t \nu (k_\star \pi / L)^2)$ uniformly in $N_x$. -/
theorem norm_spectralLowPassPropagator_le {ν L t : ℝ} (hν : 0 ≤ ν) (hL : 0 < L) (ht : 0 ≤ t)
    (N_x k_star : ℕ) :
    ‖spectralLowPassPropagator ν N_x k_star (L / (N_x + 1 : ℝ)) t‖ ≤
      Real.exp (t * ν * ((k_star : ℝ) * Real.pi / L) ^ 2) := by
  have hU := dstOneUnitary_mem_unitaryGroup N_x
  rw [spectralLowPassPropagator_def, CStarRing.norm_mul_mem_unitary _ hU,
    CStarRing.norm_mem_unitary_mul _ hU, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun k ↦ ?_
  by_cases hk : k.1 < k_star
  · simp only [hk, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.exp_le_exp]
    let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N_x : ℝ) + 1))
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt_pi : θ < Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ (by positivity)]
      have hk_lt : (k.1 : ℝ) + 1 < (N_x : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).le
    have heig_le : Matrix.poissonTridiagEig N_x k ≤ 4 * θ ^ 2 := by
      rw [Matrix.poissonTridiagEig_def]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_pos (Real.sin_le hθ_pos.le) 2)
        (by norm_num)
    have hscale_eq :
        (L / ((N_x : ℝ) + 1))⁻¹ ^ 2 * (4 * θ ^ 2) = ((k.1 + 1 : ℝ) * Real.pi / L) ^ 2 := by
      dsimp [θ]
      have hN_ne : (N_x : ℝ) + 1 ≠ 0 := by positivity
      have hL_ne : L ≠ 0 := hL.ne'
      field_simp; ring
    have hk_le : (k.1 + 1 : ℝ) ≤ k_star := by exact_mod_cast Nat.succ_le_of_lt hk
    have hfreq_le : ((k.1 + 1 : ℝ) * Real.pi / L) ^ 2 ≤ ((k_star : ℝ) * Real.pi / L) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le Real.pi_pos.le) hL.le) 2
    have hmode_le :
        (L / ((N_x : ℝ) + 1))⁻¹ ^ 2 * Matrix.poissonTridiagEig N_x k ≤
          ((k_star : ℝ) * Real.pi / L) ^ 2 :=
      (mul_le_mul_of_nonneg_left heig_le (sq_nonneg _)).trans (hscale_eq.le.trans hfreq_le)
    rw [backwardDiffusionEig_def]
    calc t * (ν * (L / ((N_x : ℝ) + 1))⁻¹ ^ 2 * Matrix.poissonTridiagEig N_x k)
        = (t * ν) * ((L / ((N_x : ℝ) + 1))⁻¹ ^ 2 * Matrix.poissonTridiagEig N_x k) := by ring
      _ ≤ (t * ν) * ((k_star : ℝ) * Real.pi / L) ^ 2 :=
          mul_le_mul_of_nonneg_left hmode_le (mul_nonneg ht hν)
  · simp only [hk, ↓reduceIte, norm_zero]
    exact Real.exp_nonneg _

/-- Tikhonov-stabilized backward filter $(I + \alpha A_h)^{-1}$ penalizing high-frequency energy in
$\mathrm{Ran}(D_h)$ with ridge parameter $\alpha \ge 0$. -/
noncomputable def tikhonovBackwardFilter (ν α : ℝ) (N_x : ℕ) (h : ℝ) :
    Matrix (Fin N_x) (Fin N_x) ℂ :=
  (1 + (α : ℂ) • backwardDiffusionGen ν N_x h)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2605_17996.tikhonovBackwardFilter`. -/
theorem tikhonovBackwardFilter_def (ν α : ℝ) (N_x : ℕ) (h : ℝ) :
    tikhonovBackwardFilter ν α N_x h = (1 + (α : ℂ) • backwardDiffusionGen ν N_x h)⁻¹ := rfl

private lemma one_add_smul_backwardDiffusionGen_eq_dstOneUnitary_mul_diagonal
    (ν α : ℝ) (N_x : ℕ) (h : ℝ) :
    1 + (α : ℂ) • backwardDiffusionGen ν N_x h =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k ↦ ((1 + α * backwardDiffusionEig ν N_x h k : ℝ) : ℂ)) *
        dstOneUnitary N_x := by
  have hone : (1 : Matrix (Fin N_x) (Fin N_x) ℂ) =
      dstOneUnitary N_x * Matrix.diagonal (fun _ : Fin N_x ↦ (1 : ℂ)) * dstOneUnitary N_x := by
    rw [Matrix.diagonal_one, Matrix.mul_one, dstOneUnitary_mul_self]
  conv_lhs => rw [hone, backwardDiffusionGen_eq_dstOneUnitary_mul_diagonal]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul, ← Matrix.add_mul,
    ← Matrix.mul_add]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

private lemma one_add_smul_backwardDiffusionGen_mul_spectralInv
    {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) (N_x : ℕ) (h : ℝ) :
    (1 + (α : ℂ) • backwardDiffusionGen ν N_x h) *
      (dstOneUnitary N_x *
        Matrix.diagonal (fun k ↦ (((1 + α * backwardDiffusionEig ν N_x h k)⁻¹ : ℝ) : ℂ)) *
        dstOneUnitary N_x) = 1 := by
  rw [one_add_smul_backwardDiffusionGen_eq_dstOneUnitary_mul_diagonal, dstOneUnitary_conj_mul_conj]
  have hdiag : (fun k : Fin N_x ↦
      ((1 + α * backwardDiffusionEig ν N_x h k : ℝ) : ℂ) *
        (((1 + α * backwardDiffusionEig ν N_x h k)⁻¹ : ℝ) : ℂ)) = fun _ ↦ 1 := by
    funext k
    have hpos : 0 < 1 + α * backwardDiffusionEig ν N_x h k := by
      linarith [mul_nonneg hα (backwardDiffusionEig_nonneg hν N_x h k)]
    exact_mod_cast mul_inv_cancel₀ hpos.ne'
  rw [hdiag, Matrix.diagonal_one, Matrix.mul_one, dstOneUnitary_mul_self]

/-- Exact DST-I spectral diagonalization of `tikhonovBackwardFilter ν α N_x h` for $\nu \ge 0$ and
$\alpha \ge 0$. -/
theorem tikhonovBackwardFilter_eq_dstOneUnitary_mul_diagonal {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α)
    (N_x : ℕ) (h : ℝ) :
    tikhonovBackwardFilter ν α N_x h =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k ↦ (((1 + α * backwardDiffusionEig ν N_x h k)⁻¹ : ℝ) : ℂ)) *
        dstOneUnitary N_x :=
  Matrix.inv_eq_right_inv (one_add_smul_backwardDiffusionGen_mul_spectralInv hν hα N_x h)

/-- Right-inverse identity $(I + \alpha A_h) (I + \alpha A_h)^{-1} = I$ for $\nu \ge 0$,
$\alpha \ge 0$. -/
theorem mul_tikhonovBackwardFilter {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) (N_x : ℕ) (h : ℝ) :
    (1 + (α : ℂ) • backwardDiffusionGen ν N_x h) * tikhonovBackwardFilter ν α N_x h = 1 := by
  rw [tikhonovBackwardFilter_eq_dstOneUnitary_mul_diagonal hν hα]
  exact one_add_smul_backwardDiffusionGen_mul_spectralInv hν hα N_x h

/-- Left-inverse identity $(I + \alpha A_h)^{-1} (I + \alpha A_h) = I$ for $\nu \ge 0$,
$\alpha \ge 0$. -/
theorem tikhonovBackwardFilter_mul {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) (N_x : ℕ) (h : ℝ) :
    tikhonovBackwardFilter ν α N_x h * (1 + (α : ℂ) • backwardDiffusionGen ν N_x h) = 1 :=
  mul_eq_one_comm.mp (mul_tikhonovBackwardFilter hν hα N_x h)

/-- `tikhonovBackwardFilter ν α N_x h` is invertible (`IsUnit`) whenever $\nu \ge 0$ and
$\alpha \ge 0$. -/
theorem isUnit_tikhonovBackwardFilter {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) (N_x : ℕ) (h : ℝ) :
    IsUnit (tikhonovBackwardFilter ν α N_x h) :=
  ⟨⟨tikhonovBackwardFilter ν α N_x h, 1 + (α : ℂ) • backwardDiffusionGen ν N_x h,
    tikhonovBackwardFilter_mul hν hα N_x h, mul_tikhonovBackwardFilter hν hα N_x h⟩, rfl⟩

/-- `tikhonovBackwardFilter ν α N_x h` is Hermitian positive definite whenever $\nu \ge 0$ and
$\alpha \ge 0$. -/
theorem posDef_tikhonovBackwardFilter {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) (N_x : ℕ) (h : ℝ) :
    (tikhonovBackwardFilter ν α N_x h).PosDef := by
  rw [tikhonovBackwardFilter_eq_dstOneUnitary_mul_diagonal hν hα]
  refine posDef_dstOneUnitary_conj_diagonal N_x fun k ↦ inv_pos.mpr ?_
  linarith [mul_nonneg hα (backwardDiffusionEig_nonneg hν N_x h k)]

/-- **Uniform spectral contraction of the Tikhonov backward filter**:
for all $\nu \ge 0$, $\alpha \ge 0$, $N_x$, and $h$,
$\lVert (I + \alpha A_h)^{-1}\rVert_2 \le 1$. -/
theorem norm_tikhonovBackwardFilter_le_one {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) (N_x : ℕ)
    (h : ℝ) : ‖tikhonovBackwardFilter ν α N_x h‖ ≤ 1 := by
  have hU := dstOneUnitary_mem_unitaryGroup N_x
  rw [tikhonovBackwardFilter_eq_dstOneUnitary_mul_diagonal hν hα,
    CStarRing.norm_mul_mem_unitary _ hU, CStarRing.norm_mem_unitary_mul _ hU,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
  have hge1 : 1 ≤ 1 + α * backwardDiffusionEig ν N_x h k := by
    linarith [mul_nonneg hα (backwardDiffusionEig_nonneg hν N_x h k)]
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ hge1

end BackwardDiffusion1D

/-! ### 3. Lift–Recovery Realization and Concrete Fourier Schrödingerization -/

section LiftRecoveryInterface

/-- Initial lifted state $\Psi_0 = J u_0 \in \mathbb{C}^M$ obtained by applying the injection matrix
$J \in \mathbb{C}^{M \times N}$ to the physical initial condition $u_0 \in \mathbb{C}^N$. -/
noncomputable def liftedInitialState {N M : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix M N ℂ) (u₀ : EuclideanSpace ℂ N) : EuclideanSpace ℂ M :=
  J.toEuclideanLin u₀

/-- Definitional unfolding of `Papers.arxiv_2605_17996.liftedInitialState`. -/
theorem liftedInitialState_def {N M : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix M N ℂ) (u₀ : EuclideanSpace ℂ N) :
    liftedInitialState J u₀ = J.toEuclideanLin u₀ := rfl

@[simp, grind =]
theorem ofLp_liftedInitialState {N M : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix M N ℂ) (u₀ : EuclideanSpace ℂ N) :
    (liftedInitialState J u₀).ofLp = J *ᵥ u₀.ofLp := rfl

@[simp, grind =]
theorem liftedInitialState_zero {N M : Type*} [Fintype N] [DecidableEq N] (J : Matrix M N ℂ) :
    liftedInitialState J 0 = 0 := by simp [liftedInitialState_def]

/-- Full lifted Schrödinger trajectory $\Psi(t) = e^{-i t H} \Psi_0 \in \mathbb{C}^M$ generated by
a matrix $H \in \mathbb{C}^{M \times M}$. -/
noncomputable def liftedState {M : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (t : ℝ) : EuclideanSpace ℂ M :=
  (NormedSpace.exp ((-Complex.I * t) • H)).toEuclideanLin Ψ₀

/-- Definitional unfolding of `Papers.arxiv_2605_17996.liftedState`. -/
theorem liftedState_def {M : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (t : ℝ) :
    liftedState H Ψ₀ t = (NormedSpace.exp ((-Complex.I * t) • H)).toEuclideanLin Ψ₀ := rfl

@[simp, grind =]
theorem ofLp_liftedState {M : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (t : ℝ) :
    (liftedState H Ψ₀ t).ofLp = NormedSpace.exp ((-Complex.I * t) • H) *ᵥ Ψ₀.ofLp := rfl

@[simp, grind =]
theorem liftedState_zero {M : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) :
    liftedState H Ψ₀ 0 = Ψ₀ := by simp [liftedState_def]

/-- `liftedState H Ψ₀` agrees with `semidiscreteFlow ((-Complex.I) • H) Ψ₀`. -/
theorem liftedState_eq_semidiscreteFlow {M : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (t : ℝ) :
    liftedState H Ψ₀ t = semidiscreteFlow ((-Complex.I) • H) Ψ₀ t := by
  rw [liftedState_def, semidiscreteFlow_def, ← Complex.coe_smul t, smul_smul, mul_comm]

/-- `liftedState H Ψ₀` solves the Schrödinger equation $\dot\Psi(t) = -i H \Psi(t)$ for all
$t \in \mathbb{R}$. -/
theorem hasDerivAt_liftedState {M : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (t : ℝ) :
    HasDerivAt (liftedState H Ψ₀)
      ((-Complex.I) • H.toEuclideanLin (liftedState H Ψ₀ t)) t := by
  have hfun : liftedState H Ψ₀ = semidiscreteFlow ((-Complex.I) • H) Ψ₀ :=
    funext (liftedState_eq_semidiscreteFlow H Ψ₀)
  rw [hfun]
  simpa only [← liftedState_eq_semidiscreteFlow, map_smul, LinearMap.smul_apply] using
    hasDerivAt_semidiscreteFlow ((-Complex.I) • H) Ψ₀ t

/-- For Hermitian $H$, the Schrödinger propagator $\exp(-i t H)$ belongs to the unitary group
$\mathrm{U}(M)$. -/
theorem exp_neg_I_mul_smul_mem_unitaryGroup {M : Type*} [Fintype M] [DecidableEq M]
    {H : Matrix M M ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * t) • H) ∈ Matrix.unitaryGroup M ℂ := by
  have hconj : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ =
      NormedSpace.exp (-((-Complex.I * (t : ℂ)) • H)) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 1
    have hstar : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by simp
    rw [hstar, neg_smul]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hconj, Matrix.exp_neg_mul_exp]

/-- For Hermitian $H$, the lifted Schrödinger evolution preserves the Euclidean norm:
$\lVert \Psi(t)\rVert_2 = \lVert \Psi_0\rVert_2$ for all $t \in \mathbb{R}$. -/
theorem norm_liftedState_eq {M : Type*} [Fintype M] [DecidableEq M]
    {H : Matrix M M ℂ} (hH : H.IsHermitian) (Ψ₀ : EuclideanSpace ℂ M) (t : ℝ) :
    ‖liftedState H Ψ₀ t‖ = ‖Ψ₀‖ := by
  let U : Matrix M M ℂ := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (exp_neg_I_mul_smul_mem_unitaryGroup hH t)
  have hsum_norm : ∀ v : EuclideanSpace ℂ M,
      ((‖v‖ ^ 2 : ℝ) : ℂ) = star v.ofLp ⬝ᵥ v.ofLp := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, Complex.ofReal_pow]; rfl
  have hdot : star (liftedState H Ψ₀ t).ofLp ⬝ᵥ (liftedState H Ψ₀ t).ofLp =
      star Ψ₀.ofLp ⬝ᵥ Ψ₀.ofLp := by
    change star (U *ᵥ Ψ₀.ofLp) ⬝ᵥ (U *ᵥ Ψ₀.ofLp) = star Ψ₀.ofLp ⬝ᵥ Ψ₀.ofLp
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_mul,
      Matrix.one_mulVec]
  have hsq : ‖liftedState H Ψ₀ t‖ ^ 2 = ‖Ψ₀‖ ^ 2 :=
    Complex.ofReal_inj.mp (by rw [hsum_norm, hsum_norm, hdot])
  nlinarith [norm_nonneg (liftedState H Ψ₀ t), norm_nonneg Ψ₀]

/-- **Lift–recovery realization interface** (Assumption 1): a Hermitian lifted Hamiltonian
$H \in \mathbb{C}^{M \times M}$, an injective lifting map $J \in \mathbb{C}^{M \times N}$, and a
recovery matrix $R \in \mathbb{C}^{N \times M}$ approximate the target semidiscrete trajectory
$u_h$ on $[0, T]$ within lift error $\varepsilon_{\mathrm{lift}}(t)$. -/
def IsLiftRealization {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (u_h : ℝ → EuclideanSpace ℂ N) (u₀ : EuclideanSpace ℂ N)
    (H : Matrix M M ℂ) (J : Matrix M N ℂ) (R : Matrix N M ℂ) (T : ℝ) (ε_lift : ℝ → ℝ) : Prop :=
  H.IsHermitian ∧ Function.Injective J.mulVec ∧
    ∀ t ∈ Set.Icc 0 T,
      ‖u_h t - R.toEuclideanLin (liftedState H (liftedInitialState J u₀) t)‖ ≤ ε_lift t

/-- Definitional unfolding of `Papers.arxiv_2605_17996.IsLiftRealization`. -/
theorem isLiftRealization_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (u_h : ℝ → EuclideanSpace ℂ N) (u₀ : EuclideanSpace ℂ N)
    (H : Matrix M M ℂ) (J : Matrix M N ℂ) (R : Matrix N M ℂ) (T : ℝ) (ε_lift : ℝ → ℝ) :
    IsLiftRealization u_h u₀ H J R T ε_lift =
      (H.IsHermitian ∧ Function.Injective J.mulVec ∧ ∀ t ∈ Set.Icc 0 T,
        ‖u_h t - R.toEuclideanLin (liftedState H (liftedInitialState J u₀) t)‖ ≤ ε_lift t) := rfl

@[simp, grind =]
theorem isLiftRealization_iff {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (u_h : ℝ → EuclideanSpace ℂ N) (u₀ : EuclideanSpace ℂ N)
    (H : Matrix M M ℂ) (J : Matrix M N ℂ) (R : Matrix N M ℂ) (T : ℝ) (ε_lift : ℝ → ℝ) :
    IsLiftRealization u_h u₀ H J R T ε_lift ↔
      H.IsHermitian ∧ Function.Injective J.mulVec ∧ ∀ t ∈ Set.Icc 0 T,
        ‖u_h t - R.toEuclideanLin (liftedState H (liftedInitialState J u₀) t)‖ ≤ ε_lift t :=
  Iff.rfl

end LiftRecoveryInterface

section FourierSchrodingerization

/-- Warped-phase Fourier-mode lifted Hamiltonian $H = -A_h \otimes \mathrm{diag}(\xi)$ on
$\mathrm{Fin}\,N \times \mathrm{Fin}\,Q$ for $A_h \in \mathbb{C}^{N \times N}$ and auxiliary Fourier
wavenumbers $\xi : \mathrm{Fin}\,Q \to \mathbb{R}$. -/
noncomputable def fourierLiftHamiltonian {N Q : ℕ}
    (A_h : Matrix (Fin N) (Fin N) ℂ) (ξ : Fin Q → ℝ) :
    Matrix (Fin N × Fin Q) (Fin N × Fin Q) ℂ :=
  -A_h ⊗ₖ Matrix.diagonal (fun q ↦ (ξ q : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2605_17996.fourierLiftHamiltonian`. -/
theorem fourierLiftHamiltonian_def {N Q : ℕ}
    (A_h : Matrix (Fin N) (Fin N) ℂ) (ξ : Fin Q → ℝ) :
    fourierLiftHamiltonian A_h ξ = -A_h ⊗ₖ Matrix.diagonal (fun q ↦ (ξ q : ℂ)) := rfl

@[simp, grind =]
theorem fourierLiftHamiltonian_apply {N Q : ℕ}
    (A_h : Matrix (Fin N) (Fin N) ℂ) (ξ : Fin Q → ℝ) (iq jq : Fin N × Fin Q) :
    fourierLiftHamiltonian A_h ξ iq jq =
      if iq.2 = jq.2 then -A_h iq.1 jq.1 * (ξ iq.2 : ℂ) else 0 := by
  rcases iq with ⟨i, q⟩; rcases jq with ⟨j, q'⟩
  by_cases hq : q = q'
  · subst hq; simp [fourierLiftHamiltonian_def]
  · simp [fourierLiftHamiltonian_def, hq]

/-- `fourierLiftHamiltonian A_h ξ` is Hermitian whenever $A_h$ is Hermitian. -/
theorem isHermitian_fourierLiftHamiltonian {N Q : ℕ}
    {A_h : Matrix (Fin N) (Fin N) ℂ} (hA : A_h.IsHermitian) (ξ : Fin Q → ℝ) :
    (fourierLiftHamiltonian A_h ξ).IsHermitian := by
  rw [fourierLiftHamiltonian_def]
  have hξ : (Matrix.diagonal (fun q : Fin Q ↦ (ξ q : ℂ))).IsHermitian := by
    refine Matrix.IsHermitian.ext fun q q' ↦ ?_
    by_cases hq : q = q'
    · subst hq; simp
    · simp [Matrix.diagonal_apply_ne _ hq, Matrix.diagonal_apply_ne _ (Ne.symm hq)]
  exact (hA.kronecker hξ).neg

/-- Auxiliary-mode tensor injection matrix
$J = I_N \otimes \psi \in \mathbb{C}^{(N \times Q) \times N}$ mapping $u \in \mathbb{C}^N$ to
$(i, q) \mapsto \psi_q u_i$. -/
def fourierLiftInject (N : ℕ) {Q : ℕ} (ψ : Fin Q → ℂ) :
    Matrix (Fin N × Fin Q) (Fin N) ℂ :=
  Matrix.of fun (i, q) j ↦ if i = j then ψ q else 0

/-- Definitional unfolding of `Papers.arxiv_2605_17996.fourierLiftInject`. -/
theorem fourierLiftInject_def (N : ℕ) {Q : ℕ} (ψ : Fin Q → ℂ) :
    fourierLiftInject N ψ = Matrix.of fun (i, q) j ↦ if i = j then ψ q else 0 := rfl

@[simp, grind =]
theorem fourierLiftInject_apply (N : ℕ) {Q : ℕ} (ψ : Fin Q → ℂ) (iq : Fin N × Fin Q)
    (j : Fin N) : fourierLiftInject N ψ iq j = if iq.1 = j then ψ iq.2 else 0 := rfl

@[simp, grind =]
theorem fourierLiftInject_mulVec (N : ℕ) {Q : ℕ} (ψ : Fin Q → ℂ) (u : Fin N → ℂ)
    (iq : Fin N × Fin Q) : (fourierLiftInject N ψ *ᵥ u) iq = ψ iq.2 * u iq.1 := by
  rcases iq with ⟨i, q⟩; simp [Matrix.mulVec, dotProduct]

/-- `fourierLiftInject N ψ` has injective matrix-vector multiplication whenever $\psi \neq 0$. -/
theorem injective_fourierLiftInject (N : ℕ) {Q : ℕ} {ψ : Fin Q → ℂ} (hψ : ψ ≠ 0) :
    Function.Injective (fourierLiftInject N ψ).mulVec := by
  obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hψ
  intro u v huv; ext i
  have hi := congrFun huv (i, q₀)
  simp only [fourierLiftInject_mulVec] at hi
  exact mul_left_cancel₀ hq₀ hi

/-- Auxiliary-mode Fourier quadrature recovery matrix
$R = I_N \otimes r^\dagger \in \mathbb{C}^{N \times (N \times Q)}$ with entries
$R_{i, (j, q)} = \delta_{i, j} \overline{r_q}$. -/
def fourierLiftRecover (N : ℕ) {Q : ℕ} (r : Fin Q → ℂ) :
    Matrix (Fin N) (Fin N × Fin Q) ℂ :=
  Matrix.of fun i (j, q) ↦ if i = j then star (r q) else 0

/-- Definitional unfolding of `Papers.arxiv_2605_17996.fourierLiftRecover`. -/
theorem fourierLiftRecover_def (N : ℕ) {Q : ℕ} (r : Fin Q → ℂ) :
    fourierLiftRecover N r = Matrix.of fun i (j, q) ↦ if i = j then star (r q) else 0 := rfl

@[simp, grind =]
theorem fourierLiftRecover_apply (N : ℕ) {Q : ℕ} (r : Fin Q → ℂ) (i : Fin N)
    (jq : Fin N × Fin Q) :
    fourierLiftRecover N r i jq = if i = jq.1 then star (r jq.2) else 0 := rfl

/-- Block-diagonal decoupling of the Schrödinger propagator of `fourierLiftHamiltonian A_h ξ`
across auxiliary Fourier modes $q \in \mathrm{Fin}\,Q$. -/
theorem exp_neg_I_mul_smul_fourierLiftHamiltonian {N Q : ℕ}
    (A_h : Matrix (Fin N) (Fin N) ℂ) (ξ : Fin Q → ℝ) (t : ℝ) (iq jq : Fin N × Fin Q) :
    NormedSpace.exp ((-Complex.I * t) • fourierLiftHamiltonian A_h ξ) iq jq =
      if iq.2 = jq.2 then
        NormedSpace.exp ((Complex.I * (t * ξ iq.2)) • A_h) iq.1 jq.1
      else 0 := by
  let B : Matrix (Fin N × Fin Q) (Fin N × Fin Q) ℂ :=
    (-Complex.I * (t : ℂ)) • fourierLiftHamiltonian A_h ξ
  have hB_entry : ∀ (i j : Fin N) (q q' : Fin Q),
      B (i, q) (j, q') =
        if q = q' then (((Complex.I * (t * ξ q)) • A_h) i j) else 0 := fun i j q q' ↦ by
    dsimp [B]
    by_cases hq : q = q'
    · subst hq
      rw [fourierLiftHamiltonian_apply]
      simp only [↓reduceIte]; ring
    · simp [fourierLiftHamiltonian_apply, hq]
  have hpow : ∀ (k : ℕ) (i j : Fin N) (q q' : Fin Q),
      (B ^ k) (i, q) (j, q') =
        if q = q' then (((Complex.I * (t * ξ q)) • A_h) ^ k) i j else 0 := by
    intro k
    induction k with
    | zero =>
      intro i j q q'; rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
      by_cases hq : q = q'
      · subst hq; simp
      · simp [hq]
    | succ k ih =>
      intro i j q q'; rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]; simp_rw [ih, hB_entry]
      by_cases hq : q = q'
      · subst hq; simp only [↓reduceIte, pow_succ, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_eq_single q]
        · simp
        · intro q'' _ hne; simp [hne, Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ q)).elim
      · simp only [hq, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q'' _ ↦ ?_
        by_cases h1 : q = q''
        · subst h1; simp [hq]
        · simp [h1]
  rcases iq with ⟨i, q⟩; rcases jq with ⟨j, q'⟩
  change NormedSpace.exp B (i, q) (j, q') = _
  by_cases hq : q = q'
  · subst hq; simp only [↓reduceIte]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq B ((Complex.I * (t * ξ q)) • A_h)
      (i, q) (j, q) i j fun k ↦ by simp only [hpow k i j q q, ↓reduceIte]
  · simp only [hq, ↓reduceIte]
    have hzero : ∀ k : ℕ, (k.factorial⁻¹ : ℚ) • (B ^ k) (i, q) (j, q') = 0 := fun k ↦ by
      simp only [hpow k i j q q', hq, ↓reduceIte, smul_zero]
    have hsum := Matrix.exp_series_hasSum_exp_apply B (i, q) (j, q')
    have hsum0 : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (NormedSpace.exp B (i, q) (j, q')) := by
      simpa only [hzero] using hsum
    exact hsum0.unique hasSum_zero

/-- **Exact Fourier quadrature recovery formula** for the warped-phase Schrödingerized lift:
$R e^{-i t H} J u_0 = \bigl(\sum_{q=1}^Q \overline{r_q} \psi_q e^{i t \xi_q A_h}\bigr) u_0$. -/
theorem fourierLiftRecover_liftedState_eq {N Q : ℕ}
    (A_h : Matrix (Fin N) (Fin N) ℂ) (ξ : Fin Q → ℝ) (ψ r : Fin Q → ℂ)
    (u₀ : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    (fourierLiftRecover N r).toEuclideanLin
      (liftedState (fourierLiftHamiltonian A_h ξ)
        (liftedInitialState (fourierLiftInject N ψ) u₀) t) =
      (∑ q : Fin Q, (star (r q) * ψ q) •
        NormedSpace.exp ((Complex.I * (t * ξ q)) • A_h)).toEuclideanLin u₀ := by
  ext i
  rw [ofLp_toEuclideanLin, ofLp_toEuclideanLin, ofLp_liftedState, ofLp_liftedInitialState]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, fourierLiftRecover_apply,
    exp_neg_I_mul_smul_fourierLiftHamiltonian, fourierLiftInject_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hinj : ∀ (j : Fin N) (q' : Fin Q),
      (∑ k : Fin N, (if j = k then ψ q' else 0) * u₀.ofLp k) = ψ q' * u₀.ofLp j := fun j q' ↦ by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  simp_rw [hinj]
  have hlhs :
      (∑ l : Fin N, ∑ q : Fin Q,
        (if i = l then star (r q) else 0) *
          (∑ j : Fin N, ∑ q' : Fin Q,
            (if q = q' then NormedSpace.exp ((Complex.I * (t * ξ q)) • A_h) l j else 0) *
              (ψ q' * u₀.ofLp j))) =
      ∑ q : Fin Q, ∑ j : Fin N,
        star (r q) * ψ q * NormedSpace.exp ((Complex.I * (t * ξ q)) • A_h) i j * u₀.ofLp j := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte]; ring
      · intro q' _ hne; simp [Ne.symm hne]
      · intro hmem; exact (hmem (Finset.mem_univ q)).elim
    · intro l _ hne; simp [Ne.symm hne]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  rw [hlhs, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

/-- Exact DST-I modal Fourier-quadrature lift error bound for `backwardDiffusionGen ν N_x h`:
$\varepsilon_{\mathrm{lift}}(t) = \max_{k} \bigl|e^{t \lambda_k} - \sum_q \overline{r_q}\psi_q
e^{i t \xi_q \lambda_k}\bigr| \, \lVert u_0\rVert_2$. -/
noncomputable def fourierModalLiftError (ν : ℝ) (N_x : ℕ) (h : ℝ) {Q : ℕ}
    (ξ : Fin Q → ℝ) (ψ r : Fin Q → ℂ) (u₀ : EuclideanSpace ℂ (Fin N_x)) (t : ℝ) : ℝ :=
  ‖fun k : Fin N_x ↦
    (Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ) -
      ∑ q : Fin Q, (star (r q) * ψ q) *
        Complex.exp (Complex.I * (t * ξ q * backwardDiffusionEig ν N_x h k))‖ * ‖u₀‖

/-- Definitional unfolding of `Papers.arxiv_2605_17996.fourierModalLiftError`. -/
theorem fourierModalLiftError_def (ν : ℝ) (N_x : ℕ) (h : ℝ) {Q : ℕ}
    (ξ : Fin Q → ℝ) (ψ r : Fin Q → ℂ) (u₀ : EuclideanSpace ℂ (Fin N_x)) (t : ℝ) :
    fourierModalLiftError ν N_x h ξ ψ r u₀ t =
      ‖fun k : Fin N_x ↦
        (Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ) -
          ∑ q : Fin Q, (star (r q) * ψ q) *
            Complex.exp (Complex.I * (t * ξ q * backwardDiffusionEig ν N_x h k))‖ * ‖u₀‖ := rfl

private lemma backwardDiffusion_exp_sub_fourierSum_eq_dstOneUnitary_mul_diagonal
    (ν : ℝ) (N_x : ℕ) (h : ℝ) {Q : ℕ} (ξ : Fin Q → ℝ) (ψ r : Fin Q → ℂ) (t : ℝ) :
    NormedSpace.exp (t • backwardDiffusionGen ν N_x h) -
      ∑ q : Fin Q, (star (r q) * ψ q) •
        NormedSpace.exp ((Complex.I * (t * ξ q)) • backwardDiffusionGen ν N_x h) =
    dstOneUnitary N_x *
      Matrix.diagonal (fun k : Fin N_x ↦
        (Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ) -
          ∑ q : Fin Q, (star (r q) * ψ q) *
            Complex.exp (Complex.I * (t * ξ q * backwardDiffusionEig ν N_x h k))) *
      dstOneUnitary N_x := by
  have hterm : ∀ q : Fin Q,
      (star (r q) * ψ q) •
        NormedSpace.exp ((Complex.I * (t * ξ q)) • backwardDiffusionGen ν N_x h) =
      dstOneUnitary N_x *
        Matrix.diagonal (fun k : Fin N_x ↦
          (star (r q) * ψ q) *
            Complex.exp (Complex.I * (t * ξ q * backwardDiffusionEig ν N_x h k))) *
        dstOneUnitary N_x := fun q ↦ by
    rw [exp_complex_smul_backwardDiffusionGen, ← smul_mul_assoc, ← mul_smul_comm,
      ← Matrix.diagonal_smul]
    congr 2
    refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul]; ring_nf
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [exp_smul_backwardDiffusionGen, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hij]

/-- On the $k$-th DST-I eigenmode `dstModeVec N_x k`, the Euclidean recovery discrepancy equals the
exact scalar Fourier quadrature error for $\lambda_k$. -/
theorem norm_sub_fourierLift_dstModeVec (ν : ℝ) (N_x : ℕ) (h : ℝ) {Q : ℕ}
    (ξ : Fin Q → ℝ) (ψ r : Fin Q → ℂ) (k : Fin N_x) (t : ℝ) :
    ‖semidiscreteFlow (backwardDiffusionGen ν N_x h) (dstModeVec N_x k) t -
        (fourierLiftRecover N_x r).toEuclideanLin
          (liftedState (fourierLiftHamiltonian (backwardDiffusionGen ν N_x h) ξ)
            (liftedInitialState (fourierLiftInject N_x ψ) (dstModeVec N_x k)) t)‖ =
      ‖(Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ) -
        ∑ q : Fin Q, (star (r q) * ψ q) *
          Complex.exp (Complex.I * (t * ξ q * backwardDiffusionEig ν N_x h k))‖ := by
  rw [semidiscreteFlow_def, fourierLiftRecover_liftedState_eq]
  have hdiff :
      (NormedSpace.exp (t • backwardDiffusionGen ν N_x h)).toEuclideanLin (dstModeVec N_x k) -
        (∑ q : Fin Q, (star (r q) * ψ q) •
          NormedSpace.exp ((Complex.I * (t * ξ q)) • backwardDiffusionGen ν N_x h)).toEuclideanLin
          (dstModeVec N_x k) =
      ((Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ) -
        ∑ q : Fin Q, (star (r q) * ψ q) *
          Complex.exp (Complex.I * (t * ξ q * backwardDiffusionEig ν N_x h k))) •
        dstModeVec N_x k := by
    rw [← LinearMap.sub_apply, ← map_sub,
      backwardDiffusion_exp_sub_fourierSum_eq_dstOneUnitary_mul_diagonal]
    exact conj_dstOneUnitary_diagonal_dstModeVec N_x _ k
  rw [hdiff, norm_smul, norm_dstModeVec, mul_one]

/-- **Explicit Fourier Schrödingerization `IsLiftRealization` for 1D backward diffusion**:
for any $\nu, h, T \in \mathbb{R}$, grid size $N_x$, Fourier wavenumbers $\xi : \mathrm{Fin}\,Q \to
\mathbb{R}$, nonzero auxiliary profile $\psi : \mathrm{Fin}\,Q \to \mathbb{C}$, recovery weights
$r : \mathrm{Fin}\,Q \to \mathbb{C}$, and initial state $u_0 \in \mathbb{C}^{N_x}$, the Kronecker
Hamiltonian `fourierLiftHamiltonian (backwardDiffusionGen ν N_x h) ξ` satisfies `IsLiftRealization`
with modal quadrature error `fourierModalLiftError ν N_x h ξ ψ r u₀`. -/
theorem isLiftRealization_backwardDiffusion_fourierLift (ν : ℝ) (N_x : ℕ) (h : ℝ) {Q : ℕ}
    (ξ : Fin Q → ℝ) {ψ : Fin Q → ℂ} (hψ : ψ ≠ 0) (r : Fin Q → ℂ)
    (u₀ : EuclideanSpace ℂ (Fin N_x)) (T : ℝ) :
    IsLiftRealization (semidiscreteFlow (backwardDiffusionGen ν N_x h) u₀) u₀
      (fourierLiftHamiltonian (backwardDiffusionGen ν N_x h) ξ) (fourierLiftInject N_x ψ)
      (fourierLiftRecover N_x r) T (fourierModalLiftError ν N_x h ξ ψ r u₀) := by
  refine ⟨isHermitian_fourierLiftHamiltonian (isHermitian_backwardDiffusionGen ν N_x h) ξ,
    injective_fourierLiftInject N_x hψ, fun t _ ↦ ?_⟩
  rw [semidiscreteFlow_def, fourierLiftRecover_liftedState_eq]
  let E : Matrix (Fin N_x) (Fin N_x) ℂ :=
    NormedSpace.exp (t • backwardDiffusionGen ν N_x h) -
      ∑ q : Fin Q, (star (r q) * ψ q) •
        NormedSpace.exp ((Complex.I * (t * ξ q)) • backwardDiffusionGen ν N_x h)
  have hvec :
      (NormedSpace.exp (t • backwardDiffusionGen ν N_x h)).toEuclideanLin u₀ -
        (∑ q : Fin Q, (star (r q) * ψ q) •
          NormedSpace.exp ((Complex.I * (t * ξ q)) • backwardDiffusionGen ν N_x h)).toEuclideanLin
          u₀ = E.toEuclideanLin u₀ := by rw [← LinearMap.sub_apply, ← map_sub]
  rw [hvec]
  have hle : ‖E.toEuclideanLin u₀‖ ≤ ‖E‖ * ‖u₀‖ := E.l2_opNorm_mulVec u₀
  have hU := dstOneUnitary_mem_unitaryGroup N_x
  have hE_eq := backwardDiffusion_exp_sub_fourierSum_eq_dstOneUnitary_mul_diagonal ν N_x h ξ ψ r t
  have hnormE : ‖E‖ = ‖fun k : Fin N_x ↦ (Real.exp (t * backwardDiffusionEig ν N_x h k) : ℂ) -
      ∑ q : Fin Q, (star (r q) * ψ q) *
        Complex.exp (Complex.I * (t * ξ q * backwardDiffusionEig ν N_x h k))‖ := by
    change ‖NormedSpace.exp (t • backwardDiffusionGen ν N_x h) - ∑ q : Fin Q, (star (r q) * ψ q) •
      NormedSpace.exp ((Complex.I * (t * ξ q)) • backwardDiffusionGen ν N_x h)‖ = _
    rw [hE_eq, CStarRing.norm_mul_mem_unitary _ hU, CStarRing.norm_mem_unitary_mul _ hU,
      Matrix.l2_opNorm_diagonal]
  rwa [hnormE, ← fourierModalLiftError_def] at hle

/-! #### Concrete Warped-Phase Fourier Profile and Section VI Benchmark Instantiation -/

/-- Centered discrete Fourier wavenumbers $\xi_q = (q - Q / 2) \pi / L_p$ on $[-L_p, L_p]$. -/
noncomputable def warpedFourierFreq (Q : ℕ) (L_p : ℝ) (q : Fin Q) : ℝ :=
  ((q.1 : ℝ) - (Q : ℝ) / 2) * (Real.pi / L_p)

/-- Definitional unfolding of `Papers.arxiv_2605_17996.warpedFourierFreq`. -/
theorem warpedFourierFreq_def (Q : ℕ) (L_p : ℝ) (q : Fin Q) :
    warpedFourierFreq Q L_p q = ((q.1 : ℝ) - (Q : ℝ) / 2) * (Real.pi / L_p) := rfl

/-- Analytic Fourier transform $\hat{f}(\xi_q) = \frac{e^{(1 - i\xi_q)p_\star} -
e^{-(1 - i\xi_q)L_p}}{1 - i\xi_q}$ of $f(p) = e^p \mathbf{1}_{[-L_p, p_\star]}(p)$. -/
noncomputable def warpedFourierProfile (Q : ℕ) (L_p p_star : ℝ) (q : Fin Q) : ℂ :=
  let z : ℂ := 1 - Complex.I * (warpedFourierFreq Q L_p q : ℂ)
  (Complex.exp (z * p_star) - Complex.exp (-z * L_p)) / z

/-- Definitional unfolding of `Papers.arxiv_2605_17996.warpedFourierProfile`. -/
theorem warpedFourierProfile_def (Q : ℕ) (L_p p_star : ℝ) (q : Fin Q) :
    warpedFourierProfile Q L_p p_star q =
      (Complex.exp ((1 - Complex.I * (warpedFourierFreq Q L_p q : ℂ)) * p_star) -
        Complex.exp (-(1 - Complex.I * (warpedFourierFreq Q L_p q : ℂ)) * L_p)) /
        (1 - Complex.I * (warpedFourierFreq Q L_p q : ℂ)) := rfl

/-- Uniform trapezoidal Fourier recovery weights $r_q = \Delta\xi / (2\pi) = 1 / (2 L_p)$. -/
noncomputable def warpedFourierRecoverWeight (Q : ℕ) (L_p : ℝ) : Fin Q → ℂ :=
  fun _ ↦ ((1 / (2 * L_p) : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2605_17996.warpedFourierRecoverWeight`. -/
theorem warpedFourierRecoverWeight_def (Q : ℕ) (L_p : ℝ) :
    warpedFourierRecoverWeight Q L_p = fun _ ↦ ((1 / (2 * L_p) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem warpedFourierRecoverWeight_apply (Q : ℕ) (L_p : ℝ) (q : Fin Q) :
    warpedFourierRecoverWeight Q L_p q = ((1 / (2 * L_p) : ℝ) : ℂ) := rfl

/-- For any positive even Fourier grid size $Q = 2 m$ ($m \ge 1$) and cutoff $-L_p < p_\star$, the
zero-wavenumber Fourier coefficient at index $m$ is $e^{p_\star} - e^{-L_p} > 0$, so
`warpedFourierProfile (2 * m) L_p p_star ≠ 0`. -/
theorem warpedFourierProfile_ne_zero {m : ℕ} (hm : 1 ≤ m) {L_p p_star : ℝ} (hp : -L_p < p_star) :
    warpedFourierProfile (2 * m) L_p p_star ≠ 0 := by
  intro hzero; let q₀ : Fin (2 * m) := ⟨m, by omega⟩
  have hq₀ := congrFun hzero q₀
  have hfreq : warpedFourierFreq (2 * m) L_p q₀ = 0 := by
    rw [warpedFourierFreq_def]; dsimp [q₀]; push_cast; ring
  rw [warpedFourierProfile_def, hfreq] at hq₀
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, one_mul, neg_one_mul, div_one,
    Pi.zero_apply] at hq₀
  have hre : Real.exp p_star - Real.exp (-L_p) = 0 := by
    have h1 := congrArg Complex.re hq₀
    rw [Complex.sub_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Complex.ofReal_re, Complex.ofReal_re, Complex.zero_re] at h1
    exact h1
  linarith [Real.exp_lt_exp.mpr hp]

/-- Concrete warped-phase Fourier `IsLiftRealization` for 1D backward diffusion on any positive
even auxiliary Fourier grid $Q = 2 m$ ($m \ge 1$) with $-L_p < p_\star$. -/
theorem isLiftRealization_backwardDiffusion_warpedFourier (ν : ℝ) (N_x : ℕ) (h : ℝ) {m : ℕ}
    (hm : 1 ≤ m) {L_p p_star : ℝ} (hp : -L_p < p_star) (u₀ : EuclideanSpace ℂ (Fin N_x)) (T : ℝ) :
    IsLiftRealization (semidiscreteFlow (backwardDiffusionGen ν N_x h) u₀) u₀
      (fourierLiftHamiltonian (backwardDiffusionGen ν N_x h) (warpedFourierFreq (2 * m) L_p))
      (fourierLiftInject N_x (warpedFourierProfile (2 * m) L_p p_star))
      (fourierLiftRecover N_x (warpedFourierRecoverWeight (2 * m) L_p)) T
      (fourierModalLiftError ν N_x h (warpedFourierFreq (2 * m) L_p)
        (warpedFourierProfile (2 * m) L_p p_star) (warpedFourierRecoverWeight (2 * m) L_p) u₀) :=
  isLiftRealization_backwardDiffusion_fourierLift ν N_x h (warpedFourierFreq (2 * m) L_p)
    (warpedFourierProfile_ne_zero hm hp) (warpedFourierRecoverWeight (2 * m) L_p) u₀ T

/-- **Concrete instantiation of `IsLiftRealization` at the Section VI numerical benchmark
parameters** ($N_x = 7$ interior unknowns on $(0, 1)$ with $h = 1 / 8$, auxiliary Fourier grid
$Q = 16$, diffusivity $\nu = 0.05$, and final time $T = 0.3$). -/
theorem isLiftRealization_benchmark_N7_Q16 {L_p p_star : ℝ} (hp : -L_p < p_star)
    (u₀ : EuclideanSpace ℂ (Fin 7)) :
    IsLiftRealization (semidiscreteFlow (backwardDiffusionGen (5 / 100) 7 (1 / 8)) u₀) u₀
      (fourierLiftHamiltonian (backwardDiffusionGen (5 / 100) 7 (1 / 8)) (warpedFourierFreq 16 L_p))
      (fourierLiftInject 7 (warpedFourierProfile 16 L_p p_star))
      (fourierLiftRecover 7 (warpedFourierRecoverWeight 16 L_p)) (3 / 10)
      (fourierModalLiftError (5 / 100) 7 (1 / 8) (warpedFourierFreq 16 L_p)
        (warpedFourierProfile 16 L_p p_star) (warpedFourierRecoverWeight 16 L_p) u₀) :=
  isLiftRealization_backwardDiffusion_warpedFourier (5 / 100) 7 (1 / 8) (m := 8) (by decide) hp u₀
    (3 / 10)

end FourierSchrodingerization

end Papers.arxiv_2605_17996
