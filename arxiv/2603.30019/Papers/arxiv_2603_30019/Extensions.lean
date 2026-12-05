module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Reich, "A McKean-Pontrygin
   maximum principle for entropic-regularized optimal transport", arXiv:2603.30019,
   https://arxiv.org/abs/2603.30019v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_30019.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lagrangian HJB, Stochastic McKean--Pontryagin, and Diffusion-Control Extensions

This module formalizes Sections 3--5 of Sebastian Reich, *"A McKean--Pontrygin maximum principle
for entropic-regularized optimal transport"* (`arXiv:2603.30019`).

## Main declarations

- `hasDerivAt_potential_along_curve` and `lagrangianHJB_iff_hjb`: non-variational Lagrangian
  formulation (equations (29)--(30)) and its exact equivalence with the Hamilton--Jacobi--Bellman
  equation (18).
- `stratonovichItoCorrection`, `stratonovichItoCorrection_eq_grad_frobenius`,
  `stratonovich_to_ito_fbsde_drift_cancellation`, and `ito_fbsde_drift_iff_gradient_hjb`:
  Stratonovich-to-Itô quadratic covariation drift correction (equations (32)--(33)), showing that
  third-order partial derivative symmetry cancels `∇_x (Σ : D_x² ψ_t)` identically and reduces the
  Itô drift of `P_t = ∇_x ψ_t(X_t)` to the gradient HJB equation (20).
- `diffusionControlHamiltonian`, `diffusionControl_optimal_sigma`, and
  `diffusionControl_energy_eq`: diffusion-control extension with Frobenius penalty
  `-(γ / 2) ‖Σ‖_F²` (equations (34)--(36)), deriving the optimal diffusion matrix
  `Σ(x) = γ⁻¹ D_x² ψ_t(x)` and the resulting higher-order energy functional.
-/

public section

namespace Papers.arxiv_2603_30019

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped InnerProductSpace Gradient Topology

section DifferentialHelpers

variable {d : ℕ}

private noncomputable def evalBilinCLM (j i : Fin d) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single j 1))

private theorem evalBilinCLM_apply (j i : Fin d)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    evalBilinCLM j i L = L (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := rfl

/-- Directional derivative identity `⟨∇_x f(x), v⟩ = D_x f(x)[v]`. -/
theorem inner_spatialGrad_eq_fderiv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (spatialGrad f x) v = fderiv ℝ f x v := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  calc
    inner ℝ (spatialGrad f x) v
        = ∑ i : Fin d, spatialGrad f x i * v i := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ i : Fin d, v i * fderiv ℝ f x (EuclideanSpace.single i 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [spatialGrad_apply, mul_comm]
    _ = fderiv ℝ f x (∑ i : Fin d, v i • EuclideanSpace.single i 1) := by
          simp [map_sum, map_smul, smul_eq_mul]
    _ = fderiv ℝ f x v := by rw [← hv]

/-- Coordinate derivative of the spatial Hessian for a `C³` scalar field. -/
theorem fderiv_spatialHessian_apply {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 3 f x) (i j k : Fin d) :
    fderiv ℝ (fun y ↦ spatialHessian f y i j) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hf2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := hf1.fderiv_right (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x := hf2.differentiableAt one_ne_zero
  have heq : (fun y ↦ spatialHessian f y i j) =
      fun y ↦ evalBilinCLM j i (fderiv ℝ (fderiv ℝ f) y) := by
    ext y
    rw [spatialHessian_apply, evalBilinCLM_apply]
  have hcomp : HasFDerivAt (fun y ↦ evalBilinCLM j i (fderiv ℝ (fderiv ℝ f) y))
      ((evalBilinCLM j i).comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)) x :=
    (evalBilinCLM j i).hasFDerivAt.comp x hd2.hasFDerivAt
  rw [heq, hcomp.fderiv, ContinuousLinearMap.comp_apply, evalBilinCLM_apply]

/-- Symmetry of third-order partial derivatives of a `C³` function:
`∂_k ∂_j ∂_i f = ∂_i ∂_k ∂_j f`. -/
theorem fderiv_spatialHessian_symm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 3 f x) (i j k : Fin d) :
    fderiv ℝ (fun y ↦ spatialHessian f y i j) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y ↦ spatialHessian f y j k) x (EuclideanSpace.single i 1) := by
  rw [fderiv_spatialHessian_apply hf i j k, fderiv_spatialHessian_apply hf j k i]
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hf2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := hf1.fderiv_right (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x := hf2.differentiableAt one_ne_zero
  have hev1 : ∀ᶠ y in 𝓝 x, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := by
    filter_upwards [hf1.eventually (by norm_num)] with y hy
    exact (hy.differentiableAt (by norm_num)).hasFDerivAt
  have houter1 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) :=
    second_derivative_symmetric_of_eventually_of_real hev1 hd2.hasFDerivAt _ _
  have houter2 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    second_derivative_symmetric_of_eventually_of_real hev1 hd2.hasFDerivAt _ _
  have hev_inner : (fun y ↦ fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    have hy1 : ContDiffAt ℝ 2 (fderiv ℝ f) y := hy.fderiv_right (by norm_num)
    have hy_ev : ∀ᶠ z in 𝓝 y, HasFDerivAt f (fderiv ℝ f z) z := by
      filter_upwards [hy.eventually (by norm_num)] with z hz
      exact (hz.differentiableAt (by norm_num)).hasFDerivAt
    exact second_derivative_symmetric_of_eventually_of_real hy_ev
      (hy1.differentiableAt (by norm_num)).hasFDerivAt
      (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
  have hinner : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := by
    have h1 := fderiv_spatialHessian_apply hf i k j
    have h2 := fderiv_spatialHessian_apply hf k i j
    have heq_fderiv : fderiv ℝ (fun y ↦ spatialHessian f y i k) x =
        fderiv ℝ (fun y ↦ spatialHessian f y k i) x := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hev_inner] with y hy
      simp only [spatialHessian_apply]
      exact hy
    rw [← h1, ← h2, heq_fderiv]
  have hinner2 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) := by
    have h1 := fderiv_spatialHessian_apply hf k j i
    have h2 := fderiv_spatialHessian_apply hf j k i
    have hev_jk : (fun y ↦ fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fderiv ℝ f) y
          (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) := by
      filter_upwards [hf.eventually (by norm_num)] with y hy
      have hy1 : ContDiffAt ℝ 2 (fderiv ℝ f) y := hy.fderiv_right (by norm_num)
      have hy_ev : ∀ᶠ z in 𝓝 y, HasFDerivAt f (fderiv ℝ f z) z := by
        filter_upwards [hy.eventually (by norm_num)] with z hz
        exact (hz.differentiableAt (by norm_num)).hasFDerivAt
      exact second_derivative_symmetric_of_eventually_of_real hy_ev
        (hy1.differentiableAt (by norm_num)).hasFDerivAt
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
    have heq_fderiv : fderiv ℝ (fun y ↦ spatialHessian f y k j) x =
        fderiv ℝ (fun y ↦ spatialHessian f y j k) x := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hev_jk] with y hy
      simp only [spatialHessian_apply]
      exact hy
    rw [← h1, ← h2, heq_fderiv]
  calc
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
        = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single i 1) :=
          DFunLike.congr_fun houter1 _
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) :=
          hinner
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) :=
          DFunLike.congr_fun houter2 _
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) :=
          hinner2

/-- Component formula for `∇_x (S : D_x² ψ(x))` for a `C³` potential `ψ`. -/
theorem spatialGrad_frobeniusInner_spatialHessian {S : Matrix (Fin d) (Fin d) ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 3 ψ x) (i : Fin d) :
    spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) x i =
      ∑ j : Fin d, ∑ k : Fin d,
        S j k * fderiv ℝ (fun y ↦ spatialHessian ψ y j k) x (EuclideanSpace.single i 1) := by
  have hψ1 : ContDiffAt ℝ 2 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have hψ2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) x := hψ1.fderiv_right (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ψ)) x := hψ2.differentiableAt one_ne_zero
  have hd_entry : ∀ j k : Fin d, DifferentiableAt ℝ (fun y ↦ spatialHessian ψ y j k) x := by
    intro j k
    have heq : (fun y ↦ spatialHessian ψ y j k) =
        fun y ↦ evalBilinCLM k j (fderiv ℝ (fderiv ℝ ψ) y) := by
      ext y
      rw [spatialHessian_apply, evalBilinCLM_apply]
    rw [heq]
    exact (evalBilinCLM k j).differentiableAt.comp x hd2
  have heq : (fun y ↦ frobeniusInner S (spatialHessian ψ y)) =
      fun y ↦ ∑ j : Fin d, ∑ k : Fin d, S j k * spatialHessian ψ y j k := by
    ext y
    rw [frobeniusInner_apply]
  rw [spatialGrad_apply, heq, fderiv_fun_sum]
  · simp only [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_sum]
    · simp only [sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fderiv_const_mul (hd_entry j k), smul_apply, smul_eq_mul]
    · intro k _
      exact (hd_entry j k).const_mul _
  · intro j _
    exact DifferentiableAt.fun_sum fun k _ ↦ (hd_entry j k).const_mul _

end DifferentialHelpers

section LagrangianHJB

variable {d : ℕ}

/-- Non-variational Lagrangian HJB system (equations (28a)--(28d)) at `(t, a)`. -/
def IsLagrangianHJBSolution (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X Xdot U : ℝ → EuclideanSpace ℝ (Fin d))
    (Y Ydot : ℝ → ℝ) (t : ℝ) : Prop :=
  Xdot t = U t - matVec S (spatialGrad (fun y ↦ Real.log (ρ t y)) (X t)) ∧
  -Ydot t = -(1 / 2 : ℝ) * weightedNormSq R (U t) +
    frobeniusInner S (spatialHessian (ψ t) (X t)) +
    inner ℝ (spatialGrad (ψ t) (X t))
      (matVec S (spatialGrad (fun y ↦ Real.log (ρ t y)) (X t))) ∧
  Y t = ψ t (X t) ∧
  matVec R⁻¹ (U t) = spatialGrad (ψ t) (X t)

/-- Equation (29): chain rule `Ydot t = ∂_t ψ_t(X_t) + ⟨∇_x ψ_t(X_t), Xdot_t⟩` along a
differentiable trajectory `Y s = ψ s (X s)`. -/
theorem hasDerivAt_potential_along_curve
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {dtψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xdot : ℝ → EuclideanSpace ℝ (Fin d)} {Y Ydot : ℝ → ℝ} {t : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, X t))
    (hdt : HasDerivAt (fun s ↦ ψ s (X t)) (dtψ t (X t)) t)
    (hX : HasDerivAt X (Xdot t) t)
    (hY_eq : ∀ s, Y s = ψ s (X s))
    (hY : HasDerivAt Y (Ydot t) t) :
    Ydot t = dtψ t (X t) + inner ℝ (spatialGrad (ψ t) (X t)) (Xdot t) := by
  have hpair : HasDerivAt (fun s ↦ (s, X s)) ((1 : ℝ), Xdot t) t :=
    (hasDerivAt_id t).prodMk hX
  have hcomp : HasDerivAt (Function.uncurry ψ ∘ fun s ↦ (s, X s))
      (fderiv ℝ (Function.uncurry ψ) (t, X t) ((1 : ℝ), Xdot t)) t :=
    hψ.hasFDerivAt.comp_hasDerivAt t hpair
  have hY_fun : Y = Function.uncurry ψ ∘ fun s ↦ (s, X s) := funext hY_eq
  have hY_eq_deriv : Ydot t = fderiv ℝ (Function.uncurry ψ) (t, X t) ((1 : ℝ), Xdot t) := by
    rw [hY_fun] at hY
    exact hY.unique hcomp
  have h1 : HasDerivAt (fun s ↦ ψ s (X t))
      (fderiv ℝ (Function.uncurry ψ) (t, X t) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) t := by
    have hp1 : HasDerivAt (fun s ↦ (s, X t)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (X t))
    exact hψ.hasFDerivAt.comp_hasDerivAt t hp1
  have h2 : HasFDerivAt (ψ t)
      (fderiv ℝ (Function.uncurry ψ) (t, X t) ∘L ContinuousLinearMap.inr ℝ ℝ _) (X t) := by
    have hp2 : HasFDerivAt (fun y ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ _) (X t) :=
      (hasFDerivAt_const (t : ℝ) (X t)).prodMk (hasFDerivAt_id (X t))
    exact hψ.hasFDerivAt.comp (X t) hp2
  have hsplit : ((1 : ℝ), Xdot t) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + ((0 : ℝ), Xdot t) := by
    ext <;> simp
  rw [hY_eq_deriv, hsplit, map_add, hdt.unique h1, inner_spatialGrad_eq_fderiv, h2.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-- Section 3 equivalence: along solutions of (28a), (28c), (28d), equation (28b) holds if and
only if `ψ` satisfies the HJB equation (18). -/
theorem lagrangianHJB_iff_hjb {R S : Matrix (Fin d) (Fin d) ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ dtψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xdot U : ℝ → EuclideanSpace ℝ (Fin d)}
    {Ydot : ℝ → ℝ} {t : ℝ}
    (h28a : Xdot t = U t - matVec S (spatialGrad (fun y ↦ Real.log (ρ t y)) (X t)))
    (h29 : Ydot t = dtψ t (X t) + inner ℝ (spatialGrad (ψ t) (X t)) (Xdot t)) :
    (-Ydot t = -(1 / 2 : ℝ) * weightedNormSq R (U t) +
      frobeniusInner S (spatialHessian (ψ t) (X t)) +
      inner ℝ (spatialGrad (ψ t) (X t))
        (matVec S (spatialGrad (fun y ↦ Real.log (ρ t y)) (X t)))) ↔
    (-dtψ t (X t) = inner ℝ (spatialGrad (ψ t) (X t)) (U t) +
      frobeniusInner S (spatialHessian (ψ t) (X t)) -
      (1 / 2 : ℝ) * weightedNormSq R (U t)) := by
  have hYdot_expand : Ydot t = dtψ t (X t) + inner ℝ (spatialGrad (ψ t) (X t)) (U t) -
      inner ℝ (spatialGrad (ψ t) (X t))
        (matVec S (spatialGrad (fun y ↦ Real.log (ρ t y)) (X t))) := by
    rw [h29, h28a, inner_sub_right]
    ring
  rw [hYdot_expand]
  constructor <;> intro h <;> linarith

/-- Closed-loop version of `lagrangianHJB_iff_hjb` using `(28d)` (`R⁻¹ U_t = ∇_x ψ_t(X_t)`)
to substitute `U_t = R ∇_x ψ_t(X_t)` when `R` is invertible. -/
theorem lagrangianHJB_iff_hjb_closedLoop {R S : Matrix (Fin d) (Fin d) ℝ}
    (hR : IsUnit R.det)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ dtψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xdot U : ℝ → EuclideanSpace ℝ (Fin d)}
    {Ydot : ℝ → ℝ} {t : ℝ}
    (h28a : Xdot t = U t - matVec S (spatialGrad (fun y ↦ Real.log (ρ t y)) (X t)))
    (h28d : matVec R⁻¹ (U t) = spatialGrad (ψ t) (X t))
    (h29 : Ydot t = dtψ t (X t) + inner ℝ (spatialGrad (ψ t) (X t)) (Xdot t)) :
    (-Ydot t = -(1 / 2 : ℝ) * weightedNormSq R (U t) +
      frobeniusInner S (spatialHessian (ψ t) (X t)) +
      inner ℝ (spatialGrad (ψ t) (X t))
        (matVec S (spatialGrad (fun y ↦ Real.log (ρ t y)) (X t)))) ↔
    (-dtψ t (X t) =
      inner ℝ (spatialGrad (ψ t) (X t)) (matVec R (spatialGrad (ψ t) (X t))) +
      frobeniusInner S (spatialHessian (ψ t) (X t)) -
      (1 / 2 : ℝ) * weightedNormSq R (matVec R (spatialGrad (ψ t) (X t)))) := by
  have hU : U t = matVec R (spatialGrad (ψ t) (X t)) := by
    rw [← h28d]
    ext i
    rw [matVec_apply]
    simp only [matVec_apply]
    have hmul : (R *ᵥ (R⁻¹ *ᵥ (U t).ofLp)) i = ((R * R⁻¹) *ᵥ (U t).ofLp) i := by
      rw [Matrix.mulVec_mulVec]
    change (U t).ofLp i = (R *ᵥ (R⁻¹ *ᵥ (U t).ofLp)) i
    rw [hmul, Matrix.mul_nonsing_inv _ hR, Matrix.one_mulVec]
  rw [lagrangianHJB_iff_hjb h28a h29, hU]

end LagrangianHJB

section StochasticMcKeanPontryagin

variable {d : ℕ}

/-- Stratonovich-to-Itô quadratic covariation drift correction
`(1 / 2) ∑_{j,k} ∂_{x_k} (D_x² ψ(x))_{i,j} (2 S_{k,j})` for `d⟨β, β⟩_t = 2 S dt`. -/
noncomputable def stratonovichItoCorrection (S : Matrix (Fin d) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
      fderiv ℝ (fun y ↦ spatialHessian ψ y i j) x (EuclideanSpace.single k 1) * (2 * S k j)

theorem stratonovichItoCorrection_def (S : Matrix (Fin d) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stratonovichItoCorrection S ψ x =
      WithLp.toLp 2 fun i : Fin d ↦
        (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
          fderiv ℝ (fun y ↦ spatialHessian ψ y i j) x (EuclideanSpace.single k 1) *
            (2 * S k j) := by
  unfold stratonovichItoCorrection
  rfl

@[simp]
theorem stratonovichItoCorrection_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    stratonovichItoCorrection S ψ x i =
      (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
        fderiv ℝ (fun y ↦ spatialHessian ψ y i j) x (EuclideanSpace.single k 1) *
          (2 * S k j) := by
  simp [stratonovichItoCorrection_def]

/-- Stratonovich-to-Itô correction identity: for `C³` potential `ψ` and symmetric diffusion
matrix `S`, the Stratonovich-to-Itô covariation drift equals `∇_x (S : D_x² ψ(x))`. -/
theorem stratonovichItoCorrection_eq_grad_frobenius
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 3 ψ x) :
    stratonovichItoCorrection S ψ x =
      spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) x := by
  ext i
  rw [stratonovichItoCorrection_apply, spatialGrad_frobeniusInner_spatialHessian hψ i]
  have h1 : ((1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
      fderiv ℝ (fun y ↦ spatialHessian ψ y i j) x (EuclideanSpace.single k 1) * (2 * S k j)) =
      ∑ j : Fin d, ∑ k : Fin d,
        S j k * fderiv ℝ (fun y ↦ spatialHessian ψ y j k) x (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hSkj : S k j = S j k := by
      have := congr_fun (congr_fun hS k) j
      simpa [Matrix.transpose_apply] using this.symm
    rw [hSkj, fderiv_spatialHessian_symm hψ i j k]
    ring
  exact h1

/-- Section 4 drift cancellation between (31b) and (32b): converting the Stratonovich integral
`D_x² ψ_t(X_t) ∘ dβ_t` to Itô form cancels the drift `∇_x (S : D_x² ψ_t(X_t))` identically. -/
theorem stratonovich_to_ito_fbsde_drift_cancellation
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 3 ψ x) :
    spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) x -
      stratonovichItoCorrection S ψ x = 0 := by
  rw [stratonovichItoCorrection_eq_grad_frobenius hS hψ, sub_self]

/-- Section 4 equivalence with the gradient HJB equation (20): the deterministic Itô drift of
`-dP_t` for `P_t = ∇_x ψ_t(X_t)` along `dX_t = U_t dt + dβ_t` (`d⟨β, β⟩_t = 2 S dt`) vanishes if
and only if `ψ` solves the gradient HJB equation (20). -/
theorem ito_fbsde_drift_iff_gradient_hjb
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {dt_grad_ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ_scalar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X U : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hψ : ContDiffAt ℝ 3 (ψ_scalar t) (X t)) :
    (-dt_grad_ψ t (X t) - matVec (spatialHessian (ψ_scalar t) (X t)) (U t) -
      stratonovichItoCorrection S (ψ_scalar t) (X t) = 0) ↔
    (-dt_grad_ψ t (X t) = matVec (spatialHessian (ψ_scalar t) (X t)) (U t) +
      spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ_scalar t) y)) (X t)) := by
  rw [stratonovichItoCorrection_eq_grad_frobenius hS hψ]
  constructor
  · intro h
    calc
      -dt_grad_ψ t (X t)
          = (-dt_grad_ψ t (X t) - matVec (spatialHessian (ψ_scalar t) (X t)) (U t) -
              spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ_scalar t) y)) (X t)) +
            (matVec (spatialHessian (ψ_scalar t) (X t)) (U t) +
              spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ_scalar t) y)) (X t)) := by
            abel
      _ = matVec (spatialHessian (ψ_scalar t) (X t)) (U t) +
            spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ_scalar t) y)) (X t) := by
            rw [h, zero_add]
  · intro h
    rw [h]
    abel

end StochasticMcKeanPontryagin

section DiffusionControlExtension

variable {d : ℕ}

/-- Pointwise extended McKean--Pontryagin Hamiltonian with Frobenius diffusion penalty
`-(γ / 2) ‖S‖_F²` (equation (33)). -/
noncomputable def diffusionControlHamiltonian (γ : ℝ)
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (x p u b : EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  inner ℝ p u + frobeniusInner S (spatialHessian ψ x) -
    (1 / 2 : ℝ) * weightedNormSq R u + inner ℝ b (p - spatialGrad ψ x) -
    (γ / 2 : ℝ) * frobeniusNormSq S

theorem diffusionControlHamiltonian_def (γ : ℝ)
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (x p u b : EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffusionControlHamiltonian γ R S x p u b ψ =
      inner ℝ p u + frobeniusInner S (spatialHessian ψ x) -
        (1 / 2 : ℝ) * weightedNormSq R u + inner ℝ b (p - spatialGrad ψ x) -
        (γ / 2 : ℝ) * frobeniusNormSq S := by
  unfold diffusionControlHamiltonian
  rfl

/-- First variation (directional derivative) of `diffusionControlHamiltonian` with respect to
the diffusion matrix `S` in direction `δS`. -/
theorem diffusionControlHamiltonian_hasDerivAt_S (γ : ℝ)
    (R S δS : Matrix (Fin d) (Fin d) ℝ)
    (x p u b : EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ diffusionControlHamiltonian γ R (S + ε • δS) x p u b ψ)
      (frobeniusInner δS (spatialHessian ψ x - γ • S)) 0 := by
  have hexpand : (fun ε : ℝ ↦ diffusionControlHamiltonian γ R (S + ε • δS) x p u b ψ) =
      (fun ε : ℝ ↦ diffusionControlHamiltonian γ R S x p u b ψ +
        ε * frobeniusInner δS (spatialHessian ψ x - γ • S)) -
        fun ε : ℝ ↦ ε ^ 2 * ((γ / 2 : ℝ) * frobeniusNormSq δS) := by
    ext ε
    simp only [Pi.sub_apply, diffusionControlHamiltonian_def, frobeniusNormSq_def,
      frobeniusInner_add_left, frobeniusInner_add_right, frobeniusInner_smul_left,
      frobeniusInner_smul_right, frobeniusInner_sub_right]
    have hcomm : frobeniusInner S δS = frobeniusInner δS S := frobeniusInner_comm S δS
    rw [hcomm]
    ring
  rw [hexpand]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ diffusionControlHamiltonian γ R S x p u b ψ +
      ε * frobeniusInner δS (spatialHessian ψ x - γ • S))
      (frobeniusInner δS (spatialHessian ψ x - γ • S)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (frobeniusInner δS (spatialHessian ψ x - γ • S))).const_add
      (diffusionControlHamiltonian γ R S x p u b ψ)
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * ((γ / 2 : ℝ) * frobeniusNormSq δS)) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((γ / 2 : ℝ) * frobeniusNormSq δS))
  simpa using hd1.sub hd2

/-- Equation (34): for `γ > 0` and `C²` potential `ψ`, stationarity of
`diffusionControlHamiltonian` with respect to symmetric diffusion matrices `S` holds if and
only if `S = (1 / γ : ℝ) • spatialHessian ψ x`. -/
theorem diffusionControl_optimal_sigma {γ : ℝ} (hγ : 0 < γ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    (∀ δS : Matrix (Fin d) (Fin d) ℝ, δS.IsSymm →
      frobeniusInner δS (spatialHessian ψ x - γ • S) = 0) ↔
    S = (1 / γ : ℝ) • spatialHessian ψ x := by
  constructor
  · intro hstat
    have hhess_symm : (spatialHessian ψ x).IsSymm := spatialHessian_isSymm hψ
    have hdiff_symm : (spatialHessian ψ x - γ • S).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 := congr_fun (congr_fun hhess_symm i) j
      have h2 := congr_fun (congr_fun hS i) j
      simp only [Matrix.transpose_apply] at h1 h2
      rw [h1, h2]
    have hzero_norm : frobeniusNormSq (spatialHessian ψ x - γ • S) = 0 := by
      rw [frobeniusNormSq_def]
      exact hstat _ hdiff_symm
    have hzero : spatialHessian ψ x - γ • S = 0 :=
      (frobeniusNormSq_eq_zero_iff _).mp hzero_norm
    have hγS : γ • S = spatialHessian ψ x := (sub_eq_zero.mp hzero).symm
    calc
      S = (1 / γ : ℝ) • (γ • S) := by
          rw [smul_smul, one_div_mul_cancel hγ.ne', one_smul]
      _ = (1 / γ : ℝ) • spatialHessian ψ x := by rw [hγS]
  · rintro rfl δS _
    have hzero : spatialHessian ψ x - γ • ((1 / γ : ℝ) • spatialHessian ψ x) = 0 := by
      rw [smul_smul, mul_one_div_cancel hγ.ne', one_smul, sub_self]
    rw [hzero, frobeniusInner_zero_right]

/-- Equation (35): substituting the optimal diffusion `S = (1 / γ) • D_x² ψ` and optimal
control `U a = R ∇_x ψ(X a)` with `(X)_* ρ₀ = ρt` equates the Lagrangian and Eulerian
higher-order energy integrals. -/
theorem diffusionControl_energy_eq {γ : ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    {ρ₀ ρt : Measure (EuclideanSpace ℝ (Fin d))}
    {X U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlaw : HasPushforwardLaw X ρ₀ ρt)
    (hX : AEMeasurable X ρ₀)
    (hU : ∀ a, U a = matVec R (spatialGrad ψ (X a)))
    (hint : AEStronglyMeasurable (fun x ↦
      (1 / 2 : ℝ) * weightedNormSq R (matVec R (spatialGrad ψ x)) +
        (1 / (2 * γ) : ℝ) * frobeniusNormSq (spatialHessian ψ x)) ρt) :
    (∫ a, ((1 / 2 : ℝ) * weightedNormSq R (U a) +
      (1 / (2 * γ) : ℝ) *
        frobeniusInner (spatialHessian ψ (X a)) (spatialHessian ψ (X a))) ∂ρ₀) =
    ∫ x, ((1 / 2 : ℝ) * weightedNormSq R (matVec R (spatialGrad ψ x)) +
      (1 / (2 * γ) : ℝ) * frobeniusNormSq (spatialHessian ψ x)) ∂ρt := by
  have heq : (fun a ↦ (1 / 2 : ℝ) * weightedNormSq R (U a) +
      (1 / (2 * γ) : ℝ) *
        frobeniusInner (spatialHessian ψ (X a)) (spatialHessian ψ (X a))) =
      fun a ↦ (1 / 2 : ℝ) * weightedNormSq R (matVec R (spatialGrad ψ (X a))) +
        (1 / (2 * γ) : ℝ) * frobeniusNormSq (spatialHessian ψ (X a)) := by
    ext a
    rw [hU a, ← frobeniusNormSq_def]
  rw [heq]
  exact hlaw.integral_comp hX hint

end DiffusionControlExtension

end Papers.arxiv_2603_30019
