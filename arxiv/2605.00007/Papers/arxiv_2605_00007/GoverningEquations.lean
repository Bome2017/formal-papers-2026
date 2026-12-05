module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2605_00007.Defs
public import TauCeti.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density

/-!
# Governing Equations and Reductions for Mean-Field Path-Integral Diffusion

This module formalizes the PDE and variational theory of Mean-Field Path-Integral Diffusion
(MF-PID): Hamiltonian minimization, bidirectional Hopf-Cole equivalence between nonlinear MF-HJB
and linear HJB, Green-function superposition via dominated convergence, the product KFP theorem,
quadratic effective-potential reduction via covariance trace and gauge-shift invariance, and the
cross-validation score identity.

## Main results

* `hamiltonian_complete_square`, `hamiltonian_ge_neg_half_norm_sq`, `hamiltonian_at_neg`,
  `hamiltonian_eq_neg_half_norm_sq_iff`: square completion and unique minimizer $u^* = -\nabla J$.
* `laplacian_log`, `isMFHJBSolutionAt_neg_log_iff`, `isLinearHJBSolutionAt_exp_neg_iff`: exact
  bidirectional Hopf-Cole equivalence between nonlinear MF-HJB and linear HJB.
* `isLinearHJBSolutionAt_integral`, `isLinearHJBSolutionAt_terminalPsi`,
  `isLinearHJBSolutionAt_sotPsi`: Green-function superposition under dominated convergence.
* `isKFPSolutionAt_greenMarginalDensity`, `isKFPSolutionAt_scaled_green`: product KFP theorem
  for $p_t^* \propto G_t^{(+)} \psi_t$.
* `effectivePotential_isotropicQuad`, `effectivePotentialDensity_isotropicQuad`,
  `isLinearHJBSolutionAt_isotropicQuad_gaugeShift_iff`: guided H-PID reduction and gauge shift.
* `scoreFromPsi_greenMarginalDensity`, `scoreFromPsi_eq_zero_of_stationary`: cross-validation
  identity and stationary-drift corollary.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 484-538, 931-1068, 1258-1288, and 1935-1997
  (`\label{SI:theory}`, `\label{SI:eq:hjb-mf}`, `\label{SI:eq:lin-hjb}`,
  `\label{SI:eq:u-star-terminal}`, `\label{SI:eq:kfp-optimal}`, `\label{SI:eq:green-minus}`,
  `\label{SI:eq:green-plus}`, `\label{SI:eq:psi-p-green}`, `\label{SI:eq:u-star-SOT}`,
  `\label{SI:eq:Veff-quad}`, `\label{prop:mf-hpid}`, `\label{SI:eq:self-consistency}`,
  `\label{SI:eq:u-star-quad}`, `\label{prop:cv}`, `\label{SI:eq:cross-val}`) in
  `arXiv:2605.00007` (v1).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_00007

open MeasureTheory InnerProductSpace Filter TauCeti.PDE
open scoped RealInnerProductSpace Laplacian Gradient Topology

section HamiltonianMinimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Completion of squares for the quadratic control Hamiltonian:
$\frac{1}{2}\|u\|^2 + \langle u, g \rangle + \frac{1}{2}\|g\|^2 = \frac{1}{2}\|u + g\|^2$. -/
theorem hamiltonian_complete_square (u g : E) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, g⟫ + (1 / 2 : ℝ) * ‖g‖ ^ 2 = (1 / 2 : ℝ) * ‖u + g‖ ^ 2 := by
  rw [norm_add_sq_real]; ring

/-- Global lower bound on the control Hamiltonian:
$-\frac{1}{2}\|g\|^2 \le \frac{1}{2}\|u\|^2 + \langle u, g \rangle$. -/
theorem hamiltonian_ge_neg_half_norm_sq (u g : E) :
    -(1 / 2 : ℝ) * ‖g‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, g⟫ := by
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖u + g‖ ^ 2 := by positivity
  linarith [hamiltonian_complete_square u g]

/-- Evaluation of the Hamiltonian at the minimizer $u = -g$. -/
theorem hamiltonian_at_neg (g : E) :
    (1 / 2 : ℝ) * ‖-g‖ ^ 2 + ⟪-g, g⟫ = -(1 / 2 : ℝ) * ‖g‖ ^ 2 := by
  simp only [norm_neg, inner_neg_left, real_inner_self_eq_norm_sq]; ring

/-- Unique characterization of the Hamiltonian minimizer:
$\frac{1}{2}\|u\|^2 + \langle u, g \rangle = -\frac{1}{2}\|g\|^2$ if and only if $u = -g$. -/
theorem hamiltonian_eq_neg_half_norm_sq_iff (u g : E) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, g⟫ = -(1 / 2 : ℝ) * ‖g‖ ^ 2 ↔ u = -g := by
  have hdiff : (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, g⟫ - -(1 / 2 : ℝ) * ‖g‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u + g‖ ^ 2 := by
    rw [← hamiltonian_complete_square u g]; ring
  rw [← sub_eq_zero, hdiff]
  simp [add_eq_zero_iff_eq_neg]

/-- Sign-negated logarithmic gradient identity: $-\nabla(-\log \psi)(x) = \nabla \log \psi(x)$. -/
theorem neg_gradient_neg_log [CompleteSpace E] (ψ : E → ℝ) (x : E) :
    -∇ (fun z ↦ -Real.log (ψ z)) x = scoreFromPsi ψ x := by
  rw [scoreFromPsi_def]
  apply (toDual ℝ E).injective
  simp only [map_neg, toDual_gradient]
  rw [fderiv_fun_neg, neg_neg]

/-- When $J_t = -\log \psi_t$ with $\psi_t(x) > 0$ differentiable at $x$, the optimal control
$u_t^*(x) = -\nabla J_t(x)$ equals `scoreFromPsi (ψ t) x` and
$\psi_t(x)^{-1} \nabla \psi_t(x)$. -/
theorem optimalControl_neg_log [CompleteSpace E] {J ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hJ : ∀ y, J t y = -Real.log (ψ t y)) (hψ_pos : 0 < ψ t x)
    (hψ_diff : DifferentiableAt ℝ (ψ t) x) :
    -∇ (J t) x = scoreFromPsi (ψ t) x ∧ scoreFromPsi (ψ t) x = (ψ t x)⁻¹ • ∇ (ψ t) x := by
  have hfun : J t = fun y ↦ -Real.log (ψ t y) := funext hJ
  refine ⟨?_, scoreFromPsi_eq_inv_smul_gradient hψ_diff hψ_pos.ne'⟩
  rw [hfun, neg_gradient_neg_log]

end HamiltonianMinimization

section HopfColeEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Laplacian of a negated scalar function: $\Delta(-g)(x) = -\Delta g(x)$. -/
theorem laplacian_neg (g : E → ℝ) (x : E) : Δ (fun z ↦ -g z) x = -Δ g x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
  have hf1 : fderiv ℝ (fun z ↦ -g z) = fun z ↦ -fderiv ℝ g z := funext fun _ ↦ fderiv_fun_neg
  rw [hf1, fderiv_fun_neg, map_neg]

/-- Laplacian of a scalar multiple: $\Delta(c \, g)(x) = c \, \Delta g(x)$ for $g \in C^2$
at $x$. -/
theorem laplacian_const_mul (c : ℝ) {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun z ↦ c * g z) x = c * Δ g x := by
  have hmul := (contDiffAt_const (c := c)).laplacian_fun_mul hg
  have hgc : ∇ (fun _ : E ↦ c) x = 0 := by
    apply (toDual ℝ E).injective
    simp only [map_zero, toDual_gradient]
    exact fderiv_const_apply c
  have hlc : Δ (fun _ : E ↦ c) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hfc : fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ 0 := funext fun _ ↦ fderiv_const_apply c
    rw [hfc, fderiv_const_apply, map_zero]
  rw [hgc, hlc] at hmul
  simpa using hmul

/-- Laplacian of $\log \psi$ at a nonzero $C^2$ point:
$\Delta(\log \psi)(x) = \psi(x)^{-1} \Delta \psi(x) - \psi(x)^{-2} \|\nabla \psi(x)\|^2$. -/
theorem laplacian_log_of_ne_zero {ψ : E → ℝ} {x : E} (hψ_ne : ψ x ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ x) :
    Δ (fun z ↦ Real.log (ψ z)) x =
      (ψ x)⁻¹ * Δ ψ x - ((ψ x) ^ 2)⁻¹ * ‖∇ ψ x‖ ^ 2 := by
  have hcomp := (Real.contDiffAt_log.mpr hψ_ne).laplacian_comp hψ
  have hd2 : deriv (deriv Real.log) (ψ x) = -((ψ x) ^ 2)⁻¹ := by
    rw [Real.deriv_log']; exact (hasDerivAt_inv hψ_ne).deriv
  change Δ (Real.log ∘ ψ) x = (ψ x)⁻¹ * Δ ψ x - ((ψ x) ^ 2)⁻¹ * ‖∇ ψ x‖ ^ 2
  rw [hcomp, Real.deriv_log (ψ x), hd2]; ring

/-- Laplacian of $\log \psi$ for $\psi(x) > 0$ and $\psi \in C^2$ at $x$. -/
theorem laplacian_log {ψ : E → ℝ} {x : E} (hψ_pos : 0 < ψ x) (hψ : ContDiffAt ℝ 2 ψ x) :
    Δ (fun z ↦ Real.log (ψ z)) x = (ψ x)⁻¹ * Δ ψ x - ((ψ x) ^ 2)⁻¹ * ‖∇ ψ x‖ ^ 2 :=
  laplacian_log_of_ne_zero hψ_pos.ne' hψ

/-- **Hopf-Cole equivalence (log direction):** for $\psi_t(x) > 0$ differentiable in $t$ and $C^2$
in $x$, $J = -\log \psi$ solves the nonlinear MF-HJB equation if and only if $\psi$ solves the
linear HJB equation. -/
theorem isMFHJBSolutionAt_neg_log_iff (Veff : ℝ → E → ℝ) (f : ℝ → E → E)
    (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) (hψ_pos : 0 < ψ t x)
    (hψ_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t) (hψ_x : ContDiffAt ℝ 2 (ψ t) x) :
    IsMFHJBSolutionAt Veff f (fun s z ↦ -Real.log (ψ s z)) t x ↔
      IsLinearHJBSolutionAt Veff f ψ t x := by
  rw [isMFHJBSolutionAt_iff, isLinearHJBSolutionAt_iff]
  have hψ_ne : ψ t x ≠ 0 := hψ_pos.ne'
  have hψ_diff : DifferentiableAt ℝ (ψ t) x := hψ_x.differentiableAt (by simp)
  have hdt : deriv (fun s ↦ -Real.log (ψ s x)) t = -(deriv (fun s ↦ ψ s x) t / ψ t x) :=
    ((hψ_t.hasDerivAt.log hψ_ne).neg).deriv
  have hgrad : ∇ (fun z ↦ -Real.log (ψ t z)) x = -((ψ t x)⁻¹ • ∇ (ψ t) x) := by
    change ∇ (-fun z ↦ Real.log (ψ t z)) x = _
    rw [TauCeti.gradient_neg, ← scoreFromPsi_def,
      scoreFromPsi_eq_inv_smul_gradient hψ_diff hψ_ne]
  have hlap : Δ (fun z ↦ -Real.log (ψ t z)) x =
      -((ψ t x)⁻¹ * Δ (ψ t) x - ((ψ t x) ^ 2)⁻¹ * ‖∇ (ψ t) x‖ ^ 2) := by
    rw [laplacian_neg, laplacian_log hψ_pos hψ_x]
  rw [hdt, hgrad, hlap]
  simp only [neg_neg, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow]
  rw [← mul_left_cancel_iff_of_pos hψ_pos]
  have hL : ψ t x * (deriv (fun s ↦ ψ s x) t / ψ t x) = deriv (fun s ↦ ψ s x) t := by
    field_simp [hψ_ne]
  have hR : ψ t x * (Veff t x + -((ψ t x)⁻¹ * ⟪f t x, ∇ (ψ t) x⟫) +
      (1 / 2 : ℝ) * -((ψ t x)⁻¹ * Δ (ψ t) x - ((ψ t x) ^ 2)⁻¹ * ‖∇ (ψ t) x‖ ^ 2) -
      (1 / 2 : ℝ) * (((ψ t x) ^ 2)⁻¹ * ‖∇ (ψ t) x‖ ^ 2)) =
      ψ t x * Veff t x - ⟪f t x, ∇ (ψ t) x⟫ - (1 / 2 : ℝ) * Δ (ψ t) x := by
    field_simp [hψ_ne]; ring
  rw [hL, hR]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Hopf-Cole equivalence (exponential direction):** for $J$ differentiable in $t$ and $C^2$ in
$x$, $\psi = e^{-J}$ solves the linear HJB equation if and only if $J$ solves the nonlinear MF-HJB
equation. -/
theorem isLinearHJBSolutionAt_exp_neg_iff (Veff : ℝ → E → ℝ) (f : ℝ → E → E)
    (J : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hJ_t : DifferentiableAt ℝ (fun s ↦ J s x) t) (hJ_x : ContDiffAt ℝ 2 (J t) x) :
    IsLinearHJBSolutionAt Veff f (fun s z ↦ Real.exp (-J s z)) t x ↔
      IsMFHJBSolutionAt Veff f J t x := by
  have hiff := isMFHJBSolutionAt_neg_log_iff Veff f (fun s z ↦ Real.exp (-J s z)) t x
    (Real.exp_pos _) hJ_t.neg.exp hJ_x.neg.exp
  have hJeq : (fun s z ↦ -Real.log (Real.exp (-J s z))) = J := by
    funext s z; simp [Real.log_exp]
  rw [hJeq] at hiff
  exact hiff.symm

end HopfColeEquivalence

section GreenSuperposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Green-function superposition for the linear HJB equation:** if $G^{(-)}(\cdot; y)$ solves
the linear HJB equation at $(t, x)$ for $\mu$-a.e. $y$, then under dominated-convergence
regularity the weighted integral $\psi_s(z) = \int w(y) G_s^{(-)}(z; y) \, \mathrm{d}\mu(y)$ also
solves the linear HJB equation at $(t, x)$. -/
theorem isLinearHJBSolutionAt_integral [MeasurableSpace E] (Veff : ℝ → E → ℝ) (f : ℝ → E → E)
    (Gminus : ℝ → E → E → ℝ) (w : E → ℝ) (μ : Measure E) (t : ℝ) (x : E)
    {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {U : Set E} (hU : U ∈ 𝓝 x)
    {bound_t bound₁ bound₂ : E → ℝ}
    (hG_t_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun y ↦ w y * Gminus s x y) μ)
    (hG_t_int : Integrable (fun y ↦ w y * Gminus t x y) μ)
    (hG'_t_meas : AEStronglyMeasurable (fun y ↦ w y * deriv (fun s ↦ Gminus s x y) t) μ)
    (hbound_t_int : Integrable bound_t μ)
    (hbound_t : ∀ᵐ y ∂μ, ∀ s ∈ I_t, ‖w y * deriv (fun s' ↦ Gminus s' x y) s‖ ≤ bound_t y)
    (hG_t_diff : ∀ᵐ y ∂μ, ∀ s ∈ I_t, DifferentiableAt ℝ (fun s' ↦ Gminus s' x y) s)
    (hG_x_meas : ∀ z ∈ U, AEStronglyMeasurable (fun y ↦ w y * Gminus t z y) μ)
    (hG'_x_meas : ∀ z ∈ U,
      AEStronglyMeasurable (fun y ↦ w y • fderiv ℝ (fun z' ↦ Gminus t z' y) z) μ)
    (hbound₁_int : Integrable bound₁ μ)
    (hbound₁ : ∀ᵐ y ∂μ, ∀ z ∈ U, ‖w y • fderiv ℝ (fun z' ↦ Gminus t z' y) z‖ ≤ bound₁ y)
    (hG''_x_meas : AEStronglyMeasurable
      (fun y ↦ w y • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x) μ)
    (hbound₂_int : Integrable bound₂ μ)
    (hbound₂ : ∀ᵐ y ∂μ, ∀ z ∈ U,
      ‖w y • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) z‖ ≤ bound₂ y)
    (hG_x_c2 : ∀ᵐ y ∂μ, ∀ z ∈ U, ContDiffAt ℝ 2 (fun z' ↦ Gminus t z' y) z)
    (hPDE : ∀ᵐ y ∂μ, IsLinearHJBSolutionAt Veff f (fun s z ↦ Gminus s z y) t x) :
    IsLinearHJBSolutionAt Veff f (fun s z ↦ ∫ y, w y * Gminus s z y ∂μ) t x := by
  have hdt : Integrable (fun y ↦ w y * deriv (fun s ↦ Gminus s x y) t) μ ∧
      HasDerivAt (fun s ↦ ∫ y, w y * Gminus s x y ∂μ)
        (∫ y, w y * deriv (fun s ↦ Gminus s x y) t ∂μ) t := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le hI_t hG_t_meas hG_t_int hG'_t_meas
      hbound_t hbound_t_int ?_
    filter_upwards [hG_t_diff] with y hy s hs using (hy s hs).hasDerivAt.const_mul (w y)
  rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ_pos, hδ_sub⟩
  have hx_ball : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ_pos
  have hball_nhds_x : Metric.ball x δ ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx_ball
  have hfderiv_ball : ∀ z ∈ Metric.ball x δ,
      HasFDerivAt (fun z' ↦ ∫ y, w y * Gminus t z' y ∂μ)
        (∫ y, w y • fderiv ℝ (fun z' ↦ Gminus t z' y) z ∂μ) z := by
    intro z hz
    have hball_z : Metric.ball x δ ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have hF_meas : ∀ᶠ z' in 𝓝 z, AEStronglyMeasurable (fun y ↦ w y * Gminus t z' y) μ :=
      eventually_of_mem hball_z fun z' hz' ↦ hG_x_meas z' (hδ_sub hz')
    have hF_int_z : Integrable (fun y ↦ w y * Gminus t z y) μ := by
      have hlip : ∀ᵐ y ∂μ, ‖w y * Gminus t z y - w y * Gminus t x y‖ ≤ bound₁ y * ‖z - x‖ := by
        filter_upwards [hG_x_c2, hbound₁] with y hy_c2 hy_bd
        refine (convex_ball x δ).norm_image_sub_le_of_norm_fderivWithin_le
          (fun z' hz' ↦ ((hy_c2 z' (hδ_sub hz')).differentiableAt (by simp)).const_mul
            (w y) |>.differentiableWithinAt)
          (fun z' hz' ↦ ?_) hx_ball hz
        have hfd := ((hy_c2 z' (hδ_sub hz')).differentiableAt
          (by simp)).hasFDerivAt.const_mul (w y)
        rw [hfd.hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hz')]
        exact hy_bd z' (hδ_sub hz')
      have hsub := (hbound₁_int.mul_const ‖z - x‖).mono'
        ((hG_x_meas z (hδ_sub hz)).sub hG_t_int.aestronglyMeasurable) hlip
      exact (hsub.add hG_t_int).congr (ae_of_all _ fun y ↦ sub_add_cancel _ _)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun z' y ↦ w y • fderiv ℝ (fun z'' ↦ Gminus t z'' y) z')
      hball_z hF_meas hF_int_z (hG'_x_meas z (hδ_sub hz)) ?_ hbound₁_int ?_
    · filter_upwards [hbound₁] with y hy z' hz' using hy z' (hδ_sub hz')
    · filter_upwards [hG_x_c2] with y hy z' hz'
      exact ((hy z' (hδ_sub hz')).differentiableAt (by simp)).hasFDerivAt.const_mul (w y)
  let L : (E →L[ℝ] ℝ) ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv
  have hL_grad : ∀ (g : E → ℝ) (z : E), ∇ g z = L (fderiv ℝ g z) := fun g z ↦
    ((toDual ℝ E).eq_symm_apply).mpr (toDual_gradient (f := g) (x := z))
  have hgrad_ball : ∀ z ∈ Metric.ball x δ,
      ∇ (fun z' ↦ ∫ y, w y * Gminus t z' y ∂μ) z =
        ∫ y, w y • ∇ (fun z' ↦ Gminus t z' y) z ∂μ := fun z hz ↦ by
    rw [hL_grad, (hfderiv_ball z hz).fderiv, ← L.integral_comp_comm]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [map_smul, hL_grad])
  have hgrad_meas : ∀ z ∈ U,
      AEStronglyMeasurable (fun y ↦ w y • ∇ (fun z' ↦ Gminus t z' y) z) μ := fun z hz ↦
    (L.continuous.comp_aestronglyMeasurable (hG'_x_meas z hz)).congr
      (ae_of_all _ fun y ↦ by dsimp only [Function.comp_apply]; rw [map_smul, hL_grad])
  have hF1_grad_int_x : Integrable (fun y ↦ w y • ∇ (fun z' ↦ Gminus t z' y) x) μ := by
    have hF1_int_x : Integrable (fun y ↦ w y • fderiv ℝ (fun z' ↦ Gminus t z' y) x) μ :=
      hbound₁_int.mono' (hG'_x_meas x (hδ_sub hx_ball))
        (hbound₁.mono fun y hy ↦ hy x (hδ_sub hx_ball))
    exact (L.toContinuousLinearMap.integrable_comp hF1_int_x).congr
      (ae_of_all _ fun y ↦ by
        dsimp only; rw [map_smul, ContinuousLinearEquiv.coe_coe, ← hL_grad _ x])
  have hF2_deriv : HasFDerivAt (fun z ↦ ∫ y, w y • ∇ (fun z' ↦ Gminus t z' y) z ∂μ)
      (∫ y, w y • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x ∂μ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun z y ↦ w y • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) z)
      hball_nhds_x (eventually_of_mem hball_nhds_x fun z hz ↦ hgrad_meas z (hδ_sub hz))
      hF1_grad_int_x hG''_x_meas ?_ hbound₂_int ?_
    · filter_upwards [hbound₂] with y hy z hz using hy z (hδ_sub hz)
    · filter_upwards [hG_x_c2] with y hy z hz
      exact (differentiableAt_gradient (hy z (hδ_sub hz))).hasFDerivAt.const_smul (w y)
  have hF2_int_x : Integrable (fun y ↦ w y • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x) μ :=
    hbound₂_int.mono' hG''_x_meas (hbound₂.mono fun y hy ↦ hy x (hδ_sub hx_ball))
  have hderiv_grad : fderiv ℝ (∇ (fun z' ↦ ∫ y, w y * Gminus t z' y ∂μ)) x =
      ∫ y, w y • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x ∂μ :=
    (hF2_deriv.congr_of_eventuallyEq (eventually_of_mem hball_nhds_x hgrad_ball)).fderiv
  let b := stdOrthonormalBasis ℝ E
  have heval_int : ∀ i,
      Integrable (fun y ↦ (w y • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x) (b i)) μ := fun i ↦
    (ContinuousLinearMap.apply ℝ E (b i)).integrable_comp hF2_int_x
  have hterm_int : ∀ i,
      Integrable (fun y ↦ w y * ⟪b i, fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x (b i)⟫) μ :=
    fun i ↦ ((innerSL ℝ (b i)).integrable_comp (heval_int i)).congr
      (ae_of_all _ fun y ↦ by simp only [innerSL_apply_apply, smul_apply, real_inner_smul_right])
  have hlap_pt : ∀ y, ∑ i, w y * ⟪b i, fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x (b i)⟫ =
      w y * Δ (fun z ↦ Gminus t z y) x := fun y ↦ by
    rw [← Finset.mul_sum, ← pointwiseDiv_eq_sum_orthonormalBasis b, pointwiseDiv_gradient]
  have hlap_int : Integrable (fun y ↦ w y * Δ (fun z ↦ Gminus t z y) x) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).congr
      (ae_of_all _ fun y ↦ hlap_pt y)
  have hlap_comm : Δ (fun z ↦ ∫ y, w y * Gminus t z y ∂μ) x =
      ∫ y, w y * Δ (fun z ↦ Gminus t z y) x ∂μ := by
    rw [← pointwiseDiv_gradient, pointwiseDiv_eq_sum_orthonormalBasis b, hderiv_grad]
    have hsum_eq : ∑ i, ⟪b i, (∫ y, w y • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x ∂μ) (b i)⟫ =
        ∑ i, ∫ y, w y * ⟪b i, fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x (b i)⟫ ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.integral_apply hF2_int_x (b i)]
      have hinner := (innerSL ℝ (b i)).integral_comp_comm (heval_int i)
      simpa only [innerSL_apply_apply, smul_apply, real_inner_smul_right] using hinner.symm
    rw [hsum_eq, ← integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    exact integral_congr_ae (ae_of_all _ fun y ↦ hlap_pt y)
  have hint_inner : Integrable (fun y ↦ w y * ⟪f t x, ∇ (fun z ↦ Gminus t z y) x⟫) μ ∧
      ⟪f t x, ∫ y, w y • ∇ (fun z ↦ Gminus t z y) x ∂μ⟫ =
        ∫ y, w y * ⟪f t x, ∇ (fun z ↦ Gminus t z y) x⟫ ∂μ := by
    refine ⟨((innerSL ℝ (f t x)).integrable_comp hF1_grad_int_x).congr
      (ae_of_all _ fun y ↦ by simp only [innerSL_apply_apply, real_inner_smul_right]), ?_⟩
    have hinner := (innerSL ℝ (f t x)).integral_comp_comm hF1_grad_int_x
    simpa only [innerSL_apply_apply, real_inner_smul_right] using hinner.symm
  have hneg_int : Integrable (fun y ↦ -(w y * deriv (fun s ↦ Gminus s x y) t)) μ := hdt.1.neg
  rw [isLinearHJBSolutionAt_iff, hdt.2.deriv, hgrad_ball x hx_ball, hlap_comm, hint_inner.2,
    ← integral_neg, ← integral_const_mul (Veff t x),
    ← integral_add hneg_int (hG_t_int.const_mul (Veff t x)),
    ← integral_const_mul (1 / 2 : ℝ),
    ← integral_add hint_inner.1 (hlap_int.const_mul (1 / 2 : ℝ))]
  refine integral_congr_ae ?_
  filter_upwards [hPDE] with y hy
  rw [isLinearHJBSolutionAt_iff] at hy
  linear_combination w y * hy

/-- Specialization of `isLinearHJBSolutionAt_integral` to the terminal-cost Hopf-Cole potential
`terminalPsi` with $w(y) = e^{-\varphi(y)}$ under `volume`. -/
theorem isLinearHJBSolutionAt_terminalPsi [MeasureSpace E] (Veff : ℝ → E → ℝ) (f : ℝ → E → E)
    (φ : E → ℝ) (Gminus : ℝ → E → E → ℝ) (t : ℝ) (x : E)
    {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {U : Set E} (hU : U ∈ 𝓝 x) {bound_t bound₁ bound₂ : E → ℝ}
    (hG_t_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y ↦ Real.exp (-φ y) * Gminus s x y) volume)
    (hG_t_int : Integrable (fun y ↦ Real.exp (-φ y) * Gminus t x y) volume)
    (hG'_t_meas : AEStronglyMeasurable
      (fun y ↦ Real.exp (-φ y) * deriv (fun s ↦ Gminus s x y) t) volume)
    (hbound_t_int : Integrable bound_t volume)
    (hbound_t : ∀ᵐ y ∂volume,
      ∀ s ∈ I_t, ‖Real.exp (-φ y) * deriv (fun s' ↦ Gminus s' x y) s‖ ≤ bound_t y)
    (hG_t_diff : ∀ᵐ y ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun s' ↦ Gminus s' x y) s)
    (hG_x_meas : ∀ z ∈ U, AEStronglyMeasurable (fun y ↦ Real.exp (-φ y) * Gminus t z y) volume)
    (hG'_x_meas : ∀ z ∈ U, AEStronglyMeasurable
      (fun y ↦ Real.exp (-φ y) • fderiv ℝ (fun z' ↦ Gminus t z' y) z) volume)
    (hbound₁_int : Integrable bound₁ volume)
    (hbound₁ : ∀ᵐ y ∂volume,
      ∀ z ∈ U, ‖Real.exp (-φ y) • fderiv ℝ (fun z' ↦ Gminus t z' y) z‖ ≤ bound₁ y)
    (hG''_x_meas : AEStronglyMeasurable
      (fun y ↦ Real.exp (-φ y) • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x) volume)
    (hbound₂_int : Integrable bound₂ volume)
    (hbound₂ : ∀ᵐ y ∂volume, ∀ z ∈ U,
      ‖Real.exp (-φ y) • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) z‖ ≤ bound₂ y)
    (hG_x_c2 : ∀ᵐ y ∂volume, ∀ z ∈ U, ContDiffAt ℝ 2 (fun z' ↦ Gminus t z' y) z)
    (hPDE : ∀ᵐ y ∂volume, IsLinearHJBSolutionAt Veff f (fun s z ↦ Gminus s z y) t x) :
    IsLinearHJBSolutionAt Veff f (fun s z ↦ terminalPsi φ (Gminus s) z) t x := by
  rw [show (fun s z ↦ terminalPsi φ (Gminus s) z) =
      fun s z ↦ ∫ y, Real.exp (-φ y) * Gminus s z y from
    funext fun s ↦ funext fun z ↦ terminalPsi_def φ (Gminus s) z]
  exact isLinearHJBSolutionAt_integral Veff f Gminus (fun y ↦ Real.exp (-φ y)) volume t x hI_t
    hU hG_t_meas hG_t_int hG'_t_meas hbound_t_int hbound_t hG_t_diff hG_x_meas hG'_x_meas
    hbound₁_int hbound₁ hG''_x_meas hbound₂_int hbound₂ hG_x_c2 hPDE

/-- Specialization of `isLinearHJBSolutionAt_integral` to the SOT potential `sotPsi` with
$w(y) = p^{(\mathrm{tar})}(y) / G_1^{(+)}(y; 0)$ under `volume`. -/
theorem isLinearHJBSolutionAt_sotPsi [MeasureSpace E] (Veff : ℝ → E → ℝ) (f : ℝ → E → E)
    (ptar : E → ℝ) (Gminus : ℝ → E → E → ℝ) (Gplus1 : E → ℝ) (t : ℝ) (x : E)
    {I_t : Set ℝ} (hI_t : I_t ∈ 𝓝 t) {U : Set E} (hU : U ∈ 𝓝 x) {bound_t bound₁ bound₂ : E → ℝ}
    (hG_t_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y ↦ (ptar y / Gplus1 y) * Gminus s x y) volume)
    (hG_t_int : Integrable (fun y ↦ (ptar y / Gplus1 y) * Gminus t x y) volume)
    (hG'_t_meas : AEStronglyMeasurable
      (fun y ↦ (ptar y / Gplus1 y) * deriv (fun s ↦ Gminus s x y) t) volume)
    (hbound_t_int : Integrable bound_t volume)
    (hbound_t : ∀ᵐ y ∂volume,
      ∀ s ∈ I_t, ‖(ptar y / Gplus1 y) * deriv (fun s' ↦ Gminus s' x y) s‖ ≤ bound_t y)
    (hG_t_diff : ∀ᵐ y ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun s' ↦ Gminus s' x y) s)
    (hG_x_meas : ∀ z ∈ U,
      AEStronglyMeasurable (fun y ↦ (ptar y / Gplus1 y) * Gminus t z y) volume)
    (hG'_x_meas : ∀ z ∈ U, AEStronglyMeasurable
      (fun y ↦ (ptar y / Gplus1 y) • fderiv ℝ (fun z' ↦ Gminus t z' y) z) volume)
    (hbound₁_int : Integrable bound₁ volume)
    (hbound₁ : ∀ᵐ y ∂volume, ∀ z ∈ U,
      ‖(ptar y / Gplus1 y) • fderiv ℝ (fun z' ↦ Gminus t z' y) z‖ ≤ bound₁ y)
    (hG''_x_meas : AEStronglyMeasurable
      (fun y ↦ (ptar y / Gplus1 y) • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) x) volume)
    (hbound₂_int : Integrable bound₂ volume)
    (hbound₂ : ∀ᵐ y ∂volume, ∀ z ∈ U,
      ‖(ptar y / Gplus1 y) • fderiv ℝ (∇ (fun z' ↦ Gminus t z' y)) z‖ ≤ bound₂ y)
    (hG_x_c2 : ∀ᵐ y ∂volume, ∀ z ∈ U, ContDiffAt ℝ 2 (fun z' ↦ Gminus t z' y) z)
    (hPDE : ∀ᵐ y ∂volume, IsLinearHJBSolutionAt Veff f (fun s z ↦ Gminus s z y) t x) :
    IsLinearHJBSolutionAt Veff f (fun s z ↦ sotPsi ptar (Gminus s) Gplus1 z) t x := by
  rw [show (fun s z ↦ sotPsi ptar (Gminus s) Gplus1 z) =
      fun s z ↦ ∫ y, (ptar y / Gplus1 y) * Gminus s z y from funext fun s ↦ funext fun z ↦ by
    rw [sotPsi_def]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)]
  exact isLinearHJBSolutionAt_integral Veff f Gminus (fun y ↦ ptar y / Gplus1 y) volume t x hI_t
    hU hG_t_meas hG_t_int hG'_t_meas hbound_t_int hbound_t hG_t_diff hG_x_meas hG'_x_meas
    hbound₁_int hbound₁ hG''_x_meas hbound₂_int hbound₂ hG_x_c2 hPDE

end GreenSuperposition

section ProductKFP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Product rule for the gradient of $G \, \psi$:
$\nabla(G \, \psi)(x) = G(x) \cdot \nabla \psi(x) + \psi(x) \cdot \nabla G(x)$. -/
private lemma gradient_mul {G ψ : E → ℝ} {x : E}
    (hG : DifferentiableAt ℝ G x) (hψ : DifferentiableAt ℝ ψ x) :
    ∇ (fun z ↦ G z * ψ z) x = G x • ∇ ψ x + ψ x • ∇ G x := by
  apply (toDual ℝ E).injective
  simp only [map_add, map_smul, toDual_gradient]
  rw [fderiv_fun_mul hG hψ, add_comm]

/-- Differentiability of `scoreFromPsi ψ` at a nonzero $C^2$ point. -/
private lemma differentiableAt_scoreFromPsi {ψ : E → ℝ} {x : E}
    (hψ_ne : ψ x ≠ 0) (hψ_x : ContDiffAt ℝ 2 ψ x) :
    DifferentiableAt ℝ (scoreFromPsi ψ) x := by
  have h1 : scoreFromPsi ψ = ∇ (fun z ↦ Real.log (ψ z)) := funext (scoreFromPsi_def _)
  rw [h1]
  exact differentiableAt_gradient (hψ_x.log hψ_ne)

/-- Scaling invariance of the Kolmogorov-Fokker-Planck equation: if $p$ solves KFP for drift
$f + u$, then $c \, p$ also solves KFP. -/
theorem isKFPSolutionAt_const_mul {f u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ} {x : E}
    (c : ℝ) (hp_sol : IsKFPSolutionAt f u p t x)
    (hp_t : DifferentiableAt ℝ (fun s ↦ p s x) t)
    (hfu : DifferentiableAt ℝ (fun z ↦ f t z + u t z) x) (hp_c2 : ContDiffAt ℝ 2 (p t) x) :
    IsKFPSolutionAt f u (fun s z ↦ c * p s z) t x := by
  rw [isKFPSolutionAt_iff] at hp_sol ⊢
  have hdt : deriv (fun s ↦ c * p s x) t = c * deriv (fun s ↦ p s x) t :=
    (hp_t.hasDerivAt.const_mul c).deriv
  have hdiv : pointwiseDiv (fun z ↦ (c * p t z) • (f t z + u t z)) x =
      c * pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x := by
    have hv : DifferentiableAt ℝ (fun z ↦ p t z • (f t z + u t z)) x :=
      (hp_c2.differentiableAt (by simp)).smul hfu
    simpa only [mul_smul] using pointwiseDiv_const_smul c hv
  rw [hdt, hdiv, laplacian_const_mul c hp_c2]
  linear_combination c * hp_sol

/-- **Product KFP theorem (unnormalized):** if $G^{(+)}$ solves the forward Green equation and
$\psi$ solves the linear HJB equation under $(V_{\mathrm{eff}}, f)$ with $\psi_t(x) \ne 0$, then
$p_t(z) = G_t^{(+)}(z) \, \psi_t(z)$ solves the KFP equation with optimal score
$u_t = \nabla \log \psi_t$. -/
theorem isKFPSolutionAt_mul_green {Veff : ℝ → E → ℝ} {f : ℝ → E → E} {Gplus ψ : ℝ → E → ℝ}
    {t : ℝ} {x : E}
    (hG_sol : IsForwardGreenSolutionAt Veff f Gplus t x)
    (hψ_sol : IsLinearHJBSolutionAt Veff f ψ t x) (hψ_ne : ψ t x ≠ 0)
    (hG_t : DifferentiableAt ℝ (fun s ↦ Gplus s x) t)
    (hψ_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t)
    (hG_x : ContDiffAt ℝ 2 (Gplus t) x) (hψ_x : ContDiffAt ℝ 2 (ψ t) x)
    (hf_x : DifferentiableAt ℝ (f t) x) :
    IsKFPSolutionAt f (fun s z ↦ scoreFromPsi (ψ s) z)
      (fun s z ↦ Gplus s z * ψ s z) t x := by
  rw [isForwardGreenSolutionAt_iff] at hG_sol
  rw [isLinearHJBSolutionAt_iff] at hψ_sol
  rw [isKFPSolutionAt_iff]
  have hG_diff := hG_x.differentiableAt (by simp)
  have hψ_diff := hψ_x.differentiableAt (by simp)
  have hu_diff := differentiableAt_scoreFromPsi hψ_ne hψ_x
  have hdt : deriv (fun s ↦ Gplus s x * ψ s x) t =
      deriv (fun s ↦ Gplus s x) t * ψ t x + Gplus t x * deriv (fun s ↦ ψ s x) t :=
    (hG_t.hasDerivAt.mul hψ_t.hasDerivAt).deriv
  have hdiv_G := pointwiseDiv_smul hG_diff hf_x
  have hgrad_mul := gradient_mul hG_diff hψ_diff
  have hu_eq := scoreFromPsi_eq_inv_smul_gradient hψ_diff hψ_ne
  have hdiv_u : pointwiseDiv (scoreFromPsi (ψ t)) x =
      (ψ t x)⁻¹ * Δ (ψ t) x - ((ψ t x) ^ 2)⁻¹ * ‖∇ (ψ t) x‖ ^ 2 := by
    rw [show scoreFromPsi (ψ t) = ∇ (fun z ↦ Real.log (ψ t z)) from funext (scoreFromPsi_def _),
      pointwiseDiv_gradient, laplacian_log_of_ne_zero hψ_ne hψ_x]
  have hdiv_prod := pointwiseDiv_smul (hG_diff.fun_mul hψ_diff) (hf_x.fun_add hu_diff)
  have hdiv_add := pointwiseDiv_add hf_x hu_diff
  have hlap_mul := hG_x.laplacian_fun_mul hψ_x
  rw [hdt, hdiv_prod, hgrad_mul, hu_eq, hdiv_add, hdiv_u, hlap_mul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hG_t_eq : deriv (fun s ↦ Gplus s x) t = -Veff t x * Gplus t x -
      (⟪∇ (Gplus t) x, f t x⟫ + Gplus t x * pointwiseDiv (f t) x) +
      (1 / 2 : ℝ) * Δ (Gplus t) x := by
    rw [← hdiv_G]; linarith
  have hψ_t_eq : deriv (fun s ↦ ψ s x) t =
      Veff t x * ψ t x - ⟪∇ (ψ t) x, f t x⟫ - (1 / 2 : ℝ) * Δ (ψ t) x := by
    rw [real_inner_comm] at hψ_sol; linarith
  rw [hG_t_eq, hψ_t_eq]; field_simp [hψ_ne]; ring

/-- Scaled product KFP theorem for $p_t(z) = c \, G_t^{(+)}(z) \, \psi_t(z)$ (supporting both
terminal-cost normalization and SOT proportionality). -/
theorem isKFPSolutionAt_scaled_green {Veff : ℝ → E → ℝ} {f : ℝ → E → E} {Gplus ψ : ℝ → E → ℝ}
    {t : ℝ} {x : E} (c : ℝ)
    (hG_sol : IsForwardGreenSolutionAt Veff f Gplus t x)
    (hψ_sol : IsLinearHJBSolutionAt Veff f ψ t x) (hψ_ne : ψ t x ≠ 0)
    (hG_t : DifferentiableAt ℝ (fun s ↦ Gplus s x) t)
    (hψ_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t)
    (hG_x : ContDiffAt ℝ 2 (Gplus t) x) (hψ_x : ContDiffAt ℝ 2 (ψ t) x)
    (hf_x : DifferentiableAt ℝ (f t) x) :
    IsKFPSolutionAt f (fun s z ↦ scoreFromPsi (ψ s) z)
      (fun s z ↦ c * (Gplus s z * ψ s z)) t x :=
  isKFPSolutionAt_const_mul c
    (isKFPSolutionAt_mul_green hG_sol hψ_sol hψ_ne hG_t hψ_t hG_x hψ_x hf_x)
    (hG_t.mul hψ_t) (hf_x.add (differentiableAt_scoreFromPsi hψ_ne hψ_x)) (hG_x.mul hψ_x)

/-- **Product KFP theorem for `greenMarginalDensity`:**
$p_t^*(z) = G_t^{(+)}(z) \, \psi_t(z) / \psi_0$ solves the optimal KFP equation. -/
theorem isKFPSolutionAt_greenMarginalDensity {Veff : ℝ → E → ℝ} {f : ℝ → E → E}
    {Gplus ψ : ℝ → E → ℝ} {t : ℝ} {x : E} (ψ₀ : ℝ)
    (hG_sol : IsForwardGreenSolutionAt Veff f Gplus t x)
    (hψ_sol : IsLinearHJBSolutionAt Veff f ψ t x) (hψ_ne : ψ t x ≠ 0)
    (hG_t : DifferentiableAt ℝ (fun s ↦ Gplus s x) t)
    (hψ_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t)
    (hG_x : ContDiffAt ℝ 2 (Gplus t) x) (hψ_x : ContDiffAt ℝ 2 (ψ t) x)
    (hf_x : DifferentiableAt ℝ (f t) x) :
    IsKFPSolutionAt f (fun s z ↦ scoreFromPsi (ψ s) z)
      (fun s z ↦ greenMarginalDensity (Gplus s) (ψ s) ψ₀ z) t x := by
  rw [show (fun s z ↦ greenMarginalDensity (Gplus s) (ψ s) ψ₀ z) =
      fun s z ↦ ψ₀⁻¹ * (Gplus s z * ψ s z) from
    funext fun s ↦ funext fun z ↦ by rw [greenMarginalDensity_apply]; ring]
  exact isKFPSolutionAt_scaled_green ψ₀⁻¹ hG_sol hψ_sol hψ_ne hG_t hψ_t hG_x hψ_x hf_x

/-- **Finite-$N$ empirical KFP linearity (`SI:eq:kfp-per-agent`, `SI:eq:kfp-mf`)**: if each agent
density $p^{(i)}$ solves the KFP PDE under drift $f_t + u_t$, then the empirical average density
$p_t^{(N)} = N^{-1} \sum_{i \in s} p_t^{(i)}$ solves the KFP PDE under the same drift. -/
theorem isKFPSolutionAt_finset_avg {ι : Type*} {s : Finset ι} {f u : ℝ → E → E}
    {p : ι → ℝ → E → ℝ} {t : ℝ} {x : E}
    (hp_sol : ∀ i ∈ s, IsKFPSolutionAt f u (p i) t x)
    (hp_t : ∀ i ∈ s, DifferentiableAt ℝ (fun r ↦ p i r x) t)
    (hfu : DifferentiableAt ℝ (fun z ↦ f t z + u t z) x)
    (hp_c2 : ∀ i ∈ s, ContDiffAt ℝ 2 (p i t) x) :
    IsKFPSolutionAt f u (fun r z ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, p i r z) t x := by
  classical
  have hsum_sol : IsKFPSolutionAt f u (fun r z ↦ ∑ i ∈ s, p i r z) t x := by
    induction s using Finset.induction_on with
    | empty => rw [isKFPSolutionAt_iff]; simp [TauCeti.laplacian_eq_traceL]
    | @insert a s ha ih =>
      have hp_sol' : ∀ i ∈ s, IsKFPSolutionAt f u (p i) t x :=
        fun i hi ↦ hp_sol i (Finset.mem_insert_of_mem hi)
      have hp_t' : ∀ i ∈ s, DifferentiableAt ℝ (fun r ↦ p i r x) t :=
        fun i hi ↦ hp_t i (Finset.mem_insert_of_mem hi)
      have hp_c2' : ∀ i ∈ s, ContDiffAt ℝ 2 (p i t) x :=
        fun i hi ↦ hp_c2 i (Finset.mem_insert_of_mem hi)
      have h_ih := ih hp_sol' hp_t' hp_c2'
      have h_a := hp_sol a (Finset.mem_insert_self a s)
      rw [isKFPSolutionAt_iff] at h_a h_ih ⊢
      have hpa_t := hp_t a (Finset.mem_insert_self a s)
      have hps_t : DifferentiableAt ℝ (fun r ↦ ∑ i ∈ s, p i r x) t :=
        DifferentiableAt.fun_sum fun i hi ↦ hp_t' i hi
      have hpa_c2 := hp_c2 a (Finset.mem_insert_self a s)
      have hps_c2 : ContDiffAt ℝ 2 (fun z ↦ ∑ i ∈ s, p i t z) x :=
        ContDiffAt.sum fun i hi ↦ hp_c2' i hi
      have hdt : deriv (fun r ↦ ∑ i ∈ insert a s, p i r x) t =
          deriv (fun r ↦ p a r x) t + deriv (fun r ↦ ∑ i ∈ s, p i r x) t := by
        simp_rw [Finset.sum_insert ha]
        exact (hpa_t.hasDerivAt.add hps_t.hasDerivAt).deriv
      have hdiv : pointwiseDiv (fun z ↦ (∑ i ∈ insert a s, p i t z) • (f t z + u t z)) x =
          pointwiseDiv (fun z ↦ p a t z • (f t z + u t z)) x +
            pointwiseDiv (fun z ↦ (∑ i ∈ s, p i t z) • (f t z + u t z)) x := by
        have hsum_fn : (fun z ↦ (∑ i ∈ insert a s, p i t z) • (f t z + u t z)) =
            fun z ↦ p a t z • (f t z + u t z) + (∑ i ∈ s, p i t z) • (f t z + u t z) := by
          ext z; rw [Finset.sum_insert ha, add_smul]
        rw [hsum_fn]
        exact pointwiseDiv_add ((hpa_c2.differentiableAt (by simp)).smul hfu)
          ((hps_c2.differentiableAt (by simp)).smul hfu)
      have hlap : Δ (fun z ↦ ∑ i ∈ insert a s, p i t z) x =
          Δ (p a t) x + Δ (fun z ↦ ∑ i ∈ s, p i t z) x := by
        rw [show (fun z ↦ ∑ i ∈ insert a s, p i t z) = p a t + fun z ↦ ∑ i ∈ s, p i t z from
          funext fun z ↦ Finset.sum_insert ha]
        exact hpa_c2.laplacian_add hps_c2
      rw [hdt, hdiv, hlap]
      linear_combination h_a + h_ih
  have hsum_t : DifferentiableAt ℝ (fun r ↦ ∑ i ∈ s, p i r x) t :=
    DifferentiableAt.fun_sum fun i hi ↦ hp_t i hi
  have hsum_c2 : ContDiffAt ℝ 2 (fun z ↦ ∑ i ∈ s, p i t z) x :=
    ContDiffAt.sum fun i hi ↦ hp_c2 i hi
  exact isKFPSolutionAt_const_mul (s.card : ℝ)⁻¹ hsum_sol hsum_t hfu hsum_c2

end ProductKFP

section QuadraticReductionAndGaugeShift

/-- Effective potential of an isotropic quadratic interaction decomposes into the guided quadratic
potential centred at the mean plus a spatial-constant covariance-trace term:
$V^{(\mathrm{eff})}(x) = \frac{\beta}{2}\|x - m\|^2 + \frac{\beta}{2}\mathrm{Tr}\,\Sigma$. -/
theorem effectivePotential_isotropicQuad {ι : Type*} [Fintype ι]
    (β : ℝ) (p : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure p]
    (hp : MemLp id 2 p) (x : EuclideanSpace ℝ ι) :
    effectivePotential (isotropicQuadPotential β) p x =
      guidedQuadPotential β (∫ y, y ∂p) x + (β / 2) * (TauCeti.covMatrix p).trace := by
  rw [effectivePotential_def]
  have hrew : (fun y ↦ isotropicQuadPotential β (x - y)) = fun y ↦ (β / 2) * ‖y - x‖ ^ 2 :=
    funext fun y ↦ by rw [isotropicQuadPotential_apply, norm_sub_rev]
  rw [hrew, integral_const_mul,
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix p hp x,
    norm_sub_rev (∫ y, y ∂p) x, mul_add, guidedQuadPotential_apply]

/-- Equality between the measure-form and density-form effective potentials when
$p = \mathrm{vol} \cdot p_{\mathrm{dens}}$. -/
theorem effectivePotential_withDensity_eq_density {E : Type*} [AddGroup E] [MeasureSpace E]
    (V : E → ℝ) {pDens : E → ℝ} (hp_nn : ∀ y, 0 ≤ pDens y)
    (hp_meas : AEMeasurable pDens volume) (x : E) :
    effectivePotential V (volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y))) x =
      effectivePotentialDensity V pDens x := by
  rw [effectivePotential_def, effectivePotentialDensity_def,
    TauCeti.Probability.integral_withDensity_ofReal hp_meas (ae_of_all _ hp_nn)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [smul_eq_mul, mul_comm])

/-- A nonnegative integrable density with total integral $1$ defines a probability measure via
`Measure.withDensity`. -/
theorem isProbabilityMeasure_withDensity_ofReal {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {pDens : E → ℝ} (hp_nn : ∀ y, 0 ≤ pDens y) (hp_int : Integrable pDens μ)
    (hp_one : ∫ y, pDens y ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (pDens y))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn), hp_one, ENNReal.ofReal_one]

/-- Density-form decomposition of the isotropic quadratic effective potential into the guided
quadratic potential centred at the population mean plus the covariance-trace gauge term. -/
theorem effectivePotentialDensity_isotropicQuad {ι : Type*} [Fintype ι]
    (β : ℝ) {pDens : EuclideanSpace ℝ ι → ℝ} (hp_nn : ∀ y, 0 ≤ pDens y)
    (hp_int : Integrable pDens volume) (hp_one : ∫ y, pDens y = 1)
    (hp_mem : MemLp id 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y))))
    (x : EuclideanSpace ℝ ι) :
    effectivePotentialDensity (isotropicQuadPotential β) pDens x =
      guidedQuadPotential β (∫ y, pDens y • y) x +
        (β / 2) *
          (TauCeti.covMatrix (volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y)))).trace := by
  let p : Measure (EuclideanSpace ℝ ι) := volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y))
  have hp_prob : IsProbabilityMeasure p :=
    isProbabilityMeasure_withDensity_ofReal volume hp_nn hp_int hp_one
  have hm : ∫ y, y ∂p = ∫ y, pDens y • y :=
    TauCeti.Probability.integral_withDensity_ofReal hp_int.aemeasurable (ae_of_all _ hp_nn) id
  rw [← effectivePotential_withDensity_eq_density _ hp_nn hp_int.aemeasurable x,
    effectivePotential_isotropicQuad β p hp_mem x, hm]

section GaugeShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Adding a locally continuous, interval-integrable time-only scalar $c(t)$ to the potential in
the linear HJB equation rescales $\psi_t$ by $\exp(-\int_t^1 c(s)\,\mathrm{d}s)$. -/
theorem isLinearHJBSolutionAt_add_timeScalar_iff (Vguid : ℝ → E → ℝ) (c : ℝ → ℝ)
    (f : ℝ → E → E) (ψ : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hc_int : IntervalIntegrable c volume t 1)
    (hc_meas : StronglyMeasurableAtFilter c (𝓝 t) volume)
    (hc_cont : ContinuousAt c t)
    (hψ_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t)
    (hψ_x : ContDiffAt ℝ 2 (ψ t) x) :
    IsLinearHJBSolutionAt (fun s z ↦ Vguid s z + c s) f
        (fun s z ↦ Real.exp (-∫ r in s..1, c r) * ψ s z) t x ↔
      IsLinearHJBSolutionAt Vguid f ψ t x := by
  rw [isLinearHJBSolutionAt_iff, isLinearHJBSolutionAt_iff]
  let α : ℝ → ℝ := fun s ↦ Real.exp (-∫ r in s..1, c r)
  have hI := intervalIntegral.integral_hasDerivAt_left hc_int hc_meas hc_cont
  have hα_deriv : HasDerivAt α (c t * α t) t := by
    simpa [α, neg_neg, mul_comm] using hI.neg.exp
  have hdt : deriv (fun s ↦ α s * ψ s x) t = c t * α t * ψ t x + α t * deriv (fun s ↦ ψ s x) t :=
    (hα_deriv.mul hψ_t.hasDerivAt).deriv
  have hgrad : ∇ (fun z ↦ α t * ψ t z) x = α t • ∇ (ψ t) x := by
    change ∇ (α t • ψ t) x = α t • ∇ (ψ t) x
    rw [TauCeti.gradient_const_smul (𝕜 := ℝ)]
    simp
  have hlap := laplacian_const_mul (α t) hψ_x
  change -deriv (fun s ↦ α s * ψ s x) t + (Vguid t x + c t) * (α t * ψ t x) =
      ⟪f t x, ∇ (fun z ↦ α t * ψ t z) x⟫ + (1 / 2 : ℝ) * Δ (fun z ↦ α t * ψ t z) x ↔ _
  rw [hdt, hgrad, hlap, inner_smul_right]
  have hiff : -(c t * α t * ψ t x + α t * deriv (fun s ↦ ψ s x) t) +
        (Vguid t x + c t) * (α t * ψ t x) =
        α t * ⟪f t x, ∇ (ψ t) x⟫ + (1 / 2 : ℝ) * (α t * Δ (ψ t) x) ↔
      α t * (-deriv (fun s ↦ ψ s x) t + Vguid t x * ψ t x) =
        α t * (⟪f t x, ∇ (ψ t) x⟫ + (1 / 2 : ℝ) * Δ (ψ t) x) :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  exact hiff.trans (mul_left_cancel_iff_of_pos (Real.exp_pos _))

/-- Adding a locally continuous, interval-integrable time-only scalar $c(t)$ to the potential in
the forward Green equation rescales $G_t^{(+)}$ by $\exp(-\int_0^t c(s)\,\mathrm{d}s)$. -/
theorem isForwardGreenSolutionAt_add_timeScalar_iff (Vguid : ℝ → E → ℝ) (c : ℝ → ℝ)
    (f : ℝ → E → E) (Gplus : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hc_int : IntervalIntegrable c volume 0 t)
    (hc_meas : StronglyMeasurableAtFilter c (𝓝 t) volume)
    (hc_cont : ContinuousAt c t)
    (hG_t : DifferentiableAt ℝ (fun s ↦ Gplus s x) t)
    (hG_x : ContDiffAt ℝ 2 (Gplus t) x) (hf_x : DifferentiableAt ℝ (f t) x) :
    IsForwardGreenSolutionAt (fun s z ↦ Vguid s z + c s) f
        (fun s z ↦ Real.exp (-∫ r in (0 : ℝ)..s, c r) * Gplus s z) t x ↔
      IsForwardGreenSolutionAt Vguid f Gplus t x := by
  rw [isForwardGreenSolutionAt_iff, isForwardGreenSolutionAt_iff]
  let γ : ℝ → ℝ := fun s ↦ Real.exp (-∫ r in (0 : ℝ)..s, c r)
  have hI := intervalIntegral.integral_hasDerivAt_right hc_int hc_meas hc_cont
  have hγ_deriv : HasDerivAt γ (-(c t * γ t)) t := by
    simpa [γ, mul_comm, mul_neg] using hI.neg.exp
  have hdt : deriv (fun s ↦ γ s * Gplus s x) t =
      -(c t * γ t * Gplus t x) + γ t * deriv (fun s ↦ Gplus s x) t := by
    have hmul : deriv (fun s ↦ γ s * Gplus s x) t =
        -(c t * γ t) * Gplus t x + γ t * deriv (fun s ↦ Gplus s x) t :=
      (hγ_deriv.mul hG_t.hasDerivAt).deriv
    rw [hmul]; ring
  have hdiv : pointwiseDiv (fun z ↦ (γ t * Gplus t z) • f t z) x =
      γ t * pointwiseDiv (fun z ↦ Gplus t z • f t z) x := by
    have hv : DifferentiableAt ℝ (fun z ↦ Gplus t z • f t z) x :=
      (hG_x.differentiableAt (by simp)).smul hf_x
    simpa only [mul_smul] using pointwiseDiv_const_smul (γ t) hv
  have hlap := laplacian_const_mul (γ t) hG_x
  change deriv (fun s ↦ γ s * Gplus s x) t + (Vguid t x + c t) * (γ t * Gplus t x) =
      -pointwiseDiv (fun z ↦ (γ t * Gplus t z) • f t z) x +
        (1 / 2 : ℝ) * Δ (fun z ↦ γ t * Gplus t z) x ↔ _
  rw [hdt, hdiv, hlap]
  have hiff : -(c t * γ t * Gplus t x) + γ t * deriv (fun s ↦ Gplus s x) t +
        (Vguid t x + c t) * (γ t * Gplus t x) =
        -(γ t * pointwiseDiv (fun z ↦ Gplus t z • f t z) x) +
          (1 / 2 : ℝ) * (γ t * Δ (Gplus t) x) ↔
      γ t * (deriv (fun s ↦ Gplus s x) t + Vguid t x * Gplus t x) =
        γ t * (-pointwiseDiv (fun z ↦ Gplus t z • f t z) x + (1 / 2 : ℝ) * Δ (Gplus t) x) :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  exact hiff.trans (mul_left_cancel_iff_of_pos (Real.exp_pos _))

end GaugeShift

section ScoreGaugeInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Local congruence of `scoreFromPsi` on a neighborhood of $x$. -/
theorem scoreFromPsi_eventuallyEq {ψ₁ ψ₂ : E → ℝ} {x : E} (h : ψ₁ =ᶠ[𝓝 x] ψ₂) :
    scoreFromPsi ψ₁ x = scoreFromPsi ψ₂ x := by
  rw [scoreFromPsi_def, scoreFromPsi_def]
  apply (toDual ℝ E).injective
  simp only [toDual_gradient]
  exact Filter.EventuallyEq.fderiv_eq (h.mono fun z hz ↦ congrArg Real.log hz)

/-- Invariance of `scoreFromPsi` under multiplication of $\psi$ by a nonzero spatial constant. -/
theorem scoreFromPsi_const_mul {a : ℝ} (ha : a ≠ 0) {ψ : E → ℝ} {x : E}
    (hψ_ne : ψ x ≠ 0) (hψ_cont : ContinuousAt ψ x) :
    scoreFromPsi (fun z ↦ a * ψ z) x = scoreFromPsi ψ x := by
  rw [scoreFromPsi_def, scoreFromPsi_def]
  apply (toDual ℝ E).injective
  simp only [toDual_gradient]
  have hev : (fun z ↦ Real.log (a * ψ z)) =ᶠ[𝓝 x] (fun z ↦ Real.log a + Real.log (ψ z)) :=
    (hψ_cont.eventually_ne hψ_ne).mono fun z hz ↦ Real.log_mul ha hz
  rw [hev.fderiv_eq, fderiv_const_add]

/-- Invariance of `scoreFromPsi` under a time-only gauge rescaling
$\exp(-\int_t^1 c(s)\,\mathrm{d}s)$. -/
theorem scoreFromPsi_gaugeShift (c : ℝ → ℝ) (ψ : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hψ_ne : ψ t x ≠ 0) (hψ_cont : ContinuousAt (ψ t) x) :
    scoreFromPsi (fun z ↦ Real.exp (-∫ r in t..1, c r) * ψ t z) x = scoreFromPsi (ψ t) x :=
  scoreFromPsi_const_mul (Real.exp_ne_zero _) hψ_ne hψ_cont

end ScoreGaugeInvariance

/-- Gauge-shift scaling of the SOT potential: rescaling $G_t^{(-)}$ by
$\exp(-\int_t^1 c(r)\,\mathrm{d}r)$ and $G_1^{(+)}$ by $\exp(-\int_0^1 c(r)\,\mathrm{d}r)$
multiplies `sotPsi` by the spatial constant $\exp(\int_0^t c(r)\,\mathrm{d}r)$. -/
theorem sotPsi_gaugeShift {E : Type*} [MeasureSpace E] (c : ℝ → ℝ) {t : ℝ}
    (hc_int0 : IntervalIntegrable c volume 0 t) (hc_int1 : IntervalIntegrable c volume t 1)
    (ptar : E → ℝ) (Gminus : ℝ → E → E → ℝ) (Gplus1 : E → ℝ) (x : E) :
    sotPsi ptar (fun z y ↦ Real.exp (-∫ r in t..1, c r) * Gminus t z y)
        (fun y ↦ Real.exp (-∫ r in (0 : ℝ)..1, c r) * Gplus1 y) x =
      Real.exp (∫ r in (0 : ℝ)..t, c r) * sotPsi ptar (Gminus t) Gplus1 x := by
  rw [sotPsi_def, sotPsi_def, ← integral_const_mul]
  have hI : (∫ r in (0 : ℝ)..t, c r) + (∫ r in t..1, c r) = ∫ r in (0 : ℝ)..1, c r :=
    intervalIntegral.integral_add_adjacent_intervals hc_int0 hc_int1
  have hexp : Real.exp (-∫ r in t..1, c r) / Real.exp (-∫ r in (0 : ℝ)..1, c r) =
      Real.exp (∫ r in (0 : ℝ)..t, c r) := by
    rw [← Real.exp_sub]; congr 1; linarith
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [← hexp]; ring

/-- Invariance of `sotScore` under a time-only gauge shift in the Green functions. -/
theorem sotScore_gaugeShift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasureSpace E] (c : ℝ → ℝ) {t : ℝ}
    (hc_int0 : IntervalIntegrable c volume 0 t) (hc_int1 : IntervalIntegrable c volume t 1)
    (ptar : E → ℝ) (Gminus : ℝ → E → E → ℝ) (Gplus1 : E → ℝ) (x : E)
    (hsot_ne : sotPsi ptar (Gminus t) Gplus1 x ≠ 0)
    (hsot_cont : ContinuousAt (sotPsi ptar (Gminus t) Gplus1) x) :
    sotScore ptar (fun z y ↦ Real.exp (-∫ r in t..1, c r) * Gminus t z y)
        (fun y ↦ Real.exp (-∫ r in (0 : ℝ)..1, c r) * Gplus1 y) x =
      sotScore ptar (Gminus t) Gplus1 x := by
  rw [sotScore_def, sotScore_def, show
      sotPsi ptar (fun w y ↦ Real.exp (-∫ r in t..1, c r) * Gminus t w y)
        (fun y ↦ Real.exp (-∫ r in (0 : ℝ)..1, c r) * Gplus1 y) =
      fun z ↦ Real.exp (∫ r in (0 : ℝ)..t, c r) * sotPsi ptar (Gminus t) Gplus1 z from
    funext fun z ↦ sotPsi_gaugeShift c hc_int0 hc_int1 ptar Gminus Gplus1 z]
  exact scoreFromPsi_const_mul (Real.exp_ne_zero _) hsot_ne hsot_cont

/-- Gauge-shift invariance of `greenMarginalDensity`: rescaling $G_t^{(+)}$ by
$\exp(-\int_0^t c(r)\,\mathrm{d}r)$, $\psi_t$ by $\exp(-\int_t^1 c(r)\,\mathrm{d}r)$, and
$\psi_0$ by $\exp(-\int_0^1 c(r)\,\mathrm{d}r)$ leaves $p_t^*(x) = G_t^{(+)}(x)\psi_t(x)/\psi_0$
identically invariant. -/
theorem greenMarginalDensity_gaugeShift {E : Type*} (c : ℝ → ℝ) {t : ℝ}
    (hc_int0 : IntervalIntegrable c volume 0 t) (hc_int1 : IntervalIntegrable c volume t 1)
    (Gplus ψ : ℝ → E → ℝ) (ψ₀ : ℝ) (x : E) :
    greenMarginalDensity
        (fun z ↦ Real.exp (-∫ r in (0 : ℝ)..t, c r) * Gplus t z)
        (fun z ↦ Real.exp (-∫ r in t..1, c r) * ψ t z)
        (Real.exp (-∫ r in (0 : ℝ)..1, c r) * ψ₀) x =
      greenMarginalDensity (Gplus t) (ψ t) ψ₀ x := by
  simp only [greenMarginalDensity_apply]
  have hI : (∫ r in (0 : ℝ)..t, c r) + (∫ r in t..1, c r) = ∫ r in (0 : ℝ)..1, c r :=
    intervalIntegral.integral_add_adjacent_intervals hc_int0 hc_int1
  have hdiv : Real.exp (-∫ r in t..1, c r) / Real.exp (-∫ r in (0 : ℝ)..1, c r) =
      Real.exp (∫ r in (0 : ℝ)..t, c r) := by
    rw [← Real.exp_sub]; congr 1; linarith
  have hmul : Real.exp (-∫ r in (0 : ℝ)..t, c r) * Real.exp (∫ r in (0 : ℝ)..t, c r) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (Real.exp (-∫ r in (0 : ℝ)..t, c r) * Gplus t x) *
        ((Real.exp (-∫ r in t..1, c r) * ψ t x) /
          (Real.exp (-∫ r in (0 : ℝ)..1, c r) * ψ₀))
      = (Real.exp (-∫ r in (0 : ℝ)..t, c r) *
          (Real.exp (-∫ r in t..1, c r) / Real.exp (-∫ r in (0 : ℝ)..1, c r))) *
          (Gplus t x * (ψ t x / ψ₀)) := by ring
    _ = 1 * (Gplus t x * (ψ t x / ψ₀)) := by rw [hdiv, hmul]
    _ = Gplus t x * (ψ t x / ψ₀) := one_mul _

/-- **Guided H-PID equivalence (Proposition C.1):** for the isotropic quadratic interaction
potential $V_s(z) = \frac{\beta_s}{2}\|z\|^2$, the MF linear HJB equation under
$V^{(\mathrm{eff})}$ at $(t, x)$ is equivalent to the guided H-PID linear HJB equation with
guidance centre $m_s = \int y \, \mathrm{d}p_s(y)$ via the covariance-trace gauge shift. -/
theorem isLinearHJBSolutionAt_isotropicQuad_gaugeShift_iff {ι : Type*} [Fintype ι]
    (β : ℝ → ℝ) (p : ℝ → Measure (EuclideanSpace ℝ ι))
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ψ : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι)
    [IsProbabilityMeasure (p t)] (hp_mem : MemLp id 2 (p t))
    (hc_int : IntervalIntegrable
      (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) volume t 1)
    (hc_meas : StronglyMeasurableAtFilter
      (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) (𝓝 t) volume)
    (hc_cont : ContinuousAt (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) t)
    (hψ_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t) (hψ_x : ContDiffAt ℝ 2 (ψ t) x) :
    IsLinearHJBSolutionAt
        (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
        (fun s z ↦
          Real.exp (-∫ r in s..1, (β r / 2) * (TauCeti.covMatrix (p r)).trace) * ψ s z) t x ↔
      IsLinearHJBSolutionAt
        (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f ψ t x := by
  let c : ℝ → ℝ := fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace
  let Vguid : ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z
  have hshift := isLinearHJBSolutionAt_add_timeScalar_iff Vguid c f ψ t x hc_int hc_meas hc_cont
    hψ_t hψ_x
  rw [isLinearHJBSolutionAt_iff] at hshift ⊢
  have heff := effectivePotential_isotropicQuad (β t) (p t) hp_mem x
  simpa only [heff, Vguid, c] using hshift

/-- Forward-Green gauge-shift equivalence for `prop:mf-hpid`: under $V_s(z) = \frac{\beta_s}{2}
\|z\|^2$, the forward Green equation for $V^{(\mathrm{eff})}$ reduces via the covariance-trace
factor $\exp(-\int_0^s \frac{\beta_r}{2}\mathrm{Tr}\,\Sigma_r\,\mathrm{d}r)$ to the guided H-PID
forward Green equation centred at $m_s = \int y\,\mathrm{d}p_s(y)$. -/
theorem isForwardGreenSolutionAt_isotropicQuad_gaugeShift_iff {ι : Type*} [Fintype ι]
    (β : ℝ → ℝ) (p : ℝ → Measure (EuclideanSpace ℝ ι))
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (Gplus : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι)
    [IsProbabilityMeasure (p t)] (hp_mem : MemLp id 2 (p t))
    (hc_int : IntervalIntegrable
      (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) volume 0 t)
    (hc_meas : StronglyMeasurableAtFilter
      (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) (𝓝 t) volume)
    (hc_cont : ContinuousAt (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) t)
    (hG_t : DifferentiableAt ℝ (fun s ↦ Gplus s x) t) (hG_x : ContDiffAt ℝ 2 (Gplus t) x)
    (hf_x : DifferentiableAt ℝ (f t) x) :
    IsForwardGreenSolutionAt
        (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
        (fun s z ↦
          Real.exp (-∫ r in (0 : ℝ)..s, (β r / 2) * (TauCeti.covMatrix (p r)).trace) *
            Gplus s z) t x ↔
      IsForwardGreenSolutionAt
        (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f Gplus t x := by
  let c : ℝ → ℝ := fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace
  let Vguid : ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z
  have hshift := isForwardGreenSolutionAt_add_timeScalar_iff Vguid c f Gplus t x hc_int hc_meas
    hc_cont hG_t hG_x hf_x
  rw [isForwardGreenSolutionAt_iff] at hshift ⊢
  have heff := effectivePotential_isotropicQuad (β t) (p t) hp_mem x
  simpa only [heff, Vguid, c] using hshift

/-- **Bundled Proposition C.1 (`prop:mf-hpid`, `SI:eq:Veff-quad`--`SI:eq:u-star-quad`)**: for the
isotropic quadratic potential $V_s(z) = \frac{\beta_s}{2}\|z\|^2$, the effective potential splits
into the guided H-PID potential at $m_s = \mathbb{E}_{p_s}[x]$ plus $\frac{\beta_s}{2}\mathrm{Tr}\,
\Sigma_s$, the MF linear HJB and forward Green PDEs reduce to the guided H-PID PDEs under
covariance-trace gauge factors, and both the SOT optimal control $u_t^*(x)$ and the optimal
marginal density $p_t^*(x)$ are identically gauge-invariant. -/
theorem prop_mf_hpid {ι : Type*} [Fintype ι]
    (β : ℝ → ℝ) (p : ℝ → Measure (EuclideanSpace ℝ ι))
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ψ Gplus : ℝ → EuclideanSpace ℝ ι → ℝ)
    (ptar Gplus1 : EuclideanSpace ℝ ι → ℝ)
    (Gminus : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (ψ₀ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι)
    [IsProbabilityMeasure (p t)] (hp_mem : MemLp id 2 (p t))
    (hc_int0 : IntervalIntegrable
      (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) volume 0 t)
    (hc_int1 : IntervalIntegrable
      (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) volume t 1)
    (hc_meas : StronglyMeasurableAtFilter
      (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) (𝓝 t) volume)
    (hc_cont : ContinuousAt (fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace) t)
    (hψ_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t) (hψ_x : ContDiffAt ℝ 2 (ψ t) x)
    (hG_t : DifferentiableAt ℝ (fun s ↦ Gplus s x) t) (hG_x : ContDiffAt ℝ 2 (Gplus t) x)
    (hf_x : DifferentiableAt ℝ (f t) x)
    (hsot_ne : sotPsi ptar (Gminus t) Gplus1 x ≠ 0)
    (hsot_cont : ContinuousAt (sotPsi ptar (Gminus t) Gplus1) x) :
    let c : ℝ → ℝ := fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace
    effectivePotential (isotropicQuadPotential (β t)) (p t) x =
        guidedQuadPotential (β t) (∫ y, y ∂(p t)) x + c t ∧
      (IsLinearHJBSolutionAt
          (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
          (fun s z ↦ Real.exp (-∫ r in s..1, c r) * ψ s z) t x ↔
        IsLinearHJBSolutionAt
          (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f ψ t x) ∧
      (IsForwardGreenSolutionAt
          (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
          (fun s z ↦ Real.exp (-∫ r in (0 : ℝ)..s, c r) * Gplus s z) t x ↔
        IsForwardGreenSolutionAt
          (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f Gplus t x) ∧
      sotScore ptar (fun z y ↦ Real.exp (-∫ r in t..1, c r) * Gminus t z y)
          (fun y ↦ Real.exp (-∫ r in (0 : ℝ)..1, c r) * Gplus1 y) x =
        sotScore ptar (Gminus t) Gplus1 x ∧
      greenMarginalDensity
          (fun z ↦ Real.exp (-∫ r in (0 : ℝ)..t, c r) * Gplus t z)
          (fun z ↦ Real.exp (-∫ r in t..1, c r) * ψ t z)
          (Real.exp (-∫ r in (0 : ℝ)..1, c r) * ψ₀) x =
        greenMarginalDensity (Gplus t) (ψ t) ψ₀ x :=
  ⟨effectivePotential_isotropicQuad (β t) (p t) hp_mem x,
    isLinearHJBSolutionAt_isotropicQuad_gaugeShift_iff β p f ψ t x hp_mem hc_int1 hc_meas hc_cont
      hψ_t hψ_x,
    isForwardGreenSolutionAt_isotropicQuad_gaugeShift_iff β p f Gplus t x hp_mem hc_int0 hc_meas
      hc_cont hG_t hG_x hf_x,
    sotScore_gaugeShift _ hc_int0 hc_int1 ptar Gminus Gplus1 x hsot_ne hsot_cont,
    greenMarginalDensity_gaugeShift _ hc_int0 hc_int1 Gplus ψ ψ₀ x⟩

end QuadraticReductionAndGaugeShift

section CrossValidation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cross-validation identity (Proposition E.1):** when
$p^*(x) = G^{(+)}(x) \, \psi(x) / \psi_0$ with positive differentiable factors,
$u^*(x) = \nabla \log \psi(x) = \nabla \log p^*(x) - \nabla \log G^{(+)}(x)$. -/
theorem scoreFromPsi_greenMarginalDensity (Gplus ψ : E → ℝ) (ψ₀ : ℝ) {x : E}
    (hG_pos : 0 < Gplus x) (hψ_pos : 0 < ψ x) (hψ₀_pos : 0 < ψ₀)
    (hG_diff : DifferentiableAt ℝ Gplus x) (hψ_diff : DifferentiableAt ℝ ψ x) :
    scoreFromPsi ψ x =
      scoreFromPsi (greenMarginalDensity Gplus ψ ψ₀) x - scoreFromPsi Gplus x := by
  have hψ_div : DifferentiableAt ℝ (fun z ↦ ψ z / ψ₀) x := by
    simpa only [div_eq_mul_inv] using hψ_diff.mul_const ψ₀⁻¹
  have heq : greenMarginalDensity Gplus ψ ψ₀ = fun z ↦ Gplus z * (ψ z / ψ₀) :=
    funext (greenMarginalDensity_apply Gplus ψ ψ₀)
  have hp_diff : DifferentiableAt ℝ (greenMarginalDensity Gplus ψ ψ₀) x := by
    rw [heq]; exact hG_diff.mul hψ_div
  have hp_pos : 0 < greenMarginalDensity Gplus ψ ψ₀ x := by
    rw [greenMarginalDensity_apply]; exact mul_pos hG_pos (div_pos hψ_pos hψ₀_pos)
  rw [scoreFromPsi_eq_inv_smul_gradient hψ_diff hψ_pos.ne',
    scoreFromPsi_eq_inv_smul_gradient hp_diff hp_pos.ne',
    scoreFromPsi_eq_inv_smul_gradient hG_diff hG_pos.ne']
  have hgrad_p : ∇ (greenMarginalDensity Gplus ψ ψ₀) x =
      Gplus x • (ψ₀⁻¹ • ∇ ψ x) + (ψ x / ψ₀) • ∇ Gplus x := by
    rw [heq, gradient_mul hG_diff hψ_div]
    have hgs : ∇ (fun z ↦ ψ z / ψ₀) x = ψ₀⁻¹ • ∇ ψ x := by
      have heq' : (fun z ↦ ψ z / ψ₀) = ψ₀⁻¹ • ψ := by
        ext z; simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
      rw [heq', TauCeti.gradient_const_smul (𝕜 := ℝ)]
      simp
    rw [hgs]
  rw [hgrad_p, greenMarginalDensity_apply]
  simp only [smul_add, smul_smul]
  have h1 : ((Gplus x * (ψ x / ψ₀))⁻¹ * (Gplus x * ψ₀⁻¹)) • ∇ ψ x = (ψ x)⁻¹ • ∇ ψ x := by
    congr 1; field_simp [hG_pos.ne', hψ_pos.ne', hψ₀_pos.ne']
  have h2 : ((Gplus x * (ψ x / ψ₀))⁻¹ * (ψ x / ψ₀)) • ∇ Gplus x = (Gplus x)⁻¹ • ∇ Gplus x := by
    congr 1; field_simp [hG_pos.ne', hψ_pos.ne', hψ₀_pos.ne']
  rw [h1, h2]
  exact (add_sub_cancel_right _ _).symm

/-- Time-indexed form of the cross-validation score identity:
`scoreFromPsi (ψ t) x = scoreFromPsi (p t) x - scoreFromPsi (Gplus t) x`. -/
theorem scoreFromPsi_greenMarginalDensity_at {p Gplus ψ : ℝ → E → ℝ} {ψ₀ t : ℝ} {x : E}
    (hp : p t = greenMarginalDensity (Gplus t) (ψ t) ψ₀)
    (hG_pos : 0 < Gplus t x) (hψ_pos : 0 < ψ t x) (hψ₀_pos : 0 < ψ₀)
    (hG_diff : DifferentiableAt ℝ (Gplus t) x) (hψ_diff : DifferentiableAt ℝ (ψ t) x) :
    scoreFromPsi (ψ t) x = scoreFromPsi (p t) x - scoreFromPsi (Gplus t) x := by
  rw [hp]
  exact scoreFromPsi_greenMarginalDensity (Gplus t) (ψ t) ψ₀ hG_pos hψ_pos hψ₀_pos hG_diff hψ_diff

/-- **Stationary drift corollary:** when the marginal density satisfies
$p_t(z) = G_t^{(+)}(z) \, \psi_t(z) / \psi_0$ and coincides with $c \, G_t^{(+)}(z)$ ($c > 0$) on
a neighborhood of $x$, no corrective score is needed: `scoreFromPsi (ψ t) x = 0`. -/
theorem scoreFromPsi_eq_zero_of_stationary {p Gplus ψ : ℝ → E → ℝ} {ψ₀ c t : ℝ} {x : E}
    (hp : p t = greenMarginalDensity (Gplus t) (ψ t) ψ₀)
    (hstat : p t =ᶠ[𝓝 x] fun z ↦ c * Gplus t z)
    (hc_pos : 0 < c) (hG_pos : 0 < Gplus t x) (hψ_pos : 0 < ψ t x) (hψ₀_pos : 0 < ψ₀)
    (hG_diff : DifferentiableAt ℝ (Gplus t) x) (hψ_diff : DifferentiableAt ℝ (ψ t) x) :
    scoreFromPsi (ψ t) x = 0 := by
  rw [scoreFromPsi_greenMarginalDensity_at hp hG_pos hψ_pos hψ₀_pos hG_diff hψ_diff,
    scoreFromPsi_eventuallyEq hstat,
    scoreFromPsi_const_mul hc_pos.ne' hG_pos.ne' hG_diff.continuousAt, sub_self]

/-- **SOT stationary-target corollary (`mf_arXiv02_23_26.tex:1993-1996`)**: when $V_t = 0$ and the
base drift already produces $G_1^{(+)}(\cdot; 0) = p^{(\mathrm{tar})}$ everywhere (with
$p^{(\mathrm{tar})} \neq 0$) while backward transition kernels integrate to $1$ near $x$,
$\psi_t \equiv 1$ near $x$ and the SOT optimal corrective score vanishes: $u_t^*(x) = 0$. -/
theorem sotScore_eq_zero_of_stationary_target {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [CompleteSpace E'] [MeasureSpace E']
    (ptar : E' → ℝ) (Gminus : E' → E' → ℝ) (Gplus1 : E' → ℝ) (x : E')
    (hstat : ∀ y, Gplus1 y = ptar y) (hptar_ne : ∀ y, ptar y ≠ 0)
    (hmarg : (fun z ↦ ∫ y, Gminus z y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    (sotPsi ptar Gminus Gplus1 =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) ∧
      sotScore ptar Gminus Gplus1 x = 0 := by
  have hpsi : sotPsi ptar Gminus Gplus1 =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    refine hmarg.mono fun z hz ↦ ?_
    rw [sotPsi_def]
    have hint : (fun y ↦ ptar y * (Gminus z y / Gplus1 y)) = fun y ↦ Gminus z y := by
      ext y
      rw [hstat y, mul_div_cancel₀ _ (hptar_ne y)]
    simpa [hint] using hz
  refine ⟨hpsi, ?_⟩
  rw [sotScore_def, scoreFromPsi_eventuallyEq hpsi, scoreFromPsi_def]
  simp

end CrossValidation

/-- Zero guidance recovers the isotropic quadratic potential. -/
theorem guidedQuadPotential_zero_eq_isotropicQuadPotential
    {E : Type*} [SeminormedAddCommGroup E] (β : ℝ) (x : E) :
    guidedQuadPotential β 0 x = isotropicQuadPotential β x := by
  simp [guidedQuadPotential_apply, isotropicQuadPotential_apply]

end Papers.arxiv_2605_00007
