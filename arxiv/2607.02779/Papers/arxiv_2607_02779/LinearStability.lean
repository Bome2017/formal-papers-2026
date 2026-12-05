module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RobinInversion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Linear Stability Analysis Along $\alpha = -\beta$

Formalization of Section 5 ("Stability of solutions along $\alpha = -\beta$") of
Georgia R. Weatherley, Adrianne L. Jenner, and Michael C. Dallaston,
*Invading and receding travelling waves of the Fisher-KPP equation with a mass-conserving,
moving boundary* (`arXiv:2607.02779`), built on `PaperLib.Analysis.Fourier.RobinHalfLine` and
`PaperLib.Analysis.Fourier.RobinInversion`:

1. Linearized Robin PDE `HasLinearizedRobinPDE` and perturbation residuals around `u = 1 + w`.
2. Modal ODE `(d/dt) û = -(k^2 + 1) û` under `Fourier.robinTransform α` and ODE uniqueness.
3. Classical PDE verification and `t = 0` recovery for `robinContSol`, `robinBoundSol`, and
   `robinGeneralSol`, plus bound-state transform orthogonality `robinTransform_robinBoundSol`.
4. Uniform `O(e^{-t})` continuous-spectrum decay and the stability trichotomy at `α = -1`.
5. Exact compiled-source discrepancy witnesses: `pointwiseExpBound_fails_witness` (`α = 1`,
   `u₀(x) = x^2 e^x`) and `paperBoundCoeff_sign_fails_witness` (`α < 0`, `u₀(x) = e^{-α x}`).

## Main declarations

* `HasLinearizedRobinPDE`, `hasLinearizedRobinPDE_iff`, `steadyState_reaction_residual`,
  `steadyState_velocity_residual`, `steadyState_boundaryFlux_residual`
* `hasDerivAt_robinTransform_of_linearizedRobinPDE`, `modal_ode_unique_Ici`, `modal_ode_unique`
* `robinContSol`, `robinBoundSol`, `robinGeneralSol`, `hasLinearizedRobinPDE_robinContSol`,
  `robinContSol_zero_eq`, `hasLinearizedRobinPDE_robinBoundSol`, `robinTransform_robinBoundSol`,
  `hasLinearizedRobinPDE_robinGeneralSol`, `robinGeneralSol_zero_eq`
* `abs_robinContSol_le_exp_neg_of_spectralIntegrable`, `abs_robinContSol_le_exp_neg_of_ge`,
  `tendsto_robinContSol_atTop`, `tendsto_robinBoundSol_zero_of_gt_neg_one`,
  `tendsto_robinGeneralSol_zero_of_gt_neg_one`, `robinBoundSol_neg_one`,
  `tendsto_robinGeneralSol_neg_one`, `tendsto_abs_robinGeneralSol_atTop_of_lt_neg_one`,
  `tendsto_abs_robinGeneralSol_boundState_atTop`,
  `tendsto_abs_robinGeneralSol_of_nonneg_continuous`
* `pointwiseExpBound_fails_witness`, `paperBoundCoeff_sign_fails_witness`

## Source correspondence

Section 5 of `arXiv:2607.02779`.

## Formalization Notes

Two compiled-source discrepancies in Section 5 of `arXiv:2607.02779` are witnessed:
1. Line 408 states a pointwise bound `e^{-t} ũ(x, 0)` for the `α > 0` continuous-spectrum
   solution; `pointwiseExpBound_fails_witness` exhibits `u₀(x) = x^2 e^x` at `α = 1` with
   `u₀(0) = 0 < robinContSol 1 u₀ 0 t` for all `t > 0`, while the decay theorems prove the
   repaired uniform `O(e^{-t})` bounds.
2. Line 420 writes `C = 2 α ∫_{-∞}^0 e^{-α x} ũ(x, 0) dx` (omitting the minus sign);
   `paperBoundCoeff_sign_fails_witness` verifies this gives `-1` instead of `1` on `e^{-α x}`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace Papers.arxiv_2607_02779

/-! ### 1. Linearized Robin PDE and perturbation residuals around $u \equiv 1$ -/

/-- A function `u : ℝ → ℝ → ℝ` solves the linearized half-line reaction-diffusion PDE with Robin
boundary condition at `x = 0`:
1. `u_t(x, t) = u_xx(x, t) - u(x, t)` for all `t > 0` and `x ≤ 0`;
2. `u_x(0, t) + α * u(0, t) = 0` for all `t > 0`;
3. `lim_{x → -∞} u(x, t) = 0` for all `t > 0`. -/
def HasLinearizedRobinPDE (α : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ x ≤ 0, ∃ ux uxx ut,
    HasDerivAt (fun y ↦ u y t) ux x ∧
    HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) uxx x ∧
    HasDerivAt (fun s ↦ u x s) ut t ∧ ut = uxx - u x t) ∧
  (∀ t > 0, deriv (fun y ↦ u y t) 0 + α * u 0 t = 0) ∧
  (∀ t > 0, Tendsto (fun x ↦ u x t) atBot (𝓝 0))

/-- Unfolded characterization of `HasLinearizedRobinPDE`. -/
theorem hasLinearizedRobinPDE_iff (α : ℝ) (u : ℝ → ℝ → ℝ) :
    HasLinearizedRobinPDE α u ↔
      (∀ t > 0, ∀ x ≤ 0, ∃ ux uxx ut,
        HasDerivAt (fun y ↦ u y t) ux x ∧
        HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) uxx x ∧
        HasDerivAt (fun s ↦ u x s) ut t ∧ ut = uxx - u x t) ∧
      (∀ t > 0, deriv (fun y ↦ u y t) 0 + α * u 0 t = 0) ∧
      (∀ t > 0, Tendsto (fun x ↦ u x t) atBot (𝓝 0)) := by rfl

/-- Exact logistic reaction expansion around `u = 1 + w`:
`(1 + w)(1 - (1 + w)) = -w - w^2`, whose linear part `-w` gives `\label{SS gov equ}`. -/
theorem steadyState_reaction_residual (w : ℝ) : (1 + w) * (1 - (1 + w)) = -w - w ^ 2 := by ring

/-- Along `β = -α`, the linear boundary velocity law at `u = 1 + w` equals `α w`. -/
theorem steadyState_velocity_residual (α w : ℝ) : α * (1 + w) + (-α) = α * w := by ring

/-- Exact mass-conserving boundary flux expansion around `u = 1 + w` along `β = -α`:
`-(1 + w)(α(1 + w) - α) = -α w - α w^2`, whose linear part `-α w` yields `\label{SS BC}`. -/
theorem steadyState_boundaryFlux_residual (α w : ℝ) :
    -(1 + w) * (α * (1 + w) + (-α)) = -α * w - α * w ^ 2 := by ring

/-! ### 2. Generalized Robin Fourier transform modal ODE -/

/-- Applying `Fourier.robinTransform α` to a classical solution `u` of `HasLinearizedRobinPDE α`
with dominated time differentiation and integrable second spatial derivative on `(-∞, 0]` yields
the modal ODE `(d/dt) û(k, t) = -(k^2 + 1) û(k, t)`. -/
theorem hasDerivAt_robinTransform_of_linearizedRobinPDE {α t₀ δ : ℝ} {u ut : ℝ → ℝ → ℝ}
    {bound : ℝ → ℝ} (hpde : HasLinearizedRobinPDE α u) (ht₀ : 0 < t₀) (hδ : 0 < δ)
    (hu_int : ∀ t ∈ Metric.ball t₀ δ, IntegrableOn (fun x ↦ u x t) (Iic 0))
    (huxx_int : IntegrableOn (fun x ↦ deriv (deriv (fun y ↦ u y t₀)) x) (Iic 0))
    (hux_bot : Tendsto (fun x ↦ deriv (fun y ↦ u y t₀) x) atBot (𝓝 0))
    (hut_meas : AEStronglyMeasurable (fun x ↦ ut x t₀) (volume.restrict (Iic 0)))
    (hbound_int : IntegrableOn bound (Iic 0))
    (hut_bound : ∀ᵐ x ∂volume.restrict (Iic 0), ∀ t ∈ Metric.ball t₀ δ, ‖ut x t‖ ≤ bound x)
    (hut_deriv : ∀ᵐ x ∂volume.restrict (Iic 0), ∀ t ∈ Metric.ball t₀ δ,
      HasDerivAt (fun s ↦ u x s) (ut x t) t) (k : ℝ) :
    HasDerivAt (fun t ↦ Fourier.robinTransform α (fun x ↦ u x t) k)
      (-(k ^ 2 + 1) * Fourier.robinTransform α (fun x ↦ u x t₀) k) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ u x t * Fourier.robinKernel α k x
  let F' : ℝ → ℝ → ℝ := fun t x ↦ ut x t * Fourier.robinKernel α k x
  have hK_cont : Continuous (Fourier.robinKernel α k) :=
    (Fourier.continuous_robinKernel α).comp (continuous_const.prodMk continuous_id)
  have hball : Metric.ball t₀ δ ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Iic 0)) := by
    filter_upwards [hball] with t ht
    exact (Fourier.integrableOn_mul_robinKernel (hu_int t ht)).aestronglyMeasurable
  have hu0_int : IntegrableOn (fun x ↦ u x t₀) (Iic 0) := hu_int t₀ (Metric.mem_ball_self hδ)
  have hF'_bound : ∀ᵐ x ∂volume.restrict (Iic 0), ∀ t ∈ Metric.ball t₀ δ,
      ‖F' t x‖ ≤ (|k| + |α|) * bound x := by
    filter_upwards [hut_bound] with x hx t ht
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul (Fourier.abs_robinKernel_le α k x)
      (by simpa [Real.norm_eq_abs] using hx t ht) (abs_nonneg _) (by positivity)
  have hF_diff : ∀ᵐ x ∂volume.restrict (Iic 0), ∀ t ∈ Metric.ball t₀ δ,
      HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    filter_upwards [hut_deriv] with x hx t ht
    exact (hx t ht).mul_const (Fourier.robinKernel α k x)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas
    (Fourier.integrableOn_mul_robinKernel hu0_int)
    (hut_meas.mul hK_cont.aestronglyMeasurable) hF'_bound
    (hbound_int.const_mul (|k| + |α|)) hF_diff).2
  have hut_eq : ∀ᵐ x ∂volume.restrict (Iic 0),
      ut x t₀ = deriv (deriv (fun y ↦ u y t₀)) x - u x t₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Iic, hut_deriv] with x hx hxd
    obtain ⟨_, uxx, ut', _, huxx, hut', hrel⟩ := hpde.1 t₀ ht₀ x hx
    rw [(hxd t₀ (Metric.mem_ball_self hδ)).unique hut', hrel, huxx.deriv]
  have hibp := Fourier.robinTransform_second_deriv
    (fun x hx ↦ by obtain ⟨_, _, _, hux, _, _, _⟩ := hpde.1 t₀ ht₀ x hx; rwa [hux.deriv])
    (fun x hx ↦ by obtain ⟨_, _, _, _, huxx, _, _⟩ := hpde.1 t₀ ht₀ x hx; rwa [huxx.deriv])
    hu0_int huxx_int (hpde.2.2 t₀ ht₀) hux_bot (hpde.2.1 t₀ ht₀) k
  have hint_eq : ∫ x in Iic (0 : ℝ), F' t₀ x =
      -(k ^ 2 + 1) * Fourier.robinTransform α (fun x ↦ u x t₀) k := by
    have hcongr : ∫ x in Iic (0 : ℝ), F' t₀ x =
        ∫ x in Iic (0 : ℝ),
          (deriv (deriv (fun y ↦ u y t₀)) x * Fourier.robinKernel α k x -
            u x t₀ * Fourier.robinKernel α k x) :=
      integral_congr_ae (by filter_upwards [hut_eq] with x hx; dsimp only [F']; rw [hx, sub_mul])
    rw [hcongr, integral_sub (Fourier.integrableOn_mul_robinKernel huxx_int)
      (Fourier.integrableOn_mul_robinKernel hu0_int),
      ← Fourier.robinTransform_def, ← Fourier.robinTransform_def, hibp]
    ring
  rw [← hint_eq]; simp_rw [Fourier.robinTransform_def]; exact hparam

/-- Helper: a function with zero derivative on `[a, b]` has equal endpoint values. -/
private lemma eq_of_hasDerivAt_zero_Icc {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : ∀ s ∈ Icc a b, HasDerivAt h 0 s) : h b = h a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h hlt
      (fun s hs ↦ (hh s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    rw [(hh c ⟨hc.1.le, hc.2.le⟩).deriv] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

/-- Integrating factor derivative for the modal ODE `g'(s) = -(k^2 + 1) g(s)`. -/
private lemma modal_ode_mul_exp_deriv_zero {g : ℝ → ℝ} {k s : ℝ}
    (hderiv : HasDerivAt g (-(k ^ 2 + 1) * g s) s) :
    HasDerivAt (fun r ↦ g r * Real.exp ((k ^ 2 + 1) * r)) 0 s := by
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp ((k ^ 2 + 1) * r))
      (Real.exp ((k ^ 2 + 1) * s) * (k ^ 2 + 1)) s :=
    (Real.hasDerivAt_exp ((k ^ 2 + 1) * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul (k ^ 2 + 1))
  exact (hderiv.mul hexp).congr_deriv (by ring)

/-- Uniqueness of solutions to the modal ODE `g'(t) = -(k^2 + 1) g(t)` on `[0, ∞)`:
any solution satisfies `g(t) = g(0) * exp (-(k^2 + 1) * t)` for all `t ≥ 0`. -/
theorem modal_ode_unique_Ici {g : ℝ → ℝ} {k : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt g (-(k ^ 2 + 1) * g t) t) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 * Real.exp (-(k ^ 2 + 1) * t) := by
  have hh_eq : g t * Real.exp ((k ^ 2 + 1) * t) = g 0 := by
    simpa using eq_of_hasDerivAt_zero_Icc ht fun s hs ↦ modal_ode_mul_exp_deriv_zero (hderiv s hs.1)
  calc g t = g t * Real.exp ((k ^ 2 + 1) * t) * Real.exp (-(k ^ 2 + 1) * t) := by
        rw [mul_assoc, ← Real.exp_add, show (k ^ 2 + 1) * t + -(k ^ 2 + 1) * t = 0 by ring,
          Real.exp_zero, mul_one]
    _ = g 0 * Real.exp (-(k ^ 2 + 1) * t) := by rw [hh_eq]

/-- Global uniqueness of solutions to the modal ODE `g'(t) = -(k^2 + 1) g(t)` on `ℝ`:
any solution satisfies `g(t) = g(0) * exp (-(k^2 + 1) * t)` for all `t ∈ ℝ`. -/
theorem modal_ode_unique {g : ℝ → ℝ} {k : ℝ}
    (hderiv : ∀ t, HasDerivAt g (-(k ^ 2 + 1) * g t) t) (t : ℝ) :
    g t = g 0 * Real.exp (-(k ^ 2 + 1) * t) := by
  have hh_eq : g t * Real.exp ((k ^ 2 + 1) * t) = g 0 := by
    rcases le_total 0 t with ht | ht
    · simpa using eq_of_hasDerivAt_zero_Icc ht fun s _ ↦ modal_ode_mul_exp_deriv_zero (hderiv s)
    · simpa using
        (eq_of_hasDerivAt_zero_Icc ht fun s _ ↦ modal_ode_mul_exp_deriv_zero (hderiv s)).symm
  calc g t = g t * Real.exp ((k ^ 2 + 1) * t) * Real.exp (-(k ^ 2 + 1) * t) := by
        rw [mul_assoc, ← Real.exp_add, show (k ^ 2 + 1) * t + -(k ^ 2 + 1) * t = 0 by ring,
          Real.exp_zero, mul_one]
    _ = g 0 * Real.exp (-(k ^ 2 + 1) * t) := by rw [hh_eq]

/-! ### 3. Continuous-spectrum, bound-state, and general half-line Robin solutions -/

/-- Continuous-spectrum inverse Robin Fourier solution for the linearized perturbation PDE:
`robinContSol α u₀ x t = F_α⁻¹(k ↦ F_α u₀(k) * exp (-(k^2 + 1) t))(x)`. -/
noncomputable def robinContSol (α : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Fourier.robinInvTransform α
    (fun k ↦ Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) x

/-- Unfolded definition of `robinContSol`. -/
theorem robinContSol_def (α : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    robinContSol α u₀ x t = Fourier.robinInvTransform α
      (fun k ↦ Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) x := by rfl

/-- Particular bound-state solution of the linearized Robin PDE:
`robinBoundSol α C x t = C * robinBoundState α x * exp ((α^2 - 1) * t)`. -/
noncomputable def robinBoundSol (α C x t : ℝ) : ℝ :=
  C * Fourier.robinBoundState α x * Real.exp ((α ^ 2 - 1) * t)

/-- Unfolded definition of `robinBoundSol`. -/
theorem robinBoundSol_def (α C x t : ℝ) :
    robinBoundSol α C x t = C * Fourier.robinBoundState α x * Real.exp ((α ^ 2 - 1) * t) := by rfl

/-- Combined exponential form `C * exp (-α x + (α^2 - 1) t)` of `robinBoundSol`. -/
theorem robinBoundSol_eq_exp (α C x t : ℝ) :
    robinBoundSol α C x t = C * Real.exp (-α * x + (α ^ 2 - 1) * t) := by
  rw [robinBoundSol_def, Fourier.robinBoundState_def, mul_assoc, ← Real.exp_add]

/-- General solution of the linearized Robin PDE for `α < 0`, combining
the continuous-spectrum integral `robinContSol` and the normalized bound-state projection
`robinBoundSol α (Fourier.robinBoundCoeff α u₀)`. -/
noncomputable def robinGeneralSol (α : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  robinContSol α u₀ x t + robinBoundSol α (Fourier.robinBoundCoeff α u₀) x t

/-- Unfolded definition of `robinGeneralSol`. -/
theorem robinGeneralSol_def (α : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    robinGeneralSol α u₀ x t =
      robinContSol α u₀ x t + robinBoundSol α (Fourier.robinBoundCoeff α u₀) x t := by rfl

/-- Integrability of `k ↦ k^n * exp (-b * k^2)` on `(0, ∞)` for any `n : ℕ` and `b > 0`. -/
private lemma integrableOn_pow_mul_exp_neg_mul_sq_Ioi {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun k : ℝ ↦ k ^ n * Real.exp (-b * k ^ 2)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_sq hb
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))).congr_fun
    (fun k _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi

/-- Weighted Gaussian-polynomial majorant integrability on `(0, ∞)` for `α ≠ 0`, `b > 0`,
`u₀ ∈ L¹(-∞, 0]`, and any polynomial degree `n : ℕ`. -/
private lemma integrableOn_robinWeight_pow_gaussian {α b : ℝ} (hα : α ≠ 0) (hb : 0 < b)
    {u₀ : ℝ → ℝ} (hu₀ : IntegrableOn u₀ (Iic 0)) (n : ℕ) :
    IntegrableOn (fun k : ℝ ↦ (2 / (π * (α ^ 2 + k ^ 2))) * |Fourier.robinTransform α u₀ k| *
      k ^ n * (|k| + |α|) * Real.exp (-b * k ^ 2)) (Ioi 0) := by
  let L : ℝ := ∫ x in Iic (0 : ℝ), |u₀ x|
  have hpi : 0 < π := Real.pi_pos; have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hdom : IntegrableOn (fun k : ℝ ↦ (2 * L / (π * α ^ 2)) *
      (k ^ (n + 2) * Real.exp (-b * k ^ 2) + (2 * |α|) * (k ^ (n + 1) * Real.exp (-b * k ^ 2)) +
        α ^ 2 * (k ^ n * Real.exp (-b * k ^ 2)))) (Ioi 0) :=
    (((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb (n + 2)).add
      ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb (n + 1)).const_mul (2 * |α|))).add
      ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb n).const_mul (α ^ 2))).const_mul _
  have hmeas : AEStronglyMeasurable (fun k : ℝ ↦ (2 / (π * (α ^ 2 + k ^ 2))) *
      |Fourier.robinTransform α u₀ k| * k ^ n * (|k| + |α|) * Real.exp (-b * k ^ 2))
      (volume.restrict (Ioi 0)) :=
    (((((by fun_prop : Measurable fun k : ℝ ↦ 2 / (π * (α ^ 2 + k ^ 2))).aestronglyMeasurable.mul
      (continuous_abs.comp (Fourier.continuous_robinTransform hu₀)).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun k : ℝ ↦ k ^ n).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun k : ℝ ↦ |k| + |α|).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun k : ℝ ↦ Real.exp (-b * k ^ 2)).aestronglyMeasurable)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk_pos : 0 < k := hk; have hL_nn : 0 ≤ L := integral_nonneg fun _ ↦ abs_nonneg _
  have hden_le : 2 / (π * (α ^ 2 + k ^ 2)) ≤ 2 / (π * α ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg k, hpi])
  have htr_le : |Fourier.robinTransform α u₀ k| ≤ (k + |α|) * L := by
    simpa [abs_of_pos hk_pos] using Fourier.abs_robinTransform_le (α := α) hu₀ k
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hk_pos]
  calc (2 / (π * (α ^ 2 + k ^ 2))) * |Fourier.robinTransform α u₀ k| *
        k ^ n * (k + |α|) * Real.exp (-b * k ^ 2)
      ≤ (2 / (π * α ^ 2)) * ((k + |α|) * L) * k ^ n * (k + |α|) * Real.exp (-b * k ^ 2) := by
        gcongr
    _ = _ := by rw [← sq_abs α]; ring

/-- Pointwise norm bound for `robinContSol` integrands and their derivatives. -/
private lemma norm_robinContIntegrand_le {α k t b y M : ℝ} {u₀ : ℝ → ℝ}
    (hk : 0 < k) (hbt : b ≤ t) (ht : 0 ≤ t) (hy : |y| ≤ M) :
    ‖(2 / (π * (α ^ 2 + k ^ 2))) *
        (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) * y‖ ≤
      (2 / (π * (α ^ 2 + k ^ 2))) * |Fourier.robinTransform α u₀ k| * M *
        Real.exp (-b * k ^ 2) := by
  have hpi : 0 < π := Real.pi_pos; have hden : 0 < π * (α ^ 2 + k ^ 2) := by positivity
  have hexp : Real.exp (-(k ^ 2 + 1) * t) ≤ Real.exp (-b * k ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg k])
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden, abs_of_pos (Real.exp_pos _)]
  calc 2 / (π * (α ^ 2 + k ^ 2)) *
        (|Fourier.robinTransform α u₀ k| * Real.exp (-(k ^ 2 + 1) * t)) * |y|
      ≤ 2 / (π * (α ^ 2 + k ^ 2)) *
        (|Fourier.robinTransform α u₀ k| * Real.exp (-b * k ^ 2)) * M := by gcongr
    _ = _ := by ring

/-- Unified integrability criterion for `robinContSol` spectral integrands with polynomial growth
`|g k| ≤ k^n * (|k| + |α|)` on `(0, ∞)`. -/
private lemma integrableOn_robinContSol_mul {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {u₀ : ℝ → ℝ} (hu₀ : IntegrableOn u₀ (Iic 0)) {g : ℝ → ℝ} (n : ℕ)
    (hg_cont : Continuous g) (hg_bd : ∀ k > (0 : ℝ), |g k| ≤ k ^ n * (|k| + |α|)) :
    IntegrableOn (fun k : ℝ ↦ (2 / (π * (α ^ 2 + k ^ 2))) *
      (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) * g k) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun k : ℝ ↦ (2 / (π * (α ^ 2 + k ^ 2))) *
      (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) * g k)
      (volume.restrict (Ioi 0)) :=
    (((by fun_prop : Measurable fun k : ℝ ↦ 2 / (π * (α ^ 2 + k ^ 2))).aestronglyMeasurable.mul
      ((Fourier.continuous_robinTransform hu₀).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun k : ℝ ↦
          Real.exp (-(k ^ 2 + 1) * t)).aestronglyMeasurable)).mul
      hg_cont.aestronglyMeasurable)
  refine (integrableOn_robinWeight_pow_gaussian hα ht hu₀ n).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  exact (norm_robinContIntegrand_le hk le_rfl ht.le (hg_bd k hk)).trans_eq (by ring)

/-- Bound `|deriv (Fourier.robinKernel α k) x| ≤ k ^ 1 * (|k| + |α|)` for `k > 0`. -/
private lemma abs_deriv_robinKernel_le_pos {α k : ℝ} (hk : 0 < k) (x : ℝ) :
    |deriv (Fourier.robinKernel α k) x| ≤ k ^ 1 * (|k| + |α|) :=
  (Fourier.abs_deriv_robinKernel_le α k x).trans_eq (by rw [abs_of_pos hk, pow_one])

/-- Integrability of `w(k) * robinKernel α k x` on `(0, ∞)`. -/
private lemma integrableOn_robinContSol_val {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {u₀ : ℝ → ℝ} (hu₀ : IntegrableOn u₀ (Iic 0)) (x : ℝ) :
    IntegrableOn (fun k : ℝ ↦ (2 / (π * (α ^ 2 + k ^ 2))) *
      (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) *
      Fourier.robinKernel α k x) (Ioi 0) :=
  integrableOn_robinContSol_mul hα ht hu₀ (g := fun k ↦ Fourier.robinKernel α k x) 0
    ((Fourier.continuous_robinKernel α).comp (continuous_id.prodMk continuous_const))
    fun k _ ↦ by rw [pow_zero, one_mul]; exact Fourier.abs_robinKernel_le α k x

/-- Integrability of `w(k) * deriv (robinKernel α k) x` on `(0, ∞)`. -/
private lemma integrableOn_robinContSol_dx {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {u₀ : ℝ → ℝ} (hu₀ : IntegrableOn u₀ (Iic 0)) (x : ℝ) :
    IntegrableOn (fun k : ℝ ↦ (2 / (π * (α ^ 2 + k ^ 2))) *
      (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) *
      deriv (Fourier.robinKernel α k) x) (Ioi 0) :=
  integrableOn_robinContSol_mul hα ht hu₀ (g := fun k ↦ deriv (Fourier.robinKernel α k) x) 1
    (by simp_rw [Fourier.deriv_robinKernel]; fun_prop) fun k hk ↦ abs_deriv_robinKernel_le_pos hk x

/-- First spatial derivative of `robinContSol α u₀ (·) t` for `α ≠ 0` and `t > 0`. -/
private lemma hasDerivAt_robinContSol_x {α : ℝ} (hα : α ≠ 0) {u₀ : ℝ → ℝ}
    (hu₀ : IntegrableOn u₀ (Iic 0)) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ robinContSol α u₀ x t)
      (∫ k in Ioi (0 : ℝ), (2 / (π * (α ^ 2 + k ^ 2))) *
        (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) *
        deriv (Fourier.robinKernel α k) x₀) x₀ := by
  let w : ℝ → ℝ := fun k ↦
    (2 / (π * (α ^ 2 + k ^ 2))) * (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t))
  have hF_bound : ∀ᵐ k ∂volume.restrict (Ioi 0), ∀ x ∈ Metric.ball x₀ 1,
      ‖w k * deriv (Fourier.robinKernel α k) x‖ ≤ (2 / (π * (α ^ 2 + k ^ 2))) *
        |Fourier.robinTransform α u₀ k| * k ^ 1 * (|k| + |α|) * Real.exp (-t * k ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk x _
    exact (norm_robinContIntegrand_le hk le_rfl ht.le
      (abs_deriv_robinKernel_le_pos hk x)).trans_eq (by ring)
  have hF_diff : ∀ᵐ k ∂volume.restrict (Ioi 0), ∀ x ∈ Metric.ball x₀ 1,
      HasDerivAt (fun y ↦ w k * Fourier.robinKernel α k y)
        (w k * deriv (Fourier.robinKernel α k) x) x := by
    filter_upwards with k x _
    have hd := Fourier.hasDerivAt_robinKernel α k x
    rw [← Fourier.deriv_robinKernel] at hd; exact hd.const_mul (w k)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦ (integrableOn_robinContSol_val hα ht hu₀ x).aestronglyMeasurable)
    (integrableOn_robinContSol_val hα ht hu₀ x₀)
    (integrableOn_robinContSol_dx hα ht hu₀ x₀).aestronglyMeasurable hF_bound
    (integrableOn_robinWeight_pow_gaussian hα ht hu₀ 1) hF_diff).2
  simp_rw [robinContSol_def, Fourier.robinInvTransform_def]; exact hres

/-- Second spatial derivative of `robinContSol α u₀ (·) t` for `α ≠ 0` and `t > 0`. -/
private lemma hasDerivAt_robinContSol_xx {α : ℝ} (hα : α ≠ 0) {u₀ : ℝ → ℝ}
    (hu₀ : IntegrableOn u₀ (Iic 0)) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ robinContSol α u₀ y t) x)
      (∫ k in Ioi (0 : ℝ), (2 / (π * (α ^ 2 + k ^ 2))) *
        (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) *
        (-k ^ 2 * Fourier.robinKernel α k x₀)) x₀ := by
  let w : ℝ → ℝ := fun k ↦
    (2 / (π * (α ^ 2 + k ^ 2))) * (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t))
  have hG'_int0 : IntegrableOn (fun k ↦ w k * (-k ^ 2 * Fourier.robinKernel α k x₀)) (Ioi 0) :=
    integrableOn_robinContSol_mul hα ht hu₀ (g := fun k ↦ -k ^ 2 * Fourier.robinKernel α k x₀) 2
      ((continuous_id.pow 2).neg.mul
        ((Fourier.continuous_robinKernel α).comp (continuous_id.prodMk continuous_const)))
      fun k _ ↦ by
        rw [abs_mul, abs_neg, abs_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left (Fourier.abs_robinKernel_le α k x₀) (sq_nonneg k)
  have hG'_bound : ∀ᵐ k ∂volume.restrict (Ioi 0), ∀ x ∈ Metric.ball x₀ 1,
      ‖w k * (-k ^ 2 * Fourier.robinKernel α k x)‖ ≤ (2 / (π * (α ^ 2 + k ^ 2))) *
        |Fourier.robinTransform α u₀ k| * k ^ 2 * (|k| + |α|) * Real.exp (-t * k ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk x _
    have hbd : |-k ^ 2 * Fourier.robinKernel α k x| ≤ k ^ 2 * (|k| + |α|) := by
      rw [abs_mul, abs_neg, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (Fourier.abs_robinKernel_le α k x) (sq_nonneg k)
    exact (norm_robinContIntegrand_le hk le_rfl ht.le hbd).trans_eq (by ring)
  have hG_diff : ∀ᵐ k ∂volume.restrict (Ioi 0), ∀ x ∈ Metric.ball x₀ 1,
      HasDerivAt (fun y ↦ w k * deriv (Fourier.robinKernel α k) y)
        (w k * (-k ^ 2 * Fourier.robinKernel α k x)) x := by
    filter_upwards with k x _; exact (Fourier.hasDerivAt_robinKernel_second α k x).const_mul (w k)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦ (integrableOn_robinContSol_dx hα ht hu₀ x).aestronglyMeasurable)
    (integrableOn_robinContSol_dx hα ht hu₀ x₀) hG'_int0.aestronglyMeasurable hG'_bound
    (integrableOn_robinWeight_pow_gaussian hα ht hu₀ 2) hG_diff).2
  rw [show (fun x ↦ deriv (fun y ↦ robinContSol α u₀ y t) x) =
    fun x ↦ ∫ k in Ioi (0 : ℝ), w k * deriv (Fourier.robinKernel α k) x from
    funext fun x ↦ (hasDerivAt_robinContSol_x hα hu₀ ht x).deriv]
  exact hres

/-- Time derivative of `robinContSol α u₀ x` for `α ≠ 0` and `t₀ > 0`. -/
private lemma hasDerivAt_robinContSol_t {α : ℝ} (hα : α ≠ 0) {u₀ : ℝ → ℝ}
    (hu₀ : IntegrableOn u₀ (Iic 0)) (x : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun s ↦ robinContSol α u₀ x s)
      (∫ k in Ioi (0 : ℝ), (2 / (π * (α ^ 2 + k ^ 2))) *
        (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t₀)) *
        (-(k ^ 2 + 1) * Fourier.robinKernel α k x)) t₀ := by
  let H : ℝ → ℝ → ℝ := fun s k ↦ (2 / (π * (α ^ 2 + k ^ 2))) *
    (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * s)) * Fourier.robinKernel α k x
  let H' : ℝ → ℝ → ℝ := fun s k ↦ (2 / (π * (α ^ 2 + k ^ 2))) *
    (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * s)) *
    (-(k ^ 2 + 1) * Fourier.robinKernel α k x)
  let bound : ℝ → ℝ := fun k ↦
    (2 / (π * (α ^ 2 + k ^ 2))) * |Fourier.robinTransform α u₀ k| *
      k ^ 2 * (|k| + |α|) * Real.exp (-(t₀ / 2) * k ^ 2) +
    (2 / (π * (α ^ 2 + k ^ 2))) * |Fourier.robinTransform α u₀ k| *
      k ^ 0 * (|k| + |α|) * Real.exp (-(t₀ / 2) * k ^ 2)
  have ht2 : 0 < t₀ / 2 := half_pos ht₀
  have hball : Metric.ball t₀ (t₀ / 2) ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ ht2
  have hK_cont : Continuous (fun k ↦ Fourier.robinKernel α k x) :=
    (Fourier.continuous_robinKernel α).comp (continuous_id.prodMk continuous_const)
  have hH_meas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (H s) (volume.restrict (Ioi 0)) := by
    filter_upwards [hball] with s hs
    have hs_pos : 0 < s := by
      linarith [abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs : |s - t₀| < t₀ / 2)]
    exact (integrableOn_robinContSol_val hα hs_pos hu₀ x).aestronglyMeasurable
  have hH'_meas : AEStronglyMeasurable (H' t₀) (volume.restrict (Ioi 0)) :=
    (((by fun_prop : Measurable fun k : ℝ ↦ 2 / (π * (α ^ 2 + k ^ 2))).aestronglyMeasurable.mul
      ((Fourier.continuous_robinTransform hu₀).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun k : ℝ ↦
          Real.exp (-(k ^ 2 + 1) * t₀)).aestronglyMeasurable)).mul
      (((continuous_id.pow 2).add continuous_const).neg.mul hK_cont).aestronglyMeasurable)
  have hH'_bound : ∀ᵐ k ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball t₀ (t₀ / 2),
      ‖H' s k‖ ≤ bound k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk s hs
    have hs_ge : t₀ / 2 ≤ s := by
      linarith [abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs : |s - t₀| < t₀ / 2)]
    have hbd : |-(k ^ 2 + 1) * Fourier.robinKernel α k x| ≤ (k ^ 2 + 1) * (|k| + |α|) := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < k ^ 2 + 1)]
      exact mul_le_mul_of_nonneg_left (Fourier.abs_robinKernel_le α k x) (by positivity)
    exact (norm_robinContIntegrand_le hk hs_ge (by linarith) hbd).trans_eq
      (by dsimp only [bound]; rw [pow_zero]; ring)
  have hH_diff : ∀ᵐ k ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball t₀ (t₀ / 2),
      HasDerivAt (fun r ↦ H r k) (H' s k) s := by
    filter_upwards with k s _
    have hlin : HasDerivAt (fun r : ℝ ↦ -(k ^ 2 + 1) * r) (-(k ^ 2 + 1)) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-(k ^ 2 + 1))
    have hexp : HasDerivAt (fun r ↦ Real.exp (-(k ^ 2 + 1) * r))
        (Real.exp (-(k ^ 2 + 1) * s) * -(k ^ 2 + 1)) s :=
      (Real.hasDerivAt_exp (-(k ^ 2 + 1) * s)).comp s hlin
    refine (((hexp.const_mul (Fourier.robinTransform α u₀ k)).const_mul
      (2 / (π * (α ^ 2 + k ^ 2)))).mul_const (Fourier.robinKernel α k x)).congr_deriv ?_
    dsimp only [H']; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hH_meas
    (integrableOn_robinContSol_val hα ht₀ hu₀ x) hH'_meas hH'_bound
    ((integrableOn_robinWeight_pow_gaussian hα ht2 hu₀ 2).add
      (integrableOn_robinWeight_pow_gaussian hα ht2 hu₀ 0)) hH_diff).2
  simp_rw [robinContSol_def, Fourier.robinInvTransform_def]; exact hres

/-- For any `α ≠ 0` and `u₀ ∈ L¹(-∞, 0]`, the continuous-spectrum inverse Robin transform
`robinContSol α u₀` solves `HasLinearizedRobinPDE α`. -/
theorem hasLinearizedRobinPDE_robinContSol {α : ℝ} (hα : α ≠ 0) {u₀ : ℝ → ℝ}
    (hu₀ : IntegrableOn u₀ (Iic 0)) : HasLinearizedRobinPDE α (robinContSol α u₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x _
    have hK_cont : Continuous (fun k ↦ Fourier.robinKernel α k x) :=
      (Fourier.continuous_robinKernel α).comp (continuous_id.prodMk continuous_const)
    have huxx_int := integrableOn_robinContSol_mul hα ht hu₀
      (g := fun k ↦ -k ^ 2 * Fourier.robinKernel α k x) 2
      ((continuous_id.pow 2).neg.mul hK_cont) fun k _ ↦ by
        rw [abs_mul, abs_neg, abs_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left (Fourier.abs_robinKernel_le α k x) (sq_nonneg k)
    refine ⟨_, _, _, hasDerivAt_robinContSol_x hα hu₀ ht x, hasDerivAt_robinContSol_xx hα hu₀ ht x,
      hasDerivAt_robinContSol_t hα hu₀ x ht, ?_⟩
    rw [robinContSol_def, Fourier.robinInvTransform_def,
      ← integral_sub huxx_int (integrableOn_robinContSol_val hα ht hu₀ x)]
    exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring
  · intro t ht
    rw [(hasDerivAt_robinContSol_x hα hu₀ ht 0).deriv, robinContSol_def,
      Fourier.robinInvTransform_def, ← integral_const_mul,
      ← integral_add (integrableOn_robinContSol_dx hα ht hu₀ 0)
        ((integrableOn_robinContSol_val hα ht hu₀ 0).const_mul α)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun k _ ↦ ?_
    linear_combination (2 / (π * (α ^ 2 + k ^ 2))) *
      (Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) *
      Fourier.robinKernel_boundary_cond α k
  · intro t ht
    simp_rw [robinContSol_def]
    have hF_cont : Continuous (fun k ↦
        Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)) :=
      (Fourier.continuous_robinTransform hu₀).mul (by fun_prop)
    have hF0 : IntegrableOn (fun k ↦
        (|k| + |α|) * |Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)| /
          (α ^ 2 + k ^ 2)) (Ioi 0) := by
      have hm : AEStronglyMeasurable (fun k ↦ (|k| + |α|) *
          |Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * t)| / (α ^ 2 + k ^ 2))
          (volume.restrict (Ioi 0)) :=
        (((by fun_prop : Continuous fun k : ℝ ↦ |k| + |α|).mul (continuous_abs.comp hF_cont)).div
          (by fun_prop : Continuous fun k : ℝ ↦ α ^ 2 + k ^ 2)
          fun k ↦ by positivity).aestronglyMeasurable
      refine ((integrableOn_robinWeight_pow_gaussian hα ht hu₀ 0).const_mul (π / 2)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _
      have hexp : Real.exp (-(k ^ 2 + 1) * t) ≤ Real.exp (-t * k ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul,
        abs_of_pos (Real.exp_pos _), pow_zero, mul_one]
      calc (|k| + |α|) * (|Fourier.robinTransform α u₀ k| * Real.exp (-(k ^ 2 + 1) * t)) /
            (α ^ 2 + k ^ 2)
          ≤ (|k| + |α|) * (|Fourier.robinTransform α u₀ k| * Real.exp (-t * k ^ 2)) /
            (α ^ 2 + k ^ 2) := by gcongr
        _ = π / 2 * (2 / (π * (α ^ 2 + k ^ 2)) * |Fourier.robinTransform α u₀ k| *
            (|k| + |α|) * Real.exp (-t * k ^ 2)) := by
            rw [div_eq_mul_inv (2 : ℝ), mul_inv, div_eq_mul_inv (π : ℝ), div_eq_mul_inv,
              show π * 2⁻¹ * (2 * (π⁻¹ * (α ^ 2 + k ^ 2)⁻¹) * |Fourier.robinTransform α u₀ k| *
                (|k| + |α|) * Real.exp (-t * k ^ 2)) =
                (π * π⁻¹) * (2⁻¹ * 2) * (|k| + |α|) *
                  (|Fourier.robinTransform α u₀ k| * Real.exp (-t * k ^ 2)) * (α ^ 2 + k ^ 2)⁻¹
                by ring,
              mul_inv_cancel₀ Real.pi_ne_zero, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)]
            ring
    exact Fourier.tendsto_robinInvTransform_atBot hF_cont.aestronglyMeasurable hF0

/-- For `α > 0`, `robinContSol α u₀` recovers `u₀(x)` at `t = 0` on `(-∞, 0]` via
`Fourier.robinInvTransform_robinTransform_of_pos`. -/
theorem robinContSol_zero_eq {α : ℝ} (hα : 0 < α) {u₀ u₀' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt u₀ (u₀' x) x) (hu₀'_cont : ContinuousOn u₀' (Iio 0))
    (hu₀ : IntegrableOn u₀ (Iic 0)) (hu₀' : IntegrableOn u₀' (Iic 0))
    (hbot : Tendsto u₀ atBot (𝓝 0))
    (hF0 : IntegrableOn
      (fun k ↦ (|k| + |α|) * |Fourier.robinTransform α u₀ k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF1 : IntegrableOn
      (fun k ↦ |k| * (|k| + |α|) * |Fourier.robinTransform α u₀ k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF2 : IntegrableOn (Fourier.robinTransform α u₀) (Ioi 0)) {x : ℝ} (hx : x ≤ 0) :
    robinContSol α u₀ x 0 = u₀ x := by
  rw [robinContSol_def, show (fun k ↦ Fourier.robinTransform α u₀ k *
    Real.exp (-(k ^ 2 + 1) * (0 : ℝ))) = Fourier.robinTransform α u₀ from funext fun _ ↦ by simp]
  exact Fourier.robinInvTransform_robinTransform_of_pos hα hderiv hu₀'_cont hu₀ hu₀' hbot
    hF0 hF1 hF2 hx

/-- Spatial derivative of `robinBoundSol α C (·) t`. -/
private lemma hasDerivAt_robinBoundSol_x (α C x t : ℝ) :
    HasDerivAt (fun y ↦ robinBoundSol α C y t)
      (C * (-α * Fourier.robinBoundState α x) * Real.exp ((α ^ 2 - 1) * t)) x := by
  simp_rw [robinBoundSol_def]
  exact ((Fourier.hasDerivAt_robinBoundState α x).const_mul C).mul_const _

/-- For `α < 0` and any amplitude `C ∈ ℝ`, the bound-state mode `robinBoundSol α C` solves
`HasLinearizedRobinPDE α`. -/
theorem hasLinearizedRobinPDE_robinBoundSol {α : ℝ} (hα : α < 0) (C : ℝ) :
    HasLinearizedRobinPDE α (robinBoundSol α C) := by
  refine ⟨fun t _ x _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · let et := Real.exp ((α ^ 2 - 1) * t)
    have huxx : HasDerivAt (fun y ↦ deriv (fun z ↦ robinBoundSol α C z t) y)
        ((C * -α * et) * (-α * Fourier.robinBoundState α x)) x := by
      rw [show (fun y ↦ deriv (fun z ↦ robinBoundSol α C z t) y) =
        fun y ↦ (C * -α * et) * Fourier.robinBoundState α y from
        funext fun y ↦ by rw [(hasDerivAt_robinBoundSol_x α C y t).deriv]; dsimp [et]; ring]
      exact (Fourier.hasDerivAt_robinBoundState α x).const_mul (C * -α * et)
    have hut : HasDerivAt (fun s ↦ robinBoundSol α C x s)
        (C * Fourier.robinBoundState α x * (et * (α ^ 2 - 1))) t := by
      simp_rw [robinBoundSol_def]
      exact ((Real.hasDerivAt_exp ((α ^ 2 - 1) * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (α ^ 2 - 1))).const_mul _
    exact ⟨_, _, _, hasDerivAt_robinBoundSol_x α C x t, huxx, hut,
      by rw [robinBoundSol_def]; dsimp only [et]; ring⟩
  · rw [(hasDerivAt_robinBoundSol_x α C 0 t).deriv, robinBoundSol_def, Fourier.robinBoundState_zero]
    ring
  · simpa [robinBoundSol_def] using
      ((Fourier.tendsto_robinBoundState_atBot hα).const_mul C).mul_const _

/-- For `α < 0`, the bound-state solution `robinBoundSol α C` lies in the kernel of
`Fourier.robinTransform α` at every time `t` and frequency `k`. -/
theorem robinTransform_robinBoundSol {α : ℝ} (hα : α < 0) (C t k : ℝ) :
    Fourier.robinTransform α (fun x ↦ robinBoundSol α C x t) k = 0 := by
  rw [show (fun x ↦ robinBoundSol α C x t) =
      fun x ↦ (C * Real.exp ((α ^ 2 - 1) * t)) * Fourier.robinBoundState α x from
      funext fun x ↦ by rw [robinBoundSol_def]; ring,
    Fourier.robinTransform_smul, Fourier.robinTransform_robinBoundState hα k, mul_zero]

/-- For `α < 0` and `u₀ ∈ L¹(-∞, 0]`, the general solution `robinGeneralSol α u₀` solves
`HasLinearizedRobinPDE α`. -/
theorem hasLinearizedRobinPDE_robinGeneralSol {α : ℝ} (hα : α < 0) {u₀ : ℝ → ℝ}
    (hu₀ : IntegrableOn u₀ (Iic 0)) :
    HasLinearizedRobinPDE α (robinGeneralSol α u₀) := by
  let C := Fourier.robinBoundCoeff α u₀
  have hcont := hasLinearizedRobinPDE_robinContSol hα.ne hu₀
  have hbnd := hasLinearizedRobinPDE_robinBoundSol hα C
  have hderiv_add : ∀ t > 0, ∀ y, deriv (fun z ↦ robinGeneralSol α u₀ z t) y =
      deriv (fun z ↦ robinContSol α u₀ z t) y + deriv (fun z ↦ robinBoundSol α C z t) y := by
    intro t ht y
    have huy := hasDerivAt_robinContSol_x hα.ne hu₀ ht y
    have hvy := hasDerivAt_robinBoundSol_x α C y t
    exact (by simp_rw [robinGeneralSol_def]; rw [huy.deriv, hvy.deriv]; exact huy.add hvy :
      HasDerivAt (fun z ↦ robinGeneralSol α u₀ z t)
        (deriv (fun z ↦ robinContSol α u₀ z t) y + deriv (fun z ↦ robinBoundSol α C z t) y) y).deriv
  refine ⟨fun t ht x hx ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨ux, uxx, ut, hux, huxx, hut, hrel_u⟩ := hcont.1 t ht x hx
    obtain ⟨vx, vxx, vt, hvx, hvxx, hvt, hrel_v⟩ := hbnd.1 t ht x hx
    refine ⟨ux + vx, uxx + vxx, ut + vt, ?_, ?_, ?_, by simp only [robinGeneralSol_def]; linarith⟩
    · simp_rw [robinGeneralSol_def]; exact hux.add hvx
    · rw [show (fun y ↦ deriv (fun z ↦ robinGeneralSol α u₀ z t) y) =
        fun y ↦ deriv (fun z ↦ robinContSol α u₀ z t) y +
          deriv (fun z ↦ robinBoundSol α C z t) y from funext (hderiv_add t ht)]
      exact huxx.add hvxx
    · simp_rw [robinGeneralSol_def]; exact hut.add hvt
  · rw [hderiv_add t ht 0, robinGeneralSol_def]; linarith [hcont.2.1 t ht, hbnd.2.1 t ht]
  · simp_rw [robinGeneralSol_def]; simpa using (hcont.2.2 t ht).add (hbnd.2.2 t ht)

/-- For `α < 0`, `robinGeneralSol α u₀` recovers `u₀(x)` at `t = 0` on `(-∞, 0]` via
`Fourier.robinSpectralExpansion_of_neg`. -/
theorem robinGeneralSol_zero_eq {α : ℝ} (hα : α < 0) {u₀ u₀' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt u₀ (u₀' x) x) (hu₀'_cont : ContinuousOn u₀' (Iio 0))
    (hu₀ : IntegrableOn u₀ (Iic 0)) (hu₀' : IntegrableOn u₀' (Iic 0))
    (hbot : Tendsto u₀ atBot (𝓝 0))
    (hF0 : IntegrableOn
      (fun k ↦ (|k| + |α|) * |Fourier.robinTransform α u₀ k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF1 : IntegrableOn
      (fun k ↦ |k| * (|k| + |α|) * |Fourier.robinTransform α u₀ k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF2 : IntegrableOn (Fourier.robinTransform α u₀) (Ioi 0)) {x : ℝ} (hx : x ≤ 0) :
    robinGeneralSol α u₀ x 0 = u₀ x := by
  rw [robinGeneralSol_def, robinContSol_def, robinBoundSol_def, show (fun k ↦
    Fourier.robinTransform α u₀ k * Real.exp (-(k ^ 2 + 1) * (0 : ℝ))) =
    Fourier.robinTransform α u₀ from funext fun _ ↦ by simp]
  simp only [mul_zero, Real.exp_zero, mul_one]
  exact (Fourier.robinSpectralExpansion_of_neg hα hderiv hu₀'_cont hu₀ hu₀' hbot
    hF0 hF1 hF2 hx).symm

/-! ### 4. Continuous-spectrum decay and stability trichotomy at $\alpha = -1$ -/

/-- Shared dominated-integral bound for `|robinContSol α u₀ x t| ≤ exp (-t) * ∫ B`. -/
private lemma abs_robinContSol_le_mul_exp_neg {α : ℝ} {u₀ B : ℝ → ℝ} {x t : ℝ}
    (hB_int : IntegrableOn B (Ioi 0))
    (hB_bd : ∀ k > (0 : ℝ), (2 / (π * (α ^ 2 + k ^ 2))) * |Fourier.robinTransform α u₀ k| *
      Real.exp (-(k ^ 2 + 1) * t) * (|k| + |α|) ≤ Real.exp (-t) * B k) :
    |robinContSol α u₀ x t| ≤ Real.exp (-t) * ∫ k in Ioi (0 : ℝ), B k := by
  rw [robinContSol_def, Fourier.robinInvTransform_def, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hB_int.const_mul (Real.exp (-t))) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk_pos : 0 < k := hk; have hpi : 0 < π := Real.pi_pos
  have hden : 0 < π * (α ^ 2 + k ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden, abs_of_pos (Real.exp_pos _)]
  calc 2 / (π * (α ^ 2 + k ^ 2)) *
        (|Fourier.robinTransform α u₀ k| * Real.exp (-(k ^ 2 + 1) * t)) *
        |Fourier.robinKernel α k x|
      ≤ 2 / (π * (α ^ 2 + k ^ 2)) * |Fourier.robinTransform α u₀ k| *
        Real.exp (-(k ^ 2 + 1) * t) * (|k| + |α|) := by
        rw [mul_assoc _ |Fourier.robinTransform α u₀ k| _]
        gcongr; exact Fourier.abs_robinKernel_le α k x
    _ ≤ Real.exp (-t) * B k := hB_bd k hk_pos

/-- Under spectral integrability of `Fourier.robinTransform α u₀`, `|robinContSol α u₀ x t|` is
uniformly bounded across all `x ∈ ℝ` and all `t ≥ 0` by `exp (-t)` times the spectral `L¹` norm. -/
theorem abs_robinContSol_le_exp_neg_of_spectralIntegrable {α : ℝ} {u₀ : ℝ → ℝ}
    (hF0 : IntegrableOn
      (fun k ↦ (|k| + |α|) * |Fourier.robinTransform α u₀ k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |robinContSol α u₀ x t| ≤ Real.exp (-t) * ∫ k in Ioi (0 : ℝ),
      (2 / (π * (α ^ 2 + k ^ 2))) * |Fourier.robinTransform α u₀ k| * (|k| + |α|) := by
  have hM_int : IntegrableOn (fun k ↦ (2 / (π * (α ^ 2 + k ^ 2))) *
      |Fourier.robinTransform α u₀ k| * (|k| + |α|)) (Ioi 0) :=
    IntegrableOn.congr_fun (hF0.const_mul (2 / π)) (fun k _ ↦ by
      rw [div_eq_mul_inv (2 : ℝ), div_eq_mul_inv (2 : ℝ), mul_inv, div_eq_mul_inv]; ring)
      measurableSet_Ioi
  refine abs_robinContSol_le_mul_exp_neg hM_int fun k _ ↦ ?_
  have hexp : Real.exp (-(k ^ 2 + 1) * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg k])
  calc _ ≤ 2 / (π * (α ^ 2 + k ^ 2)) * |Fourier.robinTransform α u₀ k| *
        Real.exp (-t) * (|k| + |α|) := by gcongr
    _ = _ := by ring

/-- For any `α ≠ 0`, `u₀ ∈ L¹(-∞, 0]`, and `t₀ > 0`, `|robinContSol α u₀ x t|` decays at least as
fast as `exp (-t)` uniformly in `x ∈ ℝ` for all `t ≥ t₀`, via Gaussian damping `exp (-t₀ k^2)`. -/
theorem abs_robinContSol_le_exp_neg_of_ge {α t₀ : ℝ} (hα : α ≠ 0) (ht₀ : 0 < t₀)
    {u₀ : ℝ → ℝ} (hu₀ : IntegrableOn u₀ (Iic 0)) (x : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    |robinContSol α u₀ x t| ≤ (∫ k in Ioi (0 : ℝ),
      (2 / (π * (α ^ 2 + k ^ 2))) * |Fourier.robinTransform α u₀ k| *
        (|k| + |α|) * Real.exp (-t₀ * k ^ 2)) * Real.exp (-t) := by
  have hB_int : IntegrableOn (fun k ↦ (2 / (π * (α ^ 2 + k ^ 2))) *
      |Fourier.robinTransform α u₀ k| * (|k| + |α|) * Real.exp (-t₀ * k ^ 2)) (Ioi 0) := by
    simpa [pow_zero, mul_one] using integrableOn_robinWeight_pow_gaussian hα ht₀ hu₀ 0
  rw [mul_comm]
  refine abs_robinContSol_le_mul_exp_neg hB_int fun k _ ↦ ?_
  have hexp : Real.exp (-(k ^ 2 + 1) * t) ≤ Real.exp (-t₀ * k ^ 2) * Real.exp (-t) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg k]
  calc _ ≤ 2 / (π * (α ^ 2 + k ^ 2)) * |Fourier.robinTransform α u₀ k| *
        (Real.exp (-t₀ * k ^ 2) * Real.exp (-t)) * (|k| + |α|) := by gcongr
    _ = _ := by ring

/-- For every `α ≠ 0`, `u₀ ∈ L¹(-∞, 0]`, and `x ∈ ℝ`, the continuous-spectrum solution
`robinContSol α u₀ x t` decays to `0` as `t → +∞`. -/
theorem tendsto_robinContSol_atTop {α : ℝ} (hα : α ≠ 0) {u₀ : ℝ → ℝ}
    (hu₀ : IntegrableOn u₀ (Iic 0)) (x : ℝ) :
    Tendsto (fun t ↦ robinContSol α u₀ x t) atTop (𝓝 0) := by
  let M : ℝ := ∫ k in Ioi (0 : ℝ), (2 / (π * (α ^ 2 + k ^ 2))) *
    |Fourier.robinTransform α u₀ k| * (|k| + |α|) * Real.exp (-(1 : ℝ) * k ^ 2)
  refine squeeze_zero_norm' ?_
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_eq_abs]; exact abs_robinContSol_le_exp_neg_of_ge hα zero_lt_one hu₀ x ht

/-- **Linear stability for `-1 < α < 0` (bound-state mode)**: `α^2 - 1 < 0`, so
`robinBoundSol α C x t → 0` as `t → +∞`. -/
theorem tendsto_robinBoundSol_zero_of_gt_neg_one {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0)
    (C x : ℝ) : Tendsto (fun t ↦ robinBoundSol α C x t) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((α ^ 2 - 1) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id)
  simpa [robinBoundSol_def] using hexp.const_mul (C * Fourier.robinBoundState α x)

/-- **Linear stability of `robinGeneralSol` for `-1 < α < 0`**: for any `u₀ ∈ L¹(-∞, 0]` and any
`x ∈ ℝ`, `lim_{t → +∞} robinGeneralSol α u₀ x t = 0`. -/
theorem tendsto_robinGeneralSol_zero_of_gt_neg_one {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0)
    {u₀ : ℝ → ℝ} (hu₀ : IntegrableOn u₀ (Iic 0)) (x : ℝ) :
    Tendsto (fun t ↦ robinGeneralSol α u₀ x t) atTop (𝓝 0) := by
  simp_rw [robinGeneralSol_def]
  simpa using (tendsto_robinContSol_atTop hα0.ne hu₀ x).add
    (tendsto_robinBoundSol_zero_of_gt_neg_one hα1 hα0 (Fourier.robinBoundCoeff α u₀) x)

/-- **Marginal neutral mode at `α = -1`**: `robinBoundSol (-1) C x t = C * exp x` is
time-independent. -/
@[simp]
theorem robinBoundSol_neg_one (C x t : ℝ) : robinBoundSol (-1) C x t = C * Real.exp x := by
  rw [robinBoundSol_def, Fourier.robinBoundState_def]; norm_num

/-- **Asymptotic limit at `α = -1`**: for any `u₀ ∈ L¹(-∞, 0]`, `robinGeneralSol (-1) u₀ x t`
converges as `t → +∞` to the stationary bound-state profile `robinBoundCoeff (-1) u₀ * exp x`. -/
theorem tendsto_robinGeneralSol_neg_one {u₀ : ℝ → ℝ} (hu₀ : IntegrableOn u₀ (Iic 0)) (x : ℝ) :
    Tendsto (fun t ↦ robinGeneralSol (-1) u₀ x t) atTop
      (𝓝 (Fourier.robinBoundCoeff (-1) u₀ * Real.exp x)) := by
  simp_rw [robinGeneralSol_def, robinBoundSol_neg_one]
  simpa using (tendsto_robinContSol_atTop (by norm_num : (-1 : ℝ) ≠ 0) hu₀ x).add_const
    (Fourier.robinBoundCoeff (-1) u₀ * Real.exp x)

/-- **Linear instability for `α < -1`**: whenever `α < -1`, `u₀ ∈ L¹(-∞, 0]`, and
`Fourier.robinBoundCoeff α u₀ ≠ 0`, `|robinGeneralSol α u₀ x t| → +∞` as `t → +∞` for every
`x ∈ ℝ`. -/
theorem tendsto_abs_robinGeneralSol_atTop_of_lt_neg_one {α : ℝ} (hα : α < -1)
    {u₀ : ℝ → ℝ} (hu₀ : IntegrableOn u₀ (Iic 0))
    (hC : Fourier.robinBoundCoeff α u₀ ≠ 0) (x : ℝ) :
    Tendsto (fun t ↦ |robinGeneralSol α u₀ x t|) atTop atTop := by
  have hα0 : α < 0 := by linarith
  let A : ℝ := |Fourier.robinBoundCoeff α u₀ * Fourier.robinBoundState α x|
  have hA_pos : 0 < A := by
    dsimp only [A]; rw [abs_pos, Fourier.robinBoundState_def]
    exact mul_ne_zero hC (Real.exp_pos _).ne'
  have hbnd_top : Tendsto (fun t : ℝ ↦ A * Real.exp ((α ^ 2 - 1) * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by nlinarith : 0 < α ^ 2 - 1))).const_mul_atTop hA_pos
  have hcont_zero : Tendsto (fun t ↦ |robinContSol α u₀ x t|) atTop (𝓝 0) := by
    simpa using (tendsto_robinContSol_atTop hα0.ne hu₀ x).abs
  have hdiff_top : Tendsto
      (fun t : ℝ ↦ A * Real.exp ((α ^ 2 - 1) * t) - |robinContSol α u₀ x t|) atTop atTop := by
    rw [Filter.tendsto_atTop] at hbnd_top ⊢
    intro M
    filter_upwards [hbnd_top (M + 1), (tendsto_order.mp hcont_zero).2 1 zero_lt_one] with t ht1 ht2
    linarith
  refine tendsto_atTop_mono (fun t ↦ ?_) hdiff_top
  have habs_bnd : |robinBoundSol α (Fourier.robinBoundCoeff α u₀) x t| =
      A * Real.exp ((α ^ 2 - 1) * t) := by
    dsimp only [A]; rw [robinBoundSol_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri := abs_sub_abs_le_abs_sub
    (robinBoundSol α (Fourier.robinBoundCoeff α u₀) x t) (-robinContSol α u₀ x t)
  rw [sub_neg_eq_add, add_comm, abs_neg, habs_bnd] at htri
  simpa [robinGeneralSol_def] using htri

/-- **Instability under arbitrary-amplitude bound-state perturbations for `α < -1`**: for any
`ε ≠ 0`, `u₀(x) = ε * exp (-α x)` satisfies `|robinGeneralSol α u₀ x t| → +∞` as `t → +∞`. -/
theorem tendsto_abs_robinGeneralSol_boundState_atTop {α ε : ℝ} (hα : α < -1) (hε : ε ≠ 0)
    (x : ℝ) :
    Tendsto (fun t ↦ |robinGeneralSol α (fun y ↦ ε * Real.exp (-α * y)) x t|) atTop atTop := by
  have hα0 : α < 0 := by linarith
  have hu₀ : IntegrableOn (fun y ↦ ε * Real.exp (-α * y)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (neg_pos.mpr hα0) 0).const_mul ε
  have hC : Fourier.robinBoundCoeff α (fun y ↦ ε * Real.exp (-α * y)) ≠ 0 := by
    rwa [Fourier.robinBoundCoeff_smul_robinBoundState hα0 ε]
  exact tendsto_abs_robinGeneralSol_atTop_of_lt_neg_one hα hu₀ hC x

/-- **Instability under any continuous nonnegative `L¹` perturbation that is positive at some
interior point `x₀ < 0`**: for `α < -1`, such an initial perturbation has strictly positive
bound-state projection `Fourier.robinBoundCoeff α u₀ > 0`, hence
`|robinGeneralSol α u₀ x t| → +∞` as `t → +∞` for every `x ∈ ℝ`. -/
theorem tendsto_abs_robinGeneralSol_of_nonneg_continuous {α : ℝ} (hα : α < -1)
    {u₀ : ℝ → ℝ} (hu₀ : IntegrableOn u₀ (Iic 0)) (hcont : ContinuousOn u₀ (Iio 0))
    (hnn : ∀ x ≤ 0, 0 ≤ u₀ x) {x₀ : ℝ} (hx₀ : x₀ < 0) (hu₀_pos : 0 < u₀ x₀) (x : ℝ) :
    Tendsto (fun t ↦ |robinGeneralSol α u₀ x t|) atTop atTop := by
  have hα0 : α < 0 := by linarith
  have hint_exp : IntegrableOn (fun y ↦ Real.exp (-α * y) * u₀ y) (Iic 0) := by
    refine hu₀.norm.mono'
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-α * y)).aestronglyMeasurable.mul
        hu₀.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    have hexp_le : Real.exp (-α * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hy)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
  have hpos_int : 0 < ∫ y in Iic (0 : ℝ), Real.exp (-α * y) * u₀ y := by
    have hae_nn : 0 ≤ᵐ[volume.restrict (Iic (0 : ℝ))] fun y ↦ Real.exp (-α * y) * u₀ y := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      exact mul_nonneg (Real.exp_pos _).le (hnn y hy)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hae_nn hint_exp]
    have hnhds : ∀ᶠ y in 𝓝 x₀, 0 < u₀ y ∧ y < 0 :=
      ((hcont.continuousAt (isOpen_Iio.mem_nhds hx₀)).eventually (Ioi_mem_nhds hu₀_pos)).and
        (isOpen_Iio.mem_nhds hx₀)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    have hsub : Metric.ball x₀ δ ⊆
        Function.support (fun y ↦ Real.exp (-α * y) * u₀ y) ∩ Iic 0 := fun y hy ↦ by
      obtain ⟨hpos_y, hlt_y⟩ := hball hy
      exact ⟨Function.mem_support.mpr (mul_pos (Real.exp_pos _) hpos_y).ne', hlt_y.le⟩
    exact (by rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith) :
      (0 : ENNReal) < volume (Metric.ball x₀ δ)).trans_le (measure_mono hsub)
  have hC_pos : 0 < Fourier.robinBoundCoeff α u₀ := by
    rw [Fourier.robinBoundCoeff_def]; exact mul_pos (by linarith) hpos_int
  exact tendsto_abs_robinGeneralSol_atTop_of_lt_neg_one hα hu₀ hC_pos.ne' x

/-! ### 5. Exact compiled-source discrepancy witnesses (`README.md#formalization-notes`) -/

/-- Smooth nonnegative test profile `u₀(x) = x^2 e^x` on `(-∞, 0]` for witnessing failure of the
pointwise upper bound `e^{-t} ũ(x, 0)` in Section 5 (`arXiv:2607.02779`, line 408). -/
noncomputable def pointwiseBoundCounterexampleIC (x : ℝ) : ℝ := x ^ 2 * Real.exp x

/-- Unfolded definition of `pointwiseBoundCounterexampleIC`. -/
theorem pointwiseBoundCounterexampleIC_def (x : ℝ) :
    pointwiseBoundCounterexampleIC x = x ^ 2 * Real.exp x := by rfl

/-- Integrability of `x ↦ x^n * exp x` on `(-∞, 0]` for every `n : ℕ`. -/
private lemma integrableOn_pow_mul_exp_Iic (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp x) (Iic 0) := by
  have hpos : IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-y)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (n : ℝ)) (b := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos zero_lt_one).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_one, Real.rpow_natCast, neg_one_mul])
      measurableSet_Ioi
  have hm : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hIci : IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-y)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hpos
  have hmap : IntegrableOn (fun x : ℝ ↦ (-x) ^ n * Real.exp (- -x)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff] at hIci
    simpa only [Function.comp_def, neg_preimage, neg_Ici, neg_zero] using hIci
  rw [show (fun x : ℝ ↦ x ^ n * Real.exp x) =
    fun x : ℝ ↦ (-1 : ℝ) ^ n * ((-x) ^ n * Real.exp (- -x)) by
      ext x; rw [neg_neg, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * -x = x by ring]]
  exact hmap.const_mul ((-1 : ℝ) ^ n)

/-- Exact closed-form Robin Fourier transform of `u₀(x) = x^2 e^x` at `α = 1`:
`robinTransform 1 (fun x ↦ x^2 * exp x) k = 8 k (1 - k^2) / (1 + k^2)^3`. -/
theorem robinTransform_one_pointwiseBoundCounterexampleIC (k : ℝ) :
    Fourier.robinTransform 1 pointwiseBoundCounterexampleIC k =
      8 * k * (1 - k ^ 2) / (1 + k ^ 2) ^ 3 := by
  let a2 := (k ^ 2 - 1) * (1 + k ^ 2) ^ 2; let a1 := 2 * (1 - 3 * k ^ 2) * (1 + k ^ 2)
  let a0 := -2 * (1 - 6 * k ^ 2 + k ^ 4)
  let b2 := 2 * k * (1 + k ^ 2) ^ 2; let b1 := -2 * k * (3 - k ^ 2) * (1 + k ^ 2)
  let b0 := 8 * k * (1 - k ^ 2)
  let a : ℝ → ℝ := fun y ↦ a2 * y ^ 2 + a1 * y + a0
  let b : ℝ → ℝ := fun y ↦ b2 * y ^ 2 + b1 * y + b0
  let Φ : ℝ → ℝ := fun x ↦
    Real.exp x * (a x * Real.sin (k * x) + b x * Real.cos (k * x)) / (1 + k ^ 2) ^ 3
  have hk_pos : 0 < (1 + k ^ 2) ^ 3 := by positivity
  have hderiv_Φ : ∀ x ∈ Iic (0 : ℝ),
      HasDerivAt Φ (pointwiseBoundCounterexampleIC x * Fourier.robinKernel 1 k x) x := fun x _ ↦ by
    have hk_lin : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have hsin := (Real.hasDerivAt_sin (k * x)).comp x hk_lin
    have hcos := (Real.hasDerivAt_cos (k * x)).comp x hk_lin
    have hpoly : ∀ p q r : ℝ, HasDerivAt (fun y ↦ p * y ^ 2 + q * y + r) (p * (2 * x) + q) x :=
      fun p q r ↦ ((((hasDerivAt_pow 2 x).const_mul p).add
        ((hasDerivAt_id x).const_mul q)).add_const r).congr_deriv (by norm_num)
    refine (((Real.hasDerivAt_exp x).mul
      (((hpoly a2 a1 a0).mul hsin).add ((hpoly b2 b1 b0).mul hcos))).div_const
      ((1 + k ^ 2) ^ 3)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, a2, a1, a0, b2, b1, b0,
      pointwiseBoundCounterexampleIC, Fourier.robinKernel_def]
    rw [div_eq_iff hk_pos.ne']; ring
  have hbot_pow : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * Real.exp x) atBot (𝓝 0) := fun n ↦ by
    have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      tendsto_neg_atBot_atTop).const_mul ((-1 : ℝ) ^ n)
    rw [mul_zero] at hcomp
    exact hcomp.congr fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -x = x by ring, neg_neg]
  have hbot_Φ : Tendsto Φ atBot (𝓝 0) := by
    let c2 := |a2| + |b2|; let c1 := |a1| + |b1|; let c0 := |a0| + |b0|
    have habs_poly : ∀ p q r y : ℝ, |p * y ^ 2 + q * y + r| ≤ |p| * |y| ^ 2 + |q| * |y| + |r| :=
      fun p q r y ↦ by
        calc _ ≤ |p * y ^ 2 + q * y| + |r| := abs_add_le _ _
          _ ≤ |p * y ^ 2| + |q * y| + |r| := by gcongr; exact abs_add_le _ _
          _ = _ := by simp only [abs_mul, abs_pow]
    refine squeeze_zero_norm (fun x ↦ ?_)
      (by simpa using ((((hbot_pow 2).abs.const_mul c2).add ((hbot_pow 1).abs.const_mul c1)).add
        ((hbot_pow 0).abs.const_mul c0)).div_const ((1 + k ^ 2) ^ 3))
    rw [Real.norm_eq_abs]; dsimp only [Φ]
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos x), abs_of_pos hk_pos]
    refine div_le_div_of_nonneg_right ?_ hk_pos.le
    have hP_le : |a x * Real.sin (k * x) + b x * Real.cos (k * x)| ≤
        c2 * |x| ^ 2 + c1 * |x| + c0 := by
      have htri := abs_add_le (a x * Real.sin (k * x)) (b x * Real.cos (k * x))
      rw [abs_mul, abs_mul] at htri
      have h1 := mul_le_mul (habs_poly a2 a1 a0 x) (Real.abs_sin_le_one (k * x))
        (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (habs_poly b2 b1 b0 x) (Real.abs_cos_le_one (k * x))
        (abs_nonneg _) (by positivity)
      dsimp only [c2, c1, c0]; linarith
    calc Real.exp x * |a x * Real.sin (k * x) + b x * Real.cos (k * x)|
        ≤ Real.exp x * (c2 * |x| ^ 2 + c1 * |x| + c0) :=
          mul_le_mul_of_nonneg_left hP_le (Real.exp_pos x).le
      _ = c2 * (x ^ 2 * Real.exp x) + c1 * (|x| * Real.exp x) + c0 * Real.exp x := by
          rw [sq_abs]; ring
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv_Φ
    (Fourier.integrableOn_mul_robinKernel (integrableOn_pow_mul_exp_Iic 2)) hbot_Φ
  have hΦ0 : Φ 0 = 8 * k * (1 - k ^ 2) / (1 + k ^ 2) ^ 3 := by
    dsimp only [Φ, a, b, a2, a1, a0, b2, b1, b0]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.exp_zero]; ring
  rw [Fourier.robinTransform_def, hftc, sub_zero, hΦ0]

/-- Integrability of `(1 + k^2)⁻¹` on `(0, ∞)`. -/
private lemma integrableOn_inv_one_add_sq_Ioi :
    IntegrableOn (fun k : ℝ ↦ (1 + k ^ 2)⁻¹) (Ioi 0) := by
  have hcont : Continuous (fun k : ℝ ↦ (1 + k ^ 2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀
      fun k ↦ (by positivity : (0 : ℝ) < 1 + k ^ 2).ne'
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk_pos : 0 < k := zero_lt_one.trans hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le, Real.rpow_natCast]
  exact inv_anti₀ (by positivity) (by linarith)

/-- Spectral integrability conditions `hF0`, `hF1`, `hF2` for `pointwiseBoundCounterexampleIC` at
`α = 1`. -/
private lemma spectralIntegrable_pointwiseBoundCounterexampleIC :
    let u₀ := pointwiseBoundCounterexampleIC
    IntegrableOn (fun k ↦ (|k| + |1|) * |Fourier.robinTransform 1 u₀ k| / (1 ^ 2 + k ^ 2))
      (Ioi 0) ∧
    IntegrableOn (fun k ↦ |k| * (|k| + |1|) * |Fourier.robinTransform 1 u₀ k| / (1 ^ 2 + k ^ 2))
      (Ioi 0) ∧
    IntegrableOn (Fourier.robinTransform 1 u₀) (Ioi 0) := by
  intro u₀
  have hu0_int : IntegrableOn u₀ (Iic 0) := integrableOn_pow_mul_exp_Iic 2
  have habs_tr : ∀ k > (0 : ℝ), |Fourier.robinTransform 1 u₀ k| ≤ 8 * k / (1 + k ^ 2) ^ 2 := by
    intro k hk; have hden : 0 < 1 + k ^ 2 := by positivity
    rw [robinTransform_one_pointwiseBoundCounterexampleIC k, abs_div, abs_of_pos (pow_pos hden 3),
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hk]
    have h1 : |1 - k ^ 2| ≤ 1 + k ^ 2 :=
      (abs_sub _ _).trans_eq (by simp [abs_of_nonneg (sq_nonneg k)])
    calc 8 * k * |1 - k ^ 2| / (1 + k ^ 2) ^ 3 ≤ 8 * k * (1 + k ^ 2) / (1 + k ^ 2) ^ 3 := by gcongr
      _ = 8 * k / (1 + k ^ 2) ^ 2 := by
          rw [pow_succ' (1 + k ^ 2) 2, ← div_div, mul_div_cancel_right₀ _ hden.ne']
  have hc_abs : Continuous (fun k ↦ |Fourier.robinTransform 1 u₀ k|) :=
    continuous_abs.comp (Fourier.continuous_robinTransform hu0_int)
  have hcancel : ∀ c k : ℝ, c * (1 + k ^ 2) ^ 2 / (1 + k ^ 2) ^ 3 = c * (1 + k ^ 2)⁻¹ := fun c k ↦
    by have hden : 0 < 1 + k ^ 2 := by positivity
       rw [pow_succ (1 + k ^ 2) 2, ← div_div, mul_div_assoc c, div_self (pow_pos hden 2).ne',
         mul_one, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_⟩
  · refine (integrableOn_inv_one_add_sq_Ioi.const_mul 8).mono'
      ((((by fun_prop : Continuous fun k : ℝ ↦ |k| + |1|).mul hc_abs).div
        (by fun_prop : Continuous fun k : ℝ ↦ (1 : ℝ) ^ 2 + k ^ 2)
        fun k ↦ by positivity).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk_pos : 0 < k := hk; have hden : 0 < 1 + k ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_pos hk_pos]
    calc (k + 1) * |Fourier.robinTransform 1 u₀ k| / (1 + k ^ 2)
        ≤ (k + 1) * (8 * k / (1 + k ^ 2) ^ 2) / (1 + k ^ 2) := by gcongr; exact habs_tr k hk_pos
      _ = 8 * k * (k + 1) / (1 + k ^ 2) ^ 3 := by rw [mul_div_assoc', div_div, ← pow_succ]; ring
      _ ≤ 8 * (1 + k ^ 2) ^ 2 / (1 + k ^ 2) ^ 3 := div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (k ^ 2), sq_nonneg (2 * k - 1)]) (by positivity)
      _ = 8 * (1 + k ^ 2)⁻¹ := hcancel 8 k
  · refine (integrableOn_inv_one_add_sq_Ioi.const_mul 12).mono'
      ((((by fun_prop : Continuous fun k : ℝ ↦ |k| * (|k| + |1|)).mul hc_abs).div
        (by fun_prop : Continuous fun k : ℝ ↦ (1 : ℝ) ^ 2 + k ^ 2)
        fun k ↦ by positivity).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk_pos : 0 < k := hk; have hden : 0 < 1 + k ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_pos hk_pos]
    calc k * (k + 1) * |Fourier.robinTransform 1 u₀ k| / (1 + k ^ 2)
        ≤ k * (k + 1) * (8 * k / (1 + k ^ 2) ^ 2) / (1 + k ^ 2) := by gcongr; exact habs_tr k hk_pos
      _ = 8 * k ^ 2 * (k + 1) / (1 + k ^ 2) ^ 3 := by rw [mul_div_assoc', div_div, ← pow_succ]; ring
      _ ≤ 12 * (1 + k ^ 2) ^ 2 / (1 + k ^ 2) ^ 3 := div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (k * (2 * k - 1)), sq_nonneg (k ^ 2), sq_nonneg k])
          (by positivity)
      _ = 12 * (1 + k ^ 2)⁻¹ := hcancel 12 k
  · refine (integrableOn_inv_one_add_sq_Ioi.const_mul 4).mono'
      (Fourier.continuous_robinTransform hu0_int).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk_pos : 0 < k := hk; have hden : 0 < 1 + k ^ 2 := by positivity
    rw [Real.norm_eq_abs]
    calc |Fourier.robinTransform 1 u₀ k| ≤ 8 * k / (1 + k ^ 2) ^ 2 := habs_tr k hk_pos
      _ ≤ 4 * (1 + k ^ 2) / (1 + k ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (k - 1)]) (by positivity)
      _ = 4 * (1 + k ^ 2)⁻¹ := by
          rw [sq (1 + k ^ 2), ← div_div, mul_div_cancel_right₀ _ hden.ne', div_eq_mul_inv]

/-- **Erratum A witness (`pointwiseExpBound_fails_witness`)**:
in Section 5 (`arXiv:2607.02779`, line 408), the manuscript asserts that the continuous-spectrum
solution `ũ(x, t) = F_α⁻¹{û(k, 0) e^{-(k^2+1) t}}` for `α > 0` is bounded pointwise by
`e^{-t} ũ(x, 0)`. Taking `α = 1` and `u₀(x) = x^2 e^x` (smooth, nonnegative on `(-∞, 0]`,
satisfying the Robin BC `u₀'(0) + u₀(0) = 0`, decay at `-∞`, `u₀, u₀' ∈ L¹(-∞, 0]`, and exact
inversion `robinContSol 1 u₀ x 0 = u₀(x)`), we have `u₀(0) = 0`, whereas
`robinContSol 1 u₀ 0 t > 0 = e^{-t} u₀(0)` for **every** `t > 0`. -/
theorem pointwiseExpBound_fails_witness :
    let u₀ := pointwiseBoundCounterexampleIC
    ContDiff ℝ (⊤ : ℕ∞) u₀ ∧ (∀ x ≤ 0, 0 ≤ u₀ x) ∧ deriv u₀ 0 + 1 * u₀ 0 = 0 ∧
    Tendsto u₀ atBot (𝓝 0) ∧ IntegrableOn u₀ (Iic 0) ∧ IntegrableOn (deriv u₀) (Iic 0) ∧
    (∀ x ≤ 0, robinContSol 1 u₀ x 0 = u₀ x) ∧
    (∀ t > 0, Real.exp (-t) * u₀ 0 < robinContSol 1 u₀ 0 t) := by
  intro u₀
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := by
    rw [show u₀ = fun x : ℝ ↦ x ^ 2 * Real.exp x from funext pointwiseBoundCounterexampleIC_def]
    exact (contDiff_id.pow 2).mul Real.contDiff_exp
  have hnonneg : ∀ x ≤ (0 : ℝ), 0 ≤ u₀ x := fun x _ ↦ by
    dsimp only [u₀, pointwiseBoundCounterexampleIC]; positivity
  have hderiv_u0 : ∀ x : ℝ, HasDerivAt u₀ ((2 * x + x ^ 2) * Real.exp x) x := fun x ↦ by
    rw [show u₀ = fun y : ℝ ↦ y ^ 2 * Real.exp y from funext pointwiseBoundCounterexampleIC_def]
    refine ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_exp x)).congr_deriv ?_; norm_num; ring
  have hderiv_eq : deriv u₀ = fun x ↦ (2 * x + x ^ 2) * Real.exp x :=
    funext fun x ↦ (hderiv_u0 x).deriv
  have hbc : deriv u₀ 0 + 1 * u₀ 0 = 0 := by
    rw [hderiv_eq]; dsimp only [u₀, pointwiseBoundCounterexampleIC]; norm_num
  have hbot : Tendsto u₀ atBot (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp tendsto_neg_atBot_atTop).congr fun x ↦ by
      dsimp only [Function.comp_apply, u₀, pointwiseBoundCounterexampleIC]; rw [neg_neg, neg_sq]
  have hu0_int : IntegrableOn u₀ (Iic 0) := integrableOn_pow_mul_exp_Iic 2
  have hu0'_int : IntegrableOn (deriv u₀) (Iic 0) := by
    rw [hderiv_eq, show (fun x : ℝ ↦ (2 * x + x ^ 2) * Real.exp x) =
      fun x : ℝ ↦ 2 * (x ^ 1 * Real.exp x) + x ^ 2 * Real.exp x by ext x; ring]
    exact ((integrableOn_pow_mul_exp_Iic 1).const_mul 2).add (integrableOn_pow_mul_exp_Iic 2)
  obtain ⟨hF0, hF1, hF2⟩ := spectralIntegrable_pointwiseBoundCounterexampleIC
  have hzero_eq : ∀ x ≤ (0 : ℝ), robinContSol 1 u₀ x 0 = u₀ x :=
    fun x hx ↦ robinContSol_zero_eq zero_lt_one (fun y _ ↦ hderiv_u0 y)
      (by fun_prop : Continuous fun x : ℝ ↦ (2 * x + x ^ 2) * Real.exp x).continuousOn hu0_int
      (by rwa [← hderiv_eq]) hbot hF0 hF1 hF2 hx
  refine ⟨hsmooth, hnonneg, hbc, hbot, hu0_int, hu0'_int, hzero_eq, fun t ht ↦ ?_⟩
  have hu0_zero : u₀ 0 = 0 := by simp [u₀, pointwiseBoundCounterexampleIC]
  rw [hu0_zero, mul_zero]
  let g0 : ℝ → ℝ := fun k ↦
    (2 / (π * (1 ^ 2 + k ^ 2))) * Fourier.robinTransform 1 u₀ k * Fourier.robinKernel 1 k 0
  let gt : ℝ → ℝ := fun k ↦ (2 / (π * (1 ^ 2 + k ^ 2))) *
    (Fourier.robinTransform 1 u₀ k * Real.exp (-(k ^ 2 + 1) * t)) * Fourier.robinKernel 1 k 0
  have hg0_int : IntegrableOn g0 (Ioi 0) := by
    refine (hF0.const_mul (2 / π)).mono'
      ((((by fun_prop : Measurable fun k : ℝ ↦ 2 / (π * (1 ^ 2 + k ^ 2))).aestronglyMeasurable.mul
        (Fourier.continuous_robinTransform hu0_int).aestronglyMeasurable).mul
        ((Fourier.continuous_robinKernel 1).comp
          (continuous_id.prodMk continuous_const)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk_pos : 0 < k := hk; have hden' : 0 < π * (1 ^ 2 + k ^ 2) := by positivity
    dsimp only [g0]; rw [Fourier.robinKernel_zero_x, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden']
    calc 2 / (π * (1 ^ 2 + k ^ 2)) * |Fourier.robinTransform 1 u₀ k| * |k|
        ≤ 2 / (π * (1 ^ 2 + k ^ 2)) * |Fourier.robinTransform 1 u₀ k| * (|k| + |1|) := by
          gcongr; linarith [abs_nonneg (1 : ℝ)]
      _ = 2 / π * ((|k| + |1|) * |Fourier.robinTransform 1 u₀ k| / (1 ^ 2 + k ^ 2)) := by
          rw [mul_div_assoc', div_eq_mul_inv (2 : ℝ), div_eq_mul_inv (2 : ℝ), mul_inv]; ring
  have hgt_int : IntegrableOn gt (Ioi 0) :=
    integrableOn_robinContSol_mul one_ne_zero ht hu0_int (g := fun k ↦ Fourier.robinKernel 1 k 0) 0
      ((Fourier.continuous_robinKernel 1).comp (continuous_id.prodMk continuous_const))
      fun k _ ↦ by rw [pow_zero, one_mul]; exact Fourier.abs_robinKernel_le 1 k 0
  have hint0 : ∫ k in Ioi (0 : ℝ), g0 k = 0 := by
    have h0 : robinContSol 1 u₀ 0 0 = ∫ k in Ioi (0 : ℝ), g0 k := by
      rw [robinContSol_def, Fourier.robinInvTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by dsimp [g0]; simp
    linarith [hzero_eq 0 le_rfl, hu0_zero]
  have hfac : ∀ k : ℝ, gt k - Real.exp (-2 * t) * g0 k = (16 * k ^ 2 / (π * (1 + k ^ 2) ^ 4)) *
      ((1 - k ^ 2) * (Real.exp (-(k ^ 2 + 1) * t) - Real.exp (-2 * t))) := fun k ↦ by
    dsimp only [gt, g0]
    rw [Fourier.robinKernel_zero_x, robinTransform_one_pointwiseBoundCounterexampleIC k, one_pow,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv,
      show (1 + k ^ 2) ^ 4 = (1 + k ^ 2) * (1 + k ^ 2) ^ 3 by ring, mul_inv]; ring
  rw [show robinContSol 1 u₀ 0 t = ∫ k in Ioi (0 : ℝ), (gt k - Real.exp (-2 * t) * g0 k) by
    rw [integral_sub hgt_int (hg0_int.const_mul _), integral_const_mul, hint0, mul_zero, sub_zero,
      robinContSol_def, Fourier.robinInvTransform_def]]
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun k ↦ gt k - Real.exp (-2 * t) * g0 k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _
    rw [hfac k]; refine mul_nonneg (by positivity) ?_
    rcases le_or_gt (k ^ 2) 1 with hk2 | hk2
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hdiff_nn
    (hgt_int.sub (hg0_int.const_mul _))]
  have hsub : Ioo (0 : ℝ) 1 ⊆
      Function.support (fun k ↦ gt k - Real.exp (-2 * t) * g0 k) ∩ Ioi 0 := fun k hk ↦ by
    refine ⟨Function.mem_support.mpr ?_, hk.1⟩
    rw [hfac k]; have hk_pos : 0 < k := hk.1; have hk2_lt : k ^ 2 < 1 := by nlinarith [hk.2]
    exact (mul_pos (by positivity)
      (mul_pos (by linarith) (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))))).ne'
  exact (by rw [Real.volume_Ioo]; norm_num : (0 : ENNReal) < volume (Ioo (0 : ℝ) 1)).trans_le
    (measure_mono hsub)

/-- Paper's un-negated bound-state coefficient formula `2 α ∫_{-∞}^0 e^{-α x} g(x) dx`
in Section 5 (`arXiv:2607.02779`, line 420). -/
noncomputable def paperRobinBoundCoeff (α : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * α * ∫ x in Iic (0 : ℝ), Real.exp (-α * x) * g x

/-- Unfolded definition of `paperRobinBoundCoeff`. -/
theorem paperRobinBoundCoeff_def (α : ℝ) (g : ℝ → ℝ) :
    paperRobinBoundCoeff α g = 2 * α * ∫ x in Iic (0 : ℝ), Real.exp (-α * x) * g x := by rfl

/-- Exact sign relation `paperRobinBoundCoeff α g = -Fourier.robinBoundCoeff α g`. -/
@[simp]
theorem paperRobinBoundCoeff_eq_neg (α : ℝ) (g : ℝ → ℝ) :
    paperRobinBoundCoeff α g = -Fourier.robinBoundCoeff α g := by
  rw [paperRobinBoundCoeff_def, Fourier.robinBoundCoeff_def]; ring

/-- **Erratum B witness (`paperBoundCoeff_sign_fails_witness`)**:
in Section 5 (`arXiv:2607.02779`, line 420), the bound-state projection constant in
`\label{SS final eq}` is written as `C = 2 α ∫_{-∞}^0 e^{-α x} ũ(x, 0) dx` (omitting the minus
sign required by `∫_{-∞}^0 e^{-2 α x} dx = -1/(2 α) > 0` for `α < 0`). Taking any `α < 0` and the
smooth `L¹ ∩ L²` bound-state profile `u₀(x) = e^{-α x}`, the paper's formula yields `C_paper = -1`
and evaluates at `(x, t) = (0, 0)` to `-1 ≠ 1 = u₀(0)`, whereas `Fourier.robinBoundCoeff α u₀ = 1`
recovers `u₀(x)` identically for all `x`. -/
theorem paperBoundCoeff_sign_fails_witness {α : ℝ} (hα : α < 0) :
    let u₀ := Fourier.robinBoundState α
    ContDiff ℝ (⊤ : ℕ∞) u₀ ∧ deriv u₀ 0 + α * u₀ 0 = 0 ∧ Tendsto u₀ atBot (𝓝 0) ∧
    IntegrableOn u₀ (Iic 0) ∧ IntegrableOn (fun x ↦ (u₀ x) ^ 2) (Iic 0) ∧
    (∀ k, Fourier.robinTransform α u₀ k = 0) ∧ (∀ x t, robinContSol α u₀ x t = 0) ∧
    paperRobinBoundCoeff α u₀ = -1 ∧
    robinContSol α u₀ 0 0 + robinBoundSol α (paperRobinBoundCoeff α u₀) 0 0 ≠ u₀ 0 ∧
    Fourier.robinBoundCoeff α u₀ = 1 ∧ (∀ x, robinGeneralSol α u₀ x 0 = u₀ x) := by
  intro u₀
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := by
    rw [show u₀ = fun x : ℝ ↦ Real.exp (-α * x) from funext (Fourier.robinBoundState_def α)]
    exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hu0_sq_int : IntegrableOn (fun x ↦ (u₀ x) ^ 2) (Iic 0) := by
    rw [show (fun x ↦ (u₀ x) ^ 2) = fun x ↦ Real.exp ((-2 * α) * x) by
      ext x; simp only [u₀, Fourier.robinBoundState_def, sq, ← Real.exp_add]
      rw [show -α * x + -α * x = -2 * α * x by ring]]
    exact integrableOn_exp_mul_Iic (by linarith : 0 < -2 * α) 0
  have htr_zero : ∀ k, Fourier.robinTransform α u₀ k = 0 :=
    Fourier.robinTransform_robinBoundState hα
  have hcont_zero : ∀ x t, robinContSol α u₀ x t = 0 := fun x t ↦ by
    rw [robinContSol_def, Fourier.robinInvTransform_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun k _ ↦ ?_
    rw [htr_zero k, zero_mul, mul_zero, zero_mul]
  have hcoeff_true : Fourier.robinBoundCoeff α u₀ = 1 := by
    rw [show u₀ = fun x ↦ (1 : ℝ) * Real.exp (-α * x) by
      ext x; simp [u₀, Fourier.robinBoundState_def]]
    exact Fourier.robinBoundCoeff_smul_robinBoundState hα 1
  have hcoeff_paper : paperRobinBoundCoeff α u₀ = -1 := by
    rw [paperRobinBoundCoeff_eq_neg, hcoeff_true]
  have hfail : robinContSol α u₀ 0 0 + robinBoundSol α (paperRobinBoundCoeff α u₀) 0 0 ≠ u₀ 0 := by
    rw [hcont_zero 0 0, hcoeff_paper, robinBoundSol_def]
    simp only [u₀, Fourier.robinBoundState_zero, mul_zero, Real.exp_zero, mul_one, zero_add]
    norm_num
  have hrecover : ∀ x, robinGeneralSol α u₀ x 0 = u₀ x := fun x ↦ by
    rw [robinGeneralSol_def, hcont_zero x 0, hcoeff_true, robinBoundSol_def]; simp [u₀]
  exact ⟨hsmooth, Fourier.robinBoundState_boundary_cond α, Fourier.tendsto_robinBoundState_atBot hα,
    Fourier.integrableOn_robinBoundState hα, hu0_sq_int, htr_zero, hcont_zero, hcoeff_paper, hfail,
    hcoeff_true, hrecover⟩

end Papers.arxiv_2607_02779
