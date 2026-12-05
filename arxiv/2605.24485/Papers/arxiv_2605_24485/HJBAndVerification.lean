/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_24485.Assumptions
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Static Gibbs Free Energy, HJB PDE, Fokker–Planck Identity, and Monotonicity in Regularization

Formalization of the analytic PDE and variational components of Section 2.1–2.2 of Qin Li,
Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex optimization*
(`arXiv:2605.24485`). Full stochastic verification (`Theorem \ref{main_value}`) and path-space
realization (`Remark \ref{path_space_remark}`) are proved without smuggled Itô hypotheses in
`PathSpaceControl.lean` and `StochasticVerification.lean`.

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `staticFreeEnergy`, `staticFreeEnergy_gibbsDensity`, `staticFreeEnergy_ge`,
  `staticFreeEnergy_eq_iff`: static Gibbs free energy and variational minimizer (`lines 272–276`).
* `hasDerivAt_hLambda_time`, `hLambda_heat_eq`: backward heat equation `\eqref{h_lambda_heat}`.
* `hasDerivAt_valueFun_time`, `valueFun_hjb_eq`: backward viscous eikonal HJB PDE `\eqref{hjb}`.
* `hLambda_contDiffOn_Iio`, `hLambdaClosed_continuousOn_Iic`,
  `valueFunClosed_contDiffOn_Iio`, `valueFunClosed_continuousOn_Iic`, `valueFunClosed_terminal`:
  joint `C^∞` smoothness on `(-∞, T) × ℝ^d`, continuity on `(-∞, T] × ℝ^d`, and `V_λ(T, x) = f(x)`.
* `optimalDrift_eq_neg_smul_gradient_valueFun`, `controlHamiltonian`,
  `controlHamiltonian_eq_sq_sub`, `controlHamiltonian_ge`, `controlHamiltonian_eq_iff`,
  `finiteHorizonCost`: quadratic Hamiltonian completion, optimal feedback selector
  `\eqref{optimal_feedback_formula}`, and finite-horizon stochastic control criterion
  `\eqref{def_Jtx}`.
* `valueFunClosed_monotone_lambda`, `valueFun_tendsto_free_diffusion`: monotonicity in `λ > 0`
  and free-diffusion limit as `λ → +∞` (`Remark \ref{monotonicity_lambda}`).
* `hLambda_fokkerPlanck_eq`, `pmp_adjoint_reduces_to_hjb`: classical Fokker–Planck equation
  `\eqref{FP}` for `h_λ` under `u_λ^*` and reduction of the Pontryagin adjoint PDE to HJB
  (`Remark \ref{pmp_remark}`).

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Static free-energy variational principle (`lines 272–276`): `staticFreeEnergy*`.
* Fokker–Planck equation `\eqref{FP}` (`lines 247–250`): `hLambda_fokkerPlanck_eq`.
* Theorem `\ref{main_value}`, `\eqref{h_lambda_heat}`, `\eqref{hjb}`,
  `\eqref{optimal_feedback_formula}` (`lines 298–340`): `hasDerivAt_hLambda_time`,
  `hLambda_heat_eq`, `hasDerivAt_valueFun_time`, `valueFun_hjb_eq`, `hLambda_contDiffOn_Iio`,
  `hLambdaClosed_continuousOn_Iic`, `valueFunClosed_*`,
  `optimalDrift_eq_neg_smul_gradient_valueFun`, `controlHamiltonian*`, `finiteHorizonCost`.
* Remark `\ref{monotonicity_lambda}` (`lines 348–351`): `valueFunClosed_monotone_lambda`,
  `valueFun_tendsto_free_diffusion`.
* Remark `\ref{pmp_remark}` (`lines 354–366`): `pmp_adjoint_reduces_to_hjb`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Static Gibbs Free-Energy Variational Principle (`lines 272–276`) -/

section StaticFreeEnergy

variable {d : ℕ}

/-- Static Gibbs free-energy functional at effective temperature `2λβ / T`:
`F_λ(ρ) = ∫ f(y) ρ(y) dy + (2λβ / T) ∫ ρ(y) log ρ(y) dy`. -/
@[expose] def staticFreeEnergy (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ y, f y * ρ y) + (2 * lam * β / T) * (∫ y, ρ y * Real.log (ρ y))

/-- Definitional unfolding of `staticFreeEnergy`. -/
theorem staticFreeEnergy_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    staticFreeEnergy f T β lam ρ =
      (∫ y, f y * ρ y) + (2 * lam * β / T) * (∫ y, ρ y * Real.log (ρ y)) := rfl

private lemma mul_log_sub_mul_log_sub_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    0 ≤ x * Real.log x - x * Real.log a - (x - a) := by
  linarith [Real.mul_log_sub_mul_log_ge ha hx]

private lemma mul_log_sub_mul_log_sub_eq_zero_iff {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x * Real.log x - x * Real.log a - (x - a) = 0 ↔ x = a := by
  constructor
  · intro h0
    rcases hx.eq_or_lt with rfl | hxpos
    · simp only [zero_mul, sub_zero, zero_sub, neg_eq_zero] at h0; exact (ha.ne' h0).elim
    · have hlog : Real.log (a / x) = a / x - 1 := by
        rw [Real.log_div ha.ne' hxpos.ne']
        have h1 : x * (Real.log a - Real.log x - (a / x - 1)) = 0 := by
          rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ a hxpos.ne', mul_one]; linarith
        exact sub_eq_zero.1 ((mul_eq_zero.mp h1).resolve_left hxpos.ne')
      have hdiv : a / x = 1 := by
        by_contra hne
        have hexp := Real.add_one_lt_exp (sub_ne_zero.2 hne)
        rw [← hlog, Real.exp_log (div_pos ha hxpos)] at hexp; linarith
      exact ((div_eq_one_iff_eq hxpos.ne').1 hdiv).symm
  · rintro rfl; ring

private lemma continuous_gibbsDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) (T β lam : ℝ) : Continuous (gibbsDensity f T β lam) := by
  rw [show gibbsDensity f T β lam = fun y ↦
      Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam from
    funext (gibbsDensity_def f T β lam)]
  exact (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _

private lemma integrable_mul_gibbsDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (fun y ↦ f y * gibbsDensity f T β lam y) := by
  have hM : 0 < partitionFunc f T β lam := partitionFunc_pos hf hT hβ hlam
  refine ((hf.integrable_abs_mul_exp (invTemp_pos hT hβ hlam)).div_const
    (partitionFunc f T β lam)).mono'
    (hf.contDiff.continuous.mul (continuous_gibbsDensity hf T β lam)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [gibbsDensity_def, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (Real.exp_pos (-invTemp T β lam * f y)), abs_of_pos hM, mul_div_assoc]

/-- At the normalized Gibbs density `π_λ`, the static free energy equals
`-(2λβ / T) log M_λ`. -/
theorem staticFreeEnergy_gibbsDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    staticFreeEnergy f T β lam (gibbsDensity f T β lam) =
      -(2 * lam * β / T) * Real.log (partitionFunc f T β lam) := by
  have hM : partitionFunc f T β lam ≠ 0 := (partitionFunc_pos hf hT hβ hlam).ne'
  have hpw : ∀ y, gibbsDensity f T β lam y * Real.log (gibbsDensity f T β lam y) =
      -invTemp T β lam * (f y * gibbsDensity f T β lam y) -
        Real.log (partitionFunc f T β lam) * gibbsDensity f T β lam y := fun y ↦ by
    rw [gibbsDensity_def, Real.log_div (Real.exp_pos _).ne' hM, Real.log_exp]; ring
  simp_rw [staticFreeEnergy_def, hpw]
  rw [integral_sub ((integrable_mul_gibbsDensity hf hT hβ hlam).const_mul _)
      ((integrable_gibbsDensity hf hT hβ hlam).const_mul _),
    integral_const_mul, integral_const_mul, integral_gibbsDensity hf hT hβ hlam, mul_one,
    invTemp_def]; field_simp [hT.ne', hβ.ne', hlam.ne']; ring

private lemma staticFreeEnergy_sub_gibbs_eq_kl {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_one : ∫ y, ρ y = 1)
    (hfρ : Integrable (fun y ↦ f y * ρ y)) (hρlog : Integrable (fun y ↦ ρ y * Real.log (ρ y))) :
    Integrable (fun y ↦ (ρ y * Real.log (ρ y) - ρ y * Real.log (gibbsDensity f T β lam y)) -
          (ρ y - gibbsDensity f T β lam y)) ∧
      staticFreeEnergy f T β lam ρ - -(2 * lam * β / T) * Real.log (partitionFunc f T β lam) =
        (2 * lam * β / T) * ∫ y, ((ρ y * Real.log (ρ y) -
          ρ y * Real.log (gibbsDensity f T β lam y)) - (ρ y - gibbsDensity f T β lam y)) := by
  have hρ_int : Integrable ρ := Integrable.of_integral_ne_zero (by linarith)
  have hπ_int : Integrable (gibbsDensity f T β lam) := integrable_gibbsDensity hf hT hβ hlam
  have hM : partitionFunc f T β lam ≠ 0 := (partitionFunc_pos hf hT hβ hlam).ne'
  have hlogπ : ∀ y, ρ y * Real.log (gibbsDensity f T β lam y) =
      -invTemp T β lam * (f y * ρ y) - Real.log (partitionFunc f T β lam) * ρ y := fun y ↦ by
    rw [gibbsDensity_def, Real.log_div (Real.exp_pos _).ne' hM, Real.log_exp]; ring
  have hint_logπ : Integrable (fun y ↦ ρ y * Real.log (gibbsDensity f T β lam y)) := by
    simp_rw [hlogπ]; exact (hfρ.const_mul _).sub (hρ_int.const_mul _)
  refine ⟨(hρlog.sub hint_logπ).sub (hρ_int.sub hπ_int), ?_⟩
  rw [integral_sub (f := fun y ↦ ρ y * Real.log (ρ y) - ρ y * Real.log (gibbsDensity f T β lam y))
      (g := fun y ↦ ρ y - gibbsDensity f T β lam y) (hρlog.sub hint_logπ) (hρ_int.sub hπ_int),
    integral_sub (f := fun y ↦ ρ y * Real.log (ρ y))
      (g := fun y ↦ ρ y * Real.log (gibbsDensity f T β lam y)) hρlog hint_logπ,
    integral_sub hρ_int hπ_int, hρ_one, integral_gibbsDensity hf hT hβ hlam, sub_self, sub_zero]
  have hlogπ_int : ∫ y, ρ y * Real.log (gibbsDensity f T β lam y) =
      -invTemp T β lam * (∫ y, f y * ρ y) - Real.log (partitionFunc f T β lam) := by
    simp_rw [hlogπ]
    rw [integral_sub (f := fun y ↦ -invTemp T β lam * (f y * ρ y))
        (g := fun y ↦ Real.log (partitionFunc f T β lam) * ρ y)
        (hfρ.const_mul _) (hρ_int.const_mul _),
      integral_const_mul, integral_const_mul, hρ_one, mul_one]
  rw [hlogπ_int, staticFreeEnergy_def, invTemp_def]; field_simp [hT.ne', hβ.ne', hlam.ne']; ring

/-- **Gibbs free-energy lower bound (`lines 272–276`).** For any nonnegative density `ρ` with
`∫ ρ = 1` and integrable `f * ρ` and `ρ * log ρ`, `-(2λβ / T) log M_λ ≤ F_λ(ρ)`. -/
theorem staticFreeEnergy_ge {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_one : ∫ y, ρ y = 1)
    (hfρ : Integrable (fun y ↦ f y * ρ y)) (hρlog : Integrable (fun y ↦ ρ y * Real.log (ρ y))) :
    -(2 * lam * β / T) * Real.log (partitionFunc f T β lam) ≤ staticFreeEnergy f T β lam ρ := by
  obtain ⟨_, hdiff⟩ := staticFreeEnergy_sub_gibbs_eq_kl hf hT hβ hlam hρ_one hfρ hρlog
  have hkl_nn : 0 ≤ ∫ y, (ρ y * Real.log (ρ y) - ρ y * Real.log (gibbsDensity f T β lam y) -
      (ρ y - gibbsDensity f T β lam y)) :=
    integral_nonneg fun y ↦ mul_log_sub_mul_log_sub_nonneg (gibbsDensity_pos hf hT hβ hlam y)
      (hρ_nn y)
  have h1 := mul_nonneg (show 0 ≤ 2 * lam * β / T by positivity) hkl_nn; linarith

/-- **Uniqueness of the Gibbs minimizer (`lines 272–276`).** Under the hypotheses of
`staticFreeEnergy_ge`, equality `staticFreeEnergy f T β lam ρ = -(2λβ / T) log M_λ` holds if and
only if `ρ =ᵐ[volume] gibbsDensity f T β lam`. -/
theorem staticFreeEnergy_eq_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_one : ∫ y, ρ y = 1)
    (hfρ : Integrable (fun y ↦ f y * ρ y)) (hρlog : Integrable (fun y ↦ ρ y * Real.log (ρ y))) :
    staticFreeEnergy f T β lam ρ = -(2 * lam * β / T) * Real.log (partitionFunc f T β lam) ↔
      ρ =ᵐ[volume] gibbsDensity f T β lam := by
  obtain ⟨hint_kl, hdiff⟩ := staticFreeEnergy_sub_gibbs_eq_kl hf hT hβ hlam hρ_one hfρ hρlog
  rw [← sub_eq_zero, hdiff, mul_eq_zero_iff_left (by positivity : 2 * lam * β / T ≠ 0),
    integral_eq_zero_iff_of_nonneg (fun y ↦
      mul_log_sub_mul_log_sub_nonneg (gibbsDensity_pos hf hT hβ hlam y) (hρ_nn y)) hint_kl]
  exact ⟨fun hae ↦ hae.mono fun y hy ↦
      (mul_log_sub_mul_log_sub_eq_zero_iff (gibbsDensity_pos hf hT hβ hlam y) (hρ_nn y)).1 hy,
    fun hae ↦ hae.mono fun y hy ↦
      (mul_log_sub_mul_log_sub_eq_zero_iff (gibbsDensity_pos hf hT hβ hlam y) (hρ_nn y)).2 hy⟩
end StaticFreeEnergy

/-! ### 2. Backward Heat Equation, Viscous Eikonal HJB PDE, and Joint Regularity -/

section HeatAndHJB

variable {d : ℕ}

private lemma ae_norm_gibbsDensity_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin d),
      ‖gibbsDensity f T β lam y‖ ≤
        Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam :=
  ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam y).le]
    exact gibbsDensity_le hf hT hβ hlam y

private lemma aestronglyMeasurable_gibbsDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) (T β lam : ℝ) :
    AEStronglyMeasurable (gibbsDensity f T β lam) volume :=
  (continuous_gibbsDensity hf T β lam).aestronglyMeasurable

/-- Time derivative of `h_λ(s, x)` for `s < T`: `∂_s h_λ(t, x) = -β Δ h_λ(t, x)`. -/
theorem hasDerivAt_hLambda_time {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ hLambda f T β lam s x) (-β * Δ (hLambda f T β lam t) x) t := by
  have hcomp : HasDerivAt
      (fun s ↦ (TauCeti.heatKernel (β * (T - s)) ⋆ gibbsDensity f T β lam) x)
      (Δ (TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam) x * -β) t :=
    HasDerivAt.comp (h₂ := fun r ↦ (TauCeti.heatKernel r ⋆ gibbsDensity f T β lam) x)
      (h := fun s ↦ β * (T - s)) t
      (TauCeti.hasDerivAt_heatKernel_convolution (mul_pos hβ (sub_pos.2 ht))
        (ae_norm_gibbsDensity_le hf hT hβ hlam) x)
      (by simpa using ((hasDerivAt_id t).const_sub T).const_mul β)
  rw [show (fun s ↦ (TauCeti.heatKernel (β * (T - s)) ⋆ gibbsDensity f T β lam) x) =
      fun s ↦ hLambda f T β lam s x from rfl,
    show (TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam) =
      hLambda f T β lam t from rfl] at hcomp
  simpa [mul_comm] using hcomp

/-- **Backward heat equation (`\eqref{h_lambda_heat}`).** For `t < T`,
`∂_t h_λ(t, x) + β Δ h_λ(t, x) = 0`. -/
theorem hLambda_heat_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ hLambda f T β lam s x) t + β * Δ (hLambda f T β lam t) x = 0 := by
  rw [(hasDerivAt_hLambda_time hf hT hβ hlam ht x).deriv]; ring

private lemma contDiff_hLambda_space {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam t) :=
  TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 ht))
    (ae_norm_gibbsDensity_le hf hT hβ hlam)

/-- Time derivative of `V_λ(s, x)` satisfying the backward viscous eikonal HJB equation
(`\eqref{hjb}`) for `t < T`. -/
theorem hasDerivAt_valueFun_time {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ valueFun f T β lam s x)
      ((T / (2 * lam)) * ‖gradient (valueFun f T β lam t) x‖ ^ 2 -
        β * Δ (valueFun f T β lam t) x) t := by
  set h := hLambda f T β lam t
  have hh_pos : ∀ y, 0 < h y := hLambda_pos hf hT hβ hlam ht
  have hh_cd : ContDiff ℝ 2 h := (contDiff_hLambda_space hf hT hβ hlam ht).of_le (by norm_num)
  set c : ℝ := 2 * lam * β / T
  set F : ℝ → ℝ := fun r ↦ -c * Real.log r - c * Real.log (partitionFunc f T β lam)
  have hV_eq : ∀ s y, valueFun f T β lam s y = F (hLambda f T β lam s y) := fun s y ↦ by
    rw [valueFun_def, phiLambda_def]; dsimp only [F, c]; ring
  have hF_deriv : ∀ {r : ℝ}, 0 < r → HasDerivAt F (-c * r⁻¹) r := fun {r} hr ↦ by
    simpa only [zero_mul, sub_zero] using ((Real.hasDerivAt_log hr.ne').const_mul (-c)).sub_const
      (c * Real.log (partitionFunc f T β lam))
  have hF_deriv_eq : ∀ r ∈ Ioi (0 : ℝ), deriv F r = -c * r⁻¹ := fun r hr ↦
    (hF_deriv (Set.mem_Ioi.1 hr)).deriv
  have hF_at : ContDiffAt ℝ 2 F (h x) :=
    ((contDiffOn_const.mul (Real.contDiffOn_log.mono fun _ hr ↦ (Set.mem_Ioi.1 hr).ne')).sub
      contDiffOn_const).contDiffAt (Ioi_mem_nhds (hh_pos x))
  have hF_deriv2 : deriv (deriv F) (h x) = c * ((h x) ^ 2)⁻¹ := by
    rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds (hh_pos x)) hF_deriv_eq).deriv_eq]; simp
  have hV_fun : valueFun f T β lam t = F ∘ h := funext (hV_eq t)
  have hgrad_V : gradient (valueFun f T β lam t) x = (-c * (h x)⁻¹) • gradient h x := by
    rw [hV_fun]; exact ((hF_deriv (hh_pos x)).comp_hasGradientAt
      ((hh_cd.differentiable (by norm_num) x).hasGradientAt)).gradient
  have hlap_V : Δ (valueFun f T β lam t) x =
      (c * ((h x) ^ 2)⁻¹) * ‖gradient h x‖ ^ 2 + (-c * (h x)⁻¹) * Δ h x := by
    rw [hV_fun, hF_at.laplacian_comp hh_cd.contDiffAt, hF_deriv2, hF_deriv_eq (h x) (hh_pos x)]
  rw [show (fun s ↦ valueFun f T β lam s x) = F ∘ fun s ↦ hLambda f T β lam s x from
    funext fun s ↦ hV_eq s x]
  refine ((hF_deriv (hh_pos x)).comp t (hasDerivAt_hLambda_time hf hT hβ hlam ht x)).congr_deriv ?_
  rw [hgrad_V, hlap_V, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hhx : hLambda f T β lam t x ≠ 0 := (hh_pos x).ne'
  dsimp only [c, h]; field_simp [hT.ne', hβ.ne', hlam.ne', hhx]; ring

/-- **Backward viscous eikonal HJB PDE (`\eqref{hjb}`).** For `t < T`,
`∂_t V_λ(t, x) = (T / (2λ)) ‖∇V_λ(t, x)‖² - β ΔV_λ(t, x)`. -/
theorem valueFun_hjb_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ valueFun f T β lam s x) t =
      (T / (2 * lam)) * ‖gradient (valueFun f T β lam t) x‖ ^ 2 -
        β * Δ (valueFun f T β lam t) x :=
  (hasDerivAt_valueFun_time hf hT hβ hlam ht x).deriv

/-- Polynomial-growth `C^∞` spatial weight on `EuclideanSpace ℝ (Fin d)` into a normed
space `F`. -/
private structure PolyGrowth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : EuclideanSpace ℝ (Fin d) → F) : Prop where
  contDiff : ∀ n : ℕ, ContDiff ℝ n P
  bound : ∀ m : ℕ, ∃ C ≥ 0, ∃ k : ℕ, ∀ z : EuclideanSpace ℝ (Fin d),
    ‖iteratedFDeriv ℝ m P z‖ ≤ C * (1 + ‖z‖) ^ k

private lemma polyGrowth_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    PolyGrowth (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) where
  contDiff _ := contDiff_const
  bound m := by
    cases m with
    | zero => refine ⟨‖c‖, norm_nonneg c, 0, fun z ↦ ?_⟩; simp [norm_iteratedFDeriv_zero]
    | succ m =>
      refine ⟨0, le_rfl, 0, fun z ↦ ?_⟩; simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]

private lemma polyGrowth_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F) : PolyGrowth (⇑L) where
  contDiff _ := L.contDiff
  bound m := by
    cases m with
    | zero =>
      refine ⟨‖L‖, norm_nonneg L, 1, fun z ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, pow_one]
      exact (L.le_opNorm z).trans (by nlinarith [norm_nonneg L])
    | succ m =>
      cases m with
      | zero =>
        refine ⟨‖L‖, norm_nonneg L, 0, fun z ↦ ?_⟩
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv, pow_zero, mul_one]
      | succ m =>
        refine ⟨0, le_rfl, 0, fun z ↦ ?_⟩
        have h2 : iteratedFDeriv ℝ (m + 1) (fderiv ℝ ⇑L) z = 0 := by
          rw [show fderiv ℝ ⇑L = fun _ ↦ L from funext fun _ ↦ L.fderiv]
          exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) L) z
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, h2, map_zero, norm_zero,
          zero_mul]

private lemma polyGrowth_bilin {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {P₁ : EuclideanSpace ℝ (Fin d) → F₁}
    {P₂ : EuclideanSpace ℝ (Fin d) → F₂} (h₁ : PolyGrowth P₁) (h₂ : PolyGrowth P₂) :
    PolyGrowth (fun z ↦ B (P₁ z) (P₂ z)) where
  contDiff n := B.isBoundedBilinearMap.contDiff.comp ((h₁.contDiff n).prodMk (h₂.contDiff n))
  bound m := by
    choose C₁ hC₁ k₁ hb₁ using h₁.bound; choose C₂ hC₂ k₂ hb₂ using h₂.bound
    set K : ℕ := Finset.sup (Finset.range (m + 1)) fun i ↦ k₁ i + k₂ (m - i)
    set C : ℝ := ∑ i ∈ Finset.range (m + 1), ‖B‖ * (m.choose i : ℝ) * C₁ i * C₂ (m - i)
    refine ⟨C, Finset.sum_nonneg fun i _ ↦ by
      have := hC₁ i; have := hC₂ (m - i); positivity, K, fun z ↦ ?_⟩
    have h1z : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    refine (B.norm_iteratedFDeriv_le_of_bilinear (𝕜 := ℝ) (N := m)
      (h₁.contDiff m) (h₂.contDiff m) z le_rfl).trans ?_
    simp only [C, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hk : k₁ i + k₂ (m - i) ≤ K := Finset.le_sup (f := fun j ↦ k₁ j + k₂ (m - j)) hi
    calc ‖B‖ * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i P₁ z‖ * ‖iteratedFDeriv ℝ (m - i) P₂ z‖)
        ≤ ‖B‖ * ((m.choose i : ℝ) * (C₁ i * (1 + ‖z‖) ^ k₁ i) *
            (C₂ (m - i) * (1 + ‖z‖) ^ k₂ (m - i))) := by
          have := hC₁ i
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left (hb₁ i z) (Nat.cast_nonneg _))
              (hb₂ (m - i) z) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = ‖B‖ * (m.choose i : ℝ) * C₁ i * C₂ (m - i) * (1 + ‖z‖) ^ (k₁ i + k₂ (m - i)) := by
          rw [pow_add]; ring
      _ ≤ ‖B‖ * (m.choose i : ℝ) * C₁ i * C₂ (m - i) * (1 + ‖z‖) ^ K := by
          have := hC₁ i; have := hC₂ (m - i); gcongr

private lemma polyGrowth_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P₁ : EuclideanSpace ℝ (Fin d) → ℝ} {P₂ : EuclideanSpace ℝ (Fin d) → F}
    (h₁ : PolyGrowth P₁) (h₂ : PolyGrowth P₂) : PolyGrowth (fun z ↦ P₁ z • P₂ z) :=
  polyGrowth_bilin (ContinuousLinearMap.lsmul ℝ ℝ) h₁ h₂

private lemma polyGrowth_norm_sq :
    PolyGrowth (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) where
  contDiff _ := contDiff_norm_sq ℝ
  bound m := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (2 : ℝ) • innerSL ℝ
    have hfd_sq : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) = ⇑L := funext fun w ↦
      ((hasFDerivAt_id w).norm_sq.congr_fderiv (ContinuousLinearMap.ext fun u ↦ by
        dsimp only [L]; simp; rfl)).fderiv
    cases m with
    | zero =>
      refine ⟨1, zero_le_one, 2, fun z ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (sq_nonneg _), one_mul]
      nlinarith [norm_nonneg z]
    | succ m =>
      obtain ⟨C, hC, k, hb⟩ := (polyGrowth_clm L).bound m
      refine ⟨C, hC, k, fun z ↦ ?_⟩
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        hfd_sq]; exact hb z

private lemma polyGrowth_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : EuclideanSpace ℝ (Fin d) → F} (hP : PolyGrowth P) : PolyGrowth (fderiv ℝ P) where
  contDiff n := (hP.contDiff (n + 1)).fderiv_right le_rfl
  bound m := by
    obtain ⟨C, hC, k, hb⟩ := hP.bound (m + 1)
    refine ⟨C, hC, k, fun z ↦ ?_⟩; rw [norm_iteratedFDeriv_fderiv]; exact hb z

private lemma exists_dom_weighted_heatKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    {P : EuclideanSpace ℝ (Fin d) → F} (hP : PolyGrowth P) (a : ℕ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, Integrable B volume ∧
      ∀ᵐ y, ∀ p ∈ ball (r₀, x₀) (min (r₀ / 2) 1),
        ‖(p.1 ^ (-(a : ℝ)) * TauCeti.heatKernel p.1 (p.2 - y) * g y) • P (p.2 - y)‖ ≤ B y := by
  obtain ⟨C_P, hCP, k, hbP⟩ := hP.bound 0
  obtain ⟨C_G, _, hbG⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le
    (E := EuclideanSpace ℝ (Fin d)) (by positivity : 0 < 3 * r₀) k
  have hr₀_half : 0 < r₀ / 2 := half_pos hr₀
  set A₁ : ℝ := (r₀ / 2) ^ (-(a : ℝ))
  set A₂ : ℝ := (6 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * r₀))
  set A₃ : ℝ := C_P * (2 : ℝ) ^ k
  set c₀ : ℝ := A₁ * A₃ * A₂ * C_G * max M 0
  refine ⟨fun y ↦ c₀ * TauCeti.heatKernel (6 * r₀) (x₀ - y),
    ((TauCeti.integrable_heatKernel
      (by positivity : 0 < 6 * r₀)).comp_sub_left x₀).const_mul c₀, ?_⟩
  filter_upwards [hM] with y hy p hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, Real.dist_eq, abs_lt,
    dist_eq_norm] at hp
  obtain ⟨⟨⟨hr_lo, hr_hi⟩, _⟩, ⟨_, hx1⟩⟩ := hp
  have hr_pos : 0 < p.1 := by linarith
  have ha_le : p.1 ^ (-(a : ℝ)) ≤ A₁ := by
    dsimp only [A₁]; rw [Real.rpow_neg hr_pos.le, Real.rpow_neg hr₀_half.le]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow hr₀_half.le (by linarith) (Nat.cast_nonneg a))
  have h1z : 1 + ‖p.2 - y‖ ≤ 2 * (1 + ‖x₀ - y‖) := by
    have := (norm_add_le (p.2 - x₀) (x₀ - y)).trans_eq'
      (congrArg norm (sub_add_sub_cancel p.2 x₀ y))
    nlinarith [norm_nonneg (x₀ - y)]
  have hP_y : ‖P (p.2 - y)‖ ≤ A₃ * (1 + ‖x₀ - y‖) ^ k := by
    have h0 : ‖P (p.2 - y)‖ ≤ C_P * (1 + ‖p.2 - y‖) ^ k := by
      simpa [norm_iteratedFDeriv_zero] using hbP (p.2 - y)
    have hpow := (pow_le_pow_left₀ (by positivity) h1z k).trans_eq (mul_pow _ _ _)
    exact h0.trans ((mul_le_mul_of_nonneg_left hpow hCP).trans_eq (by dsimp only [A₃]; ring))
  have hsq : ‖x₀ - y‖ ^ 2 ≤ 2 * ‖p.2 - y‖ ^ 2 + 2 := by
    have htr : ‖x₀ - y‖ ≤ ‖p.2 - y‖ + 1 := by
      have := norm_sub_le_norm_sub_add_norm_sub x₀ p.2 y
      rw [norm_sub_rev x₀ p.2] at this; linarith
    have : ‖x₀ - y‖ ^ 2 ≤ (‖p.2 - y‖ + 1) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖p.2 - y‖ - 1)]
  have hhk : TauCeti.heatKernel p.1 (p.2 - y) ≤ A₂ * TauCeti.heatKernel (3 * r₀) (x₀ - y) := by
    rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    have hpref : (4 * π * p.1) ^ (-(d : ℝ) / 2) ≤
        (6 : ℝ) ^ ((d : ℝ) / 2) * (4 * π * (3 * r₀)) ^ (-(d : ℝ) / 2) := by
      have h2 := Real.rpow_le_rpow (by positivity) (by nlinarith [pi_pos] :
        4 * π * (3 * r₀) ≤ 6 * (4 * π * p.1)) (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
      rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_eq_one_div,
        inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact h2.trans_eq (Real.mul_rpow (by positivity) (by positivity))
    have hexp : Real.exp (-‖p.2 - y‖ ^ 2 / (4 * p.1)) ≤
        Real.exp (1 / (2 * r₀)) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (3 * r₀))) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have h1 := div_le_div_of_nonneg_right (by linarith : -‖p.2 - y‖ ^ 2 ≤ 1 - ‖x₀ - y‖ ^ 2 / 2)
        (by positivity : (0 : ℝ) ≤ 4 * p.1)
      have h2 : 1 / (4 * p.1) ≤ 1 / (2 * r₀) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 : -(‖x₀ - y‖ ^ 2 / 2) / (4 * p.1) ≤ -‖x₀ - y‖ ^ 2 / (4 * (3 * r₀)) := by
        rw [neg_div, neg_div, neg_le_neg_iff,
          show ‖x₀ - y‖ ^ 2 / 2 / (4 * p.1) = ‖x₀ - y‖ ^ 2 / (4 * (2 * p.1)) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      linarith [show (1 - ‖x₀ - y‖ ^ 2 / 2) / (4 * p.1) =
        1 / (4 * p.1) + -(‖x₀ - y‖ ^ 2 / 2) / (4 * p.1) by ring]
    exact (mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)).trans_eq
      (by dsimp only [A₂]; ring)
  have hbG_y : (1 + ‖x₀ - y‖) ^ k * TauCeti.heatKernel (3 * r₀) (x₀ - y) ≤
      C_G * TauCeti.heatKernel (6 * r₀) (x₀ - y) := by
    simpa [show 2 * (3 * r₀) = 6 * r₀ by ring] using hbG (x₀ - y)
  have hK_nn : 0 ≤ TauCeti.heatKernel p.1 (p.2 - y) := (TauCeti.heatKernel_pos hr_pos _).le
  have hK3_nn : 0 ≤ TauCeti.heatKernel (3 * r₀) (x₀ - y) :=
    (TauCeti.heatKernel_pos (by positivity) _).le
  rw [norm_smul, norm_mul, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), Real.norm_of_nonneg hK_nn]
  have h2 := mul_le_mul (mul_le_mul (mul_le_mul ha_le hhk hK_nn (by dsimp only [A₁]; positivity))
      (hy.trans (le_max_left M 0)) (norm_nonneg _) (by dsimp only [A₁, A₂]; positivity))
    hP_y (norm_nonneg _) (by dsimp only [A₁, A₂]; positivity)
  calc p.1 ^ (-(a : ℝ)) * TauCeti.heatKernel p.1 (p.2 - y) * ‖g y‖ * ‖P (p.2 - y)‖
      ≤ (A₁ * A₃ * A₂ * max M 0) *
          ((1 + ‖x₀ - y‖) ^ k * TauCeti.heatKernel (3 * r₀) (x₀ - y)) := by linarith [h2]
    _ ≤ (A₁ * A₃ * A₂ * max M 0) * (C_G * TauCeti.heatKernel (6 * r₀) (x₀ - y)) :=
        mul_le_mul_of_nonneg_left hbG_y (by dsimp only [A₁, A₂, A₃]; positivity)
    _ = c₀ * TauCeti.heatKernel (6 * r₀) (x₀ - y) := by dsimp only [c₀]; ring

private lemma hasFDerivAt_heatKernel_uncurry {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : 0 < q.1)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel w.1 (w.2 - y))
      (Δ (TauCeti.heatKernel q.1 : EuclideanSpace ℝ (Fin d) → ℝ) (q.2 - y) •
          ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        (-(1 / (2 * q.1)) * TauCeti.heatKernel q.1 (q.2 - y)) •
          ((innerSL ℝ (q.2 - y)).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))))) q := by
  have hd1 : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ (4 * π * w.1) ^ (-(d : ℝ) / 2))
      ((-(d : ℝ) / 2 * (4 * π * q.1) ^ (-(d : ℝ) / 2 - 1) * (4 * π)) •
        ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) q :=
    ((Real.hasDerivAt_rpow_const (Or.inl (by positivity : 4 * π * q.1 ≠ 0))
      (p := -(d : ℝ) / 2)).comp_hasFDerivAt
      q ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (4 * π))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨t, v⟩ ↦ by simp [mul_assoc])
  have hnorm_fd : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖w.2 - y‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ (q.2 - y)).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) q :=
    (((hasFDerivAt_id (q.2 - y)).norm_sq).comp q
      ((hasFDerivAt_snd (p := q)).sub_const y)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨t, v⟩ ↦ by simp [innerSL_apply_apply])
  have harg_fd : HasFDerivAt
      (fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ -‖w.2 - y‖ ^ 2 / (4 * w.1))
      ((‖q.2 - y‖ ^ 2 / (4 * q.1 ^ 2)) •
          ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        (-(1 / (2 * q.1)) • innerSL ℝ (q.2 - y)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) q := by
    have hinv := (hasDerivAt_inv (by positivity : 4 * q.1 ≠ 0)).comp_hasFDerivAt q
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (4 : ℝ))
    rw [show (fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ -‖w.2 - y‖ ^ 2 / (4 * w.1)) =
      fun w ↦ -‖w.2 - y‖ ^ 2 * (4 * w.1)⁻¹ from funext fun w ↦ div_eq_mul_inv _ _]
    refine ((hnorm_fd.neg).mul hinv).congr_fderiv (ContinuousLinearMap.ext fun ⟨t, v⟩ ↦ ?_)
    simp [innerSL_apply_apply]; field_simp [hq.ne']; ring
  rw [show (fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel w.1 (w.2 - y)) =
      fun w ↦ (4 * π * w.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖w.2 - y‖ ^ 2 / (4 * w.1)) from
    funext fun w ↦ by rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]]
  refine (hd1.mul ((Real.hasDerivAt_exp (-‖q.2 - y‖ ^ 2 / (4 * q.1))).comp_hasFDerivAt
    q harg_fd)).congr_fderiv ?_
  have hrpow_id : (4 * π * q.1) ^ (-(d : ℝ) / 2 - 1) =
      (4 * π * q.1) ^ (-(d : ℝ) / 2) * (4 * π * q.1)⁻¹ := Real.rpow_sub_one (by positivity) _
  refine ContinuousLinearMap.ext fun ⟨t, v⟩ ↦ ?_
  simp [TauCeti.laplacian_heatKernel, TauCeti.heatKernel_apply, innerSL_apply_apply, hrpow_id]
  field_simp [hq.ne', pi_ne_zero]; ring

private lemma aestronglyMeasurable_weighted_heatKernel {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {Q : EuclideanSpace ℝ (Fin d) → F} (hQ : PolyGrowth Q) (b : ℕ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun y ↦ (r ^ (-(b : ℝ)) * TauCeti.heatKernel r (x - y) * g y) • Q (x - y)) volume :=
  ((continuous_const.mul ((TauCeti.contDiff_heatKernel (k := 0) r).continuous.comp
    (continuous_const.sub continuous_id))).aestronglyMeasurable.mul hg_meas).smul
    ((hQ.contDiff 0).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

private lemma integrable_weighted_heatKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {Q : EuclideanSpace ℝ (Fin d) → F} (hQ : PolyGrowth Q) (b : ℕ)
    {r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ)
    {B_q : EuclideanSpace ℝ (Fin d) → ℝ} (hBq_int : Integrable B_q volume)
    (hBq : ∀ᵐ y, ∀ q ∈ ball (r₀, x₀) δ,
      ‖(q.1 ^ (-(b : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y) • Q (q.2 - y)‖ ≤ B_q y) :
    Integrable
      (fun y ↦ (r₀ ^ (-(b : ℝ)) * TauCeti.heatKernel r₀ (x₀ - y) * g y) • Q (x₀ - y)) volume :=
  hBq_int.mono' (aestronglyMeasurable_weighted_heatKernel hg_meas hQ b r₀ x₀)
    (by filter_upwards [hBq] with y hy; exact hy (r₀, x₀) (Metric.mem_ball_self hδ))

private noncomputable def weightedHeatKernelIntegral {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : EuclideanSpace ℝ (Fin d) → ℝ) (a : ℕ)
    (P : EuclideanSpace ℝ (Fin d) → F) (p : ℝ × EuclideanSpace ℝ (Fin d)) : F :=
  ∫ y, (p.1 ^ (-(a : ℝ)) * TauCeti.heatKernel p.1 (p.2 - y) * g y) • P (p.2 - y)

private lemma weightedHeatKernelIntegral_apply {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : EuclideanSpace ℝ (Fin d) → ℝ) (a : ℕ)
    (P : EuclideanSpace ℝ (Fin d) → F) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    weightedHeatKernelIntegral g a P p =
      ∫ y, (p.1 ^ (-(a : ℝ)) * TauCeti.heatKernel p.1 (p.2 - y) * g y) • P (p.2 - y) := rfl

private noncomputable def weightedHeatKernelDeriv {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : EuclideanSpace ℝ (Fin d) → ℝ) (a : ℕ)
    (P : EuclideanSpace ℝ (Fin d) → F) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] F :=
  ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).smulRight
    (weightedHeatKernelIntegral g (a + 1) (fun z ↦ (-(a : ℝ)) • P z) p +
      weightedHeatKernelIntegral g (a + 2) (fun z ↦ ((1 / 4 : ℝ) * ‖z‖ ^ 2) • P z) p +
      weightedHeatKernelIntegral g (a + 1) (fun z ↦ (-((d : ℝ) / 2)) • P z) p)) +
  (weightedHeatKernelIntegral g a (fderiv ℝ P) p +
    weightedHeatKernelIntegral g (a + 1)
      (fun z ↦ (innerSL ℝ z).smulRight ((-(1 / 2 : ℝ)) • P z)) p).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))

private lemma hasFDerivAt_weightedHeatKernelIntegral {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    (a : ℕ) {P : EuclideanSpace ℝ (Fin d) → F} (hP : PolyGrowth P)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (weightedHeatKernelIntegral g a P)
      (weightedHeatKernelDeriv g a P (r₀, x₀)) (r₀, x₀) := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let sndL := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let P_t1 : EuclideanSpace ℝ (Fin d) → F := fun z ↦ (-(a : ℝ)) • P z
  let P_t2 : EuclideanSpace ℝ (Fin d) → F := fun z ↦ ((1 / 4 : ℝ) * ‖z‖ ^ 2) • P z
  let P_t3 : EuclideanSpace ℝ (Fin d) → F := fun z ↦ (-((d : ℝ) / 2)) • P z
  let P_x1 : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] F) := fderiv ℝ P
  let P_x2 : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] F) :=
    fun z ↦ (innerSL ℝ z).smulRight ((-(1 / 2 : ℝ)) • P z)
  have hPt1 : PolyGrowth P_t1 := polyGrowth_smul (polyGrowth_const _) hP
  have hPt2 : PolyGrowth P_t2 := polyGrowth_smul
    (polyGrowth_bilin (ContinuousLinearMap.mul ℝ ℝ) (polyGrowth_const _) polyGrowth_norm_sq) hP
  have hPt3 : PolyGrowth P_t3 := polyGrowth_smul (polyGrowth_const _) hP
  have hPx1 : PolyGrowth P_x1 := polyGrowth_fderiv hP
  have hPx2 : PolyGrowth P_x2 :=
    polyGrowth_bilin (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) F)
      (polyGrowth_clm (innerSL ℝ)) (polyGrowth_smul (polyGrowth_const _) hP)
  set δ : ℝ := min (r₀ / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr₀) zero_lt_one
  obtain ⟨Bt1, hBt1_int, hBt1⟩ := exists_dom_weighted_heatKernel hM hPt1 (a + 1) hr₀ x₀
  obtain ⟨Bt2, hBt2_int, hBt2⟩ := exists_dom_weighted_heatKernel hM hPt2 (a + 2) hr₀ x₀
  obtain ⟨Bt3, hBt3_int, hBt3⟩ := exists_dom_weighted_heatKernel hM hPt3 (a + 1) hr₀ x₀
  obtain ⟨B0, hB0_int, hB0⟩ := exists_dom_weighted_heatKernel hM hP a hr₀ x₀
  obtain ⟨Bx1, hBx1_int, hBx1⟩ := exists_dom_weighted_heatKernel hM hPx1 a hr₀ x₀
  obtain ⟨Bx2, hBx2_int, hBx2⟩ := exists_dom_weighted_heatKernel hM hPx2 (a + 1) hr₀ x₀
  let smulR := ContinuousLinearMap.smulRightL ℝ (ℝ × EuclideanSpace ℝ (Fin d)) F fstL
  let compS := (ContinuousLinearMap.compL ℝ (ℝ × EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) F).flip sndL
  set C_op : ℝ := max ‖smulR‖ ‖compS‖
  set B_tot : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    C_op * (Bt1 y + Bt2 y + Bt3 y + Bx1 y + Bx2 y)
  have hB_tot_int : Integrable B_tot volume :=
    ((((hBt1_int.add hBt2_int).add hBt3_int).add hBx1_int).add hBx2_int).const_mul C_op
  let F' : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] F) := fun q y ↦
    smulR ((q.1 ^ (-((a + 1 : ℕ) : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y) • P_t1 (q.2 - y) +
      (q.1 ^ (-((a + 2 : ℕ) : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y) • P_t2 (q.2 - y) +
      (q.1 ^ (-((a + 1 : ℕ) : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y) • P_t3 (q.2 - y)) +
    compS ((q.1 ^ (-(a : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y) • P_x1 (q.2 - y) +
      (q.1 ^ (-((a + 1 : ℕ) : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y) • P_x2 (q.2 - y))
  have hF'_meas : AEStronglyMeasurable (F' (r₀, x₀)) volume :=
    (smulR.continuous.comp_aestronglyMeasurable
      (((aestronglyMeasurable_weighted_heatKernel hg_meas hPt1 (a + 1) r₀ x₀).add
        (aestronglyMeasurable_weighted_heatKernel hg_meas hPt2 (a + 2) r₀ x₀)).add
        (aestronglyMeasurable_weighted_heatKernel hg_meas hPt3 (a + 1) r₀ x₀))).add
      (compS.continuous.comp_aestronglyMeasurable
        ((aestronglyMeasurable_weighted_heatKernel hg_meas hPx1 a r₀ x₀).add
          (aestronglyMeasurable_weighted_heatKernel hg_meas hPx2 (a + 1) r₀ x₀)))
  have hF'_bound : ∀ᵐ y, ∀ q ∈ ball (r₀, x₀) δ, ‖F' q y‖ ≤ B_tot y := by
    filter_upwards [hBt1, hBt2, hBt3, hBx1, hBx2] with y ht1 ht2 ht3 hx1 hx2 q hq
    dsimp only [F', B_tot]
    have hbt : ‖_ + _ + _‖ ≤ Bt1 y + Bt2 y + Bt3 y :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (ht1 q hq) (ht2 q hq))) (ht3 q hq))
    have hbx : ‖_ + _‖ ≤ Bx1 y + Bx2 y :=
      (norm_add_le _ _).trans (add_le_add (hx1 q hq) (hx2 q hq))
    refine (norm_add_le _ _).trans ?_
    calc ‖smulR _‖ + ‖compS _‖ ≤ ‖smulR‖ * ‖_ + _ + _‖ + ‖compS‖ * ‖_ + _‖ :=
          add_le_add (smulR.le_opNorm _) (compS.le_opNorm _)
      _ ≤ C_op * (Bt1 y + Bt2 y + Bt3 y) + C_op * (Bx1 y + Bx2 y) := by
          have := le_max_left ‖smulR‖ ‖compS‖; have := le_max_right ‖smulR‖ ‖compS‖
          have := (norm_nonneg _).trans hbt; have := (norm_nonneg _).trans hbx
          nlinarith [norm_nonneg smulR, norm_nonneg compS]
      _ = C_op * (Bt1 y + Bt2 y + Bt3 y + Bx1 y + Bx2 y) := by ring
  have hF'_diff : ∀ᵐ y, ∀ q ∈ ball (r₀, x₀) δ, HasFDerivAt
      (fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (w.1 ^ (-(a : ℝ)) * TauCeti.heatKernel w.1 (w.2 - y) * g y) • P (w.2 - y))
      (F' q y) q := by
    refine ae_of_all _ fun y q hq ↦ ?_
    have hq_pos : 0 < q.1 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, Real.dist_eq, abs_lt] at hq
      linarith [hq.1.1]
    have hr_pow : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ w.1 ^ (-(a : ℝ)))
        ((-(a : ℝ) * q.1 ^ (-(a : ℝ) - 1)) • fstL) q :=
      ((Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne') (p := -(a : ℝ))).comp_hasFDerivAt
        q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).congr_fderiv (by ext <;> simp [fstL, mul_comm])
    have hP_fd : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ P (w.2 - y))
        ((fderiv ℝ P (q.2 - y)).comp sndL) q :=
      (((hP.contDiff 1).differentiable one_ne_zero (q.2 - y)).hasFDerivAt.comp q
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const y)).congr_fderiv (by ext <;> simp [sndL])
    refine (((hr_pow.mul (hasFDerivAt_heatKernel_uncurry hq_pos y)).mul_const (g y)).smul
      hP_fd).congr_fderiv ?_
    have hr_a1 : q.1 ^ (-((a + 1 : ℕ) : ℝ)) = q.1 ^ (-(a : ℝ) - 1) := by congr 1; push_cast; ring
    have hr_a2 : q.1 ^ (-((a + 2 : ℕ) : ℝ)) = q.1 ^ (-(a : ℝ)) * (q.1 ^ 2)⁻¹ := by
      have : -((a + 2 : ℕ) : ℝ) = -(a : ℝ) - 2 := by push_cast; ring
      rw [this, Real.rpow_sub hq_pos, Real.rpow_two, div_eq_mul_inv]
    have hr_sub : -(a : ℝ) - 1 = -1 - (a : ℝ) := by ring
    dsimp only [F', smulR, compS, fstL, sndL, P_t1, P_t2, P_t3, P_x1, P_x2]
    refine ContinuousLinearMap.ext fun ⟨t, v⟩ ↦ ?_
    simp only [add_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply,
      Pi.mul_apply, smul_apply, smul_eq_mul, add_smul, smul_add, smul_smul,
      TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin, hr_a1, hr_a2, hr_sub]
    have hr_rel : q.1 ^ (-1 - (a : ℝ)) = q.1⁻¹ * q.1 ^ (-(a : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_neg_one]
    have hscal :
        g y * (q.1 ^ (-(a : ℝ)) * ((‖q.2 - y‖ ^ 2 / (4 * q.1 ^ 2) - (d : ℝ) / (2 * q.1)) *
          TauCeti.heatKernel q.1 (q.2 - y))) * t +
        g y * (q.1 ^ (-(a : ℝ)) * (-(1 / (2 * q.1)) * TauCeti.heatKernel q.1 (q.2 - y))) *
          ((innerSL ℝ) (q.2 - y)) v +
        g y * (TauCeti.heatKernel q.1 (q.2 - y) * (-(a : ℝ) * q.1 ^ (-1 - (a : ℝ)))) * t =
        t * (q.1 ^ (-1 - (a : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y * -(a : ℝ)) +
        t * (q.1 ^ (-(a : ℝ)) * (q.1 ^ 2)⁻¹ * TauCeti.heatKernel q.1 (q.2 - y) * g y *
          (1 / 4 * ‖q.2 - y‖ ^ 2)) +
        t * (q.1 ^ (-1 - (a : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y * -((d : ℝ) / 2)) +
        q.1 ^ (-1 - (a : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y *
          (((innerSL ℝ) (q.2 - y)) v * -(1 / 2)) := by
      rw [hr_rel]; field_simp [hq_pos.ne']; ring
    calc _ = (q.1 ^ (-(a : ℝ)) * TauCeti.heatKernel q.1 (q.2 - y) * g y) •
              ((fderiv ℝ P (q.2 - y)) v) +
            (g y * (q.1 ^ (-(a : ℝ)) * ((‖q.2 - y‖ ^ 2 / (4 * q.1 ^ 2) - (d : ℝ) / (2 * q.1)) *
              TauCeti.heatKernel q.1 (q.2 - y))) * t +
            g y * (q.1 ^ (-(a : ℝ)) * (-(1 / (2 * q.1)) * TauCeti.heatKernel q.1 (q.2 - y))) *
              ((innerSL ℝ) (q.2 - y)) v +
            g y * (TauCeti.heatKernel q.1 (q.2 - y) * (-(a : ℝ) * q.1 ^ (-1 - (a : ℝ)))) * t) •
              P (q.2 - y) := by module
      _ = _ := by rw [hscal]; module
  have hint_res := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (ball_mem_nhds (r₀, x₀) hδ)
    (Filter.Eventually.of_forall fun q ↦
      aestronglyMeasurable_weighted_heatKernel hg_meas hP a q.1 q.2)
    (integrable_weighted_heatKernel hg_meas hP a hδ hB0_int hB0)
    hF'_meas hF'_bound hB_tot_int hF'_diff
  have hInt_F' : ∫ y, F' (r₀, x₀) y = weightedHeatKernelDeriv g a P (r₀, x₀) := by
    have ht1_i := integrable_weighted_heatKernel hg_meas hPt1 (a + 1) hδ hBt1_int hBt1
    have ht2_i := integrable_weighted_heatKernel hg_meas hPt2 (a + 2) hδ hBt2_int hBt2
    have ht3_i := integrable_weighted_heatKernel hg_meas hPt3 (a + 1) hδ hBt3_int hBt3
    have hx1_i := integrable_weighted_heatKernel hg_meas hPx1 a hδ hBx1_int hBx1
    have hx2_i := integrable_weighted_heatKernel hg_meas hPx2 (a + 1) hδ hBx2_int hBx2
    let φt1 := fun y ↦
      (r₀ ^ (-((a + 1 : ℕ) : ℝ)) * TauCeti.heatKernel r₀ (x₀ - y) * g y) • P_t1 (x₀ - y)
    let φt2 := fun y ↦
      (r₀ ^ (-((a + 2 : ℕ) : ℝ)) * TauCeti.heatKernel r₀ (x₀ - y) * g y) • P_t2 (x₀ - y)
    let φt3 := fun y ↦
      (r₀ ^ (-((a + 1 : ℕ) : ℝ)) * TauCeti.heatKernel r₀ (x₀ - y) * g y) • P_t3 (x₀ - y)
    let φx1 := fun y ↦ (r₀ ^ (-(a : ℝ)) * TauCeti.heatKernel r₀ (x₀ - y) * g y) • P_x1 (x₀ - y)
    let φx2 := fun y ↦
      (r₀ ^ (-((a + 1 : ℕ) : ℝ)) * TauCeti.heatKernel r₀ (x₀ - y) * g y) • P_x2 (x₀ - y)
    dsimp only [F', weightedHeatKernelDeriv, weightedHeatKernelIntegral]
    rw [integral_add (f := fun y ↦ smulR (φt1 y + φt2 y + φt3 y))
        (g := fun y ↦ compS (φx1 y + φx2 y))
        (smulR.integrable_comp ((ht1_i.add ht2_i).add ht3_i))
        (compS.integrable_comp (hx1_i.add hx2_i)),
      smulR.integral_comp_comm (φ := fun y ↦ φt1 y + φt2 y + φt3 y) ((ht1_i.add ht2_i).add ht3_i),
      compS.integral_comp_comm (φ := fun y ↦ φx1 y + φx2 y) (hx1_i.add hx2_i),
      integral_add (f := fun y ↦ φt1 y + φt2 y) (g := φt3) (ht1_i.add ht2_i) ht3_i,
      integral_add ht1_i ht2_i, integral_add hx1_i hx2_i]
    rfl
  rwa [hInt_F'] at hint_res

private lemma contDiffOn_weightedHeatKernelIntegral {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ᵐ y, ‖g y‖ ≤ M) :
    ∀ (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (a : ℕ) (P : EuclideanSpace ℝ (Fin d) → F), PolyGrowth P →
      ContDiffOn ℝ (n : WithTop ℕ∞) (weightedHeatKernelIntegral g a P) (Ioi 0 ×ˢ univ) := by
  intro n; induction n with
  | zero =>
    intro F _ _ _ a P hP
    rw [Nat.cast_zero, contDiffOn_zero]
    rintro ⟨r₀, x₀⟩ ⟨hr₀, _⟩
    have hr₀' : 0 < r₀ := Set.mem_Ioi.1 hr₀
    obtain ⟨B, hB_int, hB⟩ := exists_dom_weighted_heatKernel hM hP a hr₀' x₀
    let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → F :=
      fun p y ↦ (p.1 ^ (-(a : ℝ)) * TauCeti.heatKernel p.1 (p.2 - y) * g y) • P (p.2 - y)
    have hcont_pt : ∀ᵐ y, ContinuousAt (fun p ↦ Φ p y) (r₀, x₀) := ae_of_all _ fun y ↦ by
      have hr_c : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 ^ (-(a : ℝ)))
          (r₀, x₀) := ContinuousAt.comp (g := fun r : ℝ ↦ r ^ (-(a : ℝ)))
        (Real.continuousAt_rpow_const r₀ (-(a : ℝ)) (Or.inl hr₀'.ne'))
        (continuous_fst.continuousAt (x := (r₀, x₀)))
      have hP_c : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ P (p.2 - y)) (r₀, x₀) :=
        ((hP.contDiff 0).continuous.comp (continuous_snd.sub continuous_const)).continuousAt
      have hK_c : ContinuousAt
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel p.1 (p.2 - y)) (r₀, x₀) := by
        rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel p.1 (p.2 - y)) =
            fun p ↦ (4 * π * p.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖p.2 - y‖ ^ 2 / (4 * p.1)) from
          funext fun p ↦ by rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]]
        have h4pi : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ 4 * π * p.1) (r₀, x₀) :=
          ContinuousAt.comp (g := fun r : ℝ ↦ 4 * π * r)
            ((continuous_const.mul continuous_id).continuousAt (x := r₀))
            (continuous_fst.continuousAt (x := (r₀, x₀)))
        refine (ContinuousAt.comp (g := fun r : ℝ ↦ r ^ (-(d : ℝ) / 2))
          (f := fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ 4 * π * p.1)
          (Real.continuousAt_rpow_const (4 * π * r₀) _ (Or.inl (by positivity))) h4pi).mul
          (Real.continuous_exp.continuousAt.comp
            (((continuous_snd.sub continuous_const).norm.pow 2).neg.continuousAt.div
              ((continuous_const.mul continuous_fst).continuousAt (x := (r₀, x₀))) (by positivity)))
      exact ((hr_c.mul hK_c).mul continuousAt_const).smul hP_c
    have hmeas_nhds : ∀ᶠ p in 𝓝 (r₀, x₀), AEStronglyMeasurable (Φ p) volume :=
      Filter.Eventually.of_forall fun p ↦
        aestronglyMeasurable_weighted_heatKernel hg_meas hP a p.1 p.2
    have hdom_nhds : ∀ᶠ p in 𝓝 (r₀, x₀), ∀ᵐ y, ‖Φ p y‖ ≤ B y := by
      filter_upwards [ball_mem_nhds (r₀, x₀) (lt_min (half_pos hr₀') zero_lt_one)] with p hp
      filter_upwards [hB] with y hy; exact hy p hp
    exact (continuousAt_of_dominated hmeas_nhds hdom_nhds hB_int hcont_pt).continuousWithinAt
  | succ n ih =>
    intro F _ _ _ a P hP
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ)]
    have hdiff : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
        HasFDerivAt (weightedHeatKernelIntegral g a P) (weightedHeatKernelDeriv g a P p) p :=
      fun p hp ↦ hasFDerivAt_weightedHeatKernelIntegral hg_meas hM a hP (Set.mem_Ioi.1 hp.1) p.2
    let smulR := ContinuousLinearMap.smulRightL ℝ (ℝ × EuclideanSpace ℝ (Fin d)) F
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    let compS := (ContinuousLinearMap.compL ℝ (ℝ × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) F).flip
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    have hD_cd : ContDiffOn ℝ (n : WithTop ℕ∞) (weightedHeatKernelDeriv g a P) (Ioi 0 ×ˢ univ) := by
      unfold weightedHeatKernelDeriv
      exact (smulR.contDiff.comp_contDiffOn (((ih (a + 1) _ (polyGrowth_smul (polyGrowth_const _)
          hP)).add (ih (a + 2) _ (polyGrowth_smul (polyGrowth_bilin (ContinuousLinearMap.mul ℝ ℝ)
          (polyGrowth_const _) polyGrowth_norm_sq) hP))).add
        (ih (a + 1) _ (polyGrowth_smul (polyGrowth_const _) hP)))).add
        (compS.contDiff.comp_contDiffOn ((ih a _ (polyGrowth_fderiv hP)).add
          (ih (a + 1) _ (polyGrowth_bilin
            (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) F)
            (polyGrowth_clm (innerSL ℝ)) (polyGrowth_smul (polyGrowth_const _) hP)))))
    exact ⟨fun p hp ↦ (hdiff p hp).differentiableAt.differentiableWithinAt,
      fun htop ↦ absurd htop (WithTop.coe_ne_top), hD_cd.congr fun p hp ↦ (hdiff p hp).fderiv⟩

/-- **Joint space-time smoothness of `h_λ` (`Theorem \ref{main_value}`, `\eqref{h_lambda_heat}`).**
`h_λ` belongs to `C^∞((-∞, T) × ℝ^d)`. -/
theorem hLambda_contDiffOn_Iio {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (hLambda f T β lam))
      (Iio T ×ˢ univ) := by
  rw [contDiffOn_infty]; intro n
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (β * (T - p.1), p.2)
  have hφ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
    (contDiff_const.mul (contDiff_const.sub contDiff_fst)).prodMk contDiff_snd
  refine ((contDiffOn_weightedHeatKernelIntegral (aestronglyMeasurable_gibbsDensity hf T β lam)
      (ae_norm_gibbsDensity_le hf hT hβ hlam) n 0 (fun _ ↦ (1 : ℝ)) (polyGrowth_const 1)).comp
    (s := Iio T ×ˢ univ) (hφ_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    (fun p hp ↦ ⟨Set.mem_Ioi.2 (mul_pos hβ (sub_pos.2 (Set.mem_Iio.1 hp.1))),
      Set.mem_univ _⟩)).congr fun p _ ↦ ?_
  simp only [Function.comp_apply, Function.uncurry, hLambda_eq_integral, diffHeatKernel_def,
    weightedHeatKernelIntegral, φ, Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul,
    smul_eq_mul, mul_one]

/-- **Joint space-time smoothness of `V_λ` (`Theorem \ref{main_value}`).**
`V_λ` belongs to `C^∞((-∞, T) × ℝ^d)` (in particular `C^{1,2}([0, T) × ℝ^d)`). -/
theorem valueFunClosed_contDiffOn_Iio {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (valueFunClosed f T β lam))
      (Iio T ×ˢ univ) := by
  have hh_cd := hLambda_contDiffOn_Iio hf hT hβ hlam
  refine (((contDiffOn_const (c := lam / T)).mul ((contDiffOn_const (c := -2 * β)).mul
    (hh_cd.log fun p hp ↦ (hLambda_pos hf hT hβ hlam (Set.mem_Iio.1 hp.1) p.2).ne'))).sub
      (contDiffOn_const (c := (2 * lam * β / T) * Real.log (partitionFunc f T β lam)))).congr
    fun p hp ↦ ?_
  dsimp only [Function.uncurry]
  rw [valueFunClosed_eq_of_lt f (Set.mem_Iio.1 hp.1), valueFun_def, phiLambda_def]

/-- **Joint continuity of `h_λ` up to terminal time `T`.**
`hLambdaClosed` is continuous on `(-∞, T] × ℝ^d` with terminal trace `π_λ`. -/
theorem hLambdaClosed_continuousOn_Iic {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    ContinuousOn (Function.uncurry (hLambdaClosed f T β lam)) (Iic T ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  dsimp only at ht₀
  rcases (Set.mem_Iic.1 ht₀).eq_or_lt with ht_eq | hlt
  · rw [ht_eq, ContinuousWithinAt,
      show (Iic T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) =
        (Iio T ×ˢ univ) ∪ ({T} ×ˢ univ) by ext ⟨t, x⟩; simp [le_iff_lt_or_eq],
      nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · have happrox := TauCeti.tendsto_heatKernel_convolution
        (aestronglyMeasurable_gibbsDensity hf T β lam) (ae_norm_gibbsDensity_le hf hT hβ hlam)
        (x₀ := x₀) (continuous_gibbsDensity hf T β lam).continuousAt
      have hmap : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (β * (T - p.1), p.2))
          (𝓝[Iio T ×ˢ univ] (T, x₀)) (𝓝[>] 0 ×ˢ 𝓝 x₀) := by
        rw [tendsto_prod_iff']
        refine ⟨?_, continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
        rw [tendsto_nhdsWithin_iff]
        have h1 : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ β * (T - p.1))
            (𝓝[Iio T ×ˢ univ] (T, x₀)) (𝓝 0) := by
          have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ β * (T - p.1)) :=
            continuous_const.mul (continuous_const.sub continuous_fst)
          simpa only [sub_self, mul_zero] using
            (hc.continuousAt (x := (T, x₀))).tendsto.mono_left nhdsWithin_le_nhds
        refine ⟨h1, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact Set.mem_Ioi.2 (mul_pos hβ (sub_pos.2 (Set.mem_Iio.1 hp.1)))
      rw [Function.uncurry_apply_pair, hLambdaClosed_T]
      refine (happrox.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      dsimp only [Function.comp_apply, Function.uncurry]
      rw [hLambdaClosed_eq_of_lt f (Set.mem_Iio.1 hp.1), hLambda_def,
        show diffHeatKernel (d := d) β (T - p.1) = TauCeti.heatKernel (β * (T - p.1)) from
          funext fun z ↦ diffHeatKernel_def β (T - p.1) z]
    · rw [Function.uncurry_apply_pair, hLambdaClosed_T]
      refine (((continuous_gibbsDensity hf T β lam).comp
        continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      simp only [Function.comp_apply, Function.uncurry, Set.mem_singleton_iff.1 hp.1,
        hLambdaClosed_T]
  · have hopen : IsOpen (Iio T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      isOpen_Iio.prod isOpen_univ
    refine ((hLambda_contDiffOn_Iio hf hT hβ hlam).continuousOn.continuousAt
      (hopen.mem_nhds ⟨Set.mem_Iio.2 hlt, Set.mem_univ x₀⟩)).congr_of_eventuallyEq ?_
      |>.continuousWithinAt
    filter_upwards [hopen.mem_nhds ⟨Set.mem_Iio.2 hlt, Set.mem_univ x₀⟩] with p hp
    dsimp only [Function.uncurry]; rw [hLambdaClosed_eq_of_lt f (Set.mem_Iio.1 hp.1)]

/-- **Joint continuity up to terminal time `t = T` (`Theorem \ref{main_value}`).**
`V_λ` is continuous on `(-∞, T] × ℝ^d` (and in particular on `[0, T] × ℝ^d`). -/
theorem valueFunClosed_continuousOn_Iic {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    ContinuousOn (Function.uncurry (valueFunClosed f T β lam)) (Iic T ×ˢ univ) := by
  have hh_cont := hLambdaClosed_continuousOn_Iic hf hT hβ hlam
  have hM : partitionFunc f T β lam ≠ 0 := (partitionFunc_pos hf hT hβ hlam).ne'
  have hlog_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (lam / T) * (-2 * β *
        Real.log (Function.uncurry (hLambdaClosed f T β lam) p)) -
        (2 * lam * β / T) * Real.log (partitionFunc f T β lam)) (Iic T ×ˢ univ) := by
    refine ((continuousOn_const.mul (continuousOn_const.mul (hh_cont.log fun p hp ↦ ?_))).sub
      continuousOn_const)
    rcases (Set.mem_Iic.1 hp.1).eq_or_lt with ht_eq | hlt
    · dsimp only [Function.uncurry]; rw [ht_eq, hLambdaClosed_T]
      exact (gibbsDensity_pos hf hT hβ hlam p.2).ne'
    · dsimp only [Function.uncurry]; rw [hLambdaClosed_eq_of_lt f hlt]
      exact (hLambda_pos hf hT hβ hlam hlt p.2).ne'
  refine hlog_cont.congr fun p hp ↦ ?_
  dsimp only [Function.uncurry]
  rcases (Set.mem_Iic.1 hp.1).eq_or_lt with ht_eq | hlt
  · rw [ht_eq, hLambdaClosed_T, valueFunClosed_T, gibbsDensity_def,
      Real.log_div (Real.exp_pos _).ne' hM, Real.log_exp, invTemp_def]
    field_simp [hT.ne', hβ.ne', hlam.ne']; ring
  · rw [hLambdaClosed_eq_of_lt f hlt, valueFunClosed_eq_of_lt f hlt, valueFun_def, phiLambda_def]

/-- **Terminal condition (`Theorem \ref{main_value}`).** `V_λ(T, x) = f(x)`. -/
theorem valueFunClosed_terminal (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : valueFunClosed f T β lam T x = f x :=
  valueFunClosed_T f T β lam x

end HeatAndHJB

/-! ### 3. Optimal Feedback Selector, Control Hamiltonian, and Dynamic Programming Verification -/

section HamiltonianAndVerification

variable {d : ℕ}

private lemma gradient_sub_const (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gradient (fun y ↦ g y - c) x = gradient g x := by
  simp only [gradient, fderiv_sub_const]

/-- **Optimal feedback representations (`\eqref{optimal_feedback_formula}`).**
`u_λ^*(t, x) = -(T / λ) ∇V_λ(t, x) = -∇Φ_λ(t, x) = 2β ∇ log h_λ(t, x)`. -/
theorem optimalDrift_eq_neg_smul_gradient_valueFun (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {T β lam : ℝ} (hT : T ≠ 0) (hlam : lam ≠ 0) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    optimalDrift f T β lam t x = -(T / lam) • gradient (valueFun f T β lam t) x ∧
      -(T / lam) • gradient (valueFun f T β lam t) x = -gradient (phiLambda f T β lam t) x ∧
      -gradient (phiLambda f T β lam t) x =
        (2 * β) • gradient (fun y ↦ Real.log (hLambda f T β lam t y)) x := by
  have hgrad_phi : gradient (phiLambda f T β lam t) x =
      (-2 * β) • gradient (fun y ↦ Real.log (hLambda f T β lam t y)) x := by
    rw [show phiLambda f T β lam t = (-2 * β) • fun y ↦ Real.log (hLambda f T β lam t y) from
      funext fun y ↦ by simp [phiLambda_def], TauCeti.gradient_const_smul, conj_trivial]
  have hgrad_V : gradient (valueFun f T β lam t) x =
      (lam / T) • gradient (phiLambda f T β lam t) x := by
    rw [show valueFun f T β lam t = fun y ↦ ((lam / T) • phiLambda f T β lam t) y -
        (2 * lam * β / T) * Real.log (partitionFunc f T β lam) from
      funext fun y ↦ by simp [valueFun_def],
      gradient_sub_const, TauCeti.gradient_const_smul, conj_trivial]
  have hlink1 : -(T / lam) • gradient (valueFun f T β lam t) x =
      -gradient (phiLambda f T β lam t) x := by
    rw [hgrad_V, smul_smul, show -(T / lam) * (lam / T) = -1 by field_simp, neg_one_smul]
  have hlink2 : -gradient (phiLambda f T β lam t) x =
      (2 * β) • gradient (fun y ↦ Real.log (hLambda f T β lam t y)) x := by rw [hgrad_phi]; module
  exact ⟨by rw [hlink1, hlink2, optimalDrift_def], hlink1, hlink2⟩

/-- Control Hamiltonian `H(p, u) = ⟪u, p⟫ + (λ / (2T)) ‖u‖²` (`lines 336–339`). -/
@[expose] def controlHamiltonian (lam T : ℝ) (p u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪u, p⟫_ℝ + (lam / (2 * T)) * ‖u‖ ^ 2

/-- Definitional unfolding of `controlHamiltonian`. -/
theorem controlHamiltonian_def (lam T : ℝ) (p u : EuclideanSpace ℝ (Fin d)) :
    controlHamiltonian lam T p u = ⟪u, p⟫_ℝ + (lam / (2 * T)) * ‖u‖ ^ 2 := rfl

/-- Completion of the square for the control Hamiltonian (`lines 337–339`):
`H(p, u) = -(T / (2λ)) ‖p‖² + (λ / (2T)) ‖u - (-(T / λ) • p)‖²`. -/
theorem controlHamiltonian_eq_sq_sub {lam T : ℝ} (hT : T ≠ 0) (hlam : lam ≠ 0)
    (p u : EuclideanSpace ℝ (Fin d)) :
    controlHamiltonian lam T p u =
      -(T / (2 * lam)) * ‖p‖ ^ 2 + (lam / (2 * T)) * ‖u - (-(T / lam) • p)‖ ^ 2 := by
  rw [controlHamiltonian_def, show u - (-(T / lam) • p) = u + (T / lam) • p by module,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hT, hlam]; ring

/-- Pointwise lower bound `-(T / (2λ)) ‖p‖² ≤ H(p, u)` for `T > 0` and `λ > 0`. -/
theorem controlHamiltonian_ge {lam T : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (p u : EuclideanSpace ℝ (Fin d)) :
    -(T / (2 * lam)) * ‖p‖ ^ 2 ≤ controlHamiltonian lam T p u := by
  rw [controlHamiltonian_eq_sq_sub hT.ne' hlam.ne']
  linarith [show 0 ≤ (lam / (2 * T)) * ‖u - (-(T / lam) • p)‖ ^ 2 by positivity]

/-- Unique minimizer characterization `H(p, u) = -(T / (2λ)) ‖p‖² ↔ u = -(T / λ) • p`. -/
theorem controlHamiltonian_eq_iff {lam T : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (p u : EuclideanSpace ℝ (Fin d)) :
    controlHamiltonian lam T p u = -(T / (2 * lam)) * ‖p‖ ^ 2 ↔ u = -(T / lam) • p := by
  rw [controlHamiltonian_eq_sq_sub hT.ne' hlam.ne']
  simp [hT.ne', hlam.ne', eq_neg_iff_add_eq_zero]

/-- Finite-horizon stochastic control objective `\eqref{def_Jtx}`:
`J^λ_{t,x}(u) = E [ f(X_T) + (λ / (2T)) ∫_t^T ‖u_s‖² ds ]`. -/
@[expose] def finiteHorizonCost {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (T lam t : ℝ)
    (X u : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : ℝ :=
  ∫ ω, (f (X T ω) + (lam / (2 * T)) * ∫ s in t..T, ‖u s ω‖ ^ 2) ∂P

/-- Definitional unfolding of `finiteHorizonCost`. -/
theorem finiteHorizonCost_def {Ω : Type*} [MeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (T lam t : ℝ)
    (X u : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    finiteHorizonCost f T lam t X u P =
      ∫ ω, (f (X T ω) + (lam / (2 * T)) * ∫ s in t..T, ‖u s ω‖ ^ 2) ∂P := rfl

end HamiltonianAndVerification

/-! ### 4. Monotonicity in `λ` and Free-Diffusion Limit (`Remark \ref{monotonicity_lambda}`) -/

section MonotonicityInLambda

variable {d : ℕ}

private def heatProbMeasure (β r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (diffHeatKernel β r (x - y))

private lemma measurable_ofReal_diffHeatKernel (β r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (diffHeatKernel β r (x - y)) :=
  (((contDiff_diffHeatKernel (d := d) (k := 0) β r).continuous.comp
    (continuous_const.sub continuous_id)).measurable).ennreal_ofReal

private lemma isProbabilityMeasure_heatProbMeasure {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (heatProbMeasure β r x) where
  measure_univ := by
    rw [heatProbMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_diffHeatKernel hβ hr).comp_sub_left x)
        (ae_of_all _ fun y ↦ (diffHeatKernel_pos hβ hr _).le),
      integral_sub_left_eq_self (diffHeatKernel β r) volume x, integral_diffHeatKernel hβ hr,
      ENNReal.ofReal_one]

private lemma integrable_heatProbMeasure_iff {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable g (heatProbMeasure β r x) ↔
      Integrable (fun y ↦ diffHeatKernel β r (x - y) * g y) volume := by
  rw [heatProbMeasure, integrable_withDensity_iff (measurable_ofReal_diffHeatKernel β r x)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (diffHeatKernel_pos hβ hr _).le, mul_comm])

private lemma integral_heatProbMeasure_eq {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, g y ∂(heatProbMeasure β r x) = ∫ y, diffHeatKernel β r (x - y) * g y := by
  rw [heatProbMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_diffHeatKernel β r x) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (diffHeatKernel_pos hβ hr _).le, smul_eq_mul])

private lemma integrable_diffHeatKernel_mul_exp' {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β r c : ℝ} (hβ : 0 < β) (hr : 0 < r) (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ diffHeatKernel β r (x - y) * Real.exp (-c * f y)) := by
  refine ((hf.integrable_exp c hc).const_mul ((4 * π * (β * r)) ^ (-(d : ℝ) / 2))).mono'
    (((contDiff_diffHeatKernel (d := d) (k := 0) β r).continuous.comp
      (continuous_const.sub continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ hr _).le (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ hr (x - y)) (Real.exp_pos _).le

private lemma integral_diffHeatKernel_mul_exp_pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β r c : ℝ} (hβ : 0 < β) (hr : 0 < r) (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∫ y, diffHeatKernel β r (x - y) * Real.exp (-c * f y) := by
  rw [integral_pos_iff_support_of_nonneg
      (fun y ↦ mul_nonneg (diffHeatKernel_pos hβ hr _).le (Real.exp_pos _).le)
      (integrable_diffHeatKernel_mul_exp' hf hβ hr hc x),
    show Function.support (fun y ↦ diffHeatKernel β r (x - y) * Real.exp (-c * f y)) = Set.univ from
      Set.eq_univ_iff_forall.2 fun y ↦ (mul_pos (diffHeatKernel_pos hβ hr _) (Real.exp_pos _)).ne']
  exact (isOpen_univ.measure_ne_zero (volume : Measure _) Set.univ_nonempty).bot_lt

/-- **Monotonicity of the value function in `λ` (`Remark \ref{monotonicity_lambda}`).**
For `0 < λ₁ ≤ λ₂` and `t ≤ T`, `V_{λ₁}(t, x) ≤ V_{λ₂}(t, x)`. -/
theorem valueFunClosed_monotone_lambda {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam₁ lam₂ t : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    valueFunClosed f T β lam₁ t x ≤ valueFunClosed f T β lam₂ t x := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [valueFunClosed_T]
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  have hsub : 0 < T - t := sub_pos.2 hlt
  rw [valueFunClosed_eq_of_lt f hlt, valueFunClosed_eq_of_lt f hlt,
    valueFun_eq_neg_log_integral hf hT hβ hlam₁ hlt x,
    valueFun_eq_neg_log_integral hf hT hβ hlam₂ hlt x]
  let μ := heatProbMeasure (d := d) β (T - t) x
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_heatProbMeasure hβ hsub x
  set p : ℝ := lam₂ / lam₁
  have hp : 1 ≤ p := (one_le_div hlam₁).2 hlam
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-invTemp T β lam₂ * f y)
  have hgp_eq : ∀ y, (g y) ^ p = Real.exp (-invTemp T β lam₁ * f y) := fun y ↦ by
    dsimp only [g, p]; rw [← Real.exp_mul, invTemp_def, invTemp_def]
    congr 1; field_simp [hT.ne', hβ.ne', hlam₁.ne', hlam₂.ne']
  have hjensen := (convexOn_rpow hp).map_integral_le
    (continuous_id.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)).continuousOn
    isClosed_Ici (ae_of_all _ fun y ↦ Set.mem_Ici.2 (Real.exp_pos _).le)
    ((integrable_heatProbMeasure_iff hβ hsub x g).2
      (integrable_diffHeatKernel_mul_exp' hf hβ hsub (invTemp_pos hT hβ hlam₂) x))
    (by rw [show ((fun r : ℝ ↦ r ^ p) ∘ g) = fun y ↦ Real.exp (-invTemp T β lam₁ * f y) from
          funext hgp_eq]
        exact (integrable_heatProbMeasure_iff hβ hsub x _).2
          (integrable_diffHeatKernel_mul_exp' hf hβ hsub (invTemp_pos hT hβ hlam₁) x))
  simp_rw [show ∀ y, Real.exp (-invTemp T β lam₂ * f y) ^ p =
    Real.exp (-invTemp T β lam₁ * f y) from hgp_eq] at hjensen
  rw [integral_heatProbMeasure_eq hβ hsub x g,
    integral_heatProbMeasure_eq hβ hsub x (fun y ↦ Real.exp (-invTemp T β lam₁ * f y))] at hjensen
  set I₂ : ℝ := ∫ y, diffHeatKernel β (T - t) (x - y) * Real.exp (-invTemp T β lam₂ * f y)
  have hI₂_pos : 0 < I₂ :=
    integral_diffHeatKernel_mul_exp_pos hf hβ hsub (invTemp_pos hT hβ hlam₂) x
  have hlog_le : p * Real.log I₂ ≤
      Real.log (∫ y, diffHeatKernel β (T - t) (x - y) * Real.exp (-invTemp T β lam₁ * f y)) := by
    rw [← Real.log_rpow hI₂_pos]; exact Real.log_le_log (Real.rpow_pos_of_pos hI₂_pos _) hjensen
  have hmul_le :=
    mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.2 (by positivity) : -(2 * lam₁ * β / T) ≤ 0)
  rwa [show -(2 * lam₁ * β / T) * (p * Real.log I₂) = -(2 * lam₂ * β / T) * Real.log I₂ by
    dsimp only [p]; field_simp [hT.ne', hβ.ne', hlam₁.ne', hlam₂.ne']] at hmul_le

/-- **Free-diffusion limit as `λ → +∞` (`Remark \ref{monotonicity_lambda}`).**
For `t < T` and `G_{T-t}(x - ·) f ∈ L¹(ℝ^d)`,
`lim_{λ → +∞} V_λ(t, x) = ∫ G_{T-t}(x - y) f(y) dy`. -/
theorem valueFun_tendsto_free_diffusion {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β t : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d))
    (hf_int : Integrable (fun y ↦ diffHeatKernel β (T - t) (x - y) * f y)) :
    Tendsto (fun lam ↦ valueFun f T β lam t x) atTop
      (𝓝 (∫ y, diffHeatKernel β (T - t) (x - y) * f y)) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  let μ := heatProbMeasure (d := d) β (T - t) x
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_heatProbMeasure hβ hsub x
  obtain ⟨m, hm⟩ := hf.bddBelow
  have hf_μ : Integrable f μ := (integrable_heatProbMeasure_iff hβ hsub x f).2 hf_int
  let Φ : ℝ → ℝ := fun α ↦ ∫ y, Real.exp (-α * f y) ∂μ
  have hΦ_pos : ∀ {α : ℝ}, 0 < α → 0 < Φ α := fun {α} hα ↦ by
    dsimp only [Φ]; rw [integral_heatProbMeasure_eq hβ hsub x]
    exact integral_diffHeatKernel_mul_exp_pos hf hβ hsub hα x
  have hΦ_tendsto_one : Tendsto Φ (𝓝[>] 0) (𝓝 1) := by
    rw [show (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂μ by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.exp |m|)
      (Filter.Eventually.of_forall fun α ↦ (Real.continuous_exp.comp
        (continuous_const.mul hf.contDiff.continuous)).aestronglyMeasurable) ?_
      (integrable_const _) (ae_of_all _ fun y ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hfy : -|m| ≤ f y := (neg_abs_le m).trans (hm (Set.mem_range_self y))
      exact Real.exp_le_exp.2 (by nlinarith [hα.1, hα.2, abs_nonneg m])
    · have hc : Continuous (fun α : ℝ ↦ Real.exp (-α * f y)) :=
        Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
      have hlim : Tendsto (fun α : ℝ ↦ Real.exp (-α * f y)) (𝓝[>] 0) (𝓝 1) := by
        simpa only [neg_zero, zero_mul, Real.exp_zero] using
          (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact hlim
  have hslope_tendsto : Tendsto (fun α : ℝ ↦ (Φ α - 1) / α) (𝓝[>] 0) (𝓝 (∫ y, -f y ∂μ)) := by
    have heq : ∀ᶠ α in 𝓝[>] (0 : ℝ), (Φ α - 1) / α = ∫ y, (Real.exp (-α * f y) - 1) / α ∂μ := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hint_exp : Integrable (fun y ↦ Real.exp (-α * f y)) μ :=
        (integrable_heatProbMeasure_iff hβ hsub x _).2
          (integrable_diffHeatKernel_mul_exp' hf hβ hsub hα x)
      have h1 : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂μ := by simp
      dsimp only [Φ]; rw [div_eq_inv_mul, h1, ← integral_sub hint_exp (integrable_const (1 : ℝ)),
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [div_eq_inv_mul])
    rw [tendsto_congr' heq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ |f y| * Real.exp |m|) (Filter.Eventually.of_forall fun α ↦
        (((Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).sub
          continuous_const).div_const α).aestronglyMeasurable) ?_
      (hf_μ.norm.mul_const _) (ae_of_all _ fun y ↦ by
        have hd_lin : HasDerivAt (fun s : ℝ ↦ -s * f y) (-f y) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (f y))
        have hd := ((Real.hasDerivAt_exp (-(0 : ℝ) * f y)).comp 0 hd_lin).tendsto_slope_zero
        simpa [div_eq_inv_mul] using hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦
          ne_of_gt (Set.mem_Ioi.1 hx)))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    refine ae_of_all _ fun y ↦ ?_
    have hd_s : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (-r * f y))
        (Real.exp (-s * f y) * -f y) s := fun s ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -r * f y) (-f y) s := by
        simpa using ((hasDerivAt_id s).neg.mul_const (f y))
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s * f y)).comp s hlin
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hd_s s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hfy : -|m| ≤ f y := (neg_abs_le m).trans (hm (Set.mem_range_self y))
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), mul_comm]
        have hexp_le : Real.exp (-s * f y) ≤ Real.exp |m| :=
          Real.exp_le_exp.2 (by nlinarith [hs.1, hs.2, hα.2, abs_nonneg m])
        exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _))
      (convex_Icc 0 α) (Set.left_mem_Icc.2 hα.1.le) (Set.right_mem_Icc.2 hα.1.le)
    simp only [neg_zero, zero_mul, Real.exp_zero, sub_zero, Real.norm_of_nonneg hα.1.le] at hmvt
    rw [norm_div, Real.norm_of_nonneg hα.1.le]; exact (div_le_iff₀ hα.1).2 hmvt
  have hlog_div : Tendsto (fun α : ℝ ↦ -(Real.log (Φ α)) / α) (𝓝[>] 0) (𝓝 (∫ y, f y ∂μ)) := by
    have hlim_neg : Tendsto (fun α : ℝ ↦ -((Φ α - 1) / α)) (𝓝[>] 0) (𝓝 (∫ y, f y ∂μ)) := by
      simpa only [integral_neg, neg_neg] using hslope_tendsto.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_neg
      (by simpa using hlim_neg.mul (hΦ_tendsto_one.inv₀ one_ne_zero)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have h1 := Real.log_le_sub_one_of_pos (hΦ_pos hα)
      rw [show -((Φ α - 1) / α) = -(Φ α - 1) / α by ring]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hΦp : 0 < Φ α := hΦ_pos hα
      have hid : 1 - (Φ α)⁻¹ = (Φ α - 1) * (Φ α)⁻¹ := by field_simp [hΦp.ne']
      rw [show -((Φ α - 1) / α * (Φ α)⁻¹) = (-(Φ α - 1) * (Φ α)⁻¹) / α by ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.one_sub_inv_le_log_of_pos hΦp]) hα.le
  have hα_tendsto : Tendsto (fun lam : ℝ ↦ invTemp T β lam) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff, show (fun lam : ℝ ↦ invTemp T β lam) =
      fun lam ↦ (T / (2 * β)) * lam⁻¹ from funext fun lam ↦ by rw [invTemp_def]; ring]
    exact ⟨by simpa using (tendsto_const_nhds (x := T / (2 * β))).mul tendsto_inv_atTop_zero,
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
         exact Set.mem_Ioi.2 (invTemp_pos hT hβ hlam)⟩
  rw [← integral_heatProbMeasure_eq hβ hsub x f]
  refine (hlog_div.comp hα_tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [Function.comp_apply, Φ]
  rw [valueFun_eq_neg_log_integral hf hT hβ hlam ht x,
    integral_heatProbMeasure_eq hβ hsub x (fun y ↦ Real.exp (-invTemp T β lam * f y)), invTemp_def]
  field_simp [hT.ne', hβ.ne', hlam.ne']

end MonotonicityInLambda

/-! ### 5. Pontryagin Adjoint PDE Reduction (`Remark \ref{pmp_remark}`) -/

section PontryaginAdjoint

variable {d : ℕ}

/-- **Classical Fokker–Planck equation `\eqref{FP}` for `h_λ` under `u_λ^*` (`lines 247–250`).**
On `(-∞, T) × ℝ^d`, the optimal density `h_λ(s, x)` satisfies
`∂_s h_λ + div(h_λ u_λ^*) = β Δ h_λ`. -/
theorem hLambda_fokkerPlanck_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam s : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hs : s < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun τ ↦ hLambda f T β lam τ x) s +
      ∑ i : Fin d, fderiv ℝ (fun y ↦ hLambda f T β lam s y * optimalDrift f T β lam s y i) x
        (EuclideanSpace.single i 1) =
      β * Δ (hLambda f T β lam s) x := by
  have hflux : (fun y ↦ hLambda f T β lam s y • optimalDrift f T β lam s y) =
      fun y ↦ (2 * β) • gradient (hLambda f T β lam s) y := by
    ext y i
    have hh_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam s) :=
      contDiff_hLambda_space hf hT hβ hlam hs
    have hh_pos : 0 < hLambda f T β lam s y := hLambda_pos hf hT hβ hlam hs y
    have hlog : HasFDerivAt (fun z ↦ Real.log (hLambda f T β lam s z))
        ((hLambda f T β lam s y)⁻¹ • fderiv ℝ (hLambda f T β lam s) y) y :=
      (hh_cd.differentiable (by simp) y).hasFDerivAt.log hh_pos.ne'
    have hgrad_log : gradient (fun z ↦ Real.log (hLambda f T β lam s z)) y =
        (hLambda f T β lam s y)⁻¹ • gradient (hLambda f T β lam s) y := by
      simp only [gradient, hlog.fderiv, map_smul]
    simp only [optimalDrift_def, hgrad_log, smul_smul, PiLp.smul_apply, smul_eq_mul]
    field_simp [hh_pos.ne']
  have hdiv : ∑ i : Fin d,
      fderiv ℝ (fun y ↦ hLambda f T β lam s y * optimalDrift f T β lam s y i) x
        (EuclideanSpace.single i 1) = 2 * β * Δ (hLambda f T β lam s) x := by
    have hcoord (i : Fin d) :
        (fun y ↦ hLambda f T β lam s y * optimalDrift f T β lam s y i) =
          fun y ↦ (2 * β) * (fderiv ℝ (hLambda f T β lam s) y (EuclideanSpace.single i 1)) := by
      ext y
      have h1 := congrArg (fun F : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) ↦ F y i) hflux
      have h2 : (gradient (hLambda f T β lam s) y).ofLp i =
          fderiv ℝ (hLambda f T β lam s) y (EuclideanSpace.single i 1) := by
        rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)),
          EuclideanSpace.inner_single_right]
        simp [gradient]
      simpa only [PiLp.smul_apply, smul_eq_mul, h2] using h1
    have hterm (i : Fin d) :
        fderiv ℝ (fun y ↦ hLambda f T β lam s y * optimalDrift f T β lam s y i) x
          (EuclideanSpace.single i 1) =
        (2 * β) * hessianMatrix (hLambda f T β lam s) x i i := by
      rw [hcoord i]
      have hh_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam s) :=
        contDiff_hLambda_space hf hT hβ hlam hs
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (hLambda f T β lam s)) x :=
        ((hh_cd.fderiv_right (m := 1) (by simp)).differentiable (by simp) x)
      have heval := hfd_diff.hasFDerivAt.clm_apply
        (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)
      rw [(heval.const_mul (2 * β)).fderiv]
      simp [hessianMatrix_apply]
    simp_rw [hterm, ← Finset.mul_sum]
    have htr : ∑ i : Fin d, hessianMatrix (hLambda f T β lam s) x i i =
        Δ (hLambda f T β lam s) x := by
      rw [← trace_hessianMatrix_eq_laplacian]; rfl
    rw [htr]
  rw [hdiv]
  linarith [hLambda_heat_eq hf hT hβ hlam hs x]

/-- **Pontryagin adjoint PDE reduction (`Remark \ref{pmp_remark}`, lines 354–366).**
If `-∂_s p = ⟪u, ∇p⟫ + β Δp + (λ / (2T)) ‖u‖²` and `u = -(T / λ) ∇p`, then
`∂_s p = (T / (2λ)) ‖∇p‖² - β Δp`. -/
theorem pmp_adjoint_reduces_to_hjb {T β lam s : ℝ} (hT : T ≠ 0) (hlam : lam ≠ 0)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (hadj : -deriv (fun τ ↦ p τ x) s =
      ⟪u, gradient (p s) x⟫_ℝ + β * Δ (p s) x + (lam / (2 * T)) * ‖u‖ ^ 2)
    (hu : u = -(T / lam) • gradient (p s) x) :
    deriv (fun τ ↦ p τ x) s = (T / (2 * lam)) * ‖gradient (p s) x‖ ^ 2 - β * Δ (p s) x := by
  rw [hu, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at hadj
  have hT' : T ≠ 0 := hT
  have hcoef : -(T / lam) + (lam / (2 * T)) * (T / lam) ^ 2 = -(T / (2 * lam)) := by
    field_simp [hT', hlam]; ring
  have hsimpl : -(T / lam) * ‖gradient (p s) x‖ ^ 2 + β * Δ (p s) x +
      lam / (2 * T) * ((T / lam) ^ 2 * ‖gradient (p s) x‖ ^ 2) =
      -((T / (2 * lam)) * ‖gradient (p s) x‖ ^ 2 - β * Δ (p s) x) := by
    calc _ = (-(T / lam) + (lam / (2 * T)) * (T / lam) ^ 2) * ‖gradient (p s) x‖ ^ 2 +
          β * Δ (p s) x := by ring
      _ = _ := by rw [hcoef]; ring
  rw [hsimpl] at hadj; exact neg_inj.1 hadj
end PontryaginAdjoint
end Papers.arxiv_2605_24485
end
