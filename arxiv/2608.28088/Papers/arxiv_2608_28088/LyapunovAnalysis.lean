module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "A Refined Parameter Condition
   in the Lyapunov Analysis of IGAHD", arXiv:2608.28088, https://arxiv.org/abs/2608.28088.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2608_28088.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic

/-!
# Refined Discrete Lyapunov Analysis and Parameter Regimes for IGAHD

Discrete Lyapunov increment, $2 \times 2$ dissipation-matrix positivity, asymptotic coercivity,
convergence rates, parameter-region comparisons, and Lyapunov boundary phenomena in Lean with
standard axioms for the Inertial Gradient Algorithm with Hessian-Driven Damping (IGAHD) on a real
Hilbert space, following Samir Adly, *A Refined Parameter Condition in the Lyapunov Analysis of
IGAHD* (`arXiv:2608.28088`).

## Main declarations

* `igahdTau_succ`, `one_add_inertialCoeff_mul_tau_succ`, `one_sub_inv_mul_tau_succ`, `igahdOmega`,
  `igahdTau_succ_sq_sub_eq`, `igahdTau_sq_sub_eq_omega`, `igahdTau_succ_sq_sub_le_zero`:
  scaling identities and quadratic slack weights for $(\tau_k)$.
* `igahdAnchor_succ_sub`, `igahdDissipation`, `igahdEnergy_succ_sub_add_omega_le`,
  `igahdEnergy_succ_sub_le`: anchor cancellation, refined dissipation $\widetilde{B}_k$, and
  discrete Lyapunov increment bound.
* `dissipationMat`, `limitDissipationMat`, `two_mul_igahdDissipation_eq`,
  `posSemidef_dissipationMat_iff`, `eventually_finite_tau_condition_of_limit`,
  `exists_coercive_igahdDissipation`: $2 \times 2$ dissipation matrices $M_\tau$, $M_\infty$,
  determinant positivity criterion, and asymptotic gradient coercivity.
* `refined_condition_iff_limit_condition`, `isLeast_sInf_image_Icc_one`,
  `igahd_refined_convergence`, `igahd_objective_isBigO`, `igahd_gradient_sq_summable`,
  `igahd_gradient_isLittleO`, `igahd_best_iterate_isBigO`: main convergence theorem under
  $0 < \beta L\sqrt{s} < 1 + \sqrt{1 + sL(1 - sL)}$.
* `summable_omega_mul_sub_minVal`, `summable_mul_sub_minVal`, `two_le_one_add_sqrt_igahdCq`,
  `igahd_simple_condition_convergence`, `igahdTauPos`, `one_lt_igahdTauPos`,
  `posSemidef_dissipationMat_of_tauPos_le`, `igahdEnergy_succ_le_of_tauPos_le`: $\alpha > 3$
  weighted objective summability, simpler condition $\delta < 2$, and explicit index
  $\tau_{\mathrm{pos}}$.
* `original_condition_iff`, `parameter_threshold_le`, `parameter_threshold_lt`,
  `tendsto_refined_beta_bound_atZero`, `exists_small_step_refined_condition`,
  `igahd_zero_beta_objective_rate`, `igahd_zero_beta_strict_step_convergence`,
  `posSemidef_and_not_posDef_limitDissipationMat_zero_one`,
  `not_posSemidef_dissipationMat_upper_boundary`, `tendsto_limitDissipationMat_atZero`,
  `halfNormSq_refined_nonvacuous_witness`: parameter-region comparisons, $s \to 0^+$ asymptotics,
  Lyapunov boundary cases, and concrete Hilbert-space non-vacuity witnesses.

## Source correspondence

From `refined_parameter_condition_igahd.tex`:
* , –:
  `igahd_refined_convergence`, `igahd_objective_isBigO`, `igahd_gradient_sq_summable`,
  `igahd_gradient_isLittleO`, `igahd_best_iterate_isBigO`.
* : `igahdTau_succ` through `igahdEnergy_succ_sub_le`.
*  (, –,
  , , ):
  `dissipationMat` through `igahdEnergy_succ_le_of_tauPos_le`.
*  and :
  `original_condition_iff` through `det_limitDissipationMat_zero_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2608_28088

/-! ### Scaling identities, anchor cancellation, and Lyapunov increment -/

section LyapunovIncrement

/-- Shifted scaling weight identity $\tau_{k+1} = k / (\alpha - 1)$. -/
@[simp, grind =]
theorem igahdTau_succ (α : ℝ) (k : ℕ) : igahdTau α (k + 1) = (k : ℝ) / (α - 1) := by
  rw [igahdTau_def]; push_cast; ring

/-- Inertial coupling identity $1 + a_k \tau_{k+1} = \tau_k$ for $\alpha \ne 1$ and $k \ge 1$. -/
theorem one_add_inertialCoeff_mul_tau_succ {α : ℝ} (hα : α ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    1 + igahdInertialCoeff α k * igahdTau α (k + 1) = igahdTau α k := by
  have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  rw [igahdInertialCoeff_def, igahdTau_succ, igahdTau_def]; field_simp [hα', hk']; ring

/-- Damping cancellation identity $(1 - 1 / k)\tau_{k+1} = \tau_k$ for $k \ge 1$. -/
theorem one_sub_inv_mul_tau_succ (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (1 - 1 / (k : ℝ)) * igahdTau α (k + 1) = igahdTau α k := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  rw [igahdTau_succ, igahdTau_def, mul_div_assoc', sub_mul, one_mul, div_mul_cancel₀ 1 hk']

/-- Retained quadratic slack weight $\omega_k := (k(\alpha - 3) + 1) / (\alpha - 1)^2$. -/
noncomputable def igahdOmega (α : ℝ) (k : ℕ) : ℝ := ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2

/-- Defining equation for `igahdOmega`. -/
theorem igahdOmega_def (α : ℝ) (k : ℕ) :
    igahdOmega α k = ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 := rfl

/-- Exact algebraic formula $\tau_{k+1}^2 - \tau_{k+1} - \tau_k^2 = (k(3 - \alpha) - 1) /
(\alpha - 1)^2$ when $\alpha \ne 1$. -/
theorem igahdTau_succ_sq_sub_eq {α : ℝ} (hα : α ≠ 1) (k : ℕ) :
    igahdTau α (k + 1) ^ 2 - igahdTau α (k + 1) - igahdTau α k ^ 2 =
      ((k : ℝ) * (3 - α) - 1) / (α - 1) ^ 2 := by
  have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  rw [igahdTau_succ, igahdTau_def]; field_simp [hα']; ring

/-- Identity $\tau_k^2 - \tau_{k+1}(\tau_{k+1} - 1) = \omega_k$ for $\alpha \ne 1$. -/
theorem igahdTau_sq_sub_eq_omega {α : ℝ} (hα : α ≠ 1) (k : ℕ) :
    igahdTau α k ^ 2 - igahdTau α (k + 1) * (igahdTau α (k + 1) - 1) = igahdOmega α k := by
  have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  rw [igahdTau_def, igahdTau_succ, igahdOmega_def]; field_simp [hα']; ring

/-- Nonnegativity $\omega_k \ge 0$ of the retained slack weight when $\alpha \ge 3$. -/
theorem igahdOmega_nonneg {α : ℝ} (hα : 3 ≤ α) (k : ℕ) : 0 ≤ igahdOmega α k := by
  rw [igahdOmega_def]
  exact div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (sq_nonneg _)

/-- Linear lower bound $\frac{\alpha - 3}{(\alpha - 1)^2} k \le \omega_k$ on the slack weight. -/
theorem mul_le_igahdOmega (α : ℝ) (k : ℕ) :
    ((α - 3) / (α - 1) ^ 2) * (k : ℝ) ≤ igahdOmega α k := by
  rw [igahdOmega_def, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Nonpositivity $\tau_{k+1}^2 - \tau_{k+1} - \tau_k^2 \le 0$ whenever $\alpha \ge 3$. -/
theorem igahdTau_succ_sq_sub_le_zero {α : ℝ} (hα : 3 ≤ α) (k : ℕ) :
    igahdTau α (k + 1) ^ 2 - igahdTau α (k + 1) - igahdTau α k ^ 2 ≤ 0 := by
  linarith [igahdOmega_nonneg hα k, igahdTau_sq_sub_eq_omega (by linarith : α ≠ 1) k]

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Anchor cancellation identity $v_{k+1} - v_k = -(s \tau_{k+1})\nabla f(y_k)$ along an IGAHD
trajectory for $\alpha \ne 1$ and $k \ge 1$. -/
theorem igahdAnchor_succ_sub {f : H → ℝ} (xStar : H) {α s β : ℝ} (hα : α ≠ 1) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    igahdAnchor f xStar α s β x₀ x₁ (k + 1) - igahdAnchor f xStar α s β x₀ x₁ k =
      -(s * igahdTau α (k + 1)) • gradient f (igahdY f α s β x₀ x₁ k) := by
  have h1 := one_add_inertialCoeff_mul_tau_succ hα hk
  have h2 := one_sub_inv_mul_tau_succ α hk
  rw [igahdAnchor_def, igahdAnchor_def]; dsimp only
  rw [Nat.add_sub_cancel, igahdX_succ_of_one_le hk, igahdY_eq]
  set xk := igahdX f α s β x₀ x₁ k
  set xkm1 := igahdX f α s β x₀ x₁ (k - 1)
  set gk := gradient f xk
  set gkm1 := gradient f xkm1
  set gy := gradient f (igahdY f α s β x₀ x₁ k)
  set τ := igahdTau α (k + 1)
  set τk := igahdTau α k
  set ak := igahdInertialCoeff α k
  have hstep :
      xk + ak • (xk - xkm1) - (β * √s) • (gk - gkm1) - (β * √s / (k : ℝ)) • gkm1 -
          s • gy - xk + (β * √s) • gk =
        ak • (xk - xkm1) + ((1 - 1 / (k : ℝ)) * (β * √s)) • gkm1 - s • gy := by
    rw [show β * √s / (k : ℝ) = (1 / (k : ℝ)) * (β * √s) by ring]; module
  change xk - xStar + τ • (xk + ak • (xk - xkm1) - (β * √s) • (gk - gkm1) -
      (β * √s / (k : ℝ)) • gkm1 - s • gy - xk + (β * √s) • gk) -
      (xkm1 - xStar + τk • (xk - xkm1 + (β * √s) • gkm1)) = -(s * τ) • gy
  rw [hstep]
  have hcoeff1 : τ * ak = τk - 1 := by linarith
  have hcoeff2 : τ * ((1 - 1 / (k : ℝ)) * (β * √s)) = τk * (β * √s) := by
    calc τ * ((1 - 1 / (k : ℝ)) * (β * √s))
      _ = ((1 - 1 / (k : ℝ)) * τ) * (β * √s) := by ring
      _ = τk * (β * √s) := by rw [h2]
  calc
    xk - xStar + τ • (ak • (xk - xkm1) + ((1 - 1 / (k : ℝ)) * (β * √s)) • gkm1 - s • gy) -
        (xkm1 - xStar + τk • (xk - xkm1 + (β * √s) • gkm1))
      = (xk - xkm1) + (τ * ak) • (xk - xkm1) +
          (τ * ((1 - 1 / (k : ℝ)) * (β * √s))) • gkm1 -
          τk • (xk - xkm1) - (τk * (β * √s)) • gkm1 - (s * τ) • gy := by module
    _ = -(s * τ) • gy := by rw [hcoeff1, hcoeff2]; module

/-- Refined one-step dissipation functional $\widetilde{B}_k$ along an IGAHD trajectory. -/
noncomputable def igahdDissipation (f : H → ℝ) (L α s β : ℝ) (x₀ x₁ : H) (k : ℕ) : ℝ :=
  let τ := igahdTau α (k + 1)
  let X := gradient f (igahdX f α s β x₀ x₁ k)
  let Y := gradient f (igahdY f α s β x₀ x₁ k)
  τ * β * √s * ⟪Y, X⟫ +
    (τ * s * (1 - igahdQ s L) / 2 + 1 / (2 * L)) * ‖Y‖ ^ 2 +
    (τ - 1) / (2 * L) * ‖X - Y‖ ^ 2

/-- Defining equation for `igahdDissipation`. -/
theorem igahdDissipation_def (f : H → ℝ) (L α s β : ℝ) (x₀ x₁ : H) (k : ℕ) :
    igahdDissipation f L α s β x₀ x₁ k =
      let τ := igahdTau α (k + 1)
      let X := gradient f (igahdX f α s β x₀ x₁ k)
      let Y := gradient f (igahdY f α s β x₀ x₁ k)
      τ * β * √s * ⟪Y, X⟫ +
        (τ * s * (1 - igahdQ s L) / 2 + 1 / (2 * L)) * ‖Y‖ ^ 2 +
        (τ - 1) / (2 * L) * ‖X - Y‖ ^ 2 := rfl

omit [CompleteSpace H] in
private theorem half_norm_sq_sub (u v : H) :
    ‖u‖ ^ 2 - ‖v‖ ^ 2 = 2 * ⟪u - v, u⟫ - ‖u - v‖ ^ 2 := by
  have hsub := norm_sub_sq_real u (u - v)
  rw [sub_sub_cancel, real_inner_comm] at hsub; linarith

/-- Exact discrete Lyapunov increment bound retaining both dissipative margins and the quadratic
scaling slack $\omega_k(f(x_k) - f^\star)$ whenever $\alpha > 1$, $s > 0$, and
$\tau_{k+1} \ge 1$. -/
theorem igahdEnergy_succ_sub_add_omega_le {f : H → ℝ} {L α s β : ℝ} {xStar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hx : xStar ∈ argminSet f) (hα : 1 < α) (hs_pos : 0 < s) (x₀ x₁ : H) {k : ℕ}
    (hτ : 1 ≤ igahdTau α (k + 1)) :
    igahdEnergy f xStar α s β x₀ x₁ (k + 1) - igahdEnergy f xStar α s β x₀ x₁ k +
        igahdOmega α k * (f (igahdX f α s β x₀ x₁ k) - minVal f) ≤
      -igahdTau α (k + 1) * igahdDissipation f L α s β x₀ x₁ k := by
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hk : 1 ≤ k := by
    have hτ' := hτ
    rw [igahdTau_succ, one_le_div hα_sub] at hτ'
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp (hα_sub.trans_le hτ'))
  let xk := igahdX f α s β x₀ x₁ k
  let xk1 := igahdX f α s β x₀ x₁ (k + 1)
  let yk := igahdY f α s β x₀ x₁ k
  let X := gradient f xk
  let Y := gradient f yk
  let τ := igahdTau α (k + 1)
  let τk := igahdTau α k
  let a := igahdCoeffA s (igahdQ s L)
  let b := igahdCoeffB L
  let vk := igahdAnchor f xStar α s β x₀ x₁ k
  let vk1 := igahdAnchor f xStar α s β x₀ x₁ (k + 1)
  have hxk1 : xk1 = yk - s • Y := igahdX_succ_of_one_le hk
  have hfirst :
      f xk1 - minVal f ≤ (f xk - minVal f) + ⟪Y, yk - xk⟫ - a * ‖Y‖ ^ 2 - b * ‖X - Y‖ ^ 2 := by
    have h := gradient_step_refined_le (s := s) hf_conv hf_diff hL hf_lip xk yk
    rw [← hxk1] at h; linarith
  have hsecond : f xk1 - minVal f ≤ ⟪Y, yk - xStar⟫ - (a + b) * ‖Y‖ ^ 2 := by
    have h := gradient_step_sub_minVal_le (s := s) hf_conv hf_diff hL hf_lip hx yk
    rwa [← hxk1] at h
  have hτ_ge : 1 ≤ τ := hτ
  have hweighted :
      τ * (f xk1 - minVal f) ≤
        (τ - 1) * (f xk - minVal f) + ((τ - 1) * ⟪Y, yk - xk⟫ + ⟪Y, yk - xStar⟫) -
          (τ * a + b) * ‖Y‖ ^ 2 - (τ - 1) * b * ‖X - Y‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hfirst (sub_nonneg.mpr hτ_ge)]
  have homega : τk ^ 2 - τ * (τ - 1) = igahdOmega α k := igahdTau_sq_sub_eq_omega hα.ne' k
  have hpot :
      τ ^ 2 * (f xk1 - minVal f) - τk ^ 2 * (f xk - minVal f) +
          igahdOmega α k * (f xk - minVal f) ≤
        τ * ((τ - 1) * ⟪Y, yk - xk⟫ + ⟪Y, yk - xStar⟫) -
          τ * (τ * a + b) * ‖Y‖ ^ 2 - τ * (τ - 1) * b * ‖X - Y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hweighted (zero_le_one.trans hτ_ge)
    have h1 : τ * (τ * (f xk1 - minVal f)) = τ ^ 2 * (f xk1 - minVal f) := by ring
    have h2 : τ * ((τ - 1) * (f xk - minVal f)) =
        (τk ^ 2 - igahdOmega α k) * (f xk - minVal f) := by rw [← homega]; ring
    linarith [show τ * ((τ - 1) * (f xk - minVal f) +
        ((τ - 1) * ⟪Y, yk - xk⟫ + ⟪Y, yk - xStar⟫) - (τ * a + b) * ‖Y‖ ^ 2 -
        (τ - 1) * b * ‖X - Y‖ ^ 2) =
      τ * ((τ - 1) * (f xk - minVal f)) + τ * ((τ - 1) * ⟪Y, yk - xk⟫ + ⟪Y, yk - xStar⟫) -
        τ * (τ * a + b) * ‖Y‖ ^ 2 - τ * (τ - 1) * b * ‖X - Y‖ ^ 2 by ring,
      show (τk ^ 2 - igahdOmega α k) * (f xk - minVal f) =
        τk ^ 2 * (f xk - minVal f) - igahdOmega α k * (f xk - minVal f) by ring]
  have hvcancel : vk1 - vk = -(s * τ) • Y := igahdAnchor_succ_sub xStar hα.ne' x₀ x₁ hk
  have hkin :
      1 / (2 * s) * (‖vk1‖ ^ 2 - ‖vk‖ ^ 2) = -τ * ⟪Y, vk1⟫ - s * τ ^ 2 / 2 * ‖Y‖ ^ 2 := by
    have hnorm := half_norm_sq_sub vk1 vk
    rw [hvcancel] at hnorm
    have hin : ⟪-(s * τ) • Y, vk1⟫ = -(s * τ) * ⟪Y, vk1⟫ := by
      rw [real_inner_comm, inner_smul_right, real_inner_comm]
    have hnsq : ‖-(s * τ) • Y‖ ^ 2 = s ^ 2 * τ ^ 2 * ‖Y‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]; ring
    rw [hin, hnsq] at hnorm
    have hs_ne : s ≠ 0 := hs_pos.ne'
    calc 1 / (2 * s) * (‖vk1‖ ^ 2 - ‖vk‖ ^ 2)
      _ = 1 / (2 * s) * (2 * (-(s * τ) * ⟪Y, vk1⟫) - s ^ 2 * τ ^ 2 * ‖Y‖ ^ 2) := by rw [hnorm]
      _ = -τ * ⟪Y, vk1⟫ - s * τ ^ 2 / 2 * ‖Y‖ ^ 2 := by field_simp [hs_ne]
  have hvec : (τ - 1) • (yk - xk) + (yk - xStar) - vk1 = τ • (s • Y - (β * √s) • X) := by
    have hvk1 : vk1 = xk - xStar + τ • (xk1 - xk + (β * √s) • X) := by
      dsimp only [vk1, xk, xk1, τ, X]; rw [igahdAnchor_def]; dsimp only; rw [Nat.add_sub_cancel]
    rw [hvk1, hxk1]; module
  have hinner_comb :
      (τ - 1) * ⟪Y, yk - xk⟫ + ⟪Y, yk - xStar⟫ - ⟪Y, vk1⟫ =
        τ * s * ‖Y‖ ^ 2 - τ * β * √s * ⟪Y, X⟫ := by
    have lhs_eq :
        (τ - 1) * ⟪Y, yk - xk⟫ + ⟪Y, yk - xStar⟫ - ⟪Y, vk1⟫ =
          ⟪Y, (τ - 1) • (yk - xk) + (yk - xStar) - vk1⟫ := by
      symm; rw [inner_sub_right, inner_add_right, inner_smul_right]
    rw [lhs_eq, hvec, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]; ring
  have hcoeffY :
      τ * (τ * s) - s * τ ^ 2 / 2 - τ * (τ * a + b) =
        -τ * (τ * s * (1 - igahdQ s L) / 2 + 1 / (2 * L)) := by
    dsimp only [a, b]; rw [igahdCoeffA_def, igahdCoeffB_def]; ring
  have hcoeffXY : -(τ * (τ - 1) * b) = -τ * ((τ - 1) / (2 * L)) := by
    dsimp only [b]; rw [igahdCoeffB_def]; ring
  rw [igahdEnergy_def, igahdEnergy_def, igahdDissipation_def]
  change (τ ^ 2 * (f xk1 - minVal f) + 1 / (2 * s) * ‖vk1‖ ^ 2) -
      (τk ^ 2 * (f xk - minVal f) + 1 / (2 * s) * ‖vk‖ ^ 2) +
      igahdOmega α k * (f xk - minVal f) ≤
    -τ * (τ * β * √s * ⟪Y, X⟫ +
      (τ * s * (1 - igahdQ s L) / 2 + 1 / (2 * L)) * ‖Y‖ ^ 2 +
      (τ - 1) / (2 * L) * ‖X - Y‖ ^ 2)
  nlinarith [hpot, hkin, hinner_comb, hcoeffY, hcoeffXY]

/-- Discrete Lyapunov energy increment bound for $\alpha \ge 3$, $s > 0$, and $\tau_{k+1} \ge 1$:
$\mathcal{E}_{k+1} - \mathcal{E}_k \le -\tau_{k+1}\widetilde{B}_k$. -/
theorem igahdEnergy_succ_sub_le {f : H → ℝ} {L α s β : ℝ} {xStar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hx : xStar ∈ argminSet f) (hα : 3 ≤ α) (hs_pos : 0 < s) (x₀ x₁ : H) {k : ℕ}
    (hτ : 1 ≤ igahdTau α (k + 1)) :
    igahdEnergy f xStar α s β x₀ x₁ (k + 1) - igahdEnergy f xStar α s β x₀ x₁ k ≤
      -igahdTau α (k + 1) * igahdDissipation f L α s β x₀ x₁ k := by
  have homega := igahdEnergy_succ_sub_add_omega_le (β := β) hf_conv hf_diff hL hf_lip hx
    (by linarith : 1 < α) hs_pos x₀ x₁ hτ
  linarith [mul_nonneg (igahdOmega_nonneg hα k) (sub_minVal_nonneg ⟨xStar, hx⟩
    (igahdX f α s β x₀ x₁ k))]

end HilbertSpace

end LyapunovIncrement

/-! ### $2 \times 2$ dissipation matrices, positivity criterion, and asymptotic coercivity -/

section DissipationPositivity

/-- Symmetric $2 \times 2$ coefficient matrix $M_\tau$ representing the quadratic form
$2L\widetilde{B}_k$ at finite scaling weight $\tau$. -/
def dissipationMat (τ δ q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => τ - 1 | 0, 1 => τ * δ - (τ - 1)
    | 1, 0 => τ * δ - (τ - 1) | 1, 1 => τ * igahdCq q

/-- Defining equation for `dissipationMat`. -/
theorem dissipationMat_def (τ δ q : ℝ) :
    dissipationMat τ δ q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => τ - 1 | 0, 1 => τ * δ - (τ - 1)
      | 1, 0 => τ * δ - (τ - 1) | 1, 1 => τ * igahdCq q := rfl

/-- Entry $(0, 0)$ of `dissipationMat`. -/
@[simp, grind =] theorem dissipationMat_zero_zero (τ δ q : ℝ) :
    dissipationMat τ δ q 0 0 = τ - 1 := rfl

/-- Entry $(0, 1)$ of `dissipationMat`. -/
@[simp, grind =] theorem dissipationMat_zero_one (τ δ q : ℝ) :
    dissipationMat τ δ q 0 1 = τ * δ - (τ - 1) := rfl

/-- Entry $(1, 0)$ of `dissipationMat`. -/
@[simp, grind =] theorem dissipationMat_one_zero (τ δ q : ℝ) :
    dissipationMat τ δ q 1 0 = τ * δ - (τ - 1) := rfl

/-- Entry $(1, 1)$ of `dissipationMat`. -/
@[simp, grind =] theorem dissipationMat_one_one (τ δ q : ℝ) :
    dissipationMat τ δ q 1 1 = τ * igahdCq q := rfl

/-- Symmetry of `dissipationMat τ δ q`. -/
theorem isSymm_dissipationMat (τ δ q : ℝ) : (dissipationMat τ δ q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant $\det M_\tau = \tau(\tau - 1)C_q - (\tau(\delta - 1) + 1)^2$. -/
theorem det_dissipationMat (τ δ q : ℝ) :
    (dissipationMat τ δ q).det = τ * (τ - 1) * igahdCq q - (τ * (δ - 1) + 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [dissipationMat_zero_zero, dissipationMat_one_one, dissipationMat_zero_one,
    dissipationMat_one_zero]; ring

/-- Normalized asymptotic dissipation matrix $M_\infty$ as $\tau \to +\infty$. -/
def limitDissipationMat (δ q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => δ - 1
    | 1, 0 => δ - 1 | 1, 1 => igahdCq q

/-- Defining equation for `limitDissipationMat`. -/
theorem limitDissipationMat_def (δ q : ℝ) :
    limitDissipationMat δ q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => δ - 1
      | 1, 0 => δ - 1 | 1, 1 => igahdCq q := rfl

/-- Entry $(0, 0)$ of `limitDissipationMat`. -/
@[simp, grind =] theorem limitDissipationMat_zero_zero (δ q : ℝ) :
    limitDissipationMat δ q 0 0 = 1 := rfl

/-- Entry $(0, 1)$ of `limitDissipationMat`. -/
@[simp, grind =] theorem limitDissipationMat_zero_one (δ q : ℝ) :
    limitDissipationMat δ q 0 1 = δ - 1 := rfl

/-- Entry $(1, 0)$ of `limitDissipationMat`. -/
@[simp, grind =] theorem limitDissipationMat_one_zero (δ q : ℝ) :
    limitDissipationMat δ q 1 0 = δ - 1 := rfl

/-- Entry $(1, 1)$ of `limitDissipationMat`. -/
@[simp, grind =] theorem limitDissipationMat_one_one (δ q : ℝ) :
    limitDissipationMat δ q 1 1 = igahdCq q := rfl

/-- Symmetry of `limitDissipationMat δ q`. -/
theorem isSymm_limitDissipationMat (δ q : ℝ) : (limitDissipationMat δ q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant $\det M_\infty = C_q - (\delta - 1)^2$. -/
theorem det_limitDissipationMat (δ q : ℝ) :
    (limitDissipationMat δ q).det = igahdCq q - (δ - 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [limitDissipationMat_zero_zero, limitDissipationMat_one_one,
    limitDissipationMat_zero_one, limitDissipationMat_one_zero]; ring

/-- Entrywise convergence $(1 / \tau) M_\tau \to M_\infty$ as $\tau \to +\infty$. -/
theorem tendsto_inv_smul_dissipationMat (δ q : ℝ) :
    Tendsto (fun τ : ℝ ↦ (1 / τ) • dissipationMat τ δ q) atTop (𝓝 (limitDissipationMat δ q)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hinv : Tendsto (fun τ : ℝ ↦ τ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hcross : Tendsto (fun τ : ℝ ↦ 1 / τ * (τ * δ - (τ - 1))) atTop (𝓝 (δ - 1)) := by
    refine Tendsto.congr' ?_ (by simpa using tendsto_const_nhds.add hinv)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hτ0 : τ ≠ 0 := hτ.ne'; field_simp [hτ0]; ring
  fin_cases i <;> fin_cases j
  · change Tendsto (fun τ : ℝ ↦ 1 / τ * (τ - 1)) atTop (𝓝 1)
    refine Tendsto.congr' ?_ (by simpa using tendsto_const_nhds.sub hinv)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hτ0 : τ ≠ 0 := hτ.ne'; field_simp [hτ0]
  · exact hcross
  · exact hcross
  · change Tendsto (fun τ : ℝ ↦ 1 / τ * (τ * igahdCq q)) atTop (𝓝 (igahdCq q))
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hτ0 : τ ≠ 0 := hτ.ne'; field_simp [hτ0]

private theorem symm_fin2_quad_form {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = M 0 0 * (x 0) ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * (x 1) ^ 2 := by
  have h10 : M 1 0 = M 0 1 := by simpa using congr_fun (congr_fun hM 0) 1
  simp [dotProduct, mulVec, Fin.sum_univ_two, h10]; ring

private theorem posSemidef_symm_fin2_iff_det_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (h00 : 0 < M 0 0) : M.PosSemidef ↔ 0 ≤ M.det := by
  have hHerm : M.IsHermitian := by rwa [isHermitian_iff_isSymm]
  rw [posSemidef_iff_dotProduct_mulVec, Matrix.det_fin_two]
  have h10 : M 1 0 = M 0 1 := by simpa using congr_fun (congr_fun hM 0) 1
  rw [h10]
  constructor
  · rintro ⟨-, hquad⟩
    let v : Fin 2 → ℝ := fun i ↦ match i with | 0 => -M 0 1 | 1 => M 0 0
    have hv := hquad v
    rw [symm_fin2_quad_form hM v] at hv; dsimp only [v] at hv
    have hfactor : M 0 0 * (-M 0 1) ^ 2 + 2 * M 0 1 * (-M 0 1) * M 0 0 + M 1 1 * (M 0 0) ^ 2 =
        (M 0 0 * M 1 1 - M 0 1 * M 0 1) * M 0 0 := by ring
    rw [hfactor] at hv
    exact nonneg_of_mul_nonneg_left hv h00
  · intro hdet
    refine ⟨hHerm, fun x ↦ ?_⟩
    rw [symm_fin2_quad_form hM x]
    have hmul : 0 ≤ M 0 0 * (M 0 0 * (x 0) ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * (x 1) ^ 2) := by
      rw [show M 0 0 * (M 0 0 * (x 0) ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * (x 1) ^ 2) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 0 1) * (x 1) ^ 2 by ring]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hmul h00

/-- For $\tau > 1$, the dissipation matrix $M_\tau$ is positive semidefinite if and only if
$\bigl(\tau(\delta - 1) + 1\bigr)^2 \le \tau(\tau - 1)C_q$. -/
theorem posSemidef_dissipationMat_iff {τ : ℝ} (hτ : 1 < τ) {δ q : ℝ} :
    (dissipationMat τ δ q).PosSemidef ↔ (τ * (δ - 1) + 1) ^ 2 ≤ τ * (τ - 1) * igahdCq q := by
  rw [posSemidef_symm_fin2_iff_det_nonneg (isSymm_dissipationMat τ δ q)
    (by simp [sub_pos.mpr hτ]), det_dissipationMat, sub_nonneg]

/-- The asymptotic dissipation matrix $M_\infty$ is positive semidefinite if and only if
$(\delta - 1)^2 \le C_q$. -/
theorem posSemidef_limitDissipationMat_iff {δ q : ℝ} :
    (limitDissipationMat δ q).PosSemidef ↔ (δ - 1) ^ 2 ≤ igahdCq q := by
  rw [posSemidef_symm_fin2_iff_det_nonneg (isSymm_limitDissipationMat δ q)
    (by simp), det_limitDissipationMat, sub_nonneg]

/-- The asymptotic dissipation matrix $M_\infty$ is positive definite if and only if
$(\delta - 1)^2 < C_q$. -/
theorem posDef_limitDissipationMat_iff {δ q : ℝ} :
    (limitDissipationMat δ q).PosDef ↔ (δ - 1) ^ 2 < igahdCq q := by
  constructor
  · intro hpd
    have hdet : 0 < (limitDissipationMat δ q).det := hpd.det_pos
    rwa [det_limitDissipationMat, sub_pos] at hdet
  · intro hlt
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_iff_isSymm.mpr (isSymm_limitDissipationMat δ q), fun x hx ↦ ?_⟩
    rw [symm_fin2_quad_form (isSymm_limitDissipationMat δ q) x]
    simp only [limitDissipationMat_zero_zero, limitDissipationMat_zero_one,
      limitDissipationMat_one_one]
    rw [show 1 * (x 0) ^ 2 + 2 * (δ - 1) * x 0 * x 1 + igahdCq q * (x 1) ^ 2 =
      (x 0 + (δ - 1) * x 1) ^ 2 + (igahdCq q - (δ - 1) ^ 2) * (x 1) ^ 2 by ring]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> assumption)
      rw [hx1]; simp [sq_pos_of_ne_zero hx0]
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr hlt) (sq_pos_of_ne_zero hx1))

/-- Under the strict asymptotic condition $(\delta - 1)^2 < C_q$, the finite-index determinant
inequality $\bigl(\tau(\delta - 1) + 1\bigr)^2 \le \tau(\tau - 1)C_q$ holds eventually as
$\tau \to +\infty$. -/
theorem eventually_finite_tau_condition_of_limit {δ q : ℝ} (hlim : (δ - 1) ^ 2 < igahdCq q) :
    ∀ᶠ τ : ℝ in atTop, (τ * (δ - 1) + 1) ^ 2 ≤ τ * (τ - 1) * igahdCq q := by
  set D := igahdCq q - (δ - 1) ^ 2
  have hD : 0 < D := sub_pos.mpr hlim
  set B := |igahdCq q + 2 * (δ - 1)| + 1
  filter_upwards [eventually_ge_atTop (max 1 ((B + 1) / D))] with τ hτ
  have hτ1 : 1 ≤ τ := le_trans (le_max_left _ _) hτ
  have hmulD : B + 1 ≤ τ * D := (div_le_iff₀ hD).mp (le_trans (le_max_right _ _) hτ)
  have hbound : igahdCq q + 2 * (δ - 1) ≤ B := by
    dsimp only [B]; linarith [le_abs_self (igahdCq q + 2 * (δ - 1))]
  have hlin : (igahdCq q + 2 * (δ - 1)) * τ + 1 ≤ (B + 1) * τ := by
    linarith [mul_le_mul_of_nonneg_right hbound (zero_le_one.trans hτ1)]
  have hpoly : τ * (τ - 1) * igahdCq q - (τ * (δ - 1) + 1) ^ 2 =
      D * τ ^ 2 - (igahdCq q + 2 * (δ - 1)) * τ - 1 := by dsimp only [D]; ring
  nlinarith

section HilbertQuadraticForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quadratic-form expansion of $2L\widetilde{B}_k$ in terms of $X = \nabla f(x_k)$ and
$Y = \nabla f(y_k)$ for $L \ne 0$. -/
theorem two_mul_igahdDissipation_eq {f : H → ℝ} {L : ℝ} (hL : L ≠ 0) (α s β : ℝ)
    (x₀ x₁ : H) (k : ℕ) :
    2 * L * igahdDissipation f L α s β x₀ x₁ k =
      let τ := igahdTau α (k + 1)
      let X := gradient f (igahdX f α s β x₀ x₁ k)
      let Y := gradient f (igahdY f α s β x₀ x₁ k)
      (τ - 1) * ‖X‖ ^ 2 + τ * igahdCq (igahdQ s L) * ‖Y‖ ^ 2 +
        2 * (τ * igahdDelta β L s - (τ - 1)) * ⟪X, Y⟫ := by
  rw [igahdDissipation_def, igahdCq_def, igahdQ_def, igahdDelta_def]; dsimp only
  rw [norm_sub_sq_real, real_inner_comm (gradient f (igahdY f α s β x₀ x₁ k))]
  field_simp [hL]; ring

omit [CompleteSpace H] in
private theorem hilbert_quad_nonneg_of_det_nonneg {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 ≤ a * c - b ^ 2) (X Y : H) :
    0 ≤ a * ‖X‖ ^ 2 + c * ‖Y‖ ^ 2 + 2 * b * ⟪X, Y⟫ := by
  have hmul : 0 ≤ a * (a * ‖X‖ ^ 2 + c * ‖Y‖ ^ 2 + 2 * b * ⟪X, Y⟫) := by
    have hnorm :
        ‖a • X + b • Y‖ ^ 2 = a ^ 2 * ‖X‖ ^ 2 + 2 * (a * b) * ⟪X, Y⟫ + b ^ 2 * ‖Y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]; ring
    rw [show a * (a * ‖X‖ ^ 2 + c * ‖Y‖ ^ 2 + 2 * b * ⟪X, Y⟫) =
      ‖a • X + b • Y‖ ^ 2 + (a * c - b ^ 2) * ‖Y‖ ^ 2 by rw [hnorm]; ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hmul ha

/-- Nonnegativity $\widetilde{B}_k \ge 0$ of the refined dissipation on any real Hilbert space
whenever $L > 0$, $\tau_{k+1} > 1$, and $M_{\tau_{k+1}}$ is positive semidefinite. -/
theorem igahdDissipation_nonneg_of_posSemidef {f : H → ℝ} {L α s β : ℝ} (hL : 0 < L)
    (x₀ x₁ : H) {k : ℕ} (hτ : 1 < igahdTau α (k + 1))
    (hpsd : (dissipationMat (igahdTau α (k + 1)) (igahdDelta β L s) (igahdQ s L)).PosSemidef) :
    0 ≤ igahdDissipation f L α s β x₀ x₁ k := by
  have hdet_ineq := (posSemidef_dissipationMat_iff hτ).mp hpsd
  have hdet : 0 ≤ (igahdTau α (k + 1) - 1) * (igahdTau α (k + 1) * igahdCq (igahdQ s L)) -
      (igahdTau α (k + 1) * igahdDelta β L s - (igahdTau α (k + 1) - 1)) ^ 2 := by nlinarith
  have h2L := two_mul_igahdDissipation_eq (f := f) hL.ne' α s β x₀ x₁ k
  have hquad := hilbert_quad_nonneg_of_det_nonneg (sub_pos.mpr hτ) hdet
    (gradient f (igahdX f α s β x₀ x₁ k)) (gradient f (igahdY f α s β x₀ x₁ k))
  exact nonneg_of_mul_nonneg_right (by rw [h2L]; exact hquad) (by positivity : (0 : ℝ) < 2 * L)

/-- Asymptotic coercivity of the refined dissipation functional: if $L > 0$, $\alpha > 1$, and
$(\delta - 1)^2 < C_q$, there exist $c > 0$ and $k_0 \ge 1$ such that for all $k \ge k_0$,
$c\,\tau_{k+1}(\lVert \nabla f(x_k) \rVert^2 + \lVert \nabla f(y_k) \rVert^2) \le
\widetilde{B}_k$. -/
theorem exists_coercive_igahdDissipation {f : H → ℝ} {L α s β : ℝ} (hL : 0 < L) (hα : 1 < α)
    (hlim : (igahdDelta β L s - 1) ^ 2 < igahdCq (igahdQ s L)) (x₀ x₁ : H) :
    ∃ c > 0, ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      c * igahdTau α (k + 1) *
          (‖gradient f (igahdX f α s β x₀ x₁ k)‖ ^ 2 +
            ‖gradient f (igahdY f α s β x₀ x₁ k)‖ ^ 2) ≤
        igahdDissipation f L α s β x₀ x₁ k := by
  set δ := igahdDelta β L s
  set q := igahdQ s L
  set C := igahdCq q
  have hC_pos : 0 < C := (sq_nonneg (δ - 1)).trans_lt hlim
  have hdiff_pos : 0 < C - (δ - 1) ^ 2 := sub_pos.mpr hlim
  set ε := (C - (δ - 1) ^ 2) / (2 * (1 + C))
  have hε_pos : 0 < ε := div_pos hdiff_pos (by positivity)
  have h1mε : 0 < 1 - ε :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith [sq_nonneg (δ - 1)]))
  set μ := (1 - ε) * (C - ε) - (δ - 1) ^ 2
  have hμ_pos : 0 < μ := by
    have hrel : ε * (1 + C) = (C - (δ - 1) ^ 2) / 2 := by
      dsimp only [ε]; field_simp [show (1 + C : ℝ) ≠ 0 by positivity]
    have hexp : μ = (C - (δ - 1) ^ 2) / 2 + ε ^ 2 := by dsimp only [μ]; linarith
    rw [hexp]; positivity
  set Mlin := |C - ε + 2 * (δ - 1)| + 1
  set τ₀ := max (2 / (1 - ε)) ((Mlin + 1) / μ + 1)
  have hτ₀_ge_one : 1 ≤ τ₀ := ((one_le_div h1mε).mpr (by linarith)).trans (le_max_left _ _)
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  let k₀ : ℕ := max 1 (Nat.ceil (τ₀ * (α - 1)))
  refine ⟨ε / (2 * L), div_pos hε_pos (by positivity), k₀, le_max_left _ _, fun k hk ↦ ?_⟩
  set τ := igahdTau α (k + 1)
  have hτ_ge : τ₀ ≤ τ := by
    have hk_real : τ₀ * (α - 1) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
    dsimp only [τ]; rwa [igahdTau_succ, le_div_iff₀ hα_sub]
  have hτ1 : 1 ≤ τ := hτ₀_ge_one.trans hτ_ge
  have hA_pos : 0 < τ * (1 - ε) - 1 := by
    linarith [(div_le_iff₀ h1mε).mp ((le_max_left _ _).trans hτ_ge)]
  have hdet_nonneg : 0 ≤ (τ * (1 - ε) - 1) * (τ * (C - ε)) - (τ * δ - (τ - 1)) ^ 2 := by
    have hμ_tau : (Mlin + 1) / μ + 1 ≤ τ := (le_max_right _ _).trans hτ_ge
    have hmulμ : Mlin + 1 ≤ τ * μ := (div_le_iff₀ hμ_pos).mp (by linarith)
    have hbound : C - ε + 2 * (δ - 1) ≤ Mlin := by
      dsimp only [Mlin]; linarith [le_abs_self (C - ε + 2 * (δ - 1))]
    have hlin : (C - ε + 2 * (δ - 1)) * τ + 1 ≤ (Mlin + 1) * τ := by
      linarith [mul_le_mul_of_nonneg_right hbound (zero_le_one.trans hτ1)]
    have hpoly : (τ * (1 - ε) - 1) * (τ * (C - ε)) - (τ * δ - (τ - 1)) ^ 2 =
        μ * τ ^ 2 - (C - ε + 2 * (δ - 1)) * τ - 1 := by dsimp only [μ]; ring
    nlinarith
  set X := gradient f (igahdX f α s β x₀ x₁ k)
  set Y := gradient f (igahdY f α s β x₀ x₁ k)
  have hquad := hilbert_quad_nonneg_of_det_nonneg hA_pos hdet_nonneg X Y
  have h2L := two_mul_igahdDissipation_eq (f := f) hL.ne' α s β x₀ x₁ k
  have h2L_ineq : ε * τ * (‖X‖ ^ 2 + ‖Y‖ ^ 2) ≤ 2 * L * igahdDissipation f L α s β x₀ x₁ k := by
    rw [h2L]; dsimp only; linarith [hquad]
  have hmul := mul_le_mul_of_nonneg_left h2L_ineq (by positivity : (0 : ℝ) ≤ 1 / (2 * L))
  have hlhs : 1 / (2 * L) * (ε * τ * (‖X‖ ^ 2 + ‖Y‖ ^ 2)) =
      ε / (2 * L) * τ * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by ring
  have hrhs : 1 / (2 * L) * (2 * L * igahdDissipation f L α s β x₀ x₁ k) =
      igahdDissipation f L α s β x₀ x₁ k := by field_simp [hL.ne']
  rwa [hlhs, hrhs] at hmul

end HilbertQuadraticForm

end DissipationPositivity

/-! ### Main convergence, $\alpha > 3$ summability, simple condition, and $\tau_{\mathrm{pos}}$ -/

section ConvergenceAnalysis

/-- Equivalence between $\delta < 1 + \sqrt{C_q}$ and $(\delta - 1)^2 < C_q$ when $L > 0$,
$0 < s \le 1/L$, and $\beta > 0$. -/
theorem refined_condition_iff_limit_condition {L s β : ℝ} (hL : 0 < L) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β) :
    igahdDelta β L s < 1 + √(igahdCq (igahdQ s L)) ↔
      (igahdDelta β L s - 1) ^ 2 < igahdCq (igahdQ s L) := by
  have hC1 : 1 ≤ igahdCq (igahdQ s L) :=
    one_le_igahdCq (igahdQ_pos hs_pos hL).le (igahdQ_le_one hL hs_le)
  have hC0 : 0 ≤ igahdCq (igahdQ s L) := zero_le_one.trans hC1
  have hsqrt1 : 1 ≤ √(igahdCq (igahdQ s L)) := Real.one_le_sqrt.mpr hC1
  have hδ_pos : 0 < igahdDelta β L s := by
    rw [igahdDelta_def]; have hsqrt_s : 0 < √s := Real.sqrt_pos.mpr hs_pos; positivity
  constructor
  · intro hcond
    have habs : |igahdDelta β L s - 1| < √(igahdCq (igahdQ s L)) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq := pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
    rwa [sq_abs, Real.sq_sqrt hC0] at hsq
  · intro hlim
    have hsq : (igahdDelta β L s - 1) ^ 2 < √(igahdCq (igahdQ s L)) ^ 2 := by
      rwa [Real.sq_sqrt hC0]
    have habs := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    linarith [le_abs_self (igahdDelta β L s - 1)]

/-- For every $k \ge 1$ and $\varphi : \mathbb{N} \to \mathbb{R}$, `sInf (φ '' Set.Icc 1 k)` is
attained as the least element of the finite nonempty image $\{\varphi(i) : 1 \le i \le k\}$. -/
theorem isLeast_sInf_image_Icc_one {φ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (φ '' Set.Icc 1 k) (sInf (φ '' Set.Icc 1 k)) := by
  let s : Finset ℝ := (Finset.Icc 1 k).image φ
  have hs_ne : s.Nonempty := ⟨φ 1, Finset.mem_image.mpr ⟨1, Finset.left_mem_Icc.mpr hk, rfl⟩⟩
  have hcoe : (s : Set ℝ) = φ '' Set.Icc 1 k := by simp [s, Finset.coe_image]
  let m := s.min' hs_ne
  have hm_mem : m ∈ φ '' Set.Icc 1 k := by rw [← hcoe]; exact s.min'_mem hs_ne
  have hm_lb : ∀ y ∈ φ '' Set.Icc 1 k, m ≤ y := fun y hy ↦
    s.min'_le y (by rwa [← Finset.mem_coe, hcoe])
  have hm_eq : sInf (φ '' Set.Icc 1 k) = m :=
    le_antisymm (csInf_le ⟨m, hm_lb⟩ hm_mem) (le_csInf ⟨m, hm_mem⟩ hm_lb)
  rw [hm_eq]; exact ⟨hm_mem, hm_lb⟩

private theorem sum_range_succ_sq (k : ℕ) :
    6 * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ 2 =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

section SequenceRates

variable {H : Type*} [NormedAddCommGroup H]

private theorem isLittleO_inv_of_summable_sq_norm {g : ℕ → H}
    (hs : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * ‖g (k + 1)‖ ^ 2)) :
    (fun k : ℕ ↦ ‖g k‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos hc)))
  refine eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hlt := hN (N + m) (Nat.le_add_right N m)
  rw [show N + 1 + m = (N + m) + 1 by omega]
  set j := N + m
  have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have habs := sq_le_sq.mp (by nlinarith [hlt.le] : (((j + 1 : ℕ) : ℝ) * ‖g (j + 1)‖) ^ 2 ≤ c ^ 2)
  rw [abs_of_nonneg (by positivity), abs_of_pos hc] at habs
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hj_pos.le)]
  exact (le_mul_inv_iff₀ hj_pos).mpr (by linarith)

private theorem best_iterate_isBigO_of_summable_sq_norm {g : ℕ → H}
    (hs : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * ‖g (k + 1)‖ ^ 2)) :
    (fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖g i‖ ^ 2) '' Set.Icc 1 k)) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹) := by
  set C := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * ‖g (k + 1)‖ ^ 2
  refine Asymptotics.IsBigO.of_bound (3 * C) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  let m := sInf ((fun i : ℕ ↦ ‖g i‖ ^ 2) '' Set.Icc 1 k)
  have hleast := isLeast_sInf_image_Icc_one (φ := fun i : ℕ ↦ ‖g i‖ ^ 2) hk
  have hm_nonneg : 0 ≤ m := by
    rcases hleast.1 with ⟨i, -, hi⟩
    change 0 ≤ sInf ((fun i : ℕ ↦ ‖g i‖ ^ 2) '' Set.Icc 1 k)
    rw [← hi]; positivity
  have hsum_le : m * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ 2 ≤ C := by
    calc m * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ 2
      _ = ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ 2 * m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ 2 * ‖g (j + 1)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (hleast.2 ⟨j + 1, ⟨Nat.succ_le_succ (Nat.zero_le j),
              Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩, rfl⟩) (sq_nonneg _)
      _ ≤ C := hs.sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity
  have hk_real : (1 : ℝ) ≤ k := (Nat.one_le_cast (α := ℝ)).mpr hk
  have hcube : (k : ℝ) ^ 3 ≤ 3 * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ 2 := by
    nlinarith [sum_range_succ_sq k]
  have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  rw [Real.norm_of_nonneg hm_nonneg, Real.norm_of_nonneg (inv_nonneg.mpr hk3_pos.le)]
  exact (le_mul_inv_iff₀ hk3_pos).mpr (by nlinarith)

end SequenceRates

section HilbertConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem antitoneOn_Ici_of_succ_le {E : ℕ → ℝ} {k₀ : ℕ}
    (hstep : ∀ k ≥ k₀, E (k + 1) ≤ E k) : AntitoneOn E (Set.Ici k₀) := by
  intro a ha b _ hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ m ih =>
    have hmem : a + m ∈ Set.Ici k₀ := le_trans ha (Nat.le_add_right a m)
    exact (hstep (a + m) hmem).trans (ih hmem (Nat.le_add_right a m))

private theorem objective_isBigO_of_antitoneOn_energy {f : H → ℝ} {xStar : H}
    (hx : xStar ∈ argminSet f) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s) (x₀ x₁ : H)
    {k₀ : ℕ} (hanti : AntitoneOn (igahdEnergy f xStar α s β x₀ x₁) (Set.Ici k₀)) :
    (fun k : ℕ ↦ f (igahdX f α s β x₀ x₁ k) - minVal f) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
  let K := max k₀ 2
  set E₀ := igahdEnergy f xStar α s β x₀ x₁ K
  refine Asymptotics.IsBigO.of_bound (4 * (α - 1) ^ 2 * E₀) ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  have hres_nonneg : 0 ≤ f (igahdX f α s β x₀ x₁ k) - minVal f := sub_minVal_nonneg ⟨xStar, hx⟩ _
  have hE_le : igahdEnergy f xStar α s β x₀ x₁ k ≤ E₀ :=
    hanti (Set.mem_Ici.mpr (le_max_left k₀ 2))
      (Set.mem_Ici.mpr ((le_max_left k₀ 2).trans hk)) hk
  have hpot_le : igahdTau α k ^ 2 * (f (igahdX f α s β x₀ x₁ k) - minVal f) ≤ E₀ := by
    have hkin : 0 ≤ 1 / (2 * s) * ‖igahdAnchor f xStar α s β x₀ x₁ k‖ ^ 2 := by positivity
    rw [igahdEnergy_def] at hE_le; linarith
  have hα_sub : 0 < α - 1 := by linarith
  have hk_real : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr ((le_max_right k₀ 2).trans hk)
  have htau_ge : (k : ℝ) / (2 * (α - 1)) ≤ igahdTau α k := by
    rw [igahdTau_def, div_le_div_iff₀ (by positivity) hα_sub]; nlinarith
  have hsq_ge : ((k : ℝ) / (2 * (α - 1))) ^ 2 ≤ igahdTau α k ^ 2 :=
    pow_le_pow_left₀ (by positivity) htau_ge 2
  have hprod_le :
      ((k : ℝ) ^ 2 * (f (igahdX f α s β x₀ x₁ k) - minVal f)) / (4 * (α - 1) ^ 2) ≤ E₀ := by
    have h1 := (mul_le_mul_of_nonneg_right hsq_ge hres_nonneg).trans hpot_le
    rwa [show ((k : ℝ) / (2 * (α - 1))) ^ 2 * (f (igahdX f α s β x₀ x₁ k) - minVal f) =
      ((k : ℝ) ^ 2 * (f (igahdX f α s β x₀ x₁ k) - minVal f)) / (4 * (α - 1) ^ 2) by
      field_simp [hα_sub.ne']; ring] at h1
  have hmul_le := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (α - 1) ^ 2)).mp hprod_le
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hres_nonneg, Real.norm_of_nonneg (inv_nonneg.mpr hk2_pos.le)]
  exact (le_mul_inv_iff₀ hk2_pos).mpr (by linarith)

private theorem telescoping_sum_le_of_step {E g : ℕ → ℝ} {k₀ : ℕ}
    (hE_nonneg : ∀ k, 0 ≤ E k) (hstep : ∀ k ≥ k₀, g k ≤ E k - E (k + 1)) (n : ℕ) :
    ∑ j ∈ Finset.range n, g (k₀ + j) ≤ E k₀ := by
  have htel : ∑ j ∈ Finset.range n, g (k₀ + j) ≤ E k₀ - E (k₀ + n) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc]; linarith [hstep (k₀ + m) (Nat.le_add_right k₀ m)]
  linarith [hE_nonneg (k₀ + n)]

private theorem igahd_limit_condition_convergence {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {xStar : H} (hx : xStar ∈ argminSet f) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hlim : (igahdDelta β L s - 1) ^ 2 < igahdCq (igahdQ s L)) (x₀ x₁ : H) :
    (∃ k₀ ≥ 1, AntitoneOn (igahdEnergy f xStar α s β x₀ x₁) (Set.Ici k₀)) ∧
      ((fun k : ℕ ↦ f (igahdX f α s β x₀ x₁ k) - minVal f) =O[atTop]
        (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)) ∧
      (Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdX f α s β x₀ x₁ (k + 1))‖ ^ 2) ∧
        Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdY f α s β x₀ x₁ (k + 1))‖ ^ 2)) ∧
      (((fun k : ℕ ↦ ‖gradient f (igahdX f α s β x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
        ((fun k : ℕ ↦ ‖gradient f (igahdY f α s β x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹))) ∧
      (((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdX f α s β x₀ x₁ i)‖ ^ 2) ''
            Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹)) ∧
        ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdY f α s β x₀ x₁ i)‖ ^ 2) ''
            Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹))) := by
  obtain ⟨c, hc_pos, k₁, hk₁_ge, hcoerc⟩ :=
    exists_coercive_igahdDissipation (f := f) hL (by linarith : 1 < α) hlim x₀ x₁
  have hα_sub : 0 < α - 1 := by linarith
  let k₀ : ℕ := max k₁ (Nat.ceil (α - 1))
  have hk₀_ge : 1 ≤ k₀ := le_trans hk₁_ge (le_max_left _ _)
  have hτ_one : ∀ k ≥ k₀, 1 ≤ igahdTau α (k + 1) := fun k hk ↦ by
    rw [igahdTau_succ, one_le_div hα_sub]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
  set E := igahdEnergy f xStar α s β x₀ x₁
  have hdecay : ∀ k ≥ k₀, c * igahdTau α (k + 1) ^ 2 *
      (‖gradient f (igahdX f α s β x₀ x₁ k)‖ ^ 2 + ‖gradient f (igahdY f α s β x₀ x₁ k)‖ ^ 2) ≤
      E k - E (k + 1) := fun k hk ↦ by
    have hτ := hτ_one k hk
    have hinc := igahdEnergy_succ_sub_le (β := β) hf_conv hf_diff hL hf_lip hx hα hs_pos x₀ x₁ hτ
    have hmul := mul_le_mul_of_nonneg_left (hcoerc k (le_trans (le_max_left _ _) hk))
      (zero_le_one.trans hτ)
    dsimp only [E]; nlinarith
  have hanti : AntitoneOn E (Set.Ici k₀) := antitoneOn_Ici_of_succ_le fun k hk ↦ by
    linarith [hdecay k hk, show 0 ≤ c * igahdTau α (k + 1) ^ 2 *
      (‖gradient f (igahdX f α s β x₀ x₁ k)‖ ^ 2 +
        ‖gradient f (igahdY f α s β x₀ x₁ k)‖ ^ 2) by positivity]
  let W : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 *
    (‖gradient f (igahdX f α s β x₀ x₁ k)‖ ^ 2 + ‖gradient f (igahdY f α s β x₀ x₁ k)‖ ^ 2)
  have hW_step : ∀ k ≥ k₀, (c / (α - 1) ^ 2) * W k ≤ E k - E (k + 1) := fun k hk ↦ by
    have heq : (c / (α - 1) ^ 2) * W k = c * igahdTau α (k + 1) ^ 2 *
        (‖gradient f (igahdX f α s β x₀ x₁ k)‖ ^ 2 +
          ‖gradient f (igahdY f α s β x₀ x₁ k)‖ ^ 2) := by
      dsimp only [W]; rw [igahdTau_succ]; field_simp [hα_sub.ne']
    exact heq.trans_le (hdecay k hk)
  have hW_shift_summable : Summable (fun j : ℕ ↦ W (k₀ + j)) := by
    refine summable_of_sum_range_le (fun j ↦ by dsimp only [W]; positivity)
      (c := (α - 1) ^ 2 / c * E k₀) fun n ↦ ?_
    have htel := telescoping_sum_le_of_step
      (fun k ↦ igahdEnergy_nonneg hx hs_pos x₀ x₁ k) hW_step n
    rw [← Finset.mul_sum] at htel
    have hmul := mul_le_mul_of_nonneg_left htel (by positivity : 0 ≤ (α - 1) ^ 2 / c)
    rwa [← mul_assoc, show ((α - 1) ^ 2 / c) * (c / (α - 1) ^ 2) = 1 by
      field_simp [hc_pos.ne', hα_sub.ne'], one_mul] at hmul
  have hW_succ_summable : Summable (fun k : ℕ ↦ W (k + 1)) := by
    rw [show (fun j : ℕ ↦ W (k₀ + j)) = fun j : ℕ ↦ W ((j + (k₀ - 1)) + 1) by
      ext j; congr 1; omega] at hW_shift_summable
    exact (summable_nat_add_iff (f := fun k : ℕ ↦ W (k + 1)) (k₀ - 1)).mp hW_shift_summable
  have hsumX : Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdX f α s β x₀ x₁ (k + 1))‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by dsimp only [W]; nlinarith [sq_nonneg ‖gradient f (igahdY f α s β x₀ x₁ (k + 1))‖])
      hW_succ_summable
  have hsumY : Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdY f α s β x₀ x₁ (k + 1))‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by dsimp only [W]; nlinarith [sq_nonneg ‖gradient f (igahdX f α s β x₀ x₁ (k + 1))‖])
      hW_succ_summable
  exact ⟨⟨k₀, hk₀_ge, hanti⟩, objective_isBigO_of_antitoneOn_energy hx hα hs_pos x₀ x₁ hanti,
    ⟨hsumX, hsumY⟩,
    ⟨isLittleO_inv_of_summable_sq_norm hsumX, isLittleO_inv_of_summable_sq_norm hsumY⟩,
    ⟨best_iterate_isBigO_of_summable_sq_norm hsumX,
      best_iterate_isBigO_of_summable_sq_norm hsumY⟩⟩

/-- Main refined Lyapunov convergence theorem for IGAHD on a real Hilbert space: under convexity,
$L$-Lipschitz gradient, global minimizer `xStar ∈ argminSet f`, $\alpha \ge 3$, $0 < s \le 1/L$,
$\beta > 0$, and $0 < \beta L \sqrt{s} < 1 + \sqrt{1 + sL(1 - sL)}$, the energy is eventually
nonincreasing, $f(x_k) - f^\star = O(k^{-2})$, both weighted squared-gradient series converge,
both gradient sequences satisfy $o(k^{-1})$, and best-iterate squared gradients decay as
$O(k^{-3})$. -/
theorem igahd_refined_convergence {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {xStar : H} (hx : xStar ∈ argminSet f) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    (∃ k₀ ≥ 1, AntitoneOn (igahdEnergy f xStar α s β x₀ x₁) (Set.Ici k₀)) ∧
      ((fun k : ℕ ↦ f (igahdX f α s β x₀ x₁ k) - minVal f) =O[atTop]
        (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)) ∧
      (Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdX f α s β x₀ x₁ (k + 1))‖ ^ 2) ∧
        Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdY f α s β x₀ x₁ (k + 1))‖ ^ 2)) ∧
      (((fun k : ℕ ↦ ‖gradient f (igahdX f α s β x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
        ((fun k : ℕ ↦ ‖gradient f (igahdY f α s β x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹))) ∧
      (((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdX f α s β x₀ x₁ i)‖ ^ 2) ''
            Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹)) ∧
        ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdY f α s β x₀ x₁ i)‖ ^ 2) ''
            Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹))) :=
  igahd_limit_condition_convergence hf_conv hf_diff hL hf_lip hx hα hs_pos
    ((refined_condition_iff_limit_condition hL hs_pos hs_le hβ_pos).mp hcond) x₀ x₁

/-- Accelerated objective rate $f(x_k) - f^\star = O(k^{-2})$ under `(argminSet f).Nonempty` and
the refined parameter condition. -/
theorem igahd_objective_isBigO {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    (fun k : ℕ ↦ f (igahdX f α s β x₀ x₁ k) - minVal f) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
  obtain ⟨_, hx⟩ := hmin
  exact (igahd_refined_convergence hf_conv hf_diff hL hf_lip hx hα hs_pos hs_le hβ_pos
    hcond x₀ x₁).2.1

/-- Weighted squared-gradient summability under `(argminSet f).Nonempty` and the refined parameter
condition. -/
theorem igahd_gradient_sq_summable {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdX f α s β x₀ x₁ (k + 1))‖ ^ 2) ∧
      Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdY f α s β x₀ x₁ (k + 1))‖ ^ 2) := by
  obtain ⟨_, hx⟩ := hmin
  exact (igahd_refined_convergence hf_conv hf_diff hL hf_lip hx hα hs_pos hs_le hβ_pos
    hcond x₀ x₁).2.2.1

/-- Gradient decay $\lVert \nabla f(x_k) \rVert = o(k^{-1})$ and
$\lVert \nabla f(y_k) \rVert = o(k^{-1})$ under `(argminSet f).Nonempty` and the refined parameter
condition. -/
theorem igahd_gradient_isLittleO {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    ((fun k : ℕ ↦ ‖gradient f (igahdX f α s β x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
      ((fun k : ℕ ↦ ‖gradient f (igahdY f α s β x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹)) := by
  obtain ⟨_, hx⟩ := hmin
  exact (igahd_refined_convergence hf_conv hf_diff hL hf_lip hx hα hs_pos hs_le hβ_pos
    hcond x₀ x₁).2.2.2.1

/-- Best-iterate squared-gradient rate $O(k^{-3})$ for both $(x_k)$ and $(y_k)$ under
`(argminSet f).Nonempty` and the refined parameter condition. -/
theorem igahd_best_iterate_isBigO {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdX f α s β x₀ x₁ i)‖ ^ 2) ''
          Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹)) ∧
      ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdY f α s β x₀ x₁ i)‖ ^ 2) ''
          Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹)) := by
  obtain ⟨_, hx⟩ := hmin
  exact (igahd_refined_convergence hf_conv hf_diff hL hf_lip hx hα hs_pos hs_le hβ_pos
    hcond x₀ x₁).2.2.2.2

/-- Summability $\sum_{k=1}^\infty \omega_k\bigl(f(x_k) - f^\star\bigr) < \infty$ of the
$\omega_k$-weighted objective residuals when $\alpha > 3$ under the refined parameter condition. -/
theorem summable_omega_mul_sub_minVal {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    Summable (fun k : ℕ ↦
      igahdOmega α (k + 1) * (f (igahdX f α s β x₀ x₁ (k + 1)) - minVal f)) := by
  obtain ⟨xStar, hx⟩ := hmin
  have hlim := (refined_condition_iff_limit_condition hL hs_pos hs_le hβ_pos).mp hcond
  obtain ⟨c, hc_pos, k₁, hk₁_ge, hcoerc⟩ :=
    exists_coercive_igahdDissipation (f := f) hL (by linarith : 1 < α) hlim x₀ x₁
  have hα_sub : 0 < α - 1 := by linarith
  let k₀ : ℕ := max k₁ (Nat.ceil (α - 1))
  have hk₀_ge : 1 ≤ k₀ := le_trans hk₁_ge (le_max_left _ _)
  set E := igahdEnergy f xStar α s β x₀ x₁
  let g : ℕ → ℝ := fun k ↦ igahdOmega α k * (f (igahdX f α s β x₀ x₁ k) - minVal f)
  have hstep : ∀ k ≥ k₀, g k ≤ E k - E (k + 1) := fun k hk ↦ by
    have hτ : 1 ≤ igahdTau α (k + 1) := by
      rw [igahdTau_succ, one_le_div hα_sub]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
    have homega := igahdEnergy_succ_sub_add_omega_le (β := β) hf_conv hf_diff hL hf_lip hx
      (by linarith : 1 < α) hs_pos x₀ x₁ hτ
    have hc_k := hcoerc k (le_trans (le_max_left _ _) hk)
    have hτ0 : 0 ≤ igahdTau α (k + 1) := zero_le_one.trans hτ
    have hB_nonneg : 0 ≤ igahdDissipation f L α s β x₀ x₁ k :=
      (by positivity : 0 ≤ c * igahdTau α (k + 1) *
        (‖gradient f (igahdX f α s β x₀ x₁ k)‖ ^ 2 +
          ‖gradient f (igahdY f α s β x₀ x₁ k)‖ ^ 2)).trans hc_k
    have hτB : 0 ≤ igahdTau α (k + 1) * igahdDissipation f L α s β x₀ x₁ k :=
      mul_nonneg hτ0 hB_nonneg
    dsimp only [g, E]; linarith
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦
    mul_nonneg (igahdOmega_nonneg hα.le k) (sub_minVal_nonneg ⟨xStar, hx⟩ _)
  have hshift_summable : Summable (fun j : ℕ ↦ g (k₀ + j)) :=
    summable_of_sum_range_le (fun j ↦ hg_nonneg (k₀ + j)) (c := E k₀)
      (telescoping_sum_le_of_step (fun k ↦ igahdEnergy_nonneg hx hs_pos x₀ x₁ k) hstep)
  have hshift : (fun j : ℕ ↦ g (k₀ + j)) = fun j : ℕ ↦ g ((j + (k₀ - 1)) + 1) := by
    ext j; congr 1; omega
  rw [hshift] at hshift_summable
  exact (summable_nat_add_iff (f := fun k : ℕ ↦ g (k + 1)) (k₀ - 1)).mp hshift_summable

/-- Weighted objective-residual summability $\sum_{k=1}^\infty k\bigl(f(x_k) - f^\star\bigr) <
\infty$ for $\alpha > 3$ under the refined parameter condition. -/
theorem summable_mul_sub_minVal {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s β : ℝ} (hα : 3 < α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β)
    (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L))) (x₀ x₁ : H) :
    Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) * (f (igahdX f α s β x₀ x₁ (k + 1)) - minVal f)) := by
  have homega_sum := summable_omega_mul_sub_minVal hf_conv hf_diff hL hf_lip hmin hα hs_pos hs_le
    hβ_pos hcond x₀ x₁
  have hα3 : 0 < α - 3 := sub_pos.mpr hα
  have hα1 : 0 < α - 1 := by linarith
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (sub_minVal_nonneg hmin (igahdX f α s β x₀ x₁ (k + 1))))
    (fun k ↦ ?_) (homega_sum.mul_left ((α - 1) ^ 2 / (α - 3)))
  have hmul := mul_le_mul_of_nonneg_right (mul_le_igahdOmega α (k + 1))
    (sub_minVal_nonneg hmin (igahdX f α s β x₀ x₁ (k + 1)))
  have hscale := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (α - 1) ^ 2 / (α - 3))
  have hcancel :
      ((α - 1) ^ 2 / (α - 3)) * (((α - 3) / (α - 1) ^ 2) * ((k + 1 : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ) := by field_simp [hα3.ne', hα1.ne']
  rwa [← mul_assoc, hcancel] at hscale

/-- Lower bound $2 \le 1 + \sqrt{C_q}$ on the refined parameter threshold for $q \in [0, 1]$. -/
theorem two_le_one_add_sqrt_igahdCq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 ≤ 1 + √(igahdCq q) := by linarith [Real.one_le_sqrt.mpr (one_le_igahdCq hq0 hq1)]

/-- Convergence of IGAHD under the simpler sufficient condition $0 < \beta L \sqrt{s} < 2$ (for
$\alpha \ge 3$ and $0 < s \le 1/L$), yielding all conclusions of `igahd_refined_convergence`. -/
theorem igahd_simple_condition_convergence {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {xStar : H} (hx : xStar ∈ argminSet f) {α s β : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ_pos : 0 < β) (hsimple : igahdDelta β L s < 2) (x₀ x₁ : H) :
    (∃ k₀ ≥ 1, AntitoneOn (igahdEnergy f xStar α s β x₀ x₁) (Set.Ici k₀)) ∧
      ((fun k : ℕ ↦ f (igahdX f α s β x₀ x₁ k) - minVal f) =O[atTop]
        (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)) ∧
      (Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdX f α s β x₀ x₁ (k + 1))‖ ^ 2) ∧
        Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdY f α s β x₀ x₁ (k + 1))‖ ^ 2)) ∧
      (((fun k : ℕ ↦ ‖gradient f (igahdX f α s β x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
        ((fun k : ℕ ↦ ‖gradient f (igahdY f α s β x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹))) ∧
      (((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdX f α s β x₀ x₁ i)‖ ^ 2) ''
            Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹)) ∧
        ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdY f α s β x₀ x₁ i)‖ ^ 2) ''
            Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹))) :=
  igahd_refined_convergence hf_conv hf_diff hL hf_lip hx hα hs_pos hs_le hβ_pos
    (hsimple.trans_le (two_le_one_add_sqrt_igahdCq (igahdQ_pos hs_pos hL).le
      (igahdQ_le_one hL hs_le))) x₀ x₁

/-- Explicit positivity threshold $\tau_{\mathrm{pos}}(\delta, q)$, the positive root of
$P(\tau) = \bigl(C_q - (\delta - 1)^2\bigr)\tau^2 - \bigl(C_q + 2(\delta - 1)\bigr)\tau - 1$. -/
noncomputable def igahdTauPos (δ q : ℝ) : ℝ :=
  let D := igahdCq q - (δ - 1) ^ 2
  let B := igahdCq q + 2 * (δ - 1)
  (B + √(B ^ 2 + 4 * D)) / (2 * D)

/-- Defining equation for `igahdTauPos`. -/
theorem igahdTauPos_def (δ q : ℝ) :
    igahdTauPos δ q =
      let D := igahdCq q - (δ - 1) ^ 2
      let B := igahdCq q + 2 * (δ - 1)
      (B + √(B ^ 2 + 4 * D)) / (2 * D) := rfl

/-- When $\delta > 0$ and $(\delta - 1)^2 < C_q$, $\tau_{\mathrm{pos}}(\delta, q) > 1$. -/
theorem one_lt_igahdTauPos {δ q : ℝ} (hδ : 0 < δ) (hlim : (δ - 1) ^ 2 < igahdCq q) :
    1 < igahdTauPos δ q := by
  rw [igahdTauPos_def]; dsimp only
  set D := igahdCq q - (δ - 1) ^ 2
  set B := igahdCq q + 2 * (δ - 1)
  have hD : 0 < D := sub_pos.mpr hlim
  have hdisc_pos : 0 < B ^ 2 + 4 * D := by positivity
  have hsq_lt : (2 * D - B) ^ 2 < B ^ 2 + 4 * D := by
    have hid : (B ^ 2 + 4 * D) - (2 * D - B) ^ 2 = 4 * D * δ ^ 2 := by dsimp only [D, B]; ring
    linarith [show 0 < 4 * D * δ ^ 2 by positivity]
  have hlt_sqrt : 2 * D - B < √(B ^ 2 + 4 * D) := by
    have hsq_sqrt : (2 * D - B) ^ 2 < √(B ^ 2 + 4 * D) ^ 2 := by rwa [Real.sq_sqrt hdisc_pos.le]
    have habs := sq_lt_sq.mp hsq_sqrt
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    exact (le_abs_self _).trans_lt habs
  exact (one_lt_div (by positivity)).mpr (by linarith)

/-- For $\delta > 0$, $(\delta - 1)^2 < C_q$, and $\tau \ge \tau_{\mathrm{pos}}(\delta, q)$, the
dissipation matrix $M_\tau$ is positive semidefinite. -/
theorem posSemidef_dissipationMat_of_tauPos_le {δ q τ : ℝ} (hδ : 0 < δ)
    (hlim : (δ - 1) ^ 2 < igahdCq q) (hτ : igahdTauPos δ q ≤ τ) :
    (dissipationMat τ δ q).PosSemidef := by
  have hτ1 : 1 < τ := (one_lt_igahdTauPos hδ hlim).trans_le hτ
  rw [posSemidef_dissipationMat_iff hτ1]
  set D := igahdCq q - (δ - 1) ^ 2
  set B := igahdCq q + 2 * (δ - 1)
  have hD : 0 < D := sub_pos.mpr hlim
  have hdisc_nonneg : 0 ≤ B ^ 2 + 4 * D := by positivity
  have hτ_mul : B + √(B ^ 2 + 4 * D) ≤ τ * (2 * D) := by
    have hτ' := hτ
    rw [igahdTauPos_def] at hτ'; dsimp only at hτ'
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * D)).mp hτ'
  have hsq : B ^ 2 + 4 * D ≤ (2 * D * τ - B) ^ 2 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by linarith : √(B ^ 2 + 4 * D) ≤ 2 * D * τ - B) 2
    rwa [Real.sq_sqrt hdisc_nonneg] at hpow
  have hid : 4 * D * (τ * (τ - 1) * igahdCq q - (τ * (δ - 1) + 1) ^ 2) =
      (2 * D * τ - B) ^ 2 - (B ^ 2 + 4 * D) := by dsimp only [D, B]; ring
  have h4D : 0 ≤ 4 * D * (τ * (τ - 1) * igahdCq q - (τ * (δ - 1) + 1) ^ 2) := by linarith
  linarith [nonneg_of_mul_nonneg_right h4D (by positivity : (0 : ℝ) < 4 * D)]

/-- One-step monotonicity $\mathcal{E}_{k+1} \le \mathcal{E}_k$ of the discrete Lyapunov energy at
every index $k$ satisfying $\tau_{k+1} \ge \tau_{\mathrm{pos}}(\delta, q)$. -/
theorem igahdEnergy_succ_le_of_tauPos_le {f : H → ℝ} {L α s β : ℝ} {xStar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hx : xStar ∈ argminSet f) (hα : 3 ≤ α) (hs_pos : 0 < s) (hs_le : s ≤ 1 / L)
    (hβ_pos : 0 < β) (hcond : igahdDelta β L s < 1 + √(igahdCq (igahdQ s L)))
    (x₀ x₁ : H) {k : ℕ}
    (hτ : igahdTauPos (igahdDelta β L s) (igahdQ s L) ≤ igahdTau α (k + 1)) :
    igahdEnergy f xStar α s β x₀ x₁ (k + 1) ≤ igahdEnergy f xStar α s β x₀ x₁ k := by
  have hδ : 0 < igahdDelta β L s := by
    rw [igahdDelta_def]; have hsqrt : 0 < √s := Real.sqrt_pos.mpr hs_pos; positivity
  have hlim := (refined_condition_iff_limit_condition hL hs_pos hs_le hβ_pos).mp hcond
  have hτ1 : 1 < igahdTau α (k + 1) := (one_lt_igahdTauPos hδ hlim).trans_le hτ
  have hB := igahdDissipation_nonneg_of_posSemidef (f := f) hL x₀ x₁ hτ1
    (posSemidef_dissipationMat_of_tauPos_le hδ hlim hτ)
  have hinc := igahdEnergy_succ_sub_le (β := β) hf_conv hf_diff hL hf_lip hx hα hs_pos x₀ x₁ hτ1.le
  linarith [mul_nonneg (zero_le_one.trans hτ1.le) hB]

end HilbertConvergence

end ConvergenceAnalysis

/-! ### Parameter-region comparisons, small-step regime, boundary cases, and non-vacuity -/

section ParameterComparisonAndBoundaries

/-- Dimensionless reformulation of the original condition $0 \le \beta < 2\sqrt{s}$ as
$0 \le \delta < 2q$ when $L > 0$ and $s > 0$. -/
theorem original_condition_iff {L s β : ℝ} (hL : 0 < L) (hs : 0 < s) :
    (0 ≤ β ∧ β < 2 * √s) ↔ (0 ≤ igahdDelta β L s ∧ igahdDelta β L s < 2 * igahdQ s L) := by
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs
  have hLsqrt_pos : 0 < L * √s := mul_pos hL hsqrt_pos
  have hδ : igahdDelta β L s = β * (L * √s) := by rw [igahdDelta_def]; ring
  have h2q : 2 * igahdQ s L = (2 * √s) * (L * √s) := by
    rw [igahdQ_def]
    symm
    calc (2 * √s) * (L * √s) = 2 * ((√s * √s) * L) := by ring
      _ = 2 * (s * L) := by rw [Real.mul_self_sqrt hs.le]
  rw [hδ, h2q]
  exact ⟨fun ⟨h0, hlt⟩ ↦ ⟨mul_nonneg h0 hLsqrt_pos.le, mul_lt_mul_of_pos_right hlt hLsqrt_pos⟩,
    fun ⟨h0, hlt⟩ ↦ ⟨nonneg_of_mul_nonneg_left h0 hLsqrt_pos,
      lt_of_mul_lt_mul_right hlt hLsqrt_pos.le⟩⟩

/-- Ordering $2q \le 2 \le 1 + \sqrt{C_q}$ for $q \in [0, 1]$. -/
theorem parameter_threshold_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 * q ≤ 2 ∧ 2 ≤ 1 + √(igahdCq q) :=
  ⟨by linarith, two_le_one_add_sqrt_igahdCq hq0 hq1⟩

/-- Strict ordering $2q < 2 < 1 + \sqrt{C_q}$ on the open interval $q \in (0, 1)$. -/
theorem parameter_threshold_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    2 * q < 2 ∧ 2 < 1 + √(igahdCq q) := by
  refine ⟨by linarith, ?_⟩
  have hsqrt : 1 < √(igahdCq q) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (one_lt_igahdCq hq0 hq1)
  linarith

/-- Coincidence $2q = 2 = 1 + \sqrt{C_q}$ at $q = 1$. -/
theorem parameter_threshold_eq_at_one :
    2 * (1 : ℝ) = 2 ∧ (2 : ℝ) = 1 + √(igahdCq 1) := by rw [igahdCq_one]; norm_num

/-- Inclusion of $\beta < 2\sqrt{s}$ inside $\delta < 1 + \sqrt{C_q}$ when $L > 0$ and
$0 < s \le 1/L$. -/
theorem refined_condition_of_original {L s β : ℝ} (hL : 0 < L) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (hβ : β < 2 * √s) :
    igahdDelta β L s < 1 + √(igahdCq (igahdQ s L)) := by
  have hLsqrt : 0 < L * √s := mul_pos hL (Real.sqrt_pos.mpr hs_pos)
  have hδ_lt : igahdDelta β L s < 2 * igahdQ s L := by
    have hmul := mul_lt_mul_of_pos_right hβ hLsqrt
    have h2q : (2 * √s) * (L * √s) = 2 * igahdQ s L := by
      rw [igahdQ_def]
      calc (2 * √s) * (L * √s) = 2 * ((√s * √s) * L) := by ring
        _ = 2 * (s * L) := by rw [Real.mul_self_sqrt hs_pos.le]
    rwa [show β * (L * √s) = igahdDelta β L s by rw [igahdDelta_def]; ring, h2q] at hmul
  have hchain := parameter_threshold_le (igahdQ_pos hs_pos hL).le (igahdQ_le_one hL hs_le)
  linarith

/-- Strictness of the parameter-region inclusion for every $0 < s < 1/L$: there exists $\beta > 0$
violating $\beta < 2\sqrt{s}$ while satisfying $\delta < 1 + \sqrt{C_q}$. -/
theorem exists_beta_refined_not_original {L s : ℝ} (hL : 0 < L) (hs_pos : 0 < s)
    (hs_lt : s < 1 / L) :
    ∃ β > 0, ¬(β < 2 * √s) ∧ igahdDelta β L s < 1 + √(igahdCq (igahdQ s L)) := by
  have hsqrt : 0 < √s := Real.sqrt_pos.mpr hs_pos
  refine ⟨2 * √s, by positivity, lt_irrefl _, ?_⟩
  have hδ : igahdDelta (2 * √s) L s = 2 * igahdQ s L := by
    rw [igahdDelta_def, igahdQ_def]
    calc 2 * √s * L * √s = 2 * ((√s * √s) * L) := by ring
      _ = 2 * (s * L) := by rw [Real.mul_self_sqrt hs_pos.le]
  have hchain := parameter_threshold_lt (igahdQ_pos hs_pos hL) (igahdQ_lt_one hL hs_lt)
  linarith

/-- Divergence $(1 + \sqrt{C_{sL}}) / (L\sqrt{s}) \to +\infty$ of the refined $\beta$-threshold as
$s \to 0^+$ for fixed $L > 0$. -/
theorem tendsto_refined_beta_bound_atZero {L : ℝ} (hL : 0 < L) :
    Tendsto (fun s : ℝ ↦ (1 + √(igahdCq (igahdQ s L))) / (L * √s)) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro M
  set B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right M 1)
  set s₀ := min (1 / L) ((1 / (L * B)) ^ 2)
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  filter_upwards [show Set.Ioo 0 s₀ ∈ 𝓝[>] (0 : ℝ) from mem_nhdsWithin.mpr
    ⟨Set.Iio s₀, isOpen_Iio, hs₀, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩] with s ⟨hs_pos, hs_lt⟩
  have h2 := two_le_one_add_sqrt_igahdCq (igahdQ_pos hs_pos hL).le
    (igahdQ_le_one hL (hs_lt.le.trans (min_le_left _ _)))
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  have hsqrt_lt : √s < 1 / (L * B) := by
    have hlt := Real.sqrt_lt_sqrt hs_pos.le (hs_lt.trans_le (min_le_right _ _))
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (L * B))] at hlt
  have hLsqrt_lt : L * √s < 1 / B := by
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hL
    rwa [show L * (1 / (L * B)) = 1 / B by field_simp [hL.ne']] at hmul
  have h1 : B < 1 / (L * √s) := by
    rw [lt_div_iff₀ (mul_pos hL hsqrt_pos)]
    rwa [← mul_one_div_cancel hB.ne', mul_lt_mul_iff_right₀ hB]
  have h2' : 1 / (L * √s) < 2 / (L * √s) :=
    div_lt_div_of_pos_right one_lt_two (mul_pos hL hsqrt_pos)
  have hdiv_le : 2 / (L * √s) ≤ (1 + √(igahdCq (igahdQ s L))) / (L * √s) :=
    div_le_div_of_nonneg_right h2 (mul_pos hL hsqrt_pos).le
  exact (le_max_left M 1).trans ((h1.trans h2').le.trans hdiv_le)

/-- For every fixed $L > 0$ and $\beta > 0$, all sufficiently small step sizes $s \in (0, s_0)$
satisfy $s \le 1/L$ together with both $\delta < 2$ and $\delta < 1 + \sqrt{C_q}$. -/
theorem exists_small_step_refined_condition {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    ∃ s₀ > 0, s₀ ≤ 1 / L ∧ ∀ s ∈ Set.Ioo 0 s₀,
      igahdDelta β L s < 2 ∧ igahdDelta β L s < 1 + √(igahdCq (igahdQ s L)) := by
  set s₀ := min (1 / L) ((2 / (β * L)) ^ 2)
  refine ⟨s₀, lt_min (by positivity) (by positivity), min_le_left _ _, fun s ⟨hs_pos, hs_lt⟩ ↦ ?_⟩
  have hsqrt_lt : √s < 2 / (β * L) := by
    have hlt := Real.sqrt_lt_sqrt hs_pos.le (hs_lt.trans_le (min_le_right _ _))
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / (β * L))] at hlt
  have hδ_lt_two : igahdDelta β L s < 2 := by
    rw [igahdDelta_def]
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt (mul_pos hβ hL)
    rwa [mul_div_cancel₀ 2 (mul_pos hβ hL).ne'] at hmul
  exact ⟨hδ_lt_two, hδ_lt_two.trans_le (two_le_one_add_sqrt_igahdCq (igahdQ_pos hs_pos hL).le
    (igahdQ_le_one hL (hs_lt.le.trans (min_le_left _ _))))⟩

section BoundaryCases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Boundary case $\beta = 0$ (pure Nesterov inertia without Hessian damping): for $\alpha \ge 3$
and $0 < s \le 1/L$, the energy is eventually nonincreasing and $f(x_k) - f^\star = O(k^{-2})$. -/
theorem igahd_zero_beta_objective_rate {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hmin : (argminSet f).Nonempty) {α s : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / L) (x₀ x₁ : H) :
    (fun k : ℕ ↦ f (igahdX f α s 0 x₀ x₁ k) - minVal f) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
  obtain ⟨xStar, hx⟩ := hmin
  have hα_sub : 0 < α - 1 := by linarith
  have hq1 : igahdQ s L ≤ 1 := igahdQ_le_one hL hs_le
  let k₀ : ℕ := max 1 (Nat.ceil (α - 1))
  have hanti : AntitoneOn (igahdEnergy f xStar α s 0 x₀ x₁) (Set.Ici k₀) := by
    refine antitoneOn_Ici_of_succ_le fun k hk ↦ ?_
    have hτ : 1 ≤ igahdTau α (k + 1) := by
      rw [igahdTau_succ, one_le_div hα_sub]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
    have hinc := igahdEnergy_succ_sub_le (β := 0) hf_conv hf_diff hL hf_lip hx hα hs_pos x₀ x₁ hτ
    have hB_nonneg : 0 ≤ igahdDissipation f L α s 0 x₀ x₁ k := by
      rw [igahdDissipation_def]; dsimp only
      have h1mq : 0 ≤ 1 - igahdQ s L := sub_nonneg.mpr hq1
      have hτ0 : 0 ≤ igahdTau α (k + 1) := zero_le_one.trans hτ
      have hτm1 : 0 ≤ igahdTau α (k + 1) - 1 := sub_nonneg.mpr hτ
      have hterm1 : 0 ≤ (igahdTau α (k + 1) * s * (1 - igahdQ s L) / 2 + 1 / (2 * L)) *
          ‖gradient f (igahdY f α s 0 x₀ x₁ k)‖ ^ 2 := by positivity
      have hterm2 : 0 ≤ (igahdTau α (k + 1) - 1) / (2 * L) *
          ‖gradient f (igahdX f α s 0 x₀ x₁ k) - gradient f (igahdY f α s 0 x₀ x₁ k)‖ ^ 2 := by
        positivity
      linarith
    linarith [mul_nonneg (zero_le_one.trans hτ) hB_nonneg]
  exact objective_isBigO_of_antitoneOn_energy hx hα hs_pos x₀ x₁ hanti

/-- Boundary case $\beta = 0$ with strict step size $0 < s < 1/L$: since $(\delta - 1)^2 = 1 < C_q$,
the refined dissipation remains coercive, yielding weighted squared-gradient summability,
$o(k^{-1})$ gradient decay, and $O(k^{-3})$ best-iterate squared-gradient rates. -/
theorem igahd_zero_beta_strict_step_convergence {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {xStar : H} (hx : xStar ∈ argminSet f) {α s : ℝ} (hα : 3 ≤ α) (hs_pos : 0 < s)
    (hs_lt : s < 1 / L) (x₀ x₁ : H) :
    (∃ k₀ ≥ 1, AntitoneOn (igahdEnergy f xStar α s 0 x₀ x₁) (Set.Ici k₀)) ∧
      ((fun k : ℕ ↦ f (igahdX f α s 0 x₀ x₁ k) - minVal f) =O[atTop]
        (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)) ∧
      (Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdX f α s 0 x₀ x₁ (k + 1))‖ ^ 2) ∧
        Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient f (igahdY f α s 0 x₀ x₁ (k + 1))‖ ^ 2)) ∧
      (((fun k : ℕ ↦ ‖gradient f (igahdX f α s 0 x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
        ((fun k : ℕ ↦ ‖gradient f (igahdY f α s 0 x₀ x₁ k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹))) ∧
      (((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdX f α s 0 x₀ x₁ i)‖ ^ 2) ''
            Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹)) ∧
        ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient f (igahdY f α s 0 x₀ x₁ i)‖ ^ 2) ''
            Set.Icc 1 k)) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹))) := by
  have hlim : (igahdDelta 0 L s - 1) ^ 2 < igahdCq (igahdQ s L) := by
    rw [igahdDelta_def, show (0 * L * √s - 1) ^ 2 = 1 by ring]
    exact one_lt_igahdCq (igahdQ_pos hs_pos hL) (igahdQ_lt_one hL hs_lt)
  exact igahd_limit_condition_convergence hf_conv hf_diff hL hf_lip hx hα hs_pos hlim x₀ x₁

end BoundaryCases

/-- At the degenerate endpoint $\delta = 0$, $q = 1$ ($\beta = 0$ and $s = 1/L$), the asymptotic
dissipation matrix $M_\infty$ is positive semidefinite but not positive definite. -/
theorem posSemidef_and_not_posDef_limitDissipationMat_zero_one :
    (limitDissipationMat 0 1).PosSemidef ∧ ¬(limitDissipationMat 0 1).PosDef := by
  rw [posSemidef_limitDissipationMat_iff, posDef_limitDissipationMat_iff, igahdCq_one]; norm_num

/-- Singularity $\det M_\infty = 0$ along the upper Lyapunov boundary $\delta = 1 + \sqrt{C_q}$
for $q \in [0, 1]$. -/
theorem det_limitDissipationMat_upper_boundary {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (limitDissipationMat (1 + √(igahdCq q)) q).det = 0 := by
  rw [det_limitDissipationMat, add_sub_cancel_left,
    Real.sq_sqrt (igahdCq_pos hq0 hq1).le, sub_self]

/-- On the upper Lyapunov boundary $\delta = 1 + \sqrt{C_q}$ ($q \in [0, 1]$), the finite-index
dissipation matrix $M_\tau$ fails to be positive semidefinite for every $\tau > 1$. -/
theorem not_posSemidef_dissipationMat_upper_boundary {q τ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hτ : 1 < τ) : ¬(dissipationMat τ (1 + √(igahdCq q)) q).PosSemidef := by
  rw [posSemidef_dissipationMat_iff hτ, add_sub_cancel_left]
  set C := igahdCq q
  have hC_pos : 0 < C := igahdCq_pos hq0 hq1
  have hsqrt_pos : 0 < √C := Real.sqrt_pos.mpr hC_pos
  have hexp : (τ * √C + 1) ^ 2 = τ ^ 2 * C + 2 * τ * √C + 1 := by
    calc (τ * √C + 1) ^ 2 = τ ^ 2 * (√C) ^ 2 + 2 * τ * √C + 1 := by ring
      _ = τ ^ 2 * C + 2 * τ * √C + 1 := by rw [Real.sq_sqrt hC_pos.le]
  rw [hexp]; nlinarith [zero_lt_one.trans hτ]

/-- Small-step degeneration as $s \to 0^+$: for any fixed $\beta, L \in \mathbb{R}$, the asymptotic
dissipation matrix $M_\infty(\delta(s), q(s))$ converges entrywise to `limitDissipationMat 0 0`. -/
theorem tendsto_limitDissipationMat_atZero (β L : ℝ) :
    Tendsto (fun s : ℝ ↦ limitDissipationMat (igahdDelta β L s) (igahdQ s L))
      (𝓝[>] 0) (𝓝 (limitDissipationMat 0 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
  have hδ : Tendsto (fun s : ℝ ↦ igahdDelta β L s - 1) (𝓝 0) (𝓝 (0 - 1)) := by
    have h1 : Tendsto (fun s : ℝ ↦ β * L * √s - 1) (𝓝 0) (𝓝 (β * L * √0 - 1)) :=
      (tendsto_const_nhds.mul Real.continuous_sqrt.continuousAt).sub tendsto_const_nhds
    simpa [igahdDelta_def] using h1
  have hC : Tendsto (fun s : ℝ ↦ igahdCq (igahdQ s L)) (𝓝 0) (𝓝 (igahdCq 0)) := by
    have hcont : Continuous (fun s : ℝ ↦ 1 + (s * L) * (1 - s * L)) := by fun_prop
    simpa [igahdCq_def, igahdQ_def] using (hcont.continuousAt (x := 0)).tendsto
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds
  · simpa using hδ
  · simpa using hδ
  · simpa using hC

/-- Singularity $\det M_\infty(0, 0) = 0$ of the $s \to 0^+$ limiting dissipation matrix. -/
theorem det_limitDissipationMat_zero_zero : (limitDissipationMat 0 0).det = 0 := by
  rw [det_limitDissipationMat, igahdCq_zero]; norm_num

/-! ### Concrete Hilbert-space non-vacuity witness -/

section NonVacuityWitness

/-- Canonical $1$-smooth convex quadratic objective $f(x) = \frac{1}{2}\lVert x \rVert^2$. -/
noncomputable def halfNormSq {H : Type*} [Norm H] (x : H) : ℝ := 1 / 2 * ‖x‖ ^ 2

/-- Defining equation for `halfNormSq`. -/
theorem halfNormSq_def {H : Type*} [Norm H] (x : H) : halfNormSq x = 1 / 2 * ‖x‖ ^ 2 := rfl

/-- The origin $0 \in H$ is a global minimizer of `halfNormSq`. -/
theorem zero_mem_argminSet_halfNormSq {H : Type*} [NormedAddCommGroup H] :
    (0 : H) ∈ argminSet (halfNormSq (H := H)) := by
  rw [mem_argminSet_iff]; intro z; rw [halfNormSq_def, halfNormSq_def, norm_zero]; simp

/-- Convexity of `halfNormSq` on any real inner product space. -/
theorem convexOn_halfNormSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ConvexOn ℝ Set.univ (halfNormSq (H := H)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [halfNormSq_def, smul_eq_mul]
  have hnorm_comb :
      ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]; ring
  have hid : a * (1 / 2 * ‖x‖ ^ 2) + b * (1 / 2 * ‖y‖ ^ 2) - 1 / 2 * ‖a • x + b • y‖ ^ 2 =
      1 / 2 * a * b * ‖x - y‖ ^ 2 := by
    rw [hnorm_comb, norm_sub_sq_real x y, show b = 1 - a by linarith]; ring
  linarith [show 0 ≤ 1 / 2 * a * b * ‖x - y‖ ^ 2 by positivity]

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact gradient `HasGradientAt halfNormSq x x` at every point $x \in H$. -/
theorem hasGradientAt_halfNormSq (x : H) : HasGradientAt (halfNormSq (H := H)) x x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : H) (mul_pos two_pos hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hval : halfNormSq (x + h) - halfNormSq x - InnerProductSpace.toDual ℝ H x h =
      1 / 2 * ‖h‖ ^ 2 := by
    rw [halfNormSq_def, halfNormSq_def, InnerProductSpace.toDual_apply_apply, norm_add_sq_real]
    ring
  rw [hval, Real.norm_of_nonneg (by positivity)]; nlinarith [norm_nonneg h]

/-- Fréchet differentiability of `halfNormSq` on any real Hilbert space. -/
theorem differentiable_halfNormSq : Differentiable ℝ (halfNormSq (H := H)) :=
  fun x ↦ (hasGradientAt_halfNormSq x).differentiableAt

/-- Identity $\nabla(\frac{1}{2}\lVert \cdot \rVert^2)(x) = x$ on any real Hilbert space. -/
@[simp, grind =] theorem gradient_halfNormSq (x : H) :
    gradient (halfNormSq (H := H)) x = x := (hasGradientAt_halfNormSq x).gradient

/-- Concrete intended-domain non-vacuity witness on any real Hilbert space $H$: for
$f(x) = \frac{1}{2}\lVert x \rVert^2$ ($L = 1$), $s = 1/4$, and $\beta = 2$, the original condition
$\beta < 2\sqrt{s} = 1$ fails, whereas all hypotheses and conclusions of both
`igahd_refined_convergence` ($\alpha = 3$) and `summable_mul_sub_minVal` ($\alpha = 4$) hold. -/
theorem halfNormSq_refined_nonvacuous_witness (x₀ x₁ : H) :
    ¬((2 : ℝ) < 2 * √(1 / 4 : ℝ)) ∧
      igahdDelta 2 1 (1 / 4) < 1 + √(igahdCq (igahdQ (1 / 4) 1)) ∧
      ((fun k : ℕ ↦ halfNormSq (igahdX (halfNormSq (H := H)) 3 (1 / 4) 2 x₀ x₁ k) -
          minVal (halfNormSq (H := H))) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)) ∧
      Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 *
        ‖gradient (halfNormSq (H := H))
          (igahdX (halfNormSq (H := H)) 3 (1 / 4) 2 x₀ x₁ (k + 1))‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        (halfNormSq (igahdX (halfNormSq (H := H)) 4 (1 / 4) 2 x₀ x₁ (k + 1)) -
          minVal (halfNormSq (H := H)))) := by
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hδ : igahdDelta 2 1 (1 / 4) = 1 := by rw [igahdDelta_def, hsqrt]; norm_num
  have hcond : igahdDelta 2 1 (1 / 4) < 1 + √(igahdCq (igahdQ (1 / 4) 1)) := by
    linarith [two_le_one_add_sqrt_igahdCq (q := igahdQ (1 / 4) 1)
      (by rw [igahdQ_def]; norm_num) (by rw [igahdQ_def]; norm_num)]
  have hlip : ∀ u v : H, ‖gradient (halfNormSq (H := H)) u - gradient (halfNormSq (H := H)) v‖ ≤
      (1 : ℝ) * ‖u - v‖ := fun u v ↦ by simp
  have hmain := igahd_refined_convergence convexOn_halfNormSq differentiable_halfNormSq
    zero_lt_one hlip zero_mem_argminSet_halfNormSq (le_rfl : (3 : ℝ) ≤ 3) (by norm_num)
    (by norm_num) (by norm_num) hcond x₀ x₁
  have hrem := summable_mul_sub_minVal convexOn_halfNormSq differentiable_halfNormSq
    zero_lt_one hlip ⟨0, zero_mem_argminSet_halfNormSq⟩ (by norm_num : (3 : ℝ) < 4)
    (by norm_num) (by norm_num) (by norm_num) hcond x₀ x₁
  exact ⟨by rw [hsqrt]; norm_num, hcond, hmain.2.1, hmain.2.2.1.1, hrem⟩

end Complete

/-- Concrete specialization on $H = \mathbb{R}$ with $(x_0, x_1) = (0, 1)$ and $\beta = 4$, where
both $\beta < 2\sqrt{s}$ and the simpler bound $\delta < 2$ fail while the refined bound
$\delta < 1 + \sqrt{C_q}$ holds. -/
theorem real_halfNormSq_strict_refined_witness :
    ¬((4 : ℝ) < 2 * √(1 / 4 : ℝ)) ∧ ¬(igahdDelta 4 1 (1 / 4) < 2) ∧
      igahdDelta 4 1 (1 / 4) < 1 + √(igahdCq (igahdQ (1 / 4) 1)) ∧
      ((fun k : ℕ ↦ halfNormSq (igahdX (halfNormSq (H := ℝ)) 3 (1 / 4) 4 0 1 k) -
          minVal (halfNormSq (H := ℝ))) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)) := by
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hδ : igahdDelta 4 1 (1 / 4) = 2 := by rw [igahdDelta_def, hsqrt]; norm_num
  have hcond : igahdDelta 4 1 (1 / 4) < 1 + √(igahdCq (igahdQ (1 / 4) 1)) := by
    linarith [(parameter_threshold_lt (q := igahdQ (1 / 4) 1)
      (by rw [igahdQ_def]; norm_num) (by rw [igahdQ_def]; norm_num)).2]
  have hlip : ∀ u v : ℝ, ‖gradient (halfNormSq (H := ℝ)) u - gradient (halfNormSq (H := ℝ)) v‖ ≤
      (1 : ℝ) * ‖u - v‖ := fun u v ↦ by simp
  have hobj := igahd_objective_isBigO convexOn_halfNormSq differentiable_halfNormSq zero_lt_one
    hlip ⟨0, zero_mem_argminSet_halfNormSq⟩ (le_rfl : (3 : ℝ) ≤ 3) (by norm_num) (by norm_num)
    (by norm_num) hcond 0 1
  exact ⟨by rw [hsqrt]; norm_num, by linarith, hcond, hobj⟩

end NonVacuityWitness

end ParameterComparisonAndBoundaries

end Papers.arxiv_2608_28088
