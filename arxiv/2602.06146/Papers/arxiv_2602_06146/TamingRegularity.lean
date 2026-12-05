module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2602_06146.Doeblin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Matrix

/-!
# Taming Regularity, Lipschitz Decay, and Continuity of Mean Flows

Fréchet derivatives, $O(\|\theta_1 - \theta_2\| / (1 + \max(\|\theta_1\|, \|\theta_2\|)))$
Lipschitz decay bounds, adjugate-determinant representations, and continuity of the
$(\varepsilon, \kappa)$-tamed Gibbs policy, stationary distributions, deviation matrix, PBE mean
flow, and MSBE loss for `arXiv:2602.06146v1`, Sections 2.3 and 2.5, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_06146.hasFDerivAt_tamedInvTemp_mul_linearQ`,
  `Papers.arxiv_2602_06146.norm_fderiv_tamedInvTemp_mul_linearQ_le`: Fréchet derivative and
  $O((1 + \|\theta\|^2)^{-1/2})$ decay of $\theta \mapsto \kappa_\theta Q^\theta(x, u)$.
* `Papers.arxiv_2602_06146.abs_tamedGibbsCore_sub_le`,
  `Papers.arxiv_2602_06146.abs_tamedGibbsPolicy_sub_le`,
  `Papers.arxiv_2602_06146.exists_lipschitz_decay_tamedJointStationary_and_deviationMatrix`:
  uniform inverse-radial Lipschitz perturbation estimates for the tamed Gibbs policy, joint
  stationary distribution $\varpi_\theta$, and deviation matrix $D_\theta$.
* `Papers.arxiv_2602_06146.continuous_tamedStateStationary`,
  `Papers.arxiv_2602_06146.continuous_tamedJointStationary`,
  `Papers.arxiv_2602_06146.continuous_tamedPbeMeanFlow`,
  `Papers.arxiv_2602_06146.continuous_tamedMsbeLoss`: global continuity and probability-measure
  properties on $\mathbb{R}^d$.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_06146

section TamingRegularity

private lemma hasFDerivAt_inv_sqrt_one_add_norm_sq {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹)
      (-(((1 + ‖θ‖ ^ 2) * Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • innerSL ℝ θ)) θ := by
  have ha : 0 < 1 + ‖θ‖ ^ 2 := by positivity
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ θ) θ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm]
    exact ((hasFDerivAt_id θ).inner ℝ (hasFDerivAt_id θ)).congr_fderiv
      (by ext v; simp [innerSL_apply_apply, real_inner_comm v θ, two_mul])
  have hsq := ((hasFDerivAt_const (1 : ℝ) θ).add hnorm).congr_fderiv (zero_add _)
  refine ((hasDerivAt_inv (Real.sqrt_pos.mpr ha).ne').comp_hasFDerivAt θ
    ((Real.hasDerivAt_sqrt ha.ne').comp_hasFDerivAt θ hsq)).congr_fderiv ?_
  ext v; simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, Real.sq_sqrt ha.le]
  field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']

/-- Explicit Fréchet derivative of $\theta \mapsto \kappa_\theta Q^\theta(x, u)$. -/
theorem hasFDerivAt_tamedInvTemp_mul_linearQ {S A : Type*} {d : ℕ}
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (κ : ℝ) (x : S) (u : A)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun θ' ↦ tamedInvTemp κ θ' * linearQ ψ θ' x u)
      (innerSL ℝ ((κ * ((1 + ‖θ‖ ^ 2) * Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹) •
        ((1 + ‖θ‖ ^ 2) • ψ (x, u) - ⟪θ, ψ (x, u)⟫_ℝ • θ))) θ := by
  have hlin : HasFDerivAt (fun θ' ↦ linearQ ψ θ' x u) (innerSL ℝ (ψ (x, u))) θ := by
    rw [show (fun θ' ↦ linearQ ψ θ' x u) = fun θ' ↦ innerSL ℝ (ψ (x, u)) θ' from
      funext fun θ' ↦ by simp [linearQ_def, innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ (ψ (x, u))).hasFDerivAt
  have hinv : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin d) ↦ tamedInvTemp κ θ')
      (κ • -(((1 + ‖θ‖ ^ 2) * Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • innerSL ℝ θ)) θ := by
    rw [show (fun θ' : EuclideanSpace ℝ (Fin d) ↦ tamedInvTemp κ θ') =
      fun θ' ↦ κ * (Real.sqrt (1 + ‖θ'‖ ^ 2))⁻¹ from
        funext fun θ' ↦ by simp [tamedInvTemp_def, div_eq_mul_inv]]
    exact (hasFDerivAt_inv_sqrt_one_add_norm_sq θ).const_mul κ
  refine (hinv.mul hlin).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply, tamedInvTemp_def,
    linearQ_def, inner_smul_left, inner_sub_left, RCLike.conj_to_real, smul_eq_mul]
  have ha : 0 < 1 + ‖θ‖ ^ 2 := by positivity
  field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']; ring

/-- Operator-norm decay bound on the Fréchet derivative of
$\theta \mapsto \kappa_\theta Q^\theta(x, u)$. -/
theorem norm_fderiv_tamedInvTemp_mul_linearQ_le {S A : Type*} {d : ℕ}
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (κ : ℝ) (x : S) (u : A)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun θ' ↦ tamedInvTemp κ θ' * linearQ ψ θ' x u) θ‖ ≤
      |κ| * ‖ψ (x, u)‖ / Real.sqrt (1 + ‖θ‖ ^ 2) := by
  rw [(hasFDerivAt_tamedInvTemp_mul_linearQ ψ κ x u θ).fderiv, innerSL_apply_norm]
  set a : ℝ := 1 + ‖θ‖ ^ 2; set v := ψ (x, u); have ha : 0 < a := by positivity
  have hvec_sq : ‖a • v - ⟪θ, v⟫_ℝ • θ‖ ^ 2 ≤ (a * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq θ, real_inner_comm v θ,
      show ‖θ‖ ^ 2 = a - 1 by simp [a]]
    nlinarith [sq_nonneg ⟪θ, v⟫_ℝ]
  have hvec : ‖a • v - ⟪θ, v⟫_ℝ • θ‖ ≤ a * ‖v‖ := by
    have : 0 ≤ a * ‖v‖ := by positivity
    nlinarith [sq_nonneg (a * ‖v‖ - ‖a • v - ⟪θ, v⟫_ℝ • θ‖), norm_nonneg (a • v - ⟪θ, v⟫_ℝ • θ)]
  rw [norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr (mul_pos ha (Real.sqrt_pos.mpr ha)))]
  calc |κ| * (a * Real.sqrt a)⁻¹ * ‖a • v - ⟪θ, v⟫_ℝ • θ‖
      ≤ |κ| * (a * Real.sqrt a)⁻¹ * (a * ‖v‖) := mul_le_mul_of_nonneg_left hvec (by positivity)
    _ = |κ| * ‖v‖ / Real.sqrt a := by field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']

private lemma abs_softmax_neg_sub_le {A : Type*} [Fintype A] [Nonempty A] (z₁ z₂ : A → ℝ)
    (u : A) :
    |Real.exp (-z₁ u) / (∑ u' : A, Real.exp (-z₁ u')) -
      Real.exp (-z₂ u) / (∑ u' : A, Real.exp (-z₂ u'))| ≤ 2 * ‖z₁ - z₂‖ := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-((1 - t) * z₁ u + t * z₂ u)) /
    ∑ u' : A, Real.exp (-((1 - t) * z₁ u' + t * z₂ u'))
  let Δ : A → ℝ := fun u' ↦ z₂ u' - z₁ u'
  have hexp (u' : A) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-((1 - s) * z₁ u' + s * z₂ u')))
      (Real.exp (-((1 - t) * z₁ u' + t * z₂ u')) * (-Δ u')) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -((1 - s) * z₁ u' + s * z₂ u')) (-Δ u') t := by
      rw [show (fun s : ℝ ↦ -((1 - s) * z₁ u' + s * z₂ u')) = fun s ↦ -z₁ u' + s * (-Δ u') from
        funext fun s ↦ by simp only [Δ]; ring]
      simpa using (hasDerivAt_id t).mul_const (-Δ u') |>.const_add (-z₁ u')
    simpa [mul_comm] using hlin.exp
  have hg_deriv (t : ℝ) : ∃ g' : ℝ, HasDerivAt g g' t ∧ |g'| ≤ 2 * ‖z₁ - z₂‖ := by
    set E : A → ℝ := fun u' ↦ Real.exp (-((1 - t) * z₁ u' + t * z₂ u'))
    set Z : ℝ := ∑ u' : A, E u'
    have hZ : 0 < Z := Finset.sum_pos (fun u' _ ↦ Real.exp_pos _) Finset.univ_nonempty
    refine ⟨_, (hexp u t).div (HasDerivAt.fun_sum fun u' _ ↦ hexp u' t) hZ.ne', ?_⟩
    set p : A → ℝ := fun u' ↦ E u' / Z
    have hp_nn (u' : A) : 0 ≤ p u' := div_nonneg (Real.exp_pos _).le hZ.le
    have hp_sum : ∑ u' : A, p u' = 1 := by simp only [p, ← Finset.sum_div]; exact div_self hZ.ne'
    have hp_le1 : p u ≤ 1 := by
      rw [← hp_sum]; exact Finset.single_le_sum (fun u' _ ↦ hp_nn u') (mem_univ u)
    have hsimp : (E u * -Δ u * Z - E u * ∑ u' : A, E u' * -Δ u') / Z ^ 2 =
        -p u * Δ u + p u * ∑ u' : A, p u' * Δ u' := by
      rw [show ∑ u' : A, p u' * Δ u' = (∑ u' : A, E u' * Δ u') / Z by
          simp only [p, div_mul_eq_mul_div, ← Finset.sum_div],
        show ∑ u' : A, E u' * -Δ u' = -(∑ u' : A, E u' * Δ u') by simp [mul_neg, sum_neg_distrib]]
      simp only [p]; field_simp [hZ.ne']; ring
    have hΔ (u' : A) : |Δ u'| ≤ ‖z₁ - z₂‖ := by
      simpa [Δ, abs_sub_comm] using norm_le_pi_norm (z₁ - z₂) u'
    have h1 : |-p u * Δ u| ≤ ‖z₁ - z₂‖ := by
      rw [abs_mul, abs_neg, abs_of_nonneg (hp_nn u)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp_le1).trans (hΔ u)
    have h2 : |p u * ∑ u' : A, p u' * Δ u'| ≤ ‖z₁ - z₂‖ := by
      rw [abs_mul, abs_of_nonneg (hp_nn u)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp_le1).trans
        (abs_sum_prob_mul_le hp_nn hp_sum Δ hΔ)
    rw [hsimp]; exact (abs_add_le _ _).trans (by linarith)
  rw [show Real.exp (-z₁ u) / ∑ u' : A, Real.exp (-z₁ u') = g 0 by simp [g],
    show Real.exp (-z₂ u) / ∑ u' : A, Real.exp (-z₂ u') = g 1 by simp [g], abs_sub_comm]
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t ↦ (hg_deriv t).choose) (s := Set.Icc (0 : ℝ) 1)
    (fun t _ ↦ (hg_deriv t).choose_spec.1.hasDerivWithinAt)
    (fun t _ ↦ by simpa [Real.norm_eq_abs] using (hg_deriv t).choose_spec.2)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- **Taming Lipschitz decay bound for `tamedGibbsCore`**. -/
theorem abs_tamedGibbsCore_sub_le {S A : Type*} {d : ℕ} [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (κ : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d))
    (x : S) (u : A) :
    |tamedGibbsCore ψ κ θ₁ x u - tamedGibbsCore ψ κ θ₂ x u| ≤
      (2 + 8 * |κ| * (Finset.univ.sup' Finset.univ_nonempty fun u' : A ↦ ‖ψ (x, u')‖)) *
        ‖θ₁ - θ₂‖ / (1 + max ‖θ₁‖ ‖θ₂‖) := by
  set Mx : ℝ := Finset.univ.sup' Finset.univ_nonempty fun u' : A ↦ ‖ψ (x, u')‖
  have hMx : 0 ≤ Mx := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun u' : A ↦ ‖ψ (x, u')‖) (mem_univ (Classical.arbitrary A)))
  have haux (a b : EuclideanSpace ℝ (Fin d)) :
      |tamedGibbsCore ψ κ a x u - tamedGibbsCore ψ κ b x u| ≤
        (2 + 8 * |κ| * Mx) * ‖a - b‖ / (1 + ‖a‖) := by
    have hden : 0 < 1 + ‖a‖ := by positivity
    by_cases hball : ‖b - a‖ ≤ (1 + ‖a‖) / 2
    · let z : EuclideanSpace ℝ (Fin d) → A → ℝ := fun θ u' ↦ tamedInvTemp κ θ * linearQ ψ θ x u'
      have hz_diff : ‖z a - z b‖ ≤ (4 * |κ| * Mx / (1 + ‖a‖)) * ‖a - b‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro u'
        have hbd : ∀ ξ ∈ Metric.closedBall a ((1 + ‖a‖) / 2),
            ‖fderiv ℝ (fun θ' ↦ tamedInvTemp κ θ' * linearQ ψ θ' x u') ξ‖ ≤
              4 * |κ| * Mx / (1 + ‖a‖) := fun ξ hξ ↦ by
          have hξ_dist : ‖ξ - a‖ ≤ (1 + ‖a‖) / 2 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
          have htri : ‖a‖ - ‖ξ‖ ≤ ‖ξ - a‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le a ξ
          have hsq : (1 + ‖a‖) / 4 ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + ‖a‖) / 4)]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - ‖ξ‖)])
          calc ‖fderiv ℝ (fun θ' ↦ tamedInvTemp κ θ' * linearQ ψ θ' x u') ξ‖
              ≤ |κ| * ‖ψ (x, u')‖ / Real.sqrt (1 + ‖ξ‖ ^ 2) :=
                norm_fderiv_tamedInvTemp_mul_linearQ_le ψ κ x u' ξ
            _ ≤ |κ| * Mx / ((1 + ‖a‖) / 4) := div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (fun w : A ↦ ‖ψ (x, w)‖) (mem_univ u')) (abs_nonneg κ))
                (by positivity) hsq
            _ = 4 * |κ| * Mx / (1 + ‖a‖) := by field_simp [hden.ne']
        simpa [z, Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using
          Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun ξ _ ↦ (hasFDerivAt_tamedInvTemp_mul_linearQ ψ κ x u' ξ
              ).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
            hbd (convex_closedBall a ((1 + ‖a‖) / 2)) (Metric.mem_closedBall_self (by positivity))
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hball)
      calc |tamedGibbsCore ψ κ a x u - tamedGibbsCore ψ κ b x u|
          ≤ 2 * ‖z a - z b‖ := abs_softmax_neg_sub_le (z a) (z b) u
        _ ≤ 2 * ((4 * |κ| * Mx / (1 + ‖a‖)) * ‖a - b‖) :=
            mul_le_mul_of_nonneg_left hz_diff zero_le_two
        _ ≤ (2 + 8 * |κ| * Mx) * ‖a - b‖ / (1 + ‖a‖) := by
            rw [show 2 * ((4 * |κ| * Mx / (1 + ‖a‖)) * ‖a - b‖) =
              (8 * |κ| * Mx) * ‖a - b‖ / (1 + ‖a‖) by ring]
            exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (a - b)]) hden.le
    · push Not at hball; rw [norm_sub_rev] at hball
      have hp (θ : EuclideanSpace ℝ (Fin d)) :
          0 ≤ tamedGibbsCore ψ κ θ x u ∧ tamedGibbsCore ψ κ θ x u ≤ 1 :=
        ⟨(tamedGibbsCore_pos ψ κ θ x u).le, by
          rw [← (isStochasticMatrix_tamedGibbsCore ψ κ θ).row_sum x]
          exact Finset.single_le_sum (fun u' _ ↦ (tamedGibbsCore_pos ψ κ θ x u').le) (mem_univ u)⟩
      have habs1 : |tamedGibbsCore ψ κ a x u - tamedGibbsCore ψ κ b x u| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hp a, hp b], by linarith [hp a, hp b]⟩
      have h1le : 1 ≤ 2 * ‖a - b‖ / (1 + ‖a‖) := by rw [le_div_iff₀ hden]; linarith
      exact habs1.trans (h1le.trans (div_le_div_of_nonneg_right
        (by nlinarith [norm_nonneg (a - b), show 0 ≤ 8 * |κ| * Mx by positivity]) hden.le))
  rcases le_total ‖θ₂‖ ‖θ₁‖ with hle | hle
  · rw [max_eq_left hle]; exact haux θ₁ θ₂
  · rw [max_eq_right hle, abs_sub_comm, norm_sub_rev]; exact haux θ₂ θ₁

/-- **Taming Lipschitz decay bound for `tamedGibbsPolicy`**. -/
theorem abs_tamedGibbsPolicy_sub_le {S A : Type*} {d : ℕ} [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (κ : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    |tamedGibbsPolicy ψ ν ε κ θ₁ x u - tamedGibbsPolicy ψ ν ε κ θ₂ x u| ≤
      (2 + 8 * |κ| * (Finset.univ.sup' Finset.univ_nonempty fun u' : A ↦ ‖ψ (x, u')‖)) *
        ‖θ₁ - θ₂‖ / (1 + max ‖θ₁‖ ‖θ₂‖) := by
  rw [show tamedGibbsPolicy ψ ν ε κ θ₁ x u - tamedGibbsPolicy ψ ν ε κ θ₂ x u =
    (1 - ε) * (tamedGibbsCore ψ κ θ₁ x u - tamedGibbsCore ψ κ θ₂ x u) by
      simp only [tamedGibbsPolicy_apply]; ring, abs_mul, abs_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
    (abs_tamedGibbsCore_sub_le ψ κ θ₁ θ₂ x u)

/-- **Uniform $O(\|\theta_1 - \theta_2\| / (1 + \max(\|\theta_1\|, \|\theta_2\|)))$ perturbation
bounds for `tamedJointStationary` and `tamedDeviationMatrix`**. -/
theorem exists_lipschitz_decay_tamedJointStationary_and_deviationMatrix {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (κ : ℝ) :
    ∃ L > (0 : ℝ), ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin d),
      (∀ z : S × A,
        |tamedJointStationary P ψ ν ε κ θ₁ z - tamedJointStationary P ψ ν ε κ θ₂ z| ≤
          L * ‖θ₁ - θ₂‖ / (1 + max ‖θ₁‖ ‖θ₂‖)) ∧
      (∀ z z' : S × A,
        |tamedDeviationMatrix P ψ ν ε κ θ₁ z z' - tamedDeviationMatrix P ψ ν ε κ θ₂ z z'| ≤
          L * ‖θ₁ - θ₂‖ / (1 + max ‖θ₁‖ ‖θ₂‖)) := by
  have : Nonempty S := hApU.isUnichain.nonempty
  obtain ⟨C_inv, hC_inv, hinv⟩ := exists_uniform_bound_tamedJoint_shiftedInv hP ψ hν hApU hε₀ hε₁
  set N : ℝ := (Fintype.card (S × A) : ℝ); have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set Mψ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
  set Cp : ℝ := 2 + 8 * |κ| * Mψ; set C_res : ℝ := N ^ 2 * C_inv ^ 2 * Cp
  set L : ℝ := (N + 2) * C_res + N * C_inv * (N * C_res) + 1
  refine ⟨L, by positivity, fun θ₁ θ₂ ↦ ?_⟩
  set q : ℝ := ‖θ₁ - θ₂‖ / (1 + max ‖θ₁‖ ‖θ₂‖); have hq : 0 ≤ q := by positivity
  let A_mat (θ : EuclideanSpace ℝ (Fin d)) : Matrix (S × A) (S × A) ℝ :=
    1 - tamedJointMatrix P ψ ν ε κ θ + Matrix.of fun _ _ : S × A ↦ (1 : ℝ)
  have hU (θ : EuclideanSpace ℝ (Fin d)) : (tamedJointMatrix P ψ ν ε κ θ).IsUnichain :=
    isUnichain_jointTransitionMatrix_of_isUnichain hP
      (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁.le κ θ)
      (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ)
  have hT_diff (w₁ w₂ : S × A) :
      |tamedJointMatrix P ψ ν ε κ θ₁ w₁ w₂ - tamedJointMatrix P ψ ν ε κ θ₂ w₁ w₂| ≤ Cp * q := by
    simp only [tamedJointMatrix_apply, ← mul_sub]
    rw [abs_mul, abs_of_nonneg (hP.nonneg w₁.1 w₁.2 w₂.1)]
    have hP_le1 : P w₁.1 w₁.2 w₂.1 ≤ 1 := by
      rw [← hP.sum_eq_one w₁.1 w₁.2]
      exact Finset.single_le_sum (fun x' _ ↦ hP.nonneg w₁.1 w₁.2 x') (mem_univ w₂.1)
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun u' : A ↦ ‖ψ (w₂.1, u')‖) ≤ Mψ :=
      Finset.sup'_le _ _ fun u' _ ↦ Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (w₂.1, u'))
    refine (mul_le_of_le_one_left (abs_nonneg _) hP_le1).trans
      ((abs_tamedGibbsPolicy_sub_le ψ ν hε₀.le hε₁.le κ θ₁ θ₂ w₂.1 w₂.2).trans ?_)
    simp only [q, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by simp only [Cp]; nlinarith [abs_nonneg κ]) hq
  have hres_bound (z z' : S × A) : |((A_mat θ₁)⁻¹ - (A_mat θ₂)⁻¹) z z'| ≤ C_res * q := by
    have hres_id : (A_mat θ₁)⁻¹ - (A_mat θ₂)⁻¹ = (A_mat θ₁)⁻¹ *
        (tamedJointMatrix P ψ ν ε κ θ₁ - tamedJointMatrix P ψ ν ε κ θ₂) * (A_mat θ₂)⁻¹ := by
      rw [show tamedJointMatrix P ψ ν ε κ θ₁ - tamedJointMatrix P ψ ν ε κ θ₂ =
        A_mat θ₂ - A_mat θ₁ by simp only [A_mat]; abel]
      calc (A_mat θ₁)⁻¹ - (A_mat θ₂)⁻¹
          = (A_mat θ₁)⁻¹ * (A_mat θ₂ * (A_mat θ₂)⁻¹) -
              ((A_mat θ₁)⁻¹ * A_mat θ₁) * (A_mat θ₂)⁻¹ := by
            rw [(hU θ₂).one_sub_add_ones_mul_inv, (hU θ₁).inv_mul_one_sub_add_ones,
              Matrix.mul_one, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hres_id, Matrix.mul_apply]; refine (abs_sum_mul_le _ _ (A := N * C_inv * (Cp * q))
      (B := C_inv) (by positivity) (fun w₂ ↦ ?_)
      (fun w₂ ↦ (hinv κ θ₂).1 w₂ z')).trans_eq (by simp only [C_res, N]; ring)
    rw [Matrix.mul_apply]
    exact abs_sum_mul_le _ _ hC_inv.le ((hinv κ θ₁).1 z) fun w₁ ↦ by
      rw [Matrix.sub_apply]; exact hT_diff w₁ w₂
  have hstat_eq (θ : EuclideanSpace ℝ (Fin d)) (z : S × A) :
      tamedJointStationary P ψ ν ε κ θ z = ∑ w : S × A, (A_mat θ)⁻¹ w z := by
    rw [tamedJointStationary_eq_stationary hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ]
    exact ((hU θ).sum_one_sub_add_ones_inv_col z).symm
  have hstat_bound (z : S × A) :
      |tamedJointStationary P ψ ν ε κ θ₁ z - tamedJointStationary P ψ ν ε κ θ₂ z| ≤
        (N * C_res) * q := by
    rw [hstat_eq θ₁ z, hstat_eq θ₂ z, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ ↦
      hres_bound w z).trans (by simp [N, Finset.sum_const, nsmul_eq_mul, mul_assoc]))
  refine ⟨fun z ↦ ?_, fun z z' ↦ ?_⟩
  · simpa [q, mul_div_assoc] using (hstat_bound z).trans (mul_le_mul_of_nonneg_right (by
      simp only [L]
      linarith [show 0 ≤ 2 * C_res + N * C_inv * (N * C_res) + 1 by positivity]) hq)
  · have hdev (θ : EuclideanSpace ℝ (Fin d)) : tamedDeviationMatrix P ψ ν ε κ θ z z' =
        (A_mat θ)⁻¹ z z' -
          ∑ w : S × A, tamedJointStationary P ψ ν ε κ θ w * (A_mat θ)⁻¹ w z' := by
      rw [tamedDeviationMatrix_def, unichainDeviationMatrix_def, sub_mul, one_mul,
        Matrix.sub_apply, Matrix.mul_apply]
      congr 1; exact Finset.sum_congr rfl fun w _ ↦ by
        rw [Matrix.of_apply, unichainStationaryVec_def, hstat_eq θ w]
    rw [hdev θ₁, hdev θ₂, show ((A_mat θ₁)⁻¹ z z' -
          ∑ w : S × A, tamedJointStationary P ψ ν ε κ θ₁ w * (A_mat θ₁)⁻¹ w z') -
        ((A_mat θ₂)⁻¹ z z' -
          ∑ w : S × A, tamedJointStationary P ψ ν ε κ θ₂ w * (A_mat θ₂)⁻¹ w z') =
        ((A_mat θ₁)⁻¹ - (A_mat θ₂)⁻¹) z z' -
          ∑ w : S × A, (tamedJointStationary P ψ ν ε κ θ₁ w * ((A_mat θ₁)⁻¹ - (A_mat θ₂)⁻¹) w z' +
            (tamedJointStationary P ψ ν ε κ θ₁ w - tamedJointStationary P ψ ν ε κ θ₂ w) *
              (A_mat θ₂)⁻¹ w z') by
      rw [Matrix.sub_apply, sub_sub_sub_comm, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun w _ ↦ by rw [Matrix.sub_apply]; ring]
    have hprob₁ : IsProbDist (tamedJointStationary P ψ ν ε κ θ₁) := by
      rw [tamedJointStationary_eq_stationary hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ₁]
      exact (hU θ₁).isProbDist_stationary
    have hsum_le : |∑ w : S × A, (tamedJointStationary P ψ ν ε κ θ₁ w *
          ((A_mat θ₁)⁻¹ - (A_mat θ₂)⁻¹) w z' +
        (tamedJointStationary P ψ ν ε κ θ₁ w - tamedJointStationary P ψ ν ε κ θ₂ w) *
          (A_mat θ₂)⁻¹ w z')| ≤ C_res * q + N * C_inv * (N * C_res) * q := by
      rw [Finset.sum_add_distrib]
      refine (abs_add_le _ _).trans (add_le_add
        (abs_sum_prob_mul_le hprob₁.nonneg hprob₁.sum_eq_one _ (hres_bound · z')) ?_)
      exact (abs_sum_mul_le _ _ (by positivity) hstat_bound ((hinv κ θ₂).1 · z')).trans_eq
        (by ring)
    have htot := (abs_sub _ _).trans (add_le_add (hres_bound z z') hsum_le)
    have h2L : 2 * C_res + N * C_inv * (N * C_res) ≤ L := by
      simp only [L]; linarith [mul_nonneg hN.le (show 0 ≤ C_res by positivity)]
    have hbd : |((A_mat θ₁)⁻¹ - (A_mat θ₂)⁻¹) z z' -
          ∑ w : S × A, (tamedJointStationary P ψ ν ε κ θ₁ w * ((A_mat θ₁)⁻¹ - (A_mat θ₂)⁻¹) w z' +
            (tamedJointStationary P ψ ν ε κ θ₁ w - tamedJointStationary P ψ ν ε κ θ₂ w) *
              (A_mat θ₂)⁻¹ w z')| ≤ (2 * C_res + N * C_inv * (N * C_res)) * q := by linarith
    simpa [q, mul_div_assoc] using hbd.trans (mul_le_mul_of_nonneg_right h2L hq)

/-- Nonvanishing determinant of the shifted tamed state matrix
$I - P_{\phi^\theta} + \mathbf{1}\mathbf{1}^\top$. -/
lemma det_one_sub_tamedStateMatrix_add_ones_ne_zero {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (1 - tamedStateMatrix P ψ ν ε κ θ + Matrix.of fun _ _ : S ↦ (1 : ℝ)).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ).isUnit_one_sub_add_ones)

/-- Closed-form adjugate-determinant formula for `tamedStateStationary`. -/
lemma tamedStateStationary_eq_sum_adjugate_div_det {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ)
    (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (j : S) :
    tamedStateStationary P ψ ν ε κ θ j =
      (∑ i : S, (1 - tamedStateMatrix P ψ ν ε κ θ +
        Matrix.of fun _ _ : S ↦ (1 : ℝ)).adjugate i j) /
      (1 - tamedStateMatrix P ψ ν ε κ θ + Matrix.of fun _ _ : S ↦ (1 : ℝ)).det := by
  change ∑ i : S, (1 - tamedStateMatrix P ψ ν ε κ θ + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ i j = _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]

/-- Definitional formula for `tamedPbeMeanFlow`. -/
lemma tamedPbeMeanFlow_def {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    tamedPbeMeanFlow P c γ ψ ν ε κ θ =
      pbeMeanFlow P c γ ψ (tamedJointStationary P ψ ν ε κ θ) θ := rfl

/-- Definitional formula for `msbeMeanFlow`. -/
lemma msbeMeanFlow_def {S A : Type*} {d : ℕ}
    [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ) (φ : S → A)
    (θ : EuclideanSpace ℝ (Fin d)) :
    msbeMeanFlow P c γ ψ ϖ φ θ =
      ∑ z : S × A, (ϖ z * bellmanResidual P c γ ψ θ z.1 z.2) • msbeElig P γ ψ φ z.1 z.2 := rfl

/-- Definitional formula for `tamedMsbeMeanFlow`. -/
lemma tamedMsbeMeanFlow_def {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (φRule : EuclideanSpace ℝ (Fin d) → S → A) (θ : EuclideanSpace ℝ (Fin d)) :
    tamedMsbeMeanFlow P c γ ψ ν ε κ φRule θ =
      msbeMeanFlow P c γ ψ (tamedJointStationary P ψ ν ε κ θ) (φRule θ) θ := rfl

/-- Definitional formula for `msbeLoss`. -/
lemma msbeLoss_def {S A : Type*} {d : ℕ}
    [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    msbeLoss P c γ ψ ϖ θ =
      ∑ z : S × A, ϖ z * bellmanResidual P c γ ψ θ z.1 z.2 ^ 2 := rfl

/-- Definitional formula for `tamedMsbeLoss`. -/
lemma tamedMsbeLoss_def {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    tamedMsbeLoss P c γ ψ ν ε κ θ =
      msbeLoss P c γ ψ (tamedJointStationary P ψ ν ε κ θ) θ := rfl

/-- `tamedJointStationary P ψ ν ε κ θ` is a probability distribution on `S × A`. -/
lemma isProbDist_tamedJointStationary {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbDist (tamedJointStationary P ψ ν ε κ θ) :=
  isProbDist_jointStationaryOfState (by
    rw [tamedStateStationary_eq_stationary hP ψ hν hU hε₀ hε₁ κ θ]
    exact (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ
      ).isProbDist_stationary) (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁ κ θ)

/-- Continuity of `θ ↦ tamedGibbsCore ψ κ θ`. -/
lemma continuous_tamedGibbsCore {S A : Type*} {d : ℕ} [Fintype A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (κ : ℝ) : Continuous (tamedGibbsCore ψ κ) := by
  refine continuous_matrix fun x u ↦ ?_
  have hexp (u' : A) : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u'))) :=
    Real.continuous_exp.comp (Continuous.neg (Continuous.mul
      (continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add
        (continuous_norm.pow 2))) fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
      (continuous_id.inner continuous_const)))
  by_cases hA : Nonempty A
  · exact (hexp u).div (continuous_finsetSum _ fun u' _ ↦ hexp u') fun θ ↦
      (Finset.sum_pos (fun u' _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  · exact IsEmpty.elim (not_nonempty_iff.mp hA) u

/-- Continuity of `θ ↦ tamedGibbsPolicy ψ ν ε κ θ`. -/
lemma continuous_tamedGibbsPolicy {S A : Type*} {d : ℕ} [Fintype A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ) :
    Continuous (tamedGibbsPolicy ψ ν ε κ) :=
  continuous_matrix fun x u ↦ ((continuous_const.mul
    ((continuous_tamedGibbsCore ψ κ).matrix_elem x u)).add continuous_const)

/-- Continuity of `tamedStateStationary P ψ ν ε κ` on $\mathbb{R}^d$. -/
theorem continuous_tamedStateStationary {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) :
    Continuous (tamedStateStationary P ψ ν ε κ) := by
  let A_mat (θ : EuclideanSpace ℝ (Fin d)) : Matrix S S ℝ :=
    1 - tamedStateMatrix P ψ ν ε κ θ + Matrix.of fun _ _ : S ↦ (1 : ℝ)
  have hA_cont : Continuous A_mat := (continuous_const.sub (continuous_matrix fun i j ↦ by
    change Continuous fun θ ↦ ∑ u : A, P i u j * tamedGibbsPolicy ψ ν ε κ θ i u
    exact continuous_finsetSum _ fun u _ ↦
      continuous_const.mul ((continuous_tamedGibbsPolicy ψ ν ε κ).matrix_elem i u))).add
    continuous_const
  have hdet_ne (θ : EuclideanSpace ℝ (Fin d)) : (A_mat θ).det ≠ 0 :=
    det_one_sub_tamedStateMatrix_add_ones_ne_zero hP ψ hν hU hε₀ hε₁ κ θ
  have hinv_cont : Continuous fun θ ↦ (A_mat θ)⁻¹ := by
    rw [show (fun θ ↦ (A_mat θ)⁻¹) = fun θ ↦ ((A_mat θ).det)⁻¹ • (A_mat θ).adjugate from
      funext fun θ ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact (hA_cont.matrix_det.inv₀ hdet_ne).smul hA_cont.matrix_adjugate
  exact continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦ hinv_cont.matrix_elem i j

/-- Continuity of `tamedJointStationary P ψ ν ε κ` on $\mathbb{R}^d$. -/
theorem continuous_tamedJointStationary {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) :
    Continuous (tamedJointStationary P ψ ν ε κ) :=
  continuous_pi fun z ↦
    ((continuous_apply z.1).comp (continuous_tamedStateStationary hP ψ hν hU hε₀ hε₁ κ)).mul
      ((continuous_tamedGibbsPolicy ψ ν ε κ).matrix_elem z.1 z.2)

/-- Continuity of the Bellman residual $\theta \mapsto -Q^\theta(x, u) + c(x, u) +
\gamma \sum_{x'} P(x' \mid x, u) \underline{Q}^\theta(x')$. -/
lemma continuous_bellmanResidual {S A : Type*} {d : ℕ} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    Continuous (fun θ ↦ bellmanResidual P c γ ψ θ x u) := by
  change Continuous fun θ ↦ -⟪θ, ψ (x, u)⟫_ℝ + c x u + γ * ∑ x' : S, P x u x' * minQ ψ θ x'
  exact ((continuous_id.inner continuous_const).neg.add continuous_const).add
    (continuous_const.mul (continuous_finsetSum _ fun x' _ ↦
      continuous_const.mul (continuous_minQ ψ x')))

/-- Continuity of `tamedPbeMeanFlow P c γ ψ ν ε κ` on $\mathbb{R}^d$. -/
theorem continuous_tamedPbeMeanFlow {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) :
    Continuous (tamedPbeMeanFlow P c γ ψ ν ε κ) :=
  continuous_finsetSum _ fun z _ ↦
    ((((continuous_apply z).comp (continuous_tamedJointStationary hP ψ hν hU hε₀ hε₁ κ)).mul
      (continuous_bellmanResidual P c γ ψ z.1 z.2)).smul continuous_const)

/-- Continuity of `tamedMsbeLoss P c γ ψ ν ε κ` on $\mathbb{R}^d$. -/
theorem continuous_tamedMsbeLoss {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) :
    Continuous (tamedMsbeLoss P c γ ψ ν ε κ) :=
  continuous_finsetSum _ fun z _ ↦
    (((continuous_apply z).comp (continuous_tamedJointStationary hP ψ hν hU hε₀ hε₁ κ)).mul
      ((continuous_bellmanResidual P c γ ψ z.1 z.2).pow 2))

end TamingRegularity

end Papers.arxiv_2602_06146
