module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bemporad, T. Tatarenko, "Learning
   Approximate Solutions to Multiparametric Generalized Nash Equilibrium Problems",
   arXiv:2605.28757, https://arxiv.org/abs/2605.28757. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_28757.Defs
public import Papers.arxiv_2605_28757.Sensitivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Linear-Quadratic and Nonlinear Multiparametric GNEP Benchmarks

This module formalizes under standard Lean axioms the three concrete analytical multiparametric
generalized Nash equilibrium problem (mpGNEP) benchmarks and their sensitivity, variational
stability, and closed-form equilibrium properties:

1. **Strongly-monotone two-agent linear-quadratic GNEP**: `stronglyMonotoneLQGNEP` formalizes the
   two-player linear-quadratic mpGNEP over $\mathcal{P} = [-1, 1]^2$ with five shared affine
   coupling inequalities and four box constraints. We establish joint convexity
   (`stronglyMonotoneLQGNEP_isJointlyConvexGNEP`), strict Slater feasibility across $[-1, 1]^2$,
   the closed-form partial-gradient map (`stronglyMonotoneLQGNEP_pseudoGradient_zero`,
   `stronglyMonotoneLQGNEP_pseudoGradient_one`), and $1$-strong monotonicity of the pseudo-gradient
   on all of $\mathbb{R}^2$ and on every feasible set $X(p)$.
2. **Non-monotone two-agent linear-quadratic GNEP with continuous piecewise-linear v-GNE**:
   `nonMonotoneLQGNEP` formalizes the coupled non-monotone linear-quadratic mpGNEP over
   $\mathcal{P} = [-1, 1]$ together with its two-regime piecewise-linear equilibrium mapping
   `nonMonotoneLQSol`. We establish the symmetric-part Rayleigh quotients $7/2$ and $-3/2$, strict
   non-monotonicity of the pseudo-gradient on $X(p)$ for every $p \in [-1, 1]$, uniform strong
   variational stability with modulus $\nu = 1$ (`nonMonotoneLQGNEP_isUniformlySVS`), Slater's
   condition and Lipschitz constraint bounds, local Lipschitz feasible-projection residuals
   (`nonMonotoneLQGNEP_isLocallyLipschitzFeasibleProj`), parametric projection continuity
   (`nonMonotoneLQGNEP_isContinuousParametricProj`), and direct deduction via the general
   sensitivity theorem of continuity, uniqueness, and zero Nikaido–Isoda gap of `nonMonotoneLQSol`.
3. **Nonlinear $N$-agent internet switching GNEP**: `internetSwitchingGNEP` (and its specialization
   `internetSwitchingDefaultGNEP` at $\ell = 1/100$) formalizes the $N$-agent congested-link
   switching game over $\mathcal{P} = [N \ell, 2]$ with shared capacity inequality
   $\sum_{j=1}^N x_j \le p$ and lower bounds $x_j \ge \ell$. For $N \ge 2$ and $\ell > 0$, we prove
   positivity and capacity bounds on the opponent aggregate `internetOpponentSum`, the
   rational-plus-linear cost decomposition, exact first and second unilateral derivatives, strict
   unilateral convexity, the exact closed-form unique best response
   $x_i^\star = \max\{\ell, \sqrt{p a_i} - a_i\}$ (`internetSwitchingGNEP_isBestResponse_iff`), and
   parametric GNE optimality with zero Nikaido–Isoda gap for the two-regime symmetric equilibrium
   mapping `internetSwitchingSymmetricSol`.

## Main declarations

- `Papers.arxiv_2605_28757.stronglyMonotoneLQGNEP`,
  `Papers.arxiv_2605_28757.stronglyMonotoneLQGNEP_pseudoGradient_zero`,
  `Papers.arxiv_2605_28757.stronglyMonotoneLQGNEP_pseudoGradient_one`,
  `Papers.arxiv_2605_28757.stronglyMonotoneLQGNEP_isJointlyConvexGNEP`,
  `Papers.arxiv_2605_28757.stronglyMonotoneLQGNEP_stronglyMonotone_univ`,
  `Papers.arxiv_2605_28757.stronglyMonotoneLQGNEP_stronglyMonotone_feasibleSet`.
- `Papers.arxiv_2605_28757.nonMonotoneLQGNEP`,
  `Papers.arxiv_2605_28757.nonMonotoneLQSol`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_pseudoGradient_zero`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_pseudoGradient_one`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_rayleigh_posEigenvec`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_rayleigh_negEigenvec`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_not_monotone`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_isJointlyConvexGNEP`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_isUniformlySVS`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_isLocallyLipschitzFeasibleProj`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_isContinuousParametricProj`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_continuousOn_sol`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_isParametricVGNE`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_isParametricGNE`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_isVGNE_iff`,
  `Papers.arxiv_2605_28757.nonMonotoneLQGNEP_nikaidoIsodaGap_eq_zero`.
- `Papers.arxiv_2605_28757.internetSwitchingGNEP`,
  `Papers.arxiv_2605_28757.internetSwitchingDefaultGNEP`,
  `Papers.arxiv_2605_28757.internetOpponentSum`,
  `Papers.arxiv_2605_28757.internetOpponentSum_pos_and_lt`,
  `Papers.arxiv_2605_28757.internetSwitchingGNEP_mem_agentFeasibleSet_iff`,
  `Papers.arxiv_2605_28757.internetSwitchingGNEP_cost_combineProfile_eq`,
  `Papers.arxiv_2605_28757.internetSwitching_hasDerivAt_first`,
  `Papers.arxiv_2605_28757.internetSwitching_hasDerivAt_second`,
  `Papers.arxiv_2605_28757.internetSwitching_strictConvexOn_Ioi`,
  `Papers.arxiv_2605_28757.internetSwitching_strictConvexOn_Icc`,
  `Papers.arxiv_2605_28757.internetSwitching_unconstrained_lt_upper`,
  `Papers.arxiv_2605_28757.internetSwitchingGNEP_isBestResponse_iff`,
  `Papers.arxiv_2605_28757.internetSwitchingSymmetricSol`,
  `Papers.arxiv_2605_28757.internetSwitchingGNEP_isParametricGNE_symmetricSol`,
  `Papers.arxiv_2605_28757.internetSwitchingGNEP_nikaidoIsodaGap_symmetricSol_eq_zero`.

## Source correspondence

Anchored to `main.tex` (arXiv:2605.28757):
- Section 6.1 (`\label{eq:GNE_LQ}`, lines 459–474): `stronglyMonotoneLQGNEP`,
  `stronglyMonotoneLQGNEP_pseudoGradient_zero`, `stronglyMonotoneLQGNEP_pseudoGradient_one`,
  `stronglyMonotoneLQGNEP_isJointlyConvexGNEP`, `stronglyMonotoneLQGNEP_stronglyMonotone_univ`,
  `stronglyMonotoneLQGNEP_stronglyMonotone_feasibleSet`.
- Section 6.2 (`\label{eq:GNE_LQ_non-monotone}`, lines 544–563, instantiating `\label{lem:Assum}`
  and `\label{prop:cont}`): `nonMonotoneLQGNEP`, `nonMonotoneLQSol`,
  `nonMonotoneLQGNEP_pseudoGradient_zero`, `nonMonotoneLQGNEP_pseudoGradient_one`,
  `nonMonotoneLQGNEP_rayleigh_posEigenvec`, `nonMonotoneLQGNEP_rayleigh_negEigenvec`,
  `nonMonotoneLQGNEP_not_monotone`, `nonMonotoneLQGNEP_isJointlyConvexGNEP`,
  `nonMonotoneLQGNEP_isUniformlySVS`, `nonMonotoneLQGNEP_isLocallyLipschitzFeasibleProj`,
  `nonMonotoneLQGNEP_isContinuousParametricProj`, `nonMonotoneLQGNEP_continuousOn_sol`,
  `nonMonotoneLQGNEP_isParametricVGNE`, `nonMonotoneLQGNEP_isParametricGNE`,
  `nonMonotoneLQGNEP_isVGNE_iff`, `nonMonotoneLQGNEP_nikaidoIsodaGap_eq_zero`.
- Section 6.4 (`\label{eq:A1-FK09}`, lines 588–603): `internetSwitchingGNEP`,
  `internetSwitchingDefaultGNEP`, `internetOpponentSum`, `internetOpponentSum_pos_and_lt`,
  `internetSwitchingGNEP_mem_agentFeasibleSet_iff`, `internetSwitchingGNEP_cost_combineProfile_eq`,
  `internetSwitching_hasDerivAt_first`, `internetSwitching_hasDerivAt_second`,
  `internetSwitching_strictConvexOn_Ioi`, `internetSwitching_strictConvexOn_Icc`,
  `internetSwitching_unconstrained_lt_upper`, `internetSwitchingGNEP_isBestResponse_iff`,
  `internetSwitchingSymmetricSol`, `internetSwitchingGNEP_isParametricGNE_symmetricSol`,
  `internetSwitchingGNEP_nikaidoIsodaGap_symmetricSol_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28757

/-! ### Private One-Dimensional Calculus and Affine Convexity Helpers -/

section Helpers

private theorem convexOn_quad_1d {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    ConvexOn ℝ Set.univ
      (fun xi : EuclideanSpace ℝ (Fin 1) ↦ a * (xi 0) ^ 2 + b * xi 0 + c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hv_eq : v = 1 - u := by linarith
  have hdiff : u * (a * (x 0) ^ 2 + b * x 0 + c) + v * (a * (y 0) ^ 2 + b * y 0 + c) -
      (a * ((u • x + v • y) 0) ^ 2 + b * (u • x + v • y) 0 + c) =
      a * u * v * (x 0 - y 0) ^ 2 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hv_eq]
    ring
  have hnn : 0 ≤ a * u * v * (x 0 - y 0) ^ 2 := by positivity
  linarith

private theorem hasGradientAt_quad_1d (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun xi : EuclideanSpace ℝ (Fin 1) ↦ a * (xi 0) ^ 2 + b * xi 0 + c)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 * a) * x 0 + b)) x := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  let φ : ℝ → ℝ := fun t ↦ a * t ^ 2 + b * t + c
  have hφ₀ : HasDerivAt φ ((2 * a) * x 0 + b) (x 0) := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (x 0) := hasDerivAt_id' (x 0)
    convert (((hid.pow 2).const_mul a).add (hid.const_mul b)).add_const c using 1
    ring
  have hφ : HasDerivAt φ ((2 * a) * x 0 + b) (proj₀ x) := hφ₀
  rw [hasGradientAt_iff_hasFDerivAt]
  have hDual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 * a) * x 0 + b)) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((2 * a) * x 0 + b)).comp proj₀ := by
    ext v
    simp [proj₀, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hDual]
  exact hφ.hasFDerivAt.comp x proj₀.hasFDerivAt

private theorem gradient_quad_1d (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun xi : EuclideanSpace ℝ (Fin 1) ↦ a * (xi 0) ^ 2 + b * xi 0 + c) x =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 * a) * x 0 + b) := by
  have hg := hasGradientAt_quad_1d a b c x
  exact hg.differentiableAt.hasGradientAt.unique hg

private theorem convexOn_affine_2d (a b c : ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : JointSpace (fun _ : Fin 2 ↦ 1) ↦ a * x 0 0 + b * x 1 0 + c) := by
  refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  have hv_eq : v = 1 - u := by linarith
  have heq : a * (u • x + v • y) 0 0 + b * (u • x + v • y) 1 0 + c =
      u * (a * x 0 0 + b * x 1 0 + c) + v * (a * y 0 0 + b * y 1 0 + c) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hv_eq]
    ring
  dsimp only [smul_eq_mul]
  linarith

private theorem abs_coord_zero_le_norm (p q : ParamSpace 1) : |p 0 - q 0| ≤ ‖p - q‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

end Helpers

/-! ### Strongly-Monotone Two-Agent Linear-Quadratic GNEP -/

section StronglyMonotoneLQGNEP

/-- Two-agent strongly-monotone linear-quadratic parametric GNEP on $\mathbb{R}^1 \times
\mathbb{R}^1$ over the parameter box $\mathcal{P} = [-1, 1]^2$, with five shared affine coupling
inequalities and four decision box constraints $-1 \le x_0, x_1 \le 1$. -/
noncomputable def stronglyMonotoneLQGNEP : ParametricGNEP 2 (fun _ ↦ 1) 2 9 0 where
  cost i x p :=
    if i = 0 then
      (995 / 1000 : ℝ) * (x 0 0) ^ 2 - (67 / 100 : ℝ) * x 1 0 * x 0 0 +
        (-84 / 100 - (13 / 10 : ℝ) * p 0 + (12 / 10 : ℝ) * p 1) * x 0 0
    else
      (56 / 100 : ℝ) * (x 1 0) ^ 2 + (9 / 100 : ℝ) * x 0 0 * x 1 0 +
        (7 / 10 + (145 / 100 : ℝ) * p 0 + (9 / 100 : ℝ) * p 1) * x 1 0
  ineqConstr x p :=
    WithLp.toLp 2
      ![-(98 / 100 : ℝ) * x 0 0 + (5 / 100 : ℝ) * x 1 0 -
          (127 / 100 + (13 / 100 : ℝ) * p 0 + (16 / 100 : ℝ) * p 1),
        (16 / 100 : ℝ) * x 0 0 - (121 / 100 : ℝ) * x 1 0 -
          (68 / 100 + (16 / 100 : ℝ) * p 0 + (19 / 100 : ℝ) * p 1),
        (222 / 100 : ℝ) * x 0 0 + (39 / 100 : ℝ) * x 1 0 -
          (88 / 100 + (14 / 100 : ℝ) * p 0 + (16 / 100 : ℝ) * p 1),
        (169 / 100 : ℝ) * x 0 0 - (111 / 100 : ℝ) * x 1 0 -
          (1 + (12 / 100 : ℝ) * p 0 + (15 / 100 : ℝ) * p 1),
        (164 / 100 : ℝ) * x 0 0 - (136 / 100 : ℝ) * x 1 0 -
          (119 / 100 + (12 / 100 : ℝ) * p 0 + (19 / 100 : ℝ) * p 1),
        -1 - x 0 0,
        x 0 0 - 1,
        -1 - x 1 0,
        x 1 0 - 1]
  eqConstr _ _ := 0
  paramSet := {p | -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1}

/-- Definitional unfolding of `stronglyMonotoneLQGNEP`. -/
theorem stronglyMonotoneLQGNEP_def :
    stronglyMonotoneLQGNEP =
      { cost := fun i x p ↦
          if i = 0 then
            (995 / 1000 : ℝ) * (x 0 0) ^ 2 - (67 / 100 : ℝ) * x 1 0 * x 0 0 +
              (-84 / 100 - (13 / 10 : ℝ) * p 0 + (12 / 10 : ℝ) * p 1) * x 0 0
          else
            (56 / 100 : ℝ) * (x 1 0) ^ 2 + (9 / 100 : ℝ) * x 0 0 * x 1 0 +
              (7 / 10 + (145 / 100 : ℝ) * p 0 + (9 / 100 : ℝ) * p 1) * x 1 0
        ineqConstr := fun x p ↦
          WithLp.toLp 2
            ![-(98 / 100 : ℝ) * x 0 0 + (5 / 100 : ℝ) * x 1 0 -
                (127 / 100 + (13 / 100 : ℝ) * p 0 + (16 / 100 : ℝ) * p 1),
              (16 / 100 : ℝ) * x 0 0 - (121 / 100 : ℝ) * x 1 0 -
                (68 / 100 + (16 / 100 : ℝ) * p 0 + (19 / 100 : ℝ) * p 1),
              (222 / 100 : ℝ) * x 0 0 + (39 / 100 : ℝ) * x 1 0 -
                (88 / 100 + (14 / 100 : ℝ) * p 0 + (16 / 100 : ℝ) * p 1),
              (169 / 100 : ℝ) * x 0 0 - (111 / 100 : ℝ) * x 1 0 -
                (1 + (12 / 100 : ℝ) * p 0 + (15 / 100 : ℝ) * p 1),
              (164 / 100 : ℝ) * x 0 0 - (136 / 100 : ℝ) * x 1 0 -
                (119 / 100 + (12 / 100 : ℝ) * p 0 + (19 / 100 : ℝ) * p 1),
              -1 - x 0 0,
              x 0 0 - 1,
              -1 - x 1 0,
              x 1 0 - 1]
        eqConstr := fun _ _ ↦ 0
        paramSet := {p | -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1} } :=
  rfl

/-- Agent $0$'s cost function in `stronglyMonotoneLQGNEP`. -/
@[simp, grind =]
theorem stronglyMonotoneLQGNEP_cost_zero
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 2) :
    stronglyMonotoneLQGNEP.cost 0 x p =
      (995 / 1000 : ℝ) * (x 0 0) ^ 2 - (67 / 100 : ℝ) * x 1 0 * x 0 0 +
        (-84 / 100 - (13 / 10 : ℝ) * p 0 + (12 / 10 : ℝ) * p 1) * x 0 0 :=
  rfl

/-- Agent $1$'s cost function in `stronglyMonotoneLQGNEP`. -/
@[simp, grind =]
theorem stronglyMonotoneLQGNEP_cost_one
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 2) :
    stronglyMonotoneLQGNEP.cost 1 x p =
      (56 / 100 : ℝ) * (x 1 0) ^ 2 + (9 / 100 : ℝ) * x 0 0 * x 1 0 +
        (7 / 10 + (145 / 100 : ℝ) * p 0 + (9 / 100 : ℝ) * p 1) * x 1 0 :=
  rfl

/-- Membership characterization for `stronglyMonotoneLQGNEP.paramSet`. -/
@[simp, grind =]
theorem stronglyMonotoneLQGNEP_mem_paramSet_iff {p : ParamSpace 2} :
    p ∈ stronglyMonotoneLQGNEP.paramSet ↔ -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1 :=
  Iff.rfl

private theorem stronglyMonotoneLQGNEP_convexOn_ineq (p : ParamSpace 2) (j : Fin 9) :
    ConvexOn ℝ Set.univ (fun x ↦ stronglyMonotoneLQGNEP.ineqConstr x p j) := by
  fin_cases j
  · simpa [stronglyMonotoneLQGNEP, sub_eq_add_neg] using
      convexOn_affine_2d (-(98 / 100 : ℝ)) (5 / 100 : ℝ)
        (-(127 / 100 + (13 / 100 : ℝ) * p 0 + (16 / 100 : ℝ) * p 1))
  · simpa [stronglyMonotoneLQGNEP, sub_eq_add_neg] using
      convexOn_affine_2d (16 / 100 : ℝ) (-(121 / 100 : ℝ))
        (-(68 / 100 + (16 / 100 : ℝ) * p 0 + (19 / 100 : ℝ) * p 1))
  · simpa [stronglyMonotoneLQGNEP, sub_eq_add_neg] using
      convexOn_affine_2d (222 / 100 : ℝ) (39 / 100 : ℝ)
        (-(88 / 100 + (14 / 100 : ℝ) * p 0 + (16 / 100 : ℝ) * p 1))
  · simpa [stronglyMonotoneLQGNEP, sub_eq_add_neg] using
      convexOn_affine_2d (169 / 100 : ℝ) (-(111 / 100 : ℝ))
        (-(1 + (12 / 100 : ℝ) * p 0 + (15 / 100 : ℝ) * p 1))
  · simpa [stronglyMonotoneLQGNEP, sub_eq_add_neg] using
      convexOn_affine_2d (164 / 100 : ℝ) (-(136 / 100 : ℝ))
        (-(119 / 100 + (12 / 100 : ℝ) * p 0 + (19 / 100 : ℝ) * p 1))
  · have hEq : (fun x : JointSpace (fun _ : Fin 2 ↦ 1) ↦ -1 - x 0 0) =
        fun x ↦ (-1 : ℝ) * x 0 0 + 0 * x 1 0 + (-1) := by ext x; ring
    simpa [stronglyMonotoneLQGNEP, hEq] using convexOn_affine_2d (-1) 0 (-1)
  · have hEq : (fun x : JointSpace (fun _ : Fin 2 ↦ 1) ↦ x 0 0 - 1) =
        fun x ↦ (1 : ℝ) * x 0 0 + 0 * x 1 0 + (-1) := by ext x; ring
    simpa [stronglyMonotoneLQGNEP, hEq] using convexOn_affine_2d 1 0 (-1)
  · have hEq : (fun x : JointSpace (fun _ : Fin 2 ↦ 1) ↦ -1 - x 1 0) =
        fun x ↦ (0 : ℝ) * x 0 0 + (-1 : ℝ) * x 1 0 + (-1) := by ext x; ring
    simpa [stronglyMonotoneLQGNEP, hEq] using convexOn_affine_2d 0 (-1) (-1)
  · have hEq : (fun x : JointSpace (fun _ : Fin 2 ↦ 1) ↦ x 1 0 - 1) =
        fun x ↦ (0 : ℝ) * x 0 0 + (1 : ℝ) * x 1 0 + (-1) := by ext x; ring
    simpa [stronglyMonotoneLQGNEP, hEq] using convexOn_affine_2d 0 1 (-1)

/-- Agent $0$ block of `stronglyMonotoneLQGNEP.pseudoGradient x p`:
$\nabla_{x_0} J_0(x, p) = \frac{199}{100} x_0 - \frac{67}{100} x_1 + (-\frac{84}{100} -
\frac{13}{10} p_0 + \frac{12}{10} p_1)$. -/
theorem stronglyMonotoneLQGNEP_pseudoGradient_zero
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 2) :
    stronglyMonotoneLQGNEP.pseudoGradient x p 0 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        (199 / 100 : ℝ) * x 0 0 - (67 / 100 : ℝ) * x 1 0 +
          (-84 / 100 - (13 / 10 : ℝ) * p 0 + (12 / 10 : ℝ) * p 1)) := by
  rw [ParametricGNEP.pseudoGradient_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let b : ℝ := -(67 / 100 : ℝ) * x 1 0 + (-84 / 100 - (13 / 10 : ℝ) * p 0 + (12 / 10 : ℝ) * p 1)
  have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 0 ↦
      stronglyMonotoneLQGNEP.cost 0 (combineProfile xi (opponentProfile x 0)) p) =
      fun xi ↦ (995 / 1000 : ℝ) * (xi 0) ^ 2 + b * xi 0 + 0 := by
    ext xi
    simp only [stronglyMonotoneLQGNEP_cost_zero, combineProfile_self, combineProfile_of_ne _ _ h10,
      opponentProfile_apply, b]
    ring
  rw [hfn, gradient_quad_1d]
  ext k
  fin_cases k
  simp only [b]
  ring

/-- Agent $1$ block of `stronglyMonotoneLQGNEP.pseudoGradient x p`:
$\nabla_{x_1} J_1(x, p) = \frac{9}{100} x_0 + \frac{112}{100} x_1 + (\frac{7}{10} +
\frac{145}{100} p_0 + \frac{9}{100} p_1)$. -/
theorem stronglyMonotoneLQGNEP_pseudoGradient_one
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 2) :
    stronglyMonotoneLQGNEP.pseudoGradient x p 1 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        (9 / 100 : ℝ) * x 0 0 + (112 / 100 : ℝ) * x 1 0 +
          (7 / 10 + (145 / 100 : ℝ) * p 0 + (9 / 100 : ℝ) * p 1)) := by
  rw [ParametricGNEP.pseudoGradient_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let b : ℝ := (9 / 100 : ℝ) * x 0 0 + (7 / 10 + (145 / 100 : ℝ) * p 0 + (9 / 100 : ℝ) * p 1)
  have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 1 ↦
      stronglyMonotoneLQGNEP.cost 1 (combineProfile xi (opponentProfile x 1)) p) =
      fun xi ↦ (56 / 100 : ℝ) * (xi 0) ^ 2 + b * xi 0 + 0 := by
    ext xi
    simp only [stronglyMonotoneLQGNEP_cost_one, combineProfile_self, combineProfile_of_ne _ _ h01,
      opponentProfile_apply, b]
    ring
  rw [hfn, gradient_quad_1d]
  ext k
  fin_cases k
  simp only [b]
  ring

/-- `stronglyMonotoneLQGNEP` is a jointly convex parametric GNEP across $\mathcal{P} = [-1, 1]^2$.
-/
theorem stronglyMonotoneLQGNEP_isJointlyConvexGNEP :
    stronglyMonotoneLQGNEP.IsJointlyConvexGNEP := by
  rw [ParametricGNEP.isJointlyConvexGNEP_iff]
  refine ⟨fun p _ ↦ stronglyMonotoneLQGNEP.isClosed_and_convex_feasibleSet_of_convex_affine
    (stronglyMonotoneLQGNEP_convexOn_ineq p) (fun t ↦ Fin.elim0 t), fun p _ ↦ ?_⟩
  rw [Fin.forall_fin_two]
  refine ⟨fun xOpp ↦ ?_, fun xOpp ↦ ?_⟩
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    let b : ℝ := -(67 / 100 : ℝ) * xOpp ⟨1, h10⟩ 0 +
      (-84 / 100 - (13 / 10 : ℝ) * p 0 + (12 / 10 : ℝ) * p 1)
    have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 0 ↦
        stronglyMonotoneLQGNEP.cost 0 (combineProfile xi xOpp) p) =
        fun xi ↦ (995 / 1000 : ℝ) * (xi 0) ^ 2 + b * xi 0 + 0 := by
      ext xi
      simp only [stronglyMonotoneLQGNEP_cost_zero, combineProfile_self,
        combineProfile_of_ne _ _ h10, b]
      ring
    rw [hfn]
    exact ⟨convexOn_quad_1d (by norm_num) b 0,
      fun z ↦ (hasGradientAt_quad_1d (995 / 1000 : ℝ) b 0 z).differentiableAt⟩
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    let b : ℝ := (9 / 100 : ℝ) * xOpp ⟨0, h01⟩ 0 +
      (7 / 10 + (145 / 100 : ℝ) * p 0 + (9 / 100 : ℝ) * p 1)
    have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 1 ↦
        stronglyMonotoneLQGNEP.cost 1 (combineProfile xi xOpp) p) =
        fun xi ↦ (56 / 100 : ℝ) * (xi 0) ^ 2 + b * xi 0 + 0 := by
      ext xi
      simp only [stronglyMonotoneLQGNEP_cost_one, combineProfile_self,
        combineProfile_of_ne _ _ h01, b]
      ring
    rw [hfn]
    exact ⟨convexOn_quad_1d (by norm_num) b 0,
      fun z ↦ (hasGradientAt_quad_1d (56 / 100 : ℝ) b 0 z).differentiableAt⟩

/-- The origin $(0, 0)$ satisfies Slater's strict inequality condition for `stronglyMonotoneLQGNEP`
at every parameter $p \in [-1, 1]^2$. -/
theorem stronglyMonotoneLQGNEP_slater {p : ParamSpace 2}
    (hp : p ∈ stronglyMonotoneLQGNEP.paramSet) :
    ∀ j : Fin 9, stronglyMonotoneLQGNEP.ineqConstr 0 p j < 0 := by
  rcases stronglyMonotoneLQGNEP_mem_paramSet_iff.mp hp with ⟨hp0Lo, hp0Hi, hp1Lo, hp1Hi⟩
  intro j
  fin_cases j <;>
    simp [stronglyMonotoneLQGNEP, PiLp.toLp_apply] <;>
    linarith

/-- Nonemptiness of `stronglyMonotoneLQGNEP.feasibleSet p` for every $p \in [-1, 1]^2$. -/
theorem stronglyMonotoneLQGNEP_feasibleSet_nonempty {p : ParamSpace 2}
    (hp : p ∈ stronglyMonotoneLQGNEP.paramSet) :
    (stronglyMonotoneLQGNEP.feasibleSet p).Nonempty :=
  ⟨0, (ParametricGNEP.mem_feasibleSet_iff _).mpr
    ⟨fun j ↦ (stronglyMonotoneLQGNEP_slater hp j).le, fun t ↦ Fin.elim0 t⟩⟩

/-- Strong monotonicity with modulus $\alpha = 1$ of `stronglyMonotoneLQGNEP.pseudoGradient · p` on
the entire joint decision space $\mathbb{R}^2$ for every $p \in \mathbb{R}^2$. -/
theorem stronglyMonotoneLQGNEP_stronglyMonotone_univ (p : ParamSpace 2) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ 1
      (fun x ↦ stronglyMonotoneLQGNEP.pseudoGradient x p) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  rw [norm_sq_eq_sum, inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, stronglyMonotoneLQGNEP_pseudoGradient_zero,
    stronglyMonotoneLQGNEP_pseudoGradient_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    Fin.isValue, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  let d0 : ℝ := x 0 0 - y 0 0
  let d1 : ℝ := x 1 0 - y 1 0
  have hquad : 0 ≤ (99 * d0 - 29 * d1) ^ 2 + 347 * d1 ^ 2 := by positivity
  nlinarith

/-- Strong monotonicity with modulus $\alpha = 1$ of `stronglyMonotoneLQGNEP.pseudoGradient · p` on
the shared feasible set `stronglyMonotoneLQGNEP.feasibleSet p`. -/
theorem stronglyMonotoneLQGNEP_stronglyMonotone_feasibleSet (p : ParamSpace 2) :
    GameTheory.IsStronglyMonotoneOperatorOn (stronglyMonotoneLQGNEP.feasibleSet p) 1
      (fun x ↦ stronglyMonotoneLQGNEP.pseudoGradient x p) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  exact (GameTheory.isStronglyMonotoneOperatorOn_iff.mp
    (stronglyMonotoneLQGNEP_stronglyMonotone_univ p)) x (Set.mem_univ x) y (Set.mem_univ y)

/-- Monotonicity of `stronglyMonotoneLQGNEP.pseudoGradient · p` on
`stronglyMonotoneLQGNEP.feasibleSet p`. -/
theorem stronglyMonotoneLQGNEP_monotone_feasibleSet (p : ParamSpace 2) :
    GameTheory.IsMonotoneOperatorOn (stronglyMonotoneLQGNEP.feasibleSet p)
      (fun x ↦ stronglyMonotoneLQGNEP.pseudoGradient x p) :=
  (stronglyMonotoneLQGNEP_stronglyMonotone_feasibleSet p).isMonotoneOperatorOn zero_le_one

end StronglyMonotoneLQGNEP

/-! ### Non-Monotone Two-Agent Linear-Quadratic GNEP and Piecewise-Linear v-GNE -/

section NonMonotoneLQGNEP

/-- Two-agent coupled non-monotone linear-quadratic parametric GNEP on $\mathbb{R}^1 \times
\mathbb{R}^1$ over $\mathcal{P} = [-1, 1]$, with shared coupling constraint
$x_0 + x_1 \le p_0 - 3/10$ and box bounds $-1 \le x_0, x_1 \le 1$. -/
noncomputable def nonMonotoneLQGNEP : ParametricGNEP 2 (fun _ ↦ 1) 1 5 0 where
  cost i x p :=
    if i = 0 then
      (1 / 2 : ℝ) * (x 0 0) ^ 2 + 2 * x 1 0 * x 0 0 + 15 * x 0 0
    else
      (1 / 2 : ℝ) * (x 1 0) ^ 2 + 3 * x 0 0 * x 1 0 + (3 + (2 / 5 : ℝ) * p 0) * x 1 0
  ineqConstr x p :=
    WithLp.toLp 2
      ![x 0 0 + x 1 0 - (p 0 - 3 / 10),
        -1 - x 0 0,
        x 0 0 - 1,
        -1 - x 1 0,
        x 1 0 - 1]
  eqConstr _ _ := 0
  paramSet := {p | -1 ≤ p 0 ∧ p 0 ≤ 1}

/-- Definitional unfolding of `nonMonotoneLQGNEP`. -/
theorem nonMonotoneLQGNEP_def :
    nonMonotoneLQGNEP =
      { cost := fun i x p ↦
          if i = 0 then
            (1 / 2 : ℝ) * (x 0 0) ^ 2 + 2 * x 1 0 * x 0 0 + 15 * x 0 0
          else
            (1 / 2 : ℝ) * (x 1 0) ^ 2 + 3 * x 0 0 * x 1 0 + (3 + (2 / 5 : ℝ) * p 0) * x 1 0
        ineqConstr := fun x p ↦
          WithLp.toLp 2
            ![x 0 0 + x 1 0 - (p 0 - 3 / 10),
              -1 - x 0 0,
              x 0 0 - 1,
              -1 - x 1 0,
              x 1 0 - 1]
        eqConstr := fun _ _ ↦ 0
        paramSet := {p | -1 ≤ p 0 ∧ p 0 ≤ 1} } :=
  rfl

/-- Agent $0$'s cost function in `nonMonotoneLQGNEP`. -/
@[simp, grind =]
theorem nonMonotoneLQGNEP_cost_zero
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    nonMonotoneLQGNEP.cost 0 x p =
      (1 / 2 : ℝ) * (x 0 0) ^ 2 + 2 * x 1 0 * x 0 0 + 15 * x 0 0 :=
  rfl

/-- Agent $1$'s cost function in `nonMonotoneLQGNEP`. -/
@[simp, grind =]
theorem nonMonotoneLQGNEP_cost_one
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    nonMonotoneLQGNEP.cost 1 x p =
      (1 / 2 : ℝ) * (x 1 0) ^ 2 + 3 * x 0 0 * x 1 0 + (3 + (2 / 5 : ℝ) * p 0) * x 1 0 :=
  rfl

/-- Membership characterization for `nonMonotoneLQGNEP.paramSet`. -/
@[simp, grind =]
theorem nonMonotoneLQGNEP_mem_paramSet_iff {p : ParamSpace 1} :
    p ∈ nonMonotoneLQGNEP.paramSet ↔ -1 ≤ p 0 ∧ p 0 ≤ 1 :=
  Iff.rfl

/-- Continuous two-regime piecewise-linear variational GNE solution mapping
$x^\star(p) = (-1, 7/10 + p_0)$ for $p_0 \le -1/2$ and $x^\star(p) = (-1, -(2/5) p_0)$ for
$p_0 > -1/2$. -/
noncomputable def nonMonotoneLQSol (p : ParamSpace 1) : JointSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2
    ![WithLp.toLp 2 ![-1],
      WithLp.toLp 2 ![if p 0 ≤ -1 / 2 then 7 / 10 + p 0 else -(2 / 5 : ℝ) * p 0]]

/-- Definitional unfolding of `nonMonotoneLQSol`. -/
theorem nonMonotoneLQSol_def (p : ParamSpace 1) :
    nonMonotoneLQSol p =
      WithLp.toLp 2
        ![WithLp.toLp 2 ![-1],
          WithLp.toLp 2 ![if p 0 ≤ -1 / 2 then 7 / 10 + p 0 else -(2 / 5 : ℝ) * p 0]] :=
  rfl

/-- Agent $0$'s coordinate of `nonMonotoneLQSol p` equals $-1$. -/
@[simp, grind =]
theorem nonMonotoneLQSol_zero_apply (p : ParamSpace 1) : nonMonotoneLQSol p 0 0 = -1 :=
  rfl

/-- Agent $1$'s coordinate of `nonMonotoneLQSol p` equals $7/10 + p_0$ for $p_0 \le -1/2$ and
$-(2/5) p_0$ for $p_0 > -1/2$. -/
@[simp, grind =]
theorem nonMonotoneLQSol_one_apply (p : ParamSpace 1) :
    nonMonotoneLQSol p 1 0 = if p 0 ≤ -1 / 2 then 7 / 10 + p 0 else -(2 / 5 : ℝ) * p 0 :=
  rfl

/-- Agent $0$ block of `nonMonotoneLQGNEP.pseudoGradient x p`:
$\nabla_{x_0} J_0(x, p) = x_0 + 2 x_1 + 15$. -/
theorem nonMonotoneLQGNEP_pseudoGradient_zero
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    nonMonotoneLQGNEP.pseudoGradient x p 0 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 0 + 2 * x 1 0 + 15) := by
  rw [ParametricGNEP.pseudoGradient_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 0 ↦
      nonMonotoneLQGNEP.cost 0 (combineProfile xi (opponentProfile x 0)) p) =
      fun xi ↦ (1 / 2 : ℝ) * (xi 0) ^ 2 + (2 * x 1 0 + 15) * xi 0 + 0 := by
    ext xi
    simp only [nonMonotoneLQGNEP_cost_zero, combineProfile_self, combineProfile_of_ne _ _ h10,
      opponentProfile_apply]
    ring
  rw [hfn, gradient_quad_1d]
  ext k
  fin_cases k
  change (2 * (1 / 2 : ℝ)) * x 0 0 + (2 * x 1 0 + 15) = x 0 0 + 2 * x 1 0 + 15
  ring

/-- Agent $1$ block of `nonMonotoneLQGNEP.pseudoGradient x p`:
$\nabla_{x_1} J_1(x, p) = 3 x_0 + x_1 + 3 + \frac{2}{5} p_0$. -/
theorem nonMonotoneLQGNEP_pseudoGradient_one
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    nonMonotoneLQGNEP.pseudoGradient x p 1 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 * x 0 0 + x 1 0 + 3 + (2 / 5 : ℝ) * p 0) := by
  rw [ParametricGNEP.pseudoGradient_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 1 ↦
      nonMonotoneLQGNEP.cost 1 (combineProfile xi (opponentProfile x 1)) p) =
      fun xi ↦ (1 / 2 : ℝ) * (xi 0) ^ 2 + (3 * x 0 0 + 3 + (2 / 5 : ℝ) * p 0) * xi 0 + 0 := by
    ext xi
    simp only [nonMonotoneLQGNEP_cost_one, combineProfile_self, combineProfile_of_ne _ _ h01,
      opponentProfile_apply]
    ring
  rw [hfn, gradient_quad_1d]
  ext k
  fin_cases k
  change (2 * (1 / 2 : ℝ)) * x 1 0 + (3 * x 0 0 + 3 + (2 / 5 : ℝ) * p 0) =
    3 * x 0 0 + x 1 0 + 3 + (2 / 5 : ℝ) * p 0
  ring

/-- Exact quadratic form of the pseudo-gradient difference for `nonMonotoneLQGNEP`, governed by the
symmetric matrix $G_s = \begin{bmatrix} 1 & 5/2 \\ 5/2 & 1 \end{bmatrix}$:
$\langle F(x, p) - F(y, p), x - y \rangle = d_0^2 + 5 d_0 d_1 + d_1^2$. -/
theorem nonMonotoneLQGNEP_inner_pseudoGradient_sub
    (x y : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    inner ℝ (nonMonotoneLQGNEP.pseudoGradient x p - nonMonotoneLQGNEP.pseudoGradient y p)
        (x - y) =
      (x 0 0 - y 0 0) ^ 2 + 5 * (x 0 0 - y 0 0) * (x 1 0 - y 1 0) + (x 1 0 - y 1 0) ^ 2 := by
  rw [inner_eq_sum, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, nonMonotoneLQGNEP_pseudoGradient_zero,
    nonMonotoneLQGNEP_pseudoGradient_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_one, Fin.isValue]
  ring

/-- Eigenvector $(1, 1)$ corresponding to the positive eigenvalue $7/2 = 3.5$ of the symmetric
pseudo-gradient Jacobian $G_s$. -/
noncomputable def nonMonotonePosEigenvec : JointSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![1]]

/-- Definitional unfolding of `nonMonotonePosEigenvec`. -/
theorem nonMonotonePosEigenvec_def :
    nonMonotonePosEigenvec = WithLp.toLp 2 ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![1]] :=
  rfl

/-- Eigenvector $(1, -1)$ corresponding to the negative eigenvalue $-3/2 = -1.5$ of the symmetric
pseudo-gradient Jacobian $G_s$. -/
noncomputable def nonMonotoneNegEigenvec : JointSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]

/-- Definitional unfolding of `nonMonotoneNegEigenvec`. -/
theorem nonMonotoneNegEigenvec_def :
    nonMonotoneNegEigenvec = WithLp.toLp 2 ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]] :=
  rfl

/-- Positive-eigenvalue Rayleigh identity along `nonMonotonePosEigenvec`: the symmetric quadratic
form evaluates to $(7/2) \|v_+\|^2$ (eigenvalue $3.5$). -/
theorem nonMonotoneLQGNEP_rayleigh_posEigenvec
    (y : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    inner ℝ
        (nonMonotoneLQGNEP.pseudoGradient (y + nonMonotonePosEigenvec) p -
          nonMonotoneLQGNEP.pseudoGradient y p)
        nonMonotonePosEigenvec =
      (7 / 2 : ℝ) * ‖nonMonotonePosEigenvec‖ ^ 2 := by
  have hsub : y + nonMonotonePosEigenvec - y = nonMonotonePosEigenvec := by abel
  have hquad := nonMonotoneLQGNEP_inner_pseudoGradient_sub (y + nonMonotonePosEigenvec) y p
  rw [hsub] at hquad
  rw [hquad, norm_sq_eq_sum, Fin.sum_univ_two]
  simp [nonMonotonePosEigenvec, EuclideanSpace.real_norm_sq_eq]
  norm_num

/-- Negative-eigenvalue Rayleigh identity along `nonMonotoneNegEigenvec`: the symmetric quadratic
form evaluates to $(-3/2) \|v_-\|^2$ (eigenvalue $-1.5$). -/
theorem nonMonotoneLQGNEP_rayleigh_negEigenvec
    (y : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    inner ℝ
        (nonMonotoneLQGNEP.pseudoGradient (y + nonMonotoneNegEigenvec) p -
          nonMonotoneLQGNEP.pseudoGradient y p)
        nonMonotoneNegEigenvec =
      (-3 / 2 : ℝ) * ‖nonMonotoneNegEigenvec‖ ^ 2 := by
  have hsub : y + nonMonotoneNegEigenvec - y = nonMonotoneNegEigenvec := by abel
  have hquad := nonMonotoneLQGNEP_inner_pseudoGradient_sub (y + nonMonotoneNegEigenvec) y p
  rw [hsub] at hquad
  rw [hquad, norm_sq_eq_sum, Fin.sum_univ_two]
  simp [nonMonotoneNegEigenvec, EuclideanSpace.real_norm_sq_eq]
  norm_num

/-- For every parameter $p \in [-1, 1]$, the pseudo-gradient of `nonMonotoneLQGNEP` is strictly
non-monotone on the shared feasible set `nonMonotoneLQGNEP.feasibleSet p`, witnessed by the
feasible points $(-9/10, -8/10)$ and $(-8/10, -9/10)$. -/
theorem nonMonotoneLQGNEP_not_monotone {p : ParamSpace 1}
    (hp : p ∈ nonMonotoneLQGNEP.paramSet) :
    ¬ GameTheory.IsMonotoneOperatorOn (nonMonotoneLQGNEP.feasibleSet p)
        (fun x ↦ nonMonotoneLQGNEP.pseudoGradient x p) := by
  intro hMono
  rcases nonMonotoneLQGNEP_mem_paramSet_iff.mp hp with ⟨hpLo, _⟩
  let x : JointSpace (fun _ : Fin 2 ↦ 1) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![-9 / 10], WithLp.toLp 2 ![-8 / 10]]
  let y : JointSpace (fun _ : Fin 2 ↦ 1) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![-8 / 10], WithLp.toLp 2 ![-9 / 10]]
  have hx : x ∈ nonMonotoneLQGNEP.feasibleSet p := by
    rw [ParametricGNEP.mem_feasibleSet_iff]
    refine ⟨fun j ↦ ?_, fun t ↦ Fin.elim0 t⟩
    fin_cases j <;> simp [x, nonMonotoneLQGNEP, PiLp.toLp_apply] <;> linarith
  have hy : y ∈ nonMonotoneLQGNEP.feasibleSet p := by
    rw [ParametricGNEP.mem_feasibleSet_iff]
    refine ⟨fun j ↦ ?_, fun t ↦ Fin.elim0 t⟩
    fin_cases j <;> simp [y, nonMonotoneLQGNEP, PiLp.toLp_apply] <;> linarith
  have hm := (GameTheory.isMonotoneOperatorOn_iff.mp hMono) x hx y hy
  rw [nonMonotoneLQGNEP_inner_pseudoGradient_sub] at hm
  simp only [x, y, PiLp.toLp_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  norm_num at hm

private theorem nonMonotoneLQGNEP_convexOn_ineq (p : ParamSpace 1) (j : Fin 5) :
    ConvexOn ℝ Set.univ (fun x ↦ nonMonotoneLQGNEP.ineqConstr x p j) := by
  fin_cases j
  · simpa [nonMonotoneLQGNEP, sub_eq_add_neg] using
      convexOn_affine_2d 1 1 (-(p 0 - 3 / 10))
  · have hEq : (fun x : JointSpace (fun _ : Fin 2 ↦ 1) ↦ -1 - x 0 0) =
        fun x ↦ (-1 : ℝ) * x 0 0 + 0 * x 1 0 + (-1) := by ext x; ring
    simpa [nonMonotoneLQGNEP, hEq] using convexOn_affine_2d (-1) 0 (-1)
  · have hEq : (fun x : JointSpace (fun _ : Fin 2 ↦ 1) ↦ x 0 0 - 1) =
        fun x ↦ (1 : ℝ) * x 0 0 + 0 * x 1 0 + (-1) := by ext x; ring
    simpa [nonMonotoneLQGNEP, hEq] using convexOn_affine_2d 1 0 (-1)
  · have hEq : (fun x : JointSpace (fun _ : Fin 2 ↦ 1) ↦ -1 - x 1 0) =
        fun x ↦ (0 : ℝ) * x 0 0 + (-1 : ℝ) * x 1 0 + (-1) := by ext x; ring
    simpa [nonMonotoneLQGNEP, hEq] using convexOn_affine_2d 0 (-1) (-1)
  · have hEq : (fun x : JointSpace (fun _ : Fin 2 ↦ 1) ↦ x 1 0 - 1) =
        fun x ↦ (0 : ℝ) * x 0 0 + (1 : ℝ) * x 1 0 + (-1) := by ext x; ring
    simpa [nonMonotoneLQGNEP, hEq] using convexOn_affine_2d 0 1 (-1)

/-- `nonMonotoneLQGNEP` is a jointly convex parametric GNEP across $\mathcal{P} = [-1, 1]$. -/
theorem nonMonotoneLQGNEP_isJointlyConvexGNEP :
    nonMonotoneLQGNEP.IsJointlyConvexGNEP := by
  rw [ParametricGNEP.isJointlyConvexGNEP_iff]
  refine ⟨fun p _ ↦ nonMonotoneLQGNEP.isClosed_and_convex_feasibleSet_of_convex_affine
    (nonMonotoneLQGNEP_convexOn_ineq p) (fun t ↦ Fin.elim0 t), fun p _ ↦ ?_⟩
  rw [Fin.forall_fin_two]
  refine ⟨fun xOpp ↦ ?_, fun xOpp ↦ ?_⟩
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    let b : ℝ := 2 * xOpp ⟨1, h10⟩ 0 + 15
    have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 0 ↦
        nonMonotoneLQGNEP.cost 0 (combineProfile xi xOpp) p) =
        fun xi ↦ (1 / 2 : ℝ) * (xi 0) ^ 2 + b * xi 0 + 0 := by
      ext xi
      simp only [nonMonotoneLQGNEP_cost_zero, combineProfile_self,
        combineProfile_of_ne _ _ h10, b]
      ring
    rw [hfn]
    exact ⟨convexOn_quad_1d (by norm_num) b 0,
      fun z ↦ (hasGradientAt_quad_1d (1 / 2 : ℝ) b 0 z).differentiableAt⟩
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    let b : ℝ := 3 * xOpp ⟨0, h01⟩ 0 + 3 + (2 / 5 : ℝ) * p 0
    have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 1 ↦
        nonMonotoneLQGNEP.cost 1 (combineProfile xi xOpp) p) =
        fun xi ↦ (1 / 2 : ℝ) * (xi 0) ^ 2 + b * xi 0 + 0 := by
      ext xi
      simp only [nonMonotoneLQGNEP_cost_one, combineProfile_self,
        combineProfile_of_ne _ _ h01, b]
      ring
    rw [hfn]
    exact ⟨convexOn_quad_1d (by norm_num) b 0,
      fun z ↦ (hasGradientAt_quad_1d (1 / 2 : ℝ) b 0 z).differentiableAt⟩

/-- The piecewise-linear mapping `nonMonotoneLQSol` is a parametric variational GNE of
`nonMonotoneLQGNEP` across $\mathcal{P} = [-1, 1]$. -/
theorem nonMonotoneLQGNEP_isParametricVGNE :
    nonMonotoneLQGNEP.IsParametricVGNE nonMonotoneLQSol := by
  rw [ParametricGNEP.isParametricVGNE_iff]
  intro p hp
  rcases nonMonotoneLQGNEP_mem_paramSet_iff.mp hp with ⟨hpLo, hpHi⟩
  rw [ParametricGNEP.isVGNE_iff]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [ParametricGNEP.mem_feasibleSet_iff]
    refine ⟨fun j ↦ ?_, fun t ↦ Fin.elim0 t⟩
    fin_cases j <;>
      simp [nonMonotoneLQGNEP, nonMonotoneLQSol] <;>
      split_ifs <;>
      linarith
  · have hyIneq := ((ParametricGNEP.mem_feasibleSet_iff _).mp hy).1
    have hyCpl : y 0 0 + y 1 0 ≤ p 0 - 3 / 10 := by
      have h0 := hyIneq 0
      simp [nonMonotoneLQGNEP] at h0
      linarith
    have hy0Lo : -1 ≤ y 0 0 := by
      have h1 := hyIneq 1
      simp [nonMonotoneLQGNEP] at h1
      linarith
    rw [inner_eq_sum, Fin.sum_univ_two, nonMonotoneLQGNEP_pseudoGradient_zero,
      nonMonotoneLQGNEP_pseudoGradient_one]
    simp only [PiLp.sub_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_one, Fin.isValue, nonMonotoneLQSol_zero_apply, nonMonotoneLQSol_one_apply]
    split_ifs with hcase
    · nlinarith
    · push Not at hcase
      nlinarith

private noncomputable def nonMonotoneLQGradFormula
    (xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1) : JointSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then WithLp.toLp 2 (fun _ : Fin 1 ↦ xp.1 0 0 + 2 * xp.1 1 0 + 15)
    else WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 * xp.1 0 0 + xp.1 1 0 + 3 + (2 / 5 : ℝ) * xp.2 0)

private theorem nonMonotoneLQGNEP_pseudoGradient_eq :
    (fun xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1 ↦
      nonMonotoneLQGNEP.pseudoGradient xp.1 xp.2) = nonMonotoneLQGradFormula := by
  ext xp i k
  fin_cases i
  · change (nonMonotoneLQGNEP.pseudoGradient xp.1 xp.2 0) k = _
    rw [nonMonotoneLQGNEP_pseudoGradient_zero]
    rfl
  · change (nonMonotoneLQGNEP.pseudoGradient xp.1 xp.2 1) k = _
    rw [nonMonotoneLQGNEP_pseudoGradient_one]
    rfl

/-- `nonMonotoneLQGNEP` satisfies uniform strong variational stability across $\mathcal{P} =
[-1, 1]$ with modulus $\nu = 1$ around `nonMonotoneLQSol`. -/
theorem nonMonotoneLQGNEP_isUniformlySVS :
    nonMonotoneLQGNEP.IsUniformlySVSGNEP 1 nonMonotoneLQSol := by
  rw [ParametricGNEP.isUniformlySVSGNEP_iff]
  refine ⟨nonMonotoneLQGNEP_isJointlyConvexGNEP, one_pos, nonMonotoneLQGNEP_isParametricVGNE,
    ?_, ?_⟩
  · rw [nonMonotoneLQGNEP_pseudoGradient_eq]
    refine ((PiLp.continuous_toLp 2 (fun i : Fin 2 ↦ AgentSpace (fun _ ↦ 1) i)).comp
      (continuous_pi ?_)).continuousOn
    rw [Fin.forall_fin_two]
    have cx0 : Continuous (fun xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1 ↦ xp.1 0 0) :=
      (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
    have cx1 : Continuous (fun xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1 ↦ xp.1 1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)
    have cp0 : Continuous (fun xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1 ↦ xp.2 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    exact ⟨(PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ ↦ (cx0.add (continuous_const.mul cx1)).add continuous_const),
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ ↦
          (((continuous_const.mul cx0).add cx1).add continuous_const).add
            (continuous_const.mul cp0))⟩
  · intro p hp
    rcases nonMonotoneLQGNEP_mem_paramSet_iff.mp hp with ⟨hpLo, hpHi⟩
    rw [isStronglyVariationallyStableAt_iff]
    refine ⟨one_pos, fun x hx ↦ ?_⟩
    have hxIneq := ((ParametricGNEP.mem_feasibleSet_iff _).mp hx).1
    have hxCpl : x 0 0 + x 1 0 ≤ p 0 - 3 / 10 := by
      have h0 := hxIneq 0
      simp [nonMonotoneLQGNEP] at h0
      linarith
    have hx0Lo : -1 ≤ x 0 0 := by
      have h1 := hxIneq 1
      simp [nonMonotoneLQGNEP] at h1
      linarith
    have hx1Lo : -1 ≤ x 1 0 := by
      have h3 := hxIneq 3
      simp [nonMonotoneLQGNEP] at h3
      linarith
    rw [norm_sq_eq_sum, inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two,
      nonMonotoneLQGNEP_pseudoGradient_zero, nonMonotoneLQGNEP_pseudoGradient_one]
    simp only [PiLp.sub_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Fin.isValue,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      nonMonotoneLQSol_zero_apply, nonMonotoneLQSol_one_apply]
    split_ifs with hcase
    · nlinarith [sq_nonneg (x 0 0 - -1), sq_nonneg (x 1 0 - (7 / 10 + p 0))]
    · push Not at hcase
      nlinarith [sq_nonneg (x 0 0 - -1), sq_nonneg (x 1 0 - -(2 / 5 : ℝ) * p 0)]

/-- Slater's strict constraint qualification holds across `nonMonotoneLQGNEP.paramSet` at the
strictly feasible point $(-9/10, -9/10)$. -/
theorem nonMonotoneLQGNEP_slater {p : ParamSpace 1} (hp : p ∈ nonMonotoneLQGNEP.paramSet) :
    ∃ xBar : JointSpace (fun _ : Fin 2 ↦ 1),
      ∀ j : Fin 5, nonMonotoneLQGNEP.ineqConstr xBar p j < 0 := by
  rcases nonMonotoneLQGNEP_mem_paramSet_iff.mp hp with ⟨hpLo, _⟩
  refine ⟨WithLp.toLp 2 ![WithLp.toLp 2 ![-9 / 10], WithLp.toLp 2 ![-9 / 10]], fun j ↦ ?_⟩
  fin_cases j <;> simp [nonMonotoneLQGNEP, PiLp.toLp_apply] <;> linarith

/-- Parametric Lipschitz continuity of the five inequality constraints of `nonMonotoneLQGNEP` with
state-independent moduli $L_0 = 1$ and $L_1 = L_2 = L_3 = L_4 = 0$. -/
theorem nonMonotoneLQGNEP_lipschitz_ineqConstr :
    ∃ L : Fin 5 → JointSpace (fun _ : Fin 2 ↦ 1) → ℝ,
      (∀ j, Continuous (L j)) ∧
        ∀ x, ∀ p ∈ nonMonotoneLQGNEP.paramSet, ∀ q ∈ nonMonotoneLQGNEP.paramSet, ∀ j,
          |nonMonotoneLQGNEP.ineqConstr x p j - nonMonotoneLQGNEP.ineqConstr x q j| ≤
            L j x * ‖p - q‖ := by
  refine ⟨fun j _ ↦ if j = 0 then 1 else 0, fun j ↦ continuous_const, fun x p _ q _ j ↦ ?_⟩
  have hqp : |q 0 - p 0| ≤ ‖p - q‖ := by
    rw [abs_sub_comm]
    exact abs_coord_zero_le_norm p q
  fin_cases j
  · have hdiff : nonMonotoneLQGNEP.ineqConstr x p 0 - nonMonotoneLQGNEP.ineqConstr x q 0 =
        q 0 - p 0 := by
      simp only [nonMonotoneLQGNEP, PiLp.toLp_apply, Fin.isValue, Matrix.cons_val_zero]
      ring
    simpa [hdiff] using hqp
  · simp [nonMonotoneLQGNEP, PiLp.toLp_apply]
  · simp [nonMonotoneLQGNEP, PiLp.toLp_apply]
  · simp [nonMonotoneLQGNEP, PiLp.toLp_apply]
  · simp [nonMonotoneLQGNEP, PiLp.toLp_apply]

/-- Verification of local Lipschitz feasible-projection residuals for `nonMonotoneLQGNEP` via the
Slater and parametric Lipschitz sufficient condition (`isLocallyLipschitzFeasibleProj_of_slater` and
`isLocallyLipschitzFeasibleProj_of_slater_auto`). -/
theorem nonMonotoneLQGNEP_isLocallyLipschitzFeasibleProj :
    nonMonotoneLQGNEP.IsLocallyLipschitzFeasibleProj nonMonotoneLQSol :=
  nonMonotoneLQGNEP.isLocallyLipschitzFeasibleProj_of_slater
    nonMonotoneLQGNEP_isUniformlySVS
    (nonMonotoneLQGNEP.exists_bounded_feasible_of_slater_lipschitz
      nonMonotoneLQGNEP_lipschitz_ineqConstr fun _ hp ↦ nonMonotoneLQGNEP_slater hp)
    (fun p _ ↦ nonMonotoneLQGNEP_convexOn_ineq p)
    nonMonotoneLQGNEP_lipschitz_ineqConstr
    (fun _ hp ↦ nonMonotoneLQGNEP_slater hp)

/-- Streamlined verification of `IsLocallyLipschitzFeasibleProj` via
`ParametricGNEP.isLocallyLipschitzFeasibleProj_of_slater_auto`. -/
theorem nonMonotoneLQGNEP_isLocallyLipschitzFeasibleProj_auto :
    nonMonotoneLQGNEP.IsLocallyLipschitzFeasibleProj nonMonotoneLQSol :=
  nonMonotoneLQGNEP.isLocallyLipschitzFeasibleProj_of_slater_auto
    nonMonotoneLQGNEP_isUniformlySVS
    (fun p _ ↦ nonMonotoneLQGNEP_convexOn_ineq p)
    nonMonotoneLQGNEP_lipschitz_ineqConstr
    (fun _ hp ↦ nonMonotoneLQGNEP_slater hp)

/-- Verification of parametric projection continuity for `nonMonotoneLQGNEP` via Slater's
condition (`ParametricGNEP.isContinuousParametricProj_of_slater`). -/
theorem nonMonotoneLQGNEP_isContinuousParametricProj :
    nonMonotoneLQGNEP.IsContinuousParametricProj :=
  nonMonotoneLQGNEP.isContinuousParametricProj_of_slater
    (fun p _ ↦ nonMonotoneLQGNEP_convexOn_ineq p)
    nonMonotoneLQGNEP_lipschitz_ineqConstr
    (fun _ hp ↦ nonMonotoneLQGNEP_slater hp)

/-- Continuity of `nonMonotoneLQSol` across $\mathcal{P} = [-1, 1]$, deduced directly from the
general sensitivity theorem `ParametricGNEP.continuousOn_vGNE_of_assumptions`. -/
theorem nonMonotoneLQGNEP_continuousOn_sol :
    ContinuousOn nonMonotoneLQSol nonMonotoneLQGNEP.paramSet :=
  nonMonotoneLQGNEP.continuousOn_vGNE_of_assumptions
    nonMonotoneLQGNEP_isUniformlySVS
    nonMonotoneLQGNEP_isLocallyLipschitzFeasibleProj
    nonMonotoneLQGNEP_isContinuousParametricProj

/-- `nonMonotoneLQSol` is a parametric generalized Nash equilibrium of `nonMonotoneLQGNEP` across
$\mathcal{P} = [-1, 1]$. -/
theorem nonMonotoneLQGNEP_isParametricGNE :
    nonMonotoneLQGNEP.IsParametricGNE nonMonotoneLQSol :=
  nonMonotoneLQGNEP_isUniformlySVS.isParametricGNE

/-- Exact uniqueness characterization of variational GNEs of `nonMonotoneLQGNEP`: at every
parameter $p \in [-1, 1]$, `nonMonotoneLQSol p` is the unique variational GNE. -/
theorem nonMonotoneLQGNEP_isVGNE_iff {p : ParamSpace 1} (hp : p ∈ nonMonotoneLQGNEP.paramSet)
    (y : JointSpace (fun _ : Fin 2 ↦ 1)) :
    nonMonotoneLQGNEP.IsVGNE p y ↔ y = nonMonotoneLQSol p := by
  refine ⟨fun hy ↦ nonMonotoneLQGNEP_isUniformlySVS.unique_vGNE hp hy, ?_⟩
  rintro rfl
  exact (nonMonotoneLQGNEP.isParametricVGNE_iff.mp nonMonotoneLQGNEP_isParametricVGNE) p hp

/-- For every parameter $p \in [-1, 1]$, the Nikaido–Isoda gap of `nonMonotoneLQSol p` vanishes. -/
theorem nonMonotoneLQGNEP_nikaidoIsodaGap_eq_zero {p : ParamSpace 1}
    (hp : p ∈ nonMonotoneLQGNEP.paramSet) :
    nonMonotoneLQGNEP.nikaidoIsodaGap (nonMonotoneLQSol p) p = 0 :=
  ((nonMonotoneLQGNEP.isParametricGNE_iff.mp nonMonotoneLQGNEP_isParametricGNE) p
    hp).nikaidoIsodaGap_eq_zero

end NonMonotoneLQGNEP

/-! ### Nonlinear $N$-Agent Internet Switching GNEP -/

section InternetSwitchingGNEP

/-- Nonlinear $N$-agent internet switching parametric GNEP with minimum bandwidth threshold $\ell$
and shared link capacity parameter $p \in [N \ell, 2]$, individual congested-link cost
$J_i(x, p) = \frac{-x_i}{\sum_{j=1}^N x_j} \bigl(1 - \frac{\sum_{j=1}^N x_j}{p}\bigr)$, capacity
constraint $\sum_{j=1}^N x_j \le p$, and per-agent lower bounds $x_j \ge \ell$. -/
noncomputable def internetSwitchingGNEP (N : ℕ) (ℓ : ℝ) :
    ParametricGNEP N (fun _ ↦ 1) 1 (N + 1) 0 where
  cost i x p := (-x i 0 / ∑ j : Fin N, x j 0) * (1 - (∑ j : Fin N, x j 0) / p 0)
  ineqConstr x p :=
    WithLp.toLp 2 (Fin.cases ((∑ j : Fin N, x j 0) - p 0) (fun j : Fin N ↦ ℓ - x j 0))
  eqConstr _ _ := 0
  paramSet := {p | (N : ℝ) * ℓ ≤ p 0 ∧ p 0 ≤ 2}

/-- Definitional unfolding of `internetSwitchingGNEP`. -/
theorem internetSwitchingGNEP_def (N : ℕ) (ℓ : ℝ) :
    internetSwitchingGNEP N ℓ =
      { cost := fun i x p ↦ (-x i 0 / ∑ j : Fin N, x j 0) * (1 - (∑ j : Fin N, x j 0) / p 0)
        ineqConstr := fun x p ↦
          WithLp.toLp 2 (Fin.cases ((∑ j : Fin N, x j 0) - p 0) (fun j : Fin N ↦ ℓ - x j 0))
        eqConstr := fun _ _ ↦ 0
        paramSet := {p | (N : ℝ) * ℓ ≤ p 0 ∧ p 0 ≤ 2} } :=
  rfl

/-- Benchmark specialization of `internetSwitchingGNEP` with lower threshold $\ell = 1/100$. -/
noncomputable def internetSwitchingDefaultGNEP (N : ℕ) :
    ParametricGNEP N (fun _ ↦ 1) 1 (N + 1) 0 :=
  internetSwitchingGNEP N (1 / 100)

/-- Definitional unfolding of `internetSwitchingDefaultGNEP`. -/
theorem internetSwitchingDefaultGNEP_def (N : ℕ) :
    internetSwitchingDefaultGNEP N = internetSwitchingGNEP N (1 / 100) :=
  rfl

/-- Cost evaluation formula for `internetSwitchingGNEP`. -/
@[simp, grind =]
theorem internetSwitchingGNEP_cost_apply {N : ℕ} (ℓ : ℝ) (i : Fin N)
    (x : JointSpace (fun _ : Fin N ↦ 1)) (p : ParamSpace 1) :
    (internetSwitchingGNEP N ℓ).cost i x p =
      (-x i 0 / ∑ j : Fin N, x j 0) * (1 - (∑ j : Fin N, x j 0) / p 0) :=
  rfl

/-- Membership characterization for `(internetSwitchingGNEP N ℓ).paramSet`. -/
@[simp, grind =]
theorem internetSwitchingGNEP_mem_paramSet_iff {N : ℕ} {ℓ : ℝ} {p : ParamSpace 1} :
    p ∈ (internetSwitchingGNEP N ℓ).paramSet ↔ (N : ℝ) * ℓ ≤ p 0 ∧ p 0 ≤ 2 :=
  Iff.rfl

/-- Explicit characterization of the shared feasible set `(internetSwitchingGNEP N ℓ).feasibleSet p`
by total capacity $\sum_j x_j \le p_0$ and individual thresholds $\ell \le x_j$. -/
theorem internetSwitchingGNEP_mem_feasibleSet_iff {N : ℕ} {ℓ : ℝ} {p : ParamSpace 1}
    {x : JointSpace (fun _ : Fin N ↦ 1)} :
    x ∈ (internetSwitchingGNEP N ℓ).feasibleSet p ↔
      (∑ j : Fin N, x j 0) ≤ p 0 ∧ ∀ j : Fin N, ℓ ≤ x j 0 := by
  rw [ParametricGNEP.mem_feasibleSet_iff]
  constructor
  · rintro ⟨hineq, _⟩
    have h0 := hineq 0
    simp only [internetSwitchingGNEP, PiLp.toLp_apply, Fin.cases_zero] at h0
    refine ⟨by linarith, fun j ↦ ?_⟩
    have hj := hineq j.succ
    simp only [internetSwitchingGNEP, PiLp.toLp_apply, Fin.cases_succ] at hj
    linarith
  · rintro ⟨hcap, hlo⟩
    refine ⟨?_, fun t ↦ Fin.elim0 t⟩
    rw [Fin.forall_fin_succ]
    refine ⟨?_, fun j ↦ ?_⟩
    · simp only [internetSwitchingGNEP, PiLp.toLp_apply, Fin.cases_zero]
      linarith
    · simp only [internetSwitchingGNEP, PiLp.toLp_apply, Fin.cases_succ]
      linarith [hlo j]

/-- Aggregate decision sum $a_i = \sum_{j \neq i} x_j$ of all opponents of agent $i$ in the
internet switching game. -/
def internetOpponentSum {N : ℕ} {i : Fin N} (xOpp : OpponentSpace (fun _ : Fin N ↦ 1) i) : ℝ :=
  ∑ j : {j : Fin N // j ≠ i}, xOpp j 0

/-- Definitional unfolding of `internetOpponentSum`. -/
theorem internetOpponentSum_def {N : ℕ} {i : Fin N}
    (xOpp : OpponentSpace (fun _ : Fin N ↦ 1) i) :
    internetOpponentSum xOpp = ∑ j : {j : Fin N // j ≠ i}, xOpp j 0 :=
  rfl

/-- Total traffic of `combineProfile xi xOpp` splits into `xi 0 + internetOpponentSum xOpp`. -/
theorem sum_combineProfile_eq_add_internetOpponentSum {N : ℕ} {i : Fin N}
    (xi : AgentSpace (fun _ : Fin N ↦ 1) i) (xOpp : OpponentSpace (fun _ : Fin N ↦ 1) i) :
    (∑ j : Fin N, combineProfile xi xOpp j 0) = xi 0 + internetOpponentSum xOpp := by
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j : Fin N ↦ combineProfile xi xOpp j 0) i,
    combineProfile_self, internetOpponentSum_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [combineProfile_of_ne _ _ j.2]

private theorem sum_subtype_ne_const {N : ℕ} (i : Fin N) (c : ℝ) :
    (∑ _ : {j : Fin N // j ≠ i}, c) = ((N : ℝ) - 1) * c := by
  have htot : (∑ _ : Fin N, c) = c + ∑ _ : {j : Fin N // j ≠ i}, c :=
    Fintype.sum_eq_add_sum_subtype_ne (fun _ : Fin N ↦ c) i
  have huniv : (∑ _ : Fin N, c) = (N : ℝ) * c := by simp
  linarith

/-- Nonemptiness of agent $i$'s unilateral feasible set in `internetSwitchingGNEP N ℓ` holds if and
only if every opponent satisfies $x_j \ge \ell$ and $a_i \le p_0 - \ell$. -/
theorem internetSwitchingGNEP_agentFeasibleSet_nonempty_iff {N : ℕ} {ℓ : ℝ} {i : Fin N}
    {xOpp : OpponentSpace (fun _ : Fin N ↦ 1) i} {p : ParamSpace 1} :
    ((internetSwitchingGNEP N ℓ).agentFeasibleSet i xOpp p).Nonempty ↔
      (∀ j, ℓ ≤ xOpp j 0) ∧ internetOpponentSum xOpp ≤ p 0 - ℓ := by
  constructor
  · rintro ⟨xi, hxi⟩
    rw [ParametricGNEP.mem_agentFeasibleSet_iff, internetSwitchingGNEP_mem_feasibleSet_iff,
      sum_combineProfile_eq_add_internetOpponentSum] at hxi
    rcases hxi with ⟨hcap, hlo⟩
    have hxi_lo : ℓ ≤ xi 0 := by simpa [combineProfile_self] using hlo i
    refine ⟨fun j ↦ ?_, by linarith⟩
    simpa [combineProfile_of_ne _ _ j.2] using hlo j.1
  · rintro ⟨hOpp, hSum⟩
    refine ⟨WithLp.toLp 2 ![ℓ], ?_⟩
    rw [ParametricGNEP.mem_agentFeasibleSet_iff, internetSwitchingGNEP_mem_feasibleSet_iff,
      sum_combineProfile_eq_add_internetOpponentSum]
    refine ⟨?_, fun j ↦ ?_⟩
    · simp only [Fin.isValue, Matrix.cons_val_zero]
      linarith
    · by_cases hj : j = i
      · subst hj
        simp [combineProfile_self]
      · simpa [combineProfile_of_ne _ _ hj] using hOpp ⟨j, hj⟩

/-- Lower bound $((N : \mathbb{R}) - 1) \ell \le a_i$ when all opponents satisfy $x_j \ge \ell$. -/
theorem internetOpponentSum_ge_mul_ell {N : ℕ} {ℓ : ℝ} {i : Fin N}
    {xOpp : OpponentSpace (fun _ : Fin N ↦ 1) i} (hOpp : ∀ j, ℓ ≤ xOpp j 0) :
    ((N : ℝ) - 1) * ℓ ≤ internetOpponentSum xOpp := by
  rw [internetOpponentSum_def, ← sum_subtype_ne_const i ℓ]
  exact Finset.sum_le_sum fun j _ ↦ hOpp j

/-- For $N \ge 2$ and $\ell > 0$, whenever `(xOpp, p)` admits a feasible unilateral action, the
opponent aggregate satisfies $0 < a_i < p_0$ (hence $0 < p_0$). -/
theorem internetOpponentSum_pos_and_lt {N : ℕ} {ℓ : ℝ} (hN : 2 ≤ N) (hℓ : 0 < ℓ) {i : Fin N}
    {xOpp : OpponentSpace (fun _ : Fin N ↦ 1) i} {p : ParamSpace 1}
    (hOpp : ∀ j, ℓ ≤ xOpp j 0) (hSum : internetOpponentSum xOpp ≤ p 0 - ℓ) :
    0 < internetOpponentSum xOpp ∧ internetOpponentSum xOpp < p 0 ∧ 0 < p 0 := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_ge_one : (1 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have ha_ge : ℓ ≤ internetOpponentSum xOpp := by
    have hmul : 1 * ℓ ≤ ((N : ℝ) - 1) * ℓ := mul_le_mul_of_nonneg_right hN1_ge_one hℓ.le
    linarith [internetOpponentSum_ge_mul_ell hOpp]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Interval characterization of agent $i$'s unilateral feasible set when opponents satisfy
$x_j \ge \ell$: $x_i$ is unilaterally feasible if and only if $\ell \le x_i \le p_0 - a_i$. -/
theorem internetSwitchingGNEP_mem_agentFeasibleSet_iff {N : ℕ} {ℓ : ℝ} {i : Fin N}
    {xOpp : OpponentSpace (fun _ : Fin N ↦ 1) i} {p : ParamSpace 1}
    (hOpp : ∀ j, ℓ ≤ xOpp j 0) {xi : AgentSpace (fun _ : Fin N ↦ 1) i} :
    xi ∈ (internetSwitchingGNEP N ℓ).agentFeasibleSet i xOpp p ↔
      ℓ ≤ xi 0 ∧ xi 0 ≤ p 0 - internetOpponentSum xOpp := by
  rw [ParametricGNEP.mem_agentFeasibleSet_iff, internetSwitchingGNEP_mem_feasibleSet_iff,
    sum_combineProfile_eq_add_internetOpponentSum]
  constructor
  · rintro ⟨hcap, hlo⟩
    exact ⟨by simpa [combineProfile_self] using hlo i, by linarith⟩
  · rintro ⟨hxiLo, hxiHi⟩
    refine ⟨by linarith, fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj
      simpa [combineProfile_self] using hxiLo
    · simpa [combineProfile_of_ne _ _ hj] using hOpp ⟨j, hj⟩

/-- Algebraic decomposition of agent $i$'s unilateral objective in `internetSwitchingGNEP`: whenever
$x_i + a_i \ne 0$ and $p_0 \ne 0$, $J_i(x_i, x_{-i}, p) = -\frac{x_i}{x_i + a_i} + \frac{x_i}{p_0}$.
-/
theorem internetSwitchingGNEP_cost_combineProfile_eq {N : ℕ} (ℓ : ℝ) {i : Fin N}
    (xi : AgentSpace (fun _ : Fin N ↦ 1) i) (xOpp : OpponentSpace (fun _ : Fin N ↦ 1) i)
    (p : ParamSpace 1) (hs : xi 0 + internetOpponentSum xOpp ≠ 0) (hp : p 0 ≠ 0) :
    (internetSwitchingGNEP N ℓ).cost i (combineProfile xi xOpp) p =
      -xi 0 / (xi 0 + internetOpponentSum xOpp) + xi 0 / p 0 := by
  rw [internetSwitchingGNEP_cost_apply, sum_combineProfile_eq_add_internetOpponentSum,
    combineProfile_self]
  field_simp [hs, hp]
  ring

/-- Exact first derivative of the decomposed unilateral internet-switching cost
$s \mapsto -s / (s + a) + s / p_0$ at any $t > -a$:
$\frac{\partial J_i}{\partial x_i}(t) = -\frac{a}{(t + a)^2} + \frac{1}{p_0}$. -/
theorem internetSwitching_hasDerivAt_first {a p₀ t : ℝ} (ht : -a < t) :
    HasDerivAt (fun s : ℝ ↦ -s / (s + a) + s / p₀) (-a / (t + a) ^ 2 + 1 / p₀) t := by
  have hta_ne : t + a ≠ 0 := by linarith
  have hnum : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
  have hden : HasDerivAt (fun s : ℝ ↦ s + a) 1 t := by
    simpa using (hasDerivAt_id' t).add_const a
  have hlin : HasDerivAt (fun s : ℝ ↦ s / p₀) (1 / p₀) t := (hasDerivAt_id' t).div_const p₀
  convert (hnum.fun_div hden hta_ne).add hlin using 1
  ring

/-- Exact second derivative of the decomposed unilateral internet-switching cost at any $t > -a$ for
$a > 0$, together with strict positivity $\frac{2 a}{(t + a)^3} > 0$. -/
theorem internetSwitching_hasDerivAt_second {a p₀ t : ℝ} (ha : 0 < a) (ht : -a < t) :
    HasDerivAt (fun s : ℝ ↦ -a / (s + a) ^ 2 + 1 / p₀) (2 * a / (t + a) ^ 3) t ∧
      0 < 2 * a / (t + a) ^ 3 := by
  have hta_pos : 0 < t + a := by linarith
  have hsq_ne : (t + a) ^ 2 ≠ 0 := pow_ne_zero 2 hta_pos.ne'
  have hconst : HasDerivAt (fun _ : ℝ ↦ -a) 0 t := hasDerivAt_const t (-a)
  have hden : HasDerivAt (fun s : ℝ ↦ (s + a) ^ 2) (2 * (t + a) * 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s + a) 1 t := by
      simpa using (hasDerivAt_id' t).add_const a
    convert h1.fun_pow 2 using 1
    ring
  refine ⟨?_, by positivity⟩
  convert (hconst.fun_div hden hsq_ne).add_const (1 / p₀) using 1
  field_simp [hta_pos.ne']
  ring

/-- Strict convexity of $t \mapsto -t / (t + a) + t / p_0$ on $(-a, \infty)$ for $a > 0$. -/
theorem internetSwitching_strictConvexOn_Ioi {a : ℝ} (ha : 0 < a) (p₀ : ℝ) :
    StrictConvexOn ℝ (Set.Ioi (-a)) (fun t : ℝ ↦ -t / (t + a) + t / p₀) := by
  refine ⟨convex_Ioi (-a), fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  rw [Set.mem_Ioi] at hx hy
  dsimp only [smul_eq_mul]
  have hx_pos : 0 < x + a := by linarith
  have hy_pos : 0 < y + a := by linarith
  have hcomb_pos : 0 < u * x + v * y + a := by
    have heq : u * x + v * y + a = u * (x + a) + v * (y + a) := by
      have hv_eq : v = 1 - u := by linarith
      rw [hv_eq]
      ring
    rw [heq]
    positivity
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hsq_pos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero hsub_ne
  by_cases hp : p₀ = 0
  · subst hp
    simp only [div_zero, add_zero]
    have hdiff : u * (-x / (x + a)) + v * (-y / (y + a)) -
        -(u * x + v * y) / (u * x + v * y + a) =
        a * u * v * (x - y) ^ 2 / ((x + a) * (y + a) * (u * x + v * y + a)) := by
      have hv_eq : v = 1 - u := by linarith
      field_simp [hx_pos.ne', hy_pos.ne', hcomb_pos.ne']
      rw [hv_eq]
      ring
    have hpos : 0 < a * u * v * (x - y) ^ 2 / ((x + a) * (y + a) * (u * x + v * y + a)) := by
      positivity
    linarith
  · have hdiff : u * (-x / (x + a) + x / p₀) + v * (-y / (y + a) + y / p₀) -
        (-(u * x + v * y) / (u * x + v * y + a) + (u * x + v * y) / p₀) =
        a * u * v * (x - y) ^ 2 / ((x + a) * (y + a) * (u * x + v * y + a)) := by
      have hv_eq : v = 1 - u := by linarith
      field_simp [hx_pos.ne', hy_pos.ne', hcomb_pos.ne', hp]
      rw [hv_eq]
      ring
    have hpos : 0 < a * u * v * (x - y) ^ 2 / ((x + a) * (y + a) * (u * x + v * y + a)) := by
      positivity
    linarith

/-- Strict convexity of the unilateral internet-switching objective on the feasible interval
$[\ell, p_0 - a]$ for $\ell > 0$ and $a > 0$. -/
theorem internetSwitching_strictConvexOn_Icc {ℓ a p₀ : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    StrictConvexOn ℝ (Set.Icc ℓ (p₀ - a)) (fun t : ℝ ↦ -t / (t + a) + t / p₀) := by
  refine (internetSwitching_strictConvexOn_Ioi ha p₀).subset ?_ (convex_Icc ℓ (p₀ - a))
  intro t ht
  rw [Set.mem_Ioi]
  linarith [ht.1]

/-- For $0 < a < p_0$, the unconstrained minimizer $\widehat{x} = \sqrt{p_0 a} - a$ satisfies the
strict upper capacity bound $\widehat{x} < p_0 - a$. -/
theorem internetSwitching_unconstrained_lt_upper {a p₀ : ℝ} (ha : 0 < a) (hap : a < p₀) :
    Real.sqrt (p₀ * a) - a < p₀ - a := by
  have hp₀ : 0 < p₀ := lt_trans ha hap
  have hmul : p₀ * a < p₀ ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (p₀ * a) < Real.sqrt (p₀ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hmul
  rw [Real.sqrt_sq hp₀.le] at hsqrt
  linarith

private theorem internetSwitching_scalar_strict_min {ℓ a p₀ t : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a)
    (hp₀ : 0 < p₀) (ht_lo : ℓ ≤ t)
    (hne : t ≠ max ℓ (Real.sqrt (p₀ * a) - a)) :
    -(max ℓ (Real.sqrt (p₀ * a) - a)) / (max ℓ (Real.sqrt (p₀ * a) - a) + a) +
        max ℓ (Real.sqrt (p₀ * a) - a) / p₀ <
      -t / (t + a) + t / p₀ := by
  let s : ℝ := max ℓ (Real.sqrt (p₀ * a) - a)
  change -s / (s + a) + s / p₀ < -t / (t + a) + t / p₀
  have hs_lo : ℓ ≤ s := le_max_left _ _
  have ht_pos : 0 < t + a := by linarith
  have hs_pos : 0 < s + a := by linarith
  have hdiff : (-t / (t + a) + t / p₀) - (-s / (s + a) + s / p₀) =
      (t - s) * ((t + a) * (s + a) - p₀ * a) / (p₀ * (t + a) * (s + a)) := by
    field_simp [hp₀.ne', ht_pos.ne', hs_pos.ne']
    ring
  suffices hnum_pos : 0 < (t - s) * ((t + a) * (s + a) - p₀ * a) by
    have hquot_pos : 0 < (t - s) * ((t + a) * (s + a) - p₀ * a) / (p₀ * (t + a) * (s + a)) :=
      div_pos hnum_pos (by positivity)
    linarith
  rcases le_or_gt (Real.sqrt (p₀ * a) - a) ℓ with hcase | hcase
  · have hs_eq : s = ℓ := max_eq_left hcase
    have hne_ell : ℓ ≠ t := by
      intro hlt_eq
      exact hne (hlt_eq.symm.trans hs_eq.symm)
    have ht_gt : ℓ < t := lt_of_le_of_ne ht_lo hne_ell
    have hsqrt_le : Real.sqrt (p₀ * a) ≤ ℓ + a := by linarith
    have hpa_le : p₀ * a ≤ (ℓ + a) ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    have hprod_gt : (ℓ + a) ^ 2 < (t + a) * (s + a) := by
      rw [hs_eq, sq]
      exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have h1 : 0 < t - s := by rw [hs_eq]; linarith
    have h2 : 0 < (t + a) * (s + a) - p₀ * a := by linarith
    exact mul_pos h1 h2
  · have hs_eq : s = Real.sqrt (p₀ * a) - a := max_eq_right hcase.le
    have hsa_eq : s + a = Real.sqrt (p₀ * a) := by rw [hs_eq]; ring
    have hsa_sq : (s + a) ^ 2 = p₀ * a := by
      rw [hsa_eq, Real.sq_sqrt (by positivity)]
    have hfac : (t - s) * ((t + a) * (s + a) - p₀ * a) = (t - s) ^ 2 * (s + a) := by
      rw [← hsa_sq]
      ring
    rw [hfac]
    have hsub_ne : t - s ≠ 0 := sub_ne_zero.mpr hne
    have hsq_pos : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero hsub_ne
    positivity

/-- Exact characterization of the unique best response in `internetSwitchingGNEP N ℓ` for $N \ge 2$
and $\ell > 0$: under feasible opponent decisions ($\forall j,\, \ell \le x_j$ and
$a_i \le p_0 - \ell$), $x_i$ is a best response if and only if
$x_i = \max\{\ell, \sqrt{p_0 a_i} - a_i\}$. -/
theorem internetSwitchingGNEP_isBestResponse_iff {N : ℕ} {ℓ : ℝ} (hN : 2 ≤ N) (hℓ : 0 < ℓ)
    {i : Fin N} {xOpp : OpponentSpace (fun _ : Fin N ↦ 1) i} {p : ParamSpace 1}
    (hOpp : ∀ j, ℓ ≤ xOpp j 0) (hSum : internetOpponentSum xOpp ≤ p 0 - ℓ)
    {xi : AgentSpace (fun _ : Fin N ↦ 1) i} :
    (internetSwitchingGNEP N ℓ).IsBestResponse i xOpp p xi ↔
      xi 0 = max ℓ (Real.sqrt (p 0 * internetOpponentSum xOpp) - internetOpponentSum xOpp) := by
  rcases internetOpponentSum_pos_and_lt hN hℓ hOpp hSum with ⟨ha_pos, hap_lt, hp_pos⟩
  let a : ℝ := internetOpponentSum xOpp
  let tStar : ℝ := max ℓ (Real.sqrt (p 0 * a) - a)
  have htStar_feas_bounds : ℓ ≤ tStar ∧ tStar ≤ p 0 - a :=
    ⟨le_max_left _ _,
      max_le (by linarith) (internetSwitching_unconstrained_lt_upper ha_pos hap_lt).le⟩
  let xBar : AgentSpace (fun _ : Fin N ↦ 1) i := WithLp.toLp 2 ![tStar]
  have hxBar_mem : xBar ∈ (internetSwitchingGNEP N ℓ).agentFeasibleSet i xOpp p := by
    rw [internetSwitchingGNEP_mem_agentFeasibleSet_iff hOpp]
    simpa [xBar] using htStar_feas_bounds
  constructor
  · intro hBR
    rcases (internetSwitchingGNEP_mem_agentFeasibleSet_iff hOpp).mp hBR.mem_agentFeasibleSet with
      ⟨hxi_lo, _⟩
    by_contra hne
    have hstrict := internetSwitching_scalar_strict_min hℓ ha_pos hp_pos hxi_lo hne
    have hle := hBR.cost_le hxBar_mem
    have hxi_sum_ne : xi 0 + a ≠ 0 := by linarith
    have hxBar_sum_ne : xBar 0 + a ≠ 0 := by
      simp only [xBar, Fin.isValue, Matrix.cons_val_zero]
      linarith [htStar_feas_bounds.1]
    rw [internetSwitchingGNEP_cost_combineProfile_eq ℓ xi xOpp p hxi_sum_ne hp_pos.ne',
      internetSwitchingGNEP_cost_combineProfile_eq ℓ xBar xOpp p hxBar_sum_ne hp_pos.ne'] at hle
    simp only [xBar, Fin.isValue, Matrix.cons_val_zero] at hle
    dsimp only [a, tStar] at hstrict hle
    linarith
  · intro hxi_eq
    rw [ParametricGNEP.isBestResponse_iff]
    have hxi_mem : xi ∈ (internetSwitchingGNEP N ℓ).agentFeasibleSet i xOpp p := by
      rw [internetSwitchingGNEP_mem_agentFeasibleSet_iff hOpp, hxi_eq]
      exact htStar_feas_bounds
    refine ⟨hxi_mem, fun yi hyi ↦ ?_⟩
    rcases (internetSwitchingGNEP_mem_agentFeasibleSet_iff hOpp).mp hyi with ⟨hyi_lo, _⟩
    by_cases hyi_eq : yi 0 = tStar
    · have hvec : xi = yi := by
        ext k
        fin_cases k
        change xi 0 = yi 0
        rw [hxi_eq, hyi_eq]
      rw [hvec]
    · have hxi_sum_ne : xi 0 + a ≠ 0 := by rw [hxi_eq]; linarith [htStar_feas_bounds.1]
      have hyi_sum_ne : yi 0 + a ≠ 0 := by linarith
      rw [internetSwitchingGNEP_cost_combineProfile_eq ℓ xi xOpp p hxi_sum_ne hp_pos.ne',
        internetSwitchingGNEP_cost_combineProfile_eq ℓ yi xOpp p hyi_sum_ne hp_pos.ne', hxi_eq]
      exact (internetSwitching_scalar_strict_min hℓ ha_pos hp_pos hyi_lo hyi_eq).le

/-- Exact symmetric two-regime parametric equilibrium mapping for `internetSwitchingGNEP N ℓ`,
assigning every agent $i$ the rate $\max\{\ell, \frac{N - 1}{N^2} p_0\}$. -/
noncomputable def internetSwitchingSymmetricSol (N : ℕ) (ℓ : ℝ) (p : ParamSpace 1) :
    JointSpace (fun _ : Fin N ↦ 1) :=
  WithLp.toLp 2 (fun _ : Fin N ↦
    WithLp.toLp 2 (fun _ : Fin 1 ↦ max ℓ (((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0)))

/-- Definitional unfolding of `internetSwitchingSymmetricSol`. -/
theorem internetSwitchingSymmetricSol_def (N : ℕ) (ℓ : ℝ) (p : ParamSpace 1) :
    internetSwitchingSymmetricSol N ℓ p =
      WithLp.toLp 2 (fun _ : Fin N ↦
        WithLp.toLp 2 (fun _ : Fin 1 ↦ max ℓ (((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0))) :=
  rfl

/-- Coordinate evaluation of `internetSwitchingSymmetricSol`. -/
@[simp, grind =]
theorem internetSwitchingSymmetricSol_apply (N : ℕ) (ℓ : ℝ) (p : ParamSpace 1) (i : Fin N) :
    internetSwitchingSymmetricSol N ℓ p i 0 = max ℓ (((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0) :=
  rfl

/-- Continuity of `internetSwitchingSymmetricSol N ℓ` on $\mathbb{R}^1$. -/
theorem internetSwitchingSymmetricSol_continuous (N : ℕ) (ℓ : ℝ) :
    Continuous (internetSwitchingSymmetricSol N ℓ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ ?_)
  exact continuous_const.max (continuous_const.mul (PiLp.continuous_apply 2 _ 0))

/-- For $N \ge 2$ and $\ell > 0$, `internetSwitchingSymmetricSol N ℓ` is a genuine parametric GNE
of `internetSwitchingGNEP N ℓ` across the entire parameter interval $[N \ell, 2]$. -/
theorem internetSwitchingGNEP_isParametricGNE_symmetricSol {N : ℕ} {ℓ : ℝ}
    (hN : 2 ≤ N) (hℓ : 0 < ℓ) :
    (internetSwitchingGNEP N ℓ).IsParametricGNE (internetSwitchingSymmetricSol N ℓ) := by
  rw [ParametricGNEP.isParametricGNE_iff]
  intro p hp
  rcases internetSwitchingGNEP_mem_paramSet_iff.mp hp with ⟨hpLo, _⟩
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hp_pos : 0 < p 0 := lt_of_lt_of_le (mul_pos hN_pos hℓ) hpLo
  let c : ℝ := max ℓ (((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0)
  have hc_lo : ℓ ≤ c := le_max_left _ _
  have hNc_le : (N : ℝ) * c ≤ p 0 := by
    dsimp only [c]
    rw [mul_max_of_nonneg _ _ hN_pos.le]
    refine max_le hpLo ?_
    have hfrac : (N : ℝ) * (((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0) =
        ((N : ℝ) - 1) / (N : ℝ) * p 0 := by
      field_simp [hN_pos.ne']
    rw [hfrac]
    have hle1 : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      linarith
    nlinarith
  have hFeas : internetSwitchingSymmetricSol N ℓ p ∈
      (internetSwitchingGNEP N ℓ).feasibleSet p := by
    rw [internetSwitchingGNEP_mem_feasibleSet_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · simp only [internetSwitchingSymmetricSol_apply]
      simpa [c] using hNc_le
    · simp only [internetSwitchingSymmetricSol_apply]
      exact hc_lo
  rw [ParametricGNEP.isGNE_iff]
  refine ⟨hFeas, fun i ↦ ?_⟩
  let xOpp := opponentProfile (internetSwitchingSymmetricSol N ℓ p) i
  have hOpp_eq : ∀ j : {j : Fin N // j ≠ i}, xOpp j 0 = c := fun j ↦ by
    simp [xOpp, c]
  have hOpp_lo : ∀ j : {j : Fin N // j ≠ i}, ℓ ≤ xOpp j 0 := fun j ↦ by
    rw [hOpp_eq j]
    exact hc_lo
  have ha_eq : internetOpponentSum xOpp = ((N : ℝ) - 1) * c := by
    rw [internetOpponentSum_def]
    simp_rw [hOpp_eq]
    exact sum_subtype_ne_const i c
  have hSum_le : internetOpponentSum xOpp ≤ p 0 - ℓ := by
    rw [ha_eq]
    have hsplit : ((N : ℝ) - 1) * c + c = (N : ℝ) * c := by ring
    linarith
  rw [internetSwitchingGNEP_isBestResponse_iff hN hℓ hOpp_lo hSum_le,
    internetSwitchingSymmetricSol_apply, ha_eq]
  change c = max ℓ (Real.sqrt (p 0 * (((N : ℝ) - 1) * c)) - ((N : ℝ) - 1) * c)
  rcases le_or_gt (((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0) ℓ with hreg | hreg
  · have hc_eq : c = ℓ := max_eq_left hreg
    rw [hc_eq]
    symm
    refine max_eq_left ?_
    have hmul_le : p 0 * ((N : ℝ) - 1) ≤ (N : ℝ) ^ 2 * ℓ := by
      have h1 := mul_le_mul_of_nonneg_left hreg (sq_nonneg (N : ℝ))
      have h2 : (N : ℝ) ^ 2 * (((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0) = p 0 * ((N : ℝ) - 1) := by
        field_simp [hN_pos.ne']
      linarith
    have hprod_le : p 0 * (((N : ℝ) - 1) * ℓ) ≤ ((N : ℝ) * ℓ) ^ 2 := by
      calc p 0 * (((N : ℝ) - 1) * ℓ)
          = (p 0 * ((N : ℝ) - 1)) * ℓ := by ring
        _ ≤ ((N : ℝ) ^ 2 * ℓ) * ℓ := mul_le_mul_of_nonneg_right hmul_le hℓ.le
        _ = ((N : ℝ) * ℓ) ^ 2 := by ring
    have hsqrt_le : Real.sqrt (p 0 * (((N : ℝ) - 1) * ℓ)) ≤ (N : ℝ) * ℓ := by
      have hs := Real.sqrt_le_sqrt hprod_le
      rwa [Real.sqrt_sq (by positivity)] at hs
    linarith
  · have hc_eq : c = ((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0 := max_eq_right hreg.le
    rw [hc_eq]
    have hsq_eq : p 0 * (((N : ℝ) - 1) * (((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0)) =
        (((N : ℝ) - 1) / (N : ℝ) * p 0) ^ 2 := by
      field_simp [hN_pos.ne']
    have harg_pos : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) * p 0 := by positivity
    rw [hsq_eq, Real.sqrt_sq harg_pos]
    have hsub : ((N : ℝ) - 1) / (N : ℝ) * p 0 -
        ((N : ℝ) - 1) * (((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0) =
        ((N : ℝ) - 1) / (N : ℝ) ^ 2 * p 0 := by
      field_simp [hN_pos.ne']
      ring
    rw [hsub, max_eq_right hreg.le]

/-- Across the parameter interval $[N \ell, 2]$ for $N \ge 2$ and $\ell > 0$, the symmetric GNE
`internetSwitchingSymmetricSol N ℓ` attains zero Nikaido–Isoda gap. -/
theorem internetSwitchingGNEP_nikaidoIsodaGap_symmetricSol_eq_zero {N : ℕ} {ℓ : ℝ}
    (hN : 2 ≤ N) (hℓ : 0 < ℓ) {p : ParamSpace 1}
    (hp : p ∈ (internetSwitchingGNEP N ℓ).paramSet) :
    (internetSwitchingGNEP N ℓ).nikaidoIsodaGap (internetSwitchingSymmetricSol N ℓ p) p = 0 :=
  (((internetSwitchingGNEP N ℓ).isParametricGNE_iff.mp
    (internetSwitchingGNEP_isParametricGNE_symmetricSol hN hℓ)) p hp).nikaidoIsodaGap_eq_zero

/-- Parametric GNE optimality of `internetSwitchingSymmetricSol N (1 / 100)` for the default
benchmark `internetSwitchingDefaultGNEP N` ($N \ge 2$). -/
theorem internetSwitchingDefaultGNEP_isParametricGNE {N : ℕ} (hN : 2 ≤ N) :
    (internetSwitchingDefaultGNEP N).IsParametricGNE
      (internetSwitchingSymmetricSol N (1 / 100)) := by
  rw [internetSwitchingDefaultGNEP_def]
  exact internetSwitchingGNEP_isParametricGNE_symmetricSol hN (by norm_num)

end InternetSwitchingGNEP

end Papers.arxiv_2605_28757
