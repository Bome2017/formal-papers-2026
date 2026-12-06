module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Siddharth Chandak, Ramanan Tamizholi, and Nicholas Bambos, "Last-Iterate Guarantees for Learning in
Co-coercive Games", arXiv:2604.19065 (v1), https://arxiv.org/abs/2604.19065v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_19065.Games
public import Papers.arxiv_2604_19065.Stepsize

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# ODE Lyapunov Analysis, Deterministic Trajectory Convergence, and Rate Algebra Engine

This module formalizes the continuous-time ODE Lyapunov invariance analysis, the deterministic
pathwise trajectory convergence to the Nash equilibrium set $\mathcal{X}^*$, and the deterministic
rate-deduction engine for Theorem 2, Lemma 5, and Theorem 3 of Chandak, Tamizholi, and Bambos,
*Last-Iterate Guarantees for Learning in Co-coercive Games* (arXiv:2604.19065v1):

1. **Continuous-time ODE Lyapunov function and invariance analysis** (Appendix A-A,
   lines 417–429):
   - Squared-distance Lyapunov function $V(\mathbf{x}) = \|\mathbf{x} - \mathbf{x}^*\|^2$
     (`odeLyapunov`) and its gradient $\nabla V(\mathbf{x}) = 2(\mathbf{x} - \mathbf{x}^*)$
     (`odeLyapunovGrad`), Fréchet derivative (`hasFDerivAt_odeLyapunov`), Riesz gradient
     (`hasGradientAt_odeLyapunov`), and radial coercivity $V(\mathbf{x}) \to \infty$ as
     $\mathbf{x} \to \infty$ along `Filter.cocompact` (`tendsto_odeLyapunov_cocompact_atTop`).
   - Dissipativity along a $\lambda$-co-coercive game operator $\mathbf{v}$ for anchor
     $\mathbf{x}^* \in \mathcal{X}^*$:
     $\langle \nabla V(\mathbf{x}), \mathbf{v}(\mathbf{x}) \rangle =
     2\langle \mathbf{x} - \mathbf{x}^*, \mathbf{v}(\mathbf{x}) - \mathbf{v}(\mathbf{x}^*) \rangle
     \le -2\lambda \|\mathbf{v}(\mathbf{x})\|^2 \le 0$ (`inner_odeLyapunovGrad_eq`,
     `inner_odeLyapunovGrad_le`, `inner_odeLyapunovGrad_nonpos`), with equality if and only if
     $\mathbf{v}(\mathbf{x}) = 0$, so that
     $\{\mathbf{x} \mid \langle \nabla V(\mathbf{x}), \mathbf{v}(\mathbf{x}) \rangle = 0\} =
     \mathcal{X}^*$ (`inner_odeLyapunovGrad_eq_zero_iff`, `setOf_inner_odeLyapunovGrad_eq_zero`).
   - Monotonicity and trajectory stability along solutions of the continuous-time gradient flow
     $\dot{\mathbf{x}}(t) = \mathbf{v}(\mathbf{x}(t))$ on $[0, \infty)$:
     `hasDerivAt_odeLyapunov_comp`, `deriv_odeLyapunov_comp_le`, `antitoneOn_odeLyapunov_comp`,
     and `norm_ode_traj_sub_le`.
2. **Deterministic trajectory convergence to the Nash equilibrium set $\mathcal{X}^*$**
   (Appendix A-A, lines 430–438, and Appendix B-D, lines 728–798):
   - Robbins–Siegmund non-summable dissipation vanishing lemma
     (`eq_zero_of_tendsto_of_summable_mul`, `tendsto_zero_of_tendsto_of_summable_mul`): if
     $u_t \ge 0$, $\beta_t \ge 0$, $\sum_t \beta_t = \infty$, $\sum_t \beta_t u_t < \infty$, and
     $u_t \to l$, then $l = 0$.
   - Pointwise operator and one-step quasi-Fejér bounds for the modified iterate
     $\mathbf{z}_t = \mathbf{x}_t - \mathbf{U}_t$ and residual perturbation
     $\mathbf{e}_t = \mathbf{v}(\mathbf{x}_t) - \mathbf{v}(\mathbf{z}_t) + \mathbf{U}_t$
     (`norm_v_sub_le_of_sub`, `norm_v_sq_le_two_mul_add`, `norm_v_sub_sq_le_two_mul_add`,
     `norm_v_sub_v_add_le`, `norm_v_sub_v_add_sq_le`, `norm_v_modified_step_sq_le`).
   - Single-path convergence theorem (`isBounded_range_of_tendsto_norm_sub_sq`,
     `exists_norm_le_of_tendsto_norm_sub_sq`, `tendsto_norm_u_zero`,
     `summable_stepsize_mul_norm_e_sq`, `summable_stepsize_mul_norm_v_z_sq`,
     `tendsto_norm_v_z_zero`, `tendsto_norm_v_x_zero`).
   - Proper-space topological bridge to the Nash equilibrium set (`tendsto_infDist_nashEqSet_zero`,
     `pathwise_tendsto_infDist_nashEqSet_zero`) and pointwise convergence refinement
     (`exists_mem_nashEqSet_and_tendsto`,
     `forall_mem_nashEqSet_exists_tendsto_norm_sub_of_subset_closure`,
     `exists_mem_nashEqSet_and_tendsto_of_subset_closure`).
3. **Deterministic rate algebra engine for Theorem 2, Lemma 5, and Theorem 3** (Appendix A-B
   lines 441–461, Appendix A-C lines 494–535, and Appendix B-E lines 802–862):
   - Time-average rate constant `timeAvgConstC₁` ($C_1 = \Gamma_2 T_0^b$) and rate bound
     `time_avg_bound_of_weighted_sum_le` (Theorem 2).
   - Modified-iterate last-iterate constants `modLastIterConstΓ₆`, `modLastIterConstΓ₇`,
     `modLastIterConstΓ₈`, weighted telescoping inequalities `Ez_mul_sum_stepsize_le` and
     `Ez_le_div_sum_stepsize_add`, and three-regime rate bounds (Lemma 5).
   - Original-iterate last-iterate constants `lastIterConstC₂`, `lastIterConstC₃`,
     `lastIterConstC₄`, and three-regime rate bounds (Theorem 3).

## Main declarations

- `Papers.arxiv_2604_19065.odeLyapunov`, `Papers.arxiv_2604_19065.odeLyapunovGrad`,
  `Papers.arxiv_2604_19065.tendsto_odeLyapunov_cocompact_atTop`,
  `Papers.arxiv_2604_19065.hasFDerivAt_odeLyapunov`,
  `Papers.arxiv_2604_19065.hasGradientAt_odeLyapunov`
- `Papers.arxiv_2604_19065.inner_odeLyapunovGrad_eq`,
  `Papers.arxiv_2604_19065.inner_odeLyapunovGrad_le`,
  `Papers.arxiv_2604_19065.inner_odeLyapunovGrad_nonpos`,
  `Papers.arxiv_2604_19065.inner_odeLyapunovGrad_eq_zero_iff`,
  `Papers.arxiv_2604_19065.setOf_inner_odeLyapunovGrad_eq_zero`
- `Papers.arxiv_2604_19065.hasDerivAt_odeLyapunov_comp`,
  `Papers.arxiv_2604_19065.deriv_odeLyapunov_comp_le`,
  `Papers.arxiv_2604_19065.antitoneOn_odeLyapunov_comp`,
  `Papers.arxiv_2604_19065.norm_ode_traj_sub_le`
- `Papers.arxiv_2604_19065.eq_zero_of_tendsto_of_summable_mul`,
  `Papers.arxiv_2604_19065.tendsto_zero_of_tendsto_of_summable_mul`
- `Papers.arxiv_2604_19065.norm_v_modified_step_sq_le`,
  `Papers.arxiv_2604_19065.isBounded_range_of_tendsto_norm_sub_sq`,
  `Papers.arxiv_2604_19065.exists_norm_le_of_tendsto_norm_sub_sq`,
  `Papers.arxiv_2604_19065.tendsto_norm_u_zero`,
  `Papers.arxiv_2604_19065.summable_stepsize_mul_norm_e_sq`,
  `Papers.arxiv_2604_19065.summable_stepsize_mul_norm_v_z_sq`,
  `Papers.arxiv_2604_19065.tendsto_norm_v_z_zero`,
  `Papers.arxiv_2604_19065.tendsto_norm_v_x_zero`,
  `Papers.arxiv_2604_19065.tendsto_infDist_nashEqSet_zero`,
  `Papers.arxiv_2604_19065.pathwise_tendsto_infDist_nashEqSet_zero`,
  `Papers.arxiv_2604_19065.exists_mem_nashEqSet_and_tendsto`,
  `Papers.arxiv_2604_19065.forall_mem_nashEqSet_exists_tendsto_norm_sub_of_subset_closure`,
  `Papers.arxiv_2604_19065.exists_mem_nashEqSet_and_tendsto_of_subset_closure`
- `Papers.arxiv_2604_19065.timeAvgConstC₁`, `Papers.arxiv_2604_19065.timeAvgConstC₁_def`,
  `Papers.arxiv_2604_19065.time_avg_bound_of_weighted_sum_le`
- `Papers.arxiv_2604_19065.modLastIterConstΓ₆`,
  `Papers.arxiv_2604_19065.modLastIterConstΓ₆_def`,
  `Papers.arxiv_2604_19065.modLastIterConstΓ₇`,
  `Papers.arxiv_2604_19065.modLastIterConstΓ₇_def`,
  `Papers.arxiv_2604_19065.modLastIterConstΓ₈`,
  `Papers.arxiv_2604_19065.modLastIterConstΓ₈_def`,
  `Papers.arxiv_2604_19065.Ez_mul_sum_stepsize_le`,
  `Papers.arxiv_2604_19065.Ez_le_div_sum_stepsize_add`,
  `Papers.arxiv_2604_19065.Ez_le_of_lt_two_thirds`,
  `Papers.arxiv_2604_19065.Ez_le_of_eq_two_thirds`,
  `Papers.arxiv_2604_19065.Ez_le_of_eq_two_thirds_log_add_two`,
  `Papers.arxiv_2604_19065.Ez_le_of_two_thirds_lt`
- `Papers.arxiv_2604_19065.lastIterConstC₂`, `Papers.arxiv_2604_19065.lastIterConstC₂_def`,
  `Papers.arxiv_2604_19065.lastIterConstC₃`, `Papers.arxiv_2604_19065.lastIterConstC₃_def`,
  `Papers.arxiv_2604_19065.lastIterConstC₄`, `Papers.arxiv_2604_19065.lastIterConstC₄_def`,
  `Papers.arxiv_2604_19065.Ex_le_of_lt_two_thirds`,
  `Papers.arxiv_2604_19065.Ex_le_of_eq_two_thirds`,
  `Papers.arxiv_2604_19065.Ex_le_of_eq_two_thirds_log_add_two`,
  `Papers.arxiv_2604_19065.Ex_le_of_two_thirds_lt`

## Source correspondence

- Appendix A-A (lines 415–438):
  `odeLyapunov`, `odeLyapunovGrad`, `tendsto_odeLyapunov_cocompact_atTop`,
  `hasFDerivAt_odeLyapunov`, `inner_odeLyapunovGrad_eq`, `inner_odeLyapunovGrad_le`,
  `inner_odeLyapunovGrad_nonpos`, `inner_odeLyapunovGrad_eq_zero_iff`,
  `setOf_inner_odeLyapunovGrad_eq_zero`, `hasDerivAt_odeLyapunov_comp`,
  `deriv_odeLyapunov_comp_le`, `antitoneOn_odeLyapunov_comp`, `norm_ode_traj_sub_le`,
  `isBounded_range_of_tendsto_norm_sub_sq`, `tendsto_infDist_nashEqSet_zero`,
  `pathwise_tendsto_infDist_nashEqSet_zero`.
- Appendix A-B (lines 440–461):
  `timeAvgConstC₁`, `stepsize_mul_sum_le_of_weighted_sum_le`,
  `time_avg_bound_of_weighted_sum_le`.
- Appendix A-C (lines 493–535):
  `lastIterConstC₂`, `lastIterConstC₃`, `lastIterConstC₄`, `Ex_le_of_lt_two_thirds`,
  `Ex_le_of_eq_two_thirds`, `Ex_le_of_eq_two_thirds_log_add_two`, `Ex_le_of_two_thirds_lt`.
- Appendix B-D (Eq. (8), lines 728–798):
  `norm_v_sub_sq_le_two_mul_add`, `norm_v_sub_v_add_sq_le`, `norm_v_modified_step_sq_le`.
- Appendix B-E (Proof of Lemma 5, lines 801–862):
  `modLastIterConstΓ₆`, `modLastIterConstΓ₇`, `modLastIterConstΓ₈`,
  `Ez_mul_sum_stepsize_le`, `Ez_le_div_sum_stepsize_add`, `Ez_le_of_lt_two_thirds`,
  `Ez_le_of_eq_two_thirds`, `Ez_le_of_eq_two_thirds_log_add_two`, `Ez_le_of_two_thirds_lt`.

## Formalization Notes

- In Lemma 5 (line 394 and line 852) and Theorem 3 (line 319 and line 531), the critical regime
  $b = 2/3$ is written with $\log(t + 1)$ for all $t \ge 0$, using the bound
  $1 \le \log(t + 1) / \log 2$ in $\Gamma_7 = \Gamma_4 T_0^{2/3} / \log 2 + 6 \Gamma_5 T_0^{2/3}$
  (line 859). At $t = 0$, $\log(0 + 1) = 0$, so the $\log(t + 1)$ bound holds for all $t \ge 1$
  (`Ez_le_of_eq_two_thirds`, `Ex_le_of_eq_two_thirds`), whereas replacing $\log(t + 1)$ by
  $\log(t + 2)$ holds for all $t \ge 0$ (`Ez_le_of_eq_two_thirds_log_add_two`,
  `Ex_le_of_eq_two_thirds_log_add_two`).
- In `lastIterConstC₃`, bounding $\frac{2\Gamma_3}{\lambda^2} \beta_t \le
  \frac{2\Gamma_3}{\lambda^2 (t + 1)^{1/3}}$ uniformly from $T_0 \ge 1$ via
  $1 \le L / \log 2$ (for $L = \log(t + 1)$ at $t \ge 1$ or $L = \log(t + 2)$ at $t \ge 0$)
  yields the explicit constant $C_3 = 2\Gamma_7 + \frac{2\Gamma_3}{\lambda^2 \log 2}$.
-/

public section

namespace Papers.arxiv_2604_19065

open Filter Finset Set
open scoped InnerProductSpace Topology

/-! ### 1. Continuous-Time ODE Lyapunov Function and Invariance Analysis (Appendix A-A) -/

section ODELyapunov

variable {E : Type*} [NormedAddCommGroup E]

/-- The continuous-time ODE Lyapunov function $V(\mathbf{x}) = \|\mathbf{x} - \mathbf{x}^*\|^2$
anchored at $\mathbf{x}^* \in E$ (Appendix A-A, line 421). -/
@[expose, nolint defsWithUnderscore]
def odeLyapunov (xStar x : E) : ℝ :=
  ‖x - xStar‖ ^ 2

/-- Definitional unfolding of `odeLyapunov`. -/
theorem odeLyapunov_def (xStar x : E) :
    odeLyapunov xStar x = ‖x - xStar‖ ^ 2 :=
  rfl

/-- Evaluation of `odeLyapunov`. -/
@[simp, grind =]
theorem odeLyapunov_apply (xStar x : E) :
    odeLyapunov xStar x = ‖x - xStar‖ ^ 2 :=
  rfl

/-- The Lyapunov function $V(\mathbf{x}) = \|\mathbf{x} - \mathbf{x}^*\|^2$ is everywhere
nonnegative (Appendix A-A, line 421). -/
theorem odeLyapunov_nonneg (xStar x : E) :
    0 ≤ odeLyapunov xStar x :=
  sq_nonneg ‖x - xStar‖

/-- The Lyapunov function $V(\mathbf{x})$ vanishes at $\mathbf{x}^*$. -/
@[grind =]
theorem odeLyapunov_self (xStar : E) :
    odeLyapunov xStar xStar = 0 := by
  simp [odeLyapunov]

/-- The Lyapunov function $V(\mathbf{x})$ vanishes if and only if $\mathbf{x} = \mathbf{x}^*$. -/
theorem odeLyapunov_eq_zero_iff (xStar x : E) :
    odeLyapunov xStar x = 0 ↔ x = xStar := by
  rw [odeLyapunov_apply, sq_eq_zero_iff, norm_sub_eq_zero_iff]

/-- Radial coercivity of `odeLyapunov`: in a proper space $E$, $V(\mathbf{x}) \to \infty$ as
$\mathbf{x} \to \infty$ along `Filter.cocompact E` (Appendix A-A, line 421). -/
theorem tendsto_odeLyapunov_cocompact_atTop [ProperSpace E] (xStar : E) :
    Tendsto (odeLyapunov xStar) (cocompact E) atTop := by
  have hnorm_sub : Tendsto (fun x : E ↦ ‖x - xStar‖) (cocompact E) atTop :=
    tendsto_atTop_mono (fun x ↦ norm_sub_norm_le x xStar)
      (tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds)
  exact (tendsto_pow_atTop two_ne_zero).comp hnorm_sub

variable [InnerProductSpace ℝ E]

/-- The gradient $\nabla V(\mathbf{x}) = 2(\mathbf{x} - \mathbf{x}^*)$ of the Lyapunov function
`odeLyapunov xStar` at $\mathbf{x}$ (Appendix A-A, line 423). -/
@[expose, nolint defsWithUnderscore]
def odeLyapunovGrad (xStar x : E) : E :=
  (2 : ℝ) • (x - xStar)

/-- Definitional unfolding of `odeLyapunovGrad`. -/
theorem odeLyapunovGrad_def (xStar x : E) :
    odeLyapunovGrad xStar x = (2 : ℝ) • (x - xStar) :=
  rfl

/-- Evaluation of `odeLyapunovGrad`. -/
@[simp, grind =]
theorem odeLyapunovGrad_apply (xStar x : E) :
    odeLyapunovGrad xStar x = (2 : ℝ) • (x - xStar) :=
  rfl

/-- The Fréchet derivative of `odeLyapunov xStar` at `x` is the inner-product functional
`innerSL ℝ (odeLyapunovGrad xStar x)`. -/
theorem hasFDerivAt_odeLyapunov (xStar x : E) :
    HasFDerivAt (odeLyapunov xStar) (innerSL ℝ (odeLyapunovGrad xStar x)) x := by
  have h := (hasStrictFDerivAt_norm_sq (x - xStar)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const xStar)
  have hclm : (((2 : ℕ) • innerSL ℝ (x - xStar)).comp (ContinuousLinearMap.id ℝ E)) =
      innerSL ℝ (odeLyapunovGrad xStar x) := by
    ext v
    simp [odeLyapunovGrad_apply]
  have hfun : ((fun y : E ↦ ‖y‖ ^ 2) ∘ fun y ↦ id y - xStar) = odeLyapunov xStar := rfl
  rwa [hclm, hfun] at h

/-- In a complete real inner product space, `odeLyapunov xStar` has Riesz gradient
`odeLyapunovGrad xStar x` at `x`. -/
theorem hasGradientAt_odeLyapunov [CompleteSpace E] (xStar x : E) :
    HasGradientAt (odeLyapunov xStar) (odeLyapunovGrad xStar x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_odeLyapunov xStar x)

/-- In a complete real inner product space, `gradient (odeLyapunov xStar) x` equals
`odeLyapunovGrad xStar x`. -/
@[simp]
theorem gradient_odeLyapunov [CompleteSpace E] (xStar x : E) :
    gradient (odeLyapunov xStar) x = odeLyapunovGrad xStar x :=
  (hasGradientAt_odeLyapunov xStar x).gradient

/-- First identity in the Lyapunov derivative expansion (Appendix A-A, line 423):
$\langle \nabla V(\mathbf{x}), \mathbf{v}(\mathbf{x}) \rangle =
2 \langle \mathbf{x} - \mathbf{x}^*, \mathbf{v}(\mathbf{x}) \rangle$. -/
theorem inner_odeLyapunovGrad_eq_two_mul (xStar : E) (v : E → E) (x : E) :
    ⟪odeLyapunovGrad xStar x, v x⟫_ℝ = 2 * ⟪x - xStar, v x⟫_ℝ := by
  rw [odeLyapunovGrad_apply, real_inner_smul_left]

/-- Second identity in the Lyapunov derivative expansion for $\mathbf{x}^* \in \mathcal{X}^*$
(Appendix A-A, line 424):
$\langle \nabla V(\mathbf{x}), \mathbf{v}(\mathbf{x}) \rangle =
2 \langle \mathbf{x} - \mathbf{x}^*, \mathbf{v}(\mathbf{x}) - \mathbf{v}(\mathbf{x}^*) \rangle$. -/
theorem inner_odeLyapunovGrad_eq {v : E → E} {xStar : E} (hxStar : xStar ∈ nashEqSet v)
    (x : E) :
    ⟪odeLyapunovGrad xStar x, v x⟫_ℝ = 2 * ⟪x - xStar, v x - v xStar⟫_ℝ := by
  rw [mem_nashEqSet_iff] at hxStar
  rw [inner_odeLyapunovGrad_eq_two_mul, hxStar, sub_zero]

/-- Dissipative Lyapunov upper bound along a $\lambda$-co-coercive game operator for
$\mathbf{x}^* \in \mathcal{X}^*$ (Appendix A-A, lines 423–426):
$\langle \nabla V(\mathbf{x}), \mathbf{v}(\mathbf{x}) \rangle \le
-2 \lambda \|\mathbf{v}(\mathbf{x})\|^2$. -/
theorem inner_odeLyapunovGrad_le {lam : ℝ} {v : E → E} {xStar : E}
    (hv : IsCocoerciveGameOp lam v) (hxStar : xStar ∈ nashEqSet v) (x : E) :
    ⟪odeLyapunovGrad xStar x, v x⟫_ℝ ≤ -2 * lam * ‖v x‖ ^ 2 := by
  rw [inner_odeLyapunovGrad_eq hxStar]
  have hco := hv.inner_le xStar x
  have hv0 : v xStar = 0 := hxStar
  rw [hv0, sub_zero] at hco ⊢
  linarith

/-- Nonpositivity of the Lyapunov directional derivative along a $\lambda$-co-coercive game
operator for $\mathbf{x}^* \in \mathcal{X}^*$ (Appendix A-A, line 426):
$\langle \nabla V(\mathbf{x}), \mathbf{v}(\mathbf{x}) \rangle \le 0$. -/
theorem inner_odeLyapunovGrad_nonpos {lam : ℝ} {v : E → E} {xStar : E}
    (hv : IsCocoerciveGameOp lam v) (hxStar : xStar ∈ nashEqSet v) (x : E) :
    ⟪odeLyapunovGrad xStar x, v x⟫_ℝ ≤ 0 := by
  have hle := inner_odeLyapunovGrad_le hv hxStar x
  have hpos : 0 < lam := hv.lam_pos
  have hnn : 0 ≤ 2 * lam * ‖v x‖ ^ 2 := by positivity
  linarith

/-- Characterization of vanishing Lyapunov derivative (Appendix A-A, line 427): under
`IsCocoerciveGameOp lam v` and `xStar ∈ nashEqSet v`,
$\langle \nabla V(\mathbf{x}), \mathbf{v}(\mathbf{x}) \rangle = 0 \iff
\mathbf{v}(\mathbf{x}) = 0$. -/
theorem inner_odeLyapunovGrad_eq_zero_iff {lam : ℝ} {v : E → E} {xStar : E}
    (hv : IsCocoerciveGameOp lam v) (hxStar : xStar ∈ nashEqSet v) (x : E) :
    ⟪odeLyapunovGrad xStar x, v x⟫_ℝ = 0 ↔ v x = 0 := by
  constructor
  · intro hzero
    have hle := inner_odeLyapunovGrad_le hv hxStar x
    rw [hzero] at hle
    have hlam : 0 < lam := hv.lam_pos
    have hsq : ‖v x‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg (v x)])
  · intro hvx
    rw [hvx, inner_zero_right]

/-- LaSalle invariance characterization (Appendix A-A, lines 427–428): under
`IsCocoerciveGameOp lam v` and `xStar ∈ nashEqSet v`,
$\{\mathbf{x} \mid \langle \nabla V(\mathbf{x}), \mathbf{v}(\mathbf{x}) \rangle = 0\} =
\mathcal{X}^*$. -/
theorem setOf_inner_odeLyapunovGrad_eq_zero {lam : ℝ} {v : E → E} {xStar : E}
    (hv : IsCocoerciveGameOp lam v) (hxStar : xStar ∈ nashEqSet v) :
    {x : E | ⟪odeLyapunovGrad xStar x, v x⟫_ℝ = 0} = nashEqSet v :=
  Set.ext (inner_odeLyapunovGrad_eq_zero_iff hv hxStar)

/-- Chain rule for `odeLyapunov xStar` along any continuous-time solution `x : ℝ → E` of the ODE
$\dot{\mathbf{x}}(t) = \mathbf{v}(\mathbf{x}(t))$ on $[0, \infty)$ (Appendix A-A, lines 418–423). -/
theorem hasDerivAt_odeLyapunov_comp (xStar : E) {v : E → E} {x : ℝ → E}
    (hode : ∀ t ≥ 0, HasDerivAt x (v (x t)) t) :
    ∀ t ≥ 0, HasDerivAt (fun s ↦ odeLyapunov xStar (x s))
      ⟪odeLyapunovGrad xStar (x t), v (x t)⟫_ℝ t :=
  fun t ht ↦ (hasFDerivAt_odeLyapunov xStar (x t)).comp_hasDerivAt t (hode t ht)

/-- Time-derivative dissipation inequality along solutions of the ODE
$\dot{\mathbf{x}}(t) = \mathbf{v}(\mathbf{x}(t))$ on $[0, \infty)$ (Appendix A-A, lines 423–426):
$\frac{d}{dt} V(\mathbf{x}(t)) \le -2\lambda \|\mathbf{v}(\mathbf{x}(t))\|^2$. -/
theorem deriv_odeLyapunov_comp_le {lam : ℝ} {v : E → E} {xStar : E}
    (hv : IsCocoerciveGameOp lam v) (hxStar : xStar ∈ nashEqSet v) {x : ℝ → E}
    (hode : ∀ t ≥ 0, HasDerivAt x (v (x t)) t) :
    ∀ t ≥ 0, deriv (fun s ↦ odeLyapunov xStar (x s)) t ≤ -2 * lam * ‖v (x t)‖ ^ 2 := by
  intro t ht
  rw [(hasDerivAt_odeLyapunov_comp xStar hode t ht).deriv]
  exact inner_odeLyapunovGrad_le hv hxStar (x t)

/-- The composite Lyapunov function $t \mapsto V(\mathbf{x}(t))$ is antitone on $[0, \infty)$ along
any solution of the ODE $\dot{\mathbf{x}}(t) = \mathbf{v}(\mathbf{x}(t))$ (Appendix A-A,
lines 423–428). -/
theorem antitoneOn_odeLyapunov_comp {lam : ℝ} {v : E → E} {xStar : E}
    (hv : IsCocoerciveGameOp lam v) (hxStar : xStar ∈ nashEqSet v) {x : ℝ → E}
    (hode : ∀ t ≥ 0, HasDerivAt x (v (x t)) t) :
    AntitoneOn (fun s ↦ odeLyapunov xStar (x s)) (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hasDerivAt_odeLyapunov_comp xStar hode t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_odeLyapunov_comp xStar hode t (interior_subset ht)).hasDerivWithinAt)
    (fun t _ ↦ inner_odeLyapunovGrad_nonpos hv hxStar (x t))

/-- Non-expansion of distance to any Nash equilibrium $\mathbf{x}^* \in \mathcal{X}^*$ along
solutions of the ODE $\dot{\mathbf{x}}(t) = \mathbf{v}(\mathbf{x}(t))$ on $[0, \infty)$:
$\|\mathbf{x}(t) - \mathbf{x}^*\| \le \|\mathbf{x}(0) - \mathbf{x}^*\|$ for all $t \ge 0$. -/
theorem norm_ode_traj_sub_le {lam : ℝ} {v : E → E} {xStar : E}
    (hv : IsCocoerciveGameOp lam v) (hxStar : xStar ∈ nashEqSet v) {x : ℝ → E}
    (hode : ∀ t ≥ 0, HasDerivAt x (v (x t)) t) :
    ∀ t ≥ 0, ‖x t - xStar‖ ≤ ‖x 0 - xStar‖ := by
  intro t ht
  have hle : odeLyapunov xStar (x t) ≤ odeLyapunov xStar (x 0) :=
    antitoneOn_odeLyapunov_comp hv hxStar hode (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have habs := sq_le_sq.mp hle
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

end ODELyapunov

/-! ### 2. Deterministic Trajectory Convergence to the Nash Equilibrium Set $\mathcal{X}^*$ -/

section TrajectoryConvergence

/-- Non-summable dissipation limit-vanishing lemma: if `u β : ℕ → ℝ` are nonnegative sequences such
that `β` is not summable, `t ↦ β t * u t` is summable, and `u` converges to `l`, then `l = 0`. -/
theorem eq_zero_of_tendsto_of_summable_mul {u β : ℕ → ℝ} {l : ℝ}
    (hu : ∀ t, 0 ≤ u t) (hβ : ∀ t, 0 ≤ β t) (hβ_not_sum : ¬ Summable β)
    (hsum : Summable (fun t ↦ β t * u t)) (hu_lim : Tendsto u atTop (𝓝 l)) :
    l = 0 := by
  have hl_nonneg : 0 ≤ l := ge_of_tendsto' hu_lim hu
  by_contra hl_ne
  have hl_pos : 0 < l := lt_of_le_of_ne hl_nonneg (Ne.symm hl_ne)
  have hev : ∀ᶠ t in atTop, l / 2 < u t :=
    (tendsto_order.mp hu_lim).1 (l / 2) (half_lt_self hl_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hsum_shift : Summable (fun k ↦ (2 / l) * (β (k + N) * u (k + N))) :=
    ((summable_nat_add_iff N).mpr hsum).mul_left (2 / l)
  have hβ_shift : Summable (fun k ↦ β (k + N)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hβ (k + N)) (fun k ↦ ?_) hsum_shift
    have huk : l / 2 ≤ u (k + N) := (hN (k + N) (Nat.le_add_left N k)).le
    have hmul : β (k + N) * (l / 2) ≤ β (k + N) * u (k + N) :=
      mul_le_mul_of_nonneg_left huk (hβ (k + N))
    have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / l)
    have hl0 : l ≠ 0 := hl_pos.ne'
    have hcancel : (2 / l) * (β (k + N) * (l / 2)) = β (k + N) := by
      field_simp
    rwa [hcancel] at hdiv
  exact hβ_not_sum ((summable_nat_add_iff N).mp hβ_shift)

/-- Robbins–Siegmund non-summable dissipation vanishing lemma: if `u β : ℕ → ℝ` satisfy
`∀ t, 0 ≤ u t`, `∀ t, 0 ≤ β t`, `¬ Summable β`, `Summable (fun t ↦ β t * u t)`, and
`Tendsto u Filter.atTop (nhds l)`, then `l = 0` and `Tendsto u Filter.atTop (nhds 0)`. -/
theorem tendsto_zero_of_tendsto_of_summable_mul {u β : ℕ → ℝ} {l : ℝ}
    (hu : ∀ t, 0 ≤ u t) (hβ : ∀ t, 0 ≤ β t) (hβ_not_sum : ¬ Summable β)
    (hsum : Summable (fun t ↦ β t * u t)) (hu_lim : Tendsto u atTop (𝓝 l)) :
    l = 0 ∧ Tendsto u atTop (𝓝 0) := by
  have hl : l = 0 := eq_zero_of_tendsto_of_summable_mul hu hβ hβ_not_sum hsum hu_lim
  exact ⟨hl, hl ▸ hu_lim⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- If the squared distance `t ↦ ‖x t - xStar‖ ^ 2` converges to a finite limit, then the iterate
range `Set.range x` is metrically bounded (Appendix A-A, lines 432–436). -/
theorem isBounded_range_of_tendsto_norm_sub_sq {x : ℕ → E} {xStar : E}
    (hx_conv : ∃ l ≥ 0, Tendsto (fun t ↦ ‖x t - xStar‖ ^ 2) atTop (𝓝 l)) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨l, -, hl⟩ := hx_conv
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖x t - xStar‖ ^ 2)) atTop (𝓝 (Real.sqrt l)) :=
    (Real.continuous_sqrt.tendsto l).comp hl
  have hnorm : Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 (Real.sqrt l)) :=
    hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hnorm.cauchySeq.isBounded_range
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C + ‖xStar‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hCt : ‖x t - xStar‖ ≤ C := by
    have h := hC ‖x t - xStar‖ (mem_range_self t)
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  have htri : ‖x t‖ ≤ ‖x t - xStar‖ + ‖xStar‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x t - xStar) xStar
  linarith

/-- Uniform norm bound $\sup_t \|\mathbf{x}_t\| < \infty$ when `t ↦ ‖x t - xStar‖ ^ 2` converges
(Appendix A-A, lines 433–436). -/
theorem exists_norm_le_of_tendsto_norm_sub_sq {x : ℕ → E} {xStar : E}
    (hx_conv : ∃ l ≥ 0, Tendsto (fun t ↦ ‖x t - xStar‖ ^ 2) atTop (𝓝 l)) :
    ∃ M ≥ 0, ∀ t, ‖x t‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto_norm_sub_sq hx_conv)
  refine ⟨max 0 C, le_max_left 0 C, fun t ↦ ?_⟩
  exact (hC (x t) (mem_range_self t)).trans (le_max_right 0 C)

/-- Under `IsAdmissibleStepsize lam T₀ b`, if `∑_t β_t ‖u_t‖^2 < ∞` and `‖u_t‖^2` converges, then
`‖u_t‖ → 0`. -/
theorem tendsto_norm_u_zero {lam T₀ b : ℝ} (hstep : IsAdmissibleStepsize lam T₀ b) {u : ℕ → E}
    (hu_sum : Summable (fun t ↦ stepsize T₀ b t * ‖u t‖ ^ 2))
    (hu_conv : ∃ lu ≥ 0, Tendsto (fun t ↦ ‖u t‖ ^ 2) atTop (𝓝 lu)) :
    Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 0) := by
  obtain ⟨lu, -, hlu⟩ := hu_conv
  have hsq_zero : Tendsto (fun t ↦ ‖u t‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_zero_of_tendsto_of_summable_mul (fun _ ↦ sq_nonneg _) hstep.stepsize_nonneg
      hstep.not_summable_stepsize hu_sum hlu).2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Density extension of anchor-distance convergence: if `S ⊆ closure D` and `‖x t - y‖` converges
for every `y ∈ D`, then `‖x t - y‖` converges for every `y ∈ S`. -/
theorem forall_exists_tendsto_norm_sub_of_subset_closure {S D : Set E} {x : ℕ → E}
    (hSD : S ⊆ closure D)
    (hD : ∀ y ∈ D, ∃ ly, Tendsto (fun t ↦ ‖x t - y‖) atTop (𝓝 ly)) :
    ∀ y ∈ S, ∃ ly, Tendsto (fun t ↦ ‖x t - y‖) atTop (𝓝 ly) := by
  intro y hy
  have hcauchy : CauchySeq (fun t ↦ ‖x t - y‖) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨d, hdD, hyd⟩ := Metric.mem_closure_iff.mp (hSD hy) (ε / 3) hε3
    rw [dist_eq_norm] at hyd
    obtain ⟨ld, hld⟩ := hD d hdD
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hld.cauchySeq (ε / 3) hε3
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmd : |‖x m - y‖ - ‖x m - d‖| ≤ ‖y - d‖ := by
      have hsub : (x m - d) - (x m - y) = y - d := by abel
      rw [abs_sub_comm]
      exact (abs_norm_sub_norm_le (x m - d) (x m - y)).trans_eq (congrArg norm hsub)
    have hnd : |‖x n - y‖ - ‖x n - d‖| ≤ ‖y - d‖ := by
      have hsub : (x n - d) - (x n - y) = y - d := by abel
      rw [abs_sub_comm]
      exact (abs_norm_sub_norm_le (x n - d) (x n - y)).trans_eq (congrArg norm hsub)
    have hmn : |‖x m - d‖ - ‖x n - d‖| < ε / 3 := by
      simpa only [Real.dist_eq] using hN m hm n hn
    rw [Real.dist_eq]
    have h1 := abs_sub_le ‖x m - y‖ ‖x m - d‖ ‖x n - y‖
    have h2 := abs_sub_le ‖x m - d‖ ‖x n - d‖ ‖x n - y‖
    rw [abs_sub_comm ‖x n - d‖ ‖x n - y‖] at h2
    linarith
  exact cauchySeq_tendsto_of_complete hcauchy

/-- Specialization of `forall_exists_tendsto_norm_sub_of_subset_closure` to `nashEqSet v`: if
`nashEqSet v ⊆ closure D` and `‖x t - y‖` converges for all `y ∈ D`, then `‖x t - y‖` converges for
all `y ∈ nashEqSet v`. -/
theorem forall_mem_nashEqSet_exists_tendsto_norm_sub_of_subset_closure {v : E → E} {D : Set E}
    {x : ℕ → E} (hD_sub : nashEqSet v ⊆ closure D)
    (hD : ∀ y ∈ D, ∃ ly, Tendsto (fun t ↦ ‖x t - y‖) atTop (𝓝 ly)) :
    ∀ y ∈ nashEqSet v, ∃ ly, Tendsto (fun t ↦ ‖x t - y‖) atTop (𝓝 ly) :=
  forall_exists_tendsto_norm_sub_of_subset_closure hD_sub hD

variable [InnerProductSpace ℝ E]

/-- Pointwise $(1/\lambda)$-Lipschitz perturbation bound for $z = x - u$ (Appendix A-C line 500
and Appendix B-D line 732): $\|v(x) - v(x - u)\| \le \frac{1}{\lambda} \|u\|$. -/
theorem norm_v_sub_le_of_sub {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v) (x u : E) :
    ‖v x - v (x - u)‖ ≤ (1 / lam) * ‖u‖ := by
  have h := hv.norm_sub_le x (x - u)
  rwa [sub_sub_cancel] at h

/-- Pointwise squared-norm bound $\|v(x)\|^2 \le 2 \|v(x - u)\|^2 + \frac{2}{\lambda^2} \|u\|^2$
for a $\lambda$-co-coercive game operator $v$ (Appendix A-C, lines 497–508). -/
theorem norm_v_sq_le_two_mul_add {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    (x u : E) :
    ‖v x‖ ^ 2 ≤ 2 * ‖v (x - u)‖ ^ 2 + (2 / lam ^ 2) * ‖u‖ ^ 2 := by
  have htri : ‖v x‖ ≤ ‖v (x - u)‖ + (1 / lam) * ‖u‖ := by
    have h1 : ‖v x‖ ≤ ‖v (x - u)‖ + ‖v x - v (x - u)‖ := by
      simpa only [add_sub_cancel] using norm_add_le (v (x - u)) (v x - v (x - u))
    linarith [norm_v_sub_le_of_sub hv x u]
  have hsq : ‖v x‖ ^ 2 ≤ (‖v (x - u)‖ + (1 / lam) * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2ab : 0 ≤ (‖v (x - u)‖ - (1 / lam) * ‖u‖) ^ 2 := sq_nonneg _
  have halg : (‖v (x - u)‖ + (1 / lam) * ‖u‖) ^ 2 + (‖v (x - u)‖ - (1 / lam) * ‖u‖) ^ 2 =
      2 * ‖v (x - u)‖ ^ 2 + (2 / lam ^ 2) * ‖u‖ ^ 2 := by ring
  linarith

/-- Pointwise squared-norm bound $\|v(x - u)\|^2 \le 2 \|v(x)\|^2 + \frac{2}{\lambda^2} \|u\|^2$
for a $\lambda$-co-coercive game operator $v$ (Appendix B-D, lines 729–734). -/
theorem norm_v_sub_sq_le_two_mul_add {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    (x u : E) :
    ‖v (x - u)‖ ^ 2 ≤ 2 * ‖v x‖ ^ 2 + (2 / lam ^ 2) * ‖u‖ ^ 2 := by
  have htri : ‖v (x - u)‖ ≤ ‖v x‖ + (1 / lam) * ‖u‖ := by
    have h1 : ‖v (x - u)‖ ≤ ‖v x‖ + ‖v x - v (x - u)‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (v x) (v x - v (x - u))
    linarith [norm_v_sub_le_of_sub hv x u]
  have hsq : ‖v (x - u)‖ ^ 2 ≤ (‖v x‖ + (1 / lam) * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2ab : 0 ≤ (‖v x‖ - (1 / lam) * ‖u‖) ^ 2 := sq_nonneg _
  have halg : (‖v x‖ + (1 / lam) * ‖u‖) ^ 2 + (‖v x‖ - (1 / lam) * ‖u‖) ^ 2 =
      2 * ‖v x‖ ^ 2 + (2 / lam ^ 2) * ‖u‖ ^ 2 := by ring
  linarith

/-- Pointwise norm bound on
$\mathbf{e} = \mathbf{v}(\mathbf{x}) - \mathbf{v}(\mathbf{x} - \mathbf{u}) + \mathbf{u}$
(Appendix B-D, line 752):
$\|\mathbf{v}(\mathbf{x}) - \mathbf{v}(\mathbf{x} - \mathbf{u}) + \mathbf{u}\| \le
(1 + 1/\lambda) \|\mathbf{u}\|$. -/
theorem norm_v_sub_v_add_le {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v) (x u : E) :
    ‖v x - v (x - u) + u‖ ≤ (1 + 1 / lam) * ‖u‖ := by
  linarith [norm_add_le (v x - v (x - u)) u, norm_v_sub_le_of_sub hv x u]

/-- Pointwise squared-norm bound on
$\mathbf{e} = \mathbf{v}(\mathbf{x}) - \mathbf{v}(\mathbf{x} - \mathbf{u}) + \mathbf{u}$
(Appendix B-D, lines 752–754):
$\|\mathbf{v}(\mathbf{x}) - \mathbf{v}(\mathbf{x} - \mathbf{u}) + \mathbf{u}\|^2 \le
(1 + 1/\lambda)^2 \|\mathbf{u}\|^2$. -/
theorem norm_v_sub_v_add_sq_le {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v) (x u : E) :
    ‖v x - v (x - u) + u‖ ^ 2 ≤ (1 + 1 / lam) ^ 2 * ‖u‖ ^ 2 := by
  calc ‖v x - v (x - u) + u‖ ^ 2
      ≤ ((1 + 1 / lam) * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_v_sub_v_add_le hv x u) 2
    _ = (1 + 1 / lam) ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2

/-- Deterministic one-step residual growth bound for the modified iterate
$\mathbf{z}' = \mathbf{z} + \beta (\mathbf{v}(\mathbf{z}) + \mathbf{e})$ with
$0 < \beta \le \lambda$ (Appendix B-D, lines 758–785):
$\|\mathbf{v}(\mathbf{z}')\|^2 \le \|\mathbf{v}(\mathbf{z})\|^2 +
\frac{\beta}{\lambda} \|\mathbf{e}\|^2$. -/
theorem norm_v_modified_step_sq_le {lam β : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    (hβ_pos : 0 < β) (hβ_le : β ≤ lam) {z z' e : E} (hz : z' = z + β • (v z + e)) :
    ‖v z'‖ ^ 2 ≤ ‖v z‖ ^ 2 + (β / lam) * ‖e‖ ^ 2 := by
  set d : E := v z' - v z
  have hsplit : ‖v z'‖ ^ 2 = ‖v z‖ ^ 2 + ‖d‖ ^ 2 + 2 * ⟪d, v z⟫_ℝ := by
    have hvz' : v z' = v z + d := by simp [d]
    rw [hvz', norm_add_sq_real, real_inner_comm]
    ring
  have hβ_vz : β • v z = (z' - z) - β • e := by
    rw [hz, add_sub_cancel_left, smul_add, add_sub_cancel_right]
  have hβ_inner : β * ⟪d, v z⟫_ℝ = ⟪z' - z, d⟫_ℝ - β * ⟪d, e⟫_ℝ := by
    calc β * ⟪d, v z⟫_ℝ = ⟪d, β • v z⟫_ℝ := (real_inner_smul_right d (v z) β).symm
      _ = ⟪d, (z' - z) - β • e⟫_ℝ := by rw [hβ_vz]
      _ = ⟪z' - z, d⟫_ℝ - β * ⟪d, e⟫_ℝ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm d (z' - z)]
  have hco : ⟪z' - z, d⟫_ℝ ≤ -lam * ‖d‖ ^ 2 := hv.inner_le z z'
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hinner_le : 2 * ⟪d, v z⟫_ℝ ≤ -(2 * lam / β) * ‖d‖ ^ 2 - 2 * ⟪d, e⟫_ℝ := by
    have h1 : β * (2 * ⟪d, v z⟫_ℝ) ≤ β * (-(2 * lam / β) * ‖d‖ ^ 2 - 2 * ⟪d, e⟫_ℝ) := by
      have hrew : β * (-(2 * lam / β) * ‖d‖ ^ 2 - 2 * ⟪d, e⟫_ℝ) =
          2 * (-lam * ‖d‖ ^ 2) - 2 * β * ⟪d, e⟫_ℝ := by
        field_simp [hβ_ne]
      linarith
    exact le_of_mul_le_mul_left h1 hβ_pos
  set c : ℝ := 2 * lam / β - 1
  have hlam_pos : 0 < lam := hv.lam_pos
  have hc_ge : lam / β ≤ c := by
    dsimp [c]
    have hdiv : 1 ≤ lam / β := (one_le_div hβ_pos).mpr hβ_le
    rw [mul_div_assoc]
    linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (div_pos hlam_pos hβ_pos) hc_ge
  have hquad : -c * ‖d‖ ^ 2 - 2 * ⟪d, e⟫_ℝ ≤ (1 / c) * ‖e‖ ^ 2 := by
    have hsq_nn : 0 ≤ ‖c • d + e‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow,
      real_inner_smul_left] at hsq_nn
    have hmul : c * (-c * ‖d‖ ^ 2 - 2 * ⟪d, e⟫_ℝ) ≤ c * ((1 / c) * ‖e‖ ^ 2) := by
      have hrhs : c * ((1 / c) * ‖e‖ ^ 2) = ‖e‖ ^ 2 := by
        field_simp [hc_pos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hc_pos
  have hinv_le : 1 / c ≤ β / lam := by
    rw [one_div_le hc_pos (div_pos hβ_pos hlam_pos), one_div_div]
    exact hc_ge
  have hce : (1 / c) * ‖e‖ ^ 2 ≤ (β / lam) * ‖e‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
  have hc_mul : -c * ‖d‖ ^ 2 = ‖d‖ ^ 2 - (2 * lam / β) * ‖d‖ ^ 2 := by
    dsimp [c]
    ring
  linarith

/-- Summability of the modified-iterate residual perturbation series
`t ↦ (stepsize T₀ b t / lam) * ‖v (x t) - v (x t - u t) + u t‖ ^ 2` from summability of
`t ↦ stepsize T₀ b t * ‖u t‖ ^ 2` (Appendix B-D, lines 752–755). -/
theorem summable_stepsize_mul_norm_e_sq {lam T₀ b : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) (hstep : IsAdmissibleStepsize lam T₀ b) (x : ℕ → E)
    {u : ℕ → E} (hu_sum : Summable (fun t ↦ stepsize T₀ b t * ‖u t‖ ^ 2)) :
    Summable (fun t ↦ (stepsize T₀ b t / lam) * ‖v (x t) - v (x t - u t) + u t‖ ^ 2) := by
  have hlam : 0 < lam := hv.lam_pos
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (div_nonneg (hstep.stepsize_nonneg t) hlam.le) (sq_nonneg _))
    (fun t ↦ ?_) (hu_sum.mul_left ((1 + 1 / lam) ^ 2 / lam))
  have he := norm_v_sub_v_add_sq_le hv (x t) (u t)
  have hmul := mul_le_mul_of_nonneg_left he (div_nonneg (hstep.stepsize_nonneg t) hlam.le)
  calc (stepsize T₀ b t / lam) * ‖v (x t) - v (x t - u t) + u t‖ ^ 2
      ≤ (stepsize T₀ b t / lam) * ((1 + 1 / lam) ^ 2 * ‖u t‖ ^ 2) := hmul
    _ = ((1 + 1 / lam) ^ 2 / lam) * (stepsize T₀ b t * ‖u t‖ ^ 2) := by ring

/-- Summability of the weighted modified-iterate gradient series
`t ↦ stepsize T₀ b t * ‖v (x t - u t)‖ ^ 2` from summability of
`t ↦ stepsize T₀ b t * ‖v (x t)‖ ^ 2` and `t ↦ stepsize T₀ b t * ‖u t‖ ^ 2` (Appendix B-D,
lines 729–739). -/
theorem summable_stepsize_mul_norm_v_z_sq {lam T₀ b : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) (hstep : IsAdmissibleStepsize lam T₀ b) {x u : ℕ → E}
    (hvx_sum : Summable (fun t ↦ stepsize T₀ b t * ‖v (x t)‖ ^ 2))
    (hu_sum : Summable (fun t ↦ stepsize T₀ b t * ‖u t‖ ^ 2)) :
    Summable (fun t ↦ stepsize T₀ b t * ‖v (x t - u t)‖ ^ 2) := by
  have hdom :
      Summable (fun t ↦ 2 * (stepsize T₀ b t * ‖v (x t)‖ ^ 2) +
        (2 / lam ^ 2) * (stepsize T₀ b t * ‖u t‖ ^ 2)) :=
    (hvx_sum.mul_left 2).add (hu_sum.mul_left (2 / lam ^ 2))
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (hstep.stepsize_nonneg t) (sq_nonneg _)) (fun t ↦ ?_) hdom
  have hle := mul_le_mul_of_nonneg_left
    (norm_v_sub_sq_le_two_mul_add hv (x t) (u t)) (hstep.stepsize_nonneg t)
  linarith

/-- Pathwise vanishing of `‖v (x t - u t)‖`: if `t ↦ stepsize T₀ b t * ‖v (x t)‖ ^ 2` and
`t ↦ stepsize T₀ b t * ‖u t‖ ^ 2` are summable and the modified iterates `z t = x t - u t` satisfy
the one-step quasi-Fejér bound `hz_step`, then `‖v (x t - u t)‖ → 0`. -/
theorem tendsto_norm_v_z_zero {lam T₀ b : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) (hstep : IsAdmissibleStepsize lam T₀ b) {x u : ℕ → E}
    (hvx_sum : Summable (fun t ↦ stepsize T₀ b t * ‖v (x t)‖ ^ 2))
    (hu_sum : Summable (fun t ↦ stepsize T₀ b t * ‖u t‖ ^ 2))
    (hz_step : ∀ t, ‖v (x (t + 1) - u (t + 1))‖ ^ 2 ≤
      ‖v (x t - u t)‖ ^ 2 +
        (stepsize T₀ b t / lam) * ‖v (x t) - v (x t - u t) + u t‖ ^ 2) :
    Tendsto (fun t ↦ ‖v (x t - u t)‖) atTop (𝓝 0) := by
  have hlam : 0 < lam := hv.lam_pos
  have he_sum := summable_stepsize_mul_norm_e_sq hv hstep x hu_sum
  have hvz_sum := summable_stepsize_mul_norm_v_z_sq hv hstep hvx_sum hu_sum
  have hrec : ∀ t, ‖v (x (t + 1) - u (t + 1))‖ ^ 2 ≤
      ‖v (x t - u t)‖ ^ 2 - (0 : ℕ → ℝ) t +
        (stepsize T₀ b t / lam) * ‖v (x t) - v (x t - u t) + u t‖ ^ 2 := fun t ↦ by
    simpa using hz_step t
  obtain ⟨-, -, ⟨l, -, hl⟩⟩ := quasi_fejer_additive
    (u := fun t ↦ ‖v (x t - u t)‖ ^ 2) (b := fun _ ↦ 0)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
    (fun t ↦ mul_nonneg (div_nonneg (hstep.stepsize_nonneg t) hlam.le) (sq_nonneg _))
    hrec he_sum
  have hsq_zero : Tendsto (fun t ↦ ‖v (x t - u t)‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_zero_of_tendsto_of_summable_mul (fun _ ↦ sq_nonneg _) hstep.stepsize_nonneg
      hstep.not_summable_stepsize hvz_sum hl).2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Pathwise vanishing of `‖v (x t)‖`: under the hypotheses of `tendsto_norm_v_z_zero` and
convergence of `‖u t‖ ^ 2`, the residual norm `‖v (x t)‖` converges to `0`. -/
theorem tendsto_norm_v_x_zero {lam T₀ b : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) (hstep : IsAdmissibleStepsize lam T₀ b) {x u : ℕ → E}
    (hvx_sum : Summable (fun t ↦ stepsize T₀ b t * ‖v (x t)‖ ^ 2))
    (hu_sum : Summable (fun t ↦ stepsize T₀ b t * ‖u t‖ ^ 2))
    (hu_conv : ∃ lu ≥ 0, Tendsto (fun t ↦ ‖u t‖ ^ 2) atTop (𝓝 lu))
    (hz_step : ∀ t, ‖v (x (t + 1) - u (t + 1))‖ ^ 2 ≤
      ‖v (x t - u t)‖ ^ 2 +
        (stepsize T₀ b t / lam) * ‖v (x t) - v (x t - u t) + u t‖ ^ 2) :
    Tendsto (fun t ↦ ‖v (x t)‖) atTop (𝓝 0) := by
  have hvz_zero := tendsto_norm_v_z_zero hv hstep hvx_sum hu_sum hz_step
  have hu_zero := tendsto_norm_u_zero hstep hu_sum hu_conv
  have hrhs : Tendsto (fun t ↦ ‖v (x t - u t)‖ + (1 / lam) * ‖u t‖) atTop (𝓝 0) := by
    simpa using hvz_zero.add (hu_zero.const_mul (1 / lam))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hrhs
  have h1 : ‖v (x t)‖ ≤ ‖v (x t - u t)‖ + ‖v (x t) - v (x t - u t)‖ := by
    simpa only [add_sub_cancel] using norm_add_le (v (x t - u t)) (v (x t) - v (x t - u t))
  linarith [norm_v_sub_le_of_sub hv (x t) (u t)]

/-- Proper-space topological bridge: in a proper real inner product space $E$, if $v$ is a
$\lambda$-co-coercive game operator, the sequence `x : ℕ → E` is bounded, and `‖v (x t)‖ → 0`, then
`Metric.infDist (x t) (nashEqSet v) → 0` (Appendix A-A, lines 436–438). -/
theorem tendsto_infDist_nashEqSet_zero [ProperSpace E] {lam : ℝ} {v : E → E} {x : ℕ → E}
    (hv : IsCocoerciveGameOp lam v) (hbdd : Bornology.IsBounded (Set.range x))
    (hvx : Tendsto (fun t ↦ ‖v (x t)‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ Metric.infDist (x t) (nashEqSet v)) atTop (𝓝 0) := by
  have hcomp : IsCompact (closure (Set.range x)) := hbdd.isCompact_closure
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨xLim, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self (ν k))
  have hv_lim₁ : Tendsto (fun k ↦ ‖v (x (ν (φ k)))‖) atTop (𝓝 ‖v xLim‖) :=
    (hv.continuous.norm.tendsto xLim).comp hlim
  have hv_lim₂ : Tendsto (fun k ↦ ‖v (x (ν (φ k)))‖) atTop (𝓝 0) :=
    hvx.comp (hν.comp hφ.tendsto_atTop)
  have hxLim_mem : xLim ∈ nashEqSet v :=
    norm_eq_zero.mp (tendsto_nhds_unique hv_lim₁ hv_lim₂)
  have hinf_lim :
      Tendsto (fun k ↦ Metric.infDist (x (ν (φ k))) (nashEqSet v)) atTop
        (𝓝 (Metric.infDist xLim (nashEqSet v))) :=
    ((Metric.continuous_infDist_pt (nashEqSet v)).tendsto xLim).comp hlim
  rw [Metric.infDist_zero_of_mem hxLim_mem] at hinf_lim
  exact ⟨φ, hinf_lim⟩

/-- Complete deterministic single-path convergence theorem (Appendix A-A, lines 430–438): along any
sample path satisfying Robbins–Siegmund Lyapunov convergence `hx_conv`, weighted residual
summability `hvx_sum`, noise-average summability and convergence `hu_sum`, `hu_conv`, and the
modified-iterate one-step inequality `hz_step`, the trajectory `x` is bounded, `‖u t‖ → 0`,
`‖v (x t - u t)‖ → 0`, `‖v (x t)‖ → 0`, and `Metric.infDist (x t) (nashEqSet v) → 0`. -/
theorem pathwise_tendsto_infDist_nashEqSet_zero [ProperSpace E] {lam T₀ b : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) (hstep : IsAdmissibleStepsize lam T₀ b)
    {xStar : E} {x u : ℕ → E}
    (hx_conv : ∃ l ≥ 0, Tendsto (fun t ↦ ‖x t - xStar‖ ^ 2) atTop (𝓝 l))
    (hvx_sum : Summable (fun t ↦ stepsize T₀ b t * ‖v (x t)‖ ^ 2))
    (hu_sum : Summable (fun t ↦ stepsize T₀ b t * ‖u t‖ ^ 2))
    (hu_conv : ∃ lu ≥ 0, Tendsto (fun t ↦ ‖u t‖ ^ 2) atTop (𝓝 lu))
    (hz_step : ∀ t, ‖v (x (t + 1) - u (t + 1))‖ ^ 2 ≤
      ‖v (x t - u t)‖ ^ 2 +
        (stepsize T₀ b t / lam) * ‖v (x t) - v (x t - u t) + u t‖ ^ 2) :
    Bornology.IsBounded (Set.range x) ∧
      Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖v (x t - u t)‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖v (x t)‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (x t) (nashEqSet v)) atTop (𝓝 0) := by
  have hbdd := isBounded_range_of_tendsto_norm_sub_sq hx_conv
  have hu0 := tendsto_norm_u_zero hstep hu_sum hu_conv
  have hvz0 := tendsto_norm_v_z_zero hv hstep hvx_sum hu_sum hz_step
  have hvx0 := tendsto_norm_v_x_zero hv hstep hvx_sum hu_sum hu_conv hz_step
  exact ⟨hbdd, hu0, hvz0, hvx0, tendsto_infDist_nashEqSet_zero hv hbdd hvx0⟩

/-- Pointwise convergence refinement in `[ProperSpace E]`: if `v` is a $\lambda$-co-coercive game
operator, `Set.range x` is bounded, `‖v (x t)‖ → 0`, and for every `y ∈ nashEqSet v` the squared
distance `‖x t - y‖ ^ 2` converges, then `x` converges to a specific Nash equilibrium
`xStar ∈ nashEqSet v`. -/
theorem exists_mem_nashEqSet_and_tendsto [ProperSpace E] {lam : ℝ} {v : E → E} {x : ℕ → E}
    (hv : IsCocoerciveGameOp lam v) (hbdd : Bornology.IsBounded (Set.range x))
    (hvx : Tendsto (fun t ↦ ‖v (x t)‖) atTop (𝓝 0))
    (hdist : ∀ y ∈ nashEqSet v, ∃ ly, Tendsto (fun t ↦ ‖x t - y‖ ^ 2) atTop (𝓝 ly)) :
    ∃ xStar ∈ nashEqSet v, Tendsto x atTop (𝓝 xStar) := by
  have hcomp : IsCompact (closure (Set.range x)) := hbdd.isCompact_closure
  obtain ⟨xStar, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq fun t ↦ subset_closure (mem_range_self t)
  have hv_lim₁ : Tendsto (fun k ↦ ‖v (x (φ k))‖) atTop (𝓝 ‖v xStar‖) :=
    (hv.continuous.norm.tendsto xStar).comp hlim
  have hv_lim₂ : Tendsto (fun k ↦ ‖v (x (φ k))‖) atTop (𝓝 0) :=
    hvx.comp hφ.tendsto_atTop
  have hxStar : xStar ∈ nashEqSet v :=
    norm_eq_zero.mp (tendsto_nhds_unique hv_lim₁ hv_lim₂)
  obtain ⟨l, hl⟩ := hdist xStar hxStar
  have hsub_sq : Tendsto (fun k ↦ ‖x (φ k) - xStar‖ ^ 2) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun k ↦ ‖x (φ k) - xStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim
    simpa using hnorm0.pow 2
  have hl_eq : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hsub_sq
  rw [hl_eq] at hl
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hl
  rw [Real.sqrt_zero] at hsqrt
  have hnorm_zero : Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 0) :=
    hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨xStar, hxStar, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero⟩

/-- Pointwise convergence to a Nash equilibrium from anchor-distance convergence on a dense subset
`D` of `nashEqSet v` in `[ProperSpace E]`. -/
theorem exists_mem_nashEqSet_and_tendsto_of_subset_closure [ProperSpace E] {lam : ℝ} {v : E → E}
    {x : ℕ → E} {D : Set E} (hv : IsCocoerciveGameOp lam v)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hvx : Tendsto (fun t ↦ ‖v (x t)‖) atTop (𝓝 0))
    (hD_sub : nashEqSet v ⊆ closure D)
    (hD : ∀ y ∈ D, ∃ ly, Tendsto (fun t ↦ ‖x t - y‖ ^ 2) atTop (𝓝 ly)) :
    ∃ xStar ∈ nashEqSet v, Tendsto x atTop (𝓝 xStar) := by
  have hD_norm : ∀ y ∈ D, ∃ ly, Tendsto (fun t ↦ ‖x t - y‖) atTop (𝓝 ly) := fun y hy ↦ by
    obtain ⟨ly, hly⟩ := hD y hy
    have hsqrt := (Real.continuous_sqrt.tendsto ly).comp hly
    exact ⟨Real.sqrt ly, hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)⟩
  have hnash_norm := forall_mem_nashEqSet_exists_tendsto_norm_sub_of_subset_closure hD_sub hD_norm
  refine exists_mem_nashEqSet_and_tendsto hv hbdd hvx fun y hy ↦ ?_
  obtain ⟨ly, hly⟩ := hnash_norm y hy
  exact ⟨ly ^ 2, hly.pow 2⟩

end TrajectoryConvergence

/-! ### 3. Deterministic Rate Algebra Engine for Theorem 2, Lemma 5, and Theorem 3 -/

section RateAlgebra

/-! #### Time-Average Rate Deduction (Theorem 2, Appendix A-B lines 441–461) -/

/-- Explicit time-average rate constant $C_1 = \Gamma_2 T_0^b$ (Appendix A-B, line 461). -/
@[expose, nolint defsWithUnderscore]
noncomputable def timeAvgConstC₁ (T₀ b Γ₂ : ℝ) : ℝ :=
  Γ₂ * T₀ ^ b

/-- Definitional unfolding of `timeAvgConstC₁`. -/
theorem timeAvgConstC₁_def (T₀ b Γ₂ : ℝ) :
    timeAvgConstC₁ T₀ b Γ₂ = Γ₂ * T₀ ^ b :=
  rfl

/-- Evaluation of `timeAvgConstC₁`. -/
@[simp, grind =]
theorem timeAvgConstC₁_apply (T₀ b Γ₂ : ℝ) :
    timeAvgConstC₁ T₀ b Γ₂ = Γ₂ * T₀ ^ b :=
  rfl

/-- Nonnegativity of `timeAvgConstC₁` for `0 ≤ T₀` and `0 ≤ Γ₂`. -/
theorem timeAvgConstC₁_nonneg {T₀ b Γ₂ : ℝ} (hT₀ : 0 ≤ T₀) (hΓ₂ : 0 ≤ Γ₂) :
    0 ≤ timeAvgConstC₁ T₀ b Γ₂ :=
  mul_nonneg hΓ₂ (Real.rpow_nonneg hT₀ b)

/-- Strict positivity of `timeAvgConstC₁` for `0 < T₀` and `0 < Γ₂`. -/
theorem timeAvgConstC₁_pos {T₀ b Γ₂ : ℝ} (hT₀ : 0 < T₀) (hΓ₂ : 0 < Γ₂) :
    0 < timeAvgConstC₁ T₀ b Γ₂ :=
  mul_pos hΓ₂ (Real.rpow_pos_of_pos hT₀ b)

/-- Since `stepsize T₀ b` is non-increasing, a uniform bound $\sum_{i=0}^t \beta_i E_i \le \Gamma_2$
on nonnegative terms $E_i \ge 0$ implies $\beta_t \sum_{i=0}^t E_i \le \Gamma_2$ (Appendix A-B,
lines 447–454). -/
theorem stepsize_mul_sum_le_of_weighted_sum_le {lam T₀ b Γ₂ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ b) {Ex : ℕ → ℝ} (hEx : ∀ i, 0 ≤ Ex i)
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ex i ≤ Γ₂) (t : ℕ) :
    stepsize T₀ b t * (∑ i ∈ Finset.range (t + 1), Ex i) ≤ Γ₂ := by
  calc stepsize T₀ b t * (∑ i ∈ Finset.range (t + 1), Ex i)
      = ∑ i ∈ Finset.range (t + 1), stepsize T₀ b t * Ex i := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ex i :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
          (hstep.antitone_stepsize (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (hEx i)
    _ ≤ Γ₂ := hsum t

/-- Time-average rate deduction (Theorem 2, Appendix A-B, lines 441–461): if
$\sum_{i=0}^t \beta_i E_i \le \Gamma_2$ for all $t$ with $E_i \ge 0$ and $\Gamma_2 \ge 0$, then
$\beta_t \sum_{i=0}^t E_i \le \Gamma_2$ and
$\frac{1}{t + 1} \sum_{i=0}^t E_i \le \frac{C_1}{(t + 1)^{1 - b}}$. -/
theorem time_avg_bound_of_weighted_sum_le {lam T₀ b Γ₂ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ b) (hΓ₂ : 0 ≤ Γ₂) {Ex : ℕ → ℝ} (hEx : ∀ i, 0 ≤ Ex i)
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ex i ≤ Γ₂) (t : ℕ) :
    stepsize T₀ b t * (∑ i ∈ Finset.range (t + 1), Ex i) ≤ Γ₂ ∧
      (1 / ((t : ℝ) + 1)) * (∑ i ∈ Finset.range (t + 1), Ex i) ≤
        timeAvgConstC₁ T₀ b Γ₂ / ((t : ℝ) + 1) ^ (1 - b) := by
  have h1 := stepsize_mul_sum_le_of_weighted_sum_le hstep hEx hsum t
  refine ⟨h1, ?_⟩
  have ht1 : 0 < (t : ℝ) + 1 := by positivity
  have hβ : 0 < stepsize T₀ b t := hstep.stepsize_pos t
  have hdiv :
      (1 / ((t : ℝ) + 1)) * (∑ i ∈ Finset.range (t + 1), Ex i) ≤
        Γ₂ / (((t : ℝ) + 1) * stepsize T₀ b t) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos ht1 hβ)]
    have heq :
        ((∑ i ∈ Finset.range (t + 1), Ex i) / ((t : ℝ) + 1)) * (((t : ℝ) + 1) * stepsize T₀ b t) =
          stepsize T₀ b t * (∑ i ∈ Finset.range (t + 1), Ex i) := by
      field_simp [ht1.ne']
    linarith
  exact hdiv.trans (div_mul_stepsize_le hstep.one_le_T₀ hstep.b_pos.le hΓ₂ t)

/-- Direct projection of the time-average rate inequality from
`time_avg_bound_of_weighted_sum_le`. -/
theorem time_avg_le_of_weighted_sum_le {lam T₀ b Γ₂ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ b) (hΓ₂ : 0 ≤ Γ₂) {Ex : ℕ → ℝ} (hEx : ∀ i, 0 ≤ Ex i)
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ex i ≤ Γ₂) (t : ℕ) :
    (1 / ((t : ℝ) + 1)) * (∑ i ∈ Finset.range (t + 1), Ex i) ≤
      timeAvgConstC₁ T₀ b Γ₂ / ((t : ℝ) + 1) ^ (1 - b) :=
  (time_avg_bound_of_weighted_sum_le hstep hΓ₂ hEx hsum t).2

/-! #### Modified-Iterate Last-Iterate Rate Deduction (Lemma 5, Appendix B-E lines 802–862) -/

/-- Modified-iterate last-iterate rate constant in Regime 1 ($b \in (1/2, 2/3)$, Appendix B-E,
line 858): $\Gamma_6 = \Gamma_4 T_0^b + \frac{\Gamma_5 T_0^b}{(1 - b)(2 - 3b)}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def modLastIterConstΓ₆ (T₀ b Γ₄ Γ₅ : ℝ) : ℝ :=
  Γ₄ * T₀ ^ b + Γ₅ * T₀ ^ b / ((1 - b) * (2 - 3 * b))

/-- Definitional unfolding of `modLastIterConstΓ₆`. -/
theorem modLastIterConstΓ₆_def (T₀ b Γ₄ Γ₅ : ℝ) :
    modLastIterConstΓ₆ T₀ b Γ₄ Γ₅ = Γ₄ * T₀ ^ b + Γ₅ * T₀ ^ b / ((1 - b) * (2 - 3 * b)) :=
  rfl

/-- Evaluation of `modLastIterConstΓ₆`. -/
@[simp, grind =]
theorem modLastIterConstΓ₆_apply (T₀ b Γ₄ Γ₅ : ℝ) :
    modLastIterConstΓ₆ T₀ b Γ₄ Γ₅ = Γ₄ * T₀ ^ b + Γ₅ * T₀ ^ b / ((1 - b) * (2 - 3 * b)) :=
  rfl

/-- Nonnegativity of `modLastIterConstΓ₆` for `0 ≤ T₀`, `b < 2 / 3`, `0 ≤ Γ₄`, and `0 ≤ Γ₅`. -/
theorem modLastIterConstΓ₆_nonneg {T₀ b Γ₄ Γ₅ : ℝ} (hT₀ : 0 ≤ T₀) (hb : b < 2 / 3)
    (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 ≤ modLastIterConstΓ₆ T₀ b Γ₄ Γ₅ := by
  have h1b : 0 < 1 - b := by linarith
  have h23b : 0 < 2 - 3 * b := by linarith
  rw [modLastIterConstΓ₆_apply]
  positivity

/-- Strict positivity of `modLastIterConstΓ₆` for `0 < T₀`, `b < 2 / 3`, `0 < Γ₄`, and `0 ≤ Γ₅`. -/
theorem modLastIterConstΓ₆_pos {T₀ b Γ₄ Γ₅ : ℝ} (hT₀ : 0 < T₀) (hb : b < 2 / 3)
    (hΓ₄ : 0 < Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 < modLastIterConstΓ₆ T₀ b Γ₄ Γ₅ := by
  have h1b : 0 < 1 - b := by linarith
  have h23b : 0 < 2 - 3 * b := by linarith
  rw [modLastIterConstΓ₆_apply]
  exact add_pos_of_pos_of_nonneg (mul_pos hΓ₄ (Real.rpow_pos_of_pos hT₀ b)) (by positivity)

/-- Modified-iterate last-iterate rate constant in Regime 2 ($b = 2/3$, Appendix B-E, line 859):
$\Gamma_7 = \frac{\Gamma_4 T_0^{2/3}}{\log 2} + 6 \Gamma_5 T_0^{2/3}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def modLastIterConstΓ₇ (T₀ Γ₄ Γ₅ : ℝ) : ℝ :=
  Γ₄ * T₀ ^ (2 / 3 : ℝ) / Real.log 2 + 6 * Γ₅ * T₀ ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `modLastIterConstΓ₇`. -/
theorem modLastIterConstΓ₇_def (T₀ Γ₄ Γ₅ : ℝ) :
    modLastIterConstΓ₇ T₀ Γ₄ Γ₅ =
      Γ₄ * T₀ ^ (2 / 3 : ℝ) / Real.log 2 + 6 * Γ₅ * T₀ ^ (2 / 3 : ℝ) :=
  rfl

/-- Evaluation of `modLastIterConstΓ₇`. -/
@[simp, grind =]
theorem modLastIterConstΓ₇_apply (T₀ Γ₄ Γ₅ : ℝ) :
    modLastIterConstΓ₇ T₀ Γ₄ Γ₅ =
      Γ₄ * T₀ ^ (2 / 3 : ℝ) / Real.log 2 + 6 * Γ₅ * T₀ ^ (2 / 3 : ℝ) :=
  rfl

/-- Nonnegativity of `modLastIterConstΓ₇` for `0 ≤ T₀`, `0 ≤ Γ₄`, and `0 ≤ Γ₅`. -/
theorem modLastIterConstΓ₇_nonneg {T₀ Γ₄ Γ₅ : ℝ} (hT₀ : 0 ≤ T₀) (hΓ₄ : 0 ≤ Γ₄)
    (hΓ₅ : 0 ≤ Γ₅) :
    0 ≤ modLastIterConstΓ₇ T₀ Γ₄ Γ₅ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [modLastIterConstΓ₇_apply]
  positivity

/-- Strict positivity of `modLastIterConstΓ₇` for `0 < T₀`, `0 < Γ₄`, and `0 ≤ Γ₅`. -/
theorem modLastIterConstΓ₇_pos {T₀ Γ₄ Γ₅ : ℝ} (hT₀ : 0 < T₀) (hΓ₄ : 0 < Γ₄)
    (hΓ₅ : 0 ≤ Γ₅) :
    0 < modLastIterConstΓ₇ T₀ Γ₄ Γ₅ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [modLastIterConstΓ₇_apply]
  exact add_pos_of_pos_of_nonneg
    (div_pos (mul_pos hΓ₄ (Real.rpow_pos_of_pos hT₀ _)) hlog2) (by positivity)

/-- Modified-iterate last-iterate rate constant in Regime 3 ($b \in (2/3, 1)$, Appendix B-E,
line 860):
$\Gamma_8 = \Gamma_4 T_0^b + \frac{\Gamma_5 T_0^b}{1 - b} \sum_{j=0}^\infty (j + 1)^{1 - 3b}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def modLastIterConstΓ₈ (T₀ b Γ₄ Γ₅ : ℝ) : ℝ :=
  Γ₄ * T₀ ^ b + (Γ₅ * T₀ ^ b / (1 - b)) * (∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b))

/-- Definitional unfolding of `modLastIterConstΓ₈`. -/
theorem modLastIterConstΓ₈_def (T₀ b Γ₄ Γ₅ : ℝ) :
    modLastIterConstΓ₈ T₀ b Γ₄ Γ₅ =
      Γ₄ * T₀ ^ b + (Γ₅ * T₀ ^ b / (1 - b)) * (∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b)) :=
  rfl

/-- Evaluation of `modLastIterConstΓ₈`. -/
@[simp, grind =]
theorem modLastIterConstΓ₈_apply (T₀ b Γ₄ Γ₅ : ℝ) :
    modLastIterConstΓ₈ T₀ b Γ₄ Γ₅ =
      Γ₄ * T₀ ^ b + (Γ₅ * T₀ ^ b / (1 - b)) * (∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b)) :=
  rfl

/-- Nonnegativity of `modLastIterConstΓ₈` for `0 ≤ T₀`, `b < 1`, `0 ≤ Γ₄`, and `0 ≤ Γ₅`. -/
theorem modLastIterConstΓ₈_nonneg {T₀ b Γ₄ Γ₅ : ℝ} (hT₀ : 0 ≤ T₀) (hb : b < 1)
    (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 ≤ modLastIterConstΓ₈ T₀ b Γ₄ Γ₅ := by
  have h1b : 0 < 1 - b := by linarith
  have htsum : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b) :=
    tsum_nonneg fun j ↦ Real.rpow_nonneg (by positivity) _
  rw [modLastIterConstΓ₈_apply]
  positivity

/-- Strict positivity of `modLastIterConstΓ₈` for `0 < T₀`, `b < 1`, `0 < Γ₄`, and `0 ≤ Γ₅`. -/
theorem modLastIterConstΓ₈_pos {T₀ b Γ₄ Γ₅ : ℝ} (hT₀ : 0 < T₀) (hb : b < 1)
    (hΓ₄ : 0 < Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 < modLastIterConstΓ₈ T₀ b Γ₄ Γ₅ := by
  have h1b : 0 < 1 - b := by linarith
  have htsum : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b) :=
    tsum_nonneg fun j ↦ Real.rpow_nonneg (by positivity) _
  rw [modLastIterConstΓ₈_apply]
  exact add_pos_of_pos_of_nonneg (mul_pos hΓ₄ (Real.rpow_pos_of_pos hT₀ b)) (by positivity)

/-- Weighted cumulative stepsize product bound for the modified-iterate residual sequence `Ez`
(Appendix B-E, lines 803–813):
$E_{z,t} \sum_{i=0}^t \beta_i \le
\Gamma_4 + \Gamma_5 \sum_{i=0}^{t-1} \beta_i \sum_{j=i}^{t-1} \beta_j^2$. -/
theorem Ez_mul_sum_stepsize_le {lam T₀ b Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ b) {Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤ Ez i)
    (t : ℕ) :
    Ez t * (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤
      Γ₄ + Γ₅ * ∑ i ∈ Finset.range t, stepsize T₀ b i *
        ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2 := by
  have hrange_t :
      Ez t * (∑ i ∈ Finset.range t, stepsize T₀ b i) ≤
        (∑ i ∈ Finset.range t, stepsize T₀ b i * Ez i) +
          Γ₅ * ∑ i ∈ Finset.range t, stepsize T₀ b i *
            ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hit : i ≤ t := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hle : Ez t ≤ Ez i + Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) :=
      sub_le_iff_le_add.mp (hdiff t i hit)
    have hmul := mul_le_mul_of_nonneg_left hle (hstep.stepsize_nonneg i)
    linarith
  rw [Finset.sum_range_succ, mul_add]
  have hsum_succ :
      (∑ i ∈ Finset.range t, stepsize T₀ b i * Ez i) + stepsize T₀ b t * Ez t =
        ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ez i :=
    (Finset.sum_range_succ (fun i ↦ stepsize T₀ b i * Ez i) t).symm
  linarith [hsum t]

/-- Division form of `Ez_mul_sum_stepsize_le` (Appendix B-E, line 814):
$E_{z,t} \le \frac{\Gamma_4}{\sum_{i=0}^t \beta_i} +
\Gamma_5 \frac{\sum_{i=0}^{t-1} \beta_i \sum_{j=i}^{t-1} \beta_j^2}{\sum_{i=0}^t \beta_i}$. -/
theorem Ez_le_div_sum_stepsize_add {lam T₀ b Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ b) {Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤ Ez i)
    (t : ℕ) :
    Ez t ≤ Γ₄ / (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) +
      Γ₅ * (∑ i ∈ Finset.range t, stepsize T₀ b i *
        ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) /
        (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) := by
  have hsum_pos : 0 < ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i := by
    have hpos : 0 < ((t : ℝ) + 1) * stepsize T₀ b t :=
      mul_pos (by positivity) (hstep.stepsize_pos t)
    exact hpos.trans_le (le_sum_stepsize hstep.T₀_pos hstep.b_pos.le t)
  rw [← add_div, le_div_iff₀ hsum_pos]
  exact Ez_mul_sum_stepsize_le hstep hsum hdiff t

/-- Lemma 5 in Regime 1 ($b \in (1/2, 2/3)$, Appendix B-E, lines 848–858): for all $t \ge 0$,
$E_{z,t} \le \frac{\Gamma_6}{(t + 1)^{2b - 1}}$. -/
theorem Ez_le_of_lt_two_thirds {lam T₀ b Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ b) (hb : b < 2 / 3) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅)
    {Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤ Ez i)
    (t : ℕ) :
    Ez t ≤ modLastIterConstΓ₆ T₀ b Γ₄ Γ₅ / ((t : ℝ) + 1) ^ (2 * b - 1) := by
  have hT₀ : 1 ≤ T₀ := hstep.one_le_T₀
  have hT₀_nn : 0 ≤ T₀ := hstep.T₀_nonneg
  have hterm1 :
      Γ₄ / (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤
        Γ₄ * T₀ ^ b / ((t : ℝ) + 1) ^ (2 * b - 1) := by
    have h1 := div_sum_stepsize_le hT₀ hstep.b_pos.le hΓ₄ t
    have h2 := mul_le_mul_of_nonneg_left
      (one_div_rpow_one_sub_le_one_div_rpow_two_mul_sub_one hb t)
      (by positivity : 0 ≤ Γ₄ * T₀ ^ b)
    exact (h1.trans_eq (div_eq_mul_one_div _ _)).trans
      (h2.trans_eq (div_eq_mul_one_div _ _).symm)
  have hterm2 :
      Γ₅ * (∑ i ∈ Finset.range t, stepsize T₀ b i *
          ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) /
          (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤
        (Γ₅ * T₀ ^ b / ((1 - b) * (2 - 3 * b))) / ((t : ℝ) + 1) ^ (2 * b - 1) := by
    rw [mul_div_assoc]
    have hdouble := mul_le_mul_of_nonneg_left
      (double_sum_div_sum_stepsize_le_of_lt_two_thirds hT₀ hstep.half_lt_b hb t) hΓ₅
    exact hdouble.trans_eq (by ring)
  have hbase := (Ez_le_div_sum_stepsize_add hstep hsum hdiff t).trans (add_le_add hterm1 hterm2)
  exact hbase.trans_eq (by rw [modLastIterConstΓ₆_apply, add_div])

/-- Common logarithmic combination helper for Regime 2 ($b = 2/3$). -/
private lemma Ez_le_of_eq_two_thirds_aux {lam T₀ Γ₄ Γ₅ L : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ (2 / 3)) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅)
    {Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) ≤ Ez i)
    {t : ℕ} (hL : Real.log 2 ≤ L)
    (hdouble : (∑ i ∈ Finset.range t, stepsize T₀ (2 / 3) i *
        ∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) /
        (∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i) ≤
      6 * T₀ ^ (2 / 3 : ℝ) * L / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) :
    Ez t ≤ modLastIterConstΓ₇ T₀ Γ₄ Γ₅ * L / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have hT₀ : 1 ≤ T₀ := hstep.one_le_T₀
  have hT₀_nn : 0 ≤ T₀ := hstep.T₀_nonneg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : 1 ≤ L / Real.log 2 := (one_le_div hlog2_pos).mpr hL
  have hterm1 :
      Γ₄ / (∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i) ≤
        (Γ₄ * T₀ ^ (2 / 3 : ℝ) / Real.log 2) * L / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    have h1 := div_sum_stepsize_le hT₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hΓ₄ t
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at h1
    have h2 : Γ₄ * T₀ ^ (2 / 3 : ℝ) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) ≤
        (Γ₄ * T₀ ^ (2 / 3 : ℝ) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) * (L / Real.log 2) :=
      le_mul_of_one_le_right (by positivity) hlog_ge
    exact h1.trans (h2.trans_eq (by ring))
  have hterm2 :
      Γ₅ * (∑ i ∈ Finset.range t, stepsize T₀ (2 / 3) i *
          ∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) /
          (∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i) ≤
        (6 * Γ₅ * T₀ ^ (2 / 3 : ℝ)) * L / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hdouble hΓ₅).trans_eq (by ring)
  have hbase := (Ez_le_div_sum_stepsize_add hstep hsum hdiff t).trans (add_le_add hterm1 hterm2)
  exact hbase.trans_eq (by rw [modLastIterConstΓ₇_apply]; ring)

/-- Lemma 5 in Regime 2 ($b = 2/3$, Appendix B-E, lines 848–859) with $\log(t + 1)$ for all
$t \ge 1$:
$E_{z,t} \le \frac{\Gamma_7 \log(t + 1)}{(t + 1)^{1/3}}$. -/
theorem Ez_le_of_eq_two_thirds {lam T₀ Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ (2 / 3)) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅)
    {Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) ≤ Ez i)
    {t : ℕ} (ht : 1 ≤ t) :
    Ez t ≤ modLastIterConstΓ₇ T₀ Γ₄ Γ₅ * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  exact Ez_le_of_eq_two_thirds_aux hstep hΓ₄ hΓ₅ hsum hdiff (Real.log_le_log zero_lt_two ht2)
    (double_sum_div_sum_stepsize_le_of_eq_two_thirds hstep.one_le_T₀ t)

/-- Lemma 5 in Regime 2 ($b = 2/3$, Appendix B-E, lines 848–859) valid for all $t \ge 0$ with
shifted logarithm $\log(t + 2)$:
$E_{z,t} \le \frac{\Gamma_7 \log(t + 2)}{(t + 1)^{1/3}}$. -/
theorem Ez_le_of_eq_two_thirds_log_add_two {lam T₀ Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ (2 / 3)) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅)
    {Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) ≤ Ez i)
    (t : ℕ) :
    Ez t ≤ modLastIterConstΓ₇ T₀ Γ₄ Γ₅ * Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) + 2 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  exact Ez_le_of_eq_two_thirds_aux hstep hΓ₄ hΓ₅ hsum hdiff (Real.log_le_log zero_lt_two ht2)
    (double_sum_div_sum_stepsize_le_of_eq_two_thirds_log_add_two hstep.one_le_T₀ t)

/-- Lemma 5 in Regime 3 ($b \in (2/3, 1)$, Appendix B-E, lines 848–860): for all $t \ge 0$,
$E_{z,t} \le \frac{\Gamma_8}{(t + 1)^{1 - b}}$. -/
theorem Ez_le_of_two_thirds_lt {lam T₀ b Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ b) (hb : 2 / 3 < b) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅)
    {Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤ Ez i)
    (t : ℕ) :
    Ez t ≤ modLastIterConstΓ₈ T₀ b Γ₄ Γ₅ / ((t : ℝ) + 1) ^ (1 - b) := by
  have hT₀ : 1 ≤ T₀ := hstep.one_le_T₀
  have hterm1 := div_sum_stepsize_le hT₀ hstep.b_pos.le hΓ₄ t
  have hterm2 :
      Γ₅ * (∑ i ∈ Finset.range t, stepsize T₀ b i *
          ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) /
          (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤
        ((Γ₅ * T₀ ^ b / (1 - b)) * (∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b))) /
          ((t : ℝ) + 1) ^ (1 - b) := by
    rw [mul_div_assoc]
    have hdouble := mul_le_mul_of_nonneg_left
      (double_sum_div_sum_stepsize_le_of_two_thirds_lt hT₀ hb hstep.b_lt_one t) hΓ₅
    exact hdouble.trans_eq (by ring)
  have hbase := (Ez_le_div_sum_stepsize_add hstep hsum hdiff t).trans (add_le_add hterm1 hterm2)
  exact hbase.trans_eq (by rw [modLastIterConstΓ₈_apply, add_div])

/-! #### Original-Iterate Last-Iterate Rate Deduction (Theorem 3, Appendix A-C lines 494–535) -/

/-- Original-iterate last-iterate rate constant in Regime 1 ($b \in (1/2, 2/3)$, Appendix A-C,
line 530): $C_2 = 2 \Gamma_6 + \frac{2 \Gamma_3}{\lambda^2}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lastIterConstC₂ (lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ) : ℝ :=
  2 * modLastIterConstΓ₆ T₀ b Γ₄ Γ₅ + 2 * Γ₃ / lam ^ 2

/-- Definitional unfolding of `lastIterConstC₂`. -/
theorem lastIterConstC₂_def (lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ) :
    lastIterConstC₂ lam T₀ b Γ₃ Γ₄ Γ₅ =
      2 * modLastIterConstΓ₆ T₀ b Γ₄ Γ₅ + 2 * Γ₃ / lam ^ 2 :=
  rfl

/-- Evaluation of `lastIterConstC₂`. -/
@[simp, grind =]
theorem lastIterConstC₂_apply (lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ) :
    lastIterConstC₂ lam T₀ b Γ₃ Γ₄ Γ₅ =
      2 * modLastIterConstΓ₆ T₀ b Γ₄ Γ₅ + 2 * Γ₃ / lam ^ 2 :=
  rfl

/-- Nonnegativity of `lastIterConstC₂`. -/
theorem lastIterConstC₂_nonneg {lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ} (hT₀ : 0 ≤ T₀) (hb : b < 2 / 3)
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 ≤ lastIterConstC₂ lam T₀ b Γ₃ Γ₄ Γ₅ := by
  have hΓ₆ := modLastIterConstΓ₆_nonneg hT₀ hb hΓ₄ hΓ₅
  rw [lastIterConstC₂_apply]
  positivity

/-- Strict positivity of `lastIterConstC₂`. -/
theorem lastIterConstC₂_pos {lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ} (hT₀ : 0 < T₀) (hb : b < 2 / 3)
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 < Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 < lastIterConstC₂ lam T₀ b Γ₃ Γ₄ Γ₅ := by
  have hΓ₆ := modLastIterConstΓ₆_pos hT₀ hb hΓ₄ hΓ₅
  rw [lastIterConstC₂_apply]
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- Original-iterate last-iterate rate constant in Regime 2 ($b = 2/3$, Appendix A-C, line 532):
$C_3 = 2 \Gamma_7 + \frac{2 \Gamma_3}{\lambda^2 \log 2}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lastIterConstC₃ (lam T₀ Γ₃ Γ₄ Γ₅ : ℝ) : ℝ :=
  2 * modLastIterConstΓ₇ T₀ Γ₄ Γ₅ + 2 * Γ₃ / (lam ^ 2 * Real.log 2)

/-- Definitional unfolding of `lastIterConstC₃`. -/
theorem lastIterConstC₃_def (lam T₀ Γ₃ Γ₄ Γ₅ : ℝ) :
    lastIterConstC₃ lam T₀ Γ₃ Γ₄ Γ₅ =
      2 * modLastIterConstΓ₇ T₀ Γ₄ Γ₅ + 2 * Γ₃ / (lam ^ 2 * Real.log 2) :=
  rfl

/-- Evaluation of `lastIterConstC₃`. -/
@[simp, grind =]
theorem lastIterConstC₃_apply (lam T₀ Γ₃ Γ₄ Γ₅ : ℝ) :
    lastIterConstC₃ lam T₀ Γ₃ Γ₄ Γ₅ =
      2 * modLastIterConstΓ₇ T₀ Γ₄ Γ₅ + 2 * Γ₃ / (lam ^ 2 * Real.log 2) :=
  rfl

/-- Nonnegativity of `lastIterConstC₃`. -/
theorem lastIterConstC₃_nonneg {lam T₀ Γ₃ Γ₄ Γ₅ : ℝ} (hT₀ : 0 ≤ T₀)
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 ≤ lastIterConstC₃ lam T₀ Γ₃ Γ₄ Γ₅ := by
  have hΓ₇ := modLastIterConstΓ₇_nonneg hT₀ hΓ₄ hΓ₅
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [lastIterConstC₃_apply]
  positivity

/-- Strict positivity of `lastIterConstC₃`. -/
theorem lastIterConstC₃_pos {lam T₀ Γ₃ Γ₄ Γ₅ : ℝ} (hT₀ : 0 < T₀)
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 < Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 < lastIterConstC₃ lam T₀ Γ₃ Γ₄ Γ₅ := by
  have hΓ₇ := modLastIterConstΓ₇_pos hT₀ hΓ₄ hΓ₅
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [lastIterConstC₃_apply]
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- Original-iterate last-iterate rate constant in Regime 3 ($b \in (2/3, 1)$, Appendix A-C,
line 534): $C_4 = 2 \Gamma_8 + \frac{2 \Gamma_3}{\lambda^2}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lastIterConstC₄ (lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ) : ℝ :=
  2 * modLastIterConstΓ₈ T₀ b Γ₄ Γ₅ + 2 * Γ₃ / lam ^ 2

/-- Definitional unfolding of `lastIterConstC₄`. -/
theorem lastIterConstC₄_def (lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ) :
    lastIterConstC₄ lam T₀ b Γ₃ Γ₄ Γ₅ =
      2 * modLastIterConstΓ₈ T₀ b Γ₄ Γ₅ + 2 * Γ₃ / lam ^ 2 :=
  rfl

/-- Evaluation of `lastIterConstC₄`. -/
@[simp, grind =]
theorem lastIterConstC₄_apply (lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ) :
    lastIterConstC₄ lam T₀ b Γ₃ Γ₄ Γ₅ =
      2 * modLastIterConstΓ₈ T₀ b Γ₄ Γ₅ + 2 * Γ₃ / lam ^ 2 :=
  rfl

/-- Nonnegativity of `lastIterConstC₄`. -/
theorem lastIterConstC₄_nonneg {lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ} (hT₀ : 0 ≤ T₀) (hb : b < 1)
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 ≤ lastIterConstC₄ lam T₀ b Γ₃ Γ₄ Γ₅ := by
  have hΓ₈ := modLastIterConstΓ₈_nonneg hT₀ hb hΓ₄ hΓ₅
  rw [lastIterConstC₄_apply]
  positivity

/-- Strict positivity of `lastIterConstC₄`. -/
theorem lastIterConstC₄_pos {lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ} (hT₀ : 0 < T₀) (hb : b < 1)
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 < Γ₄) (hΓ₅ : 0 ≤ Γ₅) :
    0 < lastIterConstC₄ lam T₀ b Γ₃ Γ₄ Γ₅ := by
  have hΓ₈ := modLastIterConstΓ₈_pos hT₀ hb hΓ₄ hΓ₅
  rw [lastIterConstC₄_apply]
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- Theorem 3 in Regime 1 ($b \in (1/2, 2/3)$, Appendix A-C, lines 511–530): for all $t \ge 0$,
$E_{x,t} \le \frac{C_2}{(t + 1)^{2b - 1}}$. -/
theorem Ex_le_of_lt_two_thirds {lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ b) (hb : b < 2 / 3)
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅)
    {Ex Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤ Ez i)
    (hx_le : ∀ t, Ex t ≤ 2 * Ez t + (2 / lam ^ 2) * (Γ₃ * stepsize T₀ b t))
    (t : ℕ) :
    Ex t ≤ lastIterConstC₂ lam T₀ b Γ₃ Γ₄ Γ₅ / ((t : ℝ) + 1) ^ (2 * b - 1) := by
  have hEz := Ez_le_of_lt_two_thirds hstep hb hΓ₄ hΓ₅ hsum hdiff t
  have hβ :=
    stepsize_le_one_div_rpow_two_mul_sub_one hstep.one_le_T₀ hstep.b_pos.le hstep.b_lt_one.le t
  have hterm2 :
      (2 / lam ^ 2) * (Γ₃ * stepsize T₀ b t) ≤
        (2 * Γ₃ / lam ^ 2) / ((t : ℝ) + 1) ^ (2 * b - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 2 * Γ₃ / lam ^ 2)
    refine (?_ : (2 / lam ^ 2) * (Γ₃ * stepsize T₀ b t) =
      (2 * Γ₃ / lam ^ 2) * stepsize T₀ b t).trans_le (hmul.trans_eq ?_)
    · ring
    · ring
  have hbase := (hx_le t).trans (add_le_add (mul_le_mul_of_nonneg_left hEz zero_le_two) hterm2)
  exact hbase.trans_eq (by rw [lastIterConstC₂_apply]; ring)

/-- Common logarithmic combination helper for Theorem 3 in Regime 2 ($b = 2/3$). -/
private lemma Ex_le_of_eq_two_thirds_aux {lam T₀ Γ₃ Γ₄ Γ₅ L : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ (2 / 3)) (hΓ₃ : 0 ≤ Γ₃)
    {Ex Ez : ℕ → ℝ}
    (hx_le : ∀ t, Ex t ≤ 2 * Ez t + (2 / lam ^ 2) * (Γ₃ * stepsize T₀ (2 / 3) t))
    {t : ℕ} (hL : Real.log 2 ≤ L)
    (hEz : Ez t ≤ modLastIterConstΓ₇ T₀ Γ₄ Γ₅ * L / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) :
    Ex t ≤ lastIterConstC₃ lam T₀ Γ₃ Γ₄ Γ₅ * L / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have hβ_base :=
    stepsize_le_one_div_rpow_one_sub hstep.one_le_T₀ (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3) t
  rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hβ_base
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : 1 ≤ L / Real.log 2 := (one_le_div hlog2_pos).mpr hL
  have hβ_log :
      stepsize T₀ (2 / 3) t ≤ (1 / Real.log 2) * L / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    have hmul : 1 / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) ≤
        (1 / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) * (L / Real.log 2) :=
      le_mul_of_one_le_right (by positivity) hlog_ge
    exact hβ_base.trans (hmul.trans_eq (by ring))
  have hterm2 :
      (2 / lam ^ 2) * (Γ₃ * stepsize T₀ (2 / 3) t) ≤
        (2 * Γ₃ / (lam ^ 2 * Real.log 2)) * L / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hβ_log (by positivity : 0 ≤ 2 * Γ₃ / lam ^ 2)
    refine (?_ : (2 / lam ^ 2) * (Γ₃ * stepsize T₀ (2 / 3) t) =
      (2 * Γ₃ / lam ^ 2) * stepsize T₀ (2 / 3) t).trans_le (hmul.trans_eq ?_)
    · ring
    · ring
  have hbase := (hx_le t).trans (add_le_add (mul_le_mul_of_nonneg_left hEz zero_le_two) hterm2)
  exact hbase.trans_eq (by rw [lastIterConstC₃_apply]; ring)

/-- Theorem 3 in Regime 2 ($b = 2/3$, Appendix A-C, lines 511–532) with $\log(t + 1)$ for all
$t \ge 1$:
$E_{x,t} \le \frac{C_3 \log(t + 1)}{(t + 1)^{1/3}}$. -/
theorem Ex_le_of_eq_two_thirds {lam T₀ Γ₃ Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ (2 / 3))
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅)
    {Ex Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) ≤ Ez i)
    (hx_le : ∀ t, Ex t ≤ 2 * Ez t + (2 / lam ^ 2) * (Γ₃ * stepsize T₀ (2 / 3) t))
    {t : ℕ} (ht : 1 ≤ t) :
    Ex t ≤ lastIterConstC₃ lam T₀ Γ₃ Γ₄ Γ₅ * Real.log ((t : ℝ) + 1) /
      ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  exact Ex_le_of_eq_two_thirds_aux hstep hΓ₃ hx_le (Real.log_le_log zero_lt_two ht2)
    (Ez_le_of_eq_two_thirds hstep hΓ₄ hΓ₅ hsum hdiff ht)

/-- Theorem 3 in Regime 2 ($b = 2/3$, Appendix A-C, lines 511–532) valid for all $t \ge 0$ with
shifted logarithm $\log(t + 2)$:
$E_{x,t} \le \frac{C_3 \log(t + 2)}{(t + 1)^{1/3}}$. -/
theorem Ex_le_of_eq_two_thirds_log_add_two {lam T₀ Γ₃ Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ (2 / 3))
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅)
    {Ex Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) ≤ Ez i)
    (hx_le : ∀ t, Ex t ≤ 2 * Ez t + (2 / lam ^ 2) * (Γ₃ * stepsize T₀ (2 / 3) t))
    (t : ℕ) :
    Ex t ≤ lastIterConstC₃ lam T₀ Γ₃ Γ₄ Γ₅ * Real.log ((t : ℝ) + 2) /
      ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) + 2 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  exact Ex_le_of_eq_two_thirds_aux hstep hΓ₃ hx_le (Real.log_le_log zero_lt_two ht2)
    (Ez_le_of_eq_two_thirds_log_add_two hstep hΓ₄ hΓ₅ hsum hdiff t)

/-- Theorem 3 in Regime 3 ($b \in (2/3, 1)$, Appendix A-C, lines 511–534): for all $t \ge 0$,
$E_{x,t} \le \frac{C_4}{(t + 1)^{1 - b}}$. -/
theorem Ex_le_of_two_thirds_lt {lam T₀ b Γ₃ Γ₄ Γ₅ : ℝ}
    (hstep : IsAdmissibleStepsize lam T₀ b) (hb : 2 / 3 < b)
    (hΓ₃ : 0 ≤ Γ₃) (hΓ₄ : 0 ≤ Γ₄) (hΓ₅ : 0 ≤ Γ₅)
    {Ex Ez : ℕ → ℝ}
    (hsum : ∀ t, ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i * Ez i ≤ Γ₄)
    (hdiff : ∀ t, ∀ i ≤ t, Ez t - Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤ Ez i)
    (hx_le : ∀ t, Ex t ≤ 2 * Ez t + (2 / lam ^ 2) * (Γ₃ * stepsize T₀ b t))
    (t : ℕ) :
    Ex t ≤ lastIterConstC₄ lam T₀ b Γ₃ Γ₄ Γ₅ / ((t : ℝ) + 1) ^ (1 - b) := by
  have hEz := Ez_le_of_two_thirds_lt hstep hb hΓ₄ hΓ₅ hsum hdiff t
  have hβ := stepsize_le_one_div_rpow_one_sub hstep.one_le_T₀ hstep.half_lt_b.le t
  have hterm2 :
      (2 / lam ^ 2) * (Γ₃ * stepsize T₀ b t) ≤
        (2 * Γ₃ / lam ^ 2) / ((t : ℝ) + 1) ^ (1 - b) := by
    have hmul := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 2 * Γ₃ / lam ^ 2)
    refine (?_ : (2 / lam ^ 2) * (Γ₃ * stepsize T₀ b t) =
      (2 * Γ₃ / lam ^ 2) * stepsize T₀ b t).trans_le (hmul.trans_eq ?_)
    · ring
    · ring
  have hbase := (hx_le t).trans (add_le_add (mul_le_mul_of_nonneg_left hEz zero_le_two) hterm2)
  exact hbase.trans_eq (by rw [lastIterConstC₄_apply]; ring)

end RateAlgebra

end Papers.arxiv_2604_19065
