module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan D. Bindoff, "A Flat Connection: The
   Pooling Factor and the Geometry of Centring in Hierarchical MCMC", arXiv:2606.19655 (v1),
   https://arxiv.org/abs/2606.19655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Analytic Connection, Curvature, and Prior Fraction for the Centred Logistic GLMM

This module formalizes the analytic geometry of the two-level centred logistic generalized linear
mixed model (GLMM) from Aidan D. Bindoff, *"A Flat Connection: The Pooling Factor and the Geometry
of Centring in Hierarchical MCMC"* (`arXiv:2606.19655v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_19655.invLogit`, `Papers.arxiv_2606_19655.logisticVar`,
  `Papers.arxiv_2606_19655.logisticVarDeriv`: the logistic sigmoid $\mathrm{logit}^{-1}(\eta)$,
  its Bernoulli variance weight $p(1 - p)$, and its third-derivative factor $p(1 - p)(1 - 2p)$,
  together with positivity bounds, the $1/4$ variance ceiling, and derivatives.
* `Papers.arxiv_2606_19655.bernoulliLogitLogLik`: the canonical Bernoulli logistic
  log-likelihood $y \log p + (1 - y) \log(1 - p)$, with first derivative $y - p$ and negative
  second derivative $p(1 - p)$ independent of $y$ (canonical-link equality of observed and
  expected Fisher information).
* `Papers.arxiv_2606_19655.glmmLinearPredictor`, `Papers.arxiv_2606_19655.glmmSuccessProb`,
  `Papers.arxiv_2606_19655.glmmGroupLikInfo`, `Papers.arxiv_2606_19655.glmmGroupLikInfoDeriv`,
  `Papers.arxiv_2606_19655.glmmLogPosterior`: the two-level centred logistic GLMM linear
  predictor, group success probabilities $p_{ji}$, group likelihood information
  $S_j = \sum_{i=1}^{n_j} p_{ji}(1 - p_{ji})$, its fiber derivative $S_j'$, and the full joint
  log-posterior density.
* `Papers.arxiv_2606_19655.glmmGFFEntry`, `Papers.arxiv_2606_19655.glmmGFFMatrix`,
  `Papers.arxiv_2606_19655.glmmGBFMu`, `Papers.arxiv_2606_19655.glmmGBFSigma`,
  `Papers.arxiv_2606_19655.glmmGBFMatrix`: the fiber-fiber and base-fiber Fisher metric blocks,
  and the partial-derivative theorems deriving every block from the negative Hessian of
  `glmmLogPosterior`.
* `Papers.arxiv_2606_19655.glmmConnMu`, `Papers.arxiv_2606_19655.glmmConnSigma`,
  `Papers.arxiv_2606_19655.glmmLinearisedCurvature`,
  `Papers.arxiv_2606_19655.glmmVerticalCurvature`,
  `Papers.arxiv_2606_19655.glmmFullCurvature`: the Ehresmann connection coefficients
  $A_{j,\mu}$ and $A_{j,\sigma}$, the fiber-frozen linearised curvature
  $F_j = -2 / (\sigma^5 G_{FF,j}^2) < 0$, the vertical curvature contribution
  $+2 / (\sigma^5 G_{FF,j}^2)$, and the exact cancellation $F_j^{\mathrm{full}} = 0$.
* `Papers.arxiv_2606_19655.priorFraction`, `Papers.arxiv_2606_19655.glmmPriorFraction`,
  `Papers.arxiv_2606_19655.circleLoopArea`,
  `Papers.arxiv_2606_19655.glmmStokesDisplacement`,
  `Papers.arxiv_2606_19655.glmmLinearisedHolonomyFactor`: the per-group prior fraction
  (pooling factor) $\pi_j \in (0, 1)$, its equivalence with the Gelman--Pardoe Gaussian pooling
  factor and with $A_{j,\mu}$, the identity $|F_j| = 2\pi_j^2/\sigma$, and the synthetic circular
  loop Stokes displacement and linearised holonomy factor.

## Source correspondence

* Section 5 — Analytic connection for the centred logistic GLMM.
* Section 5.1, Equations — Two-level logistic GLMM specification and log-posterior:
  `invLogit`, `bernoulliLogitLogLik`, `glmmLinearPredictor`, `glmmSuccessProb`,
  `glmmGroupLikInfo`, `glmmLogPosterior`.
* Section 5.2, Proposition 2 and Remark 3 — Fisher metric blocks derived by
  differentiating the log-posterior: `glmmGFFEntry`, `glmmGFFMatrix`, `glmmGBFMu`,
  `glmmGBFSigma`, `glmmGBFMatrix`, `deriv_glmmLogPosterior_alpha`,
  `neg_deriv_deriv_glmmLogPosterior_alpha_diag`,
  `neg_deriv_deriv_glmmLogPosterior_alpha_offDiag`,
  `neg_deriv_deriv_glmmLogPosterior_mu_alpha`,
  `neg_deriv_deriv_glmmLogPosterior_sigma_alpha`.
* Section 5.3, Equations — Ehresmann connection form:
  `glmmConnMu`, `glmmConnSigma`, `glmmConnMu_eq_neg_inv_mul_gbfMu`,
  `glmmConnSigma_eq_neg_inv_mul_gbfSigma`.
* Section 5.4, Proposition 3,
  Proposition 4, Remark 4,
  and Remark 5 — Linearised curvature $F_j = -2/(\sigma^5 G_{FF,j}^2)$
  and full curvature flatness $F_j^{\mathrm{full}} = 0$: `deriv_glmmConnSigma_mu`,
  `deriv_glmmConnMu_sigma`, `glmmLinearisedCurvature_eq_deriv_sub`,
  `glmmVerticalCurvature_eq_sub`, `glmmFullCurvature_eq_zero`,
  `glmmFullCurvature_group_eq_zero`.
* Section 5.5, Equation and
  Section 7.6 — Prior fraction $\pi_j$, Gelman--Pardoe pooling
  factor identity, and linearised curvature scaling $|F_j| = 2\pi_j^2/\sigma$:
  `priorFraction`, `glmmPriorFraction`, `priorFraction_eq_inv_one_add`,
  `gelmanPardoe_poolingFactor_eq_priorFraction`,
  `abs_glmmLinearisedCurvature_eq_two_mul_priorFraction_sq_div`.
* Section 5.6, Figure 4 — Synthetic
  circular loop Stokes displacement and linearised holonomy factor: `circleLoopArea`,
  `glmmStokesDisplacement`, `glmmLinearisedHolonomyFactor`.
-/

public section

namespace Papers.arxiv_2606_19655

open scoped BigOperators

/-! ### Section 5.1: Logistic Link Calculus and Two-Level Centred Logistic GLMM -/

/-- The inverse logit (logistic sigmoid) function $\mathrm{logit}^{-1}(\eta) = (1 +
e^{-\eta})^{-1}$. -/
noncomputable def invLogit (η : ℝ) : ℝ := (1 + Real.exp (-η))⁻¹
/-- Definitional unfolding of `invLogit`. -/
theorem invLogit_def (η : ℝ) : invLogit η = (1 + Real.exp (-η))⁻¹ := by rfl
/-- The Bernoulli variance weight $p(1 - p) = \mathrm{logit}^{-1}(\eta)(1 -
\mathrm{logit}^{-1}(\eta))$ associated with the canonical logistic link at linear predictor $\eta$.
-/
noncomputable def logisticVar (η : ℝ) : ℝ := invLogit η * (1 - invLogit η)
/-- Definitional unfolding of `logisticVar`. -/
theorem logisticVar_def (η : ℝ) : logisticVar η = invLogit η * (1 - invLogit η) := by rfl
/-- The derivative $p(1 - p)(1 - 2p)$ of the Bernoulli logistic variance weight with respect to the
linear predictor $\eta$. -/
noncomputable def logisticVarDeriv (η : ℝ) : ℝ :=
  invLogit η * (1 - invLogit η) * (1 - 2 * invLogit η)
/-- Definitional unfolding of `logisticVarDeriv`. -/
theorem logisticVarDeriv_def (η : ℝ) :
    logisticVarDeriv η = invLogit η * (1 - invLogit η) * (1 - 2 * invLogit η) := by rfl
/-- The denominator $1 + e^{-\eta}$ of the inverse logit is strictly positive. -/
private theorem one_add_exp_neg_pos (η : ℝ) : 0 < 1 + Real.exp (-η) := by
  linarith [Real.exp_pos (-η)]
/-- The denominator $1 + e^{-\eta}$ of the inverse logit is nonzero. -/
private theorem one_add_exp_neg_ne_zero (η : ℝ) : 1 + Real.exp (-η) ≠ 0 :=
  ne_of_gt (one_add_exp_neg_pos η)
/-- The inverse logit $\mathrm{logit}^{-1}(\eta)$ is strictly positive for all $\eta \in
\mathbb{R}$. -/
@[simp] theorem invLogit_pos (η : ℝ) : 0 < invLogit η := inv_pos.mpr (one_add_exp_neg_pos η)
/-- The inverse logit $\mathrm{logit}^{-1}(\eta)$ is nonzero for all $\eta \in \mathbb{R}$. -/
theorem invLogit_ne_zero (η : ℝ) : invLogit η ≠ 0 := ne_of_gt (invLogit_pos η)
/-- The inverse logit $\mathrm{logit}^{-1}(\eta)$ is strictly less than $1$ for all $\eta \in
\mathbb{R}$. -/
theorem invLogit_lt_one (η : ℝ) : invLogit η < 1 := by
  unfold invLogit; rw [inv_lt_one_iff₀]; exact Or.inr (by linarith [Real.exp_pos (-η)])
/-- Complement identity $1 - \mathrm{logit}^{-1}(\eta) = e^{-\eta} / (1 + e^{-\eta})$. -/
theorem one_sub_invLogit_eq (η : ℝ) : 1 - invLogit η = Real.exp (-η) / (1 + Real.exp (-η)) := by
  unfold invLogit; have hne : 1 + Real.exp (-η) ≠ 0 := one_add_exp_neg_ne_zero η; field_simp; ring
/-- Symmetry identity $1 - \mathrm{logit}^{-1}(\eta) = \mathrm{logit}^{-1}(-\eta)$. -/
theorem one_sub_invLogit_eq_invLogit_neg (η : ℝ) : 1 - invLogit η = invLogit (-η) := by
  have h1 : 1 + Real.exp (-η) ≠ 0 := one_add_exp_neg_ne_zero η
  have h2 : 1 + Real.exp η ≠ 0 := by simpa using one_add_exp_neg_ne_zero (-η)
  have hexp : Real.exp (-η) * Real.exp η = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [one_sub_invLogit_eq, invLogit, neg_neg, div_eq_iff h1, eq_inv_mul_iff_mul_eq₀ h2]
  linear_combination hexp
/-- The complementary probability $1 - \mathrm{logit}^{-1}(\eta)$ is strictly positive. -/
theorem one_sub_invLogit_pos (η : ℝ) : 0 < 1 - invLogit η := sub_pos.mpr (invLogit_lt_one η)
/-- The complementary probability $1 - \mathrm{logit}^{-1}(\eta)$ is nonzero. -/
theorem one_sub_invLogit_ne_zero (η : ℝ) : 1 - invLogit η ≠ 0 := ne_of_gt (one_sub_invLogit_pos η)
/-- At $\eta = 0$, the inverse logit takes the value $1/2$. -/
@[simp, grind =] theorem invLogit_zero : invLogit 0 = 1 / 2 := by unfold invLogit; norm_num
/-- The Bernoulli logistic variance weight $p(1 - p)$ is strictly positive for all $\eta \in
\mathbb{R}$. -/
@[simp] theorem logisticVar_pos (η : ℝ) : 0 < logisticVar η :=
  mul_pos (invLogit_pos η) (one_sub_invLogit_pos η)
/-- The Bernoulli logistic variance weight $p(1 - p)$ is nonnegative. -/
theorem logisticVar_nonneg (η : ℝ) : 0 ≤ logisticVar η := le_of_lt (logisticVar_pos η)
/-- The Bernoulli logistic variance weight satisfies $p(1 - p) \le 1/4$ for all $\eta \in
\mathbb{R}$, with equality at $\eta = 0$. -/
theorem logisticVar_le_quarter (η : ℝ) : logisticVar η ≤ 1 / 4 := by
  unfold logisticVar; linarith [sq_nonneg (invLogit η - 1 / 2)]
/-- At $\eta = 0$, the Bernoulli logistic variance weight attains its maximum value $1/4$. -/
@[simp, grind =] theorem logisticVar_zero : logisticVar 0 = 1 / 4 := by
  unfold logisticVar; rw [invLogit_zero]; norm_num
/-- At $\eta = 0$, the third-derivative factor $p(1 - p)(1 - 2p)$ vanishes. -/
@[simp, grind =] theorem logisticVarDeriv_zero : logisticVarDeriv 0 = 0 := by
  unfold logisticVarDeriv; rw [invLogit_zero]; norm_num
/-- The derivative of $\mathrm{logit}^{-1}(\eta)$ is $\mathrm{logit}^{-1}(\eta)(1 -
\mathrm{logit}^{-1}(\eta))$. -/
theorem hasDerivAt_invLogit (η : ℝ) : HasDerivAt invLogit (logisticVar η) η := by
  unfold invLogit; have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) η := (hasDerivAt_id η).neg
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-η) * (-1)) η :=
    (Real.hasDerivAt_exp (-η)).comp η hneg
  have hdenom : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (0 + Real.exp (-η) * (-1)) η :=
    (hasDerivAt_const η (1 : ℝ)).add hexp
  convert hdenom.inv (one_add_exp_neg_ne_zero η) using 1
  unfold logisticVar invLogit; have hne : 1 + Real.exp (-η) ≠ 0 := one_add_exp_neg_ne_zero η
  field_simp; ring
/-- `deriv` form of the derivative of `invLogit`. -/
@[simp, grind =]
theorem deriv_invLogit (η : ℝ) : deriv invLogit η = logisticVar η := (hasDerivAt_invLogit η).deriv
/-- The derivative of the Bernoulli variance weight `logisticVar` is `logisticVarDeriv`. -/
theorem hasDerivAt_logisticVar (η : ℝ) : HasDerivAt logisticVar (logisticVarDeriv η) η := by
  unfold logisticVar; have h1 : HasDerivAt invLogit (logisticVar η) η := hasDerivAt_invLogit η
  have h2 : HasDerivAt (fun x ↦ 1 - invLogit x) (0 - logisticVar η) η :=
    (hasDerivAt_const η (1 : ℝ)).sub h1
  convert h1.mul h2 using 1
  unfold logisticVar logisticVarDeriv; ring
/-- `deriv` form of the derivative of `logisticVar`. -/
@[simp, grind =] theorem deriv_logisticVar (η : ℝ) : deriv logisticVar η = logisticVarDeriv η :=
  (hasDerivAt_logisticVar η).deriv
/-- The derivative of $\log \mathrm{logit}^{-1}(\eta)$ is $1 - \mathrm{logit}^{-1}(\eta)$. -/
theorem hasDerivAt_log_invLogit (η : ℝ) :
    HasDerivAt (fun x ↦ Real.log (invLogit x)) (1 - invLogit η) η := by
  convert (hasDerivAt_invLogit η).log (invLogit_ne_zero η) using 1
  unfold logisticVar; have hne : invLogit η ≠ 0 := invLogit_ne_zero η; field_simp
/-- The derivative of $\log(1 - \mathrm{logit}^{-1}(\eta))$ is $-\mathrm{logit}^{-1}(\eta)$. -/
theorem hasDerivAt_log_one_sub_invLogit (η : ℝ) :
    HasDerivAt (fun x ↦ Real.log (1 - invLogit x)) (-invLogit η) η := by
  have hsub : HasDerivAt (fun x ↦ 1 - invLogit x) (0 - logisticVar η) η :=
    (hasDerivAt_const η (1 : ℝ)).sub (hasDerivAt_invLogit η)
  convert hsub.log (one_sub_invLogit_ne_zero η) using 1
  unfold logisticVar; have hne : 1 - invLogit η ≠ 0 := one_sub_invLogit_ne_zero η; field_simp; ring
/-- The single-observation Bernoulli log-likelihood under the canonical logit link: $\ell(y; \eta) =
y \log \mathrm{logit}^{-1}(\eta) + (1 - y) \log(1 - \mathrm{logit}^{-1}(\eta))$. -/
noncomputable def bernoulliLogitLogLik (y η : ℝ) : ℝ :=
  y * Real.log (invLogit η) + (1 - y) * Real.log (1 - invLogit η)
/-- Definitional unfolding of `bernoulliLogitLogLik`. -/
theorem bernoulliLogitLogLik_def (y η : ℝ) : bernoulliLogitLogLik y η =
      y * Real.log (invLogit η) + (1 - y) * Real.log (1 - invLogit η) := by rfl
/-- The score (first derivative with respect to the linear predictor $\eta$) of the Bernoulli
logistic log-likelihood is $y - \mathrm{logit}^{-1}(\eta)$. -/
theorem hasDerivAt_bernoulliLogitLogLik (y η : ℝ) :
    HasDerivAt (bernoulliLogitLogLik y) (y - invLogit η) η := by
  unfold bernoulliLogitLogLik; convert ((hasDerivAt_log_invLogit η).const_mul y).add
    ((hasDerivAt_log_one_sub_invLogit η).const_mul (1 - y)) using 1
  ring
/-- `deriv` form of the score of `bernoulliLogitLogLik`. -/
@[simp, grind =] theorem deriv_bernoulliLogitLogLik (y η : ℝ) :
    deriv (bernoulliLogitLogLik y) η = y - invLogit η := (hasDerivAt_bernoulliLogitLogLik y η).deriv
/-- The negative second derivative (observed Fisher information) of the Bernoulli logistic
log-likelihood with respect to $\eta$ equals $\mathrm{logit}^{-1}(\eta)(1 -
\mathrm{logit}^{-1}(\eta))$ and is independent of the observed response $y$, confirming that
observed and expected Fisher information coincide for the canonical logistic link. -/
@[simp, grind =] theorem neg_deriv_deriv_bernoulliLogitLogLik (y η : ℝ) :
    -deriv (deriv (bernoulliLogitLogLik y)) η = logisticVar η := by
  have hfun : deriv (bernoulliLogitLogLik y) = fun x ↦ y - invLogit x :=
    funext (deriv_bernoulliLogitLogLik y)
  have hd : HasDerivAt (fun x ↦ y - invLogit x) (0 - logisticVar η) η :=
    (hasDerivAt_const η y).sub (hasDerivAt_invLogit η)
  rw [hfun, hd.deriv]; ring
/-- Linear predictor $\eta_{ji} = \alpha_j + x_{ji}^\top \beta$ for observation $i$ in group $j$ of
the two-level centred logistic GLMM. -/
def glmmLinearPredictor {P : ℕ} (α_j : ℝ) (x_ji β : Fin P → ℝ) : ℝ :=
  α_j + ∑ p : Fin P, x_ji p * β p
/-- Definitional unfolding of `glmmLinearPredictor`. -/
theorem glmmLinearPredictor_def {P : ℕ} (α_j : ℝ) (x_ji β : Fin P → ℝ) :
    glmmLinearPredictor α_j x_ji β = α_j + ∑ p : Fin P, x_ji p * β p := by rfl
/-- Success probability $p_{ji} = \mathrm{logit}^{-1}(\alpha_j + x_{ji}^\top \beta)$ for observation
$i$ in group $j$. -/
noncomputable def glmmSuccessProb {P : ℕ} (α_j : ℝ) (x_ji β : Fin P → ℝ) : ℝ :=
  invLogit (glmmLinearPredictor α_j x_ji β)
/-- Definitional unfolding of `glmmSuccessProb`. -/
theorem glmmSuccessProb_def {P : ℕ} (α_j : ℝ) (x_ji β : Fin P → ℝ) :
    glmmSuccessProb α_j x_ji β = invLogit (glmmLinearPredictor α_j x_ji β) := by rfl
/-- Each observation's success probability $p_{ji}$ lies strictly in $(0, 1)$. -/
theorem glmmSuccessProb_pos {P : ℕ} (α_j : ℝ) (x_ji β : Fin P → ℝ) :
    0 < glmmSuccessProb α_j x_ji β := invLogit_pos _
/-- Each observation's success probability $p_{ji}$ is strictly less than $1$. -/
theorem glmmSuccessProb_lt_one {P : ℕ} (α_j : ℝ) (x_ji β : Fin P → ℝ) :
    glmmSuccessProb α_j x_ji β < 1 := invLogit_lt_one _
/-- Derivative of the linear predictor $\alpha_j + x_{ji}^\top \beta$ with respect to the group
effect $\alpha_j$. -/
theorem hasDerivAt_glmmLinearPredictor {P : ℕ} (α_j : ℝ) (x_ji β : Fin P → ℝ) :
    HasDerivAt (fun a ↦ glmmLinearPredictor a x_ji β) 1 α_j := by
  unfold glmmLinearPredictor; simpa using (hasDerivAt_id α_j).add_const (∑ p : Fin P, x_ji p * β p)
/-- Group likelihood Fisher information $S_j(\alpha_j) = \sum_{i=1}^{n_j} p_{ji}(1 - p_{ji})$ for
group $j$. -/
noncomputable def glmmGroupLikInfo {P : ℕ} (n_j : ℕ) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : ℝ :=
  ∑ i : Fin n_j, glmmSuccessProb α_j (x_j i) β * (1 - glmmSuccessProb α_j (x_j i) β)
/-- Definitional unfolding of `glmmGroupLikInfo`. -/
theorem glmmGroupLikInfo_def {P : ℕ} (n_j : ℕ) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : glmmGroupLikInfo n_j α_j x_j β =
      ∑ i : Fin n_j, glmmSuccessProb α_j (x_j i) β * (1 - glmmSuccessProb α_j (x_j i) β) := by rfl
/-- Rewriting `glmmGroupLikInfo` as a sum of `logisticVar` terms. -/
theorem glmmGroupLikInfo_eq_sum_logisticVar {P : ℕ} (n_j : ℕ) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : glmmGroupLikInfo n_j α_j x_j β =
      ∑ i : Fin n_j, logisticVar (glmmLinearPredictor α_j (x_j i) β) := by rfl
/-- Derivative $S_j'(\alpha_j) = \sum_{i=1}^{n_j} p_{ji}(1 - p_{ji})(1 - 2p_{ji})$ of the group
likelihood information with respect to the fiber coordinate $\alpha_j$. -/
noncomputable def glmmGroupLikInfoDeriv {P : ℕ} (n_j : ℕ) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : ℝ :=
  ∑ i : Fin n_j, logisticVarDeriv (glmmLinearPredictor α_j (x_j i) β)
/-- Definitional unfolding of `glmmGroupLikInfoDeriv`. -/
theorem glmmGroupLikInfoDeriv_def {P : ℕ} (n_j : ℕ) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : glmmGroupLikInfoDeriv n_j α_j x_j β =
      ∑ i : Fin n_j, logisticVarDeriv (glmmLinearPredictor α_j (x_j i) β) := by rfl
/-- The group likelihood information $S_j$ is always nonnegative. -/
theorem glmmGroupLikInfo_nonneg {P : ℕ} (n_j : ℕ) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : 0 ≤ glmmGroupLikInfo n_j α_j x_j β := by
  rw [glmmGroupLikInfo_eq_sum_logisticVar]; exact Finset.sum_nonneg fun i _ ↦ logisticVar_nonneg _
/-- The group likelihood information $S_j$ is strictly positive whenever the group has at least one
observation ($n_j > 0$). -/
theorem glmmGroupLikInfo_pos {P : ℕ} {n_j : ℕ} (hn : 0 < n_j) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : 0 < glmmGroupLikInfo n_j α_j x_j β := by
  rw [glmmGroupLikInfo_eq_sum_logisticVar]
  have : Nonempty (Fin n_j) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ ↦ logisticVar_pos _) Finset.univ_nonempty
/-- The group likelihood information $S_j$ is bounded above by $n_j / 4$. -/
theorem glmmGroupLikInfo_le_quarter_mul {P : ℕ} (n_j : ℕ) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    glmmGroupLikInfo n_j α_j x_j β ≤ (n_j : ℝ) * (1 / 4) := by
  rw [glmmGroupLikInfo_eq_sum_logisticVar]
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    logisticVar_le_quarter (glmmLinearPredictor α_j (x_j i) β)
/-- The derivative of `glmmGroupLikInfo` with respect to $\alpha_j$ is `glmmGroupLikInfoDeriv`. -/
theorem hasDerivAt_glmmGroupLikInfo {P : ℕ} (n_j : ℕ) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : HasDerivAt (fun a ↦ glmmGroupLikInfo n_j a x_j β)
      (glmmGroupLikInfoDeriv n_j α_j x_j β) α_j := by
  unfold glmmGroupLikInfo glmmGroupLikInfoDeriv
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n_j)),
      HasDerivAt (fun a ↦ glmmSuccessProb a (x_j i) β * (1 - glmmSuccessProb a (x_j i) β))
        (logisticVarDeriv (glmmLinearPredictor α_j (x_j i) β)) α_j := by
    intro i _; have hcomp := (hasDerivAt_logisticVar (glmmLinearPredictor α_j (x_j i) β)).comp α_j
      (hasDerivAt_glmmLinearPredictor α_j (x_j i) β); rw [mul_one] at hcomp; exact hcomp
  convert HasDerivAt.sum hterm using 1
  ext a; simp
/-- `deriv` form of the derivative of `glmmGroupLikInfo`. -/
@[simp] theorem deriv_glmmGroupLikInfo {P : ℕ} (n_j : ℕ) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : deriv (fun a ↦ glmmGroupLikInfo n_j a x_j β) α_j =
      glmmGroupLikInfoDeriv n_j α_j x_j β := (hasDerivAt_glmmGroupLikInfo n_j α_j x_j β).deriv
/-- Up-to-constants joint log-posterior density of the two-level centred logistic GLMM with priors
$\alpha_j \sim \mathcal{N}(\mu, \sigma^2)$, $\mu \sim \mathcal{N}(0, 25)$, $\sigma \sim
\mathrm{Exponential}(1)$, and $\beta \sim \mathcal{N}(0, 4I_P)$: $\log p(\mu, \sigma, \alpha, \beta
\mid y, x) = \sum_{j=1}^J \sum_{i=1}^{n_j} \ell(y_{ji}; \alpha_j + x_{ji}^\top \beta) - \sum_{j=1}^J
\frac{(\alpha_j - \mu)^2}{2\sigma^2} - J \log \sigma - \left(\frac{\mu^2}{50} + \sigma +
\frac{\|\beta\|^2}{8}\right).$ -/
noncomputable def glmmLogPosterior {J P : ℕ} (n : Fin J → ℕ)
    (y : (j : Fin J) → Fin (n j) → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (μ σ : ℝ) (α : Fin J → ℝ) (β : Fin P → ℝ) : ℝ := (∑ j : Fin J, ∑ i : Fin (n j),
      bernoulliLogitLogLik (y j i) (glmmLinearPredictor (α j) (x j i) β)) -
    (∑ j : Fin J, (α j - μ) ^ 2 / (2 * σ ^ 2)) - (J : ℝ) * Real.log σ -
    (μ ^ 2 / (2 * 25) + σ + (∑ p : Fin P, (β p) ^ 2) / (2 * 4))
/-- Definitional unfolding of `glmmLogPosterior`. -/
theorem glmmLogPosterior_def {J P : ℕ} (n : Fin J → ℕ)
    (y : (j : Fin J) → Fin (n j) → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (μ σ : ℝ) (α : Fin J → ℝ) (β : Fin P → ℝ) : glmmLogPosterior n y x μ σ α β =
      (∑ j : Fin J, ∑ i : Fin (n j),
          bernoulliLogitLogLik (y j i) (glmmLinearPredictor (α j) (x j i) β)) -
        (∑ j : Fin J, (α j - μ) ^ 2 / (2 * σ ^ 2)) - (J : ℝ) * Real.log σ -
        (μ ^ 2 / (2 * 25) + σ + (∑ p : Fin P, (β p) ^ 2) / (2 * 4)) := by rfl

/-! ### Section 5.2: Fisher Metric Blocks and Derivation from the Log-Posterior -/

/-- Diagonal entry $G_{FF,jj} = 1/\sigma^2 + \sum_{i=1}^{n_j} p_{ji}(1 - p_{ji})$ of the fiber block
of the negative Hessian of the log-posterior for group $j$. -/
noncomputable def glmmGFFEntry {P : ℕ} (n_j : ℕ) (σ α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : ℝ := 1 / σ ^ 2 + glmmGroupLikInfo n_j α_j x_j β
/-- Definitional unfolding of `glmmGFFEntry`. -/
theorem glmmGFFEntry_def {P : ℕ} (n_j : ℕ) (σ α_j : ℝ) (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    glmmGFFEntry n_j σ α_j x_j β = 1 / σ ^ 2 + glmmGroupLikInfo n_j α_j x_j β := by rfl
/-- The diagonal fiber block matrix $G_{FF} \in \mathbb{R}^{J \times J}$ with diagonal entries
$G_{FF,jj}$. -/
noncomputable def glmmGFFMatrix {J P : ℕ} (n : Fin J → ℕ) (σ : ℝ) (α : Fin J → ℝ)
    (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.diagonal fun j ↦ glmmGFFEntry (n j) σ (α j) (x j) β
/-- Diagonal entries of `glmmGFFMatrix`. -/
@[simp, grind =] theorem glmmGFFMatrix_apply_same {J P : ℕ} (n : Fin J → ℕ) (σ : ℝ) (α : Fin J → ℝ)
    (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) (j : Fin J) :
    glmmGFFMatrix n σ α x β j j = glmmGFFEntry (n j) σ (α j) (x j) β := Matrix.diagonal_apply_eq _ j
/-- Off-diagonal entries of `glmmGFFMatrix` vanish ($G_{FF}$ is diagonal). -/
@[simp, grind =] theorem glmmGFFMatrix_apply_ne {J P : ℕ} (n : Fin J → ℕ) (σ : ℝ) (α : Fin J → ℝ)
    (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) {j k : Fin J} (hjk : j ≠ k) :
    glmmGFFMatrix n σ α x β j k = 0 := Matrix.diagonal_apply_ne _ hjk
/-- Base-fiber metric block entry $G_{BF,j1} = -1/\sigma^2$ in the $\mu$ base direction. -/
noncomputable def glmmGBFMu (σ : ℝ) : ℝ := -(1 / σ ^ 2)
/-- Definitional unfolding of `glmmGBFMu`. -/
theorem glmmGBFMu_def (σ : ℝ) : glmmGBFMu σ = -(1 / σ ^ 2) := by rfl
/-- Base-fiber metric block entry $G_{BF,j2} = -2(\alpha_j - \mu)/\sigma^3$ in the $\sigma$ base
direction. -/
noncomputable def glmmGBFSigma (μ σ α_j : ℝ) : ℝ := -(2 * (α_j - μ) / σ ^ 3)
/-- Definitional unfolding of `glmmGBFSigma`. -/
theorem glmmGBFSigma_def (μ σ α_j : ℝ) : glmmGBFSigma μ σ α_j = -(2 * (α_j - μ) / σ ^ 3) := by rfl
/-- The $J \times 2$ base-fiber metric block matrix $G_{BF}$ whose columns correspond to the base
coordinates $(\mu, \sigma)$. -/
noncomputable def glmmGBFMatrix {J : ℕ} (μ σ : ℝ) (α : Fin J → ℝ) : Matrix (Fin J) (Fin 2) ℝ :=
  Matrix.of fun j k ↦ Fin.cases (glmmGBFMu σ) (fun _ ↦ glmmGBFSigma μ σ (α j)) k
/-- First column ($\mu$ direction) of `glmmGBFMatrix`. -/
@[simp, grind =] theorem glmmGBFMatrix_apply_zero {J : ℕ} (μ σ : ℝ) (α : Fin J → ℝ) (j : Fin J) :
    glmmGBFMatrix μ σ α j 0 = glmmGBFMu σ := by rfl
/-- Second column ($\sigma$ direction) of `glmmGBFMatrix`. -/
@[simp, grind =] theorem glmmGBFMatrix_apply_one {J : ℕ} (μ σ : ℝ) (α : Fin J → ℝ) (j : Fin J) :
    glmmGBFMatrix μ σ α j 1 = glmmGBFSigma μ σ (α j) := by rfl
/-- The fiber metric entry $G_{FF,jj}$ is bounded below by the prior precision $1/\sigma^2$. -/
theorem one_div_sq_le_glmmGFFEntry {P : ℕ} (n_j : ℕ) (σ α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : 1 / σ ^ 2 ≤ glmmGFFEntry n_j σ α_j x_j β := by
  unfold glmmGFFEntry; linarith [glmmGroupLikInfo_nonneg n_j α_j x_j β]
/-- Global strict positivity of the fiber metric block entry $G_{FF,jj} > 0$ for all $\sigma \ne 0$:
unlike the base block $G_{BB}$, the fiber block is strictly positive throughout the parameter space
and never becomes indefinite in the neck of the funnel. -/
theorem glmmGFFEntry_pos {P : ℕ} (n_j : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    0 < glmmGFFEntry n_j σ α_j x_j β := lt_of_lt_of_le (one_div_pos.mpr (sq_pos_of_ne_zero hσ))
    (one_div_sq_le_glmmGFFEntry n_j σ α_j x_j β)
/-- The fiber metric block entry $G_{FF,jj}$ is nonzero whenever $\sigma \ne 0$. -/
theorem glmmGFFEntry_ne_zero {P : ℕ} (n_j : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    glmmGFFEntry n_j σ α_j x_j β ≠ 0 := ne_of_gt (glmmGFFEntry_pos n_j hσ α_j x_j β)
/-- Helper lemma: derivative of the group-$j$ log-likelihood sum with respect to $\alpha_j$. -/
private theorem hasDerivAt_groupLogLik_alpha {P : ℕ} (n_j : ℕ)
    (y_j : Fin n_j → ℝ) (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) (a : ℝ) : HasDerivAt
      (fun a' ↦ ∑ i : Fin n_j, bernoulliLogitLogLik (y_j i) (glmmLinearPredictor a' (x_j i) β))
      (∑ i : Fin n_j, (y_j i - glmmSuccessProb a (x_j i) β)) a := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n_j)), HasDerivAt
        (fun a' ↦ bernoulliLogitLogLik (y_j i) (glmmLinearPredictor a' (x_j i) β))
        (y_j i - glmmSuccessProb a (x_j i) β) a := by
    intro i _
    have hcomp := (hasDerivAt_bernoulliLogitLogLik (y_j i) (glmmLinearPredictor a (x_j i) β)).comp
      a (hasDerivAt_glmmLinearPredictor a (x_j i) β); rw [mul_one] at hcomp; exact hcomp
  convert HasDerivAt.sum hterm using 1
  ext a'; simp
/-- Helper lemma: derivative of the Gaussian prior penalty $(a - \mu)^2 / (2\sigma^2)$ with respect
to $a$. -/
private theorem hasDerivAt_priorQuad_alpha (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (a : ℝ) :
    HasDerivAt (fun a' ↦ (a' - μ) ^ 2 / (2 * σ ^ 2)) ((a - μ) / σ ^ 2) a := by
  have hsub : HasDerivAt (fun a' : ℝ ↦ a' - μ) 1 a := by simpa using (hasDerivAt_id a).sub_const μ
  have hpow : HasDerivAt (fun a' : ℝ ↦ (a' - μ) ^ 2) (2 * (a - μ) ^ (2 - 1) * 1) a := hsub.pow 2
  convert hpow.div_const (2 * σ ^ 2) using 1
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; field_simp; norm_num
/-- First partial derivative (fiber score $\partial \log p / \partial \alpha_j$) of the centred
logistic GLMM log-posterior along the $j$-th fiber coordinate at an arbitrary value $a$:
$\frac{\partial \log p}{\partial \alpha_j}\Big|_{\alpha_j = a} = \sum_{i=1}^{n_j} (y_{ji} -
p_{ji}(a)) - \frac{a - \mu}{\sigma^2}.$ -/
theorem hasDerivAt_glmmLogPosterior_alpha_update {J P : ℕ} (n : Fin J → ℕ)
    (y : (j : Fin J) → Fin (n j) → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (β : Fin P → ℝ) (j : Fin J) (a : ℝ) :
    HasDerivAt (fun a' ↦ glmmLogPosterior n y x μ σ (Function.update α j a') β)
      ((∑ i : Fin (n j), (y j i - glmmSuccessProb a (x j i) β)) - (a - μ) / σ ^ 2) a := by
  let c : ℝ := (∑ j' ∈ Finset.univ.erase j, ∑ i : Fin (n j'),
        bernoulliLogitLogLik (y j' i) (glmmLinearPredictor (α j') (x j' i) β)) -
      (∑ j' ∈ Finset.univ.erase j, (α j' - μ) ^ 2 / (2 * σ ^ 2)) - (J : ℝ) * Real.log σ -
      (μ ^ 2 / (2 * 25) + σ + (∑ p : Fin P, (β p) ^ 2) / (2 * 4))
  have hsplit : (fun a' ↦ glmmLogPosterior n y x μ σ (Function.update α j a') β) =
      fun a' ↦ (∑ i : Fin (n j), bernoulliLogitLogLik (y j i) (glmmLinearPredictor a' (x j i) β)) -
        (a' - μ) ^ 2 / (2 * σ ^ 2) + c := by
    ext a'; unfold glmmLogPosterior c; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ
        (fun j' ↦ (Function.update α j a' j' - μ) ^ 2 / (2 * σ ^ 2)) (Finset.mem_univ j)]
    simp only [Function.update_self]; have h1 : (∑ x_1 ∈ Finset.univ.erase j, ∑ i : Fin (n x_1),
        bernoulliLogitLogLik (y x_1 i)
          (glmmLinearPredictor (Function.update α j a' x_1) (x x_1 i) β)) =
      (∑ x_1 ∈ Finset.univ.erase j, ∑ i : Fin (n x_1),
        bernoulliLogitLogLik (y x_1 i) (glmmLinearPredictor (α x_1) (x x_1 i) β)) :=
      Finset.sum_congr rfl fun j' hj' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
    have h2 : (∑ x_1 ∈ Finset.univ.erase j, (Function.update α j a' x_1 - μ) ^ 2 / (2 * σ ^ 2)) =
      (∑ x_1 ∈ Finset.univ.erase j, (α x_1 - μ) ^ 2 / (2 * σ ^ 2)) :=
      Finset.sum_congr rfl fun j' hj' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
    rw [h1, h2]; ring
  rw [hsplit]; exact ((hasDerivAt_groupLogLik_alpha (n j) (y j) (x j) β a).sub
    (hasDerivAt_priorQuad_alpha μ hσ a)).add_const c
/-- `deriv` form of the fiber score at an arbitrary updated coordinate $a$. -/
theorem deriv_glmmLogPosterior_alpha_update {J P : ℕ} (n : Fin J → ℕ)
    (y : (j : Fin J) → Fin (n j) → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (β : Fin P → ℝ) (j : Fin J) (a : ℝ) :
    deriv (fun a' ↦ glmmLogPosterior n y x μ σ (Function.update α j a') β) a =
      (∑ i : Fin (n j), (y j i - glmmSuccessProb a (x j i) β)) - (a - μ) / σ ^ 2 :=
  (hasDerivAt_glmmLogPosterior_alpha_update n y x μ hσ α β j a).deriv
/-- Fiber score $\partial \log p / \partial \alpha_j$ evaluated at the current parameter vector
$\alpha$. -/
theorem deriv_glmmLogPosterior_alpha {J P : ℕ} (n : Fin J → ℕ)
    (y : (j : Fin J) → Fin (n j) → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (β : Fin P → ℝ) (j : Fin J) :
    deriv (fun a' ↦ glmmLogPosterior n y x μ σ (Function.update α j a') β) (α j) =
      (∑ i : Fin (n j), (y j i - glmmSuccessProb (α j) (x j i) β)) - (α j - μ) / σ ^ 2 :=
  deriv_glmmLogPosterior_alpha_update n y x μ hσ α β j (α j)
/-- Diagonal fiber Fisher metric block: the negative second partial derivative $-\partial^2 \log p /
\partial \alpha_j^2$ of the GLMM log-posterior equals $G_{FF,jj} = 1/\sigma^2 + \sum_{i=1}^{n_j}
p_{ji}(1 - p_{ji})$. -/
theorem neg_deriv_deriv_glmmLogPosterior_alpha_diag {J P : ℕ} (n : Fin J → ℕ)
    (y : (j : Fin J) → Fin (n j) → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (β : Fin P → ℝ) (j : Fin J) :
    -deriv (fun a ↦ deriv (fun a' ↦ glmmLogPosterior n y x μ σ (Function.update α j a') β) a)
        (α j) = glmmGFFEntry (n j) σ (α j) (x j) β := by
  have hfun : (fun a ↦ deriv (fun a' ↦ glmmLogPosterior n y x μ σ (Function.update α j a') β) a) =
      fun a ↦ (∑ i : Fin (n j), (y j i - glmmSuccessProb a (x j i) β)) - (a - μ) / σ ^ 2 :=
    funext (deriv_glmmLogPosterior_alpha_update n y x μ hσ α β j)
  rw [hfun]; have hsum : HasDerivAt (fun a ↦ ∑ i : Fin (n j), (y j i - glmmSuccessProb a (x j i) β))
      (∑ i : Fin (n j),
        -(glmmSuccessProb (α j) (x j i) β * (1 - glmmSuccessProb (α j) (x j i) β))) (α j) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (n j))),
        HasDerivAt (fun a ↦ y j i - glmmSuccessProb a (x j i) β)
          (-(glmmSuccessProb (α j) (x j i) β * (1 - glmmSuccessProb (α j) (x j i) β))) (α j) := by
      intro i _; have hprob : HasDerivAt (fun a ↦ glmmSuccessProb a (x j i) β)
          (logisticVar (glmmLinearPredictor (α j) (x j i) β)) (α j) := by
        have hcomp := (hasDerivAt_invLogit (glmmLinearPredictor (α j) (x j i) β)).comp (α j)
          (hasDerivAt_glmmLinearPredictor (α j) (x j i) β); rw [mul_one] at hcomp; exact hcomp
      convert (hasDerivAt_const (α j) (y j i)).sub hprob using 1
      unfold logisticVar glmmSuccessProb; ring
    convert HasDerivAt.sum hterm using 1; ext a; simp
  have hlin : HasDerivAt (fun a ↦ (a - μ) / σ ^ 2) (1 / σ ^ 2) (α j) := by
    simpa using ((hasDerivAt_id (α j)).sub_const μ).div_const (σ ^ 2)
  have hdiff : HasDerivAt
      (fun a ↦ (∑ i : Fin (n j), (y j i - glmmSuccessProb a (x j i) β)) - (a - μ) / σ ^ 2)
      ((∑ i : Fin (n j),
        -(glmmSuccessProb (α j) (x j i) β * (1 - glmmSuccessProb (α j) (x j i) β))) -
        1 / σ ^ 2) (α j) := hsum.sub hlin
  rw [hdiff.deriv]; unfold glmmGFFEntry glmmGroupLikInfo; rw [Finset.sum_neg_distrib]; ring
/-- Off-diagonal fiber Fisher metric block: for $j \ne k$, the mixed partial derivative $-\partial^2
\log p / (\partial \alpha_k \, \partial \alpha_j)$ vanishes identically because group $j$'s
observations and prior term do not depend on $\alpha_k$. -/
theorem neg_deriv_deriv_glmmLogPosterior_alpha_offDiag {J P : ℕ} (n : Fin J → ℕ)
    (y : (j : Fin J) → Fin (n j) → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (β : Fin P → ℝ) {j k : Fin J} (hjk : j ≠ k) :
    -deriv (fun a_k ↦ deriv (fun a_j ↦
        glmmLogPosterior n y x μ σ (Function.update (Function.update α k a_k) j a_j) β)
      (Function.update α k a_k j)) (α k) = 0 := by
  have hfun : (fun a_k ↦ deriv (fun a_j ↦
        glmmLogPosterior n y x μ σ (Function.update (Function.update α k a_k) j a_j) β)
      (Function.update α k a_k j)) =
      fun _ ↦ (∑ i : Fin (n j), (y j i - glmmSuccessProb (α j) (x j i) β)) - (α j - μ) / σ ^ 2 := by
    ext a_k; rw [Function.update_of_ne hjk]
    exact deriv_glmmLogPosterior_alpha_update n y x μ hσ (Function.update α k a_k) β j (α j)
  rw [hfun, deriv_const, neg_zero]
/-- Base-fiber Fisher metric block in the $\mu$ direction: the negative mixed partial derivative
$-\partial^2 \log p / (\partial \mu \, \partial \alpha_j)$ equals $G_{BF,j1} = -1/\sigma^2$. -/
theorem neg_deriv_deriv_glmmLogPosterior_mu_alpha {J P : ℕ} (n : Fin J → ℕ)
    (y : (j : Fin J) → Fin (n j) → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (β : Fin P → ℝ) (j : Fin J) :
    -deriv (fun m ↦ deriv (fun a ↦ glmmLogPosterior n y x m σ (Function.update α j a) β) (α j))
        μ = glmmGBFMu σ := by
  have hfun : (fun m ↦ deriv (fun a ↦ glmmLogPosterior n y x m σ (Function.update α j a) β) (α j)) =
      fun m ↦ (∑ i : Fin (n j), (y j i - glmmSuccessProb (α j) (x j i) β)) - (α j - m) / σ ^ 2 :=
    funext fun m ↦ deriv_glmmLogPosterior_alpha n y x m hσ α β j
  rw [hfun]; have hsub : HasDerivAt (fun m : ℝ ↦ α j - m) (0 - 1) μ :=
    (hasDerivAt_const μ (α j)).sub (hasDerivAt_id μ)
  rw [zero_sub] at hsub; have hfull : HasDerivAt
      (fun m ↦ (∑ i : Fin (n j), (y j i - glmmSuccessProb (α j) (x j i) β)) - (α j - m) / σ ^ 2)
      (0 - (-1) / σ ^ 2) μ := (hasDerivAt_const μ _).sub (hsub.div_const (σ ^ 2))
  rw [hfull.deriv]; unfold glmmGBFMu; ring
/-- Helper lemma: derivative of $s \mapsto 1 / s^2$ is $-2 / s^3$ for $s \ne 0$. -/
private theorem hasDerivAt_inv_sq {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-2 / σ ^ 3) σ := by
  have hinv := (hasDerivAt_pow 2 σ).inv (pow_ne_zero 2 hσ)
  have heq : (fun s : ℝ ↦ 1 / s ^ 2) = (fun s : ℝ ↦ s ^ 2)⁻¹ := funext fun s ↦ one_div (s ^ 2)
  rw [heq]; convert hinv using 1; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hσ3 : σ ^ 3 ≠ 0 := pow_ne_zero 3 hσ; field_simp; ring
/-- Base-fiber Fisher metric block in the $\sigma$ direction: the negative mixed partial derivative
$-\partial^2 \log p / (\partial \sigma \, \partial \alpha_j)$ equals $G_{BF,j2} = -2(\alpha_j -
\mu)/\sigma^3$. -/
theorem neg_deriv_deriv_glmmLogPosterior_sigma_alpha {J P : ℕ} (n : Fin J → ℕ)
    (y : (j : Fin J) → Fin (n j) → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (β : Fin P → ℝ) (j : Fin J) :
    -deriv (fun s ↦ deriv (fun a ↦ glmmLogPosterior n y x μ s (Function.update α j a) β) (α j))
        σ = glmmGBFSigma μ σ (α j) := by
  have hIO : (fun s ↦ deriv (fun a ↦ glmmLogPosterior n y x μ s (Function.update α j a) β) (α j))
        =ᶠ[nhds σ] fun s ↦ (∑ i : Fin (n j), (y j i - glmmSuccessProb (α j) (x j i) β)) -
        (α j - μ) * (1 / s ^ 2) := by
    filter_upwards [eventually_ne_nhds hσ] with s hs
    rw [deriv_glmmLogPosterior_alpha n y x μ hs α β j]; ring
  rw [hIO.deriv_eq]; have hfull : HasDerivAt
      (fun s ↦ (∑ i : Fin (n j), (y j i - glmmSuccessProb (α j) (x j i) β)) -
        (α j - μ) * (1 / s ^ 2)) (0 - (α j - μ) * (-2 / σ ^ 3)) σ :=
    (hasDerivAt_const σ _).sub ((hasDerivAt_inv_sq hσ).const_mul (α j - μ))
  rw [hfull.deriv]; unfold glmmGBFSigma; ring

/-! ### Section 5.3: Ehresmann Connection Form -/

/-- Ehresmann connection coefficient $A_{j,\mu} = 1 / (\sigma^2 G_{FF,j})$ in the $\mu$ base
direction, parameterized by the fiber metric value $G_{FF,j}$. -/
noncomputable def glmmConnMu (σ G_FF_j : ℝ) : ℝ := 1 / (σ ^ 2 * G_FF_j)
/-- Definitional unfolding of `glmmConnMu`. -/
theorem glmmConnMu_def (σ G_FF_j : ℝ) : glmmConnMu σ G_FF_j = 1 / (σ ^ 2 * G_FF_j) := by rfl
/-- Ehresmann connection coefficient $A_{j,\sigma} = 2(\alpha_j - \mu) / (\sigma^3 G_{FF,j})$ in the
$\sigma$ base direction, parameterized by the fiber metric value $G_{FF,j}$. -/
noncomputable def glmmConnSigma (μ σ α_j G_FF_j : ℝ) : ℝ := 2 * (α_j - μ) / (σ ^ 3 * G_FF_j)
/-- Definitional unfolding of `glmmConnSigma`. -/
theorem glmmConnSigma_def (μ σ α_j G_FF_j : ℝ) :
    glmmConnSigma μ σ α_j G_FF_j = 2 * (α_j - μ) / (σ ^ 3 * G_FF_j) := by rfl
/-- Group-$j$ connection coefficient $A_{j,\mu}$ evaluated on the logistic GLMM fiber block
`glmmGFFEntry`. -/
noncomputable def glmmGroupConnMu {P : ℕ} (n_j : ℕ) (σ α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : ℝ := glmmConnMu σ (glmmGFFEntry n_j σ α_j x_j β)
/-- Group-$j$ connection coefficient $A_{j,\sigma}$ evaluated on the logistic GLMM fiber block
`glmmGFFEntry`. -/
noncomputable def glmmGroupConnSigma {P : ℕ} (n_j : ℕ) (μ σ α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : ℝ :=
  glmmConnSigma μ σ α_j (glmmGFFEntry n_j σ α_j x_j β)
/-- The $\mu$-connection component arises from the metric-orthogonal Ehresmann relation $A =
-G_{FF}^{-1} G_{BF}$ in the $\mu$ column: $-G_{FF,j}^{-1} G_{BF,j1} = 1 / (\sigma^2 G_{FF,j})$. -/
theorem glmmConnMu_eq_neg_inv_mul_gbfMu (σ G_FF_j : ℝ) :
    -G_FF_j⁻¹ * glmmGBFMu σ = glmmConnMu σ G_FF_j := by
  unfold glmmGBFMu glmmConnMu; ring
/-- The $\sigma$-connection component arises from the metric-orthogonal Ehresmann relation $A =
-G_{FF}^{-1} G_{BF}$ in the $\sigma$ column: $-G_{FF,j}^{-1} G_{BF,j2} = 2(\alpha_j - \mu) /
(\sigma^3 G_{FF,j})$. -/
theorem glmmConnSigma_eq_neg_inv_mul_gbfSigma (μ σ α_j G_FF_j : ℝ) :
    -G_FF_j⁻¹ * glmmGBFSigma μ σ α_j = glmmConnSigma μ σ α_j G_FF_j := by
  unfold glmmGBFSigma glmmConnSigma; ring
/-- Specialization of `glmmConnMu_eq_neg_inv_mul_gbfMu` to the GLMM fiber block `glmmGFFEntry`. -/
theorem glmmGroupConnMu_eq_neg_inv_mul_gbfMu {P : ℕ} (n_j : ℕ) (σ α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    -(glmmGFFEntry n_j σ α_j x_j β)⁻¹ * glmmGBFMu σ = glmmGroupConnMu n_j σ α_j x_j β :=
  glmmConnMu_eq_neg_inv_mul_gbfMu σ (glmmGFFEntry n_j σ α_j x_j β)
/-- Specialization of `glmmConnSigma_eq_neg_inv_mul_gbfSigma` to the GLMM fiber block
`glmmGFFEntry`. -/
theorem glmmGroupConnSigma_eq_neg_inv_mul_gbfSigma {P : ℕ} (n_j : ℕ) (μ σ α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    -(glmmGFFEntry n_j σ α_j x_j β)⁻¹ * glmmGBFSigma μ σ α_j =
      glmmGroupConnSigma n_j μ σ α_j x_j β :=
  glmmConnSigma_eq_neg_inv_mul_gbfSigma μ σ α_j (glmmGFFEntry n_j σ α_j x_j β)

/-! ### Section 5.4: Linearised Curvature and Full Curvature Flatness -/

/-- Closed-form expression for the fiber-frozen linearised curvature $F_j = -2 / (\sigma^5
G_{FF,j}^2)$. -/
noncomputable def glmmLinearisedCurvature (σ G_FF_j : ℝ) : ℝ := -2 / (σ ^ 5 * G_FF_j ^ 2)
/-- Definitional unfolding of `glmmLinearisedCurvature`. -/
theorem glmmLinearisedCurvature_def (σ G_FF_j : ℝ) :
    glmmLinearisedCurvature σ G_FF_j = -2 / (σ ^ 5 * G_FF_j ^ 2) := by rfl
/-- Closed-form expression for the vertical (fiber-derivative) curvature contribution $A_{j,\mu}
\partial_{\alpha_j} A_{j,\sigma} - A_{j,\sigma} \partial_{\alpha_j} A_{j,\mu} = +2 / (\sigma^5
G_{FF,j}^2)$. -/
noncomputable def glmmVerticalCurvature (σ G_FF_j : ℝ) : ℝ := 2 / (σ ^ 5 * G_FF_j ^ 2)
/-- Definitional unfolding of `glmmVerticalCurvature`. -/
theorem glmmVerticalCurvature_def (σ G_FF_j : ℝ) :
    glmmVerticalCurvature σ G_FF_j = 2 / (σ ^ 5 * G_FF_j ^ 2) := by rfl
/-- The full Ehresmann curvature for group $j$, defined as the sum of the base exterior-derivative
term $\partial_\mu A_{j,\sigma} - \partial_\sigma A_{j,\mu}$ and the vertical transport term
$A_{j,\mu} \partial_{\alpha_j} A_{j,\sigma} - A_{j,\sigma} \partial_{\alpha_j} A_{j,\mu}$ for a
general likelihood information function $S_j : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def glmmFullCurvature (S_j : ℝ → ℝ) (μ σ α_j : ℝ) : ℝ :=
  (deriv (fun m ↦ glmmConnSigma m σ α_j (1 / σ ^ 2 + S_j α_j)) μ -
    deriv (fun s ↦ glmmConnMu s (1 / s ^ 2 + S_j α_j)) σ) +
  (glmmConnMu σ (1 / σ ^ 2 + S_j α_j) *
      deriv (fun a ↦ glmmConnSigma μ σ a (1 / σ ^ 2 + S_j a)) α_j -
    glmmConnSigma μ σ α_j (1 / σ ^ 2 + S_j α_j) *
      deriv (fun a ↦ glmmConnMu σ (1 / σ ^ 2 + S_j a)) α_j)
/-- The linearised curvature $F_j = -2/(\sigma^5 G_{FF,j}^2)$ is strictly negative whenever $\sigma
> 0$ and $G_{FF,j} \ne 0$. -/
theorem glmmLinearisedCurvature_neg {σ G_FF_j : ℝ} (hσ : 0 < σ) (hG : G_FF_j ≠ 0) :
    glmmLinearisedCurvature σ G_FF_j < 0 := by
  unfold glmmLinearisedCurvature
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (pow_pos hσ 5) (sq_pos_of_ne_zero hG))
/-- Partial derivative $\partial A_{j,\sigma} / \partial \mu = -2 / (\sigma^3 G_{FF,j})$ with the
fiber coordinate $\alpha_j$ (and thus $G_{FF,j}$) held fixed. -/
theorem hasDerivAt_glmmConnSigma_mu (μ σ α_j G_FF_j : ℝ) :
    HasDerivAt (fun m ↦ glmmConnSigma m σ α_j G_FF_j) (-2 / (σ ^ 3 * G_FF_j)) μ := by
  unfold glmmConnSigma; have hsub : HasDerivAt (fun m : ℝ ↦ α_j - m) (0 - 1) μ :=
    (hasDerivAt_const μ α_j).sub (hasDerivAt_id μ)
  rw [zero_sub] at hsub; convert (hsub.const_mul 2).div_const (σ ^ 3 * G_FF_j) using 1; ring
/-- `deriv` form of $\partial A_{j,\sigma} / \partial \mu$. -/
@[simp] theorem deriv_glmmConnSigma_mu (μ σ α_j G_FF_j : ℝ) :
    deriv (fun m ↦ glmmConnSigma m σ α_j G_FF_j) μ = -2 / (σ ^ 3 * G_FF_j) :=
  (hasDerivAt_glmmConnSigma_mu μ σ α_j G_FF_j).deriv
/-- Partial derivative of $G_{FF,j}(\sigma) = 1/\sigma^2 + S_j$ with respect to $\sigma$ at fixed
fiber value $S_j$: $\partial G_{FF,j} / \partial \sigma = -2 / \sigma^3$. -/
private theorem hasDerivAt_gff_sigma {σ : ℝ} (hσ : σ ≠ 0) (S_j : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2 + S_j) (-2 / σ ^ 3) σ := by
  simpa using (hasDerivAt_inv_sq hσ).add_const S_j
/-- Partial derivative of $A_{j,\mu}(\sigma) = 1 / (\sigma^2 (1/\sigma^2 + S_j))$ with respect to
$\sigma$ when the fiber is held fixed: $\frac{\partial A_{j,\mu}}{\partial \sigma} =
-\frac{2}{\sigma^3 G_{FF,j}} + \frac{2}{\sigma^5 G_{FF,j}^2}.$ -/
theorem hasDerivAt_glmmConnMu_sigma {σ : ℝ} (hσ : σ ≠ 0) (S_j : ℝ) (hG : 1 / σ ^ 2 + S_j ≠ 0) :
    HasDerivAt (fun s ↦ glmmConnMu s (1 / s ^ 2 + S_j))
      (-2 / (σ ^ 3 * (1 / σ ^ 2 + S_j)) + 2 / (σ ^ 5 * (1 / σ ^ 2 + S_j) ^ 2)) σ := by
  unfold glmmConnMu; have hprod : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (1 / s ^ 2 + S_j))
      (2 * σ ^ (2 - 1) * (1 / σ ^ 2 + S_j) + σ ^ 2 * (-2 / σ ^ 3)) σ :=
    (hasDerivAt_pow 2 σ).mul (hasDerivAt_gff_sigma hσ S_j)
  have hinv := hprod.inv (mul_ne_zero (pow_ne_zero 2 hσ) hG)
  have heq : (fun s : ℝ ↦ 1 / (s ^ 2 * (1 / s ^ 2 + S_j))) =
      (fun s : ℝ ↦ s ^ 2 * (1 / s ^ 2 + S_j))⁻¹ := funext fun _ ↦ one_div _
  rw [heq]; convert hinv using 1; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hσ3 : σ ^ 3 ≠ 0 := pow_ne_zero 3 hσ; have hσ5 : σ ^ 5 ≠ 0 := pow_ne_zero 5 hσ
  field_simp; ring
/-- `deriv` form of $\partial A_{j,\mu} / \partial \sigma$ at fixed fiber value $S_j$. -/
theorem deriv_glmmConnMu_sigma {σ : ℝ} (hσ : σ ≠ 0) (S_j : ℝ) (hG : 1 / σ ^ 2 + S_j ≠ 0) :
    deriv (fun s ↦ glmmConnMu s (1 / s ^ 2 + S_j)) σ =
      -2 / (σ ^ 3 * (1 / σ ^ 2 + S_j)) + 2 / (σ ^ 5 * (1 / σ ^ 2 + S_j) ^ 2) :=
  (hasDerivAt_glmmConnMu_sigma hσ S_j hG).deriv
/-- Curvature of the fiber-frozen linearised connection: subtracting $\partial A_{j,\mu}/\partial
\sigma$ from $\partial A_{j,\sigma}/\partial \mu$ at fixed fiber gives $F_j = \frac{\partial
A_{j,\sigma}}{\partial \mu} - \frac{\partial A_{j,\mu}}{\partial \sigma} = -\frac{2}{\sigma^5
G_{FF,j}^2}.$ -/
theorem glmmLinearisedCurvature_eq_deriv_sub (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j S_j : ℝ)
    (hG : 1 / σ ^ 2 + S_j ≠ 0) : deriv (fun m ↦ glmmConnSigma m σ α_j (1 / σ ^ 2 + S_j)) μ -
      deriv (fun s ↦ glmmConnMu s (1 / s ^ 2 + S_j)) σ =
    glmmLinearisedCurvature σ (1 / σ ^ 2 + S_j) := by
  rw [deriv_glmmConnSigma_mu, deriv_glmmConnMu_sigma hσ S_j hG]
  unfold glmmLinearisedCurvature; ring
/-- Specialization of the linearised curvature theorem to the centred logistic GLMM with $S_j =
\mathrm{glmmGroupLikInfo}\,n_j\,\alpha_j\,x_j\,\beta$. -/
theorem glmmLinearisedCurvature_group_eq_deriv_sub {P : ℕ} (n_j : ℕ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ) (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    deriv (fun m ↦ glmmGroupConnSigma n_j m σ α_j x_j β) μ -
      deriv (fun s ↦ glmmConnMu s (1 / s ^ 2 + glmmGroupLikInfo n_j α_j x_j β)) σ =
    glmmLinearisedCurvature σ (glmmGFFEntry n_j σ α_j x_j β) :=
  glmmLinearisedCurvature_eq_deriv_sub μ hσ α_j (glmmGroupLikInfo n_j α_j x_j β)
    (glmmGFFEntry_ne_zero n_j hσ α_j x_j β)
/-- Partial derivative of $A_{j,\sigma}$ with respect to the fiber coordinate $\alpha_j$ for any
differentiable likelihood information function $S_j$: $\frac{\partial A_{j,\sigma}}{\partial
\alpha_j} = \frac{2}{\sigma^3 G_{FF,j}} - \frac{2(\alpha_j - \mu) S_j'(\alpha_j)}{\sigma^3
G_{FF,j}^2}.$ -/
theorem hasDerivAt_glmmConnSigma_alpha {S_j : ℝ → ℝ} {S_j' : ℝ}
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (hS : HasDerivAt S_j S_j' α_j) (hG : 1 / σ ^ 2 + S_j α_j ≠ 0) :
    HasDerivAt (fun a ↦ glmmConnSigma μ σ a (1 / σ ^ 2 + S_j a))
      (2 / (σ ^ 3 * (1 / σ ^ 2 + S_j α_j)) -
        2 * (α_j - μ) * S_j' / (σ ^ 3 * (1 / σ ^ 2 + S_j α_j) ^ 2)) α_j := by
  unfold glmmConnSigma; have hnum : HasDerivAt (fun a : ℝ ↦ 2 * (a - μ)) (2 * 1) α_j :=
    ((hasDerivAt_id α_j).sub_const μ).const_mul 2
  have hdenom : HasDerivAt (fun a : ℝ ↦ σ ^ 3 * (1 / σ ^ 2 + S_j a)) (σ ^ 3 * S_j') α_j :=
    (hS.const_add (1 / σ ^ 2)).const_mul (σ ^ 3)
  convert hnum.div hdenom (mul_ne_zero (pow_ne_zero 3 hσ) hG) using 1
  have hσ3 : σ ^ 3 ≠ 0 := pow_ne_zero 3 hσ; field_simp
/-- `deriv` form of $\partial A_{j,\sigma} / \partial \alpha_j$. -/
theorem deriv_glmmConnSigma_alpha {S_j : ℝ → ℝ} {S_j' : ℝ} (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (hS : HasDerivAt S_j S_j' α_j) (hG : 1 / σ ^ 2 + S_j α_j ≠ 0) :
    deriv (fun a ↦ glmmConnSigma μ σ a (1 / σ ^ 2 + S_j a)) α_j =
      2 / (σ ^ 3 * (1 / σ ^ 2 + S_j α_j)) -
        2 * (α_j - μ) * S_j' / (σ ^ 3 * (1 / σ ^ 2 + S_j α_j) ^ 2) :=
  (hasDerivAt_glmmConnSigma_alpha μ hσ α_j hS hG).deriv
/-- Partial derivative of $A_{j,\mu}$ with respect to the fiber coordinate $\alpha_j$ for any
differentiable likelihood information function $S_j$: $\frac{\partial A_{j,\mu}}{\partial \alpha_j}
= -\frac{S_j'(\alpha_j)}{\sigma^2 G_{FF,j}^2}.$ -/
theorem hasDerivAt_glmmConnMu_alpha {S_j : ℝ → ℝ} {S_j' : ℝ} {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (hS : HasDerivAt S_j S_j' α_j) (hG : 1 / σ ^ 2 + S_j α_j ≠ 0) :
    HasDerivAt (fun a ↦ glmmConnMu σ (1 / σ ^ 2 + S_j a))
      (-S_j' / (σ ^ 2 * (1 / σ ^ 2 + S_j α_j) ^ 2)) α_j := by
  unfold glmmConnMu
  have hdenom : HasDerivAt (fun a : ℝ ↦ σ ^ 2 * (1 / σ ^ 2 + S_j a)) (σ ^ 2 * S_j') α_j :=
    (hS.const_add (1 / σ ^ 2)).const_mul (σ ^ 2)
  have hinv := hdenom.inv (mul_ne_zero (pow_ne_zero 2 hσ) hG)
  have heq : (fun a : ℝ ↦ 1 / (σ ^ 2 * (1 / σ ^ 2 + S_j a))) =
      (fun a : ℝ ↦ σ ^ 2 * (1 / σ ^ 2 + S_j a))⁻¹ := funext fun _ ↦ one_div _
  rw [heq]; convert hinv using 1; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; field_simp
/-- `deriv` form of $\partial A_{j,\mu} / \partial \alpha_j$. -/
theorem deriv_glmmConnMu_alpha {S_j : ℝ → ℝ} {S_j' : ℝ} {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (hS : HasDerivAt S_j S_j' α_j) (hG : 1 / σ ^ 2 + S_j α_j ≠ 0) :
    deriv (fun a ↦ glmmConnMu σ (1 / σ ^ 2 + S_j a)) α_j =
      -S_j' / (σ ^ 2 * (1 / σ ^ 2 + S_j α_j) ^ 2) :=
  (hasDerivAt_glmmConnMu_alpha hσ α_j hS hG).deriv
/-- First vertical curvature product: $A_{j,\mu} \frac{\partial A_{j,\sigma}}{\partial \alpha_j} =
\frac{2}{\sigma^5 G_{FF,j}^2} - \frac{2(\alpha_j - \mu) S_j'}{\sigma^5 G_{FF,j}^3}.$ -/
theorem glmmConnMu_mul_deriv_glmmConnSigma_alpha {S_j : ℝ → ℝ} {S_j' : ℝ}
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (hS : HasDerivAt S_j S_j' α_j) (hG : 1 / σ ^ 2 + S_j α_j ≠ 0) :
    glmmConnMu σ (1 / σ ^ 2 + S_j α_j) *
        deriv (fun a ↦ glmmConnSigma μ σ a (1 / σ ^ 2 + S_j a)) α_j =
      2 / (σ ^ 5 * (1 / σ ^ 2 + S_j α_j) ^ 2) -
        2 * (α_j - μ) * S_j' / (σ ^ 5 * (1 / σ ^ 2 + S_j α_j) ^ 3) := by
  rw [deriv_glmmConnSigma_alpha μ hσ α_j hS hG]; unfold glmmConnMu
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; have hσ3 : σ ^ 3 ≠ 0 := pow_ne_zero 3 hσ
  have hσ5 : σ ^ 5 ≠ 0 := pow_ne_zero 5 hσ; field_simp
/-- Second vertical curvature product: $A_{j,\sigma} \frac{\partial A_{j,\mu}}{\partial \alpha_j} =
-\frac{2(\alpha_j - \mu) S_j'}{\sigma^5 G_{FF,j}^3}.$ -/
theorem glmmConnSigma_mul_deriv_glmmConnMu_alpha {S_j : ℝ → ℝ} {S_j' : ℝ}
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (hS : HasDerivAt S_j S_j' α_j) (hG : 1 / σ ^ 2 + S_j α_j ≠ 0) :
    glmmConnSigma μ σ α_j (1 / σ ^ 2 + S_j α_j) *
        deriv (fun a ↦ glmmConnMu σ (1 / σ ^ 2 + S_j a)) α_j =
      -(2 * (α_j - μ) * S_j' / (σ ^ 5 * (1 / σ ^ 2 + S_j α_j) ^ 3)) := by
  rw [deriv_glmmConnMu_alpha hσ α_j hS hG]; unfold glmmConnSigma
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; have hσ3 : σ ^ 3 ≠ 0 := pow_ne_zero 3 hσ
  have hσ5 : σ ^ 5 ≠ 0 := pow_ne_zero 5 hσ; field_simp
/-- Cancellation of $S_j'$ in the vertical curvature pair: $A_{j,\mu} \frac{\partial
A_{j,\sigma}}{\partial \alpha_j} - A_{j,\sigma} \frac{\partial A_{j,\mu}}{\partial \alpha_j} =
\frac{2}{\sigma^5 G_{FF,j}^2}.$ -/
theorem glmmVerticalCurvature_eq_sub {S_j : ℝ → ℝ} {S_j' : ℝ} (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (hS : HasDerivAt S_j S_j' α_j) (hG : 1 / σ ^ 2 + S_j α_j ≠ 0) :
    glmmConnMu σ (1 / σ ^ 2 + S_j α_j) *
        deriv (fun a ↦ glmmConnSigma μ σ a (1 / σ ^ 2 + S_j a)) α_j -
      glmmConnSigma μ σ α_j (1 / σ ^ 2 + S_j α_j) *
        deriv (fun a ↦ glmmConnMu σ (1 / σ ^ 2 + S_j a)) α_j =
      glmmVerticalCurvature σ (1 / σ ^ 2 + S_j α_j) := by
  rw [glmmConnMu_mul_deriv_glmmConnSigma_alpha μ hσ α_j hS hG,
    glmmConnSigma_mul_deriv_glmmConnMu_alpha μ hσ α_j hS hG]
  unfold glmmVerticalCurvature; ring
/-- Exact cancellation between the base linearised curvature and the vertical curvature
contribution: $-\frac{2}{\sigma^5 G_{FF,j}^2} + \frac{2}{\sigma^5 G_{FF,j}^2} = 0.$ -/
@[simp, grind =] theorem glmmLinearisedCurvature_add_glmmVerticalCurvature (σ G_FF_j : ℝ) :
    glmmLinearisedCurvature σ G_FF_j + glmmVerticalCurvature σ G_FF_j = 0 := by
  unfold glmmLinearisedCurvature glmmVerticalCurvature; ring
/-- Flatness of the full metric-orthogonal Ehresmann connection for any differentiable group
likelihood information function $S_j$: $F_j^{\mathrm{full}} = \left(\frac{\partial
A_{j,\sigma}}{\partial \mu} - \frac{\partial A_{j,\mu}}{\partial \sigma}\right) + \left(A_{j,\mu}
\frac{\partial A_{j,\sigma}}{\partial \alpha_j} - A_{j,\sigma} \frac{\partial A_{j,\mu}}{\partial
\alpha_j}\right) = 0.$ -/
theorem glmmFullCurvature_eq_zero {S_j : ℝ → ℝ} {S_j' : ℝ} (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ)
    (hS : HasDerivAt S_j S_j' α_j) (hG : 1 / σ ^ 2 + S_j α_j ≠ 0) :
    glmmFullCurvature S_j μ σ α_j = 0 := by
  unfold glmmFullCurvature; rw [glmmLinearisedCurvature_eq_deriv_sub μ hσ α_j (S_j α_j) hG,
    glmmVerticalCurvature_eq_sub μ hσ α_j hS hG, glmmLinearisedCurvature_add_glmmVerticalCurvature]
/-- Flatness of the full metric-orthogonal Ehresmann connection for every group $j$ of the centred
two-level logistic GLMM ($F_j^{\mathrm{full}} = 0$). -/
@[simp] theorem glmmFullCurvature_group_eq_zero {P : ℕ} (n_j : ℕ) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (α_j : ℝ) (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    glmmFullCurvature (fun a ↦ glmmGroupLikInfo n_j a x_j β) μ σ α_j = 0 :=
  glmmFullCurvature_eq_zero μ hσ α_j (hasDerivAt_glmmGroupLikInfo n_j α_j x_j β)
    (glmmGFFEntry_ne_zero n_j hσ α_j x_j β)

/-! ### Section 5.5: Prior Fraction (Pooling Factor) and Curvature Scaling -/

/-- The prior fraction (pooling factor) $\pi_j = (1/\sigma^2) / (1/\sigma^2 + S_j)$, measuring the
share of the total fiber precision $G_{FF,j} = 1/\sigma^2 + S_j$ contributed by the hierarchical
prior precision $1/\sigma^2$. -/
noncomputable def priorFraction (σ S_j : ℝ) : ℝ := (1 / σ ^ 2) / (1 / σ ^ 2 + S_j)
/-- Definitional unfolding of `priorFraction`. -/
theorem priorFraction_def (σ S_j : ℝ) :
    priorFraction σ S_j = (1 / σ ^ 2) / (1 / σ ^ 2 + S_j) := by rfl
/-- Per-group prior fraction $\pi_j$ for group $j$ of the centred two-level logistic GLMM. -/
noncomputable def glmmPriorFraction {P : ℕ} (n_j : ℕ) (σ α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) : ℝ :=
  priorFraction σ (glmmGroupLikInfo n_j α_j x_j β)
/-- Definitional unfolding of `glmmPriorFraction`. -/
theorem glmmPriorFraction_def {P : ℕ} (n_j : ℕ) (σ α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    glmmPriorFraction n_j σ α_j x_j β = priorFraction σ (glmmGroupLikInfo n_j α_j x_j β) := by rfl
/-- Expressing `glmmPriorFraction` as $(1/\sigma^2) / G_{FF,j}$. -/
theorem glmmPriorFraction_eq_div_glmmGFFEntry {P : ℕ} (n_j : ℕ) (σ α_j : ℝ)
    (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    glmmPriorFraction n_j σ α_j x_j β = (1 / σ ^ 2) / glmmGFFEntry n_j σ α_j x_j β := by rfl
/-- The prior fraction $\pi_j$ coincides with the $\mu$-direction Ehresmann connection coefficient
$A_{j,\mu} = 1 / (\sigma^2 G_{FF,j})$. -/
theorem priorFraction_eq_glmmConnMu (σ S_j : ℝ) :
    priorFraction σ S_j = glmmConnMu σ (1 / σ ^ 2 + S_j) := by
  unfold priorFraction glmmConnMu; rw [div_div]
/-- Equivalent odds-form expression $\pi_j = 1 / (1 + S_j \sigma^2)$ for the prior fraction when
$\sigma \ne 0$. -/
theorem priorFraction_eq_inv_one_add {σ : ℝ} (hσ : σ ≠ 0) (S_j : ℝ) :
    priorFraction σ S_j = 1 / (1 + S_j * σ ^ 2) := by
  unfold priorFraction; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  calc (1 / σ ^ 2) / (1 / σ ^ 2 + S_j) = (1 / σ ^ 2 * σ ^ 2) / ((1 / σ ^ 2 + S_j) * σ ^ 2) :=
          (mul_div_mul_right (1 / σ ^ 2) (1 / σ ^ 2 + S_j) hσ2).symm
    _ = 1 / (1 + S_j * σ ^ 2) := by rw [one_div_mul_cancel hσ2, add_mul, one_div_mul_cancel hσ2]
/-- With zero likelihood information ($S_j = 0$), the prior fraction equals $1$ (complete pooling).
-/
@[simp, grind =] theorem priorFraction_zero_right {σ : ℝ} (hσ : σ ≠ 0) : priorFraction σ 0 = 1 := by
  rw [priorFraction_eq_inv_one_add hσ]; norm_num
/-- The prior fraction $\pi_j$ is strictly positive whenever $\sigma \ne 0$ and $S_j \ge 0$. -/
theorem priorFraction_pos {σ : ℝ} (hσ : σ ≠ 0) {S_j : ℝ} (hS : 0 ≤ S_j) :
    0 < priorFraction σ S_j := by
  unfold priorFraction; have hnum : 0 < 1 / σ ^ 2 := one_div_pos.mpr (sq_pos_of_ne_zero hσ)
  exact div_pos hnum (by linarith)
/-- The prior fraction $\pi_j$ is at most $1$ whenever $\sigma \ne 0$ and $S_j \ge 0$. -/
theorem priorFraction_le_one {σ : ℝ} (hσ : σ ≠ 0) {S_j : ℝ} (hS : 0 ≤ S_j) :
    priorFraction σ S_j ≤ 1 := by
  unfold priorFraction; have hnum : 0 < 1 / σ ^ 2 := one_div_pos.mpr (sq_pos_of_ne_zero hσ)
  rw [div_le_one (by linarith)]; linarith
/-- The prior fraction $\pi_j$ is strictly less than $1$ whenever $\sigma \ne 0$ and $S_j > 0$. -/
theorem priorFraction_lt_one {σ : ℝ} (hσ : σ ≠ 0) {S_j : ℝ} (hS : 0 < S_j) :
    priorFraction σ S_j < 1 := by
  unfold priorFraction; have hnum : 0 < 1 / σ ^ 2 := one_div_pos.mpr (sq_pos_of_ne_zero hσ)
  rw [div_lt_one (by linarith)]; linarith
/-- For any group with at least one observation ($n_j > 0$) and $\sigma \ne 0$, the GLMM prior
fraction $\pi_j$ lies strictly in the unit interval $(0, 1)$. -/
theorem glmmPriorFraction_mem_Ioo {P : ℕ} {n_j : ℕ} (hn : 0 < n_j) {σ : ℝ} (hσ : σ ≠ 0)
    (α_j : ℝ) (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    0 < glmmPriorFraction n_j σ α_j x_j β ∧ glmmPriorFraction n_j σ α_j x_j β < 1 :=
  ⟨priorFraction_pos hσ (glmmGroupLikInfo_nonneg n_j α_j x_j β),
   priorFraction_lt_one hσ (glmmGroupLikInfo_pos hn α_j x_j β)⟩
/-- Equivalence of the prior fraction with the Gelman--Pardoe (2006) Gaussian pooling factor: for a
normal hierarchical model with group prior variance $\sigma_\alpha^2$ and within-group sample mean
variance $\sigma_y^2 / n_j$ (so likelihood precision is $S_j = n_j / \sigma_y^2$), $\omega = 1 -
\frac{\sigma_\alpha^2}{\sigma_\alpha^2 + \sigma_y^2 / n_j} = \frac{1 / \sigma_\alpha^2}{1 /
\sigma_\alpha^2 + n_j / \sigma_y^2} = \mathrm{priorFraction}(\sigma_\alpha, n_j / \sigma_y^2).$ -/
theorem gelmanPardoe_poolingFactor_eq_priorFraction {σ_α σ_y : ℝ}
    (hα : σ_α ≠ 0) (hy : σ_y ≠ 0) {n_j : ℕ} (hn : 0 < n_j) :
    1 - σ_α ^ 2 / (σ_α ^ 2 + σ_y ^ 2 / (n_j : ℝ)) = priorFraction σ_α ((n_j : ℝ) / σ_y ^ 2) := by
  unfold priorFraction; have hα2 : 0 < σ_α ^ 2 := sq_pos_of_ne_zero hα
  have hy2 : 0 < σ_y ^ 2 := sq_pos_of_ne_zero hy; have hnr : 0 < (n_j : ℝ) := Nat.cast_pos.mpr hn
  have hd1 : σ_α ^ 2 + σ_y ^ 2 / (n_j : ℝ) ≠ 0 := ne_of_gt (add_pos hα2 (div_pos hy2 hnr))
  have hd2 : 1 / σ_α ^ 2 + (n_j : ℝ) / σ_y ^ 2 ≠ 0 :=
    ne_of_gt (add_pos (one_div_pos.mpr hα2) (div_pos hnr hy2))
  field_simp; ring
/-- The linearised curvature expressed in terms of the prior fraction $\pi_j$ and $\sigma$: $F_j =
-\frac{2}{\sigma^5 G_{FF,j}^2} = -\frac{2 \pi_j^2}{\sigma}.$ -/
theorem glmmLinearisedCurvature_eq_neg_two_mul_priorFraction_sq_div {σ : ℝ} (hσ : σ ≠ 0) (S_j : ℝ) :
    glmmLinearisedCurvature σ (1 / σ ^ 2 + S_j) = -2 * (priorFraction σ S_j) ^ 2 / σ := by
  unfold glmmLinearisedCurvature priorFraction; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hσ5 : σ ^ 5 ≠ 0 := pow_ne_zero 5 hσ; rw [div_pow, one_div_pow]; field_simp
/-- The magnitude of the linearised curvature satisfies $|F_j| = 2 \pi_j^2 / \sigma$ for all $\sigma
> 0$, demonstrating that the spurious linearised curvature is controlled directly by the prior
fraction $\pi_j$. -/
theorem abs_glmmLinearisedCurvature_eq_two_mul_priorFraction_sq_div {σ : ℝ} (hσ : 0 < σ) (S_j : ℝ) :
    |glmmLinearisedCurvature σ (1 / σ ^ 2 + S_j)| = 2 * (priorFraction σ S_j) ^ 2 / σ := by
  rw [glmmLinearisedCurvature_eq_neg_two_mul_priorFraction_sq_div (ne_of_gt hσ) S_j]
  have hpos : 0 ≤ 2 * (priorFraction σ S_j) ^ 2 / σ :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt hσ)
  have hneg : -2 * (priorFraction σ S_j) ^ 2 / σ = -(2 * (priorFraction σ S_j) ^ 2 / σ) := by ring
  rw [hneg, abs_neg, abs_of_nonneg hpos]

/-! ### Section 5.6: Synthetic Circular Loop Stokes Validation -/

/-- Area $\pi r^2$ enclosed by a synthetic circular validation loop of radius $r$ in the $(\mu,
\sigma)$ base plane. -/
noncomputable def circleLoopArea (r : ℝ) : ℝ := Real.pi * r ^ 2
/-- Definitional unfolding of `circleLoopArea`. -/
theorem circleLoopArea_def (r : ℝ) : circleLoopArea r = Real.pi * r ^ 2 := by rfl
/-- At radius $r = 0$, the enclosed loop area vanishes. -/
@[simp, grind =]
theorem circleLoopArea_zero : circleLoopArea 0 = 0 := by unfold circleLoopArea; ring
/-- For any nonzero radius $r \ne 0$, the enclosed circular loop area $\pi r^2$ is strictly
positive. -/
theorem circleLoopArea_pos {r : ℝ} (hr : r ≠ 0) : 0 < circleLoopArea r :=
  mul_pos Real.pi_pos (sq_pos_of_ne_zero hr)
/-- First-order Stokes displacement prediction $\Delta \alpha_j^{\mathrm{Stokes}} = F_j \cdot \pi
r^2$ for the fiber-frozen linearised connection integrated around a circle of radius $r$ in $(\mu,
\sigma)$ space. -/
noncomputable def glmmStokesDisplacement (σ G_FF_j r : ℝ) : ℝ :=
  glmmLinearisedCurvature σ G_FF_j * circleLoopArea r
/-- Definitional unfolding of `glmmStokesDisplacement`. -/
theorem glmmStokesDisplacement_def (σ G_FF_j r : ℝ) :
    glmmStokesDisplacement σ G_FF_j r = glmmLinearisedCurvature σ G_FF_j * circleLoopArea r := by
  rfl
/-- At loop radius $r = 0$, the first-order Stokes displacement vanishes. -/
@[simp, grind =]
theorem glmmStokesDisplacement_zero (σ G_FF_j : ℝ) : glmmStokesDisplacement σ G_FF_j 0 = 0 := by
  unfold glmmStokesDisplacement; rw [circleLoopArea_zero, mul_zero]
/-- For $\sigma > 0$, $G_{FF,j} \ne 0$, and $r \ne 0$, the first-order Stokes displacement of the
linearised connection is strictly negative ($\Delta \alpha_j^{\mathrm{Stokes}} < 0$). -/
theorem glmmStokesDisplacement_neg {σ G_FF_j r : ℝ} (hσ : 0 < σ) (hG : G_FF_j ≠ 0) (hr : r ≠ 0) :
    glmmStokesDisplacement σ G_FF_j r < 0 :=
  mul_neg_of_neg_of_pos (glmmLinearisedCurvature_neg hσ hG) (circleLoopArea_pos hr)
/-- First-order Stokes prediction for the linearised holonomy ratio $H_j = 1 + F_j \cdot \pi r^2 /
\alpha_{0j}$ at initial fiber displacement $\alpha_{0j} \ne 0$. -/
noncomputable def glmmLinearisedHolonomyFactor (σ G_FF_j r α_0j : ℝ) : ℝ :=
  1 + glmmStokesDisplacement σ G_FF_j r / α_0j
/-- Definitional unfolding of `glmmLinearisedHolonomyFactor`. -/
theorem glmmLinearisedHolonomyFactor_def (σ G_FF_j r α_0j : ℝ) :
    glmmLinearisedHolonomyFactor σ G_FF_j r α_0j =
      1 + glmmStokesDisplacement σ G_FF_j r / α_0j := by rfl
/-- At loop radius $r = 0$, the linearised holonomy factor equals $1$. -/
@[simp, grind =] theorem glmmLinearisedHolonomyFactor_zero_radius (σ G_FF_j α_0j : ℝ) :
    glmmLinearisedHolonomyFactor σ G_FF_j 0 α_0j = 1 := by
  unfold glmmLinearisedHolonomyFactor; rw [glmmStokesDisplacement_zero, zero_div, add_zero]
/-- When $\alpha_{0j} > 0$, $\sigma > 0$, $G_{FF,j} \ne 0$, and $r \ne 0$, the linearised holonomy
factor satisfies $H_j < 1$ (contractive relative displacement). -/
theorem glmmLinearisedHolonomyFactor_lt_one {σ G_FF_j r α_0j : ℝ}
    (hσ : 0 < σ) (hG : G_FF_j ≠ 0) (hr : r ≠ 0) (hα : 0 < α_0j) :
    glmmLinearisedHolonomyFactor σ G_FF_j r α_0j < 1 := by
  unfold glmmLinearisedHolonomyFactor
  linarith [div_neg_of_neg_of_pos (glmmStokesDisplacement_neg hσ hG hr) hα]
/-- When $\alpha_{0j} < 0$, $\sigma > 0$, $G_{FF,j} \ne 0$, and $r \ne 0$, the linearised holonomy
factor satisfies $1 < H_j$. -/
theorem one_lt_glmmLinearisedHolonomyFactor {σ G_FF_j r α_0j : ℝ}
    (hσ : 0 < σ) (hG : G_FF_j ≠ 0) (hr : r ≠ 0) (hα : α_0j < 0) :
    1 < glmmLinearisedHolonomyFactor σ G_FF_j r α_0j := by
  unfold glmmLinearisedHolonomyFactor
  linarith [div_pos_of_neg_of_neg (glmmStokesDisplacement_neg hσ hG hr) hα]

end Papers.arxiv_2606_19655
