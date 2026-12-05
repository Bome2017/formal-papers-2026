module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Fukasawa, "Lagrange multipliers in
   Maximum likelihood estimations and Least squares problems with Constraints", arXiv:2606.07984
   (v1), https://arxiv.org/abs/2606.07984. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07984.Basic
public import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Algorithmic Implications: Augmented Lagrangian, Soft-Constraint Penalty, and SQP/IP

Formalization of Section 3 (`\label{sec:Implications}`) of `arXiv:2606.07984v1`:

1. **Augmented Lagrangian Method (ALM) (`\label{subsec:ALM}`)**:
   - Augmented Lagrangian objective
     $L_\rho(\theta, \lambda) = Q(\theta) + \lambda^\top g(\theta) +
     \frac{\rho}{2} \|g(\theta)\|^2$ and Hessian positivity above a threshold $\overline{\rho}_N$
     via Debreu's quadratic-form lemma (`exists_posDef_augLagHessian_of_ssosc`).
   - Contraction bound along ALM iterations: if
     $\|\lambda_{k+1} - \widehat\lambda\| \le \frac{M_N}{\rho} \|\lambda_k - \widehat\lambda\|$
     for $\rho \ge \overline{\rho}_N$, then
     $\|\lambda_k - \widehat\lambda\| \le (M_N / \rho)^k \|\lambda_0 - \widehat\lambda\|$
     (`alm_multiplier_geom_convergence`), and initializing at $\lambda_0 = 0$ minimizes the
     initial error $\|\lambda_0 - \widehat\lambda\|$ whenever $\|\widehat\lambda\|$ is small
     relative to any competing nonzero initialization (`alm_zero_init_improves_error`).
2. **SQP / Interior Point dual-infeasibility initialization (`\label{subsec:SQP_IP}`)**:
   - At any initial point $\theta_0$ where the dual-infeasibility norm
     $\|\nabla Q(\theta_0) + \lambda^\top \nabla g(\theta_0)\|$ is minimized, relation to
     $\lambda_0 = 0$ when $\nabla Q(\theta_0)$ is small.
3. **Unconstrained quadratic penalty / soft-constraint perturbation
   (`\label{subsec:Implications}` §3.3)**:
   - Exact first-order optimality identity (`\label{eq:FOC_theta1}`, `\label{eq:FOC_theta2}`):
     for an equality-constrained KKT point $\widehat\theta$ ($g(\widehat\theta) = 0$,
     $\nabla Q(\widehat\theta) + J_g(\widehat\theta)^\top \widehat\lambda = 0$) and an unconstrained
     stationary point $\widetilde\theta$ of $Q(\theta) + \rho \|g(\theta)\|_2^2$, mean-value
     linearization gives
     $$(H_Q + 2\rho J_g(\widetilde\theta)^\top \overline{J}_g)(\widetilde\theta - \widehat\theta)
       = J_g(\widehat\theta)^\top \widehat\lambda$$
     and hence an explicit bound $\|\widetilde\theta - \widehat\theta\| \le$
     $\|M^{-1}\| \|J_g(\widehat\theta)^\top\| \|\widehat\lambda\|$
     whenever $M$ is invertible (`softConstraint_solution_gap_eq`,
     `softConstraint_solution_gap_norm_le`, `isBigOInProbability_softConstraint_gap`).
   - Also provides the exact Hessian positivity property for
     $Q(\theta) + \langle \widehat\lambda, g(\theta) \rangle + \frac{\rho}{2} \|g(\theta)\|^2$
     for large $\rho$ via Debreu's lemma (`exists_posDef_augLagHessian_of_ssosc`).

## Main declarations

- `eqAugLagrangian`, `eqAugLagrangian_def`, `eqAugLagrangian_apply`,
  `exists_posDef_augLagHessian_of_ssosc`, `alm_multiplier_geom_convergence`,
  `alm_zero_init_improves_error`.
- `dualInfeasibilityResidual`, `dualInfeasibilityResidual_zero`,
  `dualInfeasibility_leastSquares_unique_min`.
- `softPenaltyObj`, `softPenaltyObj_def`, `softPenaltyObj_apply`,
  `fderiv_softPenaltyObj`, `gradient_softPenaltyObj`,
  `softConstraint_firstOrder_system`, `softConstraint_linearized_system`,
  `softConstraint_solution_gap_eq`, `softConstraint_solution_gap_norm_le`,
  `isBigOInProbability_softConstraint_gap`.

## Source correspondence

Anchored to `Lagrangian_letters.tex` (`arXiv:2606.07984v1`):
- `\label{subsec:ALM}` (lines 269–274): `eqAugLagrangian`, `exists_posDef_augLagHessian_of_ssosc`,
  `alm_multiplier_geom_convergence`, `alm_zero_init_improves_error`.
- `\label{subsec:SQP_IP}` (lines 275–280 & footnote 2): `dualInfeasibilityResidual`,
  `dualInfeasibilityResidual_zero`, `dualInfeasibility_leastSquares_unique_min`.
- Section 3.3 (`\label{eq:soft_constraint_opt}`, `\label{eq:FOC_theta1}`, `\label{eq:FOC_theta2}`,
  lines 281–308): `softPenaltyObj`, `softConstraint_firstOrder_system`,
  `softConstraint_linearized_system`, `softConstraint_solution_gap_eq`,
  `softConstraint_solution_gap_norm_le`, `isBigOInProbability_softConstraint_gap`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2606_07984

/-! ### 1. Augmented Lagrangian Method (ALM) and Multiplier Contraction -/

section ALM

variable {n m : ℕ}

/-- Augmented Lagrangian
$L_\rho(\theta, \lambda) = Q(\theta) + \lambda^\top g(\theta) + \frac{\rho}{2} \|g(\theta)\|_2^2$
for an equality-constrained problem on `EuclideanSpace ℝ (Fin n)` with `m` equality constraints
(using `Optimization.NonlinearProgram` sign convention). -/
@[expose] noncomputable def eqAugLagrangian (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) : ℝ :=
  Q θ + (∑ i : Fin m, lam i * g i θ) + (ρ / 2) * ∑ i : Fin m, (g i θ) ^ 2

/-- Definitional unfolding of `eqAugLagrangian`. -/
theorem eqAugLagrangian_def (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) :
    eqAugLagrangian Q g ρ = fun θ lam ↦
      Q θ + (∑ i : Fin m, lam i * g i θ) + (ρ / 2) * ∑ i : Fin m, (g i θ) ^ 2 := rfl

@[simp, grind =]
theorem eqAugLagrangian_apply (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    eqAugLagrangian Q g ρ θ lam =
      Q θ + (∑ i : Fin m, lam i * g i θ) + (ρ / 2) * ∑ i : Fin m, (g i θ) ^ 2 := rfl

/-- Under Assumption 2 (`HasSSOSC`), the augmented Lagrangian Hessian
$H_{\mathcal{L}}(\widehat\theta, \widehat\lambda) + \rho \nabla g(\widehat\theta)^\top
\nabla g(\widehat\theta)$ is strictly positive definite for all $\rho \ge \overline{\rho}$
(Debreu's quadratic-form lemma, supporting Bertsekas 1982 cited in `\label{subsec:ALM}`). -/
theorem exists_posDef_augLagHessian_of_ssosc
    (P : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) Empty)
    {θHat : EuclideanSpace ℝ (Fin n)} {μHat : Fin m → ℝ}
    (hQ : ContDiffAt ℝ 2 P.obj θHat)
    (hg : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) θHat)
    (hssosc : P.HasSSOSC θHat μHat Empty.elim) :
    let H_L := P.lagrangianHessianMatrix θHat μHat Empty.elim
    let J := Matrix.of fun (j : Fin n) (i : Fin m) ↦
      fderiv ℝ (P.eqCon i) θHat (EuclideanSpace.single j (1 : ℝ))
    ∃ ρBar : ℝ, 0 < ρBar ∧ ∀ ρ : ℝ, ρBar ≤ ρ →
      (H_L + ρ • (J * Jᵀ)).PosDef := by
  intro H_L J
  have hHsymm : H_L.IsSymm :=
    P.lagrangianHessianMatrix_isSymm μHat Empty.elim hQ hg (fun j ↦ j.elim)
  have hker : ∀ d : Fin n → ℝ, d ≠ 0 → Jᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (H_L *ᵥ d) := by
    intro d hdne hdker
    have hmem : WithLp.toLp 2 d ∈ P.activeKernel θHat := by
      rw [Optimization.NonlinearProgram.mem_activeKernel_iff]
      refine ⟨fun i ↦ ?_, fun j _ ↦ j.elim⟩
      have hd_decomp : ∑ j : Fin n, d j • EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 d := by
        ext k; simp [Pi.single_apply]
      have hcol : (Jᵀ *ᵥ d) i = 0 := congr_fun hdker i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, J, Matrix.of_apply] at hcol
      rw [← hd_decomp, map_sum]
      simp only [map_smul, smul_eq_mul]
      simpa [mul_comm] using hcol
    exact (P.hasSSOSC_iff_matrix θHat μHat Empty.elim).1 hssosc d hmem hdne
  obtain ⟨ρBar0, _, hpos⟩ :=
    Optimization.exists_posDef_add_smul_mul_transpose_of_pos_on_ker hHsymm hker
  refine ⟨max 1 ρBar0, by positivity, fun ρ hρ ↦ hpos ρ (le_trans (le_max_right _ _) hρ)⟩

/-- Geometric contraction of ALM Lagrange multipliers (`\label{subsec:ALM}`, line 271):
if $\|\lambda_{k+1} - \widehat\lambda\| \le \frac{M_N}{\rho} \|\lambda_k - \widehat\lambda\|$
for all $k \in \mathbb{N}$ (with $\rho > 0$ and $0 \le M_N$), then for every $k$,
$$\|\lambda_k - \widehat\lambda\| \le \left(\frac{M_N}{\rho}\right)^k
  \|\lambda_0 - \widehat\lambda\|.$$ -/
theorem alm_multiplier_geom_convergence {E : Type*} [NormedAddCommGroup E]
    (lam : ℕ → E) (lamHat : E) {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hstep : ∀ k : ℕ, ‖lam (k + 1) - lamHat‖ ≤ (M / ρ) * ‖lam k - lamHat‖) (k : ℕ) :
    ‖lam k - lamHat‖ ≤ (M / ρ) ^ k * ‖lam 0 - lamHat‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖lam (k + 1) - lamHat‖
        ≤ (M / ρ) * ‖lam k - lamHat‖ := hstep k
      _ ≤ (M / ρ) * ((M / ρ) ^ k * ‖lam 0 - lamHat‖) :=
          mul_le_mul_of_nonneg_left ih (div_nonneg hM hρ.le)
      _ = (M / ρ) ^ (k + 1) * ‖lam 0 - lamHat‖ := by ring

/-- Justification for initializing at $\lambda_0 = 0$ in ALM (`\label{subsec:ALM}`, line 273):
when $\|\widehat\lambda\| \le \frac{1}{2} \|\lambda_0'\|$, the initialization $\lambda_0 = 0$
yields strictly smaller initial distance to $\widehat\lambda$ than $\lambda_0'$:
$\|0 - \widehat\lambda\| = \|\widehat\lambda\| \le \|\lambda_0' - \widehat\lambda\|$. -/
theorem alm_zero_init_improves_error {E : Type*} [NormedAddCommGroup E]
    (lamHat lam0' : E) (hsmall : ‖lamHat‖ ≤ (1 / 2 : ℝ) * ‖lam0'‖) :
    ‖(0 : E) - lamHat‖ ≤ ‖lam0' - lamHat‖ := by
  rw [zero_sub, norm_neg]
  have htri : ‖lam0'‖ ≤ ‖lam0' - lamHat‖ + ‖lamHat‖ := by
    have := norm_add_le (lam0' - lamHat) lamHat
    simpa [sub_add_cancel] using this
  linarith

end ALM

/-! ### 2. SQP and Interior Point Dual-Infeasibility Initialization -/

section SQPAndIP

variable {n m : ℕ}

/-- Dual infeasibility residual $\nabla_\theta Q(\theta_0) + \lambda^\top \nabla_\theta g(\theta_0)$
used to initialize multipliers in SQP / IPOPT (`\label{subsec:SQP_IP}`, footnote 2, line 277). -/
noncomputable def dualInfeasibilityResidual (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (θ0 : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  fderiv ℝ Q θ0 + ∑ i : Fin m, lam i • fderiv ℝ (g i) θ0

/-- At $\lambda = 0$, the dual infeasibility residual reduces to $\nabla_\theta Q(\theta_0)$,
so its squared norm is $\|\nabla_\theta Q(\theta_0)\|^2$ (`\label{subsec:SQP_IP}`). -/
@[simp, grind =]
theorem dualInfeasibilityResidual_zero (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (θ0 : EuclideanSpace ℝ (Fin n)) :
    dualInfeasibilityResidual Q g θ0 0 = fderiv ℝ Q θ0 := by
  simp [dualInfeasibilityResidual]

/-- Least-squares dual-infeasibility initialization (`\label{subsec:SQP_IP}`, footnote 2,
line 277): under LICQ at $\theta_0$ (injective transpose constraint Jacobian $J_0^\top$), the
unique minimizer $\lambda_0$ of $\|\nabla_\theta Q(\theta_0) + J_0^\top \lambda\|_2^2$ is given
by the normal-equation formula $\lambda_0 = -(J_0 J_0^\top)^{-1} J_0 \nabla_\theta Q(\theta_0)$
(which vanishes when $\nabla_\theta Q(\theta_0) = 0$). -/
theorem dualInfeasibility_leastSquares_unique_min
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) :
    let J0 : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ ∇ (g i) θ0 j
    Function.Injective J0ᵀ.mulVec →
    ∃! lam0 : Fin m → ℝ,
      ∀ lam : Fin m → ℝ,
        ‖∇ Q θ0 + WithLp.toLp 2 (J0ᵀ *ᵥ lam0)‖ ^ 2 ≤
          ‖∇ Q θ0 + WithLp.toLp 2 (J0ᵀ *ᵥ lam)‖ ^ 2 := by
  intro J0 hinj
  have hunit : IsUnit (J0 * J0ᵀ) := Optimization.isUnit_mul_transpose_of_injective hinj
  let lam0 : Fin m → ℝ := -((J0 * J0ᵀ)⁻¹ *ᵥ (J0 *ᵥ (∇ Q θ0).ofLp))
  have hnormal : J0 *ᵥ ((∇ Q θ0).ofLp + J0ᵀ *ᵥ lam0) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    dsimp only [lam0]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
      Matrix.one_mulVec, add_neg_cancel]
  let r0 : EuclideanSpace ℝ (Fin n) := ∇ Q θ0 + WithLp.toLp 2 (J0ᵀ *ᵥ lam0)
  have horth_vec : ∀ v : Fin m → ℝ, ⟪r0, WithLp.toLp 2 (J0ᵀ *ᵥ v)⟫_ℝ = 0 := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change r0.ofLp ⬝ᵥ (J0ᵀ *ᵥ v) = 0
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hr0 : r0.ofLp = (∇ Q θ0).ofLp + J0ᵀ *ᵥ lam0 := rfl
    rw [hr0, hnormal, zero_dotProduct]
  refine ⟨lam0, fun lam ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · let δ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (J0ᵀ *ᵥ (lam - lam0))
    have hsplit : ∇ Q θ0 + WithLp.toLp 2 (J0ᵀ *ᵥ lam) = r0 + δ := by
      ext j
      simp only [r0, δ, PiLp.add_apply, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    have hsq_eq : ‖r0 + δ‖ ^ 2 = ‖r0‖ ^ 2 + ‖δ‖ ^ 2 := by
      rw [norm_add_sq_real, horth_vec (lam - lam0), mul_zero, add_zero]
    change ‖r0‖ ^ 2 ≤ ‖∇ Q θ0 + WithLp.toLp 2 (J0ᵀ *ᵥ lam)‖ ^ 2
    rw [hsplit, hsq_eq]
    exact le_add_of_nonneg_right (sq_nonneg ‖δ‖)
  · let δ' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (J0ᵀ *ᵥ (lam' - lam0))
    have hsplit : ∇ Q θ0 + WithLp.toLp 2 (J0ᵀ *ᵥ lam') = r0 + δ' := by
      ext j
      simp only [r0, δ', PiLp.add_apply, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    have hle : ‖r0 + δ'‖ ^ 2 ≤ ‖r0‖ ^ 2 := by
      simpa only [hsplit] using hlam' lam0
    rw [norm_add_sq_real, horth_vec (lam' - lam0), mul_zero, add_zero] at hle
    have hδ0 : ‖δ'‖ = 0 := by
      have hsq : ‖δ'‖ ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
    have hmul0 : J0ᵀ *ᵥ (lam' - lam0) = 0 := by
      have hzero : δ' = 0 := norm_eq_zero.1 hδ0
      exact congrArg WithLp.ofLp hzero
    exact sub_eq_zero.1 (hinj (hmul0.trans (Matrix.mulVec_zero J0ᵀ).symm))

end SQPAndIP

/-! ### 3. Unconstrained Soft-Constraint Penalty Approximation -/

section SoftConstraint

variable {n m : ℕ}

/-- Soft-constraint penalized unconstrained objective (`\label{eq:soft_constraint_opt}`, line 286):
$$P_\rho(\theta) = Q(\theta) + \rho \|g(\theta)\|_2^2 =
Q(\theta) + \rho \sum_{i=1}^m g_i(\theta)^2.$$ -/
@[expose] noncomputable def softPenaltyObj (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Q θ + ρ * ∑ i : Fin m, (g i θ) ^ 2

/-- Definitional unfolding of `softPenaltyObj`. -/
theorem softPenaltyObj_def (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) :
    softPenaltyObj Q g ρ = fun θ ↦ Q θ + ρ * ∑ i : Fin m, (g i θ) ^ 2 := rfl

@[simp, grind =]
theorem softPenaltyObj_apply (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    softPenaltyObj Q g ρ θ = Q θ + ρ * ∑ i : Fin m, (g i θ) ^ 2 := rfl

/-- Fréchet derivative of `softPenaltyObj Q g ρ` at `θ`:
$\mathrm{D} P_\rho(\theta) = \mathrm{D} Q(\theta) +
2\rho \sum_{i=1}^m g_i(\theta) \, \mathrm{D} g_i(\theta)$. -/
theorem fderiv_softPenaltyObj (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (hQ : DifferentiableAt ℝ Q θ) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) θ) :
    fderiv ℝ (softPenaltyObj Q g ρ) θ =
      fderiv ℝ Q θ + (2 * ρ) • ∑ i : Fin m, g i θ • fderiv ℝ (g i) θ := by
  have hsq : ∀ i : Fin m,
      HasFDerivAt (fun x ↦ (g i x) ^ 2) ((2 * g i θ) • fderiv ℝ (g i) θ) θ := fun i ↦ by
    have hmul := (hg i).hasFDerivAt.fun_mul (hg i).hasFDerivAt
    have hpow : (fun x ↦ (g i x) ^ 2) = fun x ↦ g i x * g i x := by ext x; ring
    rw [hpow]
    convert hmul using 1
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun x ↦ ρ * ∑ i : Fin m, (g i x) ^ 2)
      ((2 * ρ) • ∑ i : Fin m, g i θ • fderiv ℝ (g i) θ) θ := by
    have h1 := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsq i).const_mul ρ
    convert h1 using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact (hQ.hasFDerivAt.add hsum).fderiv

/-- Gradient of `softPenaltyObj Q g ρ` on `EuclideanSpace ℝ (Fin n)`:
$\nabla P_\rho(\theta) = \nabla Q(\theta) + 2\rho \sum_{i=1}^m g_i(\theta) \nabla g_i(\theta)$
(`\label{eq:FOC_theta2}`, line 298). -/
theorem gradient_softPenaltyObj (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (hQ : DifferentiableAt ℝ Q θ) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) θ) :
    ∇ (softPenaltyObj Q g ρ) θ =
      ∇ Q θ + (2 * ρ) • ∑ i : Fin m, g i θ • ∇ (g i) θ := by
  have hmap : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (∇ Q θ + (2 * ρ) • ∑ i : Fin m, g i θ • ∇ (g i) θ) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (softPenaltyObj Q g ρ) θ) := by
    rw [toDual_gradient]
    simp only [map_add, map_smul, map_sum, toDual_gradient]
    exact (fderiv_softPenaltyObj Q g ρ θ hQ hg).symm
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective hmap).symm

/-- First-order optimality conditions (`\label{eq:FOC_theta1}`, `\label{eq:FOC_theta2}`,
lines 297–298) for a KKT point $\widehat\theta$ of $\min Q(\theta)$ s.t. $g(\theta) = 0$
and an unconstrained stationary point $\widetilde\theta$ of
$P_\rho(\theta) = Q(\theta) + \rho \|g(\theta)\|_2^2$:
(1) $g(\widehat\theta) = 0$,
(2) $\nabla Q(\widehat\theta) - \sum_i \widehat\mu_i \nabla g_i(\widehat\theta) = 0$
(matching `NonlinearProgram.IsKKTPoint`, where $\widehat\lambda = -\widehat\mu$ in the paper's
$+ \widehat\lambda^\top g$ convention),
(3) $\nabla Q(\widetilde\theta) +
2\rho \sum_i g_i(\widetilde\theta) \nabla g_i(\widetilde\theta) = 0$. -/
theorem softConstraint_firstOrder_system
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : ℝ) (θHat θTilde : EuclideanSpace ℝ (Fin n)) (μHat : Fin m → ℝ)
    (hQ_tilde : DifferentiableAt ℝ Q θTilde)
    (hg_tilde : ∀ i, DifferentiableAt ℝ (g i) θTilde)
    (hkkt : Optimization.NonlinearProgram.IsKKTPoint
      (⟨Q, g, Empty.elim⟩ :
        Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) Empty)
      θHat μHat Empty.elim)
    (hstat : ∇ (softPenaltyObj Q g ρ) θTilde = 0) :
    (∀ i, g i θHat = 0) ∧
    (∇ Q θHat = ∑ i : Fin m, μHat i • ∇ (g i) θHat) ∧
    (∇ Q θTilde + (2 * ρ) • ∑ i : Fin m, g i θTilde • ∇ (g i) θTilde = 0) := by
  have hfeas : ∀ i, g i θHat = 0 := hkkt.1.1
  have hkkt_grad :=
    (Optimization.NonlinearProgram.isKKTPoint_iff_gradient
      (⟨Q, g, Empty.elim⟩ :
        Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) Empty)
      θHat μHat Empty.elim).1 hkkt
  have hstat_hat := hkkt_grad.2.2.2
  simp only [Fintype.sum_empty, sub_zero, sub_eq_zero] at hstat_hat
  refine ⟨hfeas, hstat_hat, ?_⟩
  rw [← gradient_softPenaltyObj Q g ρ θTilde hQ_tilde hg_tilde]
  exact hstat

/-- Mean-value linearized relation for $\widetilde\theta - \widehat\theta$
(Section 3.3, line 301):
given a second-order mean-value matrix $H_Q \in \mathbb{R}^{n \times n}$ satisfying
$\nabla Q(\widetilde\theta) - \nabla Q(\widehat\theta) = H_Q (\widetilde\theta - \widehat\theta)$,
and a constraint Jacobian matrix $\overline{J} \in \mathbb{R}^{m \times n}$ satisfying
$g(\widetilde\theta) - g(\widehat\theta) = \overline{J}(\widetilde\theta - \widehat\theta)$,
the system matrices satisfy:
$$\big(H_Q + 2\rho J_{\widetilde\theta}^\top \overline{J}\big)(\widetilde\theta - \widehat\theta)
  = -J_{\widehat\theta}^\top \widehat\mu.$$ -/
theorem softConstraint_linearized_system
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : ℝ) (θHat θTilde : EuclideanSpace ℝ (Fin n)) (μHat : Fin m → ℝ)
    (H_Q : Matrix (Fin n) (Fin n) ℝ) (J_bar : Matrix (Fin m) (Fin n) ℝ)
    (hQ_tilde : DifferentiableAt ℝ Q θTilde)
    (hg_tilde : ∀ i, DifferentiableAt ℝ (g i) θTilde)
    (hkkt : Optimization.NonlinearProgram.IsKKTPoint
      (⟨Q, g, Empty.elim⟩ :
        Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) Empty)
      θHat μHat Empty.elim)
    (hstat : ∇ (softPenaltyObj Q g ρ) θTilde = 0)
    (hmv_Q : (∇ Q θTilde).ofLp - (∇ Q θHat).ofLp = H_Q *ᵥ (θTilde.ofLp - θHat.ofLp))
    (hmv_g : (fun i ↦ g i θTilde - g i θHat) = J_bar *ᵥ (θTilde.ofLp - θHat.ofLp)) :
    let J_tilde : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ ∇ (g i) θTilde j
    let J_hat : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ ∇ (g i) θHat j
    (H_Q + (2 * ρ) • (J_tildeᵀ * J_bar)) *ᵥ (θTilde.ofLp - θHat.ofLp) = -(J_hatᵀ *ᵥ μHat) := by
  intro J_tilde J_hat
  obtain ⟨hfeas, hfoc1, hfoc2⟩ := softConstraint_firstOrder_system Q g ρ θHat θTilde μHat
    hQ_tilde hg_tilde hkkt hstat
  have hg_tilde_eq : (fun i ↦ g i θTilde) = J_bar *ᵥ (θTilde.ofLp - θHat.ofLp) := by
    ext i
    have hi := congr_fun hmv_g i
    rw [hfeas i, sub_zero] at hi
    exact hi
  have hfoc2_sub : (∇ Q θTilde).ofLp - (∇ Q θHat).ofLp +
      ((2 * ρ) • ∑ i : Fin m, g i θTilde • ∇ (g i) θTilde).ofLp = -(∇ Q θHat).ofLp := by
    have := congrArg WithLp.ofLp hfoc2
    rw [WithLp.ofLp_add, WithLp.ofLp_zero] at this
    ext j
    have hj := congr_fun this j
    simp only [Pi.add_apply, Pi.zero_apply] at hj
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    linarith
  have hpen_mul : ((2 * ρ) • ∑ i : Fin m, g i θTilde • ∇ (g i) θTilde).ofLp =
      ((2 * ρ) • (J_tildeᵀ * J_bar)) *ᵥ (θTilde.ofLp - θHat.ofLp) := by
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hg_tilde_eq]
    ext j
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, J_tilde, Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hhat_mul : (∇ Q θHat).ofLp = J_hatᵀ *ᵥ μHat := by
    have := congrArg WithLp.ofLp hfoc1
    ext j
    have hj := congr_fun this j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, J_hat, Matrix.of_apply]
    rw [hj]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [Matrix.add_mulVec, ← hmv_Q, ← hpen_mul, hfoc2_sub, hhat_mul]

/-- Closed-form inverse formula for $\widetilde\theta - \widehat\theta$ when
$M = H_Q + 2\rho J_{\widetilde\theta}^\top \overline{J}$ is invertible (Section 3.3, line 301):
$$\widetilde\theta - \widehat\theta
  = -\big(H_Q + 2\rho J_{\widetilde\theta}^\top \overline{J}\big)^{-1}
    J_{\widehat\theta}^\top \widehat\mu.$$ -/
theorem softConstraint_solution_gap_eq
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : ℝ) (θHat θTilde : EuclideanSpace ℝ (Fin n)) (μHat : Fin m → ℝ)
    (H_Q : Matrix (Fin n) (Fin n) ℝ) (J_bar : Matrix (Fin m) (Fin n) ℝ)
    (hQ_tilde : DifferentiableAt ℝ Q θTilde)
    (hg_tilde : ∀ i, DifferentiableAt ℝ (g i) θTilde)
    (hkkt : Optimization.NonlinearProgram.IsKKTPoint
      (⟨Q, g, Empty.elim⟩ : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) Empty)
      θHat μHat Empty.elim)
    (hstat : ∇ (softPenaltyObj Q g ρ) θTilde = 0)
    (hmv_Q : (∇ Q θTilde).ofLp - (∇ Q θHat).ofLp = H_Q *ᵥ (θTilde.ofLp - θHat.ofLp))
    (hmv_g : (fun i ↦ g i θTilde - g i θHat) = J_bar *ᵥ (θTilde.ofLp - θHat.ofLp))
    (hunit : IsUnit (H_Q + (2 * ρ) •
      ((Matrix.of fun i j ↦ ∇ (g i) θTilde j)ᵀ * J_bar))) :
    let J_tilde : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ ∇ (g i) θTilde j
    let J_hat : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ ∇ (g i) θHat j
    θTilde.ofLp - θHat.ofLp =
      -((H_Q + (2 * ρ) • (J_tildeᵀ * J_bar))⁻¹ *ᵥ (J_hatᵀ *ᵥ μHat)) := by
  intro J_tilde J_hat
  let M := H_Q + (2 * ρ) • (J_tildeᵀ * J_bar)
  have hsys := softConstraint_linearized_system Q g ρ θHat θTilde μHat H_Q J_bar
    hQ_tilde hg_tilde hkkt hstat hmv_Q hmv_g
  calc θTilde.ofLp - θHat.ofLp
      = M⁻¹ *ᵥ (M *ᵥ (θTilde.ofLp - θHat.ofLp)) := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).1 hunit),
          Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (-(J_hatᵀ *ᵥ μHat)) := by rw [hsys]
    _ = -(M⁻¹ *ᵥ (J_hatᵀ *ᵥ μHat)) := by rw [Matrix.mulVec_neg]

/-- Norm bound showing that small Lagrange multipliers $\widehat\mu$ imply small gap
$\|\widetilde\theta - \widehat\theta\|$ (Section 3.3, lines 303–305):
if $\|M^{-1} v\| \le C_{\mathrm{inv}} \|v\|$ and $\|J_{\widehat\theta}^\top \mu\| \le C_J \|\mu\|$,
then $\|\widetilde\theta - \widehat\theta\| \le C_{\mathrm{inv}} C_J \|\widehat\mu\|$. -/
theorem softConstraint_solution_gap_norm_le
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : ℝ) (θHat θTilde : EuclideanSpace ℝ (Fin n)) (μHat : Fin m → ℝ)
    (H_Q : Matrix (Fin n) (Fin n) ℝ) (J_bar : Matrix (Fin m) (Fin n) ℝ)
    (hQ_tilde : DifferentiableAt ℝ Q θTilde)
    (hg_tilde : ∀ i, DifferentiableAt ℝ (g i) θTilde)
    (hkkt : Optimization.NonlinearProgram.IsKKTPoint
      (⟨Q, g, Empty.elim⟩ : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) Empty)
      θHat μHat Empty.elim)
    (hstat : ∇ (softPenaltyObj Q g ρ) θTilde = 0)
    (hmv_Q : (∇ Q θTilde).ofLp - (∇ Q θHat).ofLp = H_Q *ᵥ (θTilde.ofLp - θHat.ofLp))
    (hmv_g : (fun i ↦ g i θTilde - g i θHat) = J_bar *ᵥ (θTilde.ofLp - θHat.ofLp))
    (hunit : IsUnit (H_Q + (2 * ρ) •
      ((Matrix.of fun i j ↦ ∇ (g i) θTilde j)ᵀ * J_bar)))
    {C_inv C_J : ℝ} (hC_inv : 0 ≤ C_inv)
    (hM_bound : ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 ((H_Q + (2 * ρ) •
        ((Matrix.of fun i j ↦ ∇ (g i) θTilde j)ᵀ * J_bar))⁻¹ *ᵥ v)‖ ≤
          C_inv * ‖WithLp.toLp 2 v‖)
    (hJ_bound : ‖WithLp.toLp 2 ((Matrix.of fun i j ↦ ∇ (g i) θHat j)ᵀ *ᵥ μHat)‖ ≤
      C_J * ‖μHat‖) :
    ‖θTilde - θHat‖ ≤ C_inv * C_J * ‖μHat‖ := by
  have hgap := softConstraint_solution_gap_eq Q g ρ θHat θTilde μHat H_Q J_bar
    hQ_tilde hg_tilde hkkt hstat hmv_Q hmv_g hunit
  have hnorm_eq : ‖θTilde - θHat‖ =
      ‖WithLp.toLp 2 ((H_Q + (2 * ρ) •
        ((Matrix.of fun i j ↦ ∇ (g i) θTilde j)ᵀ * J_bar))⁻¹ *ᵥ
        ((Matrix.of fun i j ↦ ∇ (g i) θHat j)ᵀ *ᵥ μHat))‖ := by
    have hdiff : θTilde - θHat = WithLp.toLp 2 (θTilde.ofLp - θHat.ofLp) := by
      ext j; rfl
    rw [hdiff, hgap]
    have hneg : WithLp.toLp 2 (-((H_Q + (2 * ρ) •
        ((Matrix.of fun i j ↦ ∇ (g i) θTilde j)ᵀ * J_bar))⁻¹ *ᵥ
        ((Matrix.of fun i j ↦ ∇ (g i) θHat j)ᵀ *ᵥ μHat))) =
      -WithLp.toLp 2 ((H_Q + (2 * ρ) •
        ((Matrix.of fun i j ↦ ∇ (g i) θTilde j)ᵀ * J_bar))⁻¹ *ᵥ
        ((Matrix.of fun i j ↦ ∇ (g i) θHat j)ᵀ *ᵥ μHat)) := by
      ext j; rfl
    rw [hneg, norm_neg]
  rw [hnorm_eq]
  calc ‖WithLp.toLp 2 ((H_Q + (2 * ρ) •
        ((Matrix.of fun i j ↦ ∇ (g i) θTilde j)ᵀ * J_bar))⁻¹ *ᵥ
        ((Matrix.of fun i j ↦ ∇ (g i) θHat j)ᵀ *ᵥ μHat))‖
      ≤ C_inv * ‖WithLp.toLp 2 ((Matrix.of fun i j ↦ ∇ (g i) θHat j)ᵀ *ᵥ μHat)‖ :=
        hM_bound _
    _ ≤ C_inv * (C_J * ‖μHat‖) := mul_le_mul_of_nonneg_left hJ_bound hC_inv
    _ = C_inv * C_J * ‖μHat‖ := by ring

/-- Asymptotic transfer of multiplier rate to soft-constraint solution gap (Section 3.3):
if $\widehat\mu_N = O_p(N^{-1/2})$ and
$\|\widetilde\theta_N - \widehat\theta_N\| \le C \|\widehat\mu_N\|$ eventually,
then $\widetilde\theta_N - \widehat\theta_N = O_p(N^{-1/2})$. -/
theorem isBigOInProbability_softConstraint_gap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θHat θTilde : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {μHat : ℕ → Ω → (Fin m → ℝ)}
    (hmu : IsBigOInProbability μHat (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P)
    {C : ℝ} (hC : 0 < C)
    (hgap_le : ∀ᶠ N in atTop, ∀ ω, ‖θTilde N ω - θHat N ω‖ ≤ C * ‖μHat N ω‖) :
    IsBigOInProbability (fun N ω ↦ θTilde N ω - θHat N ω)
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P :=
  hmu.of_norm_le_mul hC hgap_le

end SoftConstraint

end Papers.arxiv_2606_07984
