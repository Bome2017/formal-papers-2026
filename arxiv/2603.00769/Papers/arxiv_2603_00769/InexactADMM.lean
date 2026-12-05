module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiming Song, Jinda Yang, Yuran Yang,
   Jianhua Yuan, "An Inexact Alternating Direction Method of Multipliers for Constrained
   Parabolic Optimal Distributed Control Problems", arXiv:2603.00769,
   https://arxiv.org/abs/2603.00769. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00769.ExactADMM

/-!
# Inexact ADMM Criterion, Boundedness, Strong Convergence, and Linear Rate

This module formalizes Sections 2, 3.1, and 3.3 of Song, Yang, Yang, and Yuan (`arXiv:2603.00769`),
defining the executable inexactness residual $\sigma_k(u)$, the inexact solution set $\Theta_k$,
the inexact ADMM framework, the auxiliary exact step $\tilde{\omega}^{k+1}$, Proposition 1
(inexact-to-exact proximity $\|u^{k+1} - \tilde{u}^{k+1}\| \le \theta_k$), Lemma 3 (inexact
strong-convexity descent), Lemma 4 (uniform $M_k$-norm boundedness), Theorem 2 (global strong
convergence $\omega^{k+1} \to \omega^*$), and Theorem 3 (nonergodic $R$-linear convergence rate
when $\theta_k = q_2^k$).

## Main declarations

- **Inexact ADMM framework and auxiliary exact step**:
  `Papers.«arxiv-2603.00769».inexactResidual`,
  `Papers.«arxiv-2603.00769».inexactSolutionSet`,
  `Papers.«arxiv-2603.00769».IsInexactAdmmStep`,
  `Papers.«arxiv-2603.00769».IsInexactAdmmTraj`,
  `Papers.«arxiv-2603.00769».memSubdiffNonsmoothReg_neg_of_isInexactAdmmStep`,
  `Papers.«arxiv-2603.00769».existsUnique_auxExactStep`,
  `Papers.«arxiv-2603.00769».nonempty_inexactSolutionSet`.
- **Inexact proximity and descent estimates (Proposition 1 and Lemma 3)**:
  `Papers.«arxiv-2603.00769».inexact_u_sub_aux_norm_le`,
  `Papers.«arxiv-2603.00769».inexact_admm_kkt_inner_le`,
  `Papers.«arxiv-2603.00769».inexact_admm_descent_strong_convex`,
  `Papers.«arxiv-2603.00769».inexact_admm_descent_strong_convex_succ`.
- **Uniform $M_k$-norm boundedness (Lemma 4)**:
  `Papers.«arxiv-2603.00769».inexactPerturbConst`,
  `Papers.«arxiv-2603.00769».inexact_v_sub_aux_weightedNormM_le`,
  `Papers.«arxiv-2603.00769».inexact_v_weightedNormM_le_sum`,
  `Papers.«arxiv-2603.00769».inexact_solution_bounded`.
- **Global strong convergence and linear rate (Theorems 2 and 3)**:
  `Papers.«arxiv-2603.00769».inexact_admm_strong_convergence`,
  `Papers.«arxiv-2603.00769».inexact_admm_linear_convergence`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2603.00769`):
- Section 2, eqs. `\label{eq:criterion function}`–`\label{eq:inexact ADMM-lambda}`, Section 3.1,
  `\label{eq: OptCondition of auxiliary ADMM-u}`–
  `\label{eq: OptCondition of auxiliary ADMM-lambda}`:
  `inexactResidual`, `inexactSolutionSet`, `IsInexactAdmmStep`, `IsInexactAdmmTraj`,
  `existsUnique_auxExactStep`, `nonempty_inexactSolutionSet`.
- Section 3.1, Proposition `\label{lem:inexact criterion}`:
  `inexact_u_sub_aux_norm_le`.
- Section 3.3, Lemma `\label{eq: desent of KKT strong con inexact}`:
  `inexact_admm_kkt_inner_le`, `inexact_admm_descent_strong_convex`,
  `inexact_admm_descent_strong_convex_succ`.
- Section 3.3, Lemma `\label{lem:inexact solution bounded}`:
  `inexactPerturbConst`, `inexact_v_sub_aux_weightedNormM_le`,
  `inexact_v_weightedNormM_le_sum`, `inexact_solution_bounded`.
- Section 3.3, Theorem `\label{thm: inexact convergence}`:
  `inexact_admm_strong_convergence`.
- Section 3.3, Theorem (nonergodic linear convergence rate):
  `inexact_admm_linear_convergence`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2603_00769

/-! ### 1. Inexact residual $\sigma_k$, solution set $\Theta_k$, and Proposition 1 -/

section InexactFramework

variable {α : Type*} [MeasurableSpace α] {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Executable inexactness residual
$\sigma_k(u) = DJ(u) - (\lambda^k - \beta_k(u - z^k)) =
(1 + \beta_k) u + \gamma_d \bar{S}^*(y_0 + \bar{S} u - y_d) - (\beta_k z^k + \lambda^k)$. -/
noncomputable def inexactResidual {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d β_k : ℝ) (zPrev lamPrev u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  smoothObjectiveGrad SBar y₀ y_d γ_d u - (lamPrev - β_k • (u - zPrev))

lemma inexactResidual_def {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d β_k : ℝ) (zPrev lamPrev u : Lp ℝ 2 μ) :
    inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u =
      smoothObjectiveGrad SBar y₀ y_d γ_d u - (lamPrev - β_k • (u - zPrev)) := rfl

@[simp, grind =]
lemma inexactResidual_apply {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d β_k : ℝ) (zPrev lamPrev u : Lp ℝ 2 μ) :
    inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u =
      smoothObjectiveGrad SBar y₀ y_d γ_d u - (lamPrev - β_k • (u - zPrev)) := rfl

/-- Explicit expansion matching eq. `\label{eq:criterion function}`:
$\sigma_k(u) = (1 + \beta_k) u + \gamma_d \bar{S}^*(y_0 + \bar{S} u - y_d) -
(\beta_k z^k + \lambda^k)$. -/
theorem inexactResidual_eq_explicit {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d β_k : ℝ) (zPrev lamPrev u : Lp ℝ 2 μ) :
    inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u =
      (1 + β_k) • u + γ_d • SBar.adjoint (y₀ + SBar u - y_d) -
        (β_k • zPrev + lamPrev) := by
  rw [inexactResidual_apply, smoothObjectiveGrad_apply, add_smul, one_smul, smul_sub]
  abel

/-- Difference formula for `inexactResidual`:
$\sigma_k(u_1) - \sigma_k(u_2) = (DJ(u_1) - DJ(u_2)) + \beta_k(u_1 - u_2)$. -/
theorem inexactResidual_sub_eq {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d β_k : ℝ) (zPrev lamPrev u₁ u₂ : Lp ℝ 2 μ) :
    inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u₁ -
        inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u₂ =
      (smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂) +
        β_k • (u₁ - u₂) := by
  simp only [inexactResidual_apply, smul_sub]
  abel

/-- Strong monotonicity of $\sigma_k$ with modulus $1 + \beta_k$ when $0 \le \gamma_d$. -/
theorem inner_inexactResidual_sub_ge {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    {γ_d : ℝ} (hγd : 0 ≤ γ_d) (β_k : ℝ) (zPrev lamPrev u₁ u₂ : Lp ℝ 2 μ) :
    (1 + β_k) * ‖u₁ - u₂‖ ^ 2 ≤
      ⟪inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u₁ -
          inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u₂,
        u₁ - u₂⟫_ℝ := by
  rw [inexactResidual_sub_eq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hmono := inner_smoothObjectiveGrad_sub_ge SBar y₀ y_d hγd u₁ u₂
  linarith

/-- Inexact $u$-subproblem acceptance set
$\Theta_k = \{u \in U \mid \|\sigma_k(u)\| \le \theta_k\}$. -/
def inexactSolutionSet {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d β_k θ_k : ℝ) (zPrev lamPrev : Lp ℝ 2 μ) : Set (Lp ℝ 2 μ) :=
  {u : Lp ℝ 2 μ | ‖inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u‖ ≤ θ_k}

lemma inexactSolutionSet_def {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d β_k θ_k : ℝ) (zPrev lamPrev : Lp ℝ 2 μ) :
    inexactSolutionSet SBar y₀ y_d γ_d β_k θ_k zPrev lamPrev =
      {u : Lp ℝ 2 μ | ‖inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u‖ ≤ θ_k} := rfl

@[simp, grind =]
lemma mem_inexactSolutionSet_iff {μ : Measure α} {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y}
    {γ_d β_k θ_k : ℝ} {zPrev lamPrev u : Lp ℝ 2 μ} :
    u ∈ inexactSolutionSet SBar y₀ y_d γ_d β_k θ_k zPrev lamPrev ↔
      ‖inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u‖ ≤ θ_k := Iff.rfl

/-- Single step of the inexact ADMM framework `\label{eq:inexact ADMM-u}`–
`\label{eq:inexact ADMM-lambda}`:
1. $u^{k+1} \in \Theta_k$, i.e. $\|\sigma_k(u^{k+1})\| \le \theta_k$,
2. $z^{k+1} = P_{\mathcal{C}}(S_{\gamma_s / \beta_k}(u^{k+1} - \beta_k^{-1}\lambda^k))$,
3. $\lambda^{k+1} = \lambda^k - \beta_k(u^{k+1} - z^{k+1})$. -/
def IsInexactAdmmStep {μ : Measure α} [IsFiniteMeasure μ] (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    {a b : ℝ} (hab : a ≤ b) (γ_d γ_s β_k θ_k : ℝ)
    (_uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ) : Prop :=
  uNext ∈ inexactSolutionSet SBar y₀ y_d γ_d β_k θ_k zPrev lamPrev ∧
    zNext = lpBoxSoft μ hab (γ_s / β_k) (uNext - β_k⁻¹ • lamPrev) ∧
    lamNext = lamPrev - β_k • (uNext - zNext)

lemma isInexactAdmmStep_def {μ : Measure α} [IsFiniteMeasure μ] (SBar : Lp ℝ 2 μ →L[ℝ] Y)
    (y₀ y_d : Y) {a b : ℝ} (hab : a ≤ b) (γ_d γ_s β_k θ_k : ℝ)
    (uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ) :
    IsInexactAdmmStep SBar y₀ y_d hab γ_d γ_s β_k θ_k uPrev zPrev lamPrev uNext zNext lamNext =
      (uNext ∈ inexactSolutionSet SBar y₀ y_d γ_d β_k θ_k zPrev lamPrev ∧
        zNext = lpBoxSoft μ hab (γ_s / β_k) (uNext - β_k⁻¹ • lamPrev) ∧
        lamNext = lamPrev - β_k • (uNext - zNext)) := rfl

/-- Any inexact ADMM step with $0 \le \gamma_s$ and $0 < \beta_k$ satisfies
$-\lambda^{k+1} \in \partial R(z^{k+1})$. -/
theorem memSubdiffNonsmoothReg_neg_of_isInexactAdmmStep {μ : Measure α} [IsFiniteMeasure μ]
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {a b γ_d γ_s β_k θ_k : ℝ} (hab : a ≤ b)
    (hγs : 0 ≤ γ_s) (hβk : 0 < β_k) {uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ}
    (hstep :
      IsInexactAdmmStep SBar y₀ y_d hab γ_d γ_s β_k θ_k uPrev zPrev lamPrev uNext zNext lamNext) :
    MemSubdiffNonsmoothReg μ γ_s a b zNext (-lamNext) :=
  memSubdiffNonsmoothReg_neg_dualUpdate_of_eq_lpBoxSoft hab hγs hβk hstep.2.1 hstep.2.2

/-- Sequence predicate for an inexact ADMM trajectory $\{\omega^k = (u^k, z^k, \lambda^k)\}$
under penalty schedule $\{\beta_k\}$ and tolerance schedule $\{\theta_k\}$. -/
def IsInexactAdmmTraj {μ : Measure α} [IsFiniteMeasure μ] (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    {a b : ℝ} (hab : a ≤ b) (γ_d γ_s : ℝ) (β θ : ℕ → ℝ)
    (u z lam : ℕ → Lp ℝ 2 μ) : Prop :=
  ∀ k : ℕ, IsInexactAdmmStep SBar y₀ y_d hab γ_d γ_s (β k) (θ k)
    (u k) (z k) (lam k) (u (k + 1)) (z (k + 1)) (lam (k + 1))

lemma isInexactAdmmTraj_def {μ : Measure α} [IsFiniteMeasure μ] (SBar : Lp ℝ 2 μ →L[ℝ] Y)
    (y₀ y_d : Y) {a b : ℝ} (hab : a ≤ b) (γ_d γ_s : ℝ) (β θ : ℕ → ℝ)
    (u z lam : ℕ → Lp ℝ 2 μ) :
    IsInexactAdmmTraj SBar y₀ y_d hab γ_d γ_s β θ u z lam =
      (∀ k : ℕ, IsInexactAdmmStep SBar y₀ y_d hab γ_d γ_s (β k) (θ k)
        (u k) (z k) (lam k) (u (k + 1)) (z (k + 1)) (lam (k + 1))) := rfl

/-- Unique existence of the auxiliary exact ADMM triplet $\tilde{\omega}^{k+1} =
(\tilde{u}^{k+1}, \tilde{z}^{k+1}, \tilde{\lambda}^{k+1})$ associated with an inexact state
`(uPrev, zPrev, lamPrev)`. -/
theorem existsUnique_auxExactStep {μ : Measure α} [IsFiniteMeasure μ]
    (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y) {γ_d γ_s a b β_k : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s) (hβk : 0 < β_k)
    (uPrev zPrev lamPrev : Lp ℝ 2 μ) :
    ∃! p : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ,
      IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev p.1 p.2.1 p.2.2 :=
  existsUnique_exactAdmmStep SBar y₀ y_d hab hγd hγs hβk uPrev zPrev lamPrev

/-- Whenever $0 \le \theta_k$, $a \le b$, $0 \le \gamma_d$, $0 \le \gamma_s$, and $0 < \beta_k$,
the exact auxiliary solution $\tilde{u}^{k+1}$ satisfies $\sigma_k(\tilde{u}^{k+1}) = 0$, so
`inexactSolutionSet` is nonempty. -/
theorem nonempty_inexactSolutionSet {μ : Measure α} [IsFiniteMeasure μ]
    (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y) {γ_d γ_s a b β_k θ_k : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s) (hβk : 0 < β_k) (hθ : 0 ≤ θ_k)
    (uPrev zPrev lamPrev : Lp ℝ 2 μ) :
    (inexactSolutionSet SBar y₀ y_d γ_d β_k θ_k zPrev lamPrev).Nonempty := by
  obtain ⟨⟨uTilde, _, _⟩, haux, _⟩ :=
    existsUnique_auxExactStep SBar y₀ y_d hab hγd hγs hβk uPrev zPrev lamPrev
  refine ⟨uTilde, ?_⟩
  rw [mem_inexactSolutionSet_iff, inexactResidual_apply, haux.1, norm_zero]
  exact hθ

/-- **Proposition 1 (`lem:inexact criterion`)**: for any inexact iterate $u^{k+1} \in \Theta_k$
and corresponding auxiliary exact iterate $\tilde{u}^{k+1}$ with $\sigma_k(\tilde{u}^{k+1}) = 0$,
when $0 \le \gamma_d$ and $0 < \beta_k$ (so $\mu_k = 1 + \beta_k > 1$),
$\|u^{k+1} - \tilde{u}^{k+1}\| \le \theta_k$. -/
theorem inexact_u_sub_aux_norm_le {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    {γ_d γ_s a b β_k θ_k : ℝ} (hγd : 0 ≤ γ_d) (hβk : 0 < β_k) (hθ : 0 ≤ θ_k)
    {uPrev zPrev lamPrev uNext uTilde zTilde lamTilde : Lp ℝ 2 μ}
    (hu_inexact : uNext ∈ inexactSolutionSet SBar y₀ y_d γ_d β_k θ_k zPrev lamPrev)
    (haux :
      IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev uTilde zTilde lamTilde) :
    ‖uNext - uTilde‖ ≤ θ_k := by
  have hsig_aux : inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev uTilde = 0 := by
    rw [inexactResidual_apply]
    exact haux.1
  have hmono := inner_inexactResidual_sub_ge SBar y₀ y_d hγd β_k zPrev lamPrev uNext uTilde
  rw [hsig_aux, sub_zero] at hmono
  have hcs := real_inner_le_norm (inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev uNext)
    (uNext - uTilde)
  have h1 : (1 + β_k) * ‖uNext - uTilde‖ ^ 2 ≤
      ‖inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev uNext‖ *
        ‖uNext - uTilde‖ := hmono.trans hcs
  by_cases h0 : uNext - uTilde = 0
  · rw [h0, norm_zero]; exact hθ
  · have hpos : 0 < ‖uNext - uTilde‖ := norm_pos_iff.mpr h0
    have hle1 : (1 + β_k) * ‖uNext - uTilde‖ ≤
        ‖inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev uNext‖ := by
      have h1' : ((1 + β_k) * ‖uNext - uTilde‖) * ‖uNext - uTilde‖ ≤
          ‖inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev uNext‖ * ‖uNext - uTilde‖ := by
        nlinarith [sq (‖uNext - uTilde‖)]
      exact le_of_mul_le_mul_right h1' hpos
    have hle2 : ‖uNext - uTilde‖ ≤ (1 + β_k) * ‖uNext - uTilde‖ :=
      le_mul_of_one_le_left hpos.le (by linarith)
    exact (hle2.trans hle1).trans hu_inexact

end InexactFramework

/-! ### 2. Inexact KKT and strong-convexity descent estimates (Lemma 3) -/

section InexactDescent

variable {α : Type*} [MeasurableSpace α] {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- KKT inner-product estimate for a single inexact ADMM step from a dual-subgradient pair
$-\lambda^k \in \partial R(z^k)$:
$\langle DJ(u^{k+1}), u^{k+1} - u^* \rangle + \langle -\lambda^{k+1}, z^{k+1} - z^* \rangle -
\langle \lambda^*, u^{k+1} - z^{k+1} \rangle \le
\frac{1}{2}(\|v^k - v^*\|_{M_k}^2 - \|v^{k+1} - v^*\|_{M_k}^2 - \|v^{k+1} - v^k\|_{M_k}^2) +
\langle \sigma_k(u^{k+1}), u^{k+1} - u^* \rangle$. -/
theorem inexact_admm_kkt_inner_le {μ : Measure α} [IsFiniteMeasure μ]
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {γ_d γ_s a b β_k θ_k : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s) (hβk : 0 < β_k)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ}
    (hsubPrev : MemSubdiffNonsmoothReg μ γ_s a b zPrev (-lamPrev))
    (hstep :
      IsInexactAdmmStep SBar y₀ y_d hab γ_d γ_s β_k θ_k uPrev zPrev lamPrev uNext zNext lamNext) :
    ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uNext, uNext - uStar⟫_ℝ +
        ⟪-lamNext, zNext - zStar⟫_ℝ - ⟪lamStar, uNext - zNext⟫_ℝ ≤
      (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) -
        weightedNormSqM β_k (zNext - zPrev, lamNext - lamPrev)) +
        ⟪inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev uNext, uNext - uStar⟫_ℝ := by
  obtain ⟨huzStar, _, _⟩ :=
    (isOptimalSaddlePoint_iff_kkt SBar y₀ y_d hγd γ_s a b uStar zStar lamStar).mp hopt
  have hsub_next : MemSubdiffNonsmoothReg μ γ_s a b zNext (-lamNext) :=
    memSubdiffNonsmoothReg_neg_of_isInexactAdmmStep hab hγs hβk hstep
  have hlam_next : lamNext = lamPrev - β_k • (uNext - zNext) := hstep.2.2
  have hDJ_next : smoothObjectiveGrad SBar y₀ y_d γ_d uNext =
      inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev uNext +
        (lamNext - β_k • (zNext - zPrev)) := by
    rw [inexactResidual_apply, hlam_next, smul_sub, smul_sub, smul_sub]
    abel
  have hu_sub_z : uNext - zNext = β_k⁻¹ • (lamPrev - lamNext) := by
    have h1 : β_k • (uNext - zNext) = lamPrev - lamNext := by rw [hlam_next]; abel
    rw [← h1, inv_smul_smul₀ hβk.ne']
  have hmono_R : ⟪zNext - zPrev, lamNext - lamPrev⟫_ℝ ≤ 0 := by
    have h1 := inner_sub_nonneg_of_memSubdiffNonsmoothReg hsub_next hsubPrev
    have h2 : -lamNext - -lamPrev = -(lamNext - lamPrev) := by abel
    rw [h2, inner_neg_left, real_inner_comm] at h1
    linarith
  have hid : ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uNext, uNext - uStar⟫_ℝ +
      ⟪-lamNext, zNext - zStar⟫_ℝ - ⟪lamStar, uNext - zNext⟫_ℝ =
      ⟪inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev uNext, uNext - uStar⟫_ℝ +
        β_k⁻¹ * ⟪lamPrev - lamNext, lamNext - lamStar⟫_ℝ +
        ⟪zNext - zPrev, lamNext - lamPrev⟫_ℝ +
        β_k * ⟪zPrev - zNext, zNext - zStar⟫_ℝ := by
    have hsplit_u : uNext - uStar = (uNext - zNext) + (zNext - zStar) := by
      rw [huzStar]; abel
    rw [hDJ_next, inner_add_left]
    conv_lhs =>
      arg 1; arg 1; arg 2
      rw [hsplit_u]
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, inner_neg_left]
    have h1 : ⟪lamNext, uNext - zNext⟫_ℝ - ⟪lamStar, uNext - zNext⟫_ℝ =
        ⟪lamNext - lamStar, uNext - zNext⟫_ℝ := by rw [inner_sub_left]
    have h2 : ⟪lamNext - lamStar, uNext - zNext⟫_ℝ =
        β_k⁻¹ * ⟪lamPrev - lamNext, lamNext - lamStar⟫_ℝ := by
      rw [hu_sub_z, real_inner_smul_right, real_inner_comm]
    have h3 : β_k * ⟪zNext - zPrev, uNext - zNext⟫_ℝ =
        -⟪zNext - zPrev, lamNext - lamPrev⟫_ℝ := by
      rw [hu_sub_z, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hβk.ne', one_mul,
        show lamPrev - lamNext = -(lamNext - lamPrev) by abel, inner_neg_right]
    have h4 : β_k * ⟪zNext - zPrev, zNext - zStar⟫_ℝ =
        -(β_k * ⟪zPrev - zNext, zNext - zStar⟫_ℝ) := by
      rw [show zNext - zPrev = -(zPrev - zNext) by abel, inner_neg_left]
      ring
    linarith
  have hpol := weightedNormSqM_polarization β_k (zNext, lamNext) (zPrev, lamPrev) (zStar, lamStar)
  simp only [Prod.sub_def] at hpol
  have hrev : weightedNormSqM β_k (zPrev - zNext, lamPrev - lamNext) =
      weightedNormSqM β_k (zNext - zPrev, lamNext - lamPrev) := by
    simp only [weightedNormSqM_def, norm_sub_rev]
  rw [hrev] at hpol
  linarith

/-- **Lemma 3 (`eq: desent of KKT strong con inexact`)**: along an inexact ADMM step from a
dual-subgradient pair $-\lambda^k \in \partial R(z^k)$,
$J(u^{k+1}) + R(z^{k+1}) - J(u^*) - R(z^*) - \langle \lambda^*, u^{k+1} - z^{k+1} \rangle \le
\frac{1}{2}(\|v^k - v^*\|_{M_k}^2 - \|v^{k+1} - v^*\|_{M_k}^2 - \|v^{k+1} - v^k\|_{M_k}^2 -
\|u^{k+1} - u^*\|^2) + \langle \sigma_k(u^{k+1}), u^{k+1} - u^* \rangle$. -/
theorem inexact_admm_descent_strong_convex {μ : Measure α} [IsFiniteMeasure μ]
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {γ_d γ_s a b β_k θ_k : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s) (hβk : 0 < β_k)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ}
    (hsubPrev : MemSubdiffNonsmoothReg μ γ_s a b zPrev (-lamPrev))
    (hstep :
      IsInexactAdmmStep SBar y₀ y_d hab γ_d γ_s β_k θ_k uPrev zPrev lamPrev uNext zNext lamNext) :
    smoothObjective SBar y₀ y_d γ_d uNext + γ_s * l1NormLp zNext -
        smoothObjective SBar y₀ y_d γ_d uStar - γ_s * l1NormLp zStar -
        ⟪lamStar, uNext - zNext⟫_ℝ ≤
      (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) -
        weightedNormSqM β_k (zNext - zPrev, lamNext - lamPrev) -
        ‖uNext - uStar‖ ^ 2) +
        ⟪inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev uNext, uNext - uStar⟫_ℝ := by
  have hsc := smoothObjective_sub_ge_strongConvex SBar y₀ y_d hγd uStar uNext
  rw [show uStar - uNext = -(uNext - uStar) by abel, inner_neg_right, norm_neg] at hsc
  have hsub_next := memSubdiffNonsmoothReg_neg_of_isInexactAdmmStep hab hγs hβk hstep
  have hR := hsub_next.2 zStar hopt.2.1
  rw [show zStar - zNext = -(zNext - zStar) by abel, inner_neg_right] at hR
  have hkkt := inexact_admm_kkt_inner_le hab hγd hγs hβk hopt hsubPrev hstep
  linarith

/-- **Lemma 3 along an inexact ADMM trajectory (`k + 1` step)**: for all $k \ge 0$, the
preceding $z$-subproblem at step $k$ guarantees $-\lambda^{k+1} \in \partial R(z^{k+1})$, so
`inexact_admm_descent_strong_convex` holds unconditionally at step $k + 1$. -/
theorem inexact_admm_descent_strong_convex_succ {μ : Measure α} [IsFiniteMeasure μ]
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {γ_d γ_s a b : ℝ} (hab : a ≤ b)
    (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s) {β θ : ℕ → ℝ} (hβ : ∀ k, 0 < β k)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {u z lam : ℕ → Lp ℝ 2 μ}
    (htraj : IsInexactAdmmTraj SBar y₀ y_d hab γ_d γ_s β θ u z lam) (k : ℕ) :
    smoothObjective SBar y₀ y_d γ_d (u (k + 2)) + γ_s * l1NormLp (z (k + 2)) -
        smoothObjective SBar y₀ y_d γ_d uStar - γ_s * l1NormLp zStar -
        ⟪lamStar, u (k + 2) - z (k + 2)⟫_ℝ ≤
      (1 / 2) *
        (weightedNormSqM (β (k + 1)) (z (k + 1) - zStar, lam (k + 1) - lamStar) -
          weightedNormSqM (β (k + 1)) (z (k + 2) - zStar, lam (k + 2) - lamStar) -
          weightedNormSqM (β (k + 1))
            (z (k + 2) - z (k + 1), lam (k + 2) - lam (k + 1)) -
          ‖u (k + 2) - uStar‖ ^ 2) +
        ⟪inexactResidual SBar y₀ y_d γ_d (β (k + 1)) (z (k + 1)) (lam (k + 1)) (u (k + 2)),
          u (k + 2) - uStar⟫_ℝ :=
  inexact_admm_descent_strong_convex hab hγd hγs (hβ (k + 1)) hopt
    (memSubdiffNonsmoothReg_neg_of_isInexactAdmmStep hab hγs (hβ k) (htraj k)) (htraj (k + 1))

end InexactDescent

/-! ### 3. Uniform boundedness (Lemma 4) -/

section Boundedness

variable {α : Type*} [MeasurableSpace α] {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Constant $C_\beta = \sqrt{\overline{\beta} + 4 \overline{\beta}^2 \underline{\beta}^{-1}}$
relating the inexactness tolerance $\theta_k$ to $\|v^{k+1} - \tilde{v}^{k+1}\|_{M_{k+1}}$. -/
noncomputable def inexactPerturbConst (β_low β_high : ℝ) : ℝ :=
  Real.sqrt (β_high + 4 * β_high ^ 2 * β_low⁻¹)

lemma inexactPerturbConst_def (β_low β_high : ℝ) :
    inexactPerturbConst β_low β_high =
      Real.sqrt (β_high + 4 * β_high ^ 2 * β_low⁻¹) := rfl

lemma inexactPerturbConst_nonneg (β_low β_high : ℝ) :
    0 ≤ inexactPerturbConst β_low β_high := Real.sqrt_nonneg _

/-- Auxiliary perturbation bound in Lemma 4 (`lem:inexact solution bounded`):
$\|v^{k+1} - \tilde{v}^{k+1}\|_{M_{k+1}} \le C_\beta \theta_k$. -/
theorem inexact_v_sub_aux_weightedNormM_le {μ : Measure α} [IsFiniteMeasure μ]
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {γ_d γ_s a b β_low β_high β_k β_next θ_k : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s) (hlow_pos : 0 < β_low)
    (hlow_k : β_low ≤ β_k) (hhigh_k : β_k ≤ β_high)
    (hlow_n : β_low ≤ β_next) (hhigh_n : β_next ≤ β_high) (hθ : 0 ≤ θ_k)
    {uPrev zPrev lamPrev uNext zNext lamNext uTilde zTilde lamTilde : Lp ℝ 2 μ}
    (hinexact :
      IsInexactAdmmStep SBar y₀ y_d hab γ_d γ_s β_k θ_k uPrev zPrev lamPrev uNext zNext lamNext)
    (haux :
      IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev uTilde zTilde lamTilde) :
    weightedNormM β_next (zNext - zTilde, lamNext - lamTilde) ≤
      inexactPerturbConst β_low β_high * θ_k := by
  have hβk : 0 < β_k := lt_of_lt_of_le hlow_pos hlow_k
  have hβn : 0 < β_next := lt_of_lt_of_le hlow_pos hlow_n
  have hhigh_pos : 0 < β_high := lt_of_lt_of_le hβk hhigh_k
  have hu_diff : ‖uNext - uTilde‖ ≤ θ_k :=
    inexact_u_sub_aux_norm_le SBar y₀ y_d hγd hβk hθ hinexact.1 haux
  have hz_diff : ‖zNext - zTilde‖ ≤ ‖uNext - uTilde‖ := by
    have hzT : zTilde = lpBoxSoft μ hab (γ_s / β_k) (uTilde - β_k⁻¹ • lamPrev) :=
      (isExactAdmmStep_iff_lpBoxSoft SBar y₀ y_d hab hγs hβk _ _ _ _ _ _).mp haux |>.2.1
    rw [hinexact.2.1, hzT]
    have h1 := norm_lpBoxSoft_sub_le μ hab (div_nonneg hγs hβk.le)
      (uNext - β_k⁻¹ • lamPrev) (uTilde - β_k⁻¹ • lamPrev)
    rwa [show (uNext - β_k⁻¹ • lamPrev) - (uTilde - β_k⁻¹ • lamPrev) = uNext - uTilde by abel] at h1
  have hlam_eq : lamNext - lamTilde = β_k • (uTilde - uNext) + β_k • (zNext - zTilde) := by
    rw [hinexact.2.2, haux.2.2, smul_sub, smul_sub, smul_sub, smul_sub]
    abel
  have hlam_sq : ‖lamNext - lamTilde‖ ^ 2 ≤
      2 * β_k ^ 2 * ‖uNext - uTilde‖ ^ 2 + 2 * β_k ^ 2 * ‖zNext - zTilde‖ ^ 2 := by
    rw [hlam_eq]
    have hnorm : ‖β_k • (uTilde - uNext) + β_k • (zNext - zTilde)‖ ≤
        β_k * ‖uNext - uTilde‖ + β_k * ‖zNext - zTilde‖ := by
      calc
        ‖β_k • (uTilde - uNext) + β_k • (zNext - zTilde)‖
            ≤ ‖β_k • (uTilde - uNext)‖ + ‖β_k • (zNext - zTilde)‖ := norm_add_le _ _
        _ = β_k * ‖uNext - uTilde‖ + β_k * ‖zNext - zTilde‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβk.le, norm_sub_rev uTilde uNext]
    have hsq1 : ‖β_k • (uTilde - uNext) + β_k • (zNext - zTilde)‖ ^ 2 ≤
        (β_k * ‖uNext - uTilde‖ + β_k * ‖zNext - zTilde‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsq2 : (β_k * ‖uNext - uTilde‖ + β_k * ‖zNext - zTilde‖) ^ 2 ≤
        2 * β_k ^ 2 * ‖uNext - uTilde‖ ^ 2 + 2 * β_k ^ 2 * ‖zNext - zTilde‖ ^ 2 := by
      nlinarith [sq_nonneg (β_k * ‖uNext - uTilde‖ - β_k * ‖zNext - zTilde‖)]
    exact hsq1.trans hsq2
  have hz_sq : ‖zNext - zTilde‖ ^ 2 ≤ ‖uNext - uTilde‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz_diff 2
  have hsq_bound : weightedNormSqM β_next (zNext - zTilde, lamNext - lamTilde) ≤
      (β_high + 4 * β_high ^ 2 * β_low⁻¹) * θ_k ^ 2 := by
    rw [weightedNormSqM_def]
    have h1 : β_next * ‖zNext - zTilde‖ ^ 2 ≤ β_high * ‖uNext - uTilde‖ ^ 2 :=
      mul_le_mul hhigh_n hz_sq (sq_nonneg _) hhigh_pos.le
    have h2 : β_next⁻¹ * ‖lamNext - lamTilde‖ ^ 2 ≤
        4 * β_k ^ 2 * β_next⁻¹ * ‖uNext - uTilde‖ ^ 2 := by
      have hlam_sq' : ‖lamNext - lamTilde‖ ^ 2 ≤ 4 * β_k ^ 2 * ‖uNext - uTilde‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hz_sq (by positivity : 0 ≤ 2 * β_k ^ 2)
        linarith
      calc
        β_next⁻¹ * ‖lamNext - lamTilde‖ ^ 2
            ≤ β_next⁻¹ * (4 * β_k ^ 2 * ‖uNext - uTilde‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hlam_sq' (inv_nonneg.mpr hβn.le)
        _ = 4 * β_k ^ 2 * β_next⁻¹ * ‖uNext - uTilde‖ ^ 2 := by ring
    have hcoeff : 4 * β_k ^ 2 * β_next⁻¹ ≤ 4 * β_high ^ 2 * β_low⁻¹ := by
      have hbk : β_k ^ 2 ≤ β_high ^ 2 := pow_le_pow_left₀ hβk.le hhigh_k 2
      have hbn : β_next⁻¹ ≤ β_low⁻¹ := inv_anti₀ hlow_pos hlow_n
      exact mul_le_mul (mul_le_mul_of_nonneg_left hbk (by norm_num)) hbn
        (inv_nonneg.mpr hβn.le) (by positivity)
    have hsum1 : weightedNormSqM β_next (zNext - zTilde, lamNext - lamTilde) ≤
        (β_high + 4 * β_high ^ 2 * β_low⁻¹) * ‖uNext - uTilde‖ ^ 2 := by
      rw [weightedNormSqM_def]
      have h3 : 4 * β_k ^ 2 * β_next⁻¹ * ‖uNext - uTilde‖ ^ 2 ≤
          4 * β_high ^ 2 * β_low⁻¹ * ‖uNext - uTilde‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      linarith
    have hu_sq : ‖uNext - uTilde‖ ^ 2 ≤ θ_k ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu_diff 2
    exact hsum1.trans (mul_le_mul_of_nonneg_left hu_sq (by positivity))
  have hrhs_nonneg : 0 ≤ inexactPerturbConst β_low β_high * θ_k :=
    mul_nonneg (inexactPerturbConst_nonneg β_low β_high) hθ
  rw [← sq_le_sq₀ (weightedNormM_nonneg β_next _) hrhs_nonneg, weightedNormM_sq hβn, mul_pow,
    inexactPerturbConst_def, Real.sq_sqrt (by positivity)]
  exact hsq_bound

/-- Finite-horizon recursive expansion in Lemma 4 (`lem:inexact solution bounded`):
for all $k \ge 0$,
$\|v^{k+1} - v^*\|_{M_{k+1}} \le P_\infty q_1^{k+1} \|v^0 - v^*\|_{M_0} +
C_\beta P_\infty \sum_{i=0}^k q_1^{k-i} \theta_i$,
where $P_\infty = \prod_{j=0}^\infty (1 + \eta_j)$ and $q_1 \in (0, 1)$ is
`exactContractionFactor`. -/
theorem inexact_v_weightedNormM_le_sum {μ : Measure α} [IsFiniteMeasure μ]
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {γ_d γ_s a b : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s)
    {β η θ : ℕ → ℝ} (hpen : IsPenaltySchedule β η) (hθ : ∀ k, 0 ≤ θ k)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {u z lam : ℕ → Lp ℝ 2 μ}
    (hsub0 : MemSubdiffNonsmoothReg μ γ_s a b (z 0) (-lam 0))
    (htraj : IsInexactAdmmTraj SBar y₀ y_d hab γ_d γ_s β θ u z lam) (k : ℕ) :
    weightedNormM (β (k + 1)) (z (k + 1) - zStar, lam (k + 1) - lamStar) ≤
      penaltyInfProd η *
          exactContractionFactor (smoothLipConst SBar γ_d) (betaLower β η) (betaUpper β η) ^
            (k + 1) *
          weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) +
        inexactPerturbConst (betaLower β η) (betaUpper β η) * penaltyInfProd η *
          ∑ i ∈ range (k + 1),
            exactContractionFactor (smoothLipConst SBar γ_d) (betaLower β η) (betaUpper β η) ^
              (k - i) * θ i := by
  set L := smoothLipConst SBar γ_d
  set q₁ := exactContractionFactor L (betaLower β η) (betaUpper β η)
  set C_β := inexactPerturbConst (betaLower β η) (betaUpper β η)
  have hL_pos : 0 < L := smoothLipConst_pos SBar hγd
  have hlow_pos : 0 < betaLower β η := betaLower_pos hpen
  have hhigh_pos : 0 < betaUpper β η := betaUpper_pos hpen
  have hq₁_pos : 0 < q₁ := exactContractionFactor_pos hL_pos hlow_pos hhigh_pos
  have hP_pos : 0 < penaltyInfProd η := penaltyInfProd_pos hpen.2.1
  have hC_nonneg : 0 ≤ C_β := inexactPerturbConst_nonneg _ _
  have hprod_le : ∀ n : ℕ, ∏ j ∈ range n, (1 + η j) ≤ penaltyInfProd η := by
    intro n
    have hm := (hasProd_penaltyInfProd hpen.2.1 hpen.2.2.1).multipliable
    exact hm.prod_le_tprod_of_nonneg (s := range n)
      (fun j _ ↦ by linarith [hpen.2.1 j]) (fun j _ ↦ by linarith [hpen.2.1 j])
  have hstep : ∀ n : ℕ,
      weightedNormM (β (n + 1)) (z (n + 1) - zStar, lam (n + 1) - lamStar) ≤
        C_β * θ n + (1 + η n) * q₁ * weightedNormM (β n) (z n - zStar, lam n - lamStar) := by
    intro n
    have hsub_n : MemSubdiffNonsmoothReg μ γ_s a b (z n) (-lam n) := by
      cases n with
      | zero => exact hsub0
      | succ m =>
        exact memSubdiffNonsmoothReg_neg_of_isInexactAdmmStep hab hγs
          (beta_pos_of_isPenaltySchedule hpen m) (htraj m)
    have hβn : 0 < β n := beta_pos_of_isPenaltySchedule hpen n
    have hβn1 : 0 < β (n + 1) := beta_pos_of_isPenaltySchedule hpen (n + 1)
    obtain ⟨⟨uTilde, zTilde, lamTilde⟩, haux, _⟩ :=
      existsUnique_auxExactStep SBar y₀ y_d hab hγd hγs hβn (u n) (z n) (lam n)
    have hpert := inexact_v_sub_aux_weightedNormM_le hab hγd hγs hlow_pos
      (betaLower_le hpen n) (le_betaUpper hpen n)
      (betaLower_le hpen (n + 1)) (le_betaUpper hpen (n + 1))
      (hθ n) (htraj n) haux
    have hcontr : weightedNormM (β n) (zTilde - zStar, lamTilde - lamStar) ≤
        q₁ * weightedNormM (β n) (z n - zStar, lam n - lamStar) :=
      exact_admm_step_contraction hγd hlow_pos (betaLower_le hpen n) (le_betaUpper hpen n)
        hopt hsub_n haux
    have hgrowth : weightedNormM (β (n + 1)) (zTilde - zStar, lamTilde - lamStar) ≤
        (1 + η n) * weightedNormM (β n) (zTilde - zStar, lamTilde - lamStar) :=
      weightedNormM_succ_le hpen n (zTilde - zStar, lamTilde - lamStar)
    have htri := weightedNormM_triangle hβn1
      (z (n + 1) - zTilde, lam (n + 1) - lamTilde) (zTilde - zStar, lamTilde - lamStar)
    have hsum_eq : (z (n + 1) - zTilde, lam (n + 1) - lamTilde) +
        (zTilde - zStar, lamTilde - lamStar) =
        (z (n + 1) - zStar, lam (n + 1) - lamStar) := by
      ext <;> simp [sub_add_sub_cancel]
    rw [hsum_eq] at htri
    have hη_nonneg : 0 ≤ 1 + η n := by linarith [hpen.2.1 n]
    have h2 : (1 + η n) * weightedNormM (β n) (zTilde - zStar, lamTilde - lamStar) ≤
        (1 + η n) * q₁ * weightedNormM (β n) (z n - zStar, lam n - lamStar) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcontr hη_nonneg
    linarith
  have hrec : ∀ m : ℕ,
      weightedNormM (β m) (z m - zStar, lam m - lamStar) ≤
        (∏ j ∈ range m, (1 + η j)) * q₁ ^ m * weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) +
          C_β * ∑ i ∈ range m,
            (∏ j ∈ Ico (i + 1) m, (1 + η j)) * q₁ ^ (m - 1 - i) * θ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hη_nonneg : 0 ≤ 1 + η m := by linarith [hpen.2.1 m]
      have hfactor_nonneg : 0 ≤ (1 + η m) * q₁ := mul_nonneg hη_nonneg hq₁_pos.le
      have hmul := mul_le_mul_of_nonneg_left ih hfactor_nonneg
      have hfirst : (1 + η m) * q₁ *
          ((∏ j ∈ range m, (1 + η j)) * q₁ ^ m *
            weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar)) =
          (∏ j ∈ range (m + 1), (1 + η j)) * q₁ ^ (m + 1) *
            weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) := by
        rw [prod_range_succ, pow_succ]
        ring
      have hsecond : (1 + η m) * q₁ * (C_β * ∑ i ∈ range m,
          (∏ j ∈ Ico (i + 1) m, (1 + η j)) * q₁ ^ (m - 1 - i) * θ i) =
          C_β * ∑ i ∈ range m,
            (∏ j ∈ Ico (i + 1) (m + 1), (1 + η j)) * q₁ ^ (m - i) * θ i := by
        rw [show (1 + η m) * q₁ * (C_β * ∑ i ∈ range m,
            (∏ j ∈ Ico (i + 1) m, (1 + η j)) * q₁ ^ (m - 1 - i) * θ i) =
            C_β * ∑ i ∈ range m, ((1 + η m) * q₁) *
              ((∏ j ∈ Ico (i + 1) m, (1 + η j)) * q₁ ^ (m - 1 - i) * θ i) by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hIco : ∏ j ∈ Ico (i + 1) (m + 1), (1 + η j) =
            (1 + η m) * ∏ j ∈ Ico (i + 1) m, (1 + η j) := by
          rw [Finset.prod_Ico_succ_top (by omega : i + 1 ≤ m), mul_comm]
        have hpow : m - i = (m - 1 - i) + 1 := by omega
        rw [hIco, hpow, pow_succ]
        ring
      have hadd_last :
          C_β * θ m + C_β * ∑ i ∈ range m,
              (∏ j ∈ Ico (i + 1) (m + 1), (1 + η j)) * q₁ ^ (m - i) * θ i =
            C_β * ∑ i ∈ range (m + 1),
              (∏ j ∈ Ico (i + 1) (m + 1), (1 + η j)) * q₁ ^ (m - i) * θ i := by
        rw [Finset.sum_range_succ, Ico_self, prod_empty, one_mul, Nat.sub_self, pow_zero, one_mul]
        ring
      have hcomb := (hstep m).trans (add_le_add (le_refl (C_β * θ m)) hmul)
      rw [mul_add, hfirst, hsecond] at hcomb
      simp only [Nat.add_sub_cancel]
      linarith
  have hmain := hrec (k + 1)
  have hP1 : (∏ j ∈ range (k + 1), (1 + η j)) * q₁ ^ (k + 1) *
      weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) ≤
      penaltyInfProd η * q₁ ^ (k + 1) * weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hprod_le (k + 1)) (pow_nonneg hq₁_pos.le _))
      (weightedNormM_nonneg _ _)
  have hP2 : C_β * ∑ i ∈ range (k + 1),
        (∏ j ∈ Ico (i + 1) (k + 1), (1 + η j)) * q₁ ^ (k - i) * θ i ≤
      C_β * penaltyInfProd η * ∑ i ∈ range (k + 1), q₁ ^ (k - i) * θ i := by
    have hsum_le : ∑ i ∈ range (k + 1),
          (∏ j ∈ Ico (i + 1) (k + 1), (1 + η j)) * q₁ ^ (k - i) * θ i ≤
        ∑ i ∈ range (k + 1), penaltyInfProd η * (q₁ ^ (k - i) * θ i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hIco_le : ∏ j ∈ Ico (i + 1) (k + 1), (1 + η j) ≤ penaltyInfProd η := by
        have hsub : ∏ j ∈ Ico (i + 1) (k + 1), (1 + η j) ≤ ∏ j ∈ range (k + 1), (1 + η j) :=
          Finset.prod_le_prod_of_subset_of_one_le₀
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            (fun j _ ↦ by linarith [hpen.2.1 j])
            (fun j _ _ ↦ by linarith [hpen.2.1 j])
        exact hsub.trans (hprod_le (k + 1))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hIco_le (mul_nonneg (pow_nonneg hq₁_pos.le _) (hθ i))
    have hfactor := mul_le_mul_of_nonneg_left hsum_le hC_nonneg
    rwa [← Finset.mul_sum, ← mul_assoc] at hfactor
  simp only [Nat.add_sub_cancel] at hmain
  exact hmain.trans (add_le_add hP1 hP2)

/-- **Lemma 4 (`lem:inexact solution bounded`)**: under Assumptions 1 and 2 and
$-\lambda^0 \in \partial R(z^0)$, there exists $C_v > 0$ independent of $k$ such that
$\|v^{k+1} - v^*\|_{M_{k+1}} \le C_v$ for all $k \ge 0$. -/
theorem inexact_solution_bounded {μ : Measure α} [IsFiniteMeasure μ]
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {γ_d γ_s a b : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s)
    {β η θ : ℕ → ℝ} (hpen : IsPenaltySchedule β η) (hθ : IsSummableTolerance θ)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {u z lam : ℕ → Lp ℝ 2 μ}
    (hsub0 : MemSubdiffNonsmoothReg μ γ_s a b (z 0) (-lam 0))
    (htraj : IsInexactAdmmTraj SBar y₀ y_d hab γ_d γ_s β θ u z lam) :
    ∃ C_v : ℝ, 0 < C_v ∧
      ∀ k : ℕ, weightedNormM (β (k + 1)) (z (k + 1) - zStar, lam (k + 1) - lamStar) ≤ C_v := by
  set L := smoothLipConst SBar γ_d
  set q₁ := exactContractionFactor L (betaLower β η) (betaUpper β η)
  set C_β := inexactPerturbConst (betaLower β η) (betaUpper β η)
  have hL_pos : 0 < L := smoothLipConst_pos SBar hγd
  have hlow_pos : 0 < betaLower β η := betaLower_pos hpen
  have hhigh_pos : 0 < betaUpper β η := betaUpper_pos hpen
  have hq₁_pos : 0 < q₁ := exactContractionFactor_pos hL_pos hlow_pos hhigh_pos
  have hq₁_lt : q₁ < 1 := exactContractionFactor_lt_one hL_pos hlow_pos hhigh_pos
  have hP_pos : 0 < penaltyInfProd η := penaltyInfProd_pos hpen.2.1
  have hC_nonneg : 0 ≤ C_β := inexactPerturbConst_nonneg _ _
  let C_v : ℝ :=
    penaltyInfProd η * weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) +
      C_β * penaltyInfProd η * (∑' i, θ i) + 1
  refine ⟨C_v, by
    have htsum : 0 ≤ ∑' i, θ i := tsum_nonneg hθ.1
    dsimp only [C_v]
    have h0 : 0 ≤ penaltyInfProd η * weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) :=
      mul_nonneg hP_pos.le (weightedNormM_nonneg _ _)
    have h1 : 0 ≤ C_β * penaltyInfProd η * (∑' i, θ i) := by positivity
    linarith, fun k ↦ ?_⟩
  have hbound := inexact_v_weightedNormM_le_sum hab hγd hγs hpen hθ.1 hopt hsub0 htraj k
  have hpow : q₁ ^ (k + 1) ≤ 1 := pow_le_one₀ hq₁_pos.le hq₁_lt.le
  have h1 : penaltyInfProd η * q₁ ^ (k + 1) *
        weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) ≤
      penaltyInfProd η * weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) := by
    have h1' : penaltyInfProd η * q₁ ^ (k + 1) ≤ penaltyInfProd η * 1 :=
      mul_le_mul_of_nonneg_left hpow hP_pos.le
    rw [mul_one] at h1'
    exact mul_le_mul_of_nonneg_right h1' (weightedNormM_nonneg _ _)
  have h2 : ∑ i ∈ range (k + 1), q₁ ^ (k - i) * θ i ≤ ∑' i, θ i := by
    have hq_le : ∑ i ∈ range (k + 1), q₁ ^ (k - i) * θ i ≤ ∑ i ∈ range (k + 1), θ i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := pow_le_one₀ hq₁_pos.le hq₁_lt.le (n := k - i)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right this (hθ.1 i)
    exact hq_le.trans (hθ.2.sum_le_tsum (range (k + 1)) fun i _ ↦ hθ.1 i)
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC_nonneg hP_pos.le)
  dsimp only [C_v]
  linarith

end Boundedness

/-! ### 4. Global strong convergence (Theorem 2) and linear convergence rate (Theorem 3) -/

section ConvergenceTheorems

variable {α : Type*} [MeasurableSpace α] {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Theorem 2 (`thm: inexact convergence`)**: under Assumptions 1 and 2 and
$-\lambda^0 \in \partial R(z^0)$, the inexact ADMM sequence $\omega^{k+1} =
(u^{k+1}, z^{k+1}, \lambda^{k+1})$ converges strongly in $L^2(\mu)$ to the unique optimal
saddle point $\omega^* = (u^*, z^*, \lambda^*)$:
$\lim_{k \to \infty} \|u^{k+1} - u^*\| = 0$, $\lim_{k \to \infty} \|z^{k+1} - z^*\| = 0$, and
$\lim_{k \to \infty} \|\lambda^{k+1} - \lambda^*\| = 0$. -/
theorem inexact_admm_strong_convergence {μ : Measure α} [IsFiniteMeasure μ]
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {γ_d γ_s a b : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s)
    {β η θ : ℕ → ℝ} (hpen : IsPenaltySchedule β η) (hθ : IsSummableTolerance θ)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {u z lam : ℕ → Lp ℝ 2 μ}
    (hsub0 : MemSubdiffNonsmoothReg μ γ_s a b (z 0) (-lam 0))
    (htraj : IsInexactAdmmTraj SBar y₀ y_d hab γ_d γ_s β θ u z lam) :
    Tendsto (fun k ↦ ‖u (k + 1) - uStar‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖z (k + 1) - zStar‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖lam (k + 1) - lamStar‖) atTop (𝓝 0) := by
  obtain ⟨C_v₀, hCv₀_pos, hCv₀⟩ :=
    inexact_solution_bounded hab hγd hγs hpen hθ hopt hsub0 htraj
  set C_v : ℝ := max C_v₀ (weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar))
  have hCv_pos : 0 < C_v := lt_of_lt_of_le hCv₀_pos (le_max_left _ _)
  have hCv : ∀ k : ℕ,
      weightedNormM (β (k + 1)) (z (k + 1) - zStar, lam (k + 1) - lamStar) ≤ C_v :=
    fun k ↦ (hCv₀ k).trans (le_max_left _ _)
  have hCv0 : weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) ≤ C_v := le_max_right _ _
  have hlow_pos : 0 < betaLower β η := betaLower_pos hpen
  have hhigh_pos : 0 < betaUpper β η := betaUpper_pos hpen
  set M_c : ℝ := max (betaUpper β η) (betaLower β η)⁻¹
  have hMc_pos : 0 < M_c := lt_of_lt_of_le hhigh_pos (le_max_left _ _)
  let C_w : ℝ :=
    max C_v (max (M_c * C_v) ((2 * (betaLower β η)⁻¹ + 1) * (Real.sqrt M_c * C_v)))
  have hCw_pos : 0 < C_w := lt_of_lt_of_le hCv_pos (le_max_left _ _)
  have hv_Mk_sq_bound : ∀ k : ℕ,
      weightedNormSqM (β k) (z (k + 1) - zStar, lam (k + 1) - lamStar) ≤ C_w ^ 2 := by
    intro k
    have hcomp := norm_sq_add_le_mul_weightedNormSqM hlow_pos
      (betaLower_le hpen (k + 1)) (le_betaUpper hpen (k + 1))
      (z (k + 1) - zStar, lam (k + 1) - lamStar)
    have hrev := weightedNormSqM_le_mul_norm_sq_add hlow_pos
      (betaLower_le hpen k) (le_betaUpper hpen k)
      (z (k + 1) - zStar, lam (k + 1) - lamStar)
    have hsq_Cv : weightedNormSqM (β (k + 1)) (z (k + 1) - zStar, lam (k + 1) - lamStar) ≤
        C_v ^ 2 := by
      rw [← weightedNormM_sq (beta_pos_of_isPenaltySchedule hpen (k + 1))]
      exact pow_le_pow_left₀ (weightedNormM_nonneg _ _) (hCv k) 2
    have h1 : weightedNormSqM (β k) (z (k + 1) - zStar, lam (k + 1) - lamStar) ≤
        (M_c * C_v) ^ 2 := by
      calc
        weightedNormSqM (β k) (z (k + 1) - zStar, lam (k + 1) - lamStar)
            ≤ M_c * (‖z (k + 1) - zStar‖ ^ 2 + ‖lam (k + 1) - lamStar‖ ^ 2) := hrev
        _ ≤ M_c * (M_c * weightedNormSqM (β (k + 1))
              (z (k + 1) - zStar, lam (k + 1) - lamStar)) :=
            mul_le_mul_of_nonneg_left hcomp hMc_pos.le
        _ ≤ M_c * (M_c * C_v ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_Cv hMc_pos.le) hMc_pos.le
        _ = (M_c * C_v) ^ 2 := by ring
    have hMcCv_le : M_c * C_v ≤ C_w := (le_max_left _ _).trans (le_max_right _ _)
    have hsq : (M_c * C_v) ^ 2 ≤ C_w ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hMc_pos.le hCv_pos.le) hMcCv_le 2
    exact h1.trans hsq
  have hcomp_v_bound : ∀ m : ℕ,
      ‖z m - zStar‖ ^ 2 + ‖lam m - lamStar‖ ^ 2 ≤ (Real.sqrt M_c * C_v) ^ 2 := by
    intro m
    have hcomp := norm_sq_add_le_mul_weightedNormSqM hlow_pos
      (betaLower_le hpen m) (le_betaUpper hpen m) (z m - zStar, lam m - lamStar)
    have hm_Cv : weightedNormM (β m) (z m - zStar, lam m - lamStar) ≤ C_v := by
      cases m with
      | zero => exact hCv0
      | succ k => exact hCv k
    have hsq_m : weightedNormSqM (β m) (z m - zStar, lam m - lamStar) ≤ C_v ^ 2 := by
      rw [← weightedNormM_sq (beta_pos_of_isPenaltySchedule hpen m)]
      exact pow_le_pow_left₀ (weightedNormM_nonneg _ _) hm_Cv 2
    calc
      ‖z m - zStar‖ ^ 2 + ‖lam m - lamStar‖ ^ 2
          ≤ M_c * weightedNormSqM (β m) (z m - zStar, lam m - lamStar) := hcomp
      _ ≤ M_c * C_v ^ 2 := mul_le_mul_of_nonneg_left hsq_m hMc_pos.le
      _ = (Real.sqrt M_c * C_v) ^ 2 := by rw [mul_pow, Real.sq_sqrt hMc_pos.le]
  have hz_bound : ∀ m : ℕ, ‖z m - zStar‖ ≤ Real.sqrt M_c * C_v := fun m ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hCv_pos.le)]
    linarith [hcomp_v_bound m, sq_nonneg ‖lam m - lamStar‖]
  have hlam_bound : ∀ m : ℕ, ‖lam m - lamStar‖ ≤ Real.sqrt M_c * C_v := fun m ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hCv_pos.le)]
    linarith [hcomp_v_bound m, sq_nonneg ‖z m - zStar‖]
  have hu_bound : ∀ k : ℕ, ‖u (k + 1) - uStar‖ ≤ C_w := by
    intro k
    have hβk : 0 < β k := beta_pos_of_isPenaltySchedule hpen k
    have hinv_le : (β k)⁻¹ ≤ (betaLower β η)⁻¹ := inv_anti₀ hlow_pos (betaLower_le hpen k)
    have hlam_eq : u (k + 1) - z (k + 1) = (β k)⁻¹ • (lam k - lam (k + 1)) := by
      have h := (htraj k).2.2
      have h1 : β k • (u (k + 1) - z (k + 1)) = lam k - lam (k + 1) := by rw [h]; abel
      rw [← h1, inv_smul_smul₀ hβk.ne']
    have hu_split : u (k + 1) - uStar = (u (k + 1) - z (k + 1)) + (z (k + 1) - zStar) := by
      rw [hopt.1]; abel
    have htri : ‖u (k + 1) - uStar‖ ≤
        (betaLower β η)⁻¹ * (‖lam (k + 1) - lamStar‖ + ‖lam k - lamStar‖) +
          ‖z (k + 1) - zStar‖ := by
      calc
        ‖u (k + 1) - uStar‖
            ≤ ‖u (k + 1) - z (k + 1)‖ + ‖z (k + 1) - zStar‖ := by
              rw [hu_split]; exact norm_add_le _ _
        _ = (β k)⁻¹ * ‖lam k - lam (k + 1)‖ + ‖z (k + 1) - zStar‖ := by
            rw [hlam_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβk.le)]
        _ ≤ (betaLower β η)⁻¹ * (‖lam k - lamStar‖ + ‖lam (k + 1) - lamStar‖) +
              ‖z (k + 1) - zStar‖ := by
            have hdiff : lam k - lam (k + 1) = (lam k - lamStar) - (lam (k + 1) - lamStar) := by
              abel
            have hnorm_lam : ‖lam k - lam (k + 1)‖ ≤
                ‖lam k - lamStar‖ + ‖lam (k + 1) - lamStar‖ := by
              rw [hdiff]; exact norm_sub_le _ _
            gcongr
        _ = (betaLower β η)⁻¹ * (‖lam (k + 1) - lamStar‖ + ‖lam k - lamStar‖) +
              ‖z (k + 1) - zStar‖ := by ring
    have hsum_lam : ‖lam (k + 1) - lamStar‖ + ‖lam k - lamStar‖ ≤
        2 * (Real.sqrt M_c * C_v) := by
      linarith [hlam_bound (k + 1), hlam_bound k]
    have h1 : (betaLower β η)⁻¹ * (‖lam (k + 1) - lamStar‖ + ‖lam k - lamStar‖) ≤
        (betaLower β η)⁻¹ * (2 * (Real.sqrt M_c * C_v)) :=
      mul_le_mul_of_nonneg_left hsum_lam (inv_nonneg.mpr hlow_pos.le)
    have h2 : ‖z (k + 1) - zStar‖ ≤ Real.sqrt M_c * C_v := hz_bound (k + 1)
    have h3 : (2 * (betaLower β η)⁻¹ + 1) * (Real.sqrt M_c * C_v) ≤ C_w :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hstep_desc : ∀ k : ℕ,
      weightedNormSqM (β (k + 1)) (z (k + 1) - zStar, lam (k + 1) - lamStar) +
          weightedNormSqM (β k) (z (k + 1) - z k, lam (k + 1) - lam k) +
          ‖u (k + 1) - uStar‖ ^ 2 ≤
        weightedNormSqM (β k) (z k - zStar, lam k - lamStar) +
          C_w ^ 2 * η k + 2 * C_w * θ k := by
    intro k
    have hsub_k : MemSubdiffNonsmoothReg μ γ_s a b (z k) (-lam k) := by
      cases k with
      | zero => exact hsub0
      | succ m =>
        exact memSubdiffNonsmoothReg_neg_of_isInexactAdmmStep hab hγs
          (beta_pos_of_isPenaltySchedule hpen m) (htraj m)
    have hβk : 0 < β k := beta_pos_of_isPenaltySchedule hpen k
    have hdesc := inexact_admm_descent_strong_convex hab hγd hγs hβk hopt hsub_k (htraj k)
    have hz_mem : z (k + 1) ∈ admissibleBox μ a b := by
      rw [(htraj k).2.1]
      exact lpBoxSoft_mem_admissibleBox μ hab _ _
    have hvi : 0 ≤ smoothObjective SBar y₀ y_d γ_d (u (k + 1)) + γ_s * l1NormLp (z (k + 1)) -
        smoothObjective SBar y₀ y_d γ_d uStar - γ_s * l1NormLp zStar -
        ⟪lamStar, u (k + 1) - z (k + 1)⟫_ℝ := hopt.2.2 (u (k + 1)) hz_mem
    have hinner_bound :
        ⟪inexactResidual SBar y₀ y_d γ_d (β k) (z k) (lam k) (u (k + 1)), u (k + 1) - uStar⟫_ℝ ≤
          C_w * θ k := by
      calc
        ⟪inexactResidual SBar y₀ y_d γ_d (β k) (z k) (lam k) (u (k + 1)),
            u (k + 1) - uStar⟫_ℝ
            ≤ ‖inexactResidual SBar y₀ y_d γ_d (β k) (z k) (lam k) (u (k + 1))‖ *
                ‖u (k + 1) - uStar‖ := real_inner_le_norm _ _
        _ ≤ θ k * C_w :=
            mul_le_mul (htraj k).1 (hu_bound k) (norm_nonneg _) (hθ.1 k)
        _ = C_w * θ k := by ring
    have hsplit_norm :
        weightedNormSqM (β (k + 1)) (z (k + 1) - zStar, lam (k + 1) - lamStar) -
            weightedNormSqM (β k) (z (k + 1) - zStar, lam (k + 1) - lamStar) ≤
          C_w ^ 2 * η k := by
      have hsucc := weightedNormSqM_succ_sub_le hpen k (z (k + 1) - zStar, lam (k + 1) - lamStar)
      have hmul := mul_le_mul_of_nonneg_left (hv_Mk_sq_bound k) (hpen.2.1 k)
      linarith
    linarith
  have hsum_le : ∀ K : ℕ,
      ∑ k ∈ range K, weightedNormSqM (β k) (z (k + 1) - z k, lam (k + 1) - lam k) +
          ∑ k ∈ range K, ‖u (k + 1) - uStar‖ ^ 2 ≤
        weightedNormSqM (β 0) (z 0 - zStar, lam 0 - lamStar) +
          C_w ^ 2 * ∑' k, η k + 2 * C_w * ∑' k, θ k := by
    intro K
    let Φ : ℕ → ℝ := fun k ↦ weightedNormSqM (β k) (z k - zStar, lam k - lamStar)
    have htel : Φ K + ∑ k ∈ range K, weightedNormSqM (β k) (z (k + 1) - z k, lam (k + 1) - lam k) +
        ∑ k ∈ range K, ‖u (k + 1) - uStar‖ ^ 2 ≤
        Φ 0 + C_w ^ 2 * ∑ k ∈ range K, η k + 2 * C_w * ∑ k ∈ range K, θ k := by
      induction K with
      | zero => simp [Φ]
      | succ K ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ]
        have hs := hstep_desc K
        change Φ (K + 1) + weightedNormSqM (β K) (z (K + 1) - z K, lam (K + 1) - lam K) +
            ‖u (K + 1) - uStar‖ ^ 2 ≤ Φ K + C_w ^ 2 * η K + 2 * C_w * θ K at hs
        linarith
    have hΦ_nonneg : 0 ≤ Φ K :=
      weightedNormSqM_nonneg (beta_pos_of_isPenaltySchedule hpen K) _
    have hη_sum : ∑ k ∈ range K, η k ≤ ∑' k, η k :=
      hpen.2.2.1.sum_le_tsum (range K) fun k _ ↦ hpen.2.1 k
    have hθ_sum : ∑ k ∈ range K, θ k ≤ ∑' k, θ k :=
      hθ.2.sum_le_tsum (range K) fun k _ ↦ hθ.1 k
    have hC1 : C_w ^ 2 * ∑ k ∈ range K, η k ≤ C_w ^ 2 * ∑' k, η k :=
      mul_le_mul_of_nonneg_left hη_sum (sq_nonneg _)
    have hC2 : 2 * C_w * ∑ k ∈ range K, θ k ≤ 2 * C_w * ∑' k, θ k :=
      mul_le_mul_of_nonneg_left hθ_sum (by positivity)
    dsimp only [Φ] at htel ⊢
    linarith
  let B : ℝ := weightedNormSqM (β 0) (z 0 - zStar, lam 0 - lamStar) +
    C_w ^ 2 * ∑' k, η k + 2 * C_w * ∑' k, θ k
  have hsum_u : Summable (fun k ↦ ‖u (k + 1) - uStar‖ ^ 2) := by
    refine summable_of_sum_range_le (c := B) (fun k ↦ sq_nonneg _) fun K ↦ ?_
    have h1 := hsum_le K
    have h2 : 0 ≤ ∑ k ∈ range K, weightedNormSqM (β k) (z (k + 1) - z k, lam (k + 1) - lam k) :=
      Finset.sum_nonneg fun k _ ↦ weightedNormSqM_nonneg (beta_pos_of_isPenaltySchedule hpen k) _
    linarith
  have hsum_v :
      Summable (fun k ↦ weightedNormSqM (β k) (z (k + 1) - z k, lam (k + 1) - lam k)) := by
    refine summable_of_sum_range_le (c := B)
      (fun k ↦ weightedNormSqM_nonneg (beta_pos_of_isPenaltySchedule hpen k) _) fun K ↦ ?_
    have h1 := hsum_le K
    have h2 : 0 ≤ ∑ k ∈ range K, ‖u (k + 1) - uStar‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  have hu_sq_tendsto : Tendsto (fun k ↦ ‖u (k + 1) - uStar‖ ^ 2) atTop (𝓝 0) :=
    hsum_u.tendsto_atTop_zero
  have hu_tendsto : Tendsto (fun k ↦ ‖u (k + 1) - uStar‖) atTop (𝓝 0) := by
    have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp hu_sq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have hv_sq_tendsto :
      Tendsto (fun k ↦ weightedNormSqM (β k) (z (k + 1) - z k, lam (k + 1) - lam k)) atTop (𝓝 0) :=
    hsum_v.tendsto_atTop_zero
  have hv_comp_bound : ∀ k : ℕ,
      ‖z (k + 1) - z k‖ ^ 2 + ‖lam (k + 1) - lam k‖ ^ 2 ≤
        M_c * weightedNormSqM (β k) (z (k + 1) - z k, lam (k + 1) - lam k) := by
    intro k
    dsimp only [M_c]
    exact norm_sq_add_le_mul_weightedNormSqM hlow_pos (betaLower_le hpen k) (le_betaUpper hpen k)
      (z (k + 1) - z k, lam (k + 1) - lam k)
  have hdz_tendsto : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun k ↦ M_c * weightedNormSqM (β k) (z (k + 1) - z k, lam (k + 1) - lam k)) atTop
        (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hv_sq_tendsto
    have hsq : Tendsto (fun k ↦ ‖z (k + 1) - z k‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ sq_nonneg _)
        fun k ↦ by linarith [hv_comp_bound k, sq_nonneg ‖lam (k + 1) - lam k‖]
    have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hdlam_tendsto : Tendsto (fun k ↦ ‖lam (k + 1) - lam k‖) atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun k ↦ M_c * weightedNormSqM (β k) (z (k + 1) - z k, lam (k + 1) - lam k)) atTop
        (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hv_sq_tendsto
    have hsq : Tendsto (fun k ↦ ‖lam (k + 1) - lam k‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [hv_comp_bound k, sq_nonneg ‖z (k + 1) - z k‖])
    have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hz_tendsto : Tendsto (fun k ↦ ‖z (k + 1) - zStar‖) atTop (𝓝 0) := by
    have hle : ∀ k : ℕ, ‖z (k + 1) - zStar‖ ≤
        (betaLower β η)⁻¹ * ‖lam (k + 1) - lam k‖ + ‖u (k + 1) - uStar‖ := by
      intro k
      have hβk : 0 < β k := beta_pos_of_isPenaltySchedule hpen k
      have hinv_le : (β k)⁻¹ ≤ (betaLower β η)⁻¹ := inv_anti₀ hlow_pos (betaLower_le hpen k)
      have hz_sub_u : z (k + 1) - u (k + 1) = (β k)⁻¹ • (lam (k + 1) - lam k) := by
        have h := (htraj k).2.2
        have h1 : β k • (z (k + 1) - u (k + 1)) = lam (k + 1) - lam k := by
          rw [h]
          module
        rw [← h1, inv_smul_smul₀ hβk.ne']
      have hsplit : z (k + 1) - zStar = (z (k + 1) - u (k + 1)) + (u (k + 1) - uStar) := by
        rw [hopt.1]; abel
      calc
        ‖z (k + 1) - zStar‖
            ≤ ‖z (k + 1) - u (k + 1)‖ + ‖u (k + 1) - uStar‖ := by
              rw [hsplit]; exact norm_add_le _ _
        _ = (β k)⁻¹ * ‖lam (k + 1) - lam k‖ + ‖u (k + 1) - uStar‖ := by
            rw [hz_sub_u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβk.le)]
        _ ≤ (betaLower β η)⁻¹ * ‖lam (k + 1) - lam k‖ + ‖u (k + 1) - uStar‖ := by gcongr
    have hrhs : Tendsto (fun k ↦ (betaLower β η)⁻¹ * ‖lam (k + 1) - lam k‖ + ‖u (k + 1) - uStar‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul hdlam_tendsto).add hu_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) hle
  have hlam_tendsto : Tendsto (fun k ↦ ‖lam (k + 1) - lamStar‖) atTop (𝓝 0) := by
    obtain ⟨_, hDJ_star, _⟩ :=
      (isOptimalSaddlePoint_iff_kkt SBar y₀ y_d hγd γ_s a b uStar zStar lamStar).mp hopt
    set L := smoothLipConst SBar γ_d
    have hle : ∀ k : ℕ, ‖lam (k + 1) - lamStar‖ ≤
        L * ‖u (k + 1) - uStar‖ + betaUpper β η * ‖z (k + 1) - z k‖ + θ k := by
      intro k
      have hlam_k := (htraj k).2.2
      have hres : lam (k + 1) - lamStar =
          (smoothObjectiveGrad SBar y₀ y_d γ_d (u (k + 1)) -
            smoothObjectiveGrad SBar y₀ y_d γ_d uStar) +
          β k • (z (k + 1) - z k) -
          inexactResidual SBar y₀ y_d γ_d (β k) (z k) (lam k) (u (k + 1)) := by
        rw [inexactResidual_apply, hDJ_star, hlam_k, smul_sub, smul_sub, smul_sub]
        abel
      have h1 : ‖lam (k + 1) - lamStar‖ ≤
          ‖smoothObjectiveGrad SBar y₀ y_d γ_d (u (k + 1)) -
            smoothObjectiveGrad SBar y₀ y_d γ_d uStar‖ +
          ‖β k • (z (k + 1) - z k)‖ +
          ‖inexactResidual SBar y₀ y_d γ_d (β k) (z k) (lam k) (u (k + 1))‖ := by
        rw [hres]
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hlip := norm_smoothObjectiveGrad_sub_le SBar y₀ y_d hγd (u (k + 1)) uStar
      have hβ_le : β k ≤ betaUpper β η := le_betaUpper hpen k
      have h2 : ‖β k • (z (k + 1) - z k)‖ ≤ betaUpper β η * ‖z (k + 1) - z k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (beta_pos_of_isPenaltySchedule hpen k).le]
        exact mul_le_mul_of_nonneg_right hβ_le (norm_nonneg _)
      have h3 : ‖inexactResidual SBar y₀ y_d γ_d (β k) (z k) (lam k) (u (k + 1))‖ ≤ θ k :=
        (htraj k).1
      linarith
    have hθ_tendsto : Tendsto θ atTop (𝓝 0) := tendsto_zero_of_isSummableTolerance hθ
    have hrhs : Tendsto (fun k ↦ L * ‖u (k + 1) - uStar‖ + betaUpper β η * ‖z (k + 1) - z k‖ + θ k)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds.mul hu_tendsto).add (tendsto_const_nhds.mul hdz_tendsto)).add
          hθ_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) hle
  exact ⟨hu_tendsto, hz_tendsto, hlam_tendsto⟩

/-- **Theorem 3 (nonergodic $R$-linear convergence rate)**: when $\theta_k = q_2^k$ with
$0 < q_2 < 1$ and $q_2 \ne q_1$, under Assumption 1 and $-\lambda^0 \in \partial R(z^0)$, there
exists $C > 0$ such that
$\|v^{k+1} - v^*\|_{M_{k+1}} \le C \max(q_1, q_2)^{k+1}$ for all $k \ge 0$, where
$q_1 = \mathrm{exactContractionFactor}\ L\ \underline{\beta}\ \overline{\beta} \in (0, 1)$. -/
theorem inexact_admm_linear_convergence {μ : Measure α} [IsFiniteMeasure μ]
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {γ_d γ_s a b : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s)
    {β η : ℕ → ℝ} (hpen : IsPenaltySchedule β η)
    {q₂ : ℝ} (hq₂_pos : 0 < q₂) (hq₂_lt : q₂ < 1)
    (hq_ne : q₂ ≠ exactContractionFactor (smoothLipConst SBar γ_d)
      (betaLower β η) (betaUpper β η))
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {u z lam : ℕ → Lp ℝ 2 μ}
    (hsub0 : MemSubdiffNonsmoothReg μ γ_s a b (z 0) (-lam 0))
    (htraj : IsInexactAdmmTraj SBar y₀ y_d hab γ_d γ_s β (fun k ↦ q₂ ^ k) u z lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      weightedNormM (β (k + 1)) (z (k + 1) - zStar, lam (k + 1) - lamStar) ≤
        C * max (exactContractionFactor (smoothLipConst SBar γ_d) (betaLower β η) (betaUpper β η))
          q₂ ^ (k + 1) := by
  set q₁ := exactContractionFactor (smoothLipConst SBar γ_d) (betaLower β η) (betaUpper β η)
  set C_β := inexactPerturbConst (betaLower β η) (betaUpper β η)
  set q := max q₁ q₂
  have hL_pos : 0 < smoothLipConst SBar γ_d := smoothLipConst_pos SBar hγd
  have hq₁_pos : 0 < q₁ :=
    exactContractionFactor_pos hL_pos (betaLower_pos hpen) (betaUpper_pos hpen)
  have hq₁_lt : q₁ < 1 :=
    exactContractionFactor_lt_one hL_pos (betaLower_pos hpen) (betaUpper_pos hpen)
  have hq_pos : 0 < q := lt_of_lt_of_le hq₁_pos (le_max_left _ _)
  have hq_lt : q < 1 := max_lt hq₁_lt hq₂_lt
  have hP_pos : 0 < penaltyInfProd η := penaltyInfProd_pos hpen.2.1
  have hC_nonneg : 0 ≤ C_β := inexactPerturbConst_nonneg _ _
  have h_gap_pos : 0 < |q₁ - q₂| := abs_pos.mpr (sub_ne_zero.mpr hq_ne.symm)
  let C : ℝ :=
    penaltyInfProd η * (weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) + C_β * |q₁ - q₂|⁻¹) + 1
  refine ⟨C, by
    have h1 : 0 ≤ penaltyInfProd η *
        (weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) + C_β * |q₁ - q₂|⁻¹) :=
      mul_nonneg hP_pos.le (add_nonneg (weightedNormM_nonneg _ _) (by positivity))
    dsimp only [C]
    linarith, fun k ↦ ?_⟩
  have hsum := inexact_v_weightedNormM_le_sum hab hγd hγs hpen
    (fun k ↦ pow_nonneg hq₂_pos.le k) hopt hsub0 htraj k
  have hgeom_sum : ∑ i ∈ range (k + 1), q₁ ^ (k - i) * q₂ ^ i ≤ |q₁ - q₂|⁻¹ * q ^ (k + 1) := by
    have hmul_sum : ∀ n : ℕ, (q₁ - q₂) * ∑ i ∈ range (n + 1), q₁ ^ (n - i) * q₂ ^ i =
        q₁ ^ (n + 1) - q₂ ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ]
        have hshift : ∑ i ∈ range (n + 1), q₁ ^ (n + 1 - i) * q₂ ^ i =
            q₁ * ∑ i ∈ range (n + 1), q₁ ^ (n - i) * q₂ ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : n + 1 - i = (n - i) + 1 := by omega
          rw [hpow, pow_succ']
          ring
        rw [Nat.sub_self, pow_zero, one_mul, hshift, mul_add, ← mul_assoc, mul_comm (q₁ - q₂) q₁,
          mul_assoc, ihn]
        ring
    have hmul_sum_k := hmul_sum k
    have habs_eq : |q₁ - q₂| * ∑ i ∈ range (k + 1), q₁ ^ (k - i) * q₂ ^ i =
        |q₁ ^ (k + 1) - q₂ ^ (k + 1)| := by
      have hs_nonneg : 0 ≤ ∑ i ∈ range (k + 1), q₁ ^ (k - i) * q₂ ^ i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hq₁_pos.le _) (pow_nonneg hq₂_pos.le _)
      calc
        |q₁ - q₂| * ∑ i ∈ range (k + 1), q₁ ^ (k - i) * q₂ ^ i
            = |q₁ - q₂| * |∑ i ∈ range (k + 1), q₁ ^ (k - i) * q₂ ^ i| := by
              rw [abs_of_nonneg hs_nonneg]
        _ = |(q₁ - q₂) * ∑ i ∈ range (k + 1), q₁ ^ (k - i) * q₂ ^ i| := (abs_mul _ _).symm
        _ = |q₁ ^ (k + 1) - q₂ ^ (k + 1)| := by rw [hmul_sum_k]
    have habs_le : |q₁ ^ (k + 1) - q₂ ^ (k + 1)| ≤ q ^ (k + 1) := by
      have h1 : 0 ≤ q₁ ^ (k + 1) := pow_nonneg hq₁_pos.le _
      have h2 : 0 ≤ q₂ ^ (k + 1) := pow_nonneg hq₂_pos.le _
      have h3 : q₁ ^ (k + 1) ≤ q ^ (k + 1) :=
        pow_le_pow_left₀ hq₁_pos.le (le_max_left _ _) _
      have h4 : q₂ ^ (k + 1) ≤ q ^ (k + 1) :=
        pow_le_pow_left₀ hq₂_pos.le (le_max_right _ _) _
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [inv_mul_eq_div, le_div_iff₀ h_gap_pos, mul_comm _ |q₁ - q₂|, habs_eq]
    exact habs_le
  have hq₁_pow_le : q₁ ^ (k + 1) ≤ q ^ (k + 1) :=
    pow_le_pow_left₀ hq₁_pos.le (le_max_left _ _) _
  have h1 : penaltyInfProd η * q₁ ^ (k + 1) * weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) ≤
      penaltyInfProd η * weightedNormM (β 0) (z 0 - zStar, lam 0 - lamStar) * q ^ (k + 1) := by
    have := mul_le_mul_of_nonneg_left hq₁_pow_le hP_pos.le
    have := mul_le_mul_of_nonneg_right this
      (weightedNormM_nonneg (β 0) (z 0 - zStar, lam 0 - lamStar))
    linarith
  have h2 : C_β * penaltyInfProd η * ∑ i ∈ range (k + 1), q₁ ^ (k - i) * q₂ ^ i ≤
      penaltyInfProd η * (C_β * |q₁ - q₂|⁻¹) * q ^ (k + 1) := by
    have := mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg hC_nonneg hP_pos.le)
    linarith
  have hq_pow_nonneg : 0 ≤ q ^ (k + 1) := pow_nonneg hq_pos.le _
  dsimp only [C]
  linarith

end ConvergenceTheorems

end Papers.arxiv_2603_00769
