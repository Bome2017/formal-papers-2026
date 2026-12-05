module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, Nejib Brahmia, Tarek
   Fajraoui, Fehmi Mabrouk, "Operator-Norm Transfer and Cohomological Rigidity for Quaternionic
   Quasi-Lie Structures with Application to Sliding Mode $\beta$-Exponential Stability",
   arXiv:2605.28385, https://arxiv.org/abs/2605.28385. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28385.ControlAndStability
public import Papers.arxiv_2605_28385.OperatorTransfer
public import Papers.arxiv_2605_28385.QuasiLieCohomology
public import Papers.arxiv_2605_28385.RealRepAndGOSL
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# $\beta$-Exponential Stability, Domain Scaling, and Source Discrepancies Analysis

This module formalizes Section 5.3, Section 6.2–6.3, Appendix A (`thm:beta_kyb`,
`rem:app_reduced`), and the formal counterexamples and sharp repairs for Source Discrepancies 2–4 of
Athmouni, Brahmia, Fajraoui, and Mabrouk (`arXiv:2605.28385`) under standard Lean axioms:

## Main declarations

- **Appendix A & Section 5.3 ($\beta$-Exponential Stability and Domain Scaling)**:
  - `GammaVal` and `CinftyVal`: ultimate-bound Lyapunov constants $\Gamma(\mu)$ and $C_\infty(\mu)$.
  - `norm_mulVec_le_of_isSymm_bounds`: derives $\|P v\| \le \mu_* \|v\|$ for any real symmetric
    matrix $P = P^{\mathsf{T}} \in \mathbb{R}^{N \times N}$ satisfying $0 \preceq P \preceq \mu_* I$
    via the real spectral theorem.
  - `lyapunov_deriv_le_neg_beta_add_gamma_real` and `beta_kyb_trajectory_bound_real`: Appendix A
    Theorem `thm:beta_kyb` in full $\mathbb{R}^N$ generality for arbitrary real matrices
    $A, P \in \mathbb{R}^{N \times N}$ with $P = P^{\mathsf{T}}$ and $I \preceq P \preceq \mu_* I$.
  - `lyapunov_deriv_le_neg_beta_add_gamma` and `beta_kyb_trajectory_bound`: quaternionic
    specialization (`rem:app_reduced`) via the real embedding $\Phi$.
  - `beta_exponential_stability_dissipative`: Grönwall exponential decay
    $V(t) \le e^{-\beta t} V(0) + \Gamma / \beta$.
  - `kappaExact`, `kappaInf`, `Cinfty_eq_M0_sq_mul_kappaExact`, `invariance_iff_kappaExact_lt`,
    `Cinfty_le_kappaExact_mul_M0_sq`, `tendsto_kappaExact_atZero`, `tendsto_rhoDeltaTight_zero`,
    and `tendsto_Rmax_div_M0`: quadratic $O(M_0^2)$ scaling of $C_\infty(\mu, M_0)$, equivalence of
    $\lambda_{\min}(P^*) M_0^2 > C_\infty / \beta^*$ with the $M_0$-independent threshold
    $\beta^* \lambda_{\min}(P^*) > \kappa_{\mathrm{exact}}(M_0)$, and convergence
    $\kappa_{\mathrm{exact}}(M_0) \to \kappa_\infty$ as $M_0 \to 0$.
  - `muOpt`, `muOpt_mem_Ioo`, and `GammaVal_muOpt_le`: global optimality of the Young parameter
    $\mu_{\mathrm{opt}}$ (`rem:Cinfty_Gamma`).
- **Source Discrepancies 2–4 Counterexamples and Sharp Repairs**:
  - `reducedDisturbance`, `not_forall_backProj_residual_bound`, `norm_reducedDisturbance_le`,
    `norm_reducedDisturbance_RncB_le`, `reduced_beta_stability`, and
    `not_exists_muLMI_lt_rhoEff_testSystem`: counterexamples to omitting $c_B c_G$ in
    `eq:reduced_dyn` and conflating $\mu_{\mathrm{LMI}} = \lambda_{\max}(P^*) \ge 1$ with
    $\mu_Y \in (0, \rho_\delta^{\mathrm{eff}})$, together with the sharp bound
    $\|w_r\| \le c_B^2 c_G c_C c_{B^+} R_{\max}$ and repaired reduced $\beta$-stability theorem.
  - `normal_As_betaStar_neg_witness`, `simplified_lmi_not_sufficient_for_kyb`,
    `symm_add_transpose_le_of_normal_spectralAbscissa`, and `normal_As_closed_form_rigorous`:
    counterexamples to the sign in the normal-$A_s$ $\beta^*(\mu)$ formula and to sufficiency of
    the simplified LMI for the rigorous KYB LMI, together with the corrected closed-form
    normal-$A_s$ solution.
-/

@[expose] public section

open scoped Quaternion Matrix RealInnerProductSpace

namespace Papers.arxiv_2605_28385

/-! ### Section 5.3 & Appendix A: Lyapunov Dissipation, Grönwall Decay, and $C_\infty$ Scaling -/

section BetaStabilityAndScaling

/-- Ultimate-bound Lyapunov constant (`eq:Gamma_def`):
$\Gamma(\mu) := \frac{\mu_*^2 w_{\max}^2}{\rho - \mu} + \frac{\mu_* \ell_g^2}{\mu}$. -/
noncomputable def GammaVal (μStar wmax ℓg ρ μ : ℝ) : ℝ :=
  μStar ^ 2 * wmax ^ 2 / (ρ - μ) + μStar * ℓg ^ 2 / μ

theorem GammaVal_def (μStar wmax ℓg ρ μ : ℝ) :
    GammaVal μStar wmax ℓg ρ μ =
      μStar ^ 2 * wmax ^ 2 / (ρ - μ) + μStar * ℓg ^ 2 / μ :=
  rfl

theorem GammaVal_nonneg {μStar wmax ℓg ρ μ : ℝ}
    (hμStar : 0 ≤ μStar) (hμ : 0 < μ) (hρ : 0 < ρ - μ) :
    0 ≤ GammaVal μStar wmax ℓg ρ μ := by
  rw [GammaVal_def]
  positivity

/-- For any real symmetric matrix $P = P^{\mathsf{T}} \in \mathbb{R}^{N \times N}$ satisfying
$0 \preceq P \preceq \mu_* I$ (in particular $I \preceq P \preceq \mu_* I$), the spectral theorem
yields $\|P v\| \le \mu_* \|v\|$ for all $v \in \mathbb{R}^N$. -/
theorem norm_mulVec_le_of_isSymm_bounds {N : Type*} [Fintype N]
    {P : Matrix N N ℝ} (hP : P.IsSymm) {μStar : ℝ} (hμStar : 0 ≤ μStar)
    (hP_lo : ∀ v : EuclideanSpace ℝ N, 0 ≤ @inner ℝ _ _ v (WithLp.toLp 2 (P *ᵥ v.ofLp)))
    (hP_hi : ∀ v : EuclideanSpace ℝ N,
      @inner ℝ _ _ v (WithLp.toLp 2 (P *ᵥ v.ofLp)) ≤ μStar * ‖v‖ ^ 2)
    (v : EuclideanSpace ℝ N) :
    ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ≤ μStar * ‖v‖ := by
  classical
  have hH : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP.eq
  let b := hH.eigenvectorBasis
  let c : N → ℝ := fun i ↦ @inner ℝ (EuclideanSpace ℝ N) _ (b i) v
  have hP_eig : ∀ i : N, WithLp.toLp 2 (P *ᵥ (b i).ofLp) = (hH.eigenvalues i) • b i := fun i ↦ by
    ext j : 1
    exact congrFun (hH.mulVec_eigenvectorBasis i) j
  have heig_bounds : ∀ i : N, 0 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ μStar := fun i ↦ by
    have hnorm1 : ‖b i‖ = 1 := b.orthonormal.1 i
    have hinner : @inner ℝ (EuclideanSpace ℝ N) _ (b i) (WithLp.toLp 2 (P *ᵥ (b i).ofLp)) =
        hH.eigenvalues i := by
      rw [hP_eig i, inner_smul_right, real_inner_self_eq_norm_sq, hnorm1]
      ring
    have hlo := hP_lo (b i)
    have hhi := hP_hi (b i)
    rw [hinner] at hlo hhi
    rw [hnorm1, one_pow, mul_one] at hhi
    exact ⟨hlo, hhi⟩
  have hPv_coeff : ∀ i : N, @inner ℝ (EuclideanSpace ℝ N) _ (b i) (WithLp.toLp 2 (P *ᵥ v.ofLp)) =
      hH.eigenvalues i * c i := fun i ↦ by
    have hsym : @inner ℝ (EuclideanSpace ℝ N) _ (b i) (WithLp.toLp 2 (P *ᵥ v.ofLp)) =
        @inner ℝ (EuclideanSpace ℝ N) _ (WithLp.toLp 2 (P *ᵥ (b i).ofLp)) v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
    rw [hsym, hP_eig i, inner_smul_left]
    rfl
  have hnorm_v_sq : ‖v‖ ^ 2 = ∑ i : N, (c i) ^ 2 := by
    have h := b.sum_sq_norm_inner_right v
    simpa [c, Real.norm_eq_abs, sq_abs] using h.symm
  have hnorm_Pv_sq : ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 =
      ∑ i : N, (hH.eigenvalues i * c i) ^ 2 := by
    have h := b.sum_sq_norm_inner_right (WithLp.toLp 2 (P *ᵥ v.ofLp))
    simpa [hPv_coeff, Real.norm_eq_abs, mul_pow, sq_abs] using h.symm
  have hsq_le : ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (μStar * ‖v‖) ^ 2 := by
    rw [hnorm_Pv_sq, mul_pow, hnorm_v_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨h0, hle⟩ := heig_bounds i
    have hsq : (hH.eigenvalues i) ^ 2 ≤ μStar ^ 2 := by nlinarith
    calc (hH.eigenvalues i * c i) ^ 2 = (hH.eigenvalues i) ^ 2 * (c i) ^ 2 := by ring
      _ ≤ μStar ^ 2 * (c i) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  exact le_of_sq_le_sq hsq_le (mul_nonneg hμStar (norm_nonneg v))

private theorem real_bilin_symm {N : Type*} [Fintype N] {P : Matrix N N ℝ} (hP : P.IsSymm)
    (x y : EuclideanSpace ℝ N) :
    @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ y.ofLp)) =
      @inner ℝ _ _ y (WithLp.toLp 2 (P *ᵥ x.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq]

private theorem two_real_bilin_A_eq {N : Type*} [Fintype N] {P : Matrix N N ℝ} (hP : P.IsSymm)
    (A : Matrix N N ℝ) (x : EuclideanSpace ℝ N) :
    2 * @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ (A *ᵥ x.ofLp))) =
      @inner ℝ _ _ x (WithLp.toLp 2 ((P * A + Aᵀ * P) *ᵥ x.ofLp)) := by
  have h1 : @inner ℝ _ _ x (WithLp.toLp 2 ((P * A) *ᵥ x.ofLp)) =
      @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ (A *ᵥ x.ofLp))) := by
    rw [Matrix.mulVec_mulVec]
  have h2 : @inner ℝ _ _ x (WithLp.toLp 2 ((Aᵀ * P) *ᵥ x.ofLp)) =
      @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ (A *ᵥ x.ofLp))) := by
    rw [← Matrix.mulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    calc (Aᵀ *ᵥ (P *ᵥ x.ofLp)) ⬝ᵥ x.ofLp
        = (P *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      _ = (A *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp) := dotProduct_comm _ _
      _ = (P *ᵥ (A *ᵥ x.ofLp)) ⬝ᵥ x.ofLp := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  have hadd : WithLp.toLp 2 ((P * A + Aᵀ * P) *ᵥ x.ofLp) =
      WithLp.toLp 2 ((P * A) *ᵥ x.ofLp) + WithLp.toLp 2 ((Aᵀ * P) *ᵥ x.ofLp) := by
    rw [Matrix.add_mulVec]; rfl
  rw [hadd, inner_add_right, h1, h2, two_mul]

/-- General real-space differential Lyapunov dissipation inequality (`thm:beta_kyb`, Steps 1–4):
for any real matrices $A, P \in \mathbb{R}^{N \times N}$ with $P = P^{\mathsf{T}}$,
$0 \preceq P \preceq \mu_* I$, and the rigorous KYB LMI
$A^{\mathsf{T}} P + P A + [\mu_*(2\rho + \mu) + (\rho - \mu)] I \preceq -\beta P$,
every state $x$ and perturbations $g, w \in \mathbb{R}^N$ with $\|g\| \le \rho \|x\| + \ell_g$
and $\|w\| \le w_{\max}$ satisfy
$2 \langle x, P (A x + g + w) \rangle \le -\beta \langle x, P x \rangle + \Gamma(\mu)$. -/
theorem lyapunov_deriv_le_neg_beta_add_gamma_real {N : Type*} [Fintype N] [DecidableEq N]
    {P A : Matrix N N ℝ} (hP : P.IsSymm) {μStar β ρ ℓg wmax μ : ℝ}
    (hμStar : 0 < μStar) (hμ : 0 < μ) (hρ : 0 < ρ - μ)
    (hP_lo : ∀ v : EuclideanSpace ℝ N, 0 ≤ @inner ℝ _ _ v (WithLp.toLp 2 (P *ᵥ v.ofLp)))
    (hP_hi : ∀ v : EuclideanSpace ℝ N,
      @inner ℝ _ _ v (WithLp.toLp 2 (P *ᵥ v.ofLp)) ≤ μStar * ‖v‖ ^ 2)
    (hLMI : ∀ v : EuclideanSpace ℝ N,
      @inner ℝ _ _ v (WithLp.toLp 2 ((Aᵀ * P + P * A +
        (μStar * (2 * ρ + μ) + (ρ - μ)) • (1 : Matrix N N ℝ)) *ᵥ v.ofLp)) ≤
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (P *ᵥ v.ofLp)))
    {x g w : EuclideanSpace ℝ N} (hg : ‖g‖ ≤ ρ * ‖x‖ + ℓg) (hw : ‖w‖ ≤ wmax) :
    2 * @inner ℝ _ _ x
        (WithLp.toLp 2 (P *ᵥ (WithLp.toLp 2 (A *ᵥ x.ofLp) + g + w).ofLp)) ≤
      -β * @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ x.ofLp)) + GammaVal μStar wmax ℓg ρ μ := by
  have hPop : ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ≤ μStar * ‖x‖ :=
    norm_mulVec_le_of_isSymm_bounds hP hμStar.le hP_lo hP_hi x
  have hsplit : 2 * @inner ℝ _ _ x
      (WithLp.toLp 2 (P *ᵥ (WithLp.toLp 2 (A *ᵥ x.ofLp) + g + w).ofLp)) =
      2 * @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ (A *ᵥ x.ofLp))) +
        2 * @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ g.ofLp)) +
        2 * @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ w.ofLp)) := by
    have hmv : WithLp.toLp 2 (P *ᵥ (WithLp.toLp 2 (A *ᵥ x.ofLp) + g + w).ofLp) =
        WithLp.toLp 2 (P *ᵥ (A *ᵥ x.ofLp)) +
          WithLp.toLp 2 (P *ᵥ g.ofLp) + WithLp.toLp 2 (P *ᵥ w.ofLp) := by
      ext i : 1
      change (P *ᵥ (A *ᵥ x.ofLp + g.ofLp + w.ofLp)) i =
        (P *ᵥ (A *ᵥ x.ofLp)) i + (P *ᵥ g.ofLp) i + (P *ᵥ w.ofLp) i
      rw [Matrix.mulVec_add, Matrix.mulVec_add]
      rfl
    rw [hmv, inner_add_right, inner_add_right]
    ring
  have hlin : 2 * @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ (A *ᵥ x.ofLp))) ≤
      -(μStar * (2 * ρ + μ) + (ρ - μ)) * ‖x‖ ^ 2 -
        β * @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ x.ofLp)) := by
    have hlmi := hLMI x
    let c : ℝ := μStar * (2 * ρ + μ) + (ρ - μ)
    have hcomm : Aᵀ * P + P * A = P * A + Aᵀ * P := add_comm _ _
    have hadd : WithLp.toLp 2 ((Aᵀ * P + P * A + c • (1 : Matrix N N ℝ)) *ᵥ x.ofLp) =
        WithLp.toLp 2 ((P * A + Aᵀ * P) *ᵥ x.ofLp) +
          WithLp.toLp 2 ((c • (1 : Matrix N N ℝ)) *ᵥ x.ofLp) := by
      rw [hcomm, Matrix.add_mulVec]; rfl
    have hc_inner : @inner ℝ _ _ x (WithLp.toLp 2 ((c • (1 : Matrix N N ℝ)) *ᵥ x.ofLp)) =
        c * ‖x‖ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul, inner_smul_right,
        real_inner_self_eq_norm_sq]
    rw [hadd, inner_add_right, hc_inner, ← two_real_bilin_A_eq hP A x] at hlmi
    linarith
  have hPx_cs : ∀ y : EuclideanSpace ℝ N,
      @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ y.ofLp)) ≤ μStar * ‖x‖ * ‖y‖ := fun y ↦ by
    rw [real_bilin_symm hP x y]
    exact (real_inner_le_norm y (WithLp.toLp 2 (P *ᵥ x.ofLp))).trans
      ((mul_le_mul_of_nonneg_left hPop (norm_nonneg y)).trans_eq (by ring))
  have hyoung1 : 2 * μStar * ℓg * ‖x‖ ≤ μStar * ℓg ^ 2 / μ + μStar * μ * ‖x‖ ^ 2 := by
    have hsq : 0 ≤ μStar * (ℓg - μ * ‖x‖) ^ 2 := mul_nonneg hμStar.le (sq_nonneg _)
    have hmul : μ * (2 * μStar * ℓg * ‖x‖) ≤ μStar * ℓg ^ 2 + μ * (μStar * μ * ‖x‖ ^ 2) := by
      nlinarith
    have hdiv : μStar * ℓg ^ 2 / μ + μStar * μ * ‖x‖ ^ 2 =
        (μStar * ℓg ^ 2 + μ * (μStar * μ * ‖x‖ ^ 2)) / μ := by
      rw [add_div, mul_div_cancel_left₀ _ hμ.ne']
    rw [hdiv]
    exact (le_div_iff₀ hμ).mpr (by linarith)
  have hgosl : 2 * @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ g.ofLp)) ≤
      μStar * (2 * ρ + μ) * ‖x‖ ^ 2 + μStar * ℓg ^ 2 / μ := by
    have ha := hPx_cs g
    have hb : μStar * ‖x‖ * ‖g‖ ≤ μStar * ‖x‖ * (ρ * ‖x‖ + ℓg) :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg hμStar.le (norm_nonneg x))
    have h2 : 2 * (μStar * ‖x‖ * (ρ * ‖x‖ + ℓg)) =
        2 * μStar * ρ * ‖x‖ ^ 2 + 2 * μStar * ℓg * ‖x‖ := by ring
    linarith
  have hdist : 2 * @inner ℝ _ _ x (WithLp.toLp 2 (P *ᵥ w.ofLp)) ≤
      μStar ^ 2 * wmax ^ 2 / (ρ - μ) + (ρ - μ) * ‖x‖ ^ 2 := by
    have ha := hPx_cs w
    have hb : μStar * ‖x‖ * ‖w‖ ≤ μStar * ‖x‖ * wmax :=
      mul_le_mul_of_nonneg_left hw (mul_nonneg hμStar.le (norm_nonneg x))
    have hsq : 0 ≤ (μStar * wmax - (ρ - μ) * ‖x‖) ^ 2 := sq_nonneg _
    have hmul : (ρ - μ) * (2 * μStar * wmax * ‖x‖) ≤
        μStar ^ 2 * wmax ^ 2 + (ρ - μ) * ((ρ - μ) * ‖x‖ ^ 2) := by
      nlinarith
    have h2 : 2 * μStar * wmax * ‖x‖ ≤ μStar ^ 2 * wmax ^ 2 / (ρ - μ) + (ρ - μ) * ‖x‖ ^ 2 := by
      have hdiv : μStar ^ 2 * wmax ^ 2 / (ρ - μ) + (ρ - μ) * ‖x‖ ^ 2 =
          (μStar ^ 2 * wmax ^ 2 + (ρ - μ) * ((ρ - μ) * ‖x‖ ^ 2)) / (ρ - μ) := by
        rw [add_div, mul_div_cancel_left₀ _ hρ.ne']
      rw [hdiv]
      exact (le_div_iff₀ hρ).mpr (by linarith)
    linarith
  rw [hsplit, GammaVal_def]
  linarith

private noncomputable def quatBilin {n : Type*} [Fintype n] (P : Matrix n n ℍ)
    (x y : QuatVec n) : ℝ :=
  quatInner x (WithLp.toLp 2 (P *ᵥ y.ofLp))

private theorem quatBilin_symm {n : Type*} [Fintype n] {P : Matrix n n ℍ}
    (hP : P.IsHermitian) (x y : QuatVec n) :
    quatBilin P x y = quatBilin P y x := by
  rw [quatBilin, quatBilin, ← phiVec_inner, ← phiVec_inner, phiVec_mulVec, phiVec_mulVec]
  exact real_bilin_symm ((isSymm_phiMat_iff P).mpr hP) (phiVec n x) (phiVec n y)

/-- Quaternionic differential Lyapunov dissipation inequality (`rem:app_reduced` specialization of
`lyapunov_deriv_le_neg_beta_add_gamma_real` via $\Phi$). -/
theorem lyapunov_deriv_le_neg_beta_add_gamma {n : Type*} [Fintype n] [DecidableEq n]
    {P As : Matrix n n ℍ} (hP : P.IsHermitian) {μStar β ρ ℓg wmax μ : ℝ}
    (hμStar : 0 < μStar) (hμ : 0 < μ) (hρ : 0 < ρ - μ)
    (hP_lo : ∀ y : QuatVec n, 0 ≤ (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re)
    (hP_hi : ∀ y : QuatVec n, (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re ≤ μStar * ‖y‖ ^ 2)
    (hLMI : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 ((P.quatToReal * phiMat As + (phiMat As)ᵀ * P.quatToReal +
        (μStar * (2 * ρ + μ) + (ρ - μ)) •
          (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (P.quatToReal *ᵥ v.ofLp)))
    {x g w : QuatVec n} (hg : ‖g‖ ≤ ρ * ‖x‖ + ℓg) (hw : ‖w‖ ≤ wmax) :
    2 * quatInner x (WithLp.toLp 2
        (P *ᵥ (WithLp.toLp 2 (As *ᵥ x.ofLp) + g + w).ofLp)) ≤
      -β * (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re + GammaVal μStar wmax ℓg ρ μ := by
  have hPsym : (phiMat P).IsSymm := (isSymm_phiMat_iff P).mpr hP
  have hP_lo_real : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      0 ≤ @inner ℝ _ _ v (WithLp.toLp 2 (phiMat P *ᵥ v.ofLp)) := fun v ↦ by
    have h := hP_lo ((phiVec n).symm v)
    rw [← quatInner_mulVec_right, ← phiVec_inner, (phiVec n).apply_symm_apply, phiVec_mulVec,
      (phiVec n).apply_symm_apply] at h
    exact h
  have hP_hi_real : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 (phiMat P *ᵥ v.ofLp)) ≤ μStar * ‖v‖ ^ 2 := fun v ↦ by
    have h := hP_hi ((phiVec n).symm v)
    rw [← quatInner_mulVec_right, ← phiVec_inner, (phiVec n).apply_symm_apply, phiVec_mulVec,
      (phiVec n).apply_symm_apply, (phiVec n).symm.norm_map] at h
    exact h
  have hLMI_real : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 (((phiMat As)ᵀ * phiMat P + phiMat P * phiMat As +
        (μStar * (2 * ρ + μ) + (ρ - μ)) •
          (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (phiMat P *ᵥ v.ofLp)) := fun v ↦ by
    have h := hLMI v
    rw [← phiMat_def P, add_comm (phiMat P * phiMat As) ((phiMat As)ᵀ * phiMat P)] at h
    exact h
  have hg_real : ‖phiVec n g‖ ≤ ρ * ‖phiVec n x‖ + ℓg := by
    simpa only [(phiVec n).norm_map] using hg
  have hw_real : ‖phiVec n w‖ ≤ wmax := by
    simpa only [(phiVec n).norm_map] using hw
  have hres := lyapunov_deriv_le_neg_beta_add_gamma_real hPsym hμStar hμ hρ
    hP_lo_real hP_hi_real hLMI_real hg_real hw_real
  have hL_eq : quatInner x (WithLp.toLp 2 (P *ᵥ (WithLp.toLp 2 (As *ᵥ x.ofLp) + g + w).ofLp)) =
      @inner ℝ _ _ (phiVec n x)
        (WithLp.toLp 2 (phiMat P *ᵥ (WithLp.toLp 2 (phiMat As *ᵥ (phiVec n x).ofLp) +
          phiVec n g + phiVec n w).ofLp)) := by
    rw [← phiVec_inner, phiVec_mulVec, map_add, map_add, phiVec_mulVec]
  have hR_eq : (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re =
      @inner ℝ _ _ (phiVec n x) (WithLp.toLp 2 (phiMat P *ᵥ (phiVec n x).ofLp)) := by
    rw [← quatInner_mulVec_right, ← phiVec_inner, phiVec_mulVec]
  rwa [hL_eq, hR_eq]

/-- $\beta$-Exponential stability under dissipative perturbations (`thm:beta_kyb`):
if $V : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, T]$ and satisfies
$V'(t) \le -\beta V(t) + \Gamma$ on $(0, T)$ with $\beta > 0$ and $\Gamma \ge 0$, then for all
$t \in [0, T]$:
$V(t) \le e^{-\beta t} V(0) + \frac{\Gamma}{\beta}$. -/
theorem beta_exponential_stability_dissipative (V : ℝ → ℝ) {β Γ T : ℝ}
    (hβ : 0 < β) (hΓ : 0 ≤ Γ) (hT : 0 ≤ T)
    (hcont : ContinuousOn V (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, ∃ Vdot : ℝ, HasDerivAt V Vdot t ∧ Vdot ≤ -β * V t + Γ) :
    ∀ t ∈ Set.Icc 0 T, V t ≤ Real.exp (-β * t) * V 0 + Γ / β := by
  intro t ht
  let h : ℝ → ℝ := fun τ ↦ Real.exp (β * τ) * (V τ - Γ / β)
  have hexp_cont : Continuous (fun τ ↦ Real.exp (β * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hh_cont : ContinuousOn h (Set.Icc 0 T) :=
    hexp_cont.continuousOn.mul (hcont.sub continuousOn_const)
  have hh_hasDeriv : ∀ τ ∈ Set.Ioo 0 T, ∃ Vdot : ℝ,
      HasDerivAt h (Real.exp (β * τ) * (Vdot + β * V τ - Γ)) τ ∧ Vdot ≤ -β * V τ + Γ := by
    intro τ hτ
    obtain ⟨Vdot, hV, hdec⟩ := hderiv τ hτ
    refine ⟨Vdot, ?_, hdec⟩
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (β * s)) (Real.exp (β * τ) * β) τ := by
      have hd := (hasDerivAt_id τ).const_mul β
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (β * τ)).comp τ hd
    have hmul := hexp_d.mul (hV.sub_const (Γ / β))
    convert hmul using 1
    field_simp [hβ.ne']
    ring
  have hh_diff : DifferentiableOn ℝ h (interior (Set.Icc 0 T)) := by
    rw [interior_Icc]
    intro τ hτ
    obtain ⟨_, hhd, _⟩ := hh_hasDeriv τ hτ
    exact hhd.differentiableAt.differentiableWithinAt
  have hh_le : ∀ τ ∈ interior (Set.Icc 0 T), deriv h τ ≤ 0 := by
    rw [interior_Icc]
    intro τ hτ
    obtain ⟨Vdot, hhd, hdec⟩ := hh_hasDeriv τ hτ
    rw [hhd.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 T) hh_cont hh_diff hh_le
    0 (Set.left_mem_Icc.mpr hT) t ht ht.1
  have hh_ineq : Real.exp (β * t) * (V t - Γ / β) ≤ V 0 - Γ / β := by
    simpa [h] using hmvt
  have hexp_neg_pos : 0 < Real.exp (-β * t) := Real.exp_pos _
  have hmul_neg : V t - Γ / β ≤ Real.exp (-β * t) * (V 0 - Γ / β) := by
    have h1 := mul_le_mul_of_nonneg_left hh_ineq hexp_neg_pos.le
    have hprod : Real.exp (-β * t) * (Real.exp (β * t) * (V t - Γ / β)) = V t - Γ / β := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rwa [hprod] at h1
  have htail : 0 ≤ Real.exp (-β * t) * (Γ / β) :=
    mul_nonneg hexp_neg_pos.le (div_nonneg hΓ hβ.le)
  linarith

/-- Reduced-dynamics ultimate-bound constant (`eq:Cinfty_def`):
$C_\infty(\mu) := \frac{\mu_*^2 (c_C c_B c_{B^+} R_{\max})^2}{\rho_\delta^{\mathrm{eff}} - \mu} +
\frac{\mu_* (\ell_\delta^{\mathrm{tight}})^2}{\mu}$. -/
noncomputable def CinftyVal (μStar μ cC cB cBp RmaxVal ℓTight ρEff : ℝ) : ℝ :=
  GammaVal μStar (cC * cB * cBp * RmaxVal) ℓTight ρEff μ

theorem CinftyVal_def (μStar μ cC cB cBp RmaxVal ℓTight ρEff : ℝ) :
    CinftyVal μStar μ cC cB cBp RmaxVal ℓTight ρEff =
      μStar ^ 2 * (cC * cB * cBp * RmaxVal) ^ 2 / (ρEff - μ) +
        μStar * ℓTight ^ 2 / μ :=
  rfl

/-- Exact $M_0$-normalized scaling coefficient $\kappa_{\mathrm{exact}}(M_0)$ such that
$C_\infty(\mu, M_0) = M_0^2 \kappa_{\mathrm{exact}}(M_0)$ (`lem:Cinfty_scaling`). -/
noncomputable def kappaExact (μStar μ cC cB cBp Cnc εStar C₂ M₀ ρEff : ℝ) : ℝ :=
  μStar ^ 2 * (cC * cB * cBp * Cnc * (M₀ + εStar) ^ 2) ^ 2 / (ρEff - μ) +
    μStar * (24 * C₂ * (M₀ + εStar) ^ 2) ^ 2 / μ

theorem kappaExact_def (μStar μ cC cB cBp Cnc εStar C₂ M₀ ρEff : ℝ) :
    kappaExact μStar μ cC cB cBp Cnc εStar C₂ M₀ ρEff =
      μStar ^ 2 * (cC * cB * cBp * Cnc * (M₀ + εStar) ^ 2) ^ 2 / (ρEff - μ) +
        μStar * (24 * C₂ * (M₀ + εStar) ^ 2) ^ 2 / μ :=
  rfl

/-- Asymptotic $M_0 \to 0$ scaling limit $\kappa_\infty$ (`eq:kappa_infty_def`):
$\kappa_\infty := \frac{\mu_*^2 (c_C c_B c_{B^+} C_{\mathrm{nc}} (\varepsilon^*)^2)^2}
{\rho_\delta^{\mathrm{eff}} - \mu} + \frac{\mu_* (24 C_2 (\varepsilon^*)^2)^2}{\mu}$. -/
noncomputable def kappaInf (μStar μ cC cB cBp Cnc εStar C₂ ρEff : ℝ) : ℝ :=
  μStar ^ 2 * (cC * cB * cBp * Cnc * εStar ^ 2) ^ 2 / (ρEff - μ) +
    μStar * (24 * C₂ * εStar ^ 2) ^ 2 / μ

theorem kappaInf_def (μStar μ cC cB cBp Cnc εStar C₂ ρEff : ℝ) :
    kappaInf μStar μ cC cB cBp Cnc εStar C₂ ρEff =
      μStar ^ 2 * (cC * cB * cBp * Cnc * εStar ^ 2) ^ 2 / (ρEff - μ) +
        μStar * (24 * C₂ * εStar ^ 2) ^ 2 / μ :=
  rfl

theorem kappaInf_nonneg {μStar μ cC cB cBp Cnc εStar C₂ ρEff : ℝ}
    (hμStar : 0 ≤ μStar) (hμ : 0 < μ) (hρ : 0 < ρEff - μ) :
    0 ≤ kappaInf μStar μ cC cB cBp Cnc εStar C₂ ρEff := by
  rw [kappaInf_def]
  positivity

/-- Exact quadratic factorization $C_\infty(\mu, M_0) = M_0^2 \kappa_{\mathrm{exact}}(M_0)$
under $M_{\mathcal{X}}^{\mathrm{prior}} = M_{\mathcal{X}} = M_0$ (`lem:Cinfty_scaling`). -/
theorem Cinfty_eq_M0_sq_mul_kappaExact (μStar μ cC cB cBp Cnc εStar C₂ M₀ ρEff : ℝ) :
    CinftyVal μStar μ cC cB cBp (Rmax Cnc M₀ εStar) (ellDeltaTight C₂ M₀ εStar) ρEff =
      M₀ ^ 2 * kappaExact μStar μ cC cB cBp Cnc εStar C₂ M₀ ρEff := by
  rw [ellDeltaTight_def, CinftyVal_def, kappaExact_def, Rmax_def, deltaBarMax_def]
  ring

/-- Equivalence of the forward-invariance condition
$\lambda_{\min}(P^*) M_0^2 > C_\infty(\mu, M_0) / \beta^*$ with the $M_0$-independent threshold
$\beta^* \lambda_{\min}(P^*) > \kappa_{\mathrm{exact}}(M_0)$ (`eq:invariance_threshold`). -/
theorem invariance_iff_kappaExact_lt {lmin βStar μStar μ cC cB cBp Cnc εStar C₂ M₀ ρEff : ℝ}
    (hM₀ : 0 < M₀) (hβ : 0 < βStar) :
    lmin * M₀ ^ 2 >
        CinftyVal μStar μ cC cB cBp (Rmax Cnc M₀ εStar) (ellDeltaTight C₂ M₀ εStar) ρEff /
          βStar ↔
      βStar * lmin > kappaExact μStar μ cC cB cBp Cnc εStar C₂ M₀ ρEff := by
  rw [Cinfty_eq_M0_sq_mul_kappaExact, gt_iff_lt, gt_iff_lt, div_lt_iff₀ hβ]
  have hM0_sq : 0 < M₀ ^ 2 := sq_pos_of_pos hM₀
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Uniform quadratic upper bound $C_\infty(\mu, M_0) \le \kappa_{\mathrm{exact}}(M_{\max}) M_0^2$
for all $0 \le M_0 \le M_{\max}$ (`eq:Cinfty_scaling`). -/
theorem Cinfty_le_kappaExact_mul_M0_sq {μStar μ cC cB cBp Cnc εStar C₂ M₀ Mmax ρEff : ℝ}
    (hμStar : 0 ≤ μStar) (hμ : 0 < μ) (hρ : 0 < ρEff - μ)
    (hε : 0 ≤ εStar) (hM₀ : 0 ≤ M₀) (hM : M₀ ≤ Mmax) :
    CinftyVal μStar μ cC cB cBp (Rmax Cnc M₀ εStar) (ellDeltaTight C₂ M₀ εStar) ρEff ≤
      kappaExact μStar μ cC cB cBp Cnc εStar C₂ Mmax ρEff * M₀ ^ 2 := by
  rw [Cinfty_eq_M0_sq_mul_kappaExact, mul_comm (kappaExact _ _ _ _ _ _ _ _ Mmax _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M₀)
  rw [kappaExact_def, kappaExact_def]
  have hsq : (M₀ + εStar) ^ 2 ≤ (Mmax + εStar) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have h4 : ((M₀ + εStar) ^ 2) ^ 2 ≤ ((Mmax + εStar) ^ 2) ^ 2 :=
    sq_le_sq' (by nlinarith [sq_nonneg (M₀ + εStar)]) hsq
  have h1 : μStar ^ 2 * (cC * cB * cBp * Cnc * (M₀ + εStar) ^ 2) ^ 2 / (ρEff - μ) ≤
      μStar ^ 2 * (cC * cB * cBp * Cnc * (Mmax + εStar) ^ 2) ^ 2 / (ρEff - μ) := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hρ.le
    rw [mul_pow (cC * cB * cBp * Cnc), mul_pow (cC * cB * cBp * Cnc)]
    exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  have h2 : μStar * (24 * C₂ * (M₀ + εStar) ^ 2) ^ 2 / μ ≤
      μStar * (24 * C₂ * (Mmax + εStar) ^ 2) ^ 2 / μ := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hμStar) hμ.le
    rw [mul_pow (24 * C₂), mul_pow (24 * C₂)]
    exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  exact add_le_add h1 h2

/-- Convergence $\kappa_{\mathrm{exact}}(M_0) \to \kappa_\infty$ as $M_0 \to 0$
(`lem:Cinfty_scaling`, `eq:kappa_infty_def`). -/
theorem tendsto_kappaExact (μStar μ cC cB cBp Cnc εStar C₂ ρEff : ℝ) :
    Filter.Tendsto (fun M₀ ↦ kappaExact μStar μ cC cB cBp Cnc εStar C₂ M₀ ρEff)
      (nhds 0) (nhds (kappaInf μStar μ cC cB cBp Cnc εStar C₂ ρEff)) := by
  simp only [kappaExact_def, kappaInf_def]
  have hcont : Continuous
      (fun M₀ : ℝ ↦ μStar ^ 2 * (cC * cB * cBp * Cnc * (M₀ + εStar) ^ 2) ^ 2 / (ρEff - μ) +
        μStar * (24 * C₂ * (M₀ + εStar) ^ 2) ^ 2 / μ) := by
    fun_prop
  have h0 : μStar ^ 2 * (cC * cB * cBp * Cnc * ((0 : ℝ) + εStar) ^ 2) ^ 2 / (ρEff - μ) +
      μStar * (24 * C₂ * ((0 : ℝ) + εStar) ^ 2) ^ 2 / μ =
      μStar ^ 2 * (cC * cB * cBp * Cnc * εStar ^ 2) ^ 2 / (ρEff - μ) +
        μStar * (24 * C₂ * εStar ^ 2) ^ 2 / μ := by
    rw [zero_add]
  rw [← h0]
  exact hcont.continuousAt (x := (0 : ℝ)) |>.tendsto

end BetaStabilityAndScaling

/-! ### Source Discrepancies 2, 3 & 4: Reduced Disturbance Bound and LMI Formulations -/

section ReducedDisturbanceAndLMI

/-- Back-projected reduced-dynamics disturbance $w_r := B G^{-1} \tilde{w} \in \mathbb{H}^n$
(`def:reduced_state`, `eq:reduced_dyn`). -/
noncomputable def reducedDisturbance {n m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (G : Matrix m m ℍ) (hG : IsUnit G) (wtilde : QuatVec m) : QuatVec n :=
  WithLp.toLp 2 (B *ᵥ ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ wtilde.ofLp))

theorem reducedDisturbance_def {n m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (G : Matrix m m ℍ) (hG : IsUnit G) (wtilde : QuatVec m) :
    reducedDisturbance B G hG wtilde =
      WithLp.toLp 2 (B *ᵥ ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ wtilde.ofLp)) :=
  rfl

private theorem norm_quatVec_fin1_eq (q : ℍ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ q) : QuatVec (Fin 1))‖ = ‖q‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp

private theorem opNormPhi_fin1_smul (a : ℝ) :
    opNormPhi (a • (1 : Matrix (Fin 1) (Fin 1) ℍ)) = |a| := by
  classical
  let A : Matrix (Fin 1) (Fin 1) ℍ := a • (1 : Matrix (Fin 1) (Fin 1) ℍ)
  let L := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (phiMat A)
  change ‖L‖ = |a|
  have hL : ∀ v : EuclideanSpace ℝ (Fin 4 × Fin 1), L v = a • v := fun v ↦ by
    change WithLp.toLp 2 (phiMat A *ᵥ v.ofLp) = a • v
    rw [show phiMat A = a • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) by
      dsimp [A]; rw [phiMat_smul, phiMat_one]]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound L (abs_nonneg a) fun v ↦ ?_
    rw [hL v, norm_smul, Real.norm_eq_abs]
  · let e : EuclideanSpace ℝ (Fin 4 × Fin 1) :=
      WithLp.toLp 2 (fun q : Fin 4 × Fin 1 ↦ if q = (0, 0) then (1 : ℝ) else 0)
    have he : ‖e‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e]
    have hle := L.le_opNorm e
    rw [hL e, norm_smul, Real.norm_eq_abs, he, mul_one, mul_one] at hle
    exact hle

/-- **Source Erratum 2 Counterexample** (`eq:reduced_dyn` vs. `def:reduced_state`):
The body equation `eq:reduced_dyn` states $\|w_r(t)\| \le c_C c_B c_{B^+} R_{\max}$ for
$w_r = B G^{-1} \tilde{w}$, omitting the back-projection factor $c_B c_G$.
On $\mathbb{H}^1$ with $B = (2)$, $C = (1/2)$, $G = C B = (1)$, $c_B = 2$, $c_C = 1/2$,
$c_G = 1$, $c_{B^+} = 1/2$, $R_{\max} = 2$, and $\tilde{w} = (1)$, all standing assumptions hold
and $\|\tilde{w}\| = 1 = c_C c_B c_{B^+} R_{\max}$, yet $\|B G^{-1} \tilde{w}\| = 2 > 1$. -/
theorem not_forall_backProj_residual_bound :
    ¬ (∀ (B : Matrix (Fin 1) (Fin 1) ℍ) (C : Matrix (Fin 1) (Fin 1) ℍ)
        (hG : IsUnit (C * B)) (cB cC cG cBp RmaxVal : ℝ),
        HasFullColumnRank B → HasFullRowRank C → IsAlignedGain (C * B) (1 / 2) →
        opNormPhi B ≤ cB → opNormPhi C ≤ cC →
        opNormPhi (↑hG.unit⁻¹ : Matrix (Fin 1) (Fin 1) ℍ) ≤ cG →
        cBplus B ≤ cBp → 0 ≤ RmaxVal → ∀ wtilde : QuatVec (Fin 1),
        ‖wtilde‖ ≤ cC * cB * cBp * RmaxVal →
        ‖reducedDisturbance B (C * B) hG wtilde‖ ≤ cC * cB * cBp * RmaxVal) := by
  intro hall
  let B : Matrix (Fin 1) (Fin 1) ℍ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℍ)
  let C : Matrix (Fin 1) (Fin 1) ℍ := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℍ)
  have hCB : C * B = (1 : Matrix (Fin 1) (Fin 1) ℍ) := by
    dsimp only [B, C]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hB_rank : HasFullColumnRank B := by
    rw [hasFullColumnRank_def]
    intro u₁ u₂ hu
    have h1 : C *ᵥ (B *ᵥ u₁) = C *ᵥ (B *ᵥ u₂) := congrArg C.mulVec hu
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
  have hC_rank : HasFullRowRank C := by
    rw [hasFullRowRank_def]
    intro y
    refine ⟨B *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
  have hAlign : IsAlignedGain (C * B) (1 / 2) := by
    rw [isAlignedGain_def, hCB, Matrix.conjTranspose_one, Matrix.mul_one]
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    rw [Matrix.one_mulVec]
    have hinner : (star x ⬝ᵥ x).re = ‖(WithLp.toLp 2 x : QuatVec (Fin 1))‖ ^ 2 := by
      rw [← quatInner_eq_re_star_dotProduct (WithLp.toLp 2 x) (WithLp.toLp 2 x), quatInner_self]
    have hne : (WithLp.toLp 2 x : QuatVec (Fin 1)) ≠ 0 := fun h0 ↦
      hx (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0) i)
    have hpos : 0 < ‖(WithLp.toLp 2 x : QuatVec (Fin 1))‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  have hG : IsUnit (C * B) := hCB ▸ isUnit_one
  have hGinv : (↑hG.unit⁻¹ : Matrix (Fin 1) (Fin 1) ℍ) = (1 : ℝ) • 1 := by
    have hmul : (↑hG.unit : Matrix (Fin 1) (Fin 1) ℍ) * (↑hG.unit⁻¹ : Matrix (Fin 1) (Fin 1) ℍ) =
        1 := Units.mul_inv hG.unit
    have hunit1 : (↑hG.unit : Matrix (Fin 1) (Fin 1) ℍ) = 1 := hG.unit_spec.trans hCB
    rw [hunit1, one_mul] at hmul
    simpa only [one_smul] using hmul
  have hcB : opNormPhi B ≤ 2 := by
    rw [show opNormPhi B = |2| from opNormPhi_fin1_smul 2]; norm_num
  have hcC : opNormPhi C ≤ 1 / 2 := by
    rw [show opNormPhi C = |1 / 2| from opNormPhi_fin1_smul (1 / 2)]; norm_num
  have hcG : opNormPhi (↑hG.unit⁻¹ : Matrix (Fin 1) (Fin 1) ℍ) ≤ 1 := by
    rw [hGinv, opNormPhi_fin1_smul 1]; norm_num
  have hcBp_eq : cBplus B = 1 / 2 := by
    have hphiB : phiMat B = (2 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
      dsimp only [B]
      rw [phiMat_smul, phiMat_one]
    have hGram : (phiMat B)ᵀ * phiMat B =
        (4 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
      rw [hphiB, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
      norm_num
    have hGram_inv : ((phiMat B)ᵀ * phiMat B)⁻¹ =
        ((1 / 4 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ)) := by
      rw [hGram]
      have hmul : ((1 / 4 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ)) *
          ((4 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        norm_num
      exact Matrix.inv_eq_left_inv hmul
    have hpInv : realPseudoInv B =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
      rw [realPseudoInv_def, hGram_inv, hphiB, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    let L := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (realPseudoInv B)
    change ‖L‖ = 1 / 2
    have hL_eq : ∀ v : EuclideanSpace ℝ (Fin 4 × Fin 1), L v = (1 / 2 : ℝ) • v := fun v ↦ by
      change WithLp.toLp 2 (realPseudoInv B *ᵥ v.ofLp) = (1 / 2 : ℝ) • v
      rw [hpInv, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound L (by norm_num) fun v ↦ ?_
      rw [hL_eq v, norm_smul, Real.norm_of_nonneg (by norm_num)]
    · let e : EuclideanSpace ℝ (Fin 4 × Fin 1) :=
        WithLp.toLp 2 (fun q : Fin 4 × Fin 1 ↦ if q = (0, 0) then (1 : ℝ) else 0)
      have he_norm : ‖e‖ = 1 := by
        rw [PiLp.norm_eq_of_L2]
        simp [e]
      have hle := L.le_opNorm e
      rw [hL_eq e, norm_smul, Real.norm_of_nonneg (by norm_num), he_norm, mul_one, mul_one] at hle
      exact hle
  let wtilde : QuatVec (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℍ))
  have hw_norm : ‖wtilde‖ = 1 := by rw [norm_quatVec_fin1_eq, norm_one]
  have hw_le : ‖wtilde‖ ≤ (1 / 2) * 2 * (1 / 2) * 2 := by
    rw [hw_norm]
    norm_num
  have hbound := hall B C hG 2 (1 / 2) 1 (1 / 2) 2 hB_rank hC_rank hAlign
    hcB hcC hcG hcBp_eq.le (by norm_num) wtilde hw_le
  have hwr_eq : reducedDisturbance B (C * B) hG wtilde =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℍ)) := by
    ext i : 1
    fin_cases i
    rw [reducedDisturbance_def, hGinv, one_smul, Matrix.one_mulVec]
    dsimp only [B, wtilde]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    change (2 : ℝ) • (1 : ℍ) = (2 : ℍ)
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [hwr_eq, norm_quatVec_fin1_eq] at hbound
  have h2 : (‖(2 : ℍ)‖ : ℝ) = 2 := by
    have hq : (2 : ℍ) = ((2 : ℝ) : ℍ) := rfl
    rw [hq, Quaternion.norm_coe, Real.norm_of_nonneg (by norm_num)]
  rw [h2] at hbound
  norm_num at hbound

/-- Sharp back-projected reduced disturbance bound (`def:reduced_state`):
$\|w_r\| = \|B G^{-1} \tilde{w}\| \le c_B^2 c_G c_C c_{B^+} R_{\max}$
when $\|\tilde{w}\| \le c_C c_B c_{B^+} R_{\max}$. -/
theorem norm_reducedDisturbance_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (G : Matrix m m ℍ) (hG : IsUnit G)
    {cB cG wtildeBound : ℝ}
    (hcB : opNormPhi B ≤ cB) (hcG : opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ) ≤ cG)
    {wtilde : QuatVec m} (hw : ‖wtilde‖ ≤ wtildeBound) :
    ‖reducedDisturbance B G hG wtilde‖ ≤ cB * cG * wtildeBound := by
  have hcB_nn : 0 ≤ cB := (opNormPhi_nonneg B).trans hcB
  have hcG_nn : 0 ≤ cG := (opNormPhi_nonneg _).trans hcG
  rw [reducedDisturbance_def]
  have h1 : ‖WithLp.toLp 2 (B *ᵥ ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ wtilde.ofLp))‖ ≤
      cB * ‖WithLp.toLp 2 ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ wtilde.ofLp)‖ :=
    (norm_mulVec_le_opNormPhi B (WithLp.toLp 2 ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ wtilde.ofLp))).trans
      (mul_le_mul_of_nonneg_right hcB (norm_nonneg _))
  have h2 : ‖WithLp.toLp 2 ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ wtilde.ofLp)‖ ≤ cG * wtildeBound :=
    (norm_mulVec_le_opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ) wtilde).trans
      (mul_le_mul hcG hw (norm_nonneg _) hcG_nn)
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hcB_nn)).trans_eq (by ring)

/-- Explicit back-projected disturbance bound $\|w_r(t)\| \le c_B^2 c_G c_C c_{B^+} R_{\max}$
on $\overline{B}_{M_{\mathcal{X}}}$ (`def:reduced_state`, `prop:residual_bound`). -/
theorem norm_reducedDisturbance_RncB_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (hG : IsUnit (C * B))
    (R₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    {Cnc MX εStar cB cC cG : ℝ}
    (hcB : opNormPhi B ≤ cB) (hcC : opNormPhi C ≤ cC)
    (hcG : opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ) ≤ cG)
    (hCnc : 0 ≤ Cnc) (hMX : 0 ≤ MX) (hε : 0 ≤ εStar)
    (hR₀ : ∀ a b c : QuatVec n, ‖R₀ a b c‖ ≤ Cnc * ‖a‖ * ‖b‖ * ‖c‖)
    {x : QuatVec n} {t : ℝ} (hx : x ∈ Metric.closedBall (0 : QuatVec n) MX)
    (hξ : ξStar (x, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar) :
    ‖reducedDisturbance B (C * B) hG
        (WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar x t).ofLp))‖ ≤
      cB ^ 2 * cG * cC * cBplus B * Rmax Cnc MX εStar := by
  have hw := norm_G_mulVec_RncB_le B C R₀ ξStar hcB hcC hCnc hMX hε hR₀ hx hξ
  exact (norm_reducedDisturbance_le B (C * B) hG hcB hcG hw).trans_eq (by ring)

/-- Combined dissipativity bound
$\|\delta_{\Pi}(x, t) + r(x)\| \le \rho_\delta^{\mathrm{eff}} \|x\|$ on
$\overline{B}_{M_{\mathcal{X}}}$ (`prop:beta_stability` proof step). -/
theorem norm_deltaProj_add_reducedNonlinearTerm_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n)
    (Anom : QuatVec n → Matrix n n ℍ) (As : Matrix n n ℍ)
    {C₂ MX εStar Lr : ℝ}
    (hC₂ : 0 ≤ C₂) (hMX : 0 ≤ MX) (hε : 0 ≤ εStar) (hLr : 0 ≤ Lr)
    (hjac : ∀ a b c t, ‖quatJacobi (fun x y ↦ L x y t) a b c‖ ≤ 6 * C₂ * ‖a‖ * ‖b‖ * ‖c‖)
    (hAnom : ∀ x : QuatVec n,
      ‖WithLp.toLp 2 ((Anom x - As) *ᵥ x.ofLp)‖ ≤ Lr * ‖x‖ ^ 2)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) {t : ℝ}
    (hξ : ∀ x, ξStar (x, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar)
    {x : QuatVec n} (hx : x ∈ Metric.closedBall (0 : QuatVec n) MX) :
    ‖deltaProj B L ξStar x t + reducedNonlinearTerm Anom As x‖ ≤
      effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX * ‖x‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hξ₁ : ‖(ξStar (x, t)).1‖ ≤ εStar := by simpa [dist_zero_right] using (hξ x).1
  have hξ₂ : ‖(ξStar (x, t)).2‖ ≤ εStar := by simpa [dist_zero_right] using (hξ x).2
  have hx₁ : ‖x + (ξStar (x, t)).1‖ ≤ MX + εStar := (norm_add_le _ _).trans (add_le_add hx hξ₁)
  have hx₂ : ‖x + (ξStar (x, t)).2‖ ≤ MX + εStar := (norm_add_le _ _).trans (add_le_add hx hξ₂)
  have hδ : ‖deltaProj B L ξStar x t‖ ≤ 6 * C₂ * ‖x‖ * (MX + εStar) ^ 2 := by
    rw [deltaProj_def]
    have hproj : ‖quatProj B (quatJacobi (fun u v ↦ L u v t)
        x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2))‖ ≤
        ‖quatJacobi (fun u v ↦ L u v t)
          x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)‖ :=
      ((quatProj B).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (opNorm_quatProj_le_one B hB) (norm_nonneg _)).trans_eq
          (one_mul _))
    have hjb := hjac x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2) t
    have hprod : 6 * C₂ * ‖x‖ * ‖x + (ξStar (x, t)).1‖ * ‖x + (ξStar (x, t)).2‖ ≤
        6 * C₂ * ‖x‖ * (MX + εStar) ^ 2 := by
      rw [sq, ← mul_assoc (6 * C₂ * ‖x‖)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx₁ (by positivity)) hx₂ (norm_nonneg _)
        (by positivity)
    exact hproj.trans (hjb.trans hprod)
  have hr : ‖reducedNonlinearTerm Anom As x‖ ≤ Lr * MX * ‖x‖ := by
    rw [reducedNonlinearTerm_def]
    calc ‖WithLp.toLp 2 ((Anom x - As) *ᵥ x.ofLp)‖
        ≤ Lr * ‖x‖ ^ 2 := hAnom x
      _ = Lr * ‖x‖ * ‖x‖ := by ring
      _ ≤ Lr * MX * ‖x‖ := by
          gcongr
  have h1 : 6 * C₂ * (MX + εStar) ^ 2 ≤ rhoDeltaTight C₂ MX εStar := by
    rw [rhoDeltaTight_def, rhoDelta_def]
    have hfac : 2 * (6 * C₂ * (MX + εStar) * (3 * MX + εStar)) - 6 * C₂ * (MX + εStar) ^ 2 =
        6 * C₂ * (MX + εStar) * (5 * MX + εStar) := by ring
    have hnn : 0 ≤ 6 * C₂ * (MX + εStar) * (5 * MX + εStar) := by positivity
    linarith
  have h2 : Lr * MX ≤ 2 * Lr * MX := by linarith [mul_nonneg hLr hMX]
  calc ‖deltaProj B L ξStar x t + reducedNonlinearTerm Anom As x‖
      ≤ ‖deltaProj B L ξStar x t‖ + ‖reducedNonlinearTerm Anom As x‖ := norm_add_le _ _
    _ ≤ 6 * C₂ * ‖x‖ * (MX + εStar) ^ 2 + Lr * MX * ‖x‖ := add_le_add hδ hr
    _ = (6 * C₂ * (MX + εStar) ^ 2 + Lr * MX) * ‖x‖ := by ring
    _ ≤ (rhoDeltaTight C₂ MX εStar + 2 * Lr * MX) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (add_le_add h1 h2) (norm_nonneg x)
    _ = effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX * ‖x‖ := by rw [effectiveRho_def]

/-- Optimal Young parameter $\mu_{\mathrm{opt}} :=
\frac{\rho \sqrt{\mu_*} \ell_g}{\mu_* w_{\max} + \sqrt{\mu_*} \ell_g}$
(`eq:mu_opt_explicit`, `rem:Cinfty_Gamma`). -/
noncomputable def muOpt (μStar wmax ℓg ρ : ℝ) : ℝ :=
  ρ * Real.sqrt μStar * ℓg / (μStar * wmax + Real.sqrt μStar * ℓg)

theorem muOpt_def (μStar wmax ℓg ρ : ℝ) :
    muOpt μStar wmax ℓg ρ =
      ρ * Real.sqrt μStar * ℓg / (μStar * wmax + Real.sqrt μStar * ℓg) :=
  rfl

theorem muOpt_mem_Ioo {μStar wmax ℓg ρ : ℝ}
    (hμStar : 0 < μStar) (hw : 0 < wmax) (hℓ : 0 < ℓg) (hρ : 0 < ρ) :
    muOpt μStar wmax ℓg ρ ∈ Set.Ioo 0 ρ := by
  have hsq : 0 < Real.sqrt μStar := Real.sqrt_pos.mpr hμStar
  have hnum : 0 < ρ * Real.sqrt μStar * ℓg := by positivity
  have hden : 0 < μStar * wmax + Real.sqrt μStar * ℓg := by positivity
  rw [Set.mem_Ioo, muOpt_def]
  refine ⟨div_pos hnum hden, ?_⟩
  rw [div_lt_iff₀ hden]
  have hextra : 0 < ρ * (μStar * wmax) := by positivity
  linarith

/-- Optimality of $\mu_{\mathrm{opt}}$: for every $\mu \in (0, \rho)$,
$\Gamma(\mu_{\mathrm{opt}}) \le \Gamma(\mu)$ (`rem:Cinfty_Gamma`, `eq:mu_opt_explicit`). -/
theorem GammaVal_muOpt_le {μStar wmax ℓg ρ μ : ℝ}
    (hμStar : 0 < μStar) (hw : 0 < wmax) (hℓ : 0 < ℓg)
    (hμ : 0 < μ) (hρ : μ < ρ) :
    GammaVal μStar wmax ℓg ρ (muOpt μStar wmax ℓg ρ) ≤ GammaVal μStar wmax ℓg ρ μ := by
  have hρ_pos : 0 < ρ := hμ.trans hρ
  have hsq : 0 < Real.sqrt μStar := Real.sqrt_pos.mpr hμStar
  have hsq_sq : Real.sqrt μStar ^ 2 = μStar := Real.sq_sqrt hμStar.le
  set a : ℝ := μStar * wmax
  set b : ℝ := Real.sqrt μStar * ℓg
  have ha : 0 < a := mul_pos hμStar hw
  have hb : 0 < b := mul_pos hsq hℓ
  have hab : 0 < a + b := add_pos ha hb
  have hρμ : 0 < ρ - μ := sub_pos.mpr hρ
  have hopt_eq : muOpt μStar wmax ℓg ρ = ρ * b / (a + b) := by
    rw [muOpt_def]
    ring
  have hdiff_eq : ρ - muOpt μStar wmax ℓg ρ = ρ * a / (a + b) := by
    rw [hopt_eq]
    field_simp [hab.ne']
    ring
  have hG_opt : GammaVal μStar wmax ℓg ρ (muOpt μStar wmax ℓg ρ) = (a + b) ^ 2 / ρ := by
    rw [GammaVal_def, hdiff_eq, hopt_eq]
    have ha_sq : a ^ 2 = μStar ^ 2 * wmax ^ 2 := by dsimp [a]; ring
    have hb_sq : b ^ 2 = μStar * ℓg ^ 2 := by dsimp [b]; rw [mul_pow, hsq_sq]
    rw [← ha_sq, ← hb_sq]
    field_simp [hρ_pos.ne', ha.ne', hb.ne', hab.ne']
  have hG_mu : GammaVal μStar wmax ℓg ρ μ = a ^ 2 / (ρ - μ) + b ^ 2 / μ := by
    rw [GammaVal_def]
    have ha_sq : a ^ 2 = μStar ^ 2 * wmax ^ 2 := by dsimp [a]; ring
    have hb_sq : b ^ 2 = μStar * ℓg ^ 2 := by dsimp [b]; rw [mul_pow, hsq_sq]
    rw [ha_sq, hb_sq]
  rw [hG_opt, hG_mu, div_le_iff₀ hρ_pos]
  have hcs : (a + b) ^ 2 ≤ ρ * (a ^ 2 / (ρ - μ) + b ^ 2 / μ) := by
    have hid : ρ * (a ^ 2 / (ρ - μ) + b ^ 2 / μ) - (a + b) ^ 2 =
        (a * μ - b * (ρ - μ)) ^ 2 / (μ * (ρ - μ)) := by
      field_simp [hμ.ne', hρμ.ne']
      ring
    have hnn : 0 ≤ (a * μ - b * (ρ - μ)) ^ 2 / (μ * (ρ - μ)) :=
      div_nonneg (sq_nonneg _) (mul_pos hμ hρμ).le
    linarith
  exact hcs.trans_eq (mul_comm _ _)

/-- Convergence of the tight GOSL linear constant as $M_0 \to 0$:
$\rho_\delta^{\mathrm{tight}}(M_0) \to 12 C_2 (\varepsilon^*)^2$ (`lem:Cinfty_scaling`). -/
theorem tendsto_rhoDeltaTight_zero (C₂ εStar : ℝ) :
    Filter.Tendsto (fun M₀ ↦ rhoDeltaTight C₂ M₀ εStar)
      (nhds 0) (nhds (12 * C₂ * εStar ^ 2)) := by
  have hfun : (fun M₀ : ℝ ↦ rhoDeltaTight C₂ M₀ εStar) =
      fun M₀ ↦ 2 * (6 * C₂ * (M₀ + εStar) * (3 * M₀ + εStar)) := rfl
  rw [hfun]
  have hcont : Continuous (fun M₀ : ℝ ↦ 2 * (6 * C₂ * (M₀ + εStar) * (3 * M₀ + εStar))) := by
    fun_prop
  have h0 : 2 * (6 * C₂ * ((0 : ℝ) + εStar) * (3 * 0 + εStar)) = 12 * C₂ * εStar ^ 2 := by ring
  rw [← h0]
  exact hcont.continuousAt (x := (0 : ℝ)) |>.tendsto

/-- Exact linear-scaling ratio convergence
$R_{\max}(M_0) / M_0 \to C_{\mathrm{nc}} (\varepsilon^*)^2$
as $M_0 \to 0$ (`lem:Cinfty_scaling`). -/
theorem tendsto_Rmax_div_M0 (Cnc εStar : ℝ) :
    Filter.Tendsto (fun M₀ ↦ Rmax Cnc M₀ εStar / M₀)
      (nhdsWithin 0 ({(0 : ℝ)}ᶜ)) (nhds (Cnc * εStar ^ 2)) := by
  have hev : (fun M₀ : ℝ ↦ Rmax Cnc M₀ εStar / M₀) =ᶠ[nhdsWithin 0 ({(0 : ℝ)}ᶜ)]
      fun M₀ ↦ Cnc * (M₀ + εStar) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with M₀ hM₀
    have hne : M₀ ≠ 0 := by simpa using hM₀
    rw [Rmax_def]
    field_simp [hne]
  have hcont : Continuous (fun M₀ : ℝ ↦ Cnc * (M₀ + εStar) ^ 2) := by fun_prop
  have ht : Filter.Tendsto (fun M₀ : ℝ ↦ Cnc * (M₀ + εStar) ^ 2) (nhds 0)
      (nhds (Cnc * εStar ^ 2)) := by
    simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
  exact Filter.Tendsto.congr' hev.symm (ht.mono_left nhdsWithin_le_nhds)

/-- General real-space KYB $\beta$-exponential stability theorem on $\mathbb{R}^N$
(`thm:beta_kyb`, Appendix A): for arbitrary real matrices $A, P \in \mathbb{R}^{N \times N}$ with
$P = P^{\mathsf{T}}$ and $0 \preceq P \preceq \mu_* I$ (in particular $I \preceq P \preceq \mu_* I$)
satisfying the rigorous KYB LMI
$A^{\mathsf{T}} P + P A + [\mu_*(2\rho + \mu) + (\rho - \mu)] I \preceq -\beta P$, every
trajectory of $\dot{x}(t) = A x(t) + g(x(t), t) + w(t)$ with $\|g(x(t), t)\| \le \rho \|x(t)\| +
\ell_g$ and $\|w(t)\| \le w_{\max}$ satisfies
$x(t)^{\mathsf{T}} P x(t) \le e^{-\beta t} x(0)^{\mathsf{T}} P x(0) + \Gamma(\mu) / \beta$
for all $t \in [0, T]$. -/
theorem beta_kyb_trajectory_bound_real {N : Type*} [Fintype N] [DecidableEq N]
    {P A : Matrix N N ℝ} (hP : P.IsSymm) {μStar β ρ ℓg wmax μ T : ℝ}
    (hμStar : 0 < μStar) (hβ : 0 < β) (hμ : 0 < μ) (hρ : 0 < ρ - μ) (hT : 0 ≤ T)
    (hP_lo : ∀ v : EuclideanSpace ℝ N, 0 ≤ @inner ℝ _ _ v (WithLp.toLp 2 (P *ᵥ v.ofLp)))
    (hP_hi : ∀ v : EuclideanSpace ℝ N,
      @inner ℝ _ _ v (WithLp.toLp 2 (P *ᵥ v.ofLp)) ≤ μStar * ‖v‖ ^ 2)
    (hLMI : ∀ v : EuclideanSpace ℝ N,
      @inner ℝ _ _ v (WithLp.toLp 2 ((Aᵀ * P + P * A +
        (μStar * (2 * ρ + μ) + (ρ - μ)) • (1 : Matrix N N ℝ)) *ᵥ v.ofLp)) ≤
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (P *ᵥ v.ofLp)))
    (g : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    (w : ℝ → EuclideanSpace ℝ N) (x : ℝ → EuclideanSpace ℝ N)
    (hcont : ContinuousOn x (Set.Icc 0 T))
    (hx : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x t).ofLp) + g (x t) t + w t) t)
    (hg : ∀ t ∈ Set.Ioo 0 T, ‖g (x t) t‖ ≤ ρ * ‖x t‖ + ℓg)
    (hw : ∀ t ∈ Set.Ioo 0 T, ‖w t‖ ≤ wmax) :
    ∀ t ∈ Set.Icc 0 T,
      @inner ℝ _ _ (x t) (WithLp.toLp 2 (P *ᵥ (x t).ofLp)) ≤
        Real.exp (-β * t) * @inner ℝ _ _ (x 0) (WithLp.toLp 2 (P *ᵥ (x 0).ofLp)) +
          GammaVal μStar wmax ℓg ρ μ / β := by
  let Pclm : EuclideanSpace ℝ N →L[ℝ] EuclideanSpace ℝ N :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) P
  have hPclm_apply : ∀ y : EuclideanSpace ℝ N, Pclm y = WithLp.toLp 2 (P *ᵥ y.ofLp) := fun _ ↦ rfl
  let V : ℝ → ℝ := fun τ ↦ @inner ℝ _ _ (x τ) (Pclm (x τ))
  have hV_cont : ContinuousOn V (Set.Icc 0 T) :=
    hcont.inner (Pclm.continuous.comp_continuousOn hcont)
  have hV_deriv : ∀ t ∈ Set.Ioo 0 T,
      ∃ Vdot : ℝ, HasDerivAt V Vdot t ∧ Vdot ≤ -β * V t + GammaVal μStar wmax ℓg ρ μ := by
    intro t ht
    refine ⟨2 * @inner ℝ _ _ (x t)
        (WithLp.toLp 2 (P *ᵥ (WithLp.toLp 2 (A *ᵥ (x t).ofLp) + g (x t) t + w t).ofLp)),
      ?_, ?_⟩
    · have hPx : HasDerivAt (fun τ ↦ Pclm (x τ))
          (Pclm (WithLp.toLp 2 (A *ᵥ (x t).ofLp) + g (x t) t + w t)) t :=
        Pclm.hasFDerivAt.comp_hasDerivAt t (hx t ht)
      have hi := (hx t ht).inner ℝ hPx
      convert hi using 1
      have hsym := real_bilin_symm hP (WithLp.toLp 2 (A *ᵥ (x t).ofLp) + g (x t) t + w t) (x t)
      rw [hPclm_apply, hPclm_apply, hsym]
      ring
    · exact lyapunov_deriv_le_neg_beta_add_gamma_real hP hμStar hμ hρ hP_lo hP_hi hLMI
        (hg t ht) (hw t ht)
  exact beta_exponential_stability_dissipative V hβ
    (GammaVal_nonneg hμStar.le hμ hρ) hT hV_cont hV_deriv

/-- End-to-end KYB $\beta$-exponential stability theorem on quaternionic trajectories
(`rem:app_reduced` specialization of `beta_kyb_trajectory_bound_real` via $\Phi$). -/
theorem beta_kyb_trajectory_bound {n : Type*} [Fintype n] [DecidableEq n]
    {P As : Matrix n n ℍ} (hP : P.IsHermitian) {μStar β ρ ℓg wmax μ T : ℝ}
    (hμStar : 0 < μStar) (hβ : 0 < β) (hμ : 0 < μ) (hρ : 0 < ρ - μ) (hT : 0 ≤ T)
    (hP_lo : ∀ y : QuatVec n, 0 ≤ (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re)
    (hP_hi : ∀ y : QuatVec n, (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re ≤ μStar * ‖y‖ ^ 2)
    (hLMI : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 ((P.quatToReal * phiMat As + (phiMat As)ᵀ * P.quatToReal +
        (μStar * (2 * ρ + μ) + (ρ - μ)) •
          (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (P.quatToReal *ᵥ v.ofLp)))
    (g : QuatVec n → ℝ → QuatVec n) (w : ℝ → QuatVec n) (x : ℝ → QuatVec n)
    (hcont : ContinuousOn x (Set.Icc 0 T))
    (hx : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (WithLp.toLp 2 (As *ᵥ (x t).ofLp) + g (x t) t + w t) t)
    (hg : ∀ t ∈ Set.Ioo 0 T, ‖g (x t) t‖ ≤ ρ * ‖x t‖ + ℓg)
    (hw : ∀ t ∈ Set.Ioo 0 T, ‖w t‖ ≤ wmax) :
    ∀ t ∈ Set.Icc 0 T,
      (star (x t).ofLp ⬝ᵥ (P *ᵥ (x t).ofLp)).re ≤
        Real.exp (-β * t) * (star (x 0).ofLp ⬝ᵥ (P *ᵥ (x 0).ofLp)).re +
          GammaVal μStar wmax ℓg ρ μ / β := by
  have hPsym : (phiMat P).IsSymm := (isSymm_phiMat_iff P).mpr hP
  have hP_lo_real : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      0 ≤ @inner ℝ _ _ v (WithLp.toLp 2 (phiMat P *ᵥ v.ofLp)) := fun v ↦ by
    have h := hP_lo ((phiVec n).symm v)
    rw [← quatInner_mulVec_right, ← phiVec_inner, (phiVec n).apply_symm_apply, phiVec_mulVec,
      (phiVec n).apply_symm_apply] at h
    exact h
  have hP_hi_real : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 (phiMat P *ᵥ v.ofLp)) ≤ μStar * ‖v‖ ^ 2 := fun v ↦ by
    have h := hP_hi ((phiVec n).symm v)
    rw [← quatInner_mulVec_right, ← phiVec_inner, (phiVec n).apply_symm_apply, phiVec_mulVec,
      (phiVec n).apply_symm_apply, (phiVec n).symm.norm_map] at h
    exact h
  have hLMI_real : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 (((phiMat As)ᵀ * phiMat P + phiMat P * phiMat As +
        (μStar * (2 * ρ + μ) + (ρ - μ)) •
          (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (phiMat P *ᵥ v.ofLp)) := fun v ↦ by
    have h := hLMI v
    rw [← phiMat_def P, add_comm (phiMat P * phiMat As) ((phiMat As)ᵀ * phiMat P)] at h
    exact h
  let xR : ℝ → EuclideanSpace ℝ (Fin 4 × n) := fun τ ↦ phiVec n (x τ)
  let gR : EuclideanSpace ℝ (Fin 4 × n) → ℝ → EuclideanSpace ℝ (Fin 4 × n) :=
    fun v τ ↦ phiVec n (g ((phiVec n).symm v) τ)
  let wR : ℝ → EuclideanSpace ℝ (Fin 4 × n) := fun τ ↦ phiVec n (w τ)
  have hxR_cont : ContinuousOn xR (Set.Icc 0 T) :=
    (phiVec n).continuous.comp_continuousOn hcont
  have hxR_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt xR (WithLp.toLp 2 (phiMat As *ᵥ (xR t).ofLp) + gR (xR t) t + wR t) t := by
    intro t ht
    have hd : HasDerivAt xR
        (phiVec n (WithLp.toLp 2 (As *ᵥ (x t).ofLp) + g (x t) t + w t)) t :=
      (phiVec n).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t (hx t ht)
    have hrhs : phiVec n (WithLp.toLp 2 (As *ᵥ (x t).ofLp) + g (x t) t + w t) =
        WithLp.toLp 2 (phiMat As *ᵥ (xR t).ofLp) + gR (xR t) t + wR t := by
      simp only [xR, gR, wR, (phiVec n).symm_apply_apply, map_add, phiVec_mulVec]
    rwa [hrhs] at hd
  have hgR : ∀ t ∈ Set.Ioo 0 T, ‖gR (xR t) t‖ ≤ ρ * ‖xR t‖ + ℓg := fun t ht ↦ by
    simp only [gR, xR, (phiVec n).symm_apply_apply, (phiVec n).norm_map]
    exact hg t ht
  have hwR : ∀ t ∈ Set.Ioo 0 T, ‖wR t‖ ≤ wmax := fun t ht ↦ by
    simp only [wR, (phiVec n).norm_map]
    exact hw t ht
  have hres := beta_kyb_trajectory_bound_real hPsym hμStar hβ hμ hρ hT
    hP_lo_real hP_hi_real hLMI_real gR wR xR hxR_cont hxR_deriv hgR hwR
  intro t ht
  have hform : ∀ τ, @inner ℝ _ _ (xR τ) (WithLp.toLp 2 (phiMat P *ᵥ (xR τ).ofLp)) =
      (star (x τ).ofLp ⬝ᵥ (P *ᵥ (x τ).ofLp)).re := fun τ ↦ by
    rw [← quatInner_mulVec_right, ← phiVec_inner, phiVec_mulVec]
  simpa only [hform] using hres t ht

/-- Repaired reduced-manifold $\beta$-exponential stability theorem (`prop:beta_stability` +
Erratum 2): separates the LMI scaling bound $\mu_* = \lambda_{\max}(P^*)$ (satisfying
$0 \preceq P^* \preceq \mu_* I$) from the independent Young parameter
$\mu_Y \in (0, \rho_\delta^{\mathrm{eff}})$ (`rem:Cinfty_Gamma`), uses the sharp
back-projected disturbance bound $w_{\max} = c_B^2 c_G c_C c_{B^+} R_{\max}$
(`def:reduced_state`), and handles arbitrary time-dependent quasi-Lie brackets
$\mathcal{L}(x, y, t)$ and coboundary terms $d\omega_0(x, y, z, t)$. -/
theorem reduced_beta_stability {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (hB : Function.Injective B.mulVec) (hG : IsUnit (C * B))
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n)
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → ℝ → QuatVec n)
    (Anom : QuatVec n → Matrix n n ℍ) (As P : Matrix n n ℍ) (hP : P.IsHermitian)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (x : ℝ → QuatVec n)
    {C₂ Cnc MX εStar Lr cB cC cG β μStar μY T : ℝ}
    (hC₂ : 0 ≤ C₂) (hCnc : 0 ≤ Cnc) (hMX : 0 ≤ MX) (hε : 0 ≤ εStar) (hLr : 0 ≤ Lr)
    (hcB : opNormPhi B ≤ cB) (hcC : opNormPhi C ≤ cC)
    (hcG : opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ) ≤ cG)
    (hβ : 0 < β) (hμStar : 0 < μStar) (hμY : 0 < μY)
    (hρ : μY < effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX) (hT : 0 ≤ T)
    (hP_lo : ∀ y : QuatVec n, 0 ≤ (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re)
    (hP_hi : ∀ y : QuatVec n, (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re ≤ μStar * ‖y‖ ^ 2)
    (hLMI : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 ((P.quatToReal * phiMat As + (phiMat As)ᵀ * P.quatToReal +
        (μStar * (2 * effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX + μY) +
          (effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX - μY)) •
          (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (P.quatToReal *ᵥ v.ofLp)))
    (hjac : ∀ a b c t, ‖quatJacobi (fun u v ↦ L u v t) a b c‖ ≤ 6 * C₂ * ‖a‖ * ‖b‖ * ‖c‖)
    (hR₀ : ∀ t, ∀ a b c : QuatVec n,
      ‖quatJacobi (fun u v ↦ L u v t) a b c - dω₀ a b c t‖ ≤ Cnc * ‖a‖ * ‖b‖ * ‖c‖)
    (hAnom : ∀ y : QuatVec n, ‖WithLp.toLp 2 ((Anom y - As) *ᵥ y.ofLp)‖ ≤ Lr * ‖y‖ ^ 2)
    (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_in : ∀ t ∈ Set.Ioo 0 T, x t ∈ Metric.closedBall (0 : QuatVec n) MX)
    (hξ_in : ∀ t ∈ Set.Ioo 0 T, ∀ y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar)
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T,
      let R₀ := fun a b c ↦ quatJacobi (fun u v ↦ L u v t) a b c - dω₀ a b c t
      let wr := reducedDisturbance B (C * B) hG
        (WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar (x t) t).ofLp))
      HasDerivAt x (WithLp.toLp 2 (As *ᵥ (x t).ofLp) +
        (deltaProj B L ξStar (x t) t + reducedNonlinearTerm Anom As (x t)) + wr) t) :
    let ρEff := effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX
    let wmax := cB ^ 2 * cG * cC * cBplus B * Rmax Cnc MX εStar
    ∀ t ∈ Set.Icc 0 T,
      (star (x t).ofLp ⬝ᵥ (P *ᵥ (x t).ofLp)).re ≤
        Real.exp (-β * t) * (star (x 0).ofLp ⬝ᵥ (P *ᵥ (x 0).ofLp)).re +
          GammaVal μStar wmax (ellDeltaTight C₂ MX εStar) ρEff μY / β := by
  dsimp only
  let ρEff := effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX
  let g : QuatVec n → ℝ → QuatVec n :=
    fun y t ↦ deltaProj B L ξStar y t + reducedNonlinearTerm Anom As y
  let w : ℝ → QuatVec n := fun t ↦
    let R₀t := fun a b c ↦ quatJacobi (fun u v ↦ L u v t) a b c - dω₀ a b c t
    reducedDisturbance B (C * B) hG
      (WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀t ξStar (x t) t).ofLp))
  have hg : ∀ t ∈ Set.Ioo 0 T, ‖g (x t) t‖ ≤ ρEff * ‖x t‖ + ellDeltaTight C₂ MX εStar := by
    intro t ht
    have h1 := norm_deltaProj_add_reducedNonlinearTerm_le B hB L Anom As hC₂ hMX hε hLr
      hjac hAnom ξStar (hξ_in t ht) (hx_in t ht)
    have hℓ : 0 ≤ ellDeltaTight C₂ MX εStar := by
      rw [ellDeltaTight_def, deltaBarMax_def]
      positivity
    linarith
  have hw : ∀ t ∈ Set.Ioo 0 T, ‖w t‖ ≤ cB ^ 2 * cG * cC * cBplus B * Rmax Cnc MX εStar := by
    intro t ht
    exact norm_reducedDisturbance_RncB_le B C hG
      (fun a b c ↦ quatJacobi (fun u v ↦ L u v t) a b c - dω₀ a b c t)
      ξStar hcB hcC hcG hCnc hMX hε (hR₀ t) (hx_in t ht) (hξ_in t ht (x t))
  exact beta_kyb_trajectory_bound hP hμStar hβ hμY (sub_pos.mpr hρ) hT hP_lo hP_hi hLMI
    g w x hx_cont hx_deriv hg hw

/-- Shows that the paper's `prop:beta_stability` / `ass:lmi_feasibility` constraint
$\mu_{\mathrm{LMI}} = \lambda_{\max}(P^*) \in [1, \rho_\delta^{\mathrm{eff}})$ is infeasible on
the paper's own worked test system ($\rho_\delta^{\mathrm{eff}} = \tfrac{1617}{80000} < 1 \le
\lambda_{\max}(P^*)$), demonstrating why separating the Young parameter
$\mu_Y \in (0, \rho_\delta^{\mathrm{eff}})$ from $\mu_{\mathrm{LMI}} = \lambda_{\max}(P^*) \ge 1$
(`rem:Cinfty_Gamma`, `alg:lmi`) is essential. -/
theorem not_exists_muLMI_lt_rhoEff_testSystem :
    ¬ ∃ μLMI : ℝ, 1 ≤ μLMI ∧ μLMI < rhoDeltaTight (1 / 150) (1 / 10) (5 / 16) := by
  rintro ⟨μLMI, h1, h2⟩
  rw [rhoDeltaTight_def, rhoDelta_def] at h2
  linarith

/-- **Source Erratum 3 Counterexample** (`lem:normal_As_monotonicity`):
The lemma statement prints
$\beta^*(\mu) = -\frac{2\alpha_s - \rho_\delta^{\mathrm{eff}} \mu}{\tau(\mu)}$, whereas the proof
derives $\beta + \rho_\delta^{\mathrm{eff}} \mu / \tau < 2\alpha_s$, i.e.
$\beta < 2\alpha_s - \rho_\delta^{\mathrm{eff}} \mu / \tau$ (matching
$(2\alpha_s - \rho_\delta^{\mathrm{eff}} \mu) / \tau$ only at $\tau = 1$).
On the test system ($\alpha_s = 1$, $\rho_\delta^{\mathrm{eff}} = \tfrac{1617}{80000}$,
$\tau = 1$, $\mu = 1$), the printed formula gives $-\tfrac{158383}{80000} < 0$, violating
$\beta^* > 0$. -/
theorem normal_As_betaStar_neg_witness :
    let αs : ℝ := 1
    let ρEff : ℝ := 1617 / 80000
    let μ : ℝ := 1
    let τ : ℝ := 1
    (-((2 * αs - ρEff * μ) / τ) < 0) ∧ (0 < (2 * αs - ρEff * μ) / τ) := by
  norm_num

/-- **Source Erratum 4 Counterexample** (`rem:lmi_simplified`, `rem:lmi_feasibility_corrected`):
Contrary to the claim that the simplified LMI
$\Phi(A_s)^{\mathsf{T}} P + P \Phi(A_s) + \rho_\delta^{\mathrm{eff}} \mu I \prec -\beta P$ is a
*conservative approximation* of the rigorous KYB LMI
$\Phi(A_s)^{\mathsf{T}} P + P \Phi(A_s) + [\mu (2\rho_\delta^{\mathrm{eff}} + \mu_Y) +
(\rho_\delta^{\mathrm{eff}} - \mu_Y)] I \preceq -\beta P$, it is actually strictly
*weaker* (less conservative) whenever $\mu \ge 1$ and $\mu_Y \in (0, \rho_\delta^{\mathrm{eff}})$:
on $\mathbb{H}^1$ with $A_s = -I$, $\alpha_s = 1$, $\rho_\delta^{\mathrm{eff}} = \tfrac{3}{4}$,
$P = I$ ($\mu = 1$), $\mu_Y = \tfrac{3}{8}$, and $\beta = 1$, the simplified condition
$\beta + \rho_\delta^{\mathrm{eff}} \mu = \tfrac{7}{4} < 2 = 2\alpha_s$ holds strictly, whereas
the rigorous KYB LMI requires $\beta + [\mu(2\rho + \mu_Y) + (\rho - \mu_Y)] = \tfrac{13}{4} > 2$
and fails at $P = I$. -/
theorem simplified_lmi_not_sufficient_for_kyb :
    let As : Matrix (Fin 1) (Fin 1) ℍ := (-1 : ℝ) • 1
    let P : Matrix (Fin 1) (Fin 1) ℍ := 1
    let ρEff : ℝ := 3 / 4
    let μ : ℝ := 1
    let μY : ℝ := 3 / 8
    let β : ℝ := 1
    (∀ v : EuclideanSpace ℝ (Fin 4 × Fin 1), v ≠ 0 →
      @inner ℝ _ _ v (WithLp.toLp 2 ((P.quatToReal * phiMat As + (phiMat As)ᵀ * P.quatToReal +
        (ρEff * μ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ)) *ᵥ v.ofLp)) <
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (P.quatToReal *ᵥ v.ofLp))) ∧
    ¬ (∀ v : EuclideanSpace ℝ (Fin 4 × Fin 1),
      @inner ℝ _ _ v (WithLp.toLp 2 ((P.quatToReal * phiMat As + (phiMat As)ᵀ * P.quatToReal +
        (μ * (2 * ρEff + μY) + (ρEff - μY)) •
          (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ)) *ᵥ v.ofLp)) ≤
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (P.quatToReal *ᵥ v.ofLp))) := by
  intro As P ρEff μ μY β
  have hP1 : P.quatToReal = (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
    change phiMat (1 : Matrix (Fin 1) (Fin 1) ℍ) = 1
    exact phiMat_one
  have hAs1 : phiMat As = (-1 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
    change phiMat ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℍ)) = _
    rw [phiMat_smul, phiMat_one]
  have hsym : P.quatToReal * phiMat As + (phiMat As)ᵀ * P.quatToReal =
      (-2 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
    rw [hP1, hAs1, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
      ← two_smul ℝ, smul_smul]
    norm_num
  constructor
  · intro v hv
    have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hlhs : @inner ℝ _ _ v (WithLp.toLp 2 ((P.quatToReal * phiMat As +
        (phiMat As)ᵀ * P.quatToReal +
        (ρEff * μ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ)) *ᵥ v.ofLp)) =
        (-2 + ρEff * μ) * ‖v‖ ^ 2 := by
      rw [hsym, ← add_smul, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul,
        inner_smul_right, real_inner_self_eq_norm_sq]
    have hrhs : -β * @inner ℝ _ _ v (WithLp.toLp 2 (P.quatToReal *ᵥ v.ofLp)) =
        -β * ‖v‖ ^ 2 := by
      rw [hP1, Matrix.one_mulVec]
      change -β * @inner ℝ (EuclideanSpace ℝ (Fin 4 × Fin 1)) _ v v = _
      rw [real_inner_self_eq_norm_sq]
    rw [hlhs, hrhs]
    dsimp only [ρEff, μ, β]
    nlinarith
  · intro hrig
    let e : EuclideanSpace ℝ (Fin 4 × Fin 1) :=
      WithLp.toLp 2 (fun q : Fin 4 × Fin 1 ↦ if q = (0, 0) then (1 : ℝ) else 0)
    have he_norm : ‖e‖ ^ 2 = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [e]
    have hbot := hrig e
    have hlhs : @inner ℝ _ _ e (WithLp.toLp 2 ((P.quatToReal * phiMat As +
        (phiMat As)ᵀ * P.quatToReal +
        (μ * (2 * ρEff + μY) + (ρEff - μY)) •
          (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ)) *ᵥ e.ofLp)) =
        (-2 + (μ * (2 * ρEff + μY) + (ρEff - μY))) * ‖e‖ ^ 2 := by
      rw [hsym, ← add_smul, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul,
        inner_smul_right, real_inner_self_eq_norm_sq]
    have hrhs : -β * @inner ℝ _ _ e (WithLp.toLp 2 (P.quatToReal *ᵥ e.ofLp)) =
        -β * ‖e‖ ^ 2 := by
      rw [hP1, Matrix.one_mulVec]
      change -β * @inner ℝ (EuclideanSpace ℝ (Fin 4 × Fin 1)) _ e e = _
      rw [real_inner_self_eq_norm_sq]
    rw [hlhs, hrhs, he_norm] at hbot
    dsimp [ρEff, μ, μY, β] at hbot
    norm_num at hbot

/-- Spectral-abscissa dissipation bound for a normal Hurwitz matrix (`lem:normal_As_monotonicity`):
if $M \in \mathbb{R}^{N \times N}$ is normal ($M^{\mathsf{T}} M = M M^{\mathsf{T}}$) and every
complex eigenvalue $\lambda \in \mathbb{C}$ of $M$ satisfies $\mathrm{Re}(\lambda) \le -\alpha_s$,
then $M^{\mathsf{T}} + M \preceq -2\alpha_s I$, i.e.,
$v^{\mathsf{T}} (M^{\mathsf{T}} + M) v \le -2\alpha_s \|v\|^2$ for all $v \in \mathbb{R}^N$. -/
theorem symm_add_transpose_le_of_normal_spectralAbscissa {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (hM : Mᵀ * M = M * Mᵀ) {αs : ℝ}
    (hspec : ∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) lam →
      lam.re ≤ -αs) :
    ∀ v : EuclideanSpace ℝ N,
      @inner ℝ _ _ v (WithLp.toLp 2 ((Mᵀ + M) *ᵥ v.ofLp)) ≤ -2 * αs * ‖v‖ ^ 2 := by
  classical
  let S : Matrix N N ℝ := Mᵀ + M
  have hS_herm : S.IsHermitian := by
    ext i j
    simp [S, add_comm]
  let SC : Matrix N N ℂ := S.map Complex.ofReal
  let MC : Matrix N N ℂ := M.map Complex.ofReal
  let MTC : Matrix N N ℂ := Mᵀ.map Complex.ofReal
  have hMC_normal : MTC * MC = MC * MTC := by
    have h1 : MTC * MC = (Mᵀ * M).map Complex.ofReal := by
      ext i j
      simp [MTC, MC, Matrix.mul_apply]
    have h2 : MC * MTC = (M * Mᵀ).map Complex.ofReal := by
      ext i j
      simp [MTC, MC, Matrix.mul_apply]
    rw [h1, h2, hM]
  have hSC_eq : SC = MTC + MC := by
    ext i j
    simp [SC, MTC, MC, S]
  have hSC_comm_MC : SC * MC = MC * SC := by
    rw [hSC_eq, add_mul, mul_add, hMC_normal, add_comm]
  have heig_le : ∀ i : N, hS_herm.eigenvalues i ≤ -2 * αs := by
    intro i
    let μ : ℝ := hS_herm.eigenvalues i
    let w : N → ℝ := (hS_herm.eigenvectorBasis i).ofLp
    have hw_ne : w ≠ 0 := by
      intro h0
      have hn := (hS_herm.eigenvectorBasis.orthonormal.1 i)
      have hw_zero : hS_herm.eigenvectorBasis i = 0 := by
        ext j; exact congr_fun h0 j
      rw [hw_zero, norm_zero] at hn
      exact zero_ne_one hn
    have hSw : S *ᵥ w = μ • w := hS_herm.mulVec_eigenvectorBasis i
    let wC : N → ℂ := fun j ↦ (w j : ℂ)
    have hwC_ne : wC ≠ 0 := by
      intro h0
      apply hw_ne
      ext j
      exact Complex.ofReal_injective (congr_fun h0 j)
    have hSC_wC : SC *ᵥ wC = (μ : ℂ) • wC := by
      ext j
      have hj := congr_fun hSw j
      simpa [SC, wC, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal hj
    let E := Module.End.eigenspace (Matrix.toLin' SC) (μ : ℂ)
    have hwC_mem : wC ∈ E := by
      rw [Module.End.mem_eigenspace_iff]
      simpa [Matrix.toLin'_apply] using hSC_wC
    have hE_ne : E ≠ ⊥ := fun hbot ↦ hwC_ne (by simpa [hbot] using hwC_mem)
    have hE_inv : ∀ u ∈ E, Matrix.toLin' MC u ∈ E := by
      intro u hu
      rw [Module.End.mem_eigenspace_iff] at hu ⊢
      have hcomm : SC *ᵥ (MC *ᵥ u) = MC *ᵥ (SC *ᵥ u) := by
        rw [Matrix.mulVec_mulVec, hSC_comm_MC, ← Matrix.mulVec_mulVec]
      change Matrix.toLin' SC (Matrix.toLin' MC u) = (μ : ℂ) • (Matrix.toLin' MC u)
      change Matrix.toLin' SC u = (μ : ℂ) • u at hu
      simp only [Matrix.toLin'_apply] at hu ⊢
      rw [hcomm, hu, Matrix.mulVec_smul]
    let fE : Module.End ℂ E := (Matrix.toLin' MC).restrict hE_inv
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE_ne
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue fE
    obtain ⟨uE, huE_eig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hlam
    let u : N → ℂ := uE.1
    have hu_ne : u ≠ 0 := by
      intro h0
      apply huE_eig.2
      ext j
      exact congr_fun h0 j
    have hu_E : u ∈ E := uE.2
    have hMC_u : MC *ᵥ u = lam • u := by
      have h1 := huE_eig.apply_eq_smul
      simpa [fE, u, Subtype.ext_iff, Matrix.toLin'_apply] using congrArg Subtype.val h1
    have hlam_eig : Module.End.HasEigenvalue (Matrix.toLin' MC) lam :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hMC_u), hu_ne⟩
    have hSC_u : SC *ᵥ u = (μ : ℂ) • u := by
      rw [Module.End.mem_eigenspace_iff] at hu_E
      simpa [Matrix.toLin'_apply] using hu_E
    have hMTC_u : star u ⬝ᵥ (MTC *ᵥ u) = star lam * (star u ⬝ᵥ u) := by
      have hT : MTC = MCᴴ := by
        ext a b
        simp [MTC, MC, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hT, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hMC_u, star_smul, smul_dotProduct,
        smul_eq_mul]
    have hMC_dot : star u ⬝ᵥ (MC *ᵥ u) = lam * (star u ⬝ᵥ u) := by
      rw [hMC_u, dotProduct_smul, smul_eq_mul]
    have hSC_dot : star u ⬝ᵥ (SC *ᵥ u) = (μ : ℂ) * (star u ⬝ᵥ u) := by
      rw [hSC_u, dotProduct_smul, smul_eq_mul]
    have hSC_split : star u ⬝ᵥ (SC *ᵥ u) =
        star u ⬝ᵥ (MTC *ᵥ u) + star u ⬝ᵥ (MC *ᵥ u) := by
      rw [hSC_eq, Matrix.add_mulVec, dotProduct_add]
    have hsum : (μ : ℂ) * (star u ⬝ᵥ u) = (star lam + lam) * (star u ⬝ᵥ u) := by
      rw [← hSC_dot, hSC_split, hMTC_u, hMC_dot, add_mul]
    have hnorm_pos : (0 : ℝ) < (star u ⬝ᵥ u).re := by
      obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := Function.ne_iff.mp hu_ne
      have hk_pos : 0 < Complex.normSq (u k) := Complex.normSq_pos.mpr hk
      have hle : Complex.normSq (u k) ≤ ∑ j : N, Complex.normSq (u j) :=
        Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ k)
      have hre : (star u ⬝ᵥ u).re = ∑ j : N, Complex.normSq (u j) := by
        simp [dotProduct, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      linarith
    have hre_eq : μ = 2 * lam.re := by
      have him : (star u ⬝ᵥ u).im = 0 := by
        simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def,
          Complex.mul_im, Complex.conj_re, Complex.conj_im]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        ring
      have hsum_re := congrArg Complex.re hsum
      simp only [Complex.star_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.conj_re, him, mul_zero, sub_zero] at hsum_re
      nlinarith
    have hlam_re := hspec lam hlam_eig
    linarith
  intro v
  have hspec_v : @inner ℝ _ _ v (WithLp.toLp 2 (S *ᵥ v.ofLp)) =
      ∑ i : N, hS_herm.eigenvalues i *
        (@inner ℝ (EuclideanSpace ℝ N) _ (hS_herm.eigenvectorBasis i) v) ^ 2 := by
    have hrepr := hS_herm.eigenvectorBasis.sum_repr' v
    have hmul : S *ᵥ v.ofLp =
        ∑ i : N, (@inner ℝ (EuclideanSpace ℝ N) _ (hS_herm.eigenvectorBasis i) v) •
          (S *ᵥ (hS_herm.eigenvectorBasis i).ofLp) := by
      have hv_sum : v.ofLp =
          ∑ i : N, (@inner ℝ (EuclideanSpace ℝ N) _ (hS_herm.eigenvectorBasis i) v) •
            (hS_herm.eigenvectorBasis i).ofLp := by
        simpa using congrArg WithLp.ofLp hrepr.symm
      conv_lhs => rw [hv_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul]
    have htoLp : WithLp.toLp 2 (S *ᵥ v.ofLp) =
        ∑ i : N, (hS_herm.eigenvalues i *
          @inner ℝ (EuclideanSpace ℝ N) _ (hS_herm.eigenvectorBasis i) v) •
            (hS_herm.eigenvectorBasis i) := by
      ext j : 1
      have hj := congr_fun hmul j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      have hmv : ∀ i : N, (S *ᵥ (hS_herm.eigenvectorBasis i).ofLp) j =
          hS_herm.eigenvalues i * (hS_herm.eigenvectorBasis i) j := fun i ↦ by
        have := congr_fun (hS_herm.mulVec_eigenvectorBasis i) j
        simpa [Pi.smul_apply, smul_eq_mul] using this
      change (S *ᵥ v.ofLp) j = _
      rw [hj]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmv i]
      ring
    rw [htoLp, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm v (hS_herm.eigenvectorBasis i)]
    ring
  have hparseval : ∑ i : N,
      (@inner ℝ (EuclideanSpace ℝ N) _ (hS_herm.eigenvectorBasis i) v) ^ 2 = ‖v‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using hS_herm.eigenvectorBasis.sum_sq_norm_inner_right v
  rw [hspec_v, ← hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (heig_le i) (sq_nonneg _)

/-- Closed-form LMI solution for normal Hurwitz $A_s$ (`lem:normal_As_monotonicity` repaired for
the rigorous KYB LMI `eq:lmi_appendix`): if $\Phi(A_s)$ is normal with spectral abscissa $\alpha_s$
(every complex eigenvalue $\lambda$ satisfies $\mathrm{Re}(\lambda) \le -\alpha_s$), then
$P^*(\mu) = \tau I$ satisfies the rigorous KYB LMI with rate
$0 < \beta \le 2\alpha_s - \Theta(\mu, \mu_Y) / \tau$, where
$\Theta(\mu, \mu_Y) :=
  \mu(2\rho_\delta^{\mathrm{eff}} + \mu_Y) + (\rho_\delta^{\mathrm{eff}} - \mu_Y)$
and $\lambda_{\max}(\tau I) = \tau$ is trivially non-increasing. -/
theorem normal_As_closed_form_rigorous {n : Type*} [Fintype n] [DecidableEq n]
    {As : Matrix n n ℍ} (hnorm : (phiMat As)ᵀ * phiMat As = phiMat As * (phiMat As)ᵀ)
    {αs ρEff μ μY τ β : ℝ} (hτ : 0 < τ)
    (hspec : ∀ lam : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' ((phiMat As).map Complex.ofReal)) lam →
      lam.re ≤ -αs)
    (hβ_le : τ * β ≤ 2 * τ * αs - (μ * (2 * ρEff + μY) + (ρEff - μY))) :
    let P : Matrix n n ℍ := τ • (1 : Matrix n n ℍ)
    ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 ((P.quatToReal * phiMat As + (phiMat As)ᵀ * P.quatToReal +
        (μ * (2 * ρEff + μY) + (ρEff - μY)) •
          (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
        -β * @inner ℝ _ _ v (WithLp.toLp 2 (P.quatToReal *ᵥ v.ofLp)) := by
  intro P v
  have hP_real : P.quatToReal = τ • (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ) := by
    change phiMat (τ • (1 : Matrix n n ℍ)) = _
    rw [phiMat_smul, phiMat_one]
  have hadd : P.quatToReal * phiMat As + (phiMat As)ᵀ * P.quatToReal =
      τ • ((phiMat As)ᵀ + phiMat As) := by
    rw [hP_real, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add,
      add_comm]
  have hsym := symm_add_transpose_le_of_normal_spectralAbscissa hnorm hspec v
  have hP_inner : @inner ℝ _ _ v (WithLp.toLp 2 (P.quatToReal *ᵥ v.ofLp)) = τ * ‖v‖ ^ 2 := by
    rw [hP_real, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hL : @inner ℝ _ _ v (WithLp.toLp 2 ((P.quatToReal * phiMat As +
      (phiMat As)ᵀ * P.quatToReal +
      (μ * (2 * ρEff + μY) + (ρEff - μY)) •
        (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) =
      τ * @inner ℝ _ _ v (WithLp.toLp 2 (((phiMat As)ᵀ + phiMat As) *ᵥ v.ofLp)) +
        (μ * (2 * ρEff + μY) + (ρEff - μY)) * ‖v‖ ^ 2 := by
    rw [hadd, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsplit : WithLp.toLp 2 (τ • (((phiMat As)ᵀ + phiMat As) *ᵥ v.ofLp) +
        (μ * (2 * ρEff + μY) + (ρEff - μY)) • v.ofLp) =
        τ • WithLp.toLp 2 (((phiMat As)ᵀ + phiMat As) *ᵥ v.ofLp) +
          (μ * (2 * ρEff + μY) + (ρEff - μY)) • v := rfl
    rw [hsplit, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hL, hP_inner]
  have h1 : τ * @inner ℝ _ _ v (WithLp.toLp 2 (((phiMat As)ᵀ + phiMat As) *ᵥ v.ofLp)) ≤
      τ * (-2 * αs * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hsym hτ.le
  have h2 : (-2 * τ * αs + (μ * (2 * ρEff + μY) + (ρEff - μY))) * ‖v‖ ^ 2 ≤
      (-β * τ) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

end ReducedDisturbanceAndLMI

end Papers.arxiv_2605_28385

