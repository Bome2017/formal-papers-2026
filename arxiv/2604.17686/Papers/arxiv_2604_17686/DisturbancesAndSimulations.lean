module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijeth Hebbar, Spencer Hutchinson,
   Mahnoosh Alizadeh, and Cédric Langbort, "Steady-state Based Approach to Online Non-stochastic
   Control", arXiv:2604.17686v1, https://arxiv.org/abs/2604.17686. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_17686.MainRegret

/-!
# Non-Zero Disturbance Superposition, Finite-Bank Oracle, and Simulation System

This module formalizes the extension to non-zero adversarial disturbances via nominal/disturbance
state decomposition, the finite-bank approximate minimization oracle over $\mathcal{Z}$, and the
concrete $3 \times 3$ / $3 \times 2$ LTI benchmark system of `arXiv:2604.17686v1` (Section V and
Appendix A).

## Main declarations

* `decoupledAffineInput`, `disturbanceTrajectory`, `ltiRollout_decoupled_eq_add`,
  `norm_disturbanceTrajectory_le`: decoupled affine control law
  $u_t = -K^{n_t} \bar x_t - K_0 x^d_t + v^{n_t}$, exact superposition $x_t = \bar x_t + x^d_t$,
  and uniform disturbance-state bound $\kappa (1 - \gamma)^t \|x^d_0\| + (\kappa / \gamma) W$.
* `translatedCost`, `cost_eq_translatedCost`, `translatedCost_lipschitz_of_gradient_bound`:
  translated stage cost $g_t(\bar x) = f_t(\bar x + x^d_t)$, stage-cost invariance
  $f_t(x_t) = g_t(\bar x_t)$, and Lipschitz transfer onto closed Euclidean balls.
* `isApproxMinOn_biUnion_of_finiteBank`: finite-bank approximate optimization oracle reduction
  over $\bigcup_{j \in I} \mathcal{X}(K_j)$ from $\varepsilon$-approximate minimizers on each
  convex set $\mathcal{X}(K_j)$.
* `simA`, `simB`, `isStronglyStabilizing_simA_simB_zero`, `sim_intended_domain_nonvacuous`,
  `not_convex_closedLoopSteadyStates_witness`: concrete $3 \times 3$ / $3 \times 2$ LTI system
  from Section V, joint intended-domain inhabitation check for Theorem 8, non-convexity witness
  for $\mathcal{Z}$ (Remark 1), and sharp constant/discrepancy witnesses
  (`integral_inner_sub_expVecMeasure_eq_two_mul_witness`, `batchCost_lipschitz_requires_H_witness`,
  `batched_ftpl_stability_requires_H_witness`, `gradient_bound_lipschitz_requires_barD_witness`).

## Source correspondence

* Appendix A, Eq. (9) (`root.tex:508-522`, `arXiv:2604.17686v1`): `decoupledAffineInput`,
  `disturbanceTrajectory`, `ltiRollout_decoupled_eq_add`, `norm_disturbanceTrajectory_le`,
  `translatedCost`, `cost_eq_translatedCost`, `translatedCost_lipschitz_of_gradient_bound`.
* Section II, Remark 1 (`root.tex:272-274`, `arXiv:2604.17686v1`):
  `not_convex_closedLoopSteadyStates_witness`.
* Section V (`root.tex:443-496`, `arXiv:2604.17686v1`):
  `isApproxMinOn_biUnion_of_finiteBank`, `simA`, `simB`, `isStronglyStabilizing_simA_simB_zero`,
  `sim_intended_domain_nonvacuous`.

## Formalization Notes

* Includes compiling counterexample witnesses for Lemma 11, Eq. (10) (`root.tex:545-558`),
  Appendix C Term $(A)$ (`root.tex:625, 637-639`), and Assumption 5 vs. Appendix C Lipschitz
  scaling (`root.tex:293-296, 644-647`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_17686

open scoped Matrix.Norms.L2Operator

/-! ### Non-zero disturbance superposition and translated stage costs (Appendix A) -/

section Disturbances

variable {N M : ℕ}

/-- Decoupled affine control law $u_t = -K^{\lfloor t / H \rfloor} \bar x_t - K_0 x^d_t +
v^{\lfloor t / H \rfloor}$ (Appendix A, Eq. (9)) combining a batched nominal feedback
gain $K^{n_t}$ with a fixed strongly stabilizing disturbance-rejection gain $K_0$. -/
noncomputable def decoupledAffineInput (H : ℕ) (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ)
    (vseq : ℕ → EuclideanSpace ℝ (Fin M)) (K₀ : Matrix (Fin M) (Fin N) ℝ)
    (xBar xDist : EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin M) :=
  -Matrix.toEuclideanLin (Kseq (batchIdx H t)) xBar - Matrix.toEuclideanLin K₀ xDist +
    vseq (batchIdx H t)

/-- Disturbance-driven state component $x^d_{t+1} = (A - B K_0) x^d_t + w_t$ evolving under the
fixed closed-loop matrix $A - B K_0$. -/
@[expose] noncomputable def disturbanceTrajectory (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (K₀ : Matrix (Fin M) (Fin N) ℝ)
    (xDist₀ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N) :=
  Nat.rec xDist₀ fun t xd ↦ ltiStep A B xd (-Matrix.toEuclideanLin K₀ xd) (w t)

@[simp, grind =]
lemma disturbanceTrajectory_zero (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (K₀ : Matrix (Fin M) (Fin N) ℝ) (xDist₀ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    disturbanceTrajectory A B K₀ xDist₀ w 0 = xDist₀ :=
  rfl

@[simp, grind =]
lemma disturbanceTrajectory_succ (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (K₀ : Matrix (Fin M) (Fin N) ℝ) (xDist₀ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    disturbanceTrajectory A B K₀ xDist₀ w (t + 1) =
      ltiStep A B (disturbanceTrajectory A B K₀ xDist₀ w t)
        (-Matrix.toEuclideanLin K₀ (disturbanceTrajectory A B K₀ xDist₀ w t)) (w t) :=
  rfl

/-- Exact state superposition (Appendix A): under the decoupled affine input
$u_t = -K^{n_t} \bar x_t - K_0 x^d_t + v^{n_t}$, the perturbed LTI rollout from
$x_0 = \bar x_0 + x^d_0$ splits identically as $x_t = \bar x_t + x^d_t$. -/
theorem ltiRollout_decoupled_eq_add (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (H : ℕ) (xBar₀ xDist₀ : EuclideanSpace ℝ (Fin N)) (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ)
    (vseq : ℕ → EuclideanSpace ℝ (Fin M)) (K₀ : Matrix (Fin M) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ltiRollout A B (xBar₀ + xDist₀)
        (fun s ↦ decoupledAffineInput H Kseq vseq K₀
          (batchedNominalTrajectory A B H xBar₀ Kseq vseq s)
          (disturbanceTrajectory A B K₀ xDist₀ w s) s) w t =
      batchedNominalTrajectory A B H xBar₀ Kseq vseq t +
        disturbanceTrajectory A B K₀ xDist₀ w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ltiRollout_succ, ih, batchedNominalTrajectory_succ, disturbanceTrajectory_succ,
      ltiStep_def, nominalStep_def, ltiStep_def, decoupledAffineInput, batchedAffineInput_def]
    simp only [map_add, map_sub, map_neg]
    abel

private theorem toEuclideanLin_mul_apply_dist {P Q R : ℕ} (G : Matrix (Fin P) (Fin Q) ℝ)
    (F : Matrix (Fin Q) (Fin R) ℝ) (x : EuclideanSpace ℝ (Fin R)) :
    Matrix.toEuclideanLin (G * F) x = Matrix.toEuclideanLin G (Matrix.toEuclideanLin F x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_apply_dist (x : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) x = x := by
  ext i
  simp

private theorem norm_toEuclideanLin_le_dist {P Q : ℕ} (G : Matrix (Fin P) (Fin Q) ℝ)
    (x : EuclideanSpace ℝ (Fin Q)) :
    ‖Matrix.toEuclideanLin G x‖ ≤ ‖G‖ * ‖x‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin P) (n := Fin Q)).trans
    LinearMap.toContinuousLinearMap G).le_opNorm x

/-- Explicit expansion of the disturbance-driven state trajectory:
$x^d_t = (A - B K_0)^t x^d_0 + \sum_{s=0}^{t-1} (A - B K_0)^{t - 1 - s} w_s$. -/
theorem disturbanceTrajectory_eq (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (K₀ : Matrix (Fin M) (Fin N) ℝ) (xDist₀ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    disturbanceTrajectory A B K₀ xDist₀ w t =
      Matrix.toEuclideanLin ((A - B * K₀) ^ t) xDist₀ +
        ∑ s ∈ Finset.range t, Matrix.toEuclideanLin ((A - B * K₀) ^ (t - 1 - s)) (w s) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hstep : disturbanceTrajectory A B K₀ xDist₀ w (t + 1) =
        Matrix.toEuclideanLin (A - B * K₀) (disturbanceTrajectory A B K₀ xDist₀ w t) + w t := by
      rw [disturbanceTrajectory_succ, ltiStep_eq_nominalStep_add]
      simpa using nominalStep_affine_feedback A B K₀ (disturbanceTrajectory A B K₀ xDist₀ w t) 0
    have hzero_exp : t + 1 - 1 - t = 0 := by omega
    rw [hstep, ih, map_add, ← toEuclideanLin_mul_apply_dist, ← pow_succ',
      Finset.sum_range_succ, hzero_exp, pow_zero, toEuclideanLin_one_apply_dist, ← add_assoc]
    congr 1
    rw [map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun s hs ↦ ?_)
    have hs_lt : s < t := Finset.mem_range.mp hs
    have hexp : t + 1 - 1 - s = (t - 1 - s) + 1 := by omega
    rw [← toEuclideanLin_mul_apply_dist, ← pow_succ', hexp]

/-- Uniform boundedness of the disturbance-driven state component (Appendix A):
when $K_0$ is $(\gamma, \kappa)$-strongly stabilizing and $\|w_t\| \le W$ for all $t$,
$\|x^d_t\| \le \kappa (1 - \gamma)^t \|x^d_0\| + (\kappa / \gamma) W$ for all $t \in \mathbb{N}$. -/
theorem norm_disturbanceTrajectory_le {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ W : ℝ} (hW : 0 ≤ W)
    {K₀ : Matrix (Fin M) (Fin N) ℝ} (hK₀ : IsStronglyStabilizing A B γ κ K₀)
    (xDist₀ : EuclideanSpace ℝ (Fin N)) {w : ℕ → EuclideanSpace ℝ (Fin N)}
    (hw : ∀ t, ‖w t‖ ≤ W) (t : ℕ) :
    ‖disturbanceTrajectory A B K₀ xDist₀ w t‖ ≤
      κ * (1 - γ) ^ t * ‖xDist₀‖ + (κ / γ) * W := by
  have hγ0 : 0 < γ := hK₀.gamma_pos
  have hγ1 : γ ≤ 1 := hK₀.gamma_le_one
  have hκ0 : 0 ≤ κ := hK₀.kappa_nonneg
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hgeom : ∑ s ∈ Finset.range t, (1 - γ) ^ (t - 1 - s) ≤ 1 / γ := by
    have hrev : ∑ s ∈ Finset.range t, (1 - γ) ^ (t - 1 - s) =
        ∑ k ∈ Finset.range t, (1 - γ) ^ k := Finset.sum_range_reflect (fun k ↦ (1 - γ) ^ k) t
    rw [hrev]
    have hsub : 1 - (1 - γ) = γ := by ring
    simpa [hsub] using sum_pow_le_inv_one_sub h1γ (by linarith) t
  rw [disturbanceTrajectory_eq]
  calc
    ‖Matrix.toEuclideanLin ((A - B * K₀) ^ t) xDist₀ +
        ∑ s ∈ Finset.range t, Matrix.toEuclideanLin ((A - B * K₀) ^ (t - 1 - s)) (w s)‖
        ≤ ‖Matrix.toEuclideanLin ((A - B * K₀) ^ t) xDist₀‖ +
            ‖∑ s ∈ Finset.range t, Matrix.toEuclideanLin ((A - B * K₀) ^ (t - 1 - s)) (w s)‖ :=
          norm_add_le _ _
    _ ≤ ‖(A - B * K₀) ^ t‖ * ‖xDist₀‖ +
          ∑ s ∈ Finset.range t, ‖Matrix.toEuclideanLin ((A - B * K₀) ^ (t - 1 - s)) (w s)‖ :=
          add_le_add (norm_toEuclideanLin_le_dist _ _) (norm_sum_le _ _)
    _ ≤ (κ * (1 - γ) ^ t) * ‖xDist₀‖ +
          ∑ s ∈ Finset.range t, (κ * W) * (1 - γ) ^ (t - 1 - s) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right (hK₀.norm_closedLoop_pow_le t) (norm_nonneg _))
            (Finset.sum_le_sum fun s _ ↦ ?_)
          calc
            ‖Matrix.toEuclideanLin ((A - B * K₀) ^ (t - 1 - s)) (w s)‖
                ≤ ‖(A - B * K₀) ^ (t - 1 - s)‖ * ‖w s‖ := norm_toEuclideanLin_le_dist _ _
            _ ≤ (κ * (1 - γ) ^ (t - 1 - s)) * W :=
                  mul_le_mul (hK₀.norm_closedLoop_pow_le _) (hw s) (norm_nonneg _)
                    (mul_nonneg hκ0 (pow_nonneg h1γ _))
            _ = (κ * W) * (1 - γ) ^ (t - 1 - s) := by ring
    _ = κ * (1 - γ) ^ t * ‖xDist₀‖ + (κ * W) * ∑ s ∈ Finset.range t, (1 - γ) ^ (t - 1 - s) := by
          rw [← Finset.mul_sum]
    _ ≤ κ * (1 - γ) ^ t * ‖xDist₀‖ + (κ * W) * (1 / γ) := by
          gcongr
    _ = κ * (1 - γ) ^ t * ‖xDist₀‖ + (κ / γ) * W := by ring

/-- Translated stage cost $g_t(\bar x) = f_t(\bar x + x^d_t)$ (Appendix A). -/
@[expose] def translatedCost (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (xDist : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) (xBar : EuclideanSpace ℝ (Fin N)) : ℝ :=
  f t (xBar + xDist t)

@[simp, grind =]
lemma translatedCost_apply (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (xDist : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) (xBar : EuclideanSpace ℝ (Fin N)) :
    translatedCost f xDist t xBar = f t (xBar + xDist t) :=
  rfl

/-- Stage-cost invariance $f_t(\bar x_t + x^d_t) = g_t(\bar x_t)$ under the state decomposition
(Appendix A). -/
theorem cost_eq_translatedCost (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (xBar xDist : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    f t (xBar t + xDist t) = translatedCost f xDist t (xBar t) :=
  rfl

/-- Smoothness/Lipschitz transfer for translated stage costs: if $\|\nabla f_t(x)\| \le L D'$ on
$\overline{B}(0, D')$ and $\|x^d_t\| \le D_d$ with $D + D_d \le D'$, then $g_t(\bar x) =
f_t(\bar x + x^d_t)$ is $(L D')$-Lipschitz on $\overline{B}(0, D)$. -/
theorem translatedCost_lipschitz_of_gradient_bound {L D D_d D' : ℝ} (hsum : D + D_d ≤ D')
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ t, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D',
      DifferentiableAt ℝ (f t) x ∧ ‖gradient (f t) x‖ ≤ L * D')
    {xDist : ℕ → EuclideanSpace ℝ (Fin N)} (hxDist : ∀ t, ‖xDist t‖ ≤ D_d) (t : ℕ)
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D) :
    |translatedCost f xDist t x - translatedCost f xDist t y| ≤ (L * D') * ‖x - y‖ := by
  have hx' : x + xDist t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D' := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    calc
      ‖x + xDist t‖ ≤ ‖x‖ + ‖xDist t‖ := norm_add_le _ _
      _ ≤ D + D_d := add_le_add hx (hxDist t)
      _ ≤ D' := hsum
  have hy' : y + xDist t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D' := by
    rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    calc
      ‖y + xDist t‖ ≤ ‖y‖ + ‖xDist t‖ := norm_add_le _ _
      _ ≤ D + D_d := add_le_add hy (hxDist t)
      _ ≤ D' := hsum
  simpa [translatedCost, add_sub_add_right_eq_sub] using
    abs_sub_le_of_gradient_bound_closedBall (hf t) hx' hy'

end Disturbances

/-! ### Finite-bank approximate minimization oracle (Section V) -/

section FiniteBankOracle

/-- Finite-bank approximate minimization reduction (Section V): given a finite index set
`bank : Finset ι`, if for each `j ∈ bank` the point `cand j` is an $\varepsilon$-approximate
minimizer of `g` on `S j`, and `jStar ∈ bank` minimizes `g (cand j)` over `bank`, then `cand jStar`
is an $\varepsilon$-approximate minimizer of `g` on $\bigcup_{j \in \mathrm{bank}} S_j$. -/
theorem isApproxMinOn_biUnion_of_finiteBank {α ι : Type*} {g : α → ℝ} {ε : ℝ}
    {bank : Finset ι} {S : ι → Set α} {cand : ι → α}
    (hcand : ∀ j ∈ bank, IsApproxMinOn g (S j) ε (cand j))
    {jStar : ι} (hjStar : jStar ∈ bank)
    (hbest : ∀ j ∈ bank, g (cand jStar) ≤ g (cand j)) :
    IsApproxMinOn g (⋃ j ∈ bank, S j) ε (cand jStar) := by
  refine ⟨Set.mem_biUnion hjStar (hcand jStar hjStar).1, ?_⟩
  rintro x ⟨_, ⟨j, rfl⟩, _, ⟨hj, rfl⟩, hxS⟩
  calc
    g (cand jStar) ≤ g (cand j) := hbest j hj
    _ ≤ g x + ε := (hcand j hj).2 x hxS

end FiniteBankOracle

/-! ### Concrete $3 \times 3$ / $3 \times 2$ simulation system (Section V) -/

section SimulationSystem

/-- Concrete $3 \times 3$ state transition matrix
$A = \frac{1}{3.6} \begin{bmatrix} 1 & 0.2 & 0 \\ 0 & 1 & 0.2 \\ 0.2 & 0 & 1 \end{bmatrix}$
from Section V (`root.tex:445-449`, `arXiv:2604.17686v1`). -/
noncomputable def simA : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3.6 : ℝ) • Matrix.of ![![1, 0.2, 0], ![0, 1, 0.2], ![0.2, 0, 1]]

/-- Concrete $3 \times 2$ input matrix
$B = \begin{bmatrix} 0 & 1 \\ 0 & 0 \\ 1 & 0 \end{bmatrix}$
from Section V (`root.tex:449-453`, `arXiv:2604.17686v1`). -/
def simB : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![0, 0], ![1, 0]]

private lemma norm_simA_le : ‖simA‖ ≤ 1 / 3 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs,
    mul_pow]
  simp [Fin.sum_univ_three, simA, Matrix.mulVec, dotProduct, Fin.isValue]
  nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 0),
    sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- The zero feedback gain $K = 0 \in \mathbb{R}^{2 \times 3}$ is $(2/3, 1)$-strongly
stabilizing for the concrete Section V simulation system `(simA, simB)`. -/
theorem isStronglyStabilizing_simA_simB_zero :
    IsStronglyStabilizing simA simB (2 / 3) 1 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, 1, simA, isUnit_one, ?_, ?_, ?_⟩
  · simp
  · linarith [norm_simA_le]
  · have h1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    simp [h1]

/-- Joint intended-domain non-vacuity witness on the Section V system `(simA, simB)` with unit
Euclidean offset ball $\mathcal{U} = \overline{B}(0, 1)$: the strongly stabilizing set
$\mathcal{K}(2/3, 1)$, the closed-loop steady-state manifold $\mathcal{Z}$, and the batched
learning rate are all nonempty/positive, and the state bound $D_x$ is nonnegative. -/
theorem sim_intended_domain_nonvacuous (L : ℝ) (hL : 0 < L) (T : ℕ) (hT : 0 < T) :
    (stronglyStabilizingSet simA simB (2 / 3) 1).Nonempty ∧
      (closedLoopSteadyStates simA simB (2 / 3) 1
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty ∧
      0 < batchSizeOf (2 / 3) 1 ∧
      0 < batchLearningRate L 3 T (2 / 3) 1 ∧
      0 ≤ stateBoundOf simA simB (2 / 3) 1 1 0 := by
  refine ⟨⟨0, isStronglyStabilizing_simA_simB_zero⟩,
    closedLoopSteadyStates_nonempty ⟨0, isStronglyStabilizing_simA_simB_zero⟩
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    batchSizeOf_pos (by norm_num) (by norm_num) le_rfl,
    batchLearningRate_pos hL (by decide) hT (by norm_num) (by norm_num) le_rfl, ?_⟩
  rw [stateBoundOf_def]
  positivity

/-- Non-convexity witness for Remark 1 (`root.tex:272-274`): even when the input offset set
$\mathcal{U}$ is convex, the closed-loop steady-state manifold
$\mathcal{Z} = \bigcup_{K \in \mathcal{K}} \mathcal{X}(K)$ can fail to be convex. -/
theorem not_convex_closedLoopSteadyStates_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Uset : Set (EuclideanSpace ℝ (Fin 2)) := {v | |v 0| ≤ 1 ∧ v 1 = 0}
    Convex ℝ Uset ∧ ¬ Convex ℝ (closedLoopSteadyStates A B (1 / 2) 1 Uset) := by
  intro A B Uset
  have hU_conv : Convex ℝ Uset := by
    rintro v₁ ⟨hv₁0, hv₁1⟩ v₂ ⟨hv₂0, hv₂1⟩ a b ha hb hab
    refine ⟨?_, by simp [hv₁1, hv₂1]⟩
    calc
      |(a • v₁ + b • v₂) 0| = |a * v₁ 0 + b * v₂ 0| := rfl
      _ ≤ |a * v₁ 0| + |b * v₂ 0| := abs_add_le _ _
      _ = a * |v₁ 0| + b * |v₂ 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  refine ⟨hU_conv, fun hZ_conv ↦ ?_⟩
  let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![-1 / 2, 0]]
  let K₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1 / 2, 0]]
  have hK₁_norm : ‖A - B * K₁‖ ≤ 1 - (1 / 2 : ℝ) := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs,
      mul_pow]
    simp [Fin.sum_univ_two, A, B, K₁, Matrix.mulVec, dotProduct, Fin.isValue]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hK₂_norm : ‖A - B * K₂‖ ≤ 1 - (1 / 2 : ℝ) := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs,
      mul_pow]
    simp [Fin.sum_univ_two, A, B, K₂, Matrix.mulVec, dotProduct, Fin.isValue]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  have hK₁ : IsStronglyStabilizing A B (1 / 2) 1 K₁ :=
    ⟨by norm_num, by norm_num, by norm_num, 1, A - B * K₁, isUnit_one, by simp, hK₁_norm,
      by simp [h1]⟩
  have hK₂ : IsStronglyStabilizing A B (1 / 2) 1 K₂ :=
    ⟨by norm_num, by norm_num, by norm_num, 1, A - B * K₂, isUnit_one, by simp, hK₂_norm,
      by simp [h1]⟩
  let z₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1 / 2]
  let z₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 1 / 2]
  let v₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 0]
  have hz₁ : z₁ ∈ closedLoopSteadyStates A B (1 / 2) 1 Uset := by
    refine mem_closedLoopSteadyStates_iff.mpr ⟨K₁, hK₁, v₁, ⟨by simp [v₁], by simp [v₁]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [z₁, v₁, A, B, K₁, Matrix.toLpLin_apply, Fin.isValue]; norm_num
  have hz₂ : z₂ ∈ closedLoopSteadyStates A B (1 / 2) 1 Uset := by
    refine mem_closedLoopSteadyStates_iff.mpr ⟨K₂, hK₂, v₂, ⟨by simp [v₂], by simp [v₂]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [z₂, v₂, A, B, K₂, Matrix.toLpLin_apply, Fin.isValue]
  have hmid := hZ_conv hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rcases mem_closedLoopSteadyStates_iff.mp hmid with ⟨K, hK, v, ⟨_, hv1⟩, heq⟩
  have hrow1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
  have hK11 : K 1 1 = -1 := by
    have h := hrow1
    simp [z₁, z₂, A, B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1,
      Fin.isValue] at h
    linarith
  rcases hK with ⟨_, _, _, H, J, _, hcl, hJ, hHκ⟩
  have hcl_norm : ‖A - B * K‖ ≤ 1 / 2 := by
    rw [hcl]
    calc
      ‖H⁻¹ * J * H‖ ≤ ‖H⁻¹ * J‖ * ‖H‖ := norm_mul_le _ _
      _ ≤ ‖H⁻¹‖ * ‖J‖ * ‖H‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = (‖H‖ * ‖H⁻¹‖) * ‖J‖ := by ring
      _ ≤ 1 * (1 - 1 / 2) := mul_le_mul hHκ hJ (norm_nonneg _) zero_le_one
      _ = 1 / 2 := by norm_num
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hop : ‖Matrix.toEuclideanLin (A - B * K) e₁‖ ≤ ‖A - B * K‖ := by
    simpa [he₁_norm] using norm_toEuclideanLin_le_dist (A - B * K) e₁
  have hcoord1 : |Matrix.toEuclideanLin (A - B * K) e₁ 1| ≤
      ‖Matrix.toEuclideanLin (A - B * K) e₁‖ :=
    Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1
  have hval1 : Matrix.toEuclideanLin (A - B * K) e₁ 1 = 1 := by
    simp [A, B, e₁, Matrix.toLpLin_apply, hK11, Fin.isValue]
  rw [hval1, abs_one] at hcoord1
  linarith

/-- Exact sharpness witness for the $\ell_\infty$-diameter factor $2 \bar D$
(`README.md#formalization-notes` §2):
for `z₁ = (barD, ..., barD)` and `z₂ = (-barD, ..., -barD)` in `Metric.closedBall 0 barD` (in
sup-norm, i.e., `∀ i, |z i| ≤ barD`), $\mathbb{E}[\langle \sigma, z_1 - z_2 \rangle] =
2 \bar D N / \eta$, strictly exceeding $\bar D N / \eta$ whenever `0 < barD`, `0 < N`, and
`0 < η`. -/
theorem integral_inner_sub_expVecMeasure_eq_two_mul_witness {N : ℕ} {η barD : ℝ} (hη : 0 < η) :
    let z₁ : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm fun _ ↦ barD
    let z₂ : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm fun _ ↦ -barD
    (∀ i, |z₁ i| ≤ |barD|) ∧ (∀ i, |z₂ i| ≤ |barD|) ∧
      ∫ σ, inner ℝ σ (z₁ - z₂) ∂(expVecMeasure N η) = 2 * barD * (N : ℝ) / η := by
  intro z₁ z₂
  refine ⟨fun i ↦ by simp [z₁], fun i ↦ by simp [z₂], ?_⟩
  have h_eq : (fun σ : EuclideanSpace ℝ (Fin N) ↦ inner ℝ σ (z₁ - z₂)) =
      fun σ : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (2 * barD) * σ i := by
    ext σ
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [z₁, z₂, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    dsimp [z₁, z₂]
    ring
  rw [h_eq, MeasureTheory.integral_finsetSum Finset.univ
    (fun i _ ↦ (integrable_coord_expVecMeasure hη i).const_mul (2 * barD))]
  simp only [MeasureTheory.integral_const_mul, integral_coord_expVecMeasure hη,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Counterexample witness for the omitted factor $H$ in Lemma 11, Eq. (10) (`root.tex:545-558`,
`README.md#formalization-notes` §1): for $H \ge 2$, $L > 0$, and $L$-Lipschitz stage costs
$f_t(x) = L x_0$ on $\mathbb{R}^1$, the single-batch perturbation $F_0(x) = \sum_{r < H} f_r(x)$
satisfies $|F_0(e_0) - F_0(0)| = H L > L = 1 \cdot L \cdot \|e_0 - 0\|_1$. -/
theorem batchCost_lipschitz_requires_H_witness {H : ℕ} (hH : 2 ≤ H) {L : ℝ} (hL : 0 < L) :
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ L * x 0
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    (∀ t x y, |f t x - f t y| ≤ L * ‖x - y‖) ∧
      1 * L * l1Norm (e₀ - 0) < |batchCost H f 0 e₀ - batchCost H f 0 0| := by
  intro f e₀
  refine ⟨fun t x y ↦ ?_, ?_⟩
  · have hcoord : |x 0 - y 0| ≤ ‖x - y‖ :=
      (Real.norm_eq_abs ((x - y) 0) ▸ PiLp.norm_apply_le (x - y) 0)
    calc
      |f t x - f t y| = |L * (x 0 - y 0)| := by dsimp [f]; ring_nf
      _ = L * |x 0 - y 0| := by rw [abs_mul, abs_of_pos hL]
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord hL.le
  · have hl1 : l1Norm (e₀ - 0) = 1 := by
      simp [l1Norm_def, e₀]
    have hb0 : batchCost H f 0 0 = 0 := by
      simp [batchCost_def, f]
    have hbe : batchCost H f 0 e₀ = (H : ℝ) * L := by
      simp [batchCost_def, f, e₀]
    rw [hl1, hb0, hbe, sub_zero, abs_of_pos (by positivity)]
    have hH2 : (2 : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hH
    nlinarith

/-- Direct counterexample to the literal inequality in Lemma 11, Eq. (10) (`root.tex:545-558`)
when the factor $H$ is omitted from the first term: on the genuine $1$-D closed-loop steady-state
manifold $\mathcal{Z} = \overline{B}(0, 1)$ ($A = 0, B = 1, \gamma = \kappa = 1,
\mathcal{U} = \overline{B}(0, 1)$, $\bar D = 1$) with $1$-Lipschitz stage costs $f_t(x) = -x_0$,
$H = 100$, $h = 1$, $\eta = 1 / 100$, $\varepsilon = 0$, and exact measurable FTPL minimizers
$z^0, z^1$, the expected iterate displacement $\mathbb{E}[\|z^1(\sigma) - z^0(\sigma)\|_1] =
2 (1 - e^{-1}) > 1$ strictly exceeds $50 \eta h L N^2 \bar D + 6 \varepsilon / (h L H) = 1 / 2$. -/
theorem batched_ftpl_stability_requires_H_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Uset : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let Z : Set (EuclideanSpace ℝ (Fin 1)) := closedLoopSteadyStates A B 1 1 Uset
    let H : ℕ := 100
    let h : ℕ := 1
    let η : ℝ := 1 / 100
    let L : ℝ := 1
    let ε : ℝ := 0
    let barD : ℝ := 1
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ -x 0
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let z : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun n σ ↦ if n = 0 then -e₀ else if σ 0 < (H : ℝ) then e₀ else -e₀
    Z.Nonempty ∧
      (∀ x ∈ Z, ∀ i, |x i| ≤ barD) ∧
      (∀ t, ∀ x ∈ Z, ∀ y ∈ Z, |f t x - f t y| ≤ L * ‖x - y‖) ∧
      Measurable (z 0) ∧
      Measurable (z (0 + h)) ∧
      (∀ σ, z 0 σ ∈ Z ∧ z (0 + h) σ ∈ Z) ∧
      (∀ σ, (∀ i, 0 ≤ σ i) →
        IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range 0, batchCost H f m x)
          Z ε (z 0 σ)) ∧
      (∀ σ, (∀ i, 0 ≤ σ i) →
        IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range (0 + h), batchCost H f m x)
          Z ε (z (0 + h) σ)) ∧
      50 * η * (h : ℝ) * L * ((1 : ℕ) : ℝ) ^ 2 * barD +
          6 * ε / ((h : ℝ) * L * (H : ℝ)) <
        ∫ σ, l1Norm (z (0 + h) σ - z 0 σ) ∂(expVecMeasure 1 η) := by
  intro A B Uset Z H h η L ε barD f e₀ z
  have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  have hK0 : IsStronglyStabilizing A B 1 1 0 :=
    ⟨zero_lt_one, le_rfl, zero_le_one, 1, 0, isUnit_one, by simp [A], by simp, by simp [h1]⟩
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hne₀_0 : (-e₀) 0 = -1 := by simp [e₀]
  have hZ_eq : Z = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext x
    constructor
    · intro hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_le := norm_le_of_mem_closedLoopSteadyStates (U := 1) hx
        (fun v hv ↦ by simpa [Uset, Metric.mem_closedBall, dist_zero_right] using hv)
      simpa [B, h1] using hx_le
    · intro hx
      refine mem_closedLoopSteadyStates_iff.mpr ⟨0, hK0, x, hx, ?_⟩
      simp [A, B]
  have he_mem : e₀ ∈ Z := by
    rw [hZ_eq, Metric.mem_closedBall, dist_zero_right]
    simp [e₀]
  have hne_mem : -e₀ ∈ Z := by
    rw [hZ_eq, Metric.mem_closedBall, dist_zero_right, norm_neg]
    simp [e₀]
  have hZ_bound : ∀ x ∈ Z, ∀ i : Fin 1, |x i| ≤ barD := by
    intro x hx i
    rw [hZ_eq, Metric.mem_closedBall, dist_zero_right] at hx
    exact (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans hx
  refine ⟨⟨e₀, he_mem⟩, hZ_bound, ?_, measurable_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x _ y _
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ :=
      Real.norm_eq_abs ((x - y) 0) ▸ PiLp.norm_apply_le (x - y) 0
    have heq : |f t x - f t y| = |x 0 - y 0| := by
      dsimp [f]
      rw [show -x 0 - -y 0 = -(x 0 - y 0) by ring, abs_neg]
    simpa [L, heq] using hcoord
  · have hmeas_coord : Measurable fun σ : EuclideanSpace ℝ (Fin 1) ↦ σ 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
    change Measurable (fun σ : EuclideanSpace ℝ (Fin 1) ↦ if σ 0 < (H : ℝ) then e₀ else -e₀)
    exact Measurable.ite (measurableSet_lt hmeas_coord measurable_const)
      measurable_const measurable_const
  · intro σ
    refine ⟨hne_mem, ?_⟩
    dsimp [z, h]
    split_ifs <;> assumption
  · intro σ hσ
    refine ⟨hne_mem, fun x hx ↦ ?_⟩
    have hx0 : -1 ≤ x 0 := (abs_le.mp (hZ_bound x hx 0)).1
    have hσ0 : 0 ≤ σ 0 := hσ 0
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, ε, z, ↓reduceIte,
      PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
    rw [hne₀_0]
    nlinarith
  · intro σ hσ
    refine ⟨?_, fun x hx ↦ ?_⟩
    · dsimp [z, h]
      split_ifs <;> assumption
    · have hx_b := abs_le.mp (hZ_bound x hx 0)
      have hbc : ∀ y : EuclideanSpace ℝ (Fin 1),
          batchCost H f 0 y = -((H : ℝ) * y 0) := fun y ↦ by
        simp [batchCost_def, f]
      simp only [h, zero_add, Finset.range_one, Finset.sum_singleton, hbc, ε, z, Nat.one_ne_zero,
        ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      split_ifs with hlt
      · have hx_le : x 0 ≤ 1 := hx_b.2
        rw [he₀_0]
        nlinarith
      · have hx_ge : -1 ≤ x 0 := hx_b.1
        rw [hne₀_0]
        nlinarith
  · have hη_pos : 0 < η := by norm_num [η]
    have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure η) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure hη_pos
    have hmp : MeasureTheory.MeasurePreserving
        (fun σ : EuclideanSpace ℝ (Fin 1) ↦ σ 0)
        (expVecMeasure 1 η) (ProbabilityTheory.expMeasure η) :=
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin 1 ↦ ProbabilityTheory.expMeasure η)
        0).comp (measurePreserving_ofLp_expVecMeasure 1 η)
    have h_eq_ind : (fun σ : EuclideanSpace ℝ (Fin 1) ↦ l1Norm (z (0 + h) σ - z 0 σ)) =
        fun σ ↦ (Set.Iio (H : ℝ)).indicator (fun _ ↦ (2 : ℝ)) (σ 0) := by
      ext σ
      dsimp [z, h]
      split_ifs with hlt
      · simp only [sub_neg_eq_add, l1Norm_def, Fin.sum_univ_one, PiLp.add_apply, he₀_0,
          Set.indicator_of_mem (Set.mem_Iio.mpr hlt)]
        norm_num
      · simp [Set.indicator_of_notMem (Set.mem_Iio.not.mpr hlt)]
    have hmap : ∫ σ, l1Norm (z (0 + h) σ - z 0 σ) ∂(expVecMeasure 1 η) =
        ∫ s, (Set.Iio (H : ℝ)).indicator (fun _ ↦ (2 : ℝ)) s ∂(ProbabilityTheory.expMeasure η) := by
      rw [h_eq_ind]
      have hmeas_ind : Measurable ((Set.Iio (H : ℝ)).indicator (fun _ ↦ (2 : ℝ))) :=
        measurable_const.indicator measurableSet_Iio
      have h1' := MeasureTheory.integral_map (μ := expVecMeasure 1 η)
        hmp.measurable.aemeasurable hmeas_ind.aestronglyMeasurable
      rw [hmp.map_eq] at h1'
      exact h1'.symm
    have hpdf_meas : Measurable (ProbabilityTheory.exponentialPDF η) :=
      (ProbabilityTheory.measurable_exponentialPDFReal η).ennreal_ofReal
    have hdens : ∫ s, (Set.Iio (H : ℝ)).indicator (fun _ ↦ (2 : ℝ)) s
          ∂(ProbabilityTheory.expMeasure η) =
        ∫ s, (Set.Ico (0 : ℝ) (H : ℝ)).indicator (fun s ↦ 2 * (η * Real.exp (-(η * s)))) s := by
      rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
        show ProbabilityTheory.gammaPDF 1 η = ProbabilityTheory.exponentialPDF η from rfl,
        integral_withDensity_eq_integral_toReal_smul hpdf_meas
          (MeasureTheory.ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1
      ext s
      rw [smul_eq_mul, toReal_exponentialPDF_eq hη_pos]
      by_cases hs0 : 0 ≤ s <;> by_cases hsH : s < (H : ℝ)
      · simp [Set.indicator, hs0, hsH]
        ring
      · simp [Set.indicator, hs0, hsH]
      · simp [Set.indicator, hs0, hsH]
      · simp [Set.indicator, hs0, hsH]
    have hval : ∫ s, (Set.Ico (0 : ℝ) (H : ℝ)).indicator
          (fun s ↦ 2 * (η * Real.exp (-(η * s)))) s =
        2 * (1 - Real.exp (-1)) := by
      rw [MeasureTheory.integral_indicator measurableSet_Ico,
        MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num [H])]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (H : ℝ),
          HasDerivAt (fun t ↦ -2 * Real.exp (-(η * t))) (2 * (η * Real.exp (-(η * s)))) s := by
        intro s _
        have hd := ((hasDerivAt_id s).const_mul η).neg.exp.const_mul (-2 : ℝ)
        rw [show 2 * (η * Real.exp (-(η * s))) = -2 * (Real.exp (-(η * s)) * -(η * 1)) by ring]
        exact hd
      have hint : IntervalIntegrable (fun s ↦ 2 * (η * Real.exp (-(η * s))))
          MeasureTheory.volume 0 (H : ℝ) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).const_mul
          η |>.const_mul 2).intervalIntegrable 0 (H : ℝ)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      norm_num [η, H]
      ring_nf
    have hexp_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
      have h2_lt : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h2_lt
    rw [hmap, hdens, hval]
    norm_num [η, h, L, barD, ε, H]
    linarith

/-- Counterexample witness for Assumption 5 (`root.tex:293-296`) vs. Appendix C
(`root.tex:639, 644-647`, `README.md#formalization-notes` §3): the quadratic stage cost
$f(x) = \frac{1}{2} L x_0^2$ on $\mathbb{R}^1$ satisfies literal Assumption 5
($\|\nabla f(x)\| \le L D$ for all $D \ge 0$ and $\|x\| \le D$), yet for $\bar D > 2$ it fails to
be $L$-Lipschitz on $\overline{B}(0, \bar D)$ and instead has Lipschitz constant $L \bar D$. -/
theorem gradient_bound_lipschitz_requires_barD_witness {L barD : ℝ} (hL : 0 < L)
    (hbarD : 2 < barD) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * L * (x 0) ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    (∀ D : ℝ, 0 ≤ D → ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) D,
      DifferentiableAt ℝ f x ∧ ‖gradient f x‖ ≤ L * D) ∧
      (barD • e₀) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) barD ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) barD ∧
      L * ‖barD • e₀ - 0‖ < |f (barD • e₀) - f 0| := by
  intro f e₀
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt f ((L * x 0) • e₀) x := fun x ↦ by
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) proj0 x :=
      proj0.hasFDerivAt
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2)
        ((2 * x 0) • proj0) x := by
      convert hcoord.mul hcoord using 1
      · ext y; simp [pow_two]
      · ext y; simp; ring
    have hf : HasFDerivAt f (((1 / 2 : ℝ) * L) • ((2 * x 0) • proj0)) x :=
      hsq.const_smul ((1 / 2 : ℝ) * L)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hf using 1
    ext y
    simp [proj0, e₀, PiLp.inner_apply]
    ring
  refine ⟨fun D _ x hx ↦ ?_, ?_, Metric.mem_closedBall_self (by linarith), ?_⟩
  · have hg := hgrad x
    refine ⟨hg.differentiableAt, ?_⟩
    rw [hg.gradient]
    have hx_norm : ‖x‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : |x 0| ≤ D := (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans hx_norm
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hx0 hL.le
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
    simp [e₀, abs_of_pos (by linarith : 0 < barD)]
  · have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hnorm : ‖barD • e₀ - 0‖ = barD := by
      rw [sub_zero, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hval : |f (barD • e₀) - f 0| = (1 / 2 : ℝ) * L * barD ^ 2 := by
      have he₀_0 : e₀ 0 = 1 := by simp [e₀]
      have hpos : 0 ≤ (1 / 2 : ℝ) * L * barD ^ 2 := by positivity
      have hsub : f (barD • e₀) - f 0 = (1 / 2 : ℝ) * L * barD ^ 2 := by
        dsimp [f]
        simp [he₀_0]
      rw [hsub, abs_of_nonneg hpos]
    rw [hnorm, hval]
    nlinarith [mul_pos hL (by linarith : 0 < barD - 2)]

end SimulationSystem

end Papers.arxiv_2604_17686

end
