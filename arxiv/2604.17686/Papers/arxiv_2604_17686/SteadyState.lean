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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Steady-State Benchmarks and Strongly Stabilizing Affine Control

This module develops the discrete-time linear time-invariant (LTI) dynamics, cumulative stage cost
and steady-state regret benchmarks, $(\gamma, \kappa)$-strongly stabilizing linear feedback gains,
fixed-gain and closed-loop affine steady-state sets, $L^2$/$L^\infty$ norm and diameter bounds on
$\mathcal{Z}$, and the gradient-bound-to-Lipschitz bridge on closed Euclidean balls for
`arXiv:2604.17686v1`.

## Main declarations

* `ltiStep`, `nominalStep`, `ltiRollout`, `nominalRollout`: perturbed and disturbance-free LTI
  state transitions and rollouts on `EuclideanSpace ℝ (Fin N)`.
* `cumulativeCost`, `steadyStateRegret`, `sub_le_steadyStateRegret`,
  `steadyStateRegret_le_sub_of_forall_le`, `steadyStateRegret_eq_sub_of_isMinOn`: cumulative
  stage cost and hindsight regret against a steady-state benchmark set.
* `openLoopSteadyStates`: open-loop steady states $x = A x + B u$.
* `closedLoop`, `IsStronglyStabilizing`, `stronglyStabilizingSet`: closed-loop matrix $A - B K$
  and $(\gamma, \kappa)$-strongly stabilizing feedback gains in the spectral ($L^2 \to L^2$
  operator) norm, together with `IsStronglyStabilizing.one_le_kappa`,
  `IsStronglyStabilizing.norm_closedLoop_pow_le`,
  `IsStronglyStabilizing.norm_one_sub_closedLoop_le`,
  `IsStronglyStabilizing.isUnit_one_sub_closedLoop`, and
  `IsStronglyStabilizing.norm_one_sub_closedLoop_inv_le`.
* `affineSteadyStates`, `affineSteadyStates_zero_univ`,
  `IsStronglyStabilizing.mem_affineSteadyStates_iff`, `convex_affineSteadyStates`: fixed-gain
  affine steady-state set $\mathcal{X}(K)$, reduction to open-loop steady states at $K = 0$,
  resolvent characterization $(I - (A - B K))^{-1} B v$, and convexity when the input offset set
  is convex.
* `closedLoopSteadyStates`, `closedLoopSteadyStates_nonempty`,
  `norm_le_of_mem_closedLoopSteadyStates`, `linfNorm_le_of_mem_closedLoopSteadyStates`,
  `abs_apply_le_of_mem_closedLoopSteadyStates`, `abs_sub_le_two_mul_of_mem_closedLoopSteadyStates`:
  closed-loop steady-state manifold $\mathcal{Z} = \bigcup_{K \in \mathcal{K}} \mathcal{X}(K)$,
  nonemptiness, and Euclidean, $L^\infty$, coordinatewise, and diameter bounds.
* `abs_sub_le_of_fderiv_bound_closedBall`, `abs_sub_le_of_hasGradientAt_bound_closedBall`,
  `abs_sub_le_of_gradient_bound_closedBall`: Lipschitz continuity with constant $L D$ on the closed
  Euclidean ball $\overline{B}(0, D)$ from bounded Fréchet derivatives or gradients.

## Source correspondence

* Eqs. (1)–(4) and Assumption 1 (`root.tex:160-184, 226-228`): `ltiStep`, `nominalStep`,
  `ltiRollout`, `nominalRollout`, `ltiStep_zero_disturbance`, `ltiRollout_zero_disturbance`,
  `cumulativeCost`, `openLoopSteadyStates`, `steadyStateRegret`.
* Definition 2 (`root.tex:242-256`): `closedLoop`, `IsStronglyStabilizing`,
  `stronglyStabilizingSet`, `IsStronglyStabilizing.one_le_kappa`,
  `IsStronglyStabilizing.norm_closedLoop_pow_le`,
  `IsStronglyStabilizing.norm_one_sub_closedLoop_le`,
  `IsStronglyStabilizing.isUnit_one_sub_closedLoop`,
  `IsStronglyStabilizing.norm_one_sub_closedLoop_inv_le`.
* Eq. (5), Definition 3, and Eq. (6) (`root.tex:260-279`):
  `affineSteadyStates`, `affineSteadyStates_zero_univ`,
  `IsStronglyStabilizing.mem_affineSteadyStates_iff`, `convex_affineSteadyStates`,
  `closedLoopSteadyStates`, `mem_closedLoopSteadyStates_iff`,
  `closedLoopSteadyStates_nonempty`, `sub_le_steadyStateRegret`,
  `steadyStateRegret_le_sub_of_forall_le`, `steadyStateRegret_eq_sub_of_isMinOn`.
* Assumption 4 (`root.tex:285-288`) and Lemma 10 (`root.tex:537-541`):
  `norm_le_of_mem_closedLoopSteadyStates`, `linfNorm_le_of_mem_closedLoopSteadyStates`,
  `abs_apply_le_of_mem_closedLoopSteadyStates`, `abs_sub_le_two_mul_of_mem_closedLoopSteadyStates`.
* Assumption 5 (`root.tex:293-296`) and Remark 2 (`root.tex:367-369`):
  `abs_sub_le_of_fderiv_bound_closedBall`, `abs_sub_le_of_hasGradientAt_bound_closedBall`,
  `abs_sub_le_of_gradient_bound_closedBall`.

## Formalization Notes

* Note on Assumption 5 (`root.tex:293-296`): literal $\|\nabla f_t(x)\| \le L D$ on $\|x\| \le D$
  yields Lipschitz constant $L D$ on $\overline{B}(0, D)$, formalized in
  `abs_sub_le_of_gradient_bound_closedBall`; see `README.md#formalization-notes` §3.
-/

public section

namespace Papers.arxiv_2604_17686

open scoped Matrix.Norms.L2Operator

/-! ### Discrete-Time LTI Dynamics, Rollouts, Cumulative Cost, and Steady-State Regret -/

section LTI

variable {N M : ℕ}

/-- Single discrete-time transition $x_{t+1} = A x_t + B u_t + w_t$ of a linear time-invariant
system with state $x \in \mathbb{R}^N$, control input $u \in \mathbb{R}^M$, and additive
disturbance $w \in \mathbb{R}^N$. -/
@[expose] noncomputable def ltiStep (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M))
    (w : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B u + w

/-- Definitional unfolding of `ltiStep`. -/
theorem ltiStep_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M))
    (w : EuclideanSpace ℝ (Fin N)) :
    ltiStep A B x u w = Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B u + w := by
  rfl

/-- Disturbance-free (nominal) single-step transition $x_{t+1} = A x_t + B u_t$ of a discrete-time
linear time-invariant system. -/
@[expose] noncomputable def nominalStep (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B u

/-- Definitional unfolding of `nominalStep`. -/
theorem nominalStep_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M)) :
    nominalStep A B x u = Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B u := by
  rfl

/-- With zero disturbance, the perturbed LTI step reduces to the nominal LTI step. -/
@[simp, grind =]
theorem ltiStep_zero_disturbance (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M)) :
    ltiStep A B x u 0 = nominalStep A B x u := by
  simp [ltiStep, nominalStep]

/-- Decomposition of the perturbed LTI step into the nominal step plus the disturbance vector. -/
theorem ltiStep_eq_nominalStep_add (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M))
    (w : EuclideanSpace ℝ (Fin N)) :
    ltiStep A B x u w = nominalStep A B x u + w := by
  rfl

@[simp, grind =]
theorem nominalStep_zero (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) :
    nominalStep A B 0 0 = 0 := by
  simp [nominalStep]

/-- Nominal single-step transition under an affine state-feedback law $u = -K x + v$. -/
theorem nominalStep_affine_feedback (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (K : Matrix (Fin M) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin M)) :
    nominalStep A B x (-Matrix.toEuclideanLin K x + v) =
      Matrix.toEuclideanLin (A - B * K) x + Matrix.toEuclideanLin B v := by
  have hBK : Matrix.toEuclideanLin B (Matrix.toEuclideanLin K x) =
      Matrix.toEuclideanLin (B * K) x := by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [nominalStep_def, map_add, map_neg, hBK, map_sub, LinearMap.sub_apply]
  abel

/-- State trajectory of the perturbed LTI system starting from initial state `x₀` under input
sequence `u` and disturbance sequence `w`. -/
@[expose] noncomputable def ltiRollout (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N) :=
  Nat.rec x₀ fun t xt ↦ ltiStep A B xt (u t) (w t)

@[simp, grind =]
theorem ltiRollout_zero (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    ltiRollout A B x₀ u w 0 = x₀ := by
  rfl

@[simp, grind =]
theorem ltiRollout_succ (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ltiRollout A B x₀ u w (t + 1) = ltiStep A B (ltiRollout A B x₀ u w t) (u t) (w t) := by
  rfl

/-- State trajectory of the disturbance-free (nominal) LTI system starting from initial state `x₀`
under input sequence `u`. -/
@[expose] noncomputable def nominalRollout (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M)) :
    ℕ → EuclideanSpace ℝ (Fin N) :=
  Nat.rec x₀ fun t xt ↦ nominalStep A B xt (u t)

@[simp, grind =]
theorem nominalRollout_zero (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M)) :
    nominalRollout A B x₀ u 0 = x₀ := by
  rfl

@[simp, grind =]
theorem nominalRollout_succ (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    nominalRollout A B x₀ u (t + 1) = nominalStep A B (nominalRollout A B x₀ u t) (u t) := by
  rfl

/-- Under identically zero disturbances, the perturbed LTI rollout coincides with the nominal
rollout. -/
theorem ltiRollout_zero_disturbance (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M)) :
    ltiRollout A B x₀ u (fun _ ↦ 0) = nominalRollout A B x₀ u := by
  funext t
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

@[simp, grind =]
theorem ltiRollout_zero_disturbance_apply (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    ltiRollout A B x₀ u (fun _ ↦ 0) t = nominalRollout A B x₀ u t :=
  congrFun (ltiRollout_zero_disturbance A B x₀ u) t

end LTI

section CostAndRegret

variable {N : ℕ}

/-- Cumulative stage cost $\sum_{t=0}^{T-1} f_t(x_t)$ incurred by a state trajectory `x` over
horizon `T`. -/
def cumulativeCost (T : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ t ∈ Finset.range T, f t (x t)

/-- Definitional unfolding of `cumulativeCost`. -/
theorem cumulativeCost_def (T : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) :
    cumulativeCost T f x = ∑ t ∈ Finset.range T, f t (x t) := by
  rfl

@[simp, grind =]
theorem cumulativeCost_zero (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) :
    cumulativeCost 0 f x = 0 := by
  simp [cumulativeCost]

@[simp, grind =]
theorem cumulativeCost_succ (T : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) :
    cumulativeCost (T + 1) f x = cumulativeCost T f x + f T (x T) := by
  exact Finset.sum_range_succ (fun t ↦ f t (x t)) T

/-- Cumulative stage cost along a constant steady-state trajectory `fun _ ↦ z`. -/
theorem cumulativeCost_const (T : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    cumulativeCost T f (fun _ ↦ z) = ∑ t ∈ Finset.range T, f t z := by
  rfl

/-- Steady-state policy regret over horizon `T` relative to a steady-state benchmark set `S`,
comparing the trajectory cumulative cost against $\inf_{z \in S} \sum_{t=0}^{T-1} f_t(z)$. -/
noncomputable def steadyStateRegret (T : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin N))) (x : ℕ → EuclideanSpace ℝ (Fin N)) : ℝ :=
  cumulativeCost T f x - sInf ((fun z ↦ ∑ t ∈ Finset.range T, f t z) '' S)

/-- Definitional unfolding of `steadyStateRegret`. -/
theorem steadyStateRegret_def (T : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin N))) (x : ℕ → EuclideanSpace ℝ (Fin N)) :
    steadyStateRegret T f S x =
      cumulativeCost T f x - sInf ((fun z ↦ ∑ t ∈ Finset.range T, f t z) '' S) := by
  rfl

@[simp, grind =]
theorem steadyStateRegret_zero (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin N))) (x : ℕ → EuclideanSpace ℝ (Fin N)) :
    steadyStateRegret 0 f S x = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [steadyStateRegret]
  · have himg : ((fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) '' S) = {0} :=
      Set.Nonempty.image_const hS 0
    simp [steadyStateRegret, himg]

/-- When the cumulative benchmark cost is bounded below on `S`, the regret against any specific
steady state `zStar ∈ S` is at most the hindsight steady-state regret over `S`. -/
theorem sub_le_steadyStateRegret {T : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin N))} {x : ℕ → EuclideanSpace ℝ (Fin N)}
    {zStar : EuclideanSpace ℝ (Fin N)} (hz : zStar ∈ S)
    (hbdd : BddBelow ((fun z ↦ ∑ t ∈ Finset.range T, f t z) '' S)) :
    cumulativeCost T f x - ∑ t ∈ Finset.range T, f t zStar ≤ steadyStateRegret T f S x := by
  rw [steadyStateRegret_def]
  exact sub_le_sub_left (csInf_le hbdd (Set.mem_image_of_mem _ hz)) _

/-- Any uniform lower bound `B` on the cumulative stage cost across a nonempty benchmark set `S`
yields an upper bound `cumulativeCost T f x - B` on the steady-state regret. -/
theorem steadyStateRegret_le_sub_of_forall_le {T : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin N))} {x : ℕ → EuclideanSpace ℝ (Fin N)} {B : ℝ}
    (hS : S.Nonempty) (hB : ∀ z ∈ S, B ≤ ∑ t ∈ Finset.range T, f t z) :
    steadyStateRegret T f S x ≤ cumulativeCost T f x - B := by
  rw [steadyStateRegret_def]
  refine sub_le_sub_left (le_csInf (hS.image _) ?_) _
  rintro _ ⟨z, hz, rfl⟩
  exact hB z hz

/-- When `zStar ∈ S` minimizes the cumulative stage cost over `S`, the steady-state regret equals
the difference between the trajectory cumulative cost and the cumulative cost at `zStar`. -/
theorem steadyStateRegret_eq_sub_of_isMinOn {T : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin N))} {x : ℕ → EuclideanSpace ℝ (Fin N)}
    {zStar : EuclideanSpace ℝ (Fin N)} (hz : zStar ∈ S)
    (hmin : IsMinOn (fun z ↦ ∑ t ∈ Finset.range T, f t z) S zStar) :
    steadyStateRegret T f S x = cumulativeCost T f x - ∑ t ∈ Finset.range T, f t zStar := by
  rw [steadyStateRegret_def]
  have hleast : IsLeast ((fun z ↦ ∑ t ∈ Finset.range T, f t z) '' S)
      (∑ t ∈ Finset.range T, f t zStar) := by
    refine ⟨Set.mem_image_of_mem _ hz, ?_⟩
    rintro _ ⟨z, hzS, rfl⟩
    exact isMinOn_iff.mp hmin z hzS
  rw [hleast.csInf_eq]

end CostAndRegret

/-! ### Strongly Stabilizing Controllers and Closed-Loop Steady-State Sets -/

section SteadyState

variable {N M : ℕ}

private theorem norm_one_matrix_le : ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem norm_toEuclideanLin_le {P Q : ℕ} (G : Matrix (Fin P) (Fin Q) ℝ)
    (x : EuclideanSpace ℝ (Fin Q)) :
    ‖Matrix.toEuclideanLin G x‖ ≤ ‖G‖ * ‖x‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin P) (n := Fin Q)).trans
    LinearMap.toContinuousLinearMap G).le_opNorm x

private theorem toEuclideanLin_mul_apply {P Q R : ℕ} (G : Matrix (Fin P) (Fin Q) ℝ)
    (F : Matrix (Fin Q) (Fin R) ℝ) (x : EuclideanSpace ℝ (Fin R)) :
    Matrix.toEuclideanLin (G * F) x = Matrix.toEuclideanLin G (Matrix.toEuclideanLin F x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) x = x := by
  ext i
  simp

/-- Set of open-loop steady states $\mathcal{X} = \{x \in \mathbb{R}^N \mid \exists u \in
\mathbb{R}^M,\; x = A x + B u\}$ maintainable by a constant control input. -/
noncomputable def openLoopSteadyStates (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∃ u : EuclideanSpace ℝ (Fin M), x = Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B u}

/-- Definitional unfolding of `openLoopSteadyStates`. -/
theorem openLoopSteadyStates_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) :
    openLoopSteadyStates A B =
      {x | ∃ u : EuclideanSpace ℝ (Fin M),
        x = Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B u} := by
  rfl

@[simp, grind =]
theorem mem_openLoopSteadyStates_iff {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ openLoopSteadyStates A B ↔
      ∃ u : EuclideanSpace ℝ (Fin M),
        x = Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B u := by
  rfl

theorem zero_mem_openLoopSteadyStates (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ openLoopSteadyStates A B :=
  ⟨0, by simp⟩

/-- Closed-loop state transition matrix $A - B K$ under linear state feedback $u = -K x$. -/
@[expose] def closedLoop (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (K : Matrix (Fin M) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  A - B * K

/-- Definitional unfolding of `closedLoop`. -/
theorem closedLoop_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (K : Matrix (Fin M) (Fin N) ℝ) :
    closedLoop A B K = A - B * K := by
  rfl

@[simp, grind =]
theorem closedLoop_zero (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) :
    closedLoop A B 0 = A := by
  simp [closedLoop]

/-- A feedback gain $K \in \mathbb{R}^{M \times N}$ is $(\gamma, \kappa)$-strongly stabilizing for
$(A, B)$ if $\gamma \in (0, 1]$, $\kappa \ge 0$, and $A - B K = H^{-1} J H$ for some invertible
$H \in \mathbb{R}^{N \times N}$ and $J \in \mathbb{R}^{N \times N}$ satisfying
$\|J\| \le 1 - \gamma$ and $\|H\| \|H^{-1}\| \le \kappa$ in the spectral norm. -/
@[expose] def IsStronglyStabilizing (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (γ κ : ℝ) (K : Matrix (Fin M) (Fin N) ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ 0 ≤ κ ∧ ∃ H J : Matrix (Fin N) (Fin N) ℝ,
    IsUnit H ∧ A - B * K = H⁻¹ * J * H ∧ ‖J‖ ≤ 1 - γ ∧ ‖H‖ * ‖H⁻¹‖ ≤ κ

/-- Definitional unfolding of `IsStronglyStabilizing`. -/
theorem isStronglyStabilizing_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (γ κ : ℝ) (K : Matrix (Fin M) (Fin N) ℝ) :
    IsStronglyStabilizing A B γ κ K =
      (0 < γ ∧ γ ≤ 1 ∧ 0 ≤ κ ∧ ∃ H J : Matrix (Fin N) (Fin N) ℝ,
        IsUnit H ∧ A - B * K = H⁻¹ * J * H ∧ ‖J‖ ≤ 1 - γ ∧ ‖H‖ * ‖H⁻¹‖ ≤ κ) := by
  rfl

@[simp, grind =]
theorem isStronglyStabilizing_iff {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} :
    IsStronglyStabilizing A B γ κ K ↔
      0 < γ ∧ γ ≤ 1 ∧ 0 ≤ κ ∧ ∃ H J : Matrix (Fin N) (Fin N) ℝ,
        IsUnit H ∧ A - B * K = H⁻¹ * J * H ∧ ‖J‖ ≤ 1 - γ ∧ ‖H‖ * ‖H⁻¹‖ ≤ κ := by
  rfl

/-- Set $\mathcal{K}$ of all $(\gamma, \kappa)$-strongly stabilizing feedback gains for $(A, B)$. -/
@[expose] def stronglyStabilizingSet (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (γ κ : ℝ) : Set (Matrix (Fin M) (Fin N) ℝ) :=
  {K | IsStronglyStabilizing A B γ κ K}

/-- Definitional unfolding of `stronglyStabilizingSet`. -/
theorem stronglyStabilizingSet_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (γ κ : ℝ) :
    stronglyStabilizingSet A B γ κ = {K | IsStronglyStabilizing A B γ κ K} := by
  rfl

@[simp, grind =]
theorem mem_stronglyStabilizingSet_iff {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} :
    K ∈ stronglyStabilizingSet A B γ κ ↔ IsStronglyStabilizing A B γ κ K := by
  rfl

namespace IsStronglyStabilizing

/-- Positivity of the contraction parameter $\gamma > 0$. -/
theorem gamma_pos {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} (hK : IsStronglyStabilizing A B γ κ K) :
    0 < γ :=
  hK.1

/-- Upper bound $\gamma \le 1$ on the contraction parameter. -/
theorem gamma_le_one {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} (hK : IsStronglyStabilizing A B γ κ K) :
    γ ≤ 1 :=
  hK.2.1

/-- Nonnegativity of the conditioning parameter $\kappa \ge 0$. -/
theorem kappa_nonneg {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} (hK : IsStronglyStabilizing A B γ κ K) :
    0 ≤ κ :=
  hK.2.2.1

/-- Nonnegativity of $1 - \gamma$. -/
theorem one_sub_gamma_nonneg {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} (hK : IsStronglyStabilizing A B γ κ K) :
    0 ≤ 1 - γ :=
  sub_nonneg.mpr hK.gamma_le_one

private theorem conj_pow_eq {H J : Matrix (Fin N) (Fin N) ℝ} (hH : IsUnit H) (k : ℕ) :
    (H⁻¹ * J * H) ^ k = H⁻¹ * J ^ k * H := by
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH
  induction k with
  | zero => simp [H.nonsing_inv_mul hdet]
  | succ k ih =>
    calc
      (H⁻¹ * J * H) ^ (k + 1) = (H⁻¹ * J ^ k * H) * (H⁻¹ * J * H) := by rw [pow_succ, ih]
      _ = H⁻¹ * J ^ k * (H * H⁻¹) * J * H := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * J ^ (k + 1) * H := by
        rw [H.mul_nonsing_inv hdet, Matrix.mul_one, pow_succ]
        simp only [Matrix.mul_assoc]

private theorem norm_conj_le {H M : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ} (hHκ : ‖H‖ * ‖H⁻¹‖ ≤ κ) :
    ‖H⁻¹ * M * H‖ ≤ κ * ‖M‖ := by
  calc
    ‖H⁻¹ * M * H‖ ≤ ‖H⁻¹ * M‖ * ‖H‖ := norm_mul_le _ _
    _ ≤ ‖H⁻¹‖ * ‖M‖ * ‖H‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = (‖H‖ * ‖H⁻¹‖) * ‖M‖ := by ring
    _ ≤ κ * ‖M‖ := mul_le_mul_of_nonneg_right hHκ (norm_nonneg _)

/-- In positive state dimension, any $(\gamma, \kappa)$-strongly stabilizing controller satisfies
$1 \le \kappa$ since $1 = \|I\| = \|H H^{-1}\| \le \|H\| \|H^{-1}\| \le \kappa$. -/
theorem one_le_kappa {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} (hK : IsStronglyStabilizing A B γ κ K)
    (hN : 0 < N) :
    1 ≤ κ := by
  rcases hK with ⟨_, _, _, H, _, hH, _, _, hHκ⟩
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  calc
    1 = ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ := h1.symm
    _ = ‖H * H⁻¹‖ := by rw [H.mul_nonsing_inv (H.isUnit_iff_isUnit_det.mp hH)]
    _ ≤ ‖H‖ * ‖H⁻¹‖ := norm_mul_le H H⁻¹
    _ ≤ κ := hHκ

/-- Quantitative geometric decay $\|(A - B K)^k\| \le \kappa (1 - \gamma)^k$ of powers of the
closed-loop matrix for a $(\gamma, \kappa)$-strongly stabilizing gain. -/
theorem norm_closedLoop_pow_le {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} (hK : IsStronglyStabilizing A B γ κ K) (k : ℕ) :
    ‖(A - B * K) ^ k‖ ≤ κ * (1 - γ) ^ k := by
  rcases hK with ⟨_, hγ1, hκ, H, J, hH, hcl, hJ, hHκ⟩
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hJk : ‖J ^ k‖ ≤ (1 - γ) ^ k := by
    induction k with
    | zero => simpa using norm_one_matrix_le
    | succ k ih =>
      calc
        ‖J ^ (k + 1)‖ = ‖J ^ k * J‖ := by rw [pow_succ]
        _ ≤ ‖J ^ k‖ * ‖J‖ := norm_mul_le _ _
        _ ≤ (1 - γ) ^ k * (1 - γ) :=
          mul_le_mul ih hJ (norm_nonneg _) (pow_nonneg h1γ k)
        _ = (1 - γ) ^ (k + 1) := by rw [pow_succ]
  rw [hcl, conj_pow_eq hH k]
  exact (norm_conj_le hHκ).trans (mul_le_mul_of_nonneg_left hJk hκ)

/-- Spectral norm bound $\|I - (A - B K)\| \le 2 \kappa$ for a $(\gamma, \kappa)$-strongly
stabilizing feedback gain. -/
theorem norm_one_sub_closedLoop_le {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} (hK : IsStronglyStabilizing A B γ κ K) :
    ‖(1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * K)‖ ≤ 2 * κ := by
  rcases hK with ⟨hγ0, _, hκ, H, J, hH, hcl, hJ, hHκ⟩
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH
  have h1sub : (1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * K) = H⁻¹ * (1 - J) * H := by
    rw [hcl, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, H.nonsing_inv_mul hdet]
  have h1J : ‖(1 : Matrix (Fin N) (Fin N) ℝ) - J‖ ≤ 2 := by
    calc
      ‖(1 : Matrix (Fin N) (Fin N) ℝ) - J‖ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ + ‖J‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (1 - γ) := add_le_add norm_one_matrix_le hJ
      _ ≤ 2 := by linarith
  rw [h1sub]
  calc
    ‖H⁻¹ * (1 - J) * H‖ ≤ κ * ‖(1 : Matrix (Fin N) (Fin N) ℝ) - J‖ := norm_conj_le hHκ
    _ ≤ κ * 2 := mul_le_mul_of_nonneg_left h1J hκ
    _ = 2 * κ := mul_comm κ 2

/-- Invertibility of $I - (A - B K)$ for any $(\gamma, \kappa)$-strongly stabilizing feedback
gain. -/
theorem isUnit_one_sub_closedLoop {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ} (hK : IsStronglyStabilizing A B γ κ K) :
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * K)) := by
  rcases hK with ⟨hγ0, _, _, H, J, hH, hcl, hJ, _⟩
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH
  have h1sub : (1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * K) = H⁻¹ * (1 - J) * H := by
    rw [hcl, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, H.nonsing_inv_mul hdet]
  have hJlt : ‖J‖ < 1 := by linarith
  have huJ : IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - J) := isUnit_one_sub_of_norm_lt_one hJlt
  have huHinv : IsUnit H⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hH
  rw [h1sub]
  exact (huHinv.mul huJ).mul hH

/-- Resolvent spectral norm bound $\|(I - (A - B K))^{-1}\| \le \kappa / \gamma$ for any
$(\gamma, \kappa)$-strongly stabilizing feedback gain. -/
theorem norm_one_sub_closedLoop_inv_le {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ}
    (hK : IsStronglyStabilizing A B γ κ K) :
    ‖((1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * K))⁻¹‖ ≤ κ / γ := by
  rcases hK with ⟨hγ0, _, hκ, H, J, hH, hcl, hJ, hHκ⟩
  have hdetH : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH
  have hJlt : ‖J‖ < 1 := by linarith
  have huJ : IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - J) := isUnit_one_sub_of_norm_lt_one hJlt
  have hdetJ : IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - J).det :=
    ((1 : Matrix (Fin N) (Fin N) ℝ) - J).isUnit_iff_isUnit_det.mp huJ
  let U : Matrix (Fin N) (Fin N) ℝ := ((1 : Matrix (Fin N) (Fin N) ℝ) - J)⁻¹
  have hmulU : ((1 : Matrix (Fin N) (Fin N) ℝ) - J) * U = 1 :=
    ((1 : Matrix (Fin N) (Fin N) ℝ) - J).mul_nonsing_inv hdetJ
  have hU_eq : U = 1 + J * U := by
    have hsub : U - J * U = 1 := by simpa [Matrix.sub_mul] using hmulU
    exact eq_add_of_sub_eq hsub
  have hU_le : ‖U‖ ≤ 1 + (1 - γ) * ‖U‖ := by
    calc
      ‖U‖ = ‖(1 : Matrix (Fin N) (Fin N) ℝ) + J * U‖ := by rw [← hU_eq]
      _ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ + ‖J * U‖ := norm_add_le _ _
      _ ≤ 1 + ‖J‖ * ‖U‖ := add_le_add norm_one_matrix_le (norm_mul_le J U)
      _ ≤ 1 + (1 - γ) * ‖U‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hJ (norm_nonneg U))
  have hU_bound : ‖U‖ ≤ 1 / γ := by
    rw [le_div_iff₀' hγ0]
    linarith
  have h1sub : (1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * K) = H⁻¹ * (1 - J) * H := by
    rw [hcl, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, H.nonsing_inv_mul hdetH]
  have hinv : ((1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * K))⁻¹ = H⁻¹ * U * H := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      ((1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * K)) * (H⁻¹ * U * H) =
          H⁻¹ * (1 - J) * (H * H⁻¹) * U * H := by
        rw [h1sub]
        simp only [Matrix.mul_assoc]
      _ = H⁻¹ * ((1 - J) * U) * H := by
        rw [H.mul_nonsing_inv hdetH, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmulU, Matrix.mul_one, H.nonsing_inv_mul hdetH]
  rw [hinv]
  calc
    ‖H⁻¹ * U * H‖ ≤ κ * ‖U‖ := norm_conj_le hHκ
    _ ≤ κ * (1 / γ) := mul_le_mul_of_nonneg_left hU_bound hκ
    _ = κ / γ := mul_one_div κ γ

end IsStronglyStabilizing

/-- Fixed-gain steady-state set $\mathcal{X}(K) = \{x \in \mathbb{R}^N \mid \exists v \in
\mathcal{U},\; x = (A - B K) x + B v\}$ maintainable by an affine control law $u = -K x + v$ with
offset $v \in \mathcal{U}$. -/
noncomputable def affineSteadyStates (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (Uset : Set (EuclideanSpace ℝ (Fin M)))
    (K : Matrix (Fin M) (Fin N) ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∃ v ∈ Uset, x = Matrix.toEuclideanLin (A - B * K) x + Matrix.toEuclideanLin B v}

/-- Definitional unfolding of `affineSteadyStates`. -/
theorem affineSteadyStates_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (Uset : Set (EuclideanSpace ℝ (Fin M))) (K : Matrix (Fin M) (Fin N) ℝ) :
    affineSteadyStates A B Uset K =
      {x | ∃ v ∈ Uset, x = Matrix.toEuclideanLin (A - B * K) x + Matrix.toEuclideanLin B v} := by
  rfl

@[simp, grind =]
theorem mem_affineSteadyStates_iff {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {Uset : Set (EuclideanSpace ℝ (Fin M))} {K : Matrix (Fin M) (Fin N) ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ affineSteadyStates A B Uset K ↔
      ∃ v ∈ Uset, x = Matrix.toEuclideanLin (A - B * K) x + Matrix.toEuclideanLin B v := by
  rfl

/-- At zero feedback gain $K = 0$ with unconstrained offsets $\mathcal{U} = \mathbb{R}^M$, the
fixed-gain affine steady-state set recovers the open-loop steady-state set. -/
theorem affineSteadyStates_zero_univ (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) :
    affineSteadyStates A B Set.univ 0 = openLoopSteadyStates A B := by
  ext x
  simp

/-- For a $(\gamma, \kappa)$-strongly stabilizing gain $K$, membership in $\mathcal{X}(K)$ is
equivalent to $z = (I - (A - B K))^{-1} B v$ for some $v \in \mathcal{U}$. -/
theorem IsStronglyStabilizing.mem_affineSteadyStates_iff {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ : ℝ} {K : Matrix (Fin M) (Fin N) ℝ}
    (hK : IsStronglyStabilizing A B γ κ K) {Uset : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} :
    z ∈ affineSteadyStates A B Uset K ↔
      ∃ v ∈ Uset, z = Matrix.toEuclideanLin (1 - (A - B * K))⁻¹ (Matrix.toEuclideanLin B v) := by
  let R : Matrix (Fin N) (Fin N) ℝ := 1 - (A - B * K)
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hK.isUnit_one_sub_closedLoop
  have hRz : ∀ x : EuclideanSpace ℝ (Fin N),
      Matrix.toEuclideanLin R x = x - Matrix.toEuclideanLin (A - B * K) x := fun x ↦ by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
  simp only [affineSteadyStates_def, Set.mem_ofPred_eq]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hz
    have hsub : Matrix.toEuclideanLin R z = Matrix.toEuclideanLin B v := by
      rw [hRz z, sub_eq_iff_eq_add, add_comm]
      exact hz
    calc
      z = Matrix.toEuclideanLin (R⁻¹ * R) z := by
        rw [R.nonsing_inv_mul hdet, toEuclideanLin_one_apply]
      _ = Matrix.toEuclideanLin R⁻¹ (Matrix.toEuclideanLin R z) :=
        toEuclideanLin_mul_apply R⁻¹ R z
      _ = Matrix.toEuclideanLin R⁻¹ (Matrix.toEuclideanLin B v) := by rw [hsub]
  · intro hz
    have hsub : Matrix.toEuclideanLin R z = Matrix.toEuclideanLin B v := by
      calc
        Matrix.toEuclideanLin R z =
            Matrix.toEuclideanLin R (Matrix.toEuclideanLin R⁻¹ (Matrix.toEuclideanLin B v)) := by
          rw [hz]
        _ = Matrix.toEuclideanLin (R * R⁻¹) (Matrix.toEuclideanLin B v) :=
          (toEuclideanLin_mul_apply R R⁻¹ _).symm
        _ = Matrix.toEuclideanLin B v := by
          rw [R.mul_nonsing_inv hdet, toEuclideanLin_one_apply]
    rw [hRz z, sub_eq_iff_eq_add, add_comm] at hsub
    exact hsub

/-- Whenever the input offset set $\mathcal{U}$ is convex, the fixed-gain steady-state set
$\mathcal{X}(K)$ is convex for every feedback gain $K$. -/
theorem convex_affineSteadyStates (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    {Uset : Set (EuclideanSpace ℝ (Fin M))} (hU : Convex ℝ Uset)
    (K : Matrix (Fin M) (Fin N) ℝ) :
    Convex ℝ (affineSteadyStates A B Uset K) := by
  rintro x₁ ⟨v₁, hv₁, hx₁⟩ x₂ ⟨v₂, hv₂, hx₂⟩ a b ha hb hab
  refine ⟨a • v₁ + b • v₂, hU hv₁ hv₂ ha hb hab, ?_⟩
  simp only [map_add, map_smul]
  calc
    a • x₁ + b • x₂ =
        a • (Matrix.toEuclideanLin (A - B * K) x₁ + Matrix.toEuclideanLin B v₁) +
          b • (Matrix.toEuclideanLin (A - B * K) x₂ + Matrix.toEuclideanLin B v₂) := by
      rw [← hx₁, ← hx₂]
    _ = (a • Matrix.toEuclideanLin (A - B * K) x₁ + b • Matrix.toEuclideanLin (A - B * K) x₂) +
          (a • Matrix.toEuclideanLin B v₁ + b • Matrix.toEuclideanLin B v₂) := by
      rw [smul_add, smul_add]
      abel

/-- Closed-loop steady-state set $\mathcal{Z} = \bigcup_{K \in \mathcal{K}} \mathcal{X}(K)$
consisting of all steady states maintainable by some $(\gamma, \kappa)$-strongly stabilizing affine
control law $u = -K x + v$ with $v \in \mathcal{U}$. -/
noncomputable def closedLoopSteadyStates (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (γ κ : ℝ) (Uset : Set (EuclideanSpace ℝ (Fin M))) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  ⋃ K ∈ stronglyStabilizingSet A B γ κ, affineSteadyStates A B Uset K

/-- Definitional unfolding of `closedLoopSteadyStates`. -/
theorem closedLoopSteadyStates_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (γ κ : ℝ) (Uset : Set (EuclideanSpace ℝ (Fin M))) :
    closedLoopSteadyStates A B γ κ Uset =
      ⋃ K ∈ stronglyStabilizingSet A B γ κ, affineSteadyStates A B Uset K := by
  rfl

/-- Characterization of $\mathcal{Z}$ as the set of states $z \in \mathbb{R}^N$ satisfying
$z = (A - B K) z + B v$ for some $K \in \mathcal{K}$ and $v \in \mathcal{U}$. -/
@[simp, grind =]
theorem mem_closedLoopSteadyStates_iff {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} :
    z ∈ closedLoopSteadyStates A B γ κ Uset ↔
      ∃ K ∈ stronglyStabilizingSet A B γ κ, ∃ v ∈ Uset,
        z = Matrix.toEuclideanLin (A - B * K) z + Matrix.toEuclideanLin B v := by
  simp [closedLoopSteadyStates]

/-- Resolvent characterization of $\mathcal{Z}$: $z \in \mathcal{Z}$ if and only if
$z = (I - (A - B K))^{-1} B v$ for some $K \in \mathcal{K}$ and $v \in \mathcal{U}$. -/
theorem mem_closedLoopSteadyStates_iff_inv {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} :
    z ∈ closedLoopSteadyStates A B γ κ Uset ↔
      ∃ K ∈ stronglyStabilizingSet A B γ κ, ∃ v ∈ Uset,
        z = Matrix.toEuclideanLin (1 - (A - B * K))⁻¹ (Matrix.toEuclideanLin B v) := by
  rw [closedLoopSteadyStates_def]
  constructor
  · rintro ⟨_, ⟨K, rfl⟩, _, ⟨hK, rfl⟩, hz⟩
    rw [mem_stronglyStabilizingSet_iff] at hK
    exact ⟨K, hK, (IsStronglyStabilizing.mem_affineSteadyStates_iff hK).mp hz⟩
  · rintro ⟨K, hK, hv⟩
    rw [mem_stronglyStabilizingSet_iff] at hK
    exact Set.mem_biUnion hK ((IsStronglyStabilizing.mem_affineSteadyStates_iff hK).mpr hv)

/-- Whenever $(A, B)$ admits a $(\gamma, \kappa)$-strongly stabilizing controller and the input set
$\mathcal{U}$ is nonempty, the closed-loop steady-state set $\mathcal{Z}$ is nonempty. -/
theorem closedLoopSteadyStates_nonempty {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    (hK : (stronglyStabilizingSet A B γ κ).Nonempty) (hU : Uset.Nonempty) :
    (closedLoopSteadyStates A B γ κ Uset).Nonempty := by
  rcases hK with ⟨K, hK⟩
  rcases hU with ⟨v, hv⟩
  exact ⟨Matrix.toEuclideanLin (1 - (A - B * K))⁻¹ (Matrix.toEuclideanLin B v),
    mem_closedLoopSteadyStates_iff_inv.mpr ⟨K, hK, v, hv, rfl⟩⟩

/-- Euclidean ($L^2$) norm bound $\|z\| \le (\kappa / \gamma) \|B\| U$ on every closed-loop steady
state $z \in \mathcal{Z}$ when all offsets $v \in \mathcal{U}$ satisfy $\|v\| \le U$. -/
theorem norm_le_of_mem_closedLoopSteadyStates {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ U : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ closedLoopSteadyStates A B γ κ Uset)
    (hU : ∀ v ∈ Uset, ‖v‖ ≤ U) :
    ‖z‖ ≤ (κ / γ) * ‖B‖ * U := by
  rcases mem_closedLoopSteadyStates_iff_inv.mp hz with ⟨K, hK, v, hv, rfl⟩
  rw [mem_stronglyStabilizingSet_iff] at hK
  have hBv : ‖Matrix.toEuclideanLin B v‖ ≤ ‖B‖ * U :=
    (norm_toEuclideanLin_le B v).trans (mul_le_mul_of_nonneg_left (hU v hv) (norm_nonneg B))
  have hkg : 0 ≤ κ / γ := div_nonneg hK.kappa_nonneg hK.gamma_pos.le
  calc
    ‖Matrix.toEuclideanLin (1 - (A - B * K))⁻¹ (Matrix.toEuclideanLin B v)‖ ≤
        ‖(1 - (A - B * K))⁻¹‖ * ‖Matrix.toEuclideanLin B v‖ :=
      norm_toEuclideanLin_le _ _
    _ ≤ (κ / γ) * (‖B‖ * U) :=
      mul_le_mul hK.norm_one_sub_closedLoop_inv_le hBv (norm_nonneg _) hkg
    _ = (κ / γ) * ‖B‖ * U := (mul_assoc (κ / γ) ‖B‖ U).symm

/-- Sup-norm ($L^\infty$) bound $\|z\|_\infty \le (\kappa / \gamma) \|B\| U$ on every closed-loop
steady state $z \in \mathcal{Z}$ when all offsets $v \in \mathcal{U}$ satisfy $\|v\| \le U$. -/
theorem linfNorm_le_of_mem_closedLoopSteadyStates {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ U : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ closedLoopSteadyStates A B γ κ Uset)
    (hU : ∀ v ∈ Uset, ‖v‖ ≤ U) :
    ‖WithLp.ofLp z‖ ≤ (κ / γ) * ‖B‖ * U := by
  have hle : ‖WithLp.ofLp z‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ PiLp.norm_apply_le z i
  exact hle.trans (norm_le_of_mem_closedLoopSteadyStates hz hU)

/-- Coordinatewise bound $|z_i| \le (\kappa / \gamma) \|B\| U$ on every closed-loop steady state
$z \in \mathcal{Z}$ when all offsets $v \in \mathcal{U}$ satisfy $\|v\| \le U$. -/
theorem abs_apply_le_of_mem_closedLoopSteadyStates {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ U : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ closedLoopSteadyStates A B γ κ Uset)
    (hU : ∀ v ∈ Uset, ‖v‖ ≤ U) (i : Fin N) :
    |z i| ≤ (κ / γ) * ‖B‖ * U :=
  (Real.norm_eq_abs (z i) ▸ PiLp.norm_apply_le z i).trans
    (norm_le_of_mem_closedLoopSteadyStates hz hU)

/-- Coordinatewise $L^\infty$-diameter bound $|z_{1,i} - z_{2,i}| \le 2 (\kappa / \gamma) \|B\| U$
between any two closed-loop steady states $z_1, z_2 \in \mathcal{Z}$. -/
theorem abs_sub_le_two_mul_of_mem_closedLoopSteadyStates {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ U : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)}
    (hz₁ : z₁ ∈ closedLoopSteadyStates A B γ κ Uset)
    (hz₂ : z₂ ∈ closedLoopSteadyStates A B γ κ Uset)
    (hU : ∀ v ∈ Uset, ‖v‖ ≤ U) (i : Fin N) :
    |z₁ i - z₂ i| ≤ 2 * ((κ / γ) * ‖B‖ * U) := by
  have h₁ := abs_apply_le_of_mem_closedLoopSteadyStates hz₁ hU i
  have h₂ := abs_apply_le_of_mem_closedLoopSteadyStates hz₂ hU i
  calc
    |z₁ i - z₂ i| ≤ |z₁ i| + |z₂ i| := abs_sub (z₁ i) (z₂ i)
    _ ≤ (κ / γ) * ‖B‖ * U + (κ / γ) * ‖B‖ * U := add_le_add h₁ h₂
    _ = 2 * ((κ / γ) * ‖B‖ * U) := (two_mul _).symm

end SteadyState

/-! ### Cost Smoothness-to-Lipschitz Bridge on Closed Euclidean Balls -/

section SmoothnessBridge

variable {N : ℕ}

/-- A differentiable cost function $f : \mathbb{R}^N \to \mathbb{R}$ whose Fréchet derivative
satisfies $\|D f(x)\| \le L D$ on the closed Euclidean ball $\overline{B}(0, D)$ is
$(L D)$-Lipschitz on $\overline{B}(0, D)$. -/
theorem abs_sub_le_of_fderiv_bound_closedBall {L D : ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D,
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ L * D)
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D) :
    |f x - f y| ≤ (L * D) * ‖x - y‖ := by
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) D).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hf z hz).1) (fun z hz ↦ (hf z hz).2) hy hx

/-- `HasGradientAt` formulation of the smoothness-to-Lipschitz bridge: if $f$ has gradient $g(z)$
with $\|g(z)\| \le L D$ at every point of $\overline{B}(0, D)$, then
$|f(x) - f(y)| \le (L D) \|x - y\|$ on $\overline{B}(0, D)$. -/
theorem abs_sub_le_of_hasGradientAt_bound_closedBall {L D : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D,
      HasGradientAt f (g z) z ∧ ‖g z‖ ≤ L * D)
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D) :
    |f x - f y| ≤ (L * D) * ‖x - y‖ := by
  refine abs_sub_le_of_fderiv_bound_closedBall (fun z hz ↦ ?_) hx hy
  rcases hf z hz with ⟨hgrad, hnorm⟩
  refine ⟨hgrad.differentiableAt, ?_⟩
  rw [hgrad.hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map]
  exact hnorm

/-- `gradient` formulation of the smoothness-to-Lipschitz bridge: if $f$ is differentiable with
$\|\nabla f(z)\| \le L D$ at every point of $\overline{B}(0, D)$, then
$|f(x) - f(y)| \le (L D) \|x - y\|$ on $\overline{B}(0, D)$. -/
theorem abs_sub_le_of_gradient_bound_closedBall {L D : ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D,
      DifferentiableAt ℝ f z ∧ ‖gradient f z‖ ≤ L * D)
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) D) :
    |f x - f y| ≤ (L * D) * ‖x - y‖ :=
  abs_sub_le_of_hasGradientAt_bound_closedBall
    (fun z hz ↦ ⟨(hf z hz).1.hasGradientAt, (hf z hz).2⟩) hx hy

end SmoothnessBridge

end Papers.arxiv_2604_17686

end
