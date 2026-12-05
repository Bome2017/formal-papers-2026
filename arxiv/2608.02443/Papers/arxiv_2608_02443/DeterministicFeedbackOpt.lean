module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello, Luca
   Schenato, Giuseppe Notarstefano, Ruggero Carli, "Timescale Separation Through the Lens of
   Operator Theory", arXiv:2608.02443, https://arxiv.org/abs/2608.02443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02443.DeterministicAveraged
public import Papers.arxiv_2608_02443.FeedbackPrelims

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Deterministic Feedback Optimization and Timescale-Separation Benchmarks

This module formalizes the deterministic feedback-optimization closed-loop system, its linear
convergence under timescale separation in both the strongly convex and convex quadratic-growth
regimes, and the three-dimensional linear-plant quadratic-cost simulation benchmarks (including an
analytical proof of closed-loop instability at unit timescale ratio $\delta = 1$) of Carnevale,
Bastianello, Schenato, Notarstefano, and Carli (`arXiv:2608.02443`), proved in Lean with standard
axioms.

## Main declarations

* **Closed-loop deterministic feedback-optimization dynamics and steady-state geometry**:
  - `Papers.arxiv_2608_02443.feedbackClosedLoopStep`,
    `Papers.arxiv_2608_02443.feedbackClosedLoopTrajectory`: closed-loop sensitivity-descent and
    plant iteration $u_{t+1} = u_t - \delta \gamma (D z_{\mathrm{ss}}(u_t))^* \nabla \ell(z_t)$,
    $z_{t+1} = f(z_t, u_t)$, with Euclidean transposed-Jacobian bridges
    `feedbackClosedLoopStep_euclidean` and `feedbackClosedLoopTrajectory_euclidean_fst_succ`.
  - `Papers.arxiv_2608_02443.feedbackClosedLoopStep_eq_interconnectedStep`,
    `Papers.arxiv_2608_02443.feedbackClosedLoopTrajectory_eq_interconnectedTrajectory`: exact
    identification with `interconnectedStep` and `interconnectedTrajectory`.
  - `Papers.arxiv_2608_02443.steadyState_fixed_of_contractive`,
    `Papers.arxiv_2608_02443.eq_steadyState_of_fixed_of_contractive`,
    `Papers.arxiv_2608_02443.isMinOn_graph_steadyState_iff`,
    `Papers.arxiv_2608_02443.feedbackClosedLoopStep_eq_self_iff`: automatic steady-state
    invariance $f(z_{\mathrm{ss}}(u), u) = z_{\mathrm{ss}}(u)$ from plant contraction, equivalence
    between constrained steady-state optimization and reduced-cost minimization, and stationary
    characterization of closed-loop equilibria.
* **Operator-theoretic interconnection verification**:
  - `Papers.arxiv_2608_02443.feedbackOpt_forwardInvariant`,
    `Papers.arxiv_2608_02443.feedbackOpt_fastFixedPointManifold`,
    `Papers.arxiv_2608_02443.feedbackOpt_fastParacontractive`,
    `Papers.arxiv_2608_02443.feedbackOpt_isReducedOperator`,
    `Papers.arxiv_2608_02443.feedbackOpt_interconnectionLipschitz`,
    `Papers.arxiv_2608_02443.feedbackOpt_reducedContractive_of_strongConvex`,
    `Papers.arxiv_2608_02443.feedbackOpt_reducedFixedSet_eq_minimizerSet`.
* **Strongly convex and convex quadratic-growth convergence**:
  - `Papers.arxiv_2608_02443.feedbackOpt_stronglyConvex_convergence_of_isMinOn`,
    `Papers.arxiv_2608_02443.feedbackOpt_stronglyConvex_convergence`,
    `Papers.arxiv_2608_02443.feedbackOpt_stronglyConvex_existsUnique`,
    `Papers.arxiv_2608_02443.feedbackOpt_stronglyConvex_tendsto`,
    `Papers.arxiv_2608_02443.feedbackOpt_stronglyConvex_convergence_euclidean`.
  - `Papers.arxiv_2608_02443.feedbackOpt_convex_quadraticGrowth_convergence`,
    `Papers.arxiv_2608_02443.feedbackOpt_convex_quadraticGrowth_tendsto`,
    `Papers.arxiv_2608_02443.feedbackOpt_convex_quadraticGrowth_convergence_euclidean`.
* **Linear-plant quadratic-cost benchmarks and necessity of timescale separation**:
  - `Papers.arxiv_2608_02443.linearPlant`, `Papers.arxiv_2608_02443.dist_linearPlant_right`,
    `Papers.arxiv_2608_02443.scTimescaleBound_lt_one_of_step_eq`,
    `Papers.arxiv_2608_02443.qgTimescaleBound_lt_one_of_step_eq`,
    `Papers.arxiv_2608_02443.linearPlant_pd_fin3_benchmark_convergence`,
    `Papers.arxiv_2608_02443.linearPlant_psd_fin3_benchmark_convergence`.
  - `Papers.arxiv_2608_02443.exists_unbounded_trajectory_at_unit_delta`,
    `Papers.arxiv_2608_02443.not_forall_tendsto_at_unit_delta`,
    `Papers.arxiv_2608_02443.unit_delta_instability_vs_reduced_contraction`,
    `Papers.arxiv_2608_02443.not_forall_grad_tendsto_at_unit_delta_psd`.

## Source correspondence

In `1st_sbm_arxiv_sp_operator.tex`, Section
:

* `\eqref{eq:plant}`, `\eqref{eq:problem}`, `\eqref{eq:closed_loop}`,
  `\eqref{eq:closed_loop_control_input}`, `\eqref{eq:closed_loop_plant}`:
  `feedbackClosedLoopStep`, `feedbackClosedLoopTrajectory`, `feedbackClosedLoopStep_euclidean`,
  `steadyState_fixed_of_contractive`, `isMinOn_graph_steadyState_iff`.
* `\eqref{eq:slow_fo}`, `\eqref{eq:zeq_fo}`, `\eqref{eq:reduced_feedback_opt}` (lines 1952–2017):
  `feedbackOpt_forwardInvariant`, `feedbackOpt_fastFixedPointManifold`,
  `feedbackOpt_fastParacontractive`, `feedbackOpt_isReducedOperator`,
  `feedbackOpt_interconnectionLipschitz`, `feedbackOpt_reducedContractive_of_strongConvex`,
  `feedbackOpt_reducedFixedSet_eq_minimizerSet`.
* Proposition , Part 1 and `\eqref{eq:bpr_sc}` (lines 1877–1911):
  `feedbackOpt_stronglyConvex_convergence_of_isMinOn`,
  `feedbackOpt_stronglyConvex_convergence`, `feedbackOpt_stronglyConvex_existsUnique`,
  `feedbackOpt_stronglyConvex_tendsto`, `feedbackOpt_stronglyConvex_convergence_euclidean`.
* Proposition , Part 2 and `\eqref{eq:bpr_c}` (lines 1912–1945):
  `feedbackOpt_convex_quadraticGrowth_convergence`,
  `feedbackOpt_convex_quadraticGrowth_tendsto`,
  `feedbackOpt_convex_quadraticGrowth_convergence_euclidean`.
* Section VI-C deterministic simulations, `\eqref{eq:linear_plant}`,
  `\eqref{eq:quadratic_cost_feedback_opt}`, Fig. `\ref{fig:feedback_optimization}`, and
  Fig. `\ref{fig:feedback_optimization_without_contraction}` (lines 2189–2281):
  `linearPlant`, `linearPlant_pd_fin3_benchmark_convergence`,
  `linearPlant_psd_fin3_benchmark_convergence`, `exists_unbounded_trajectory_at_unit_delta`,
  `unit_delta_instability_vs_reduced_contraction`, `not_forall_grad_tendsto_at_unit_delta_psd`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_02443

/-! ### Part 1: Closed-Loop Deterministic Feedback-Optimization Dynamics -/

section ClosedLoopDynamics

section GeneralHilbert

variable {EU EZ : Type*}
  [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]

/-- One-step update map $(u, z) \mapsto (u + \delta \mathcal{S}(u, z), f(z, u))$ of the
deterministic feedback-optimization closed-loop system, where
$\mathcal{S}(u, z) = -\gamma (D z_{\mathrm{ss}}(u))^* \nabla \ell(z)$ and $f$ is the plant map. -/
def feedbackClosedLoopStep (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → EZ)
    (p : EU × EZ) : EU × EZ :=
  (p.1 + δ • feedbackSlowOp γ zss ℓ p.1 p.2, f p.2 p.1)

/-- Defining formula for `feedbackClosedLoopStep`. -/
theorem feedbackClosedLoopStep_def (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → EZ)
    (p : EU × EZ) :
    feedbackClosedLoopStep δ γ zss ℓ f p =
      (p.1 + δ • feedbackSlowOp γ zss ℓ p.1 p.2, f p.2 p.1) := by rfl

/-- Pairwise evaluation formula for `feedbackClosedLoopStep`. -/
@[simp, grind =]
theorem feedbackClosedLoopStep_apply (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → EZ)
    (u : EU) (z : EZ) :
    feedbackClosedLoopStep δ γ zss ℓ f (u, z) =
      (u + δ • feedbackSlowOp γ zss ℓ u z, f z u) := by rfl

/-- Slow control-input component of `feedbackClosedLoopStep`. -/
@[simp, grind =]
theorem feedbackClosedLoopStep_fst (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → EZ)
    (p : EU × EZ) :
    (feedbackClosedLoopStep δ γ zss ℓ f p).1 = p.1 + δ • feedbackSlowOp γ zss ℓ p.1 p.2 := by rfl

/-- Fast plant-state component of `feedbackClosedLoopStep`. -/
@[simp, grind =]
theorem feedbackClosedLoopStep_snd (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → EZ)
    (p : EU × EZ) : (feedbackClosedLoopStep δ γ zss ℓ f p).2 = f p.2 p.1 := by rfl

/-- Explicit sensitivity-descent unfolding
$u_{t+1} = u_t - (\delta \gamma) (D z_{\mathrm{ss}}(u_t))^* \nabla \ell(z_t)$ of
`feedbackClosedLoopStep`. -/
theorem feedbackClosedLoopStep_unfold (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → EZ)
    (u : EU) (z : EZ) :
    feedbackClosedLoopStep δ γ zss ℓ f (u, z) =
      (u - (δ * γ) • (fderiv ℝ zss u).adjoint (gradient ℓ z), f z u) := by
  rw [feedbackClosedLoopStep_apply, feedbackSlowOp_def, neg_smul, smul_neg, smul_smul,
    ← sub_eq_add_neg]

/-- Exact identification of `feedbackClosedLoopStep` with `interconnectedStep`. -/
theorem feedbackClosedLoopStep_eq_interconnectedStep (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → EZ) (p : EU × EZ) :
    feedbackClosedLoopStep δ γ zss ℓ f p =
      interconnectedStep δ (feedbackSlowOp γ zss ℓ) (fun u z ↦ f z u) p := by rfl

/-- Trajectory $t \mapsto (u_t, z_t)$ of the deterministic feedback-optimization closed-loop system
starting from control input $u_0$ and plant state $z_0$. -/
def feedbackClosedLoopTrajectory (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → EZ)
    (u₀ : EU) (z₀ : EZ) : ℕ → EU × EZ
  | 0 => (u₀, z₀)
  | t + 1 =>
    feedbackClosedLoopStep δ γ zss ℓ f (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t)

/-- Initial condition $(u_0, z_0)$ of `feedbackClosedLoopTrajectory`. -/
@[simp, grind =]
theorem feedbackClosedLoopTrajectory_zero (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → EZ) (u₀ : EU) (z₀ : EZ) :
    feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ 0 = (u₀, z₀) := by rfl

/-- One-step recurrence of `feedbackClosedLoopTrajectory`. -/
@[simp, grind =]
theorem feedbackClosedLoopTrajectory_succ (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → EZ) (u₀ : EU) (z₀ : EZ) (t : ℕ) :
    feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ (t + 1) =
      feedbackClosedLoopStep δ γ zss ℓ f
        (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t) := by rfl

/-- Expresses `feedbackClosedLoopTrajectory` as iteration of `feedbackClosedLoopStep`. -/
theorem feedbackClosedLoopTrajectory_eq_iterate (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → EZ) (u₀ : EU) (z₀ : EZ) (t : ℕ) :
    feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t =
      (feedbackClosedLoopStep δ γ zss ℓ f)^[t] (u₀, z₀) := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- Exact identification of `feedbackClosedLoopTrajectory` with `interconnectedTrajectory` for
slow operator `feedbackSlowOp γ zss ℓ` and fast operator `(u, z) ↦ f z u`. -/
theorem feedbackClosedLoopTrajectory_eq_interconnectedTrajectory (δ γ : ℝ) (zss : EU → EZ)
    (ℓ : EZ → ℝ) (f : EZ → EU → EZ) (u₀ : EU) (z₀ : EZ) (t : ℕ) :
    feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t =
      interconnectedTrajectory δ (feedbackSlowOp γ zss ℓ) (fun u z ↦ f z u) u₀ z₀ t := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [feedbackClosedLoopTrajectory_succ, ih]; rfl

/-- At $\delta = 0$, the closed-loop trajectory freezes $u_t = u_0$ and evolves $z_t$ along the
frozen-input plant trajectory `boundaryLayerTrajectory`. -/
theorem feedbackClosedLoopTrajectory_zero_delta (γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → EZ) (u₀ : EU) (z₀ : EZ) (t : ℕ) :
    feedbackClosedLoopTrajectory 0 γ zss ℓ f u₀ z₀ t =
      (u₀, boundaryLayerTrajectory (fun u z ↦ f z u) u₀ z₀ t) := by
  rw [feedbackClosedLoopTrajectory_eq_interconnectedTrajectory]
  exact interconnectedTrajectory_zero_delta _ _ u₀ z₀ t

/-- Fast plant-state recurrence along `feedbackClosedLoopTrajectory`. -/
theorem feedbackClosedLoopTrajectory_snd_succ (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → EZ) (u₀ : EU) (z₀ : EZ) (t : ℕ) :
    (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ (t + 1)).2 =
      f (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
        (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1 := by rfl

end GeneralHilbert

/-- Euclidean transposed-Jacobian form of `feedbackClosedLoopStep`: on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`, the control update equals
$u - (\delta \gamma) (J_{z_{\mathrm{ss}}}(u))^\top \nabla \ell(z)$. -/
theorem feedbackClosedLoopStep_euclidean {n m : ℕ} (δ γ : ℝ)
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ℓ : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    feedbackClosedLoopStep δ γ zss ℓ f (u, z) =
      (u - (δ * γ) • WithLp.toLp 2 ((jacobianMatrix zss u)ᵀ *ᵥ (gradient ℓ z).ofLp),
       f z u) := by
  rw [feedbackClosedLoopStep_apply, feedbackSlowOp_euclidean_eq_transpose_mulVec, neg_smul,
    smul_neg, smul_smul, ← sub_eq_add_neg]

/-- Slow control-input recurrence in Euclidean transposed-Jacobian coordinates along
`feedbackClosedLoopTrajectory`. -/
theorem feedbackClosedLoopTrajectory_euclidean_fst_succ {n m : ℕ} (δ γ : ℝ)
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ℓ : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ (t + 1)).1 =
      (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1 -
        (δ * γ) • WithLp.toLp 2
          ((jacobianMatrix zss (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1)ᵀ *ᵥ
            (gradient ℓ (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2).ofLp) := by
  have h := feedbackClosedLoopStep_euclidean δ γ zss ℓ f
    (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1
    (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
  simpa using congr_arg Prod.fst h

/-- Steady-state equilibrium automaticity: if $d(f(z, u), z_{\mathrm{ss}}(u)) \le
c_F \, d(z, z_{\mathrm{ss}}(u))$ for all $(u, z)$, then $f(z_{\mathrm{ss}}(u), u) =
z_{\mathrm{ss}}(u)$ for every input $u$. -/
theorem steadyState_fixed_of_contractive {EU EZ : Type*} [MetricSpace EZ]
    {cF : ℝ} {zss : EU → EZ} {f : EZ → EU → EZ}
    (hfast : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u)) (u : EU) :
    f (zss u) u = zss u := by
  have hle := hfast u (zss u)
  rw [dist_self, mul_zero] at hle
  exact dist_le_zero.mp hle

/-- Uniqueness of the plant steady state for a fixed input $u$ when $c_F < 1$: any fixed point
$f(z, u) = z$ coincides with $z_{\mathrm{ss}}(u)$. -/
theorem eq_steadyState_of_fixed_of_contractive {EU EZ : Type*} [MetricSpace EZ]
    {cF : ℝ} {zss : EU → EZ} {f : EZ → EU → EZ} (hcF : cF < 1)
    (hfast : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u))
    {u : EU} {z : EZ} (hz : f z u = z) :
    z = zss u := by
  have hle : dist z (zss u) ≤ cF * dist z (zss u) := by simpa [hz] using hfast u z
  exact dist_le_zero.mp (by nlinarith [sub_pos.mpr hcF])

/-- Equivalence between constrained minimization of $\ell(z)$ subject to $z = z_{\mathrm{ss}}(u)$
and unconstrained minimization of the reduced cost $\ell \circ z_{\mathrm{ss}}$. -/
theorem isMinOn_graph_steadyState_iff {EU EZ : Type*} {zss : EU → EZ} {ℓ : EZ → ℝ}
    {zStar : EZ} {uStar : EU} :
    (zStar, uStar) ∈ {p : EZ × EU | p.1 = zss p.2} ∧
        IsMinOn (fun p : EZ × EU ↦ ℓ p.1) {p : EZ × EU | p.1 = zss p.2} (zStar, uStar) ↔
      zStar = zss uStar ∧ IsMinOn (ℓ ∘ zss) univ uStar := by
  refine ⟨fun ⟨heq, hmin⟩ ↦ ⟨heq, fun u _ ↦ ?_⟩, fun ⟨heq, hmin⟩ ↦ ⟨heq, fun p hp ↦ ?_⟩⟩
  · change ℓ (zss uStar) ≤ ℓ (zss u)
    rw [← heq]
    exact hmin (rfl : (zss u, u).1 = zss (zss u, u).2)
  · change ℓ zStar ≤ ℓ p.1
    change p.1 = zss p.2 at hp
    rw [heq, hp]
    exact hmin (mem_univ p.2)

/-- Equilibrium characterization of `feedbackClosedLoopStep`: for nonzero $\delta, \gamma$ and
$c_F < 1$, $(u, z)$ is a fixed point of the closed-loop dynamics if and only if
$z = z_{\mathrm{ss}}(u)$ and $\nabla (\ell \circ z_{\mathrm{ss}})(u) = 0$. -/
theorem feedbackClosedLoopStep_eq_self_iff {EU EZ : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]
    {δ γ cF : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → EZ}
    (hδ : δ ≠ 0) (hγ : γ ≠ 0) (hcF : cF < 1)
    (hzss_diff : Differentiable ℝ zss) (hℓ_diff : Differentiable ℝ ℓ)
    (hfast : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (u : EU) (z : EZ) :
    feedbackClosedLoopStep δ γ zss ℓ f (u, z) = (u, z) ↔
      z = zss u ∧ gradient (ℓ ∘ zss) u = 0 := by
  rw [feedbackClosedLoopStep_apply, Prod.mk.injEq, add_eq_left]
  refine ⟨fun ⟨hu, hz⟩ ↦ ?_, fun ⟨hz, hgrad⟩ ↦ ?_⟩
  · have hzeq : z = zss u := eq_steadyState_of_fixed_of_contractive hcF hfast hz
    rw [hzeq, feedbackSlowOp_zss_eq_neg_smul_gradient_comp γ (hzss_diff u) (hℓ_diff (zss u)),
      smul_eq_zero, or_iff_right hδ, smul_eq_zero, or_iff_right (neg_ne_zero.mpr hγ)] at hu
    exact ⟨hzeq, hu⟩
  · refine ⟨?_, hz ▸ steadyState_fixed_of_contractive hfast u⟩
    rw [hz, feedbackSlowOp_zss_eq_neg_smul_gradient_comp γ (hzss_diff u) (hℓ_diff (zss u)),
      hgrad, smul_zero, smul_zero]

end ClosedLoopDynamics

/-! ### Part 2: Operator-Interconnection Bridge Lemmas -/

section InterconnectionBridge

/-- Unconstrained spaces `Set.univ` and `Set.univ` are forward invariant under
`feedbackSlowOp γ zss ℓ` and `(u, z) ↦ f z u`. -/
theorem feedbackOpt_forwardInvariant {EU EZ : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]
    (γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → EZ) :
    ForwardInvariant (univ : Set EU) (univ : Set EZ) (feedbackSlowOp γ zss ℓ)
      (fun u z ↦ f z u) :=
  forwardInvariant_univ _ _

/-- Under fast plant contraction toward $z_{\mathrm{ss}}(u)$ and $L_{\mathrm{FIX}}$-Lipschitz
continuity of $z_{\mathrm{ss}}$, $u \mapsto \{z_{\mathrm{ss}}(u)\}$ satisfies
`FastFixedPointManifold`. -/
theorem feedbackOpt_fastFixedPointManifold {EU EZ : Type*}
    [NormedAddCommGroup EU] [NormedAddCommGroup EZ]
    {cF Lfix : ℝ} {zss : EU → EZ} {f : EZ → EU → EZ} (hLfix : 0 < Lfix)
    (hfast_contr : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖) :
    FastFixedPointManifold (univ : Set EU) (univ : Set EZ) (fun u z ↦ f z u)
      (fun u ↦ {zss u}) Lfix where
  subset_fast _ _ := subset_univ _
  nonempty u _ := singleton_nonempty (zss u)
  isClosed _ _ := isClosed_singleton
  fixed_pt u _ z hz := by
    rw [mem_singleton_iff.mp hz]
    exact steadyState_fixed_of_contractive hfast_contr u
  Lfix_pos := hLfix
  infDist_le u _ u' _ z hz := by
    rw [mem_singleton_iff.mp hz, Metric.infDist_singleton, dist_eq_norm, dist_eq_norm]
    exact hzss_lip u u'

/-- Pointwise contraction $d(f(z, u), z_{\mathrm{ss}}(u)) \le c_F \, d(z, z_{\mathrm{ss}}(u))$ with
$c_F \in (0, 1)$ yields `FastParacontractive` with respect to $u \mapsto \{z_{\mathrm{ss}}(u)\}$. -/
theorem feedbackOpt_fastParacontractive {EU EZ : Type*} [PseudoMetricSpace EZ]
    {cF : ℝ} {zss : EU → EZ} {f : EZ → EU → EZ} (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hfast_contr : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u)) :
    FastParacontractive (univ : Set EU) (univ : Set EZ) (fun u z ↦ f z u)
      (fun u ↦ {zss u}) cF :=
  fastParacontractive_singleton_iff.mpr ⟨hcF, fun u _ z _ ↦ hfast_contr u z⟩

/-- When $z_{\mathrm{ss}}$ and $\ell$ are Fréchet differentiable, `feedbackReducedOp γ zss ℓ` is the
exact reduced operator associated with `feedbackSlowOp γ zss ℓ` on $u \mapsto
\{z_{\mathrm{ss}}(u)\}$. -/
theorem feedbackOpt_isReducedOperator {EU EZ : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]
    (γ : ℝ) {zss : EU → EZ} {ℓ : EZ → ℝ}
    (hzss_diff : Differentiable ℝ zss) (hℓ_diff : Differentiable ℝ ℓ) :
    IsReducedOperator (univ : Set EU) (univ : Set EZ) (feedbackSlowOp γ zss ℓ)
      (fun u ↦ {zss u}) (feedbackReducedOp γ zss ℓ) :=
  IsReducedOperator.of_forall_mem fun u _ z hz ↦ by
    rw [mem_singleton_iff.mp hz]
    exact (feedbackSlowOp_zss_eq_feedbackReducedOp γ (hzss_diff u) (hℓ_diff (zss u))).symm

/-- Lipschitz interconnection constants $L_{\mathcal{S}} = \gamma L_{\mathrm{FIX}} L_\ell$ and
$L_{\mathcal{R}} = \gamma L$ for `feedbackSlowOp` and `feedbackReducedOp`. -/
theorem feedbackOpt_interconnectionLipschitz {EU EZ : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]
    {γ L Lfix Lℓ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ}
    (hγ : 0 < γ) (hL : 0 < L) (hLfix : 0 < Lfix) (hLℓ : 0 < Lℓ)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖) :
    InterconnectionLipschitz (univ : Set EU) (univ : Set EZ) (feedbackSlowOp γ zss ℓ)
      (feedbackReducedOp γ zss ℓ) (γ * Lfix * Lℓ) (γ * L) where
  LS_pos := by positivity
  LR_pos := by positivity
  norm_slow_sub_le u _ z _ z' _ := norm_feedbackSlowOp_sub_le hγ.le hLfix.le hzss_lip hℓ_lip u z z'
  norm_reduced_sub_le u _ u' _ := norm_feedbackReducedOp_sub_le hγ.le hred_lip u u'

/-- For any $s$-strongly convex, $L$-smooth reduced cost $\ell \circ z_{\mathrm{ss}}$ and step size
$\gamma \in (0, 2/(s + L)]$, every strict margin $c_S' \in (0, 1)$ with $c_S' \le
\mathrm{scContractionMargin}(\gamma, s, L)$ yields `ReducedContractive` for
`feedbackReducedOp γ zss ℓ`. -/
theorem feedbackOpt_reducedContractive_of_strongConvex {EU EZ : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {γ s L cS' : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} (hs : 0 < s) (hL : 0 < L)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hcS' : cS' ∈ Ioo (0 : ℝ) 1) (hcS'_le : cS' ≤ scContractionMargin γ s L) :
    ReducedContractive (univ : Set EU) (feedbackReducedOp γ zss ℓ) cS' where
  cS_mem := hcS'
  dist_step_le u _ v _ := by
    have hstep := norm_gradient_step_sub_le_scContractionMargin hs hL (hℓ_diff.comp hzss_diff) hsc
      hred_lip hγ.1.le hγ.2 u v
    have hrew : ∀ w : EU, w + feedbackReducedOp γ zss ℓ w = w - γ • gradient (ℓ ∘ zss) w :=
      fun w ↦ by rw [feedbackReducedOp_def, neg_smul, ← sub_eq_add_neg]
    rw [dist_eq_norm, dist_eq_norm, hrew u, hrew v]
    exact hstep.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hcS'_le 1) (norm_nonneg _))

/-- Identification of `reducedFixedSet univ (feedbackReducedOp γ zss ℓ)` with
`minimizerSet (ℓ ∘ zss)` for any convex differentiable reduced cost and $\gamma \ne 0$. -/
theorem feedbackOpt_reducedFixedSet_eq_minimizerSet {EU EZ : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {γ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ}
    (hγ : γ ≠ 0) (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss)) :
    reducedFixedSet (univ : Set EU) (feedbackReducedOp γ zss ℓ) = minimizerSet (ℓ ∘ zss) := by
  rw [minimizerSet_eq_zero_locus_neg_smul_gradient hγ (hℓ_diff.comp hzss_diff) hconv]
  ext u
  simp [mem_reducedFixedSet_iff, feedbackReducedOp_def]

end InterconnectionBridge

private lemma tendsto_zero_pair_of_lp_bound {a b : ℕ → ℝ} {C ρ e₀ : ℝ}
    (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ t, 0 ≤ b t) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hbound : ∀ t : ℕ, ‖WithLp.toLp 2 ![a t, b t]‖ ≤ C * ρ ^ t * e₀) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  have hcomp : ∀ t : ℕ, a t ≤ C * ρ ^ t * e₀ ∧ b t ≤ C * ρ ^ t * e₀ := fun t ↦ by
    let v : Fin 2 → ℝ := ![a t, b t]
    have hv0 : a t ≤ ‖WithLp.toLp 2 v‖ := by
      simpa [v, Real.norm_eq_abs, abs_of_nonneg (ha0 t)] using
        PiLp.norm_apply_le (WithLp.toLp 2 v) 0
    have hv1 : b t ≤ ‖WithLp.toLp 2 v‖ := by
      simpa [v, Real.norm_eq_abs, abs_of_nonneg (hb0 t)] using
        PiLp.norm_apply_le (WithLp.toLp 2 v) 1
    exact ⟨hv0.trans (hbound t), hv1.trans (hbound t)⟩
  have hrhs : Tendsto (fun t : ℕ ↦ C * ρ ^ t * e₀) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C).mul_const e₀
  exact ⟨squeeze_zero ha0 (fun t ↦ (hcomp t).1) hrhs,
    squeeze_zero hb0 (fun t ↦ (hcomp t).2) hrhs⟩

/-! ### Part 3: Strongly Convex Deterministic Feedback-Optimization Convergence -/

section StronglyConvexFeedbackOpt

section FiniteDimensionalHilbert

variable {EU EZ : Type*}
  [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [FiniteDimensional ℝ EZ]

/-- Global linear convergence of the deterministic feedback-optimization closed-loop trajectory
toward any global minimizer $u_\star$ of an $s$-strongly convex, $L$-smooth reduced cost
$\ell \circ z_{\mathrm{ss}}$ for $\gamma \in (0, 2/(s + L)]$ and
$\delta \in (0, \min\{\bar{\delta}, 1\})$. -/
theorem feedbackOpt_stronglyConvex_convergence_of_isMinOn
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → EZ} {uStar : EU}
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hfast_contr : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1))
    (huStar : IsMinOn (ℓ ∘ zss) univ uStar) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (u₀ : EU) (z₀ : EZ) (t : ℕ),
      ‖WithLp.toLp 2
        ![dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1 uStar,
          dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
            (zss (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1)]‖ ≤
      C * ρ ^ t * ‖WithLp.toLp 2 ![dist u₀ uStar, dist z₀ (zss u₀)]‖ := by
  have hφ_diff : Differentiable ℝ (ℓ ∘ zss) := hℓ_diff.comp hzss_diff
  have hconv : ConvexOn ℝ univ (ℓ ∘ zss) :=
    ⟨convex_univ, fun x hx y hy a b ha hb hab ↦
      (hsc.2 hx hy ha hb hab).trans (sub_le_self _ (by positivity))⟩
  obtain ⟨hδ_bar, hδ_one⟩ := lt_min_iff.mp hδ.2
  rw [scTimescaleBound_eq_interconnection_bound] at hδ_bar
  have hcS_Ioc := scContractionMargin_mem_Ioc hs hL hγ
  have hγ_pos : 0 < γ := hγ.1
  obtain ⟨cS', hcS'_mem, hcS'_le, hδ'_bar⟩ :=
    exists_strict_contractionMargin_of_lt_barDelta hcS_Ioc (by positivity) (by positivity)
      hδ.1 hδ_bar
  have hInv := feedbackOpt_forwardInvariant γ zss ℓ f
  have hFix := feedbackOpt_fastFixedPointManifold hLfix hfast_contr hzss_lip
  have hPara := feedbackOpt_fastParacontractive hcF hfast_contr
  have hRed := feedbackOpt_isReducedOperator γ hzss_diff hℓ_diff
  have hLip := feedbackOpt_interconnectionLipschitz hγ_pos hL hLfix hLℓ hzss_lip hℓ_lip hred_lip
  have hContr := feedbackOpt_reducedContractive_of_strongConvex hs hL hℓ_diff hzss_diff hsc
    hred_lip hγ hcS'_mem hcS'_le
  rw [← timescaleBound_def] at hδ'_bar
  have hδ' : δ ∈ Ioo 0 (min (timescaleBound cS' cF Lfix (γ * Lfix * Lℓ) (γ * L)) 1) :=
    ⟨hδ.1, lt_min hδ'_bar hδ_one⟩
  have hRuStar : feedbackReducedOp γ zss ℓ uStar = 0 := by
    have hmem : uStar ∈ minimizerSet (ℓ ∘ zss) := mem_minimizerSet_iff.mpr huStar
    rw [minimizerSet_eq_zero_locus_gradient hφ_diff hconv] at hmem
    change gradient (ℓ ∘ zss) uStar = 0 at hmem
    simp [feedbackReducedOp_def, hmem]
  have hfp_eq : reducedFixedPoint (univ : Set EU) (feedbackReducedOp γ zss ℓ) = uStar :=
    (eq_reducedFixedPoint_of_mem_of_eq_zero hInv hFix hRed hContr (mem_univ uStar) hRuStar).symm
  obtain ⟨C, hC, ρ, hρ, hBound⟩ :=
    contractive_timescale_separation hInv hFix hPara hRed hLip hContr hδ'
  refine ⟨C, hC, ρ, hρ, fun u₀ z₀ t ↦ ?_⟩
  simpa only [feedbackClosedLoopTrajectory_eq_interconnectedTrajectory, hfp_eq,
    Metric.infDist_singleton] using hBound (mem_univ u₀) (mem_univ z₀) t

/-- **Strongly convex deterministic feedback-optimization timescale separation**: under $s$-strong
convexity and $L$-smoothness of $\ell \circ z_{\mathrm{ss}}$, $c_F$-contractivity of $z \mapsto
f(z, u)$ toward $z_{\mathrm{ss}}(u)$, $L_\ell$-Lipschitz $\nabla \ell$, and
$L_{\mathrm{FIX}}$-Lipschitz $z_{\mathrm{ss}}$, for every $\gamma \in (0, 2/(s + L)]$ and
$\delta \in (0, \min\{\bar{\delta}, 1\})$, the reduced cost admits a unique global minimizer
$u_\star$ and there exist $C > 0$ and $\rho \in (0, 1)$ bounding the coupled error norm along all
closed-loop trajectories. -/
theorem feedbackOpt_stronglyConvex_convergence
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → EZ}
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hfast_contr : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    ∃ uStar : EU, IsMinOn (ℓ ∘ zss) univ uStar ∧
      (∀ u : EU, IsMinOn (ℓ ∘ zss) univ u → u = uStar) ∧
      ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (u₀ : EU) (z₀ : EZ) (t : ℕ),
        ‖WithLp.toLp 2
          ![dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1 uStar,
            dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
              (zss (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1)]‖ ≤
        C * ρ ^ t * ‖WithLp.toLp 2 ![dist u₀ uStar, dist z₀ (zss u₀)]‖ := by
  have hφ_diff : Differentiable ℝ (ℓ ∘ zss) := hℓ_diff.comp hzss_diff
  have hconv : ConvexOn ℝ univ (ℓ ∘ zss) :=
    ⟨convex_univ, fun x hx y hy a b ha hb hab ↦
      (hsc.2 hx hy ha hb hab).trans (sub_le_self _ (by positivity))⟩
  obtain ⟨uStar, ⟨huStar, _⟩, huniq⟩ := existsUnique_minimizer_and_grad_eq_zero hs hφ_diff hsc
  have huniq_min : ∀ u : EU, IsMinOn (ℓ ∘ zss) univ u → u = uStar := fun u hu ↦ by
    have hmem : u ∈ minimizerSet (ℓ ∘ zss) := mem_minimizerSet_iff.mpr hu
    rw [minimizerSet_eq_zero_locus_gradient hφ_diff hconv] at hmem
    exact huniq u ⟨hu, hmem⟩
  exact ⟨uStar, huStar, huniq_min,
    feedbackOpt_stronglyConvex_convergence_of_isMinOn hs hL hcF hLℓ hLfix hℓ_diff hzss_diff hsc
      hred_lip hfast_contr hℓ_lip hzss_lip hγ hδ huStar⟩

/-- Unique-minimizer existential packaging `∃! uStar, ...` of
`feedbackOpt_stronglyConvex_convergence`. -/
theorem feedbackOpt_stronglyConvex_existsUnique
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → EZ}
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hfast_contr : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    ∃! uStar : EU, IsMinOn (ℓ ∘ zss) univ uStar ∧
      ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (u₀ : EU) (z₀ : EZ) (t : ℕ),
        ‖WithLp.toLp 2
          ![dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1 uStar,
            dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
              (zss (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1)]‖ ≤
        C * ρ ^ t * ‖WithLp.toLp 2 ![dist u₀ uStar, dist z₀ (zss u₀)]‖ := by
  obtain ⟨uStar, huStar, huniq, hrate⟩ :=
    feedbackOpt_stronglyConvex_convergence hs hL hcF hLℓ hLfix hℓ_diff hzss_diff hsc hred_lip
      hfast_contr hℓ_lip hzss_lip hγ hδ
  exact ⟨uStar, ⟨huStar, hrate⟩, fun y hy ↦ huniq y hy.1⟩

/-- Asymptotic convergence corollary in the strongly convex regime: along every closed-loop
trajectory, $u_t \to u_\star$, $d(z_t, z_{\mathrm{ss}}(u_t)) \to 0$, and $z_t \to
z_{\mathrm{ss}}(u_\star)$. -/
theorem feedbackOpt_stronglyConvex_tendsto
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → EZ} {uStar : EU}
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hfast_contr : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1))
    (huStar : IsMinOn (ℓ ∘ zss) univ uStar) (u₀ : EU) (z₀ : EZ) :
    Tendsto (fun t ↦ (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1)
        atTop (𝓝 uStar) ∧
      Tendsto (fun t ↦
        dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
          (zss (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1))
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2)
        atTop (𝓝 (zss uStar)) := by
  obtain ⟨C, _, ρ, hρ, hBound⟩ :=
    feedbackOpt_stronglyConvex_convergence_of_isMinOn hs hL hcF hLℓ hLfix hℓ_diff hzss_diff hsc
      hred_lip hfast_contr hℓ_lip hzss_lip hγ hδ huStar
  let traj := feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀
  obtain ⟨hu_dist, hz_rel⟩ := tendsto_zero_pair_of_lp_bound (fun _ ↦ dist_nonneg)
    (fun _ ↦ dist_nonneg) hρ (hBound u₀ z₀)
  have hz_dist : Tendsto (fun t ↦ dist (traj t).2 (zss uStar)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ ?_)
      (by simpa using hz_rel.add (hu_dist.const_mul Lfix))
    calc dist (traj t).2 (zss uStar)
        ≤ dist (traj t).2 (zss (traj t).1) + dist (zss (traj t).1) (zss uStar) :=
          dist_triangle _ _ _
      _ ≤ dist (traj t).2 (zss (traj t).1) + Lfix * dist (traj t).1 uStar := by
          rw [dist_eq_norm (zss _), dist_eq_norm (traj t).1]
          exact add_le_add le_rfl (hzss_lip (traj t).1 uStar)
  exact ⟨tendsto_iff_dist_tendsto_zero.mpr hu_dist, hz_rel,
    tendsto_iff_dist_tendsto_zero.mpr hz_dist⟩

end FiniteDimensionalHilbert

/-- Euclidean-space specialization of `feedbackOpt_stronglyConvex_convergence` on
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`. -/
theorem feedbackOpt_stronglyConvex_convergence_euclidean {n m : ℕ}
    {s L cF Lℓ Lfix γ δ : ℝ}
    {zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ℓ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EuclideanSpace ℝ (Fin n),
      ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hfast_contr : ∀ (u : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)),
      dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EuclideanSpace ℝ (Fin m),
      ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EuclideanSpace ℝ (Fin n),
      ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    ∃ uStar : EuclideanSpace ℝ (Fin n), IsMinOn (ℓ ∘ zss) univ uStar ∧
      (∀ u : EuclideanSpace ℝ (Fin n), IsMinOn (ℓ ∘ zss) univ u → u = uStar) ∧
      ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
        ∀ (u₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin m)) (t : ℕ),
          ‖WithLp.toLp 2
            ![dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1 uStar,
              dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
                (zss (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1)]‖ ≤
          C * ρ ^ t * ‖WithLp.toLp 2 ![dist u₀ uStar, dist z₀ (zss u₀)]‖ :=
  feedbackOpt_stronglyConvex_convergence hs hL hcF hLℓ hLfix hℓ_diff hzss_diff hsc hred_lip
    hfast_contr hℓ_lip hzss_lip hγ hδ

end StronglyConvexFeedbackOpt

/-! ### Part 4: Convex + Quadratic Growth Deterministic Feedback-Optimization Convergence -/

section ConvexQuadraticGrowthFeedbackOpt

section FiniteDimensionalHilbert

variable {EU EZ : Type*}
  [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [FiniteDimensional ℝ EZ]

/-- **Convex quadratic-growth deterministic feedback-optimization timescale separation**: when
$\ell \circ z_{\mathrm{ss}}$ is differentiable, convex, has an $L$-Lipschitz gradient, admits a
nonempty minimizer set $U_\star$, and satisfies the $s$-quadratic growth condition
$(\ell \circ z_{\mathrm{ss}})(u) - \inf (\ell \circ z_{\mathrm{ss}}) \ge
\frac{s}{2} d(u, U_\star)^2$, then for all $\gamma \in (0, 2/L)$ and
$\delta \in (0, \min\{\bar{\delta}, 1\})$, there exist $C > 0$ and $\rho \in (0, 1)$ such that the
coupled distance to $U_\star$ and steady-state tracking error decay linearly along all closed-loop
trajectories. -/
theorem feedbackOpt_convex_quadraticGrowth_convergence
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → EZ}
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss))
    (hU : (minimizerSet (ℓ ∘ zss)).Nonempty)
    (hqg : ∀ u : EU,
      s / 2 * Metric.infDist u (minimizerSet (ℓ ∘ zss)) ^ 2 ≤
        (ℓ ∘ zss) u - sInf (range (ℓ ∘ zss)))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hfast_contr : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioo 0 (2 / L))
    (hδ : δ ∈ Ioo 0 (min (qgTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (u₀ : EU) (z₀ : EZ) (t : ℕ),
      ‖WithLp.toLp 2
        ![Metric.infDist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1
            (minimizerSet (ℓ ∘ zss)),
          dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
            (zss (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1)]‖ ≤
      C * ρ ^ t *
        ‖WithLp.toLp 2
          ![Metric.infDist u₀ (minimizerSet (ℓ ∘ zss)), dist z₀ (zss u₀)]‖ := by
  have hφ_diff : Differentiable ℝ (ℓ ∘ zss) := hℓ_diff.comp hzss_diff
  obtain ⟨hδ_bar, hδ_one⟩ := lt_min_iff.mp hδ.2
  obtain ⟨α, hα_mem, μ, hμ_ge, h_nonexp, h_subreg, _, hδ'_bar⟩ :=
    exists_averaged_subregular_params_of_quadraticGrowth hs hL hγ hLfix hLℓ hδ.1 hδ_bar
      hφ_diff hconv hred_lip hU hqg
  have hFixSet : reducedFixedSet (univ : Set EU) (feedbackReducedOp γ zss ℓ) =
      minimizerSet (ℓ ∘ zss) :=
    feedbackOpt_reducedFixedSet_eq_minimizerSet hγ.1.ne' hℓ_diff hzss_diff hconv
  have hInv := feedbackOpt_forwardInvariant γ zss ℓ f
  have hFix := feedbackOpt_fastFixedPointManifold hLfix hfast_contr hzss_lip
  have hPara := feedbackOpt_fastParacontractive hcF hfast_contr
  have hRed := feedbackOpt_isReducedOperator γ hzss_diff hℓ_diff
  have hLip := feedbackOpt_interconnectionLipschitz hγ.1 hL hLfix hLℓ hzss_lip hℓ_lip hred_lip
  have hAve : ReducedAveragedSubregular (univ : Set EU) (feedbackReducedOp γ zss ℓ) α μ :=
    ReducedAveragedSubregular.of_norm_sub_le
      (by rw [hFixSet]; exact hU)
      (by rw [hFixSet]; exact isClosed_minimizerSet hφ_diff.continuous)
      hα_mem hμ_ge
      (fun u _ v _ ↦ by simpa only [feedbackReducedOp_def] using h_nonexp u v)
      (fun u _ ↦ by rw [hFixSet, feedbackReducedOp_def]; exact h_subreg u)
  rw [← averagedContractionMargin_def, ← timescaleBound_def] at hδ'_bar
  have hδ' : δ ∈ Ioo 0
      (min (timescaleBound (averagedContractionMargin α μ) cF Lfix (γ * Lfix * Lℓ) (γ * L)) 1) :=
    ⟨hδ.1, lt_min hδ'_bar hδ_one⟩
  obtain ⟨C, hC, ρ, hρ, hBound⟩ :=
    averaged_timescale_separation hInv hFix hPara hRed hLip hAve hδ'
  refine ⟨C, hC, ρ, hρ, fun u₀ z₀ t ↦ ?_⟩
  simpa only [feedbackClosedLoopTrajectory_eq_interconnectedTrajectory, hFixSet,
    Metric.infDist_singleton] using hBound (mem_univ u₀) (mem_univ z₀) t

/-- Pointwise bound $\|\nabla \varphi(u)\| \le L \, d(u, U_\star)$ for any differentiable convex
potential $\varphi$ with $L$-Lipschitz gradient and nonempty minimizer set. -/
theorem norm_gradient_le_mul_infDist_minimizerSet {L : ℝ} {φ : EU → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hconv : ConvexOn ℝ univ φ) (hU : (minimizerSet φ).Nonempty)
    (hlip : ∀ u u' : EU, ‖gradient φ u - gradient φ u'‖ ≤ L * ‖u - u'‖) (u : EU) :
    ‖gradient φ u‖ ≤ L * Metric.infDist u (minimizerSet φ) := by
  obtain ⟨uBar, huBar, hdist⟩ :=
    exists_mem_minimizerSet_infDist_eq_norm hφ_diff.continuous hU u
  have hgrad0 : gradient φ uBar = 0 := by
    rw [minimizerSet_eq_zero_locus_gradient hφ_diff hconv] at huBar
    exact huBar
  rw [hdist]
  simpa [hgrad0] using hlip u uBar

/-- Asymptotic and optimality-residual convergence corollary in the convex quadratic-growth regime:
along every closed-loop trajectory, $d(u_t, U_\star) \to 0$, $d(z_t, z_{\mathrm{ss}}(u_t)) \to 0$,
and the reduced optimality error $\|\nabla (\ell \circ z_{\mathrm{ss}})(u_t)\| \to 0$. -/
theorem feedbackOpt_convex_quadraticGrowth_tendsto
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → EZ}
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss))
    (hU : (minimizerSet (ℓ ∘ zss)).Nonempty)
    (hqg : ∀ u : EU,
      s / 2 * Metric.infDist u (minimizerSet (ℓ ∘ zss)) ^ 2 ≤
        (ℓ ∘ zss) u - sInf (range (ℓ ∘ zss)))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hfast_contr : ∀ (u : EU) (z : EZ), dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioo 0 (2 / L))
    (hδ : δ ∈ Ioo 0 (min (qgTimescaleBound γ s L cF Lfix Lℓ) 1))
    (u₀ : EU) (z₀ : EZ) :
    Tendsto (fun t ↦
        Metric.infDist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1
          (minimizerSet (ℓ ∘ zss)))
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
          (zss (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1))
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        ‖gradient (ℓ ∘ zss) (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1‖)
        atTop (𝓝 0) := by
  obtain ⟨C, _, ρ, hρ, hBound⟩ :=
    feedbackOpt_convex_quadraticGrowth_convergence hs hL hcF hLℓ hLfix hℓ_diff hzss_diff hconv
      hU hqg hred_lip hfast_contr hℓ_lip hzss_lip hγ hδ
  let traj := feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀
  obtain ⟨hu_lim, hz_lim⟩ := tendsto_zero_pair_of_lp_bound (fun _ ↦ Metric.infDist_nonneg)
    (fun _ ↦ dist_nonneg) hρ (hBound u₀ z₀)
  have hgrad_lim : Tendsto (fun t ↦ ‖gradient (ℓ ∘ zss) (traj t).1‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_gradient_le_mul_infDist_minimizerSet (hℓ_diff.comp hzss_diff) hconv hU
        hred_lip (traj t).1)
      (by simpa using hu_lim.const_mul L)
  exact ⟨hu_lim, hz_lim, hgrad_lim⟩

end FiniteDimensionalHilbert

/-- Euclidean-space specialization of `feedbackOpt_convex_quadraticGrowth_convergence` on
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`. -/
theorem feedbackOpt_convex_quadraticGrowth_convergence_euclidean {n m : ℕ}
    {s L cF Lℓ Lfix γ δ : ℝ}
    {zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ℓ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss))
    (hU : (minimizerSet (ℓ ∘ zss)).Nonempty)
    (hqg : ∀ u : EuclideanSpace ℝ (Fin n),
      s / 2 * Metric.infDist u (minimizerSet (ℓ ∘ zss)) ^ 2 ≤
        (ℓ ∘ zss) u - sInf (range (ℓ ∘ zss)))
    (hred_lip : ∀ u u' : EuclideanSpace ℝ (Fin n),
      ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hfast_contr : ∀ (u : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)),
      dist (f z u) (zss u) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EuclideanSpace ℝ (Fin m),
      ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EuclideanSpace ℝ (Fin n),
      ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioo 0 (2 / L))
    (hδ : δ ∈ Ioo 0 (min (qgTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ (u₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin m)) (t : ℕ),
        ‖WithLp.toLp 2
          ![Metric.infDist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1
              (minimizerSet (ℓ ∘ zss)),
            dist (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).2
              (zss (feedbackClosedLoopTrajectory δ γ zss ℓ f u₀ z₀ t).1)]‖ ≤
        C * ρ ^ t *
          ‖WithLp.toLp 2
            ![Metric.infDist u₀ (minimizerSet (ℓ ∘ zss)), dist z₀ (zss u₀)]‖ :=
  feedbackOpt_convex_quadraticGrowth_convergence hs hL hcF hLℓ hLfix hℓ_diff hzss_diff hconv hU
    hqg hred_lip hfast_contr hℓ_lip hzss_lip hγ hδ

end ConvexQuadraticGrowthFeedbackOpt

/-! ### Part 5: Linear-Plant Quadratic-Cost Benchmarks & Necessity of Timescale Separation -/

section LinearPlantBenchmarks

/-- Linear discrete-time plant $f_\kappa(z, u) = z + \kappa (u - z)$ on
`EuclideanSpace ℝ (Fin n)` with scalar gain $\kappa \in \mathbb{R}$, admitting the identity
steady-state map $z_{\mathrm{ss}}(u) = u$. -/
def linearPlant {n : ℕ} (κ : ℝ) (z u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  z + κ • (u - z)

/-- Defining formula for `linearPlant`. -/
theorem linearPlant_def {n : ℕ} (κ : ℝ) (z u : EuclideanSpace ℝ (Fin n)) :
    linearPlant κ z u = z + κ • (u - z) := by rfl

/-- Coordinatewise evaluation of `linearPlant`. -/
@[simp, grind =]
theorem linearPlant_ofLp_apply {n : ℕ} (κ : ℝ) (z u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (linearPlant κ z u).ofLp i = z.ofLp i + κ * (u.ofLp i - z.ofLp i) := by rfl

/-- Every input $u$ is a steady state $f_\kappa(u, u) = u$ of `linearPlant κ`. -/
@[simp, grind =]
theorem linearPlant_self {n : ℕ} (κ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linearPlant κ u u = u := by simp [linearPlant]

/-- Error evolution $f_\kappa(z, u) - u = (1 - \kappa) (z - u)$ relative to the steady state $u$. -/
theorem linearPlant_sub_right {n : ℕ} (κ : ℝ) (z u : EuclideanSpace ℝ (Fin n)) :
    linearPlant κ z u - u = (1 - κ) • (z - u) := by
  rw [linearPlant_def]; module

/-- Exact distance scaling $d(f_\kappa(z, u), u) = |1 - \kappa| \, d(z, u)$ for `linearPlant`. -/
theorem dist_linearPlant_right_abs {n : ℕ} (κ : ℝ) (z u : EuclideanSpace ℝ (Fin n)) :
    dist (linearPlant κ z u) u = |1 - κ| * dist z u := by
  rw [dist_eq_norm, dist_eq_norm, linearPlant_sub_right, norm_smul, Real.norm_eq_abs]

/-- For $\kappa \le 1$, `linearPlant κ` scales distance to the steady state $u$ by $1 - \kappa$:
$d(f_\kappa(z, u), u) = (1 - \kappa) \, d(z, u)$. -/
theorem dist_linearPlant_right {n : ℕ} {κ : ℝ} (hκ : κ ≤ 1)
    (z u : EuclideanSpace ℝ (Fin n)) :
    dist (linearPlant κ z u) u = (1 - κ) * dist z u := by
  rw [dist_linearPlant_right_abs, abs_of_nonneg (sub_nonneg.mpr hκ)]

/-- Every plant gain sampled in $[1/10, 9/10]$ lies in $(0, 1)$ with contraction factor
$1 - \kappa \in (0, 1)$. -/
theorem mem_Ioo_and_one_sub_mem_Ioo_of_mem_Icc {κ : ℝ}
    (hκ : κ ∈ Icc (1 / 10 : ℝ) (9 / 10)) :
    κ ∈ Ioo (0 : ℝ) 1 ∧ 1 - κ ∈ Ioo (0 : ℝ) 1 := by
  rcases hκ with ⟨hlo, hhi⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- When $z_{\mathrm{ss}} = \mathrm{id}$, `feedbackSlowOp` simplifies directly to
$-\gamma \nabla \ell(z)$. -/
@[simp, grind =]
theorem feedbackSlowOp_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (γ : ℝ) (ℓ : E → ℝ) (u z : E) :
    feedbackSlowOp γ (id : E → E) ℓ u z = -γ • gradient ℓ z := by
  rw [feedbackSlowOp_def, (hasFDerivAt_id u).fderiv]
  have hadj : (ContinuousLinearMap.id ℝ E).adjoint (gradient ℓ z) = gradient ℓ z := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply]
  rw [hadj]

/-- When $z_{\mathrm{ss}} = \mathrm{id}$, `feedbackClosedLoopStep` updates the control input by
$u - (\delta \gamma) \nabla \ell(z)$. -/
theorem feedbackClosedLoopStep_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (δ γ : ℝ) (ℓ : E → ℝ) (f : E → E → E) (u z : E) :
    feedbackClosedLoopStep δ γ (id : E → E) ℓ f (u, z) =
      (u - (δ * γ) • gradient ℓ z, f z u) := by
  rw [feedbackClosedLoopStep_apply, feedbackSlowOp_id, neg_smul, smul_neg, smul_smul,
    ← sub_eq_add_neg]

/-- Under $\gamma = 2/(s + L)$ with $0 < s \le L$, $L_{\mathrm{FIX}} = 1$, $L_\ell = L$, and
$c_F = 1 - \kappa$ for $\kappa \in (0, 1)$, the strongly convex timescale threshold satisfies
$0 < \bar{\delta} < 1$. -/
theorem scTimescaleBound_lt_one_of_step_eq {s L κ : ℝ}
    (hs : 0 < s) (hsL : s ≤ L) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    scTimescaleBound (2 / (s + L)) s L (1 - κ) 1 L ∈ Ioo (0 : ℝ) 1 := by
  have hL : 0 < L := hs.trans_le hsL
  have hsum : 0 < s + L := add_pos hs hL
  let γ : ℝ := 2 / (s + L)
  have hγ_mem : γ ∈ Ioc 0 (2 / (s + L)) := ⟨div_pos zero_lt_two hsum, le_rfl⟩
  have hcF_lt : 1 - κ < 1 := sub_lt_self 1 hκ.1
  refine ⟨scTimescaleBound_pos hs hL hγ_mem hcF_lt zero_lt_one hL, ?_⟩
  rw [scTimescaleBound_def]
  let cS := scContractionMargin γ s L
  have hcS_pos : 0 < cS := scContractionMargin_pos hs hL hγ_mem
  have hγL_ge : 1 ≤ γ * L := by
    dsimp [γ]; rw [div_mul_eq_mul_div, one_le_div hsum]; linarith
  have hden_ge : cS + 1 ≤ γ * 1 ^ 2 * L * (cS + γ * L) := by
    have h2 : 1 * (cS + 1) ≤ (γ * L) * (cS + γ * L) :=
      mul_le_mul hγL_ge (by linarith) (by positivity) (by linarith)
    linarith
  rw [div_lt_one (by linarith)]
  have hnum_lt : cS * (1 - (1 - κ)) < cS := by
    simpa only [sub_sub_cancel] using mul_lt_of_lt_one_right hcS_pos hκ.2
  linarith

/-- Under $\gamma = 1/L$ with $0 < s \le L$, $L_{\mathrm{FIX}} = 1$, $L_\ell = L$, and
$c_F = 1 - \kappa$ for $\kappa \in (0, 1)$, the quadratic-growth timescale threshold satisfies
$0 < \bar{\delta} < 1$. -/
theorem qgTimescaleBound_lt_one_of_step_eq {s L κ : ℝ}
    (hs : 0 < s) (hsL : s ≤ L) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    qgTimescaleBound (1 / L) s L (1 - κ) 1 L ∈ Ioo (0 : ℝ) 1 := by
  have hL : 0 < L := hs.trans_le hsL
  let γ : ℝ := 1 / L
  have hγ_mem : γ ∈ Ioo 0 (2 / L) := ⟨one_div_pos.mpr hL, div_lt_div_of_pos_right one_lt_two hL⟩
  have hcF_lt : 1 - κ < 1 := sub_lt_self 1 hκ.1
  refine ⟨qgTimescaleBound_pos hs hL hγ_mem hcF_lt zero_lt_one hL, ?_⟩
  rw [qgTimescaleBound_def]
  let cS := qgContractionMargin γ s L
  have hcS_pos : 0 < cS := (qgContractionMargin_mem_Ioc hs hL hγ_mem).1
  have hγL : γ * L = 1 := one_div_mul_cancel hL.ne'
  have hden_eq : γ * 1 ^ 2 * L * (cS + γ * L) = cS + 1 := by
    calc γ * 1 ^ 2 * L * (cS + γ * L) = (γ * L) * (cS + γ * L) := by ring
      _ = cS + 1 := by rw [hγL, one_mul]
  rw [hden_eq, div_lt_one (by linarith)]
  have hnum_lt : cS * (1 - (1 - κ)) < cS := by
    simpa only [sub_sub_cancel] using mul_lt_of_lt_one_right hcS_pos hκ.2
  linarith

/-- **Three-dimensional strongly convex linear-plant quadratic-cost benchmark**: for any positive
definite diagonal matrix $Q = \mathrm{diag}(\mu_1, \mu_2, \mu_3)$ with eigenvalues in $[1, 5]$
($1 \le \mu_1 \le \mu_2 \le \mu_3 \le 5$), any $b \in \mathbb{R}^3$, any plant gain
$\kappa \in [1/10, 9/10]$, step size $\gamma = 2/(\mu_1 + \mu_3) \in [1/5, 1]$, and tuned parameter
$\delta = \frac{999}{1000} \bar{\delta}$, all strongly convex feedback-optimization hypotheses are
jointly satisfied and the closed-loop system converges globally at a linear rate to the unique
minimizer of `quadraticCost Q b`. -/
theorem linearPlant_pd_fin3_benchmark_convergence {μ₁ μ₂ μ₃ κ : ℝ}
    (hμ₁ : 1 ≤ μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂₃ : μ₂ ≤ μ₃) (hμ₃ : μ₃ ≤ 5)
    (hκ : κ ∈ Icc (1 / 10 : ℝ) (9 / 10)) (b : EuclideanSpace ℝ (Fin 3)) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![μ₁, μ₂, μ₃]
    let γ : ℝ := 2 / (μ₁ + μ₃)
    let barδ : ℝ := scTimescaleBound γ μ₁ μ₃ (1 - κ) 1 μ₃
    let δ : ℝ := (999 / 1000 : ℝ) * barδ
    γ ∈ Icc (1 / 5 : ℝ) 1 ∧ barδ ∈ Ioo (0 : ℝ) 1 ∧ δ ∈ Ioo 0 (min barδ 1) ∧
      ∃ uStar : EuclideanSpace ℝ (Fin 3),
        IsMinOn (quadraticCost Q b) univ uStar ∧
        (∀ u : EuclideanSpace ℝ (Fin 3), IsMinOn (quadraticCost Q b) univ u → u = uStar) ∧
        ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
          ∀ (u₀ z₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ),
            ‖WithLp.toLp 2
              ![dist (feedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
                  (linearPlant κ) u₀ z₀ t).1 uStar,
                dist (feedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
                  (linearPlant κ) u₀ z₀ t).2
                  (feedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
                    (linearPlant κ) u₀ z₀ t).1]‖ ≤
            C * ρ ^ t * ‖WithLp.toLp 2 ![dist u₀ uStar, dist z₀ u₀]‖ := by
  intro Q γ barδ δ
  have hs : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hμ₁₃ : μ₁ ≤ μ₃ := hμ₁₂.trans hμ₂₃
  have hL : 0 < μ₃ := hs.trans_le hμ₁₃
  have hγ_Icc : γ ∈ Icc (1 / 5 : ℝ) 1 := by
    dsimp [γ]
    exact ⟨(le_div_iff₀ (add_pos hs hL)).mpr (by linarith),
      (div_le_one (add_pos hs hL)).mpr (by linarith)⟩
  obtain ⟨hκ_Ioo, hcF⟩ := mem_Ioo_and_one_sub_mem_Ioo_of_mem_Icc hκ
  have hbar : barδ ∈ Ioo (0 : ℝ) 1 := scTimescaleBound_lt_one_of_step_eq hs hμ₁₃ hκ_Ioo
  have hδ : δ ∈ Ioo 0 (min barδ 1) := by
    rw [min_eq_left hbar.2.le]
    have hbar0 : 0 < barδ := hbar.1
    exact ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
  obtain ⟨hℓ_diff, hsc, hℓ_lip, _⟩ :=
    positiveDefinite_fin3_quadraticCost_properties hs hμ₁₂ hμ₂₃ b
  have hγ_mem : γ ∈ Ioc 0 (2 / (μ₁ + μ₃)) := ⟨div_pos zero_lt_two (add_pos hs hL), le_rfl⟩
  have hfast : ∀ u z : EuclideanSpace ℝ (Fin 3),
      dist (linearPlant κ z u) (id u) ≤ (1 - κ) * dist z (id u) :=
    fun u z ↦ (dist_linearPlant_right hκ_Ioo.2.le z u).le
  have hid_lip : ∀ u u' : EuclideanSpace ℝ (Fin 3), ‖id u - id u'‖ ≤ 1 * ‖u - u'‖ :=
    fun u u' ↦ by simp
  exact ⟨hγ_Icc, hbar, hδ, feedbackOpt_stronglyConvex_convergence_euclidean hs hL hcF hL
    zero_lt_one hℓ_diff differentiable_id hsc hℓ_lip hfast hℓ_lip hid_lip hγ_mem hδ⟩

/-- **Three-dimensional convex non-strongly-convex rank-deficient benchmark**: for any positive
semidefinite diagonal matrix $Q = \mathrm{diag}(0, \mu_1, \mu_2)$ with nonzero eigenvalues in
$[1, 5]$ ($1 \le \mu_1 \le \mu_2 \le 5$), any $b \in \mathbb{R}^3$ orthogonal to $\ker Q$
($b_0 = 0$), any plant gain $\kappa \in [1/10, 9/10]$, step size $\gamma = 1/\mu_2 \in [1/5, 1]$,
and tuned parameter $\delta = \frac{999}{1000} \bar{\delta}$, `quadraticCost Q b` fails strong
convexity and admits distinct minimizers (refuting `ReducedContractive`), yet satisfies all convex
quadratic-growth hypotheses so the closed-loop trajectory and optimality error
$\|\nabla \ell(u_t)\|$ converge linearly to zero. -/
theorem linearPlant_psd_fin3_benchmark_convergence {μ₁ μ₂ κ : ℝ}
    (hμ₁ : 1 ≤ μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂ : μ₂ ≤ 5)
    (hκ : κ ∈ Icc (1 / 10 : ℝ) (9 / 10))
    {b : EuclideanSpace ℝ (Fin 3)} (hb0 : b.ofLp 0 = 0) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, μ₁, μ₂]
    let γ : ℝ := 1 / μ₂
    let barδ : ℝ := qgTimescaleBound γ μ₁ μ₂ (1 - κ) 1 μ₂
    let δ : ℝ := (999 / 1000 : ℝ) * barδ
    γ ∈ Icc (1 / 5 : ℝ) 1 ∧ barδ ∈ Ioo (0 : ℝ) 1 ∧ δ ∈ Ioo 0 (min barδ 1) ∧
      (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn univ μ (quadraticCost Q b)) ∧
      (∃ u₁ u₂ : EuclideanSpace ℝ (Fin 3),
        u₁ ∈ minimizerSet (quadraticCost Q b) ∧
          u₂ ∈ minimizerSet (quadraticCost Q b) ∧ u₁ ≠ u₂) ∧
      (∀ cS : ℝ, ¬ ReducedContractive univ (feedbackReducedOp γ id (quadraticCost Q b)) cS) ∧
      (∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
        ∀ (u₀ z₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ),
          ‖WithLp.toLp 2
            ![Metric.infDist (feedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
                (linearPlant κ) u₀ z₀ t).1 (minimizerSet (quadraticCost Q b)),
              dist (feedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
                (linearPlant κ) u₀ z₀ t).2
                (feedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
                  (linearPlant κ) u₀ z₀ t).1]‖ ≤
          C * ρ ^ t *
            ‖WithLp.toLp 2
              ![Metric.infDist u₀ (minimizerSet (quadraticCost Q b)), dist z₀ u₀]‖) ∧
      (∀ u₀ z₀ : EuclideanSpace ℝ (Fin 3),
        Tendsto (fun t ↦
          ‖gradient (quadraticCost Q b)
            (feedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
              (linearPlant κ) u₀ z₀ t).1‖)
          atTop (𝓝 0)) := by
  intro Q γ barδ δ
  have hs : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hL : 0 < μ₂ := hs.trans_le hμ₁₂
  have hγ_Icc : γ ∈ Icc (1 / 5 : ℝ) 1 := by
    dsimp [γ]
    exact ⟨(le_div_iff₀ hL).mpr (by linarith), (div_le_one hL).mpr (by linarith)⟩
  obtain ⟨hκ_Ioo, hcF⟩ := mem_Ioo_and_one_sub_mem_Ioo_of_mem_Icc hκ
  have hbar : barδ ∈ Ioo (0 : ℝ) 1 := qgTimescaleBound_lt_one_of_step_eq hs hμ₁₂ hκ_Ioo
  have hδ : δ ∈ Ioo 0 (min barδ 1) := by
    rw [min_eq_left hbar.2.le]
    have hbar0 : 0 < barδ := hbar.1
    exact ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
  obtain ⟨hℓ_diff, hconv, hnot_sc, hℓ_lip, hU, hdistinct, hqg⟩ :=
    rankDeficient_fin3_quadraticCost_properties hs hμ₁₂ hb0
  have hγ_mem : γ ∈ Ioo 0 (2 / μ₂) :=
    ⟨one_div_pos.mpr hL, div_lt_div_of_pos_right one_lt_two hL⟩
  have hFixSet : reducedFixedSet (univ : Set (EuclideanSpace ℝ (Fin 3)))
      (feedbackReducedOp γ id (quadraticCost Q b)) = minimizerSet (quadraticCost Q b) :=
    feedbackOpt_reducedFixedSet_eq_minimizerSet hγ_mem.1.ne' hℓ_diff differentiable_id hconv
  have hnot_contr : ∀ cS : ℝ,
      ¬ ReducedContractive univ (feedbackReducedOp γ id (quadraticCost Q b)) cS := by
    obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ := hdistinct
    rw [← hFixSet] at hu₁ hu₂
    exact not_reducedContractive_of_nontrivial_reducedFixedSet hu₁ hu₂ hne
  have hfast : ∀ u z : EuclideanSpace ℝ (Fin 3),
      dist (linearPlant κ z u) (id u) ≤ (1 - κ) * dist z (id u) :=
    fun u z ↦ (dist_linearPlant_right hκ_Ioo.2.le z u).le
  have hid_lip : ∀ u u' : EuclideanSpace ℝ (Fin 3), ‖id u - id u'‖ ≤ 1 * ‖u - u'‖ :=
    fun u u' ↦ by simp
  refine ⟨hγ_Icc, hbar, hδ, hnot_sc, hdistinct, hnot_contr,
    feedbackOpt_convex_quadraticGrowth_convergence_euclidean hs hL hcF hL zero_lt_one hℓ_diff
      differentiable_id hconv hU hqg hℓ_lip hfast hℓ_lip hid_lip hγ_mem hδ,
    fun u₀ z₀ ↦ (feedbackOpt_convex_quadraticGrowth_tendsto hs hL hcF hL zero_lt_one hℓ_diff
      differentiable_id hconv hU hqg hℓ_lip hfast hℓ_lip hid_lip hγ_mem hδ u₀ z₀).2.2⟩

section UnitDeltaInstability

private def unitDeltaModalMatrix (μγ κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -μγ], ![κ, 1 - κ]]

private lemma det_unitDeltaModalMatrix (μγ κ : ℝ) :
    (unitDeltaModalMatrix μγ κ).det = 1 + (μγ - 1) * κ := by
  rw [unitDeltaModalMatrix, Matrix.det_fin_two]; simp; ring

private lemma one_add_mul_le_pow {r : ℝ} (hr : 0 ≤ r) (t : ℕ) :
    1 + (t : ℝ) * r ≤ (1 + r) ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    push_cast; rw [pow_succ]
    have hmul : (1 + (k : ℝ) * r) * (1 + r) ≤ (1 + r) ^ k * (1 + r) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hk_r2 : 0 ≤ (k : ℝ) * r ^ 2 := by positivity
    linarith [show (1 + (k : ℝ) * r) * (1 + r) = 1 + ((k : ℝ) + 1) * r + (k : ℝ) * r ^ 2 by ring]

private lemma coord_two_pow_unitDelta {d₀ d₁ d₂ γ κ : ℝ}
    (u₀ z₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ) :
    let ℓ := quadraticCost (Matrix.diagonal ![d₀, d₁, d₂]) 0
    let traj := feedbackClosedLoopTrajectory 1 γ id ℓ (linearPlant κ) u₀ z₀
    ![(traj t).1.ofLp 2, (traj t).2.ofLp 2] =
      ((unitDeltaModalMatrix (γ * d₂) κ) ^ t) *ᵥ ![u₀.ofLp 2, z₀.ofLp 2] := by
  intro ℓ traj
  induction t with
  | zero => ext i; fin_cases i <;> simp [traj]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    have hstep : traj (k + 1) =
        ((traj k).1 - γ • gradient ℓ (traj k).2, linearPlant κ (traj k).2 (traj k).1) := by
      simpa [traj] using feedbackClosedLoopStep_id 1 γ ℓ (linearPlant κ) (traj k).1 (traj k).2
    have hgrad : (gradient ℓ (traj k).2).ofLp 2 = d₂ * (traj k).2.ofLp 2 := by
      rw [gradient_quadraticCost (Matrix.isSymm_diagonal ![d₀, d₁, d₂])]; simp
    ext i
    fin_cases i
    · simp [hstep, hgrad, unitDeltaModalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [hstep, unitDeltaModalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

private lemma modal_entry_col0 {d₀ d₁ d₂ γ κ : ℝ} (t : ℕ) (i : Fin 2) :
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
    let ℓ := quadraticCost (Matrix.diagonal ![d₀, d₁, d₂]) 0
    let traj := feedbackClosedLoopTrajectory 1 γ id ℓ (linearPlant κ) e₂ 0
    ((unitDeltaModalMatrix (γ * d₂) κ) ^ t) i 0 =
      ![(traj t).1.ofLp 2, (traj t).2.ofLp 2] i := by
  intro e₂ ℓ traj
  have h := congr_fun (coord_two_pow_unitDelta (d₀ := d₀) (d₁ := d₁) (d₂ := d₂) (γ := γ) (κ := κ)
    e₂ 0 t) i
  have he₂ : e₂.ofLp 2 = 1 := by simp [e₂]
  have hz₀ : (0 : EuclideanSpace ℝ (Fin 3)).ofLp 2 = 0 := rfl
  rw [he₂, hz₀] at h
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm

private lemma modal_entry_col1 {d₀ d₁ d₂ γ κ : ℝ} (t : ℕ) (i : Fin 2) :
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
    let ℓ := quadraticCost (Matrix.diagonal ![d₀, d₁, d₂]) 0
    let traj := feedbackClosedLoopTrajectory 1 γ id ℓ (linearPlant κ) 0 e₂
    ((unitDeltaModalMatrix (γ * d₂) κ) ^ t) i 1 =
      ![(traj t).1.ofLp 2, (traj t).2.ofLp 2] i := by
  intro e₂ ℓ traj
  have h := congr_fun (coord_two_pow_unitDelta (d₀ := d₀) (d₁ := d₁) (d₂ := d₂) (γ := γ) (κ := κ)
    0 e₂ t) i
  have he₂ : e₂.ofLp 2 = 1 := by simp [e₂]
  have hu₀ : (0 : EuclideanSpace ℝ (Fin 3)).ofLp 2 = 0 := rfl
  rw [he₂, hu₀] at h
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm

/-- **Unbounded closed-loop instability at $\delta = 1$ without timescale separation**: for the
three-dimensional positive-definite benchmark $Q = \mathrm{diag}(1, 3, 5)$, $b = 0$, optimal
gradient step size $\gamma = 2/(1 + 5) = 1/3$, and *every* plant gain $\kappa > 0$ (in particular
every $\kappa \in (0, 1)$ and every $\kappa \in [1/10, 9/10]$), there exist initial states
$(u_0, z_0) \in \mathbb{R}^3 \times \mathbb{R}^3$ whose unseparated ($\delta = 1$) closed-loop
control trajectory is unbounded. -/
theorem exists_unbounded_trajectory_at_unit_delta {κ : ℝ} (hκ : 0 < κ) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 3, 5]
    ∃ u₀ z₀ : EuclideanSpace ℝ (Fin 3), ∀ B : ℝ, ∃ t : ℕ,
      B < ‖(feedbackClosedLoopTrajectory 1 (1 / 3) id (quadraticCost Q 0)
        (linearPlant κ) u₀ z₀ t).1‖ := by
  intro Q
  by_contra! hbdd
  let ℓ := quadraticCost Q 0
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  obtain ⟨B₁, hB₁⟩ := hbdd e₂ 0
  obtain ⟨B₂, hB₂⟩ := hbdd 0 e₂
  let B : ℝ := max (max B₁ B₂) 0
  have hB₁_le : B₁ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB₂_le : B₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  let A := unitDeltaModalMatrix ((1 / 3 : ℝ) * 5) κ
  have hbound_pair : ∀ u₀ z₀ : EuclideanSpace ℝ (Fin 3),
      (∀ t : ℕ, ‖(feedbackClosedLoopTrajectory 1 (1 / 3) id ℓ (linearPlant κ) u₀ z₀ t).1‖ ≤ B) →
      ∀ (t : ℕ) (i : Fin 2),
        |![(feedbackClosedLoopTrajectory 1 (1 / 3) id ℓ (linearPlant κ) u₀ z₀ t).1.ofLp 2,
           (feedbackClosedLoopTrajectory 1 (1 / 3) id ℓ (linearPlant κ) u₀ z₀ t).2.ofLp 2] i| ≤
          2 * B := by
    intro u₀ z₀ huB t i
    let traj := feedbackClosedLoopTrajectory 1 (1 / 3) id ℓ (linearPlant κ) u₀ z₀
    have hu_le : ∀ k : ℕ, |(traj k).1.ofLp 2| ≤ B := fun k ↦ by
      have hc : |(traj k).1.ofLp 2| ≤ ‖(traj k).1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (traj k).1 2
      exact hc.trans (huB k)
    have hB0 : 0 ≤ B := le_max_right _ _
    have h2B : B ≤ 2 * B := by linarith
    fin_cases i
    · change |(traj t).1.ofLp 2| ≤ 2 * B
      exact (hu_le t).trans h2B
    · have hs := feedbackClosedLoopStep_id 1 (1 / 3) ℓ (linearPlant κ) (traj t).1 (traj t).2
      have hgrad : (gradient ℓ (traj t).2).ofLp 2 = 5 * (traj t).2.ofLp 2 := by
        rw [gradient_quadraticCost (Matrix.isSymm_diagonal ![(1 : ℝ), 3, 5])]; simp
      have hc := congr_arg (fun p ↦ p.1.ofLp 2) hs
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad] at hc
      change (traj (t + 1)).1.ofLp 2 = _ at hc
      have hz_eq : (traj t).2.ofLp 2 =
          (3 / 5 : ℝ) * ((traj t).1.ofLp 2 - (traj (t + 1)).1.ofLp 2) := by linarith
      change |(traj t).2.ofLp 2| ≤ 2 * B
      rw [hz_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
      have htri := (abs_sub ((traj t).1.ofLp 2) ((traj (t + 1)).1.ofLp 2)).trans
        (add_le_add (hu_le t) (hu_le (t + 1)))
      linarith
  have hA_le : ∀ (t : ℕ) (i j : Fin 2), |(A ^ t) i j| ≤ 2 * B := fun t i j ↦ by
    fin_cases j
    · change |(A ^ t) i 0| ≤ 2 * B
      rw [modal_entry_col0 (d₀ := 1) (d₁ := 3) (d₂ := 5) (γ := 1 / 3) (κ := κ) t i]
      exact hbound_pair e₂ 0 (fun k ↦ (hB₁ k).trans hB₁_le) t i
    · change |(A ^ t) i 1| ≤ 2 * B
      rw [modal_entry_col1 (d₀ := 1) (d₁ := 3) (d₂ := 5) (γ := 1 / 3) (κ := κ) t i]
      exact hbound_pair 0 e₂ (fun k ↦ (hB₂ k).trans hB₂_le) t i
  have hB0 : 0 ≤ B := le_max_right _ _
  have hdet_le : ∀ t : ℕ, (1 + (2 / 3 : ℝ) * κ) ^ t ≤ 8 * B ^ 2 := fun t ↦ by
    have hdetA : A.det = 1 + (2 / 3 : ℝ) * κ := by rw [det_unitDeltaModalMatrix]; ring
    calc (1 + (2 / 3 : ℝ) * κ) ^ t
        = (A ^ t) 0 0 * (A ^ t) 1 1 - (A ^ t) 0 1 * (A ^ t) 1 0 := by
          rw [← hdetA, ← Matrix.det_pow, Matrix.det_fin_two]
      _ ≤ |(A ^ t) 0 0 * (A ^ t) 1 1 - (A ^ t) 0 1 * (A ^ t) 1 0| := le_abs_self _
      _ ≤ |(A ^ t) 0 0 * (A ^ t) 1 1| + |(A ^ t) 0 1 * (A ^ t) 1 0| := abs_sub _ _
      _ = |(A ^ t) 0 0| * |(A ^ t) 1 1| + |(A ^ t) 0 1| * |(A ^ t) 1 0| := by
          rw [abs_mul, abs_mul]
      _ ≤ (2 * B) * (2 * B) + (2 * B) * (2 * B) :=
          add_le_add (mul_le_mul (hA_le t 0 0) (hA_le t 1 1) (abs_nonneg _) (by positivity))
            (mul_le_mul (hA_le t 0 1) (hA_le t 1 0) (abs_nonneg _) (by positivity))
      _ = 8 * B ^ 2 := by ring
  have hr : 0 < (2 / 3 : ℝ) * κ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((8 * B ^ 2) / ((2 / 3 : ℝ) * κ))
  linarith [(div_lt_iff₀ hr).mp hN, one_add_mul_le_pow hr.le N, hdet_le N]

/-- At unit timescale parameter $\delta = 1$, the strongly convex benchmark closed-loop system fails
to converge to the unique minimizer $0$ for every $\kappa > 0$. -/
theorem not_forall_tendsto_at_unit_delta {κ : ℝ} (hκ : 0 < κ) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 3, 5]
    ¬ ∀ u₀ z₀ : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun t ↦
        (feedbackClosedLoopTrajectory 1 (1 / 3) id (quadraticCost Q 0)
          (linearPlant κ) u₀ z₀ t).1)
        atTop (𝓝 0) := by
  intro Q hall
  obtain ⟨u₀, z₀, hunb⟩ := exists_unbounded_trajectory_at_unit_delta hκ
  let uSeq : ℕ → ℝ := fun k ↦
    ‖(feedbackClosedLoopTrajectory 1 (1 / 3) id (quadraticCost Q 0)
      (linearPlant κ) u₀ z₀ k).1‖
  have hlim : Tendsto uSeq atTop (𝓝 0) := by simpa [uSeq] using (hall u₀ z₀).norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let S := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ uSeq
  obtain ⟨t, ht⟩ := hunb (S + 1)
  change S + 1 < uSeq t at ht
  by_cases hlt : t < N + 1
  · linarith [Finset.le_sup' uSeq (Finset.mem_range.mpr hlt)]
  · have hd := hN t (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
    have hS0 : 0 ≤ S :=
      (norm_nonneg _).trans (Finset.le_sup' uSeq (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
    linarith

/-- **Necessity of timescale separation (strongly convex contrast theorem)**: for
$Q = \mathrm{diag}(1, 3, 5)$, $b = 0$, $\gamma = 2/(1 + 5) = 1/3$, and every plant gain
$\kappa \in (0, 1)$,
1. the standalone reduced gradient system contracts globally to $0$ at exact geometric rate
   $(2/3)^t$,
2. the timescale-separated closed-loop system with $\delta = \frac{999}{1000} \bar{\delta}$
   converges globally at a linear rate to $(0, 0)$, and
3. the unseparated closed-loop system at $\delta = 1$ fails to converge globally to $0$. -/
theorem unit_delta_instability_vs_reduced_contraction {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 3, 5]
    let ℓ := quadraticCost Q 0
    let γ : ℝ := 1 / 3
    let barδ : ℝ := scTimescaleBound γ 1 5 (1 - κ) 1 5
    let δ : ℝ := (999 / 1000 : ℝ) * barδ
    (∀ (u₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ),
      ‖reducedTrajectory (feedbackReducedOp γ id ℓ) u₀ t‖ ≤ (2 / 3 : ℝ) ^ t * ‖u₀‖) ∧
      (∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (u₀ z₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ),
        ‖WithLp.toLp 2
          ![‖(feedbackClosedLoopTrajectory δ γ id ℓ (linearPlant κ) u₀ z₀ t).1‖,
            dist (feedbackClosedLoopTrajectory δ γ id ℓ (linearPlant κ) u₀ z₀ t).2
              (feedbackClosedLoopTrajectory δ γ id ℓ (linearPlant κ) u₀ z₀ t).1]‖ ≤
        C * ρ ^ t * ‖WithLp.toLp 2 ![‖u₀‖, dist z₀ u₀]‖) ∧
      (¬ ∀ u₀ z₀ : EuclideanSpace ℝ (Fin 3),
        Tendsto (fun t ↦
          (feedbackClosedLoopTrajectory 1 γ id ℓ (linearPlant κ) u₀ z₀ t).1)
          atTop (𝓝 0)) := by
  intro Q ℓ γ barδ δ
  obtain ⟨hℓ_diff, hsc, hℓ_lip, _⟩ :=
    positiveDefinite_fin3_quadraticCost_properties (μ₁ := 1) (μ₂ := 3) (μ₃ := 5)
      zero_lt_one (by norm_num) (by norm_num) 0
  have hγ_eq : γ = 2 / (1 + 5 : ℝ) := by dsimp [γ]; norm_num
  have hγ_mem : γ ∈ Ioc 0 (2 / (1 + 5 : ℝ)) := by rw [hγ_eq]; exact ⟨by norm_num, le_rfl⟩
  have hmargin : 1 - scContractionMargin γ 1 5 = (2 / 3 : ℝ) := by
    rw [scContractionMargin_def]
    have hrad : 1 - γ * 2 * 1 * 5 / (1 + 5) = (2 / 3 : ℝ) ^ 2 := by dsimp [γ]; norm_num
    rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; ring
  have hred_rate : ∀ (u₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ),
      ‖reducedTrajectory (feedbackReducedOp γ id ℓ) u₀ t‖ ≤ (2 / 3 : ℝ) ^ t * ‖u₀‖ := by
    intro u₀ t
    induction t with
    | zero => simp
    | succ k ih =>
      rw [reducedTrajectory_succ]
      have hstep := norm_gradient_step_sub_le_scContractionMargin (s := 1) (L := 5) zero_lt_one
        (by norm_num) hℓ_diff hsc hℓ_lip hγ_mem.1.le hγ_mem.2
        (reducedTrajectory (feedbackReducedOp γ id ℓ) u₀ k) 0
      have h0 : (0 : EuclideanSpace ℝ (Fin 3)) - γ • gradient ℓ 0 = 0 := by
        rw [gradient_quadraticCost (Matrix.isSymm_diagonal ![(1 : ℝ), 3, 5])]; simp
      have hrew : reducedTrajectory (feedbackReducedOp γ id ℓ) u₀ k +
          feedbackReducedOp γ id ℓ (reducedTrajectory (feedbackReducedOp γ id ℓ) u₀ k) =
          reducedTrajectory (feedbackReducedOp γ id ℓ) u₀ k -
            γ • gradient ℓ (reducedTrajectory (feedbackReducedOp γ id ℓ) u₀ k) := by
        rw [feedbackReducedOp_def, neg_smul, ← sub_eq_add_neg]; rfl
      rw [hrew]
      rw [h0, sub_zero, sub_zero, hmargin] at hstep
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq
        (by rw [pow_succ', mul_assoc]))
  have hmin0 : IsMinOn (ℓ ∘ (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))) univ 0 := by
    have hconv : ConvexOn ℝ univ ℓ :=
      convexOn_quadraticCost_diagonal (by intro i; fin_cases i <;> norm_num) 0
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ minimizerSet ℓ := by
      rw [minimizerSet_eq_zero_locus_gradient hℓ_diff hconv]
      change gradient ℓ 0 = 0
      rw [gradient_quadraticCost (Matrix.isSymm_diagonal ![(1 : ℝ), 3, 5])]; simp
    exact mem_minimizerSet_iff.mp h0_mem
  have hbar : barδ ∈ Ioo (0 : ℝ) 1 := by
    dsimp [barδ]; rw [hγ_eq]; exact scTimescaleBound_lt_one_of_step_eq zero_lt_one (by norm_num) hκ
  have hδ : δ ∈ Ioo 0 (min barδ 1) := by
    rw [min_eq_left hbar.2.le]
    have hbar0 : 0 < barδ := hbar.1
    exact ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
  have hcF : 1 - κ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hκ.2, sub_lt_self 1 hκ.1⟩
  have hfast : ∀ u z : EuclideanSpace ℝ (Fin 3),
      dist (linearPlant κ z u) (id u) ≤ (1 - κ) * dist z (id u) :=
    fun u z ↦ (dist_linearPlant_right hκ.2.le z u).le
  have hid_lip : ∀ u u' : EuclideanSpace ℝ (Fin 3), ‖id u - id u'‖ ≤ 1 * ‖u - u'‖ :=
    fun u u' ↦ by simp
  obtain ⟨C, hC, ρ, hρ, hSep⟩ :=
    feedbackOpt_stronglyConvex_convergence_of_isMinOn zero_lt_one (by norm_num) hcF (by norm_num)
      zero_lt_one hℓ_diff differentiable_id hsc hℓ_lip hfast hℓ_lip hid_lip hγ_mem hδ hmin0
  refine ⟨hred_rate, ⟨C, hC, ρ, hρ, fun u₀ z₀ t ↦ ?_⟩, not_forall_tendsto_at_unit_delta hκ.1⟩
  have ht := hSep u₀ z₀ t
  simp only [dist_zero_right, id_eq] at ht
  exact ht

/-- **Non-vanishing optimality residual at $\delta = 1$ in the rank-deficient convex benchmark**:
for $Q = \mathrm{diag}(0, 1, 5)$, $b = 0$, $\gamma = 1/5$, and *every* plant gain
$\kappa \in \mathbb{R}$, the unseparated ($\delta = 1$) closed-loop system fails to drive the
optimality residual $\|\nabla \ell(u_t)\|$ to zero across all initial states. -/
theorem not_forall_grad_tendsto_at_unit_delta_psd (κ : ℝ) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(0 : ℝ), 1, 5]
    ¬ ∀ u₀ z₀ : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun t ↦
        ‖gradient (quadraticCost Q 0)
          (feedbackClosedLoopTrajectory 1 (1 / 5) id (quadraticCost Q 0)
            (linearPlant κ) u₀ z₀ t).1‖)
        atTop (𝓝 0) := by
  intro Q hall
  let ℓ := quadraticCost Q 0
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  let A := unitDeltaModalMatrix ((1 / 5 : ℝ) * 5) κ
  have hlim_pair : ∀ (u₀ z₀ : EuclideanSpace ℝ (Fin 3)) (i : Fin 2),
      Tendsto (fun t ↦
        ![(feedbackClosedLoopTrajectory 1 (1 / 5) id ℓ (linearPlant κ) u₀ z₀ t).1.ofLp 2,
          (feedbackClosedLoopTrajectory 1 (1 / 5) id ℓ (linearPlant κ) u₀ z₀ t).2.ofLp 2] i)
        atTop (𝓝 0) := by
    intro u₀ z₀ i
    let traj := feedbackClosedLoopTrajectory 1 (1 / 5) id ℓ (linearPlant κ) u₀ z₀
    have hu_abs : Tendsto (fun t ↦ |(traj t).1.ofLp 2|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_)
        (by simpa using (hall u₀ z₀).const_mul (1 / 5 : ℝ))
      have hgrad : (gradient ℓ (traj t).1).ofLp 2 = 5 * (traj t).1.ofLp 2 := by
        rw [gradient_quadraticCost (Matrix.isSymm_diagonal ![(0 : ℝ), 1, 5])]; simp
      have hc : |5 * (traj t).1.ofLp 2| ≤ ‖gradient ℓ (traj t).1‖ := by
        simpa [hgrad, Real.norm_eq_abs] using PiLp.norm_apply_le (gradient ℓ (traj t).1) 2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at hc
      linarith
    have hu_lim : Tendsto (fun t ↦ (traj t).1.ofLp 2) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hu_abs)
    fin_cases i
    · change Tendsto (fun t ↦ (traj t).1.ofLp 2) atTop (𝓝 0)
      exact hu_lim
    · have hz_eq : ∀ t : ℕ, (traj t).2.ofLp 2 = (traj t).1.ofLp 2 - (traj (t + 1)).1.ofLp 2 := by
        intro t
        have hs := feedbackClosedLoopStep_id 1 (1 / 5) ℓ (linearPlant κ) (traj t).1 (traj t).2
        have hgrad : (gradient ℓ (traj t).2).ofLp 2 = 5 * (traj t).2.ofLp 2 := by
          rw [gradient_quadraticCost (Matrix.isSymm_diagonal ![(0 : ℝ), 1, 5])]; simp
        have hc := congr_arg (fun p ↦ p.1.ofLp 2) hs
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad] at hc
        change (traj (t + 1)).1.ofLp 2 = _ at hc
        linarith
      change Tendsto (fun t ↦ (traj t).2.ofLp 2) atTop (𝓝 0)
      rw [funext hz_eq]
      simpa using hu_lim.sub (hu_lim.comp (tendsto_add_atTop_nat 1))
  have hA_lim : ∀ i j : Fin 2, Tendsto (fun t : ℕ ↦ (A ^ t) i j) atTop (𝓝 0) := fun i j ↦ by
    fin_cases j
    · refine (hlim_pair e₂ 0 i).congr fun t ↦ (modal_entry_col0 (d₀ := 0) (d₁ := 1) (d₂ := 5)
        (γ := 1 / 5) (κ := κ) t i).symm
    · refine (hlim_pair 0 e₂ i).congr fun t ↦ (modal_entry_col1 (d₀ := 0) (d₁ := 1) (d₂ := 5)
        (γ := 1 / 5) (κ := κ) t i).symm
  have hdet_zero : Tendsto (fun t : ℕ ↦ (A ^ t).det) atTop (𝓝 0) := by
    have hsub := ((hA_lim 0 0).mul (hA_lim 1 1)).sub ((hA_lim 0 1).mul (hA_lim 1 0))
    simpa only [Matrix.det_fin_two, mul_zero, sub_zero] using hsub
  have hdet_one : ∀ t : ℕ, (A ^ t).det = 1 := fun t ↦ by
    rw [Matrix.det_pow, det_unitDeltaModalMatrix]; norm_num
  have hdet_const : Tendsto (fun t : ℕ ↦ (A ^ t).det) atTop (𝓝 1) := by
    simp [hdet_one]
  have h01_eq : (0 : ℝ) = 1 := tendsto_nhds_unique hdet_zero hdet_const
  norm_num at h01_eq

end UnitDeltaInstability

end LinearPlantBenchmarks

end Papers.arxiv_2608_02443
