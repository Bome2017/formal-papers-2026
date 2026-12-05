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

public import Papers.arxiv_2608_02443.FeedbackPrelims
public import Papers.arxiv_2608_02443.StochasticTimescale

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Stochastic Feedback Optimization and Almost Sure Convergence

This module formalizes the stochastic feedback-optimization closed-loop system, its automatic
Borel measurability, and its expected linear and almost sure convergence under timescale separation
in both the strongly convex and convex quadratic-growth regimes of Carnevale, Bastianello,
Schenato, Notarstefano, and Carli (`arXiv:2608.02443`), proved under standard Lean axioms.

## Main declarations

* **Closed-loop stochastic feedback-optimization dynamics and automatic Borel measurability**:
  - `Papers.arxiv_2608_02443.stochFeedbackClosedLoopStep`,
    `Papers.arxiv_2608_02443.stochFeedbackClosedLoopTrajectory`: stochastic sensitivity-descent
    and plant recursion $u_{t+1} = u_t - \delta \gamma (D z_{\mathrm{ss}}(u_t))^* \nabla \ell(z_t)$,
    $z_{t+1} = f(z_t, u_t, r_t)$, with Euclidean transposed-Jacobian bridges
    `stochFeedbackClosedLoopStep_euclidean` and
    `stochFeedbackClosedLoopTrajectory_euclidean_fst_succ`, and exact identification
    `stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory`.
  - `Papers.arxiv_2608_02443.measurable_gradient`,
    `Papers.arxiv_2608_02443.measurable_feedbackSlowOp_uncurried`,
    `Papers.arxiv_2608_02443.measurable_feedbackSlowOp`: automatic Borel measurability of
    `gradient ℓ` and `feedbackSlowOp γ zss ℓ` without extra smoothness hypotheses on `zss`.
  - `Papers.arxiv_2608_02443.stochFastContraction_marginal_iff_sample`: equivalence between
    expected plant contraction under the marginal innovation law $\nu$ and under the i.i.d. process
    $r_t$ on $(\Omega, P)$.
* **Stochastic operator-interconnection verification**:
  - `Papers.arxiv_2608_02443.stochFeedbackOpt_forwardInvariant`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_fastFixedPointManifold`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_fastParacontractive`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_fastParacontractive_of_sample`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_isReducedOperator`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_interconnectionLipschitz`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_reducedFixedSet_eq_minimizerSet`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_reducedContractive_of_strongConvex`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_exists_reducedAveragedSubregular`.
* **Strongly convex and convex quadratic-growth stochastic feedback optimization**:
  - `Papers.arxiv_2608_02443.eq_of_isMinOn_of_strongConvexOn`,
    `Papers.arxiv_2608_02443.StochFeedbackSCConvergenceRate`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_stronglyConvex_convergence_of_isMinOn_marginal`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_stronglyConvex_convergence_of_isMinOn`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_stronglyConvex_convergence`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_stronglyConvex_convergence_marginal`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_stronglyConvex_existsUnique`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_stronglyConvex_convergence_euclidean`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_stronglyConvex_almost_sure_convergence`.
  - `Papers.arxiv_2608_02443.StochFeedbackQGConvergenceRate`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_convex_quadraticGrowth_convergence`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_convex_quadraticGrowth_convergence_marginal`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_convex_quadraticGrowth_convergence_euclidean`,
    `Papers.arxiv_2608_02443.stochFeedbackOpt_convex_quadraticGrowth_almost_sure_convergence`.

## Source correspondence

In `1st_sbm_arxiv_sp_operator.tex`, Section
:

* Section VI-B stochastic plant and closed-loop system, `\eqref{eq:stochastic_plant}`,
  `\eqref{eq:closed_loop_stochastic}`, `\eqref{eq:closed_loop_control_input_stochastic}`,
  `\eqref{eq:closed_loop_plant_stochastic}`, and `\eqref{eq:contraction_stochastic}`
  (lines 2022–2074):
  `stochFeedbackClosedLoopStep`, `stochFeedbackClosedLoopTrajectory`,
  `stochFeedbackClosedLoopStep_euclidean`, `measurable_feedbackSlowOp`,
  `stochFastContraction_marginal_iff_sample`.
* Proposition , proof bridge:
  `stochFeedbackOpt_forwardInvariant`, `stochFeedbackOpt_fastFixedPointManifold`,
  `stochFeedbackOpt_fastParacontractive`, `stochFeedbackOpt_isReducedOperator`,
  `stochFeedbackOpt_interconnectionLipschitz`,
  `stochFeedbackOpt_reducedContractive_of_strongConvex`,
  `stochFeedbackOpt_exists_reducedAveragedSubregular`.
* Proposition , Part 1 and `\eqref{eq:bpr_sc_stoch}`
  (lines 2058–2105):
  `stochFeedbackOpt_stronglyConvex_convergence_of_isMinOn`,
  `stochFeedbackOpt_stronglyConvex_convergence`,
  `stochFeedbackOpt_stronglyConvex_convergence_marginal`,
  `stochFeedbackOpt_stronglyConvex_existsUnique`,
  `stochFeedbackOpt_stronglyConvex_convergence_euclidean`,
  `stochFeedbackOpt_stronglyConvex_almost_sure_convergence`.
* Proposition , Part 2, `\eqref{eq:quadratic_growth}`, and
  `\eqref{eq:bpr_c_stoch}` (lines 2058, 2107–2147):
  `stochFeedbackOpt_convex_quadraticGrowth_convergence`,
  `stochFeedbackOpt_convex_quadraticGrowth_convergence_marginal`,
  `stochFeedbackOpt_convex_quadraticGrowth_convergence_euclidean`,
  `stochFeedbackOpt_convex_quadraticGrowth_almost_sure_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_02443

/-! ### Part 1: Closed-Loop Stochastic Feedback-Optimization Dynamics & Measurability -/

section StochClosedLoopDynamics

section GeneralHilbert

variable {EU EZ ER : Type*}
  [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]

/-- One-step update map $(u, z) \mapsto (u + \delta \mathcal{S}(u, z), f(z, u, \xi))$ of the
stochastic feedback-optimization closed-loop system driven by a realization $\xi \in E_R$,
where $\mathcal{S}(u, z) = -\gamma (D z_{\mathrm{ss}}(u))^* \nabla \ell(z)$ and $f$ is the
stochastic plant map. -/
def stochFeedbackClosedLoopStep (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → ER → EZ)
    (ξ : ER) (p : EU × EZ) : EU × EZ :=
  (p.1 + δ • feedbackSlowOp γ zss ℓ p.1 p.2, f p.2 p.1 ξ)

/-- Defining formula for `stochFeedbackClosedLoopStep`. -/
theorem stochFeedbackClosedLoopStep_def (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → ER → EZ) (ξ : ER) (p : EU × EZ) :
    stochFeedbackClosedLoopStep δ γ zss ℓ f ξ p =
      (p.1 + δ • feedbackSlowOp γ zss ℓ p.1 p.2, f p.2 p.1 ξ) := by rfl

/-- Pairwise evaluation formula for `stochFeedbackClosedLoopStep`. -/
@[simp, grind =]
theorem stochFeedbackClosedLoopStep_apply (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → ER → EZ) (ξ : ER) (u : EU) (z : EZ) :
    stochFeedbackClosedLoopStep δ γ zss ℓ f ξ (u, z) =
      (u + δ • feedbackSlowOp γ zss ℓ u z, f z u ξ) := by rfl

/-- Slow control-input component of `stochFeedbackClosedLoopStep`. -/
@[simp, grind =]
theorem stochFeedbackClosedLoopStep_fst (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → ER → EZ) (ξ : ER) (p : EU × EZ) :
    (stochFeedbackClosedLoopStep δ γ zss ℓ f ξ p).1 =
      p.1 + δ • feedbackSlowOp γ zss ℓ p.1 p.2 := by rfl

/-- Fast plant-state component of `stochFeedbackClosedLoopStep`. -/
@[simp, grind =]
theorem stochFeedbackClosedLoopStep_snd (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → ER → EZ) (ξ : ER) (p : EU × EZ) :
    (stochFeedbackClosedLoopStep δ γ zss ℓ f ξ p).2 = f p.2 p.1 ξ := by rfl

/-- Explicit sensitivity-descent unfolding
$u_{t+1} = u_t - (\delta \gamma) (D z_{\mathrm{ss}}(u_t))^* \nabla \ell(z_t)$ of
`stochFeedbackClosedLoopStep`. -/
theorem stochFeedbackClosedLoopStep_unfold (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → ER → EZ) (ξ : ER) (u : EU) (z : EZ) :
    stochFeedbackClosedLoopStep δ γ zss ℓ f ξ (u, z) =
      (u - (δ * γ) • (fderiv ℝ zss u).adjoint (gradient ℓ z), f z u ξ) := by
  rw [stochFeedbackClosedLoopStep_apply, feedbackSlowOp_def, neg_smul, smul_neg, smul_smul,
    ← sub_eq_add_neg]

/-- Exact identification of `stochFeedbackClosedLoopStep` with `stochInterconnectedStep` for slow
operator $(u, z, \xi) \mapsto \mathrm{feedbackSlowOp}(\gamma, z_{\mathrm{ss}}, \ell, u, z)$ and fast
operator $(u, z, \xi) \mapsto f(z, u, \xi)$. -/
theorem stochFeedbackClosedLoopStep_eq_stochInterconnectedStep (δ γ : ℝ) (zss : EU → EZ)
    (ℓ : EZ → ℝ) (f : EZ → EU → ER → EZ) (ξ : ER) (p : EU × EZ) :
    stochFeedbackClosedLoopStep δ γ zss ℓ f ξ p =
      stochInterconnectedStep δ (fun u z _ ↦ feedbackSlowOp γ zss ℓ u z) (fun u z η ↦ f z u η)
        ξ p := by rfl

/-- Trajectory $t \mapsto \omega \mapsto (u_t(\omega), z_t(\omega))$ of the stochastic
feedback-optimization closed-loop system driven by a random sequence $r : \mathbb{N} \to \Omega \to
E_R$ from deterministic initial control input $u_0$ and plant state $z_0$. -/
def stochFeedbackClosedLoopTrajectory {Ω : Type*} (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → ER → EZ) (r : ℕ → Ω → ER) (u₀ : EU) (z₀ : EZ) : ℕ → Ω → EU × EZ
  | 0, _ => (u₀, z₀)
  | t + 1, ω =>
    stochFeedbackClosedLoopStep δ γ zss ℓ f (r t ω)
      (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω)

/-- Initial condition $(u_0, z_0)$ of `stochFeedbackClosedLoopTrajectory`. -/
@[simp, grind =]
theorem stochFeedbackClosedLoopTrajectory_zero {Ω : Type*} (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → ER → EZ) (r : ℕ → Ω → ER) (u₀ : EU) (z₀ : EZ) (ω : Ω) :
    stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ 0 ω = (u₀, z₀) := by rfl

/-- One-step recurrence of `stochFeedbackClosedLoopTrajectory`. -/
@[simp, grind =]
theorem stochFeedbackClosedLoopTrajectory_succ {Ω : Type*} (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ)
    (f : EZ → EU → ER → EZ) (r : ℕ → Ω → ER) (u₀ : EU) (z₀ : EZ) (t : ℕ) (ω : Ω) :
    stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ (t + 1) ω =
      stochFeedbackClosedLoopStep δ γ zss ℓ f (r t ω)
        (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω) := by rfl

/-- Slow control-input recurrence along `stochFeedbackClosedLoopTrajectory`. -/
theorem stochFeedbackClosedLoopTrajectory_fst_succ {Ω : Type*} (δ γ : ℝ) (zss : EU → EZ)
    (ℓ : EZ → ℝ) (f : EZ → EU → ER → EZ) (r : ℕ → Ω → ER) (u₀ : EU) (z₀ : EZ) (t : ℕ) (ω : Ω) :
    (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ (t + 1) ω).1 =
      (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).1 +
        δ • feedbackSlowOp γ zss ℓ
          (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).1
          (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).2 := by rfl

/-- Fast plant-state recurrence along `stochFeedbackClosedLoopTrajectory`. -/
theorem stochFeedbackClosedLoopTrajectory_snd_succ {Ω : Type*} (δ γ : ℝ) (zss : EU → EZ)
    (ℓ : EZ → ℝ) (f : EZ → EU → ER → EZ) (r : ℕ → Ω → ER) (u₀ : EU) (z₀ : EZ) (t : ℕ) (ω : Ω) :
    (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ (t + 1) ω).2 =
      f (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).2
        (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).1 (r t ω) := by rfl

/-- Exact identification of `stochFeedbackClosedLoopTrajectory` with
`stochInterconnectedTrajectory` for slow operator $(u, z, \_) \mapsto
\mathrm{feedbackSlowOp}(\gamma, z_{\mathrm{ss}}, \ell, u, z)$ and fast operator
$(u, z, \xi) \mapsto f(z, u, \xi)$. -/
theorem stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory {Ω : Type*} (δ γ : ℝ)
    (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → ER → EZ) (r : ℕ → Ω → ER) (u₀ : EU) (z₀ : EZ)
    (t : ℕ) (ω : Ω) :
    stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω =
      stochInterconnectedTrajectory δ (fun u z _ ↦ feedbackSlowOp γ zss ℓ u z)
        (fun u z ξ ↦ f z u ξ) r u₀ z₀ t ω := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [stochFeedbackClosedLoopTrajectory_succ, ih]; rfl

/-- At zero timescale parameter $\delta = 0$, the slow control state of
`stochFeedbackClosedLoopTrajectory` remains frozen at $u_0$ for all $t \in \mathbb{N}$ and
$\omega \in \Omega$. -/
theorem stochFeedbackClosedLoopTrajectory_zero_delta_fst {Ω : Type*} (γ : ℝ) (zss : EU → EZ)
    (ℓ : EZ → ℝ) (f : EZ → EU → ER → EZ) (r : ℕ → Ω → ER) (u₀ : EU) (z₀ : EZ) (t : ℕ) (ω : Ω) :
    (stochFeedbackClosedLoopTrajectory 0 γ zss ℓ f r u₀ z₀ t ω).1 = u₀ := by
  rw [stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory]
  exact stochInterconnectedTrajectory_zero_delta_fst _ _ r u₀ z₀ t ω

end GeneralHilbert

/-- When $z_{\mathrm{ss}} = \mathrm{id}$, `stochFeedbackClosedLoopStep` updates the control input
by $u - (\delta \gamma) \nabla \ell(z)$. -/
theorem stochFeedbackClosedLoopStep_id {E ER : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (δ γ : ℝ) (ℓ : E → ℝ) (f : E → E → ER → E)
    (ξ : ER) (u z : E) :
    stochFeedbackClosedLoopStep δ γ (id : E → E) ℓ f ξ (u, z) =
      (u - (δ * γ) • gradient ℓ z, f z u ξ) := by
  rw [stochFeedbackClosedLoopStep_unfold, (hasFDerivAt_id u).fderiv]
  have hadj : (ContinuousLinearMap.id ℝ E).adjoint (gradient ℓ z) = gradient ℓ z := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply]
  rw [hadj]

/-- Euclidean transposed-Jacobian form of `stochFeedbackClosedLoopStep`: on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`, the control update equals
$u - (\delta \gamma) (J_{z_{\mathrm{ss}}}(u))^\top \nabla \ell(z)$ and the plant update equals
$f(z, u, \xi)$. -/
theorem stochFeedbackClosedLoopStep_euclidean {n m : ℕ} {ER : Type*} (δ γ : ℝ)
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ℓ : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ER → EuclideanSpace ℝ (Fin m))
    (ξ : ER) (u : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    stochFeedbackClosedLoopStep δ γ zss ℓ f ξ (u, z) =
      (u - (δ * γ) • WithLp.toLp 2 ((jacobianMatrix zss u)ᵀ *ᵥ (gradient ℓ z).ofLp),
       f z u ξ) := by
  rw [stochFeedbackClosedLoopStep_apply, feedbackSlowOp_euclidean_eq_transpose_mulVec, neg_smul,
    smul_neg, smul_smul, ← sub_eq_add_neg]

/-- Slow control-input recurrence in Euclidean transposed-Jacobian coordinates along
`stochFeedbackClosedLoopTrajectory`. -/
theorem stochFeedbackClosedLoopTrajectory_euclidean_fst_succ {Ω ER : Type*} {n m : ℕ} (δ γ : ℝ)
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ℓ : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ER → EuclideanSpace ℝ (Fin m))
    (r : ℕ → Ω → ER) (u₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin m))
    (t : ℕ) (ω : Ω) :
    (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ (t + 1) ω).1 =
      (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).1 -
        (δ * γ) • WithLp.toLp 2
          ((jacobianMatrix zss (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).1)ᵀ *ᵥ
            (gradient ℓ (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).2).ofLp) := by
  have h := stochFeedbackClosedLoopStep_euclidean δ γ zss ℓ f (r t ω)
    (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).1
    (stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀ t ω).2
  simpa using congr_arg Prod.fst h

/-- Automatic Borel measurability of `gradient ℓ` on any Borel real Hilbert space, obtained by
composing `measurable_fderiv ℝ ℓ` with the Riesz representation isometric equivalence
`(toDual ℝ EZ).symm`. -/
theorem measurable_gradient {EZ : Type*} [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ]
    [CompleteSpace EZ] [MeasurableSpace EZ] [BorelSpace EZ] (ℓ : EZ → ℝ) :
    Measurable (gradient ℓ) :=
  (toDual ℝ EZ).symm.continuous.measurable.comp (measurable_fderiv ℝ ℓ)

/-- Automatic joint Borel measurability of `(u, z) ↦ feedbackSlowOp γ zss ℓ u z` on any
finite-dimensional Borel real inner-product spaces, without requiring continuous differentiability
of `zss` or `ℓ`. -/
theorem measurable_feedbackSlowOp_uncurried {EU EZ : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
    [MeasurableSpace EU] [BorelSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [FiniteDimensional ℝ EZ]
    [MeasurableSpace EZ] [BorelSpace EZ]
    (γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) :
    Measurable (fun q : EU × EZ ↦ feedbackSlowOp γ zss ℓ q.1 q.2) := by
  have hadj : Measurable (fun q : EU × EZ ↦ (fderiv ℝ zss q.1).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.measurable.comp
      ((measurable_fderiv ℝ zss).comp measurable_fst)
  have hgrad : Measurable (fun q : EU × EZ ↦ gradient ℓ q.2) :=
    (measurable_gradient ℓ).comp measurable_snd
  have happ : Measurable (fun q : EU × EZ ↦ (fderiv ℝ zss q.1).adjoint (gradient ℓ q.2)) :=
    ContinuousLinearMap.measurable_apply₂.comp (hadj.prodMk hgrad)
  have heq : (fun q : EU × EZ ↦ feedbackSlowOp γ zss ℓ q.1 q.2) =
      fun q ↦ -γ • (fderiv ℝ zss q.1).adjoint (gradient ℓ q.2) :=
    funext fun q ↦ feedbackSlowOp_def γ zss ℓ q.1 q.2
  rw [heq]
  exact happ.const_smul (-γ)

/-- Automatic joint Borel measurability of `(u, z, ξ) ↦ feedbackSlowOp γ zss ℓ u z` on
`EU × EZ × ER` for any measurable space `ER` and finite-dimensional Borel real inner-product spaces
`EU` and `EZ`. -/
theorem measurable_feedbackSlowOp {EU EZ ER : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
    [MeasurableSpace EU] [BorelSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [FiniteDimensional ℝ EZ]
    [MeasurableSpace EZ] [BorelSpace EZ]
    [MeasurableSpace ER] (γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) :
    Measurable (fun p : EU × EZ × ER ↦ feedbackSlowOp γ zss ℓ p.1 p.2.1) :=
  (measurable_feedbackSlowOp_uncurried γ zss ℓ).comp (measurable_fst.prodMk measurable_snd.fst)

/-- Equivalence between expected plant contraction under the marginal innovation law $\nu$ and
expected plant contraction along every step $t \in \mathbb{N}$ of an i.i.d. innovation sequence
`IsIIDSample r ν P`. -/
theorem stochFastContraction_marginal_iff_sample {Ω EU EZ ER : Type*}
    [MeasurableSpace Ω] [MeasurableSpace EU]
    [PseudoMetricSpace EZ] [MeasurableSpace EZ] [BorelSpace EZ] [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    (hr : IsIIDSample r ν P) {cF : ℝ} {zss : EU → EZ} {f : EZ → EU → ER → EZ}
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2)) :
    (∀ (z : EZ) (u : EU),
      Integrable (fun ξ ↦ dist (f z u ξ) (zss u)) ν ∧
        (∫ ξ, dist (f z u ξ) (zss u) ∂ν) ≤ cF * dist z (zss u)) ↔
    (∀ (z : EZ) (u : EU) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u)) := by
  have hg_meas : ∀ (z : EZ) (u : EU), Measurable (fun ξ : ER ↦ dist (f z u ξ) (zss u)) :=
    fun z u ↦ (Continuous.measurable (continuous_id.dist continuous_const)).comp
      (hf_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  refine ⟨fun h z u t ↦ ?_, fun h z u ↦ ?_⟩
  · obtain ⟨hint, hle⟩ := h z u
    rw [← hr.map_eq t] at hint hle
    have hintP : Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P :=
      (integrable_map_measure (hg_meas z u).aestronglyMeasurable (hr.measurable t).aemeasurable).mp
        hint
    rw [integral_map (hr.measurable t).aemeasurable (hg_meas z u).aestronglyMeasurable] at hle
    exact ⟨hintP, hle⟩
  · obtain ⟨hintP, hleP⟩ := h z u 0
    rw [← hr.map_eq 0]
    have hint : Integrable (fun ξ ↦ dist (f z u ξ) (zss u)) (Measure.map (r 0) P) :=
      (integrable_map_measure (hg_meas z u).aestronglyMeasurable
        (hr.measurable 0).aemeasurable).mpr hintP
    rw [integral_map (hr.measurable 0).aemeasurable (hg_meas z u).aestronglyMeasurable]
    exact ⟨hint, hleP⟩

end StochClosedLoopDynamics

/-! ### Part 2: Stochastic Operator-Interconnection Bridge Lemmas -/

section StochInterconnectionBridge

/-- Unconstrained state spaces `Set.univ` and `Set.univ` are stochastically forward invariant under
`(u, z, _) ↦ feedbackSlowOp γ zss ℓ u z` and `(u, z, ξ) ↦ f z u ξ` for any innovation support
`D : Set ER`. -/
theorem stochFeedbackOpt_forwardInvariant {EU EZ ER : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]
    (D : Set ER) (γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → ER → EZ) :
    StochForwardInvariant (univ : Set EU) (univ : Set EZ) D
      (fun u z _ ↦ feedbackSlowOp γ zss ℓ u z) (fun u z ξ ↦ f z u ξ) :=
  stochForwardInvariant_univ D _ _

/-- Under steady-state invariance $f(z_{\mathrm{ss}}(u), u, \xi) = z_{\mathrm{ss}}(u)$ for all
$u \in E_U$ and $\xi \in D$ together with $L_{\mathrm{FIX}}$-Lipschitz continuity of
$z_{\mathrm{ss}}$, the singleton family $u \mapsto \{z_{\mathrm{ss}}(u)\}$ satisfies
`StochFastFixedPointManifold`. -/
theorem stochFeedbackOpt_fastFixedPointManifold {EU EZ ER : Type*}
    [NormedAddCommGroup EU] [NormedAddCommGroup EZ]
    {D : Set ER} {Lfix : ℝ} {zss : EU → EZ} {f : EZ → EU → ER → EZ} (hLfix : 0 < Lfix)
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖) :
    StochFastFixedPointManifold (univ : Set EU) (univ : Set EZ) D (fun u z ξ ↦ f z u ξ)
      (fun u ↦ {zss u}) Lfix where
  subset_fast _ _ := subset_univ _
  nonempty u _ := singleton_nonempty (zss u)
  isClosed _ _ := isClosed_singleton
  fixed_pt u _ z hz ξ hξ := by
    rw [mem_singleton_iff.mp hz]
    exact hzss_fixed u hξ
  Lfix_pos := hLfix
  infDist_le u _ u' _ z hz := by
    rw [mem_singleton_iff.mp hz, Metric.infDist_singleton, dist_eq_norm, dist_eq_norm]
    exact hzss_lip u u'

/-- Expected fast contraction under the marginal innovation law $\nu$ yields
`StochFastParacontractive` with respect to $u \mapsto \{z_{\mathrm{ss}}(u)\}$. -/
theorem stochFeedbackOpt_fastParacontractive {EU EZ ER : Type*} [PseudoMetricSpace EZ]
    [MeasurableSpace ER] {ν : Measure ER} {cF : ℝ} {zss : EU → EZ} {f : EZ → EU → ER → EZ}
    (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hfast_contr : ∀ (z : EZ) (u : EU),
      Integrable (fun ξ ↦ dist (f z u ξ) (zss u)) ν ∧
        (∫ ξ, dist (f z u ξ) (zss u) ∂ν) ≤ cF * dist z (zss u)) :
    StochFastParacontractive (univ : Set EU) (univ : Set EZ) (fun u z ξ ↦ f z u ξ)
      (fun u ↦ {zss u}) ν cF :=
  stochFastParacontractive_singleton_iff.mpr
    ⟨hcF, fun u _ z _ ↦ (hfast_contr z u).1, fun u _ z _ ↦ (hfast_contr z u).2⟩

/-- Expected fast contraction along an i.i.d. innovation process `IsIIDSample r ν P` yields
`StochFastParacontractive` under the marginal law $\nu$. -/
theorem stochFeedbackOpt_fastParacontractive_of_sample {Ω EU EZ ER : Type*}
    [MeasurableSpace Ω] [MeasurableSpace EU]
    [PseudoMetricSpace EZ] [MeasurableSpace EZ] [BorelSpace EZ] [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    (hr : IsIIDSample r ν P) {cF : ℝ} {zss : EU → EZ} {f : EZ → EU → ER → EZ}
    (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hfast_contr : ∀ (z : EZ) (u : EU) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u)) :
    StochFastParacontractive (univ : Set EU) (univ : Set EZ) (fun u z ξ ↦ f z u ξ)
      (fun u ↦ {zss u}) ν cF :=
  stochFeedbackOpt_fastParacontractive hcF
    ((stochFastContraction_marginal_iff_sample hr hf_meas).mpr hfast_contr)

/-- When $z_{\mathrm{ss}}$ and $\ell$ are Fréchet differentiable, the deterministic gradient step
$(u, \_) \mapsto \mathrm{feedbackReducedOp}(\gamma, z_{\mathrm{ss}}, \ell, u)$ satisfies
`IsStochReducedOperator` on $u \mapsto \{z_{\mathrm{ss}}(u)\}$. -/
theorem stochFeedbackOpt_isReducedOperator {EU EZ ER : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]
    (D : Set ER) (γ : ℝ) {zss : EU → EZ} {ℓ : EZ → ℝ}
    (hzss_diff : Differentiable ℝ zss) (hℓ_diff : Differentiable ℝ ℓ) :
    IsStochReducedOperator (univ : Set EU) (univ : Set EZ) D
      (fun u z _ ↦ feedbackSlowOp γ zss ℓ u z) (fun u ↦ {zss u})
      (fun u _ ↦ feedbackReducedOp γ zss ℓ u) :=
  fun u _ z _ hz _ _ ↦ by
    rw [mem_singleton_iff.mp hz]
    exact (feedbackSlowOp_zss_eq_feedbackReducedOp γ (hzss_diff u) (hℓ_diff (zss u))).symm

/-- Uniform-in-$\xi$ Lipschitz interconnection constants $L_{\mathcal{S}} = \gamma L_{\mathrm{FIX}}
L_\ell$ and $L_{\mathcal{R}} = \gamma L$ for `feedbackSlowOp` and `feedbackReducedOp`. -/
theorem stochFeedbackOpt_interconnectionLipschitz {EU EZ ER : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]
    (D : Set ER) {γ L Lfix Lℓ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ}
    (hγ : 0 < γ) (hL : 0 < L) (hLfix : 0 < Lfix) (hLℓ : 0 < Lℓ)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖) :
    StochInterconnectionLipschitz (univ : Set EU) (univ : Set EZ) D
      (fun u z _ ↦ feedbackSlowOp γ zss ℓ u z) (fun u _ ↦ feedbackReducedOp γ zss ℓ u)
      (γ * Lfix * Lℓ) (γ * L) where
  LS_pos := by positivity
  LR_pos := by positivity
  norm_slow_sub_le u _ z _ z' _ _ _ :=
    norm_feedbackSlowOp_sub_le hγ.le hLfix.le hzss_lip hℓ_lip u z z'
  norm_reduced_sub_le u _ u' _ _ _ :=
    norm_feedbackReducedOp_sub_le hγ.le hred_lip u u'

/-- Identification of `stochReducedFixedSet univ D (fun u _ ↦ feedbackReducedOp γ zss ℓ u)` with
`minimizerSet (ℓ ∘ zss)` whenever `D.Nonempty`, $\gamma \ne 0$, and $\ell \circ z_{\mathrm{ss}}$ is
convex and differentiable. -/
theorem stochFeedbackOpt_reducedFixedSet_eq_minimizerSet {EU EZ ER : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {D : Set ER} (hD : D.Nonempty) {γ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ}
    (hγ : γ ≠ 0) (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss)) :
    stochReducedFixedSet (univ : Set EU) D (fun u _ ↦ feedbackReducedOp γ zss ℓ u) =
      minimizerSet (ℓ ∘ zss) := by
  obtain ⟨ξ₀, hξ₀⟩ := hD
  rw [minimizerSet_eq_zero_locus_neg_smul_gradient hγ (hℓ_diff.comp hzss_diff) hconv]
  ext u
  simp only [mem_stochReducedFixedSet_iff, mem_univ, true_and, feedbackReducedOp_def,
    Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h ξ₀ hξ₀, fun h _ _ ↦ h⟩

/-- Uniqueness of global minimizers for an $s$-strongly convex function ($s > 0$) on `Set.univ`. -/
theorem eq_of_isMinOn_of_strongConvexOn {EU : Type*} [NormedAddCommGroup EU]
    [NormedSpace ℝ EU] {s : ℝ} {φ : EU → ℝ} (hs : 0 < s) (hsc : StrongConvexOn univ s φ)
    {u v : EU} (hu : IsMinOn φ univ u) (hv : IsMinOn φ univ v) :
    u = v := by
  have hmid := hsc.2 (mem_univ u) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hmin_u : φ u ≤ φ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := hu (mem_univ _)
  have hmin_v : φ v ≤ φ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := hv (mem_univ _)
  have hsq0 : ‖u - v‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖u - v‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Under $s$-strong convexity and $L$-smoothness of $\ell \circ z_{\mathrm{ss}}$ with step size
$\gamma \in (0, 2/(s + L)]$, any global minimizer $u_\star$ and strict margin $c_S' \in (0, 1)$
with $c_S' \le \mathrm{scContractionMargin}(\gamma, s, L)$ yield `StochReducedContractive` on any
probability space `(ER, ν)` and nonempty support `D`. -/
theorem stochFeedbackOpt_reducedContractive_of_strongConvex {EU EZ ER : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [MeasurableSpace ER] {D : Set ER} (hD : D.Nonempty) {ν : Measure ER} [IsProbabilityMeasure ν]
    {γ s L cS' : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {uStar : EU}
    (hs : 0 < s) (hL : 0 < L)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (huStar : IsMinOn (ℓ ∘ zss) univ uStar)
    (hcS' : cS' ∈ Ioo (0 : ℝ) 1) (hcS'_le : cS' ≤ scContractionMargin γ s L) :
    StochReducedContractive (univ : Set EU) D (fun u _ ↦ feedbackReducedOp γ zss ℓ u) ν
      uStar cS' where
  xStar_mem := mem_univ uStar
  fixedSet_eq_singleton := by
    have hconv : ConvexOn ℝ univ (ℓ ∘ zss) :=
      ⟨convex_univ, fun x hx y hy a b ha hb hab ↦
        (hsc.2 hx hy ha hb hab).trans (sub_le_self _ (by positivity))⟩
    rw [stochFeedbackOpt_reducedFixedSet_eq_minimizerSet hD hγ.1.ne' hℓ_diff hzss_diff hconv]
    ext u
    simp only [mem_minimizerSet_iff, mem_singleton_iff]
    exact ⟨fun hu ↦ eq_of_isMinOn_of_strongConvexOn hs hsc hu huStar, fun h ↦ h ▸ huStar⟩
  cS_mem := hcS'
  integrable_dist _ _ := integrable_const _
  integral_dist_le u _ := by
    have hφ_diff : Differentiable ℝ (ℓ ∘ zss) := hℓ_diff.comp hzss_diff
    have hconv : ConvexOn ℝ univ (ℓ ∘ zss) :=
      ⟨convex_univ, fun x hx y hy a b ha hb hab ↦
        (hsc.2 hx hy ha hb hab).trans (sub_le_self _ (by positivity))⟩
    have hgrad0 : gradient (ℓ ∘ zss) uStar = 0 := by
      have hmem : uStar ∈ minimizerSet (ℓ ∘ zss) := mem_minimizerSet_iff.mpr huStar
      rwa [minimizerSet_eq_zero_locus_gradient hφ_diff hconv] at hmem
    have hstep := norm_gradient_step_sub_le_scContractionMargin hs hL hφ_diff hsc
      hred_lip hγ.1.le hγ.2 u uStar
    have hrew : u + feedbackReducedOp γ zss ℓ u = u - γ • gradient (ℓ ∘ zss) u := by
      rw [feedbackReducedOp_def, neg_smul, ← sub_eq_add_neg]
    have huStar_step : uStar - γ • gradient (ℓ ∘ zss) uStar = uStar := by
      rw [hgrad0, smul_zero, sub_zero]
    rw [integral_const, probReal_univ, one_smul, dist_eq_norm, dist_eq_norm, hrew]
    rw [huStar_step] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hcS'_le 1) (norm_nonneg _))

/-- Under convexity, $L$-smoothness, nonemptiness of $U_\star$, and $s$-quadratic growth of
$\ell \circ z_{\mathrm{ss}}$, for any $\gamma \in (0, 2/L)$ and $\delta \in (0, \bar{\delta})$
there exist $\alpha \in (0, 1)$ and $\mu \ge 1$ satisfying `StochReducedAveragedSubregular` on any
probability space `(ER, ν)` and nonempty support `D` while keeping $\delta$ strictly below the
abstract `stochAveragedContractionMargin` timescale bound. -/
theorem stochFeedbackOpt_exists_reducedAveragedSubregular {EU EZ ER : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [MeasurableSpace ER] {D : Set ER} (hD : D.Nonempty) {ν : Measure ER} [IsProbabilityMeasure ν]
    {γ s L cF Lfix Lℓ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ}
    (hs : 0 < s) (hL : 0 < L) (hLfix : 0 < Lfix) (hLℓ : 0 < Lℓ)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss))
    (hU : (minimizerSet (ℓ ∘ zss)).Nonempty)
    (hqg : ∀ u : EU,
      s / 2 * Metric.infDist u (minimizerSet (ℓ ∘ zss)) ^ 2 ≤
        (ℓ ∘ zss) u - sInf (range (ℓ ∘ zss)))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hγ : γ ∈ Ioo 0 (2 / L))
    (hδ0 : 0 < δ) (hδ_bar : δ < qgTimescaleBound γ s L cF Lfix Lℓ) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ μ : ℝ, 1 ≤ μ ∧
      StochReducedAveragedSubregular (univ : Set EU) D
        (fun u _ ↦ feedbackReducedOp γ zss ℓ u) ν α μ ∧
      δ < timescaleBound (stochAveragedContractionMargin α μ) cF Lfix (γ * Lfix * Lℓ) (γ * L) := by
  have hφ_diff : Differentiable ℝ (ℓ ∘ zss) := hℓ_diff.comp hzss_diff
  obtain ⟨α, hα_mem, μ, hμ_ge, h_nonexp, h_subreg, _, hδ'_bar⟩ :=
    exists_averaged_subregular_params_of_quadraticGrowth hs hL hγ hLfix hLℓ hδ0 hδ_bar
      hφ_diff hconv hred_lip hU hqg
  have hFixSet : stochReducedFixedSet (univ : Set EU) D
      (fun u _ ↦ feedbackReducedOp γ zss ℓ u) = minimizerSet (ℓ ∘ zss) :=
    stochFeedbackOpt_reducedFixedSet_eq_minimizerSet hD hγ.1.ne' hℓ_diff hzss_diff hconv
  refine ⟨α, hα_mem, μ, hμ_ge, ?_, ?_⟩
  · refine
      { nonempty_fixed := by rw [hFixSet]; exact hU
        isClosed_fixed := by rw [hFixSet]; exact isClosed_minimizerSet hφ_diff.continuous
        α_mem := hα_mem
        one_le_μ := hμ_ge
        measurable_reduced := fun _ _ ↦ @measurable_const _ _ (borel EU) _ _
        dist_averaged_le := fun u _ v _ _ _ ↦ by
          rw [dist_eq_norm]
          simpa only [feedbackReducedOp_def] using h_nonexp u v
        infDist_le_mul_integral := fun u _ ↦ by
          rw [hFixSet, integral_const, probReal_univ, one_smul, feedbackReducedOp_def]
          exact h_subreg u }
  · rwa [stochAveragedContractionMargin_def, timescaleBound_def]

end StochInterconnectionBridge

private lemma nonempty_support_of_isIIDSample {Ω ER : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ER] {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) :
    D.Nonempty := by
  have _ : IsProbabilityMeasure P := hr.isProbabilityMeasure_left
  have hP0 : P univ ≠ 0 := by rw [measure_univ]; exact one_ne_zero
  obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero hP0
  exact ⟨r 0 ω₀, hrD 0 ω₀⟩

private lemma measurable_plant_swap {EU EZ ER : Type*} [MeasurableSpace EU] [MeasurableSpace EZ]
    [MeasurableSpace ER] {f : EZ → EU → ER → EZ}
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2)) :
    Measurable (fun p : EU × EZ × ER ↦ f p.2.1 p.1 p.2.2) :=
  hf_meas.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-! ### Part 3: Strongly Convex Stochastic Feedback Optimization -/

section StronglyConvexStochFeedbackOpt

/-- Expected linear convergence rate predicate for the strongly convex stochastic
feedback-optimization closed-loop trajectory toward a point `uStar`. -/
abbrev StochFeedbackSCConvergenceRate {Ω EU EZ ER : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]
    (P : Measure Ω) (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → ER → EZ)
    (r : ℕ → Ω → ER) (uStar : EU) : Prop :=
  ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (u₀ : EU) (z₀ : EZ) (t : ℕ),
    let traj := stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀
    Integrable (fun ω ↦ dist (traj t ω).1 uStar) P ∧
      Integrable (fun ω ↦ dist (traj t ω).2 (zss (traj t ω).1)) P ∧
      ‖WithLp.toLp 2
        ![∫ ω, dist (traj t ω).1 uStar ∂P,
          ∫ ω, dist (traj t ω).2 (zss (traj t ω).1) ∂P]‖ ≤
      C * ρ ^ t * ‖WithLp.toLp 2 ![dist u₀ uStar, dist z₀ (zss u₀)]‖

section FiniteDimensionalHilbert

variable {Ω EU EZ ER : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
  [MeasurableSpace EU] [BorelSpace EU]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [MeasurableSpace EZ] [BorelSpace EZ]
  [MeasurableSpace ER]

/-- Expected global linear convergence of `stochFeedbackClosedLoopTrajectory` toward a minimizer
$u_\star$ of an $s$-strongly convex, $L$-smooth reduced cost $\ell \circ z_{\mathrm{ss}}$ under
marginal-law fast contraction on $\nu$. -/
theorem stochFeedbackOpt_stronglyConvex_convergence_of_isMinOn_marginal
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → ER → EZ} {uStar : EU}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EZ) (u : EU),
      Integrable (fun ξ ↦ dist (f z u ξ) (zss u)) ν ∧
        (∫ ξ, dist (f z u ξ) (zss u) ∂ν) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1))
    (huStar : IsMinOn (ℓ ∘ zss) univ uStar) :
    StochFeedbackSCConvergenceRate P δ γ zss ℓ f r uStar := by
  have _ : IsProbabilityMeasure ν := hr.isProbabilityMeasure_right
  have hD_ne : D.Nonempty := nonempty_support_of_isIIDSample hr hrD
  obtain ⟨hδ_bar, hδ_one⟩ := lt_min_iff.mp hδ.2
  rw [scTimescaleBound_eq_interconnection_bound] at hδ_bar
  have hcS_Ioc := scContractionMargin_mem_Ioc hs hL hγ
  have hγ_pos : 0 < γ := hγ.1
  obtain ⟨cS', hcS'_mem, hcS'_le, hδ'_bar⟩ :=
    exists_strict_contractionMargin_of_lt_barDelta hcS_Ioc (by positivity) (by positivity)
      hδ.1 hδ_bar
  rw [← timescaleBound_def] at hδ'_bar
  have hδ' : δ ∈ Ioo 0 (min (timescaleBound cS' cF Lfix (γ * Lfix * Lℓ) (γ * L)) 1) :=
    ⟨hδ.1, lt_min hδ'_bar hδ_one⟩
  have hInv := stochFeedbackOpt_forwardInvariant D γ zss ℓ f
  have hFix := stochFeedbackOpt_fastFixedPointManifold hLfix hzss_fixed hzss_lip
  have hPara := stochFeedbackOpt_fastParacontractive hcF hfast_contr
  have hRed := stochFeedbackOpt_isReducedOperator D γ hzss_diff hℓ_diff
  have hLip := stochFeedbackOpt_interconnectionLipschitz D hγ_pos hL hLfix hLℓ hzss_lip hℓ_lip
    hred_lip
  have hContr := stochFeedbackOpt_reducedContractive_of_strongConvex hD_ne (ν := ν) hs hL
    hℓ_diff hzss_diff hsc hred_lip hγ huStar hcS'_mem hcS'_le
  obtain ⟨C, hC, ρ, hρ, hBound⟩ :=
    stochastic_contractive_timescale_separation hr hrD hD_meas hInv hFix hPara hRed hLip hContr
      (measurable_feedbackSlowOp γ zss ℓ) (measurable_plant_swap hf_meas) hδ'
  refine ⟨C, hC, ρ, hρ, fun u₀ z₀ t ↦ ?_⟩
  have ht := hBound (mem_univ u₀) (mem_univ z₀) t
  simpa only [stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory,
    Metric.infDist_singleton] using ht

/-- Expected global linear convergence of `stochFeedbackClosedLoopTrajectory` toward a minimizer
$u_\star$ of an $s$-strongly convex, $L$-smooth reduced cost $\ell \circ z_{\mathrm{ss}}$ under
sample-space fast contraction along $r_t$ on $(\Omega, P)$. -/
theorem stochFeedbackOpt_stronglyConvex_convergence_of_isMinOn
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → ER → EZ} {uStar : EU}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EZ) (u : EU) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1))
    (huStar : IsMinOn (ℓ ∘ zss) univ uStar) :
    StochFeedbackSCConvergenceRate P δ γ zss ℓ f r uStar :=
  stochFeedbackOpt_stronglyConvex_convergence_of_isMinOn_marginal hr hrD hD_meas hs hL hcF hLℓ
    hLfix hℓ_diff hzss_diff hsc hred_lip hf_meas hzss_fixed
    ((stochFastContraction_marginal_iff_sample hr hf_meas).mpr hfast_contr) hℓ_lip hzss_lip hγ hδ
    huStar

/-- **Strongly convex stochastic feedback-optimization timescale separation**: under $s$-strong
convexity and $L$-smoothness of $\ell \circ z_{\mathrm{ss}}$, expected $c_F$-contraction of the
stochastic plant toward $z_{\mathrm{ss}}(u)$ along an i.i.d. $D$-valued innovation sequence $r_t$,
$L_\ell$-Lipschitz $\nabla \ell$, and $L_{\mathrm{FIX}}$-Lipschitz $z_{\mathrm{ss}}$, for every
$\gamma \in (0, 2/(s + L)]$ and $\delta \in (0, \min\{\bar{\delta}, 1\})$, the reduced cost admits
a unique global minimizer $u_\star$ and there exist $C > 0$ and $\rho \in (0, 1)$ bounding the
expected slow optimality and fast tracking distances linearly along all trajectories. -/
theorem stochFeedbackOpt_stronglyConvex_convergence
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → ER → EZ}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EZ) (u : EU) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    ∃ uStar : EU, IsMinOn (ℓ ∘ zss) univ uStar ∧
      (∀ u : EU, IsMinOn (ℓ ∘ zss) univ u → u = uStar) ∧
      StochFeedbackSCConvergenceRate P δ γ zss ℓ f r uStar := by
  obtain ⟨uStar, ⟨huStar, _⟩, _⟩ :=
    existsUnique_minimizer_and_grad_eq_zero hs (hℓ_diff.comp hzss_diff) hsc
  exact ⟨uStar, huStar, fun u hu ↦ eq_of_isMinOn_of_strongConvexOn hs hsc hu huStar,
    stochFeedbackOpt_stronglyConvex_convergence_of_isMinOn hr hrD hD_meas hs hL hcF hLℓ hLfix
      hℓ_diff hzss_diff hsc hred_lip hf_meas hzss_fixed hfast_contr hℓ_lip hzss_lip hγ hδ huStar⟩

/-- Marginal-law formulation of `stochFeedbackOpt_stronglyConvex_convergence` expressed directly in
terms of the common innovation law $\nu$. -/
theorem stochFeedbackOpt_stronglyConvex_convergence_marginal
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → ER → EZ}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EZ) (u : EU),
      Integrable (fun ξ ↦ dist (f z u ξ) (zss u)) ν ∧
        (∫ ξ, dist (f z u ξ) (zss u) ∂ν) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    ∃ uStar : EU, IsMinOn (ℓ ∘ zss) univ uStar ∧
      (∀ u : EU, IsMinOn (ℓ ∘ zss) univ u → u = uStar) ∧
      StochFeedbackSCConvergenceRate P δ γ zss ℓ f r uStar :=
  stochFeedbackOpt_stronglyConvex_convergence hr hrD hD_meas hs hL hcF hLℓ hLfix hℓ_diff hzss_diff
    hsc hred_lip hf_meas hzss_fixed
    ((stochFastContraction_marginal_iff_sample hr hf_meas).mp hfast_contr)
    hℓ_lip hzss_lip hγ hδ

/-- Unique-minimizer existential packaging `∃! uStar, ...` of
`stochFeedbackOpt_stronglyConvex_convergence`. -/
theorem stochFeedbackOpt_stronglyConvex_existsUnique
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → ER → EZ}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EZ) (u : EU) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    ∃! uStar : EU, IsMinOn (ℓ ∘ zss) univ uStar ∧
      StochFeedbackSCConvergenceRate P δ γ zss ℓ f r uStar := by
  obtain ⟨uStar, huStar, huniq, hrate⟩ :=
    stochFeedbackOpt_stronglyConvex_convergence hr hrD hD_meas hs hL hcF hLℓ hLfix hℓ_diff
      hzss_diff hsc hred_lip hf_meas hzss_fixed hfast_contr hℓ_lip hzss_lip hγ hδ
  exact ⟨uStar, ⟨huStar, hrate⟩, fun y hy ↦ huniq y hy.1⟩

/-- **Almost sure convergence in the strongly convex stochastic feedback-optimization regime**:
under the hypotheses of `stochFeedbackOpt_stronglyConvex_convergence`, for every initial state
$(u_0, z_0) \in E_U \times E_Z$, $P$-almost surely $u_t(\omega) \to u_\star$,
$d(z_t(\omega), z_{\mathrm{ss}}(u_t(\omega))) \to 0$, $z_t(\omega) \to z_{\mathrm{ss}}(u_\star)$,
and the coupled Euclidean error norm converges to $0$. -/
theorem stochFeedbackOpt_stronglyConvex_almost_sure_convergence
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → ER → EZ} {uStar : EU}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EZ) (u : EU) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1))
    (huStar : IsMinOn (ℓ ∘ zss) univ uStar) (u₀ : EU) (z₀ : EZ) :
    let traj := stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ (traj t ω).1) atTop (𝓝 uStar)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ dist (traj t ω).2 (zss (traj t ω).1)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ (traj t ω).2) atTop (𝓝 (zss uStar))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦
        ‖WithLp.toLp 2 ![dist (traj t ω).1 uStar, dist (traj t ω).2 (zss (traj t ω).1)]‖)
        atTop (𝓝 0)) := by
  have _ : IsProbabilityMeasure ν := hr.isProbabilityMeasure_right
  have hD_ne : D.Nonempty := nonempty_support_of_isIIDSample hr hrD
  obtain ⟨hδ_bar, hδ_one⟩ := lt_min_iff.mp hδ.2
  rw [scTimescaleBound_eq_interconnection_bound] at hδ_bar
  have hcS_Ioc := scContractionMargin_mem_Ioc hs hL hγ
  have hγ_pos : 0 < γ := hγ.1
  obtain ⟨cS', hcS'_mem, hcS'_le, hδ'_bar⟩ :=
    exists_strict_contractionMargin_of_lt_barDelta hcS_Ioc (by positivity) (by positivity)
      hδ.1 hδ_bar
  rw [← timescaleBound_def] at hδ'_bar
  have hδ' : δ ∈ Ioo 0 (min (timescaleBound cS' cF Lfix (γ * Lfix * Lℓ) (γ * L)) 1) :=
    ⟨hδ.1, lt_min hδ'_bar hδ_one⟩
  have hInv := stochFeedbackOpt_forwardInvariant D γ zss ℓ f
  have hFix := stochFeedbackOpt_fastFixedPointManifold hLfix hzss_fixed hzss_lip
  have hPara := stochFeedbackOpt_fastParacontractive_of_sample hr hcF hf_meas hfast_contr
  have hRed := stochFeedbackOpt_isReducedOperator D γ hzss_diff hℓ_diff
  have hLip := stochFeedbackOpt_interconnectionLipschitz D hγ_pos hL hLfix hLℓ hzss_lip hℓ_lip
    hred_lip
  have hContr := stochFeedbackOpt_reducedContractive_of_strongConvex hD_ne (ν := ν) hs hL
    hℓ_diff hzss_diff hsc hred_lip hγ huStar hcS'_mem hcS'_le
  obtain ⟨hslow_ae, hfast_ae, hnorm_ae⟩ :=
    stochastic_contractive_almost_sure_convergence hr hrD hD_meas hInv hFix hPara hRed hLip hContr
      (measurable_feedbackSlowOp γ zss ℓ) (measurable_plant_swap hf_meas) hδ'
      (mem_univ u₀) (mem_univ z₀)
  let traj := stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀
  have hu_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ dist (traj t ω).1 uStar) atTop (𝓝 0) := by
    simpa only [traj, stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory]
      using hslow_ae
  have hz_rel_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ dist (traj t ω).2 (zss (traj t ω).1)) atTop (𝓝 0) := by
    simpa only [traj, stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory,
      Metric.infDist_singleton] using hfast_ae
  have hvec_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦
      ‖WithLp.toLp 2 ![dist (traj t ω).1 uStar, dist (traj t ω).2 (zss (traj t ω).1)]‖)
      atTop (𝓝 0) := by
    simpa only [traj, stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory,
      Metric.infDist_singleton] using hnorm_ae
  refine ⟨hu_ae.mono fun _ h ↦ tendsto_iff_dist_tendsto_zero.mpr h, hz_rel_ae, ?_, hvec_ae⟩
  filter_upwards [hu_ae, hz_rel_ae] with ω hu hz_rel
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ ?_)
    (by simpa using hz_rel.add (hu.const_mul Lfix))
  calc dist (traj t ω).2 (zss uStar)
      ≤ dist (traj t ω).2 (zss (traj t ω).1) + dist (zss (traj t ω).1) (zss uStar) :=
        dist_triangle _ _ _
    _ ≤ dist (traj t ω).2 (zss (traj t ω).1) + Lfix * dist (traj t ω).1 uStar := by
        rw [dist_eq_norm (zss _), dist_eq_norm (traj t ω).1]
        exact add_le_add le_rfl (hzss_lip (traj t ω).1 uStar)

end FiniteDimensionalHilbert

/-- Euclidean-space specialization of `stochFeedbackOpt_stronglyConvex_convergence` on
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`. -/
theorem stochFeedbackOpt_stronglyConvex_convergence_euclidean {Ω ER : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ER] {n m : ℕ} {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ}
    {zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ℓ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ER → EuclideanSpace ℝ (Fin m)}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hsc : StrongConvexOn univ s (ℓ ∘ zss))
    (hred_lip : ∀ u u' : EuclideanSpace ℝ (Fin n),
      ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × ER ↦ f q.1 q.2.1 q.2.2))
    (hzss_fixed : ∀ (u : EuclideanSpace ℝ (Fin n)), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EuclideanSpace ℝ (Fin m),
      ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EuclideanSpace ℝ (Fin n),
      ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioc 0 (2 / (s + L)))
    (hδ : δ ∈ Ioo 0 (min (scTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    ∃ uStar : EuclideanSpace ℝ (Fin n), IsMinOn (ℓ ∘ zss) univ uStar ∧
      (∀ u : EuclideanSpace ℝ (Fin n), IsMinOn (ℓ ∘ zss) univ u → u = uStar) ∧
      StochFeedbackSCConvergenceRate P δ γ zss ℓ f r uStar :=
  stochFeedbackOpt_stronglyConvex_convergence hr hrD hD_meas hs hL hcF hLℓ hLfix hℓ_diff hzss_diff
    hsc hred_lip hf_meas hzss_fixed hfast_contr hℓ_lip hzss_lip hγ hδ

end StronglyConvexStochFeedbackOpt

/-! ### Part 4: Convex + Quadratic Growth Stochastic Feedback Optimization -/

section ConvexQuadraticGrowthStochFeedbackOpt

private lemma norm_gradient_le_mul_infDist_minimizerSet_stoch {EU : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
    {L : ℝ} {φ : EU → ℝ}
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

/-- Expected linear convergence rate predicate for the convex quadratic-growth stochastic
feedback-optimization closed-loop trajectory toward `minimizerSet (ℓ ∘ zss)`. -/
abbrev StochFeedbackQGConvergenceRate {Ω EU EZ ER : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]
    (P : Measure Ω) (δ γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (f : EZ → EU → ER → EZ)
    (r : ℕ → Ω → ER) : Prop :=
  ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (u₀ : EU) (z₀ : EZ) (t : ℕ),
    let traj := stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀
    Integrable (fun ω ↦ Metric.infDist (traj t ω).1 (minimizerSet (ℓ ∘ zss))) P ∧
      Integrable (fun ω ↦ dist (traj t ω).2 (zss (traj t ω).1)) P ∧
      ‖WithLp.toLp 2
        ![∫ ω, Metric.infDist (traj t ω).1 (minimizerSet (ℓ ∘ zss)) ∂P,
          ∫ ω, dist (traj t ω).2 (zss (traj t ω).1) ∂P]‖ ≤
      C * ρ ^ t *
        ‖WithLp.toLp 2
          ![Metric.infDist u₀ (minimizerSet (ℓ ∘ zss)), dist z₀ (zss u₀)]‖

section FiniteDimensionalHilbert

variable {Ω EU EZ ER : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
  [MeasurableSpace EU] [BorelSpace EU]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [MeasurableSpace EZ] [BorelSpace EZ]
  [MeasurableSpace ER]

/-- Marginal-law formulation of convex quadratic-growth stochastic feedback-optimization timescale
separation directly in terms of the common innovation law $\nu$. -/
theorem stochFeedbackOpt_convex_quadraticGrowth_convergence_marginal
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → ER → EZ}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss))
    (hU : (minimizerSet (ℓ ∘ zss)).Nonempty)
    (hqg : ∀ u : EU,
      s / 2 * Metric.infDist u (minimizerSet (ℓ ∘ zss)) ^ 2 ≤
        (ℓ ∘ zss) u - sInf (range (ℓ ∘ zss)))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EZ) (u : EU),
      Integrable (fun ξ ↦ dist (f z u ξ) (zss u)) ν ∧
        (∫ ξ, dist (f z u ξ) (zss u) ∂ν) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioo 0 (2 / L))
    (hδ : δ ∈ Ioo 0 (min (qgTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    StochFeedbackQGConvergenceRate P δ γ zss ℓ f r := by
  have _ : IsProbabilityMeasure ν := hr.isProbabilityMeasure_right
  have hD_ne : D.Nonempty := nonempty_support_of_isIIDSample hr hrD
  obtain ⟨hδ_bar, hδ_one⟩ := lt_min_iff.mp hδ.2
  obtain ⟨α, _, μ, _, hSub, hδ'_bar⟩ :=
    stochFeedbackOpt_exists_reducedAveragedSubregular hD_ne (ν := ν) hs hL hLfix hLℓ
      hℓ_diff hzss_diff hconv hU hqg hred_lip hγ hδ.1 hδ_bar
  have hδ' : δ ∈ Ioo 0
      (min (timescaleBound (stochAveragedContractionMargin α μ) cF Lfix (γ * Lfix * Lℓ) (γ * L))
        1) :=
    ⟨hδ.1, lt_min hδ'_bar hδ_one⟩
  have hFixSet : stochReducedFixedSet (univ : Set EU) D
      (fun u _ ↦ feedbackReducedOp γ zss ℓ u) = minimizerSet (ℓ ∘ zss) :=
    stochFeedbackOpt_reducedFixedSet_eq_minimizerSet hD_ne hγ.1.ne' hℓ_diff hzss_diff hconv
  have hInv := stochFeedbackOpt_forwardInvariant D γ zss ℓ f
  have hFix := stochFeedbackOpt_fastFixedPointManifold hLfix hzss_fixed hzss_lip
  have hPara := stochFeedbackOpt_fastParacontractive hcF hfast_contr
  have hRed := stochFeedbackOpt_isReducedOperator D γ hzss_diff hℓ_diff
  have hLip := stochFeedbackOpt_interconnectionLipschitz D hγ.1 hL hLfix hLℓ hzss_lip hℓ_lip
    hred_lip
  obtain ⟨C, hC, ρ, hρ, hBound⟩ :=
    stochastic_averaged_timescale_separation hr hrD hD_meas hInv hFix hPara hRed hLip hSub
      (measurable_feedbackSlowOp γ zss ℓ) (measurable_plant_swap hf_meas) hδ'
  refine ⟨C, hC, ρ, hρ, fun u₀ z₀ t ↦ ?_⟩
  have ht := hBound (mem_univ u₀) (mem_univ z₀) t
  simpa only [stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory, hFixSet,
    Metric.infDist_singleton] using ht

/-- **Convex quadratic-growth stochastic feedback-optimization timescale separation**: when
$\ell \circ z_{\mathrm{ss}}$ is differentiable, convex, has an $L$-Lipschitz gradient, admits a
nonempty minimizer set $U_\star$, and satisfies the $s$-quadratic growth condition
$(\ell \circ z_{\mathrm{ss}})(u) - \inf (\ell \circ z_{\mathrm{ss}}) \ge \frac{s}{2}
d(u, U_\star)^2$, then for all $\gamma \in (0, 2/L)$ and $\delta \in (0, \min\{\bar{\delta}, 1\})$,
there exist $C > 0$ and $\rho \in (0, 1)$ such that the expected distance to $U_\star$ and expected
steady-state tracking error decay linearly along all closed-loop trajectories. -/
theorem stochFeedbackOpt_convex_quadraticGrowth_convergence
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → ER → EZ}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss))
    (hU : (minimizerSet (ℓ ∘ zss)).Nonempty)
    (hqg : ∀ u : EU,
      s / 2 * Metric.infDist u (minimizerSet (ℓ ∘ zss)) ^ 2 ≤
        (ℓ ∘ zss) u - sInf (range (ℓ ∘ zss)))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EZ) (u : EU) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioo 0 (2 / L))
    (hδ : δ ∈ Ioo 0 (min (qgTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    StochFeedbackQGConvergenceRate P δ γ zss ℓ f r :=
  stochFeedbackOpt_convex_quadraticGrowth_convergence_marginal hr hrD hD_meas hs hL hcF hLℓ hLfix
    hℓ_diff hzss_diff hconv hU hqg hred_lip hf_meas hzss_fixed
    ((stochFastContraction_marginal_iff_sample hr hf_meas).mpr hfast_contr)
    hℓ_lip hzss_lip hγ hδ

/-- **Almost sure convergence in the convex quadratic-growth stochastic feedback-optimization
regime**: under the hypotheses of `stochFeedbackOpt_convex_quadraticGrowth_convergence`, for every
initial state $(u_0, z_0) \in E_U \times E_Z$, $P$-almost surely $d(u_t(\omega), U_\star) \to 0$,
the reduced optimality residual $\|\nabla (\ell \circ z_{\mathrm{ss}})(u_t(\omega))\| \to 0$,
$d(z_t(\omega), z_{\mathrm{ss}}(u_t(\omega))) \to 0$, and the coupled Euclidean error norm
converges to $0$. -/
theorem stochFeedbackOpt_convex_quadraticGrowth_almost_sure_convergence
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} {f : EZ → EU → ER → EZ}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss))
    (hU : (minimizerSet (ℓ ∘ zss)).Nonempty)
    (hqg : ∀ u : EU,
      s / 2 * Metric.infDist u (minimizerSet (ℓ ∘ zss)) ^ 2 ≤
        (ℓ ∘ zss) u - sInf (range (ℓ ∘ zss)))
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable (fun p : EZ × EU × ER ↦ f p.1 p.2.1 p.2.2))
    (hzss_fixed : ∀ (u : EU), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EZ) (u : EU) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioo 0 (2 / L))
    (hδ : δ ∈ Ioo 0 (min (qgTimescaleBound γ s L cF Lfix Lℓ) 1))
    (u₀ : EU) (z₀ : EZ) :
    let traj := stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ Metric.infDist (traj t ω).1 (minimizerSet (ℓ ∘ zss)))
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖gradient (ℓ ∘ zss) (traj t ω).1‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ dist (traj t ω).2 (zss (traj t ω).1)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦
        ‖WithLp.toLp 2
          ![Metric.infDist (traj t ω).1 (minimizerSet (ℓ ∘ zss)),
            dist (traj t ω).2 (zss (traj t ω).1)]‖) atTop (𝓝 0)) := by
  have _ : IsProbabilityMeasure ν := hr.isProbabilityMeasure_right
  have hD_ne : D.Nonempty := nonempty_support_of_isIIDSample hr hrD
  obtain ⟨hδ_bar, hδ_one⟩ := lt_min_iff.mp hδ.2
  obtain ⟨α, _, μ, _, hSub, hδ'_bar⟩ :=
    stochFeedbackOpt_exists_reducedAveragedSubregular hD_ne (ν := ν) hs hL hLfix hLℓ
      hℓ_diff hzss_diff hconv hU hqg hred_lip hγ hδ.1 hδ_bar
  have hδ' : δ ∈ Ioo 0
      (min (timescaleBound (stochAveragedContractionMargin α μ) cF Lfix (γ * Lfix * Lℓ) (γ * L))
        1) :=
    ⟨hδ.1, lt_min hδ'_bar hδ_one⟩
  have hFixSet : stochReducedFixedSet (univ : Set EU) D
      (fun u _ ↦ feedbackReducedOp γ zss ℓ u) = minimizerSet (ℓ ∘ zss) :=
    stochFeedbackOpt_reducedFixedSet_eq_minimizerSet hD_ne hγ.1.ne' hℓ_diff hzss_diff hconv
  have hInv := stochFeedbackOpt_forwardInvariant D γ zss ℓ f
  have hFix := stochFeedbackOpt_fastFixedPointManifold hLfix hzss_fixed hzss_lip
  have hPara := stochFeedbackOpt_fastParacontractive_of_sample hr hcF hf_meas hfast_contr
  have hRed := stochFeedbackOpt_isReducedOperator D γ hzss_diff hℓ_diff
  have hLip := stochFeedbackOpt_interconnectionLipschitz D hγ.1 hL hLfix hLℓ hzss_lip hℓ_lip
    hred_lip
  obtain ⟨hslow_ae, hfast_ae, hnorm_ae⟩ :=
    stochastic_averaged_almost_sure_convergence hr hrD hD_meas hInv hFix hPara hRed hLip hSub
      (measurable_feedbackSlowOp γ zss ℓ) (measurable_plant_swap hf_meas) hδ'
      (mem_univ u₀) (mem_univ z₀)
  let traj := stochFeedbackClosedLoopTrajectory δ γ zss ℓ f r u₀ z₀
  have hu_ae : ∀ᵐ ω ∂P,
      Tendsto (fun t ↦ Metric.infDist (traj t ω).1 (minimizerSet (ℓ ∘ zss))) atTop (𝓝 0) := by
    simpa only [traj, stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory, hFixSet]
      using hslow_ae
  have hz_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ dist (traj t ω).2 (zss (traj t ω).1)) atTop (𝓝 0) := by
    simpa only [traj, stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory,
      Metric.infDist_singleton] using hfast_ae
  have hvec_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦
      ‖WithLp.toLp 2
        ![Metric.infDist (traj t ω).1 (minimizerSet (ℓ ∘ zss)),
          dist (traj t ω).2 (zss (traj t ω).1)]‖) atTop (𝓝 0) := by
    simpa only [traj, stochFeedbackClosedLoopTrajectory_eq_stochInterconnectedTrajectory, hFixSet,
      Metric.infDist_singleton] using hnorm_ae
  have hφ_diff : Differentiable ℝ (ℓ ∘ zss) := hℓ_diff.comp hzss_diff
  refine ⟨hu_ae, ?_, hz_ae, hvec_ae⟩
  filter_upwards [hu_ae] with ω hu
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ norm_gradient_le_mul_infDist_minimizerSet_stoch hφ_diff hconv hU hred_lip
      (traj t ω).1)
    (by simpa using hu.const_mul L)

end FiniteDimensionalHilbert

/-- Euclidean-space specialization of `stochFeedbackOpt_convex_quadraticGrowth_convergence` on
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`. -/
theorem stochFeedbackOpt_convex_quadraticGrowth_convergence_euclidean {Ω ER : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ER] {n m : ℕ} {P : Measure Ω}
    {r : ℕ → Ω → ER} {ν : Measure ER} {D : Set ER}
    {s L cF Lℓ Lfix γ δ : ℝ}
    {zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ℓ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ER → EuclideanSpace ℝ (Fin m)}
    (hr : IsIIDSample r ν P) (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hs : 0 < s) (hL : 0 < L) (hcF : cF ∈ Ioo (0 : ℝ) 1) (hLℓ : 0 < Lℓ) (hLfix : 0 < Lfix)
    (hℓ_diff : Differentiable ℝ ℓ) (hzss_diff : Differentiable ℝ zss)
    (hconv : ConvexOn ℝ univ (ℓ ∘ zss))
    (hU : (minimizerSet (ℓ ∘ zss)).Nonempty)
    (hqg : ∀ u : EuclideanSpace ℝ (Fin n),
      s / 2 * Metric.infDist u (minimizerSet (ℓ ∘ zss)) ^ 2 ≤
        (ℓ ∘ zss) u - sInf (range (ℓ ∘ zss)))
    (hred_lip : ∀ u u' : EuclideanSpace ℝ (Fin n),
      ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (hf_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × ER ↦ f q.1 q.2.1 q.2.2))
    (hzss_fixed : ∀ (u : EuclideanSpace ℝ (Fin n)), ∀ ⦃ξ : ER⦄, ξ ∈ D → f (zss u) u ξ = zss u)
    (hfast_contr : ∀ (z : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) (t : ℕ),
      Integrable (fun ω ↦ dist (f z u (r t ω)) (zss u)) P ∧
        (∫ ω, dist (f z u (r t ω)) (zss u) ∂P) ≤ cF * dist z (zss u))
    (hℓ_lip : ∀ z z' : EuclideanSpace ℝ (Fin m),
      ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (hzss_lip : ∀ u u' : EuclideanSpace ℝ (Fin n),
      ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hγ : γ ∈ Ioo 0 (2 / L))
    (hδ : δ ∈ Ioo 0 (min (qgTimescaleBound γ s L cF Lfix Lℓ) 1)) :
    StochFeedbackQGConvergenceRate P δ γ zss ℓ f r :=
  stochFeedbackOpt_convex_quadraticGrowth_convergence hr hrD hD_meas hs hL hcF hLℓ hLfix hℓ_diff
    hzss_diff hconv hU hqg hred_lip hf_meas hzss_fixed hfast_contr hℓ_lip hzss_lip hγ hδ

end ConvexQuadraticGrowthStochFeedbackOpt

end Papers.arxiv_2608_02443
