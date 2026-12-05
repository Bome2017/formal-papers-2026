module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Asymptotic
   Semantic Collapse in Hierarchical Optimization", arXiv:2602.18450 (v1),
   https://arxiv.org/abs/2602.18450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.RiemannianGradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Hierarchical Semantic Optimization Model and Contractual Tensor Alignment

Formalizes Section 2 of Faruk Alpay and Bugra Kilictas, *Asymptotic Semantic Collapse in
Hierarchical Optimization* (`arXiv:2602.18450v1`):

1. **Hierarchical semantic optimization model (Eq. (1))**: a Dominant Anchor Node (DAN)
   with fixed state `a : M` and `N` Peripheral Agent Nodes (PANs) `x : Fin N → M` on a Riemannian
   manifold `M`, with per-agent squared geodesic distance loss `nodeLoss a x = dist a x ^ 2` and
   global system loss `systemLoss a x = ∑ i : Fin N, dist a (x i) ^ 2`. The collapsed state
   `collapsedState a = fun _ ↦ a` is the unique global minimizer of `systemLoss a`.
2. **Continuous-time gradient flow and discrete-time updates (Eqs. (2)–(3))**: the Riemannian
   gradient flow `curveVelocity I (x i) t = -mgradient I (nodeLoss a) (x i t)` and the discrete
   Riemannian exponential updates `riemannianStochasticStep` / `riemannianStochasticIter` and
   `geodesicLogStochasticStep` / `geodesicLogStochasticIter`.
3. **Scalar tokens vs. contractual tensors (Algorithm 1)**: the consensus binding map
   `F : M → M → M`, idealized semantic override `idealContractualMap x a = a` (idempotence and
   non-invertibility on nontrivial semantic spaces), and the deterministic consensus alignment
   iteration `consensusAlignmentIter`.

## Main declarations

* `Papers.arxiv_2602_18450.nodeLoss`, `Papers.arxiv_2602_18450.systemLoss`,
  `Papers.arxiv_2602_18450.collapsedState`, `Papers.arxiv_2602_18450.systemLoss_eq_zero_iff`.
* `Papers.arxiv_2602_18450.IsRiemannianGradientFlow`,
  `Papers.arxiv_2602_18450.IsSystemGradientFlow`,
  `Papers.arxiv_2602_18450.riemannianStochasticStep`,
  `Papers.arxiv_2602_18450.riemannianStochasticIter`,
  `Papers.arxiv_2602_18450.geodesicLogStochasticStep`,
  `Papers.arxiv_2602_18450.geodesicLogStochasticIter`.
* `Papers.arxiv_2602_18450.idealContractualMap`,
  `Papers.arxiv_2602_18450.not_injective_idealContractualMap`,
  `Papers.arxiv_2602_18450.IsContractualBinding`,
  `Papers.arxiv_2602_18450.consensusAlignmentStep`,
  `Papers.arxiv_2602_18450.consensusAlignmentIter`,
  `Papers.arxiv_2602_18450.euclidean_sign_convention_counterexample`.

## Source correspondence

* Section 2.1 (Eq. (1)): `nodeLoss`, `systemLoss`, `collapsedState`,
  `systemLoss_nonneg`, `systemLoss_collapsedState`, `systemLoss_eq_zero_iff`.
* Section 2.1 (Eq. (2)): `IsRiemannianGradientFlow`, `IsSystemGradientFlow`.
* Section 2.1 (Eq. (3)): `riemannianStochasticStep`,
  `riemannianStochasticIter`, `geodesicLogStochasticStep`, `geodesicLogStochasticIter`.
* Section 2.2 (Algorithm 1): `idealContractualMap`, `IsContractualBinding`,
  `consensusAlignmentStep`, `consensusAlignmentIter`,
  `dist_consensusAlignmentIter_eq`, `tendsto_consensusAlignmentIter`,
  `euclidean_sign_convention_counterexample`.

## Formalization notes

* Section 2.1 (Eq. (3)) and Section 2.2 (Algorithm 1, line 4) of
  `arXiv:2602.18450v1` define `exp^{-1}_y(a)` as pointing from `y` toward `a` (consistent with
  `Dx/dt = +2 exp^{-1}_x(a)`), so moving toward `a` requires `+α exp^{-1}_y(a)` rather than
  `-α exp^{-1}_y(a)`. Both `geodesicLogStochasticStep` and `consensusAlignmentStep` use the
  consistent descent sign `+α • riemannianMinLog I M y a`, and
  `euclidean_sign_convention_counterexample` exhibits the opposite sign on `ℝ`. See
  `Papers/arxiv_2602_18450/README.md` (`## Formalization Notes`).
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold Optimization
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2602_18450

/-! ### 1. Global Loss Function and Collapsed State (Eq. (1)) -/

section Loss

/-- The **collapsed state** `x_collapsed = (a, ..., a)` where every peripheral agent aligns
exactly with the Dominant Anchor Node `a`. -/
@[expose]
def collapsedState {M : Type*} (N : ℕ) (a : M) : Fin N → M :=
  fun _ ↦ a

/-- Definitional unfolding of `collapsedState`. -/
theorem collapsedState_def {M : Type*} (N : ℕ) (a : M) : collapsedState N a = fun _ ↦ a := rfl

/-- Evaluating `collapsedState` at any agent index gives the anchor `a`. -/
@[simp, grind =]
theorem collapsedState_apply {M : Type*} (N : ℕ) (a : M) (i : Fin N) :
    collapsedState N a i = a := rfl

variable {M : Type*} [PseudoMetricSpace M]

/-- Per-agent squared geodesic distance loss `f_i(x) = d_M(a, x)^2` relative to the Dominant
Anchor Node state `a`. -/
@[expose]
def nodeLoss (a x : M) : ℝ :=
  dist a x ^ 2

/-- Definitional unfolding of `nodeLoss`. -/
theorem nodeLoss_def (a x : M) : nodeLoss a x = dist a x ^ 2 := rfl

/-- Per-agent loss is always nonnegative. -/
theorem nodeLoss_nonneg (a x : M) : 0 ≤ nodeLoss a x :=
  sq_nonneg (dist a x)

/-- Per-agent loss vanishes at the anchor state `a`. -/
@[simp, grind =]
theorem nodeLoss_self (a : M) : nodeLoss a a = 0 := by
  simp [nodeLoss_def]

/-- Global hierarchical alignment loss `L(a, x_1, ..., x_N) = ∑_{i=1}^N d_M(a, x_i)^2` across
`N` Peripheral Agent Nodes with fixed Dominant Anchor Node `a`. -/
@[expose]
def systemLoss {N : ℕ} (a : M) (x : Fin N → M) : ℝ :=
  ∑ i : Fin N, nodeLoss a (x i)

/-- Definitional unfolding of `systemLoss`. -/
theorem systemLoss_def {N : ℕ} (a : M) (x : Fin N → M) :
    systemLoss a x = ∑ i : Fin N, nodeLoss a (x i) := rfl

/-- The global loss is nonnegative for every peripheral state configuration. -/
theorem systemLoss_nonneg {N : ℕ} (a : M) (x : Fin N → M) : 0 ≤ systemLoss a x :=
  Finset.sum_nonneg fun i _ ↦ nodeLoss_nonneg a (x i)

/-- The global loss vanishes at `collapsedState N a`. -/
@[simp, grind =]
theorem systemLoss_collapsedState (N : ℕ) (a : M) :
    systemLoss a (collapsedState N a) = 0 := by
  simp [systemLoss_def]

/-- `collapsedState N a` is a global minimizer of `systemLoss a`. -/
theorem systemLoss_collapsedState_le {N : ℕ} (a : M) (x : Fin N → M) :
    systemLoss a (collapsedState N a) ≤ systemLoss a x := by
  rw [systemLoss_collapsedState]
  exact systemLoss_nonneg a x

end Loss

section MetricLoss

variable {M : Type*} [MetricSpace M]

/-- On a metric space, per-agent loss vanishes if and only if the agent equals the anchor `a`. -/
@[simp, grind =]
theorem nodeLoss_eq_zero_iff (a x : M) : nodeLoss a x = 0 ↔ x = a := by
  rw [nodeLoss_def, sq_eq_zero_iff, dist_eq_zero, eq_comm]

/-- **Unique global minimum of the hierarchical alignment loss**: on a metric space,
`systemLoss a x` vanishes (equivalently, attains its global minimum `0`) if and only if
`x = collapsedState N a`. -/
@[simp, grind =]
theorem systemLoss_eq_zero_iff {N : ℕ} (a : M) (x : Fin N → M) :
    systemLoss a x = 0 ↔ x = collapsedState N a := by
  rw [systemLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ nodeLoss_nonneg a (x i))]
  simp only [Finset.mem_univ, forall_true_left, nodeLoss_eq_zero_iff, funext_iff,
    collapsedState_apply]

end MetricLoss

/-! ### 2. Continuous Gradient Flow and Discrete Riemannian Updates (Eqs. (2)–(3)) -/

section Dynamics

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]

/-- A smooth trajectory `x : ℝ → M` solves the **continuous-time Riemannian gradient flow**
`Dx(t)/dt = -grad f_a(x(t))` (Eq. (2)) for `f_a(y) = d_M(a, y)^2` if `x` is
differentiable everywhere and its velocity equals `-mgradient I (nodeLoss a) (x t)` for all `t`. -/
@[expose]
def IsRiemannianGradientFlow (a : M) (x : ℝ → M) : Prop :=
  MDifferentiable 𝓘(ℝ, ℝ) I x ∧
    ∀ t : ℝ, curveVelocity I x t = -mgradient I (nodeLoss a) (x t)

/-- Definitional unfolding of `IsRiemannianGradientFlow`. -/
theorem isRiemannianGradientFlow_def (a : M) (x : ℝ → M) :
    IsRiemannianGradientFlow I a x =
      (MDifferentiable 𝓘(ℝ, ℝ) I x ∧
        ∀ t : ℝ, curveVelocity I x t = -mgradient I (nodeLoss a) (x t)) := rfl

/-- Characterization of `IsRiemannianGradientFlow`. -/
@[grind =]
theorem isRiemannianGradientFlow_iff {a : M} {x : ℝ → M} :
    IsRiemannianGradientFlow I a x ↔
      MDifferentiable 𝓘(ℝ, ℝ) I x ∧
        ∀ t : ℝ, curveVelocity I x t = -mgradient I (nodeLoss a) (x t) := Iff.rfl

/-- A multi-agent trajectory `x : Fin N → ℝ → M` solves the **system Riemannian gradient flow**
for `systemLoss a` when each peripheral agent `i` follows `IsRiemannianGradientFlow I a (x i)`. -/
@[expose]
def IsSystemGradientFlow {N : ℕ} (a : M) (x : Fin N → ℝ → M) : Prop :=
  ∀ i : Fin N, IsRiemannianGradientFlow I a (x i)

/-- Definitional unfolding of `IsSystemGradientFlow`. -/
theorem isSystemGradientFlow_def {N : ℕ} (a : M) (x : Fin N → ℝ → M) :
    IsSystemGradientFlow I a x = ∀ i : Fin N, IsRiemannianGradientFlow I a (x i) := rfl

section DiscreteSteps

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- One discrete-time Riemannian stochastic gradient step (Eq. (3) in
gradient form):
`x_{t+1} = exp_{x_t}(-α_t grad f_a(x_t) + α_t ξ_t)`. -/
@[expose]
def riemannianStochasticStep (a x : M) (α : ℝ) (ξ : TangentSpace I x) : M :=
  riemannianExp I M x (-α • mgradient I (nodeLoss a) x + α • ξ)

/-- Definitional unfolding of `riemannianStochasticStep`. -/
theorem riemannianStochasticStep_def (a x : M) (α : ℝ) (ξ : TangentSpace I x) :
    riemannianStochasticStep I a x α ξ =
      riemannianExp I M x (-α • mgradient I (nodeLoss a) x + α • ξ) := rfl

/-- When the step size `α = 0` on a boundaryless Hausdorff manifold, `riemannianStochasticStep`
leaves `x` fixed. -/
@[simp]
theorem riemannianStochasticStep_zero_step [I.Boundaryless] (a x : M)
    (ξ : TangentSpace I x) :
    riemannianStochasticStep I a x 0 ξ = x := by
  simp [riemannianStochasticStep_def, riemannianExp_zero]

/-- One discrete-time geodesic-logarithm update (Eq. (3), sign-consistent
descent toward `a`):
`x_{t+1} = exp_{x_t}(α exp^{-1}_{x_t}(a) + ξ_t)` using the canonical minimizing logarithm
`riemannianMinLog I M x a` on a complete Riemannian manifold (which points from `x` toward `a`). -/
@[expose]
def geodesicLogStochasticStep [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    (a x : M) (α : ℝ) (ξ : TangentSpace I x) : M :=
  riemannianExp I M x (α • riemannianMinLog I M x a + ξ)

/-- Definitional unfolding of `geodesicLogStochasticStep`. -/
theorem geodesicLogStochasticStep_def [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    (a x : M) (α : ℝ) (ξ : TangentSpace I x) :
    geodesicLogStochasticStep I a x α ξ =
      riemannianExp I M x (α • riemannianMinLog I M x a + ξ) := rfl

/-- Discrete-time Riemannian stochastic gradient trajectory (Eq. (3) / Eq. (13)):
`x_{t+1} = riemannianStochasticStep I a (x t) (α t) (ξ t (x t))` initialized at `x₀`. -/
@[expose]
def riemannianStochasticIter (a : M) (α : ℕ → ℝ) (ξ : ℕ → (y : M) → TangentSpace I y)
    (x₀ : M) : ℕ → M
  | 0 => x₀
  | t + 1 =>
      let xt := riemannianStochasticIter a α ξ x₀ t
      riemannianStochasticStep I a xt (α t) (ξ t xt)

/-- At `t = 0`, `riemannianStochasticIter` equals `x₀`. -/
@[simp, grind =]
theorem riemannianStochasticIter_zero (a : M) (α : ℕ → ℝ)
    (ξ : ℕ → (y : M) → TangentSpace I y) (x₀ : M) :
    riemannianStochasticIter I a α ξ x₀ 0 = x₀ := rfl

/-- Step recurrence for `riemannianStochasticIter`. -/
@[simp]
theorem riemannianStochasticIter_succ (a : M) (α : ℕ → ℝ)
    (ξ : ℕ → (y : M) → TangentSpace I y) (x₀ : M) (t : ℕ) :
    riemannianStochasticIter I a α ξ x₀ (t + 1) =
      riemannianStochasticStep I a (riemannianStochasticIter I a α ξ x₀ t) (α t)
        (ξ t (riemannianStochasticIter I a α ξ x₀ t)) := rfl

/-- Discrete-time geodesic-logarithm stochastic trajectory (Eq. (3)):
`x_{t+1} = geodesicLogStochasticStep I a (x t) (α t) (ξ t (x t))` initialized at `x₀`. -/
@[expose]
def geodesicLogStochasticIter [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    (a : M) (α : ℕ → ℝ) (ξ : ℕ → (y : M) → TangentSpace I y) (x₀ : M) : ℕ → M
  | 0 => x₀
  | t + 1 =>
      let xt := geodesicLogStochasticIter a α ξ x₀ t
      geodesicLogStochasticStep I a xt (α t) (ξ t xt)

/-- At `t = 0`, `geodesicLogStochasticIter` equals `x₀`. -/
@[simp, grind =]
theorem geodesicLogStochasticIter_zero [I.Boundaryless] [IsRiemannianManifold I M]
    [CompleteSpace M] (a : M) (α : ℕ → ℝ) (ξ : ℕ → (y : M) → TangentSpace I y) (x₀ : M) :
    geodesicLogStochasticIter I a α ξ x₀ 0 = x₀ := rfl

/-- Step recurrence for `geodesicLogStochasticIter`. -/
@[simp]
theorem geodesicLogStochasticIter_succ [I.Boundaryless] [IsRiemannianManifold I M]
    [CompleteSpace M] (a : M) (α : ℕ → ℝ) (ξ : ℕ → (y : M) → TangentSpace I y) (x₀ : M) (t : ℕ) :
    geodesicLogStochasticIter I a α ξ x₀ (t + 1) =
      geodesicLogStochasticStep I a (geodesicLogStochasticIter I a α ξ x₀ t) (α t)
        (ξ t (geodesicLogStochasticIter I a α ξ x₀ t)) := rfl

end DiscreteSteps

end Dynamics

/-! ### 3. Scalar Tokens, Contractual Tensors, and Consensus Alignment (Algorithm 1) -/

section ContractualTensors

/-- Idealized semantic override map `F(x, a) = a` replacing a scalar token `x` with the anchor's
contractual tensor representation `a`. -/
@[expose]
def idealContractualMap {M : Type*} (_x a : M) : M := a

/-- Definitional unfolding of `idealContractualMap`. -/
theorem idealContractualMap_def {M : Type*} (x a : M) : idealContractualMap x a = a := rfl

/-- Evaluating `idealContractualMap x a` yields `a`. -/
@[grind =]
theorem idealContractualMap_apply {M : Type*} (x a : M) : idealContractualMap x a = a := rfl

/-- Idempotence of the idealized consensus protocol: `F(F(x, a), a) = F(x, a)`. -/
theorem idealContractualMap_idempotent {M : Type*} (x a : M) :
    idealContractualMap (idealContractualMap x a) a = idealContractualMap x a := rfl

/-- **Non-invertibility of semantic collapse**: on any nontrivial semantic space `M`, the map
`x ↦ F(x, a)` is not injective (and hence admits no left inverse), encoding irreversible loss of
token individuality. -/
theorem not_injective_idealContractualMap {M : Type*} [Nontrivial M] (a : M) :
    ¬ Function.Injective (fun x : M ↦ idealContractualMap x a) := by
  intro hinj
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact hxy (hinj rfl)

/-- A general **contractual binding transformation** `F : M → M → M` with contraction factor
`κ ∈ [0, 1)` around each anchor `a`: `F(a, a) = a` and `dist a (F x a) ≤ κ * dist a x`. -/
@[expose]
def IsContractualBinding {M : Type*} [PseudoMetricSpace M] (F : M → M → M) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ κ < 1 ∧ (∀ a : M, F a a = a) ∧ ∀ x a : M, dist a (F x a) ≤ κ * dist a x

/-- Definitional unfolding of `IsContractualBinding`. -/
theorem isContractualBinding_def {M : Type*} [PseudoMetricSpace M] (F : M → M → M) (κ : ℝ) :
    IsContractualBinding F κ =
      (0 ≤ κ ∧ κ < 1 ∧ (∀ a : M, F a a = a) ∧ ∀ x a : M, dist a (F x a) ≤ κ * dist a x) := rfl

/-- Characterization of `IsContractualBinding`. -/
@[grind =]
theorem isContractualBinding_iff {M : Type*} [PseudoMetricSpace M] {F : M → M → M} {κ : ℝ} :
    IsContractualBinding F κ ↔
      0 ≤ κ ∧ κ < 1 ∧ (∀ a : M, F a a = a) ∧ ∀ x a : M, dist a (F x a) ≤ κ * dist a x := Iff.rfl

/-- `idealContractualMap` is a contractual binding with contraction factor `κ = 0`. -/
theorem isContractualBinding_idealContractualMap {M : Type*} [PseudoMetricSpace M] :
    IsContractualBinding (idealContractualMap (M := M)) 0 := by
  simp [IsContractualBinding, idealContractualMap_apply]

/-- Repeated application of a contractual binding contracts distance to the anchor geometrically:
`dist a (Nat.iterate (fun y ↦ F y a) k x) ≤ κ ^ k * dist a x`. -/
theorem dist_iterate_le_of_isContractualBinding {M : Type*} [PseudoMetricSpace M]
    {F : M → M → M} {κ : ℝ} (hF : IsContractualBinding F κ) (a x : M) (k : ℕ) :
    dist a ((fun y ↦ F y a)^[k] x) ≤ κ ^ k * dist a x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hF.2.2.2 _ a).trans (mul_le_mul_of_nonneg_left ih hF.1)

/-- Consequently, under a contractual binding, the iterated contractual tensor sequence converges
to the anchor `a` as `k → ∞`. -/
theorem tendsto_iterate_of_isContractualBinding {M : Type*} [MetricSpace M]
    {F : M → M → M} {κ : ℝ} (hF : IsContractualBinding F κ) (a x : M) :
    Tendsto (fun k : ℕ ↦ (fun y ↦ F y a)^[k] x) atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ κ ^ k * dist a x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hF.1 hF.2.1).mul_const (dist a x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ dist_nonneg) (fun k ↦ ?_)
  simpa [dist_comm] using dist_iterate_le_of_isContractualBinding hF a x k

section AlgorithmAlignment

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Single deterministic geodesic step of Algorithm 1:
`y ↦ exp_y(α log_y(a))`, moving `y` along the minimizing geodesic toward anchor `a` with step
size `α`. (Note: in Algorithm 1, `g = exp^{-1}_y(a)` points from `y` toward `a`, so moving toward
`a` corresponds to `exp_y(α • riemannianMinLog I M y a)`.) -/
@[expose]
def consensusAlignmentStep (a : M) (α : ℝ) (y : M) : M :=
  riemannianExp I M y (α • riemannianMinLog I M y a)

/-- Definitional unfolding of `consensusAlignmentStep`. -/
theorem consensusAlignmentStep_def (a : M) (α : ℝ) (y : M) :
    consensusAlignmentStep I a α y = riemannianExp I M y (α • riemannianMinLog I M y a) := rfl

/-- `k`-step deterministic consensus alignment trajectory (Algorithm 1) initialized at
scalar token `x`. -/
@[expose]
def consensusAlignmentIter (a : M) (α : ℝ) (x : M) (k : ℕ) : M :=
  (consensusAlignmentStep I a α)^[k] x

/-- Definitional unfolding of `consensusAlignmentIter`. -/
theorem consensusAlignmentIter_def (a : M) (α : ℝ) (x : M) (k : ℕ) :
    consensusAlignmentIter I a α x k = (consensusAlignmentStep I a α)^[k] x := rfl

/-- At `k = 0`, `consensusAlignmentIter` equals the initial scalar token `x`. -/
@[simp, grind =]
theorem consensusAlignmentIter_zero (a : M) (α : ℝ) (x : M) :
    consensusAlignmentIter I a α x 0 = x := rfl

/-- Step recurrence for `consensusAlignmentIter`. -/
@[simp]
theorem consensusAlignmentIter_succ (a : M) (α : ℝ) (x : M) (k : ℕ) :
    consensusAlignmentIter I a α x (k + 1) =
      consensusAlignmentStep I a α (consensusAlignmentIter I a α x k) :=
  Function.iterate_succ_apply' _ k x

/-- For `α ∈ [0, 1]`, a single step `consensusAlignmentStep I a α y` lands on the minimizing
geodesic segment from `y` to `a` and contracts the distance to `a` by `1 - α`:
`dist a (consensusAlignmentStep I a α y) = (1 - α) * dist a y`. -/
theorem dist_consensusAlignmentStep_eq (a y : M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    dist a (consensusAlignmentStep I a α y) = (1 - α) * dist a y := by
  have hmin : ‖riemannianMinLog I M y a‖ ≤
      dist y (riemannianExp I M y (riemannianMinLog I M y a)) := by
    rw [riemannianExp_riemannianMinLog, norm_riemannianMinLog]
  have hdist := dist_riemannianExp_smul_riemannianExp_smul hmin
    (right_mem_Icc.2 zero_le_one) ⟨hα0, hα1⟩
  rw [one_smul, riemannianExp_riemannianMinLog, ← consensusAlignmentStep_def,
    abs_of_nonneg (sub_nonneg.2 hα1), norm_riemannianMinLog, dist_comm y a] at hdist
  exact hdist

/-- Across `k` steps of Algorithm 1 with step size `α ∈ [0, 1]`, the distance to the anchor decays
geometrically as `(1 - α) ^ k * dist a x`. -/
theorem dist_consensusAlignmentIter_eq (a x : M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ) :
    dist a (consensusAlignmentIter I a α x k) = (1 - α) ^ k * dist a x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [consensusAlignmentIter_succ, dist_consensusAlignmentStep_eq I a _ hα0 hα1, ih,
      pow_succ', mul_assoc]

/-- For any step size `α ∈ (0, 1]`, Algorithm 1 (`consensusAlignmentIter`) converges to the anchor
`a` from every initial scalar token `x : M`. -/
theorem tendsto_consensusAlignmentIter (a x : M) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (consensusAlignmentIter I a α x) atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hsub0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hsub1 : 1 - α < 1 := by linarith
  have hlim : Tendsto (fun k : ℕ ↦ (1 - α) ^ k * dist a x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hsub0 hsub1).mul_const (dist a x)
  refine hlim.congr fun k ↦ ?_
  rw [dist_comm (consensusAlignmentIter I a α x k) a,
    dist_consensusAlignmentIter_eq I a x hα0.le hα1 k]

/-- **Counterexample for the minus-sign convention in Eq. (3) and Algorithm 1 line 4**:
on the complete Riemannian manifold `ℝ` (`𝓘(ℝ, ℝ)`) with anchor `a = 0`, state `y = 1`, and step
size `α = 1 / 2`, `riemannianMinLog 𝓘(ℝ, ℝ) ℝ 1 0 = -1` points from `1` toward `0`, so the
minus-sign step `exp_1(-(1/2) log_1(0)) = 3/2` moves away from `0` (increasing distance from `1`
to `3/2`), whereas the repaired descent step `consensusAlignmentStep 𝓘(ℝ, ℝ) 0 (1/2) 1 = 1/2`
contracts the distance to `1/2`. -/
theorem euclidean_sign_convention_counterexample :
    riemannianExp 𝓘(ℝ, ℝ) ℝ (1 : ℝ) (-(1 / 2 : ℝ) • riemannianMinLog 𝓘(ℝ, ℝ) ℝ (1 : ℝ) (0 : ℝ)) =
      (3 / 2 : ℝ) ∧
    consensusAlignmentStep 𝓘(ℝ, ℝ) (0 : ℝ) (1 / 2 : ℝ) (1 : ℝ) = (1 / 2 : ℝ) := by
  have hlog : riemannianMinLog 𝓘(ℝ, ℝ) ℝ (1 : ℝ) (0 : ℝ) = (-1 : ℝ) := by
    let v : ℝ := riemannianMinLog 𝓘(ℝ, ℝ) ℝ (1 : ℝ) (0 : ℝ)
    have hexp : (1 : ℝ) + v = 0 := by
      have h0 := riemannianExp_riemannianMinLog (I := 𝓘(ℝ, ℝ)) (M := ℝ) (1 : ℝ) (0 : ℝ)
      rw [riemannianExp_model_space] at h0
      exact h0
    change v = -1
    linarith
  refine ⟨?_, ?_⟩
  · rw [hlog, riemannianExp_model_space]
    change (1 : ℝ) + -(1 / 2 : ℝ) * (-1 : ℝ) = 3 / 2
    norm_num
  · rw [consensusAlignmentStep_def, hlog, riemannianExp_model_space]
    change (1 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) = 1 / 2
    norm_num

end AlgorithmAlignment

end ContractualTensors

end Papers.arxiv_2602_18450

end
