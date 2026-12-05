module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baroncini, Bahman Gharesifard,
   Giuseppe Notarstefano, "On Reward-Balancing Methods for Reinforcement Learning",
   arXiv:2604.20433, https://arxiv.org/abs/2604.20433v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20433.ControlLaws

import Mathlib.Geometry.Convex.Cone.DualFinite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Infinite-Horizon Optimal Control Problem for Reward Balancing

Formalization of the infinite-horizon (`T = ∞`) optimal control problem of Section 5.3
(`subsec:section_2C`) of Baroncini, Gharesifard, and Notarstefano (`arXiv:2604.20433`):

1. Infinite-horizon OCP feasibility `InfiniteOCPFeasible`, extended-real objective
   `infiniteOCPCost`, and unique optimality of `idealFeedbackControl` for `T = ∞`
   (`prop:ideal_feedback_control_optimality`).
2. Reduction of pointwise condition `(b)` (`hmax proj r ∈ ℱ(r)`) to condition `(a)`, and promotion
   of pointwise contraction over all `r ≤ 0` to a uniform contraction factor `ᾱ ∈ [0, 1)` via
   polyhedral cone finite generation (`PointedCone.DualFG.fg`).
3. Geometric decay of the stage cost `c(R_{t+1})` and existence of a finite-cost feasible
   trajectory.
4. Compactness of reachable sets `reachableSet`, stage feasible sets `stageFeasibleSet`, and
   the trajectory space `infiniteOCPSeqSet` via `isCompact_pi_infinite`, lower semicontinuity
   of `infiniteOCPCost`, and existence of a finite-cost optimal solution
   (`th:sufficient_conditions_feasibility`).

## Source correspondence

- `main_on_rb_methods.tex`, Section 5.3
  (`\label{subsec:section_2C}`, and
  `\label{th:sufficient_conditions_feasibility}`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set

namespace Papers.arxiv_2604_20433

section InfiniteHorizonOCPDefs

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

omit [DecidableEq X] in
/-- Feasibility of a state-control sequence `(traj, Δ)` for the infinite-horizon optimal control
problem (Equation `eq:ideal_optimal_control_problem` with `T = ∞`). -/
structure InfiniteOCPFeasible {ι : Type*} (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (r₀ : U → ℝ)
    (traj : ℕ → (U → ℝ)) (Δ : ℕ → (X → ℝ)) : Prop where
  /-- Initial condition `R_0 = r₀`. -/
  init : traj 0 = r₀
  /-- State dynamics `R_{t+1} = ℓ_{Δ_t}(R_t)` for all `t : ℕ`. -/
  step : ∀ t : ℕ, traj (t + 1) = rewardTransform proj f γ (Δ t) (traj t)
  /-- Linear inequality constraint `Δ_t ∈ ℱ(R_t)` for all `t : ℕ`. -/
  constr : ∀ t : ℕ, Δ t ∈ constraintFeasibleSet P Q (traj t)

omit [DecidableEq X] in
lemma InfiniteOCPFeasible.toFiniteOCPFeasible {ι : Type*} {proj : U → X} {f : U → PMF X}
    {γ : ℝ} {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ} {r₀ : U → ℝ} {traj : ℕ → (U → ℝ)}
    {Δ : ℕ → (X → ℝ)} (hfeas : InfiniteOCPFeasible proj f γ P Q r₀ traj Δ) (T : ℕ) :
    FiniteOCPFeasible proj f γ P Q T r₀ traj Δ where
  init := hfeas.init
  step t _ := hfeas.step t
  constr t _ := hfeas.constr t

omit [DecidableEq X] in
lemma InfiniteOCPFeasible.traj_eq_rewardOrbitTrajectory {ι : Type*} {proj : U → X} {f : U → PMF X}
    {γ : ℝ} {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ} {r₀ : U → ℝ} {traj : ℕ → (U → ℝ)}
    {Δ : ℕ → (X → ℝ)} (hfeas : InfiniteOCPFeasible proj f γ P Q r₀ traj Δ) (t : ℕ) :
    traj t = rewardOrbitTrajectory proj f γ r₀ Δ t :=
  (hfeas.toFiniteOCPFeasible t).traj_eq_rewardOrbitTrajectory t le_rfl

/-- Infinite-horizon OCP cost `∑_{t=1}^∞ c(R_t)` valued in `ℝ≥0∞`
(Equation `eq:ideal_optimal_control_problem` with `T = ∞`). -/
def infiniteOCPCost (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (traj : ℕ → (U → ℝ)) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (stageCost proj (traj (t + 1)))

lemma infiniteOCPCost_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (traj : ℕ → (U → ℝ)) :
    infiniteOCPCost proj traj =
      ∑' t : ℕ, ENNReal.ofReal (stageCost proj (traj (t + 1))) := (rfl)

theorem infiniteOCPFeasible_traj_nonpos {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ} (hPQ : IsValidOCPConstraint proj f hγ₀ hγ₁ P Q)
    {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) {traj : ℕ → (U → ℝ)} {Δ : ℕ → (X → ℝ)}
    (hfeas : InfiniteOCPFeasible proj f γ P Q r₀ traj Δ) (t : ℕ) :
    ∀ u : U, traj t u ≤ 0 :=
  finiteOCPFeasible_traj_nonpos proj f hγ₀ hγ₁ hPQ hr₀ (hfeas.toFiniteOCPFeasible t) t le_rfl

theorem infiniteOCPFeasible_traj_nonpos_of_subset {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hsub : ∀ r : U → ℝ, (∀ u, r u ≤ 0) →
      constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r)
    {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) {traj : ℕ → (U → ℝ)} {Δ : ℕ → (X → ℝ)}
    (hfeas : InfiniteOCPFeasible proj f γ P Q r₀ traj Δ) (t : ℕ) :
    ∀ u : U, traj t u ≤ 0 := by
  induction t with
  | zero =>
    rw [hfeas.init]
    exact hr₀
  | succ t ih =>
    have hadm := hsub (traj t) ih (hfeas.constr t)
    rw [hfeas.step t]
    exact ((mem_admissibleSet_iff proj f hγ₀ hγ₁ _ _).mp hadm).1

theorem infiniteOCPFeasible_admissible_of_subset {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hsub : ∀ r : U → ℝ, (∀ u, r u ≤ 0) →
      constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r)
    {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) {traj : ℕ → (U → ℝ)} {Δ : ℕ → (X → ℝ)}
    (hfeas : InfiniteOCPFeasible proj f γ P Q r₀ traj Δ) :
    IsAdmissibleControl proj f hγ₀ hγ₁ r₀ Δ := by
  rw [isAdmissibleControl_iff]
  intro t
  rw [← hfeas.traj_eq_rewardOrbitTrajectory t]
  exact hsub (traj t)
    (infiniteOCPFeasible_traj_nonpos_of_subset proj f hγ₀ hγ₁ hsub hr₀ hfeas t) (hfeas.constr t)

theorem idealFeedbackControl_infiniteOCP_feasible (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) :
    InfiniteOCPFeasible proj f γ (idealConstraintP X U) (idealConstraintQ proj f γ) r₀
      (rewardOrbitTrajectory proj f γ r₀ (idealFeedbackControl proj f hγ₀ hγ₁ r₀))
      (idealFeedbackControl proj f hγ₀ hγ₁ r₀) := by
  refine ⟨rewardOrbitTrajectory_zero _ _ _ _ _, fun t ↦ rewardOrbitTrajectory_succ _ _ _ _ _ t,
    fun t ↦ ?_⟩
  exact (idealFeedbackControl_finiteOCP_feasible proj f hγ₀ hγ₁ (t + 1) hr₀).constr t
    (Nat.lt_succ_self t)

theorem idealFeedbackControl_infiniteOCPCost_eq_zero (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : U → ℝ) :
    infiniteOCPCost proj
        (rewardOrbitTrajectory proj f γ r₀ (idealFeedbackControl proj f hγ₀ hγ₁ r₀)) = 0 := by
  rw [infiniteOCPCost_def, tsum_eq_zero_iff]
  intro t
  rw [idealFeedbackControl_trajectory_succ]
  have hnp : ∀ u, normalProj proj f hγ₀ hγ₁ r₀ u ≤ 0 := by
    rw [normalProj_def]
    exact (ideal_transformation proj f hγ₀ hγ₁ r₀).1
  rw [(stageCost_eq_zero_iff_mem_normalSet proj hnp).mpr
    (normalProj_mem_normalSet proj f hγ₀ hγ₁ r₀), ENNReal.ofReal_zero]

/-- Proposition `prop:ideal_feedback_control_optimality` (infinite-horizon case `T = ∞`):
for `(idealConstraintP, idealConstraintQ)`, `idealFeedbackControl` is feasible, achieves cost `0`,
and is the unique optimal solution on `ℕ`. -/
theorem idealFeedbackControl_infiniteOCP_unique_optimal (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) :
    let Δ_star := idealFeedbackControl proj f hγ₀ hγ₁ r₀
    let R_star := rewardOrbitTrajectory proj f γ r₀ Δ_star
    InfiniteOCPFeasible proj f γ (idealConstraintP X U) (idealConstraintQ proj f γ) r₀
        R_star Δ_star ∧
      (∀ (traj : ℕ → U → ℝ) (Δ : ℕ → X → ℝ),
        InfiniteOCPFeasible proj f γ (idealConstraintP X U) (idealConstraintQ proj f γ) r₀
          traj Δ →
        infiniteOCPCost proj R_star ≤ infiniteOCPCost proj traj) ∧
      (∀ (traj : ℕ → U → ℝ) (Δ : ℕ → X → ℝ),
        InfiniteOCPFeasible proj f γ (idealConstraintP X U) (idealConstraintQ proj f γ) r₀
          traj Δ →
        infiniteOCPCost proj traj ≤ infiniteOCPCost proj R_star →
        Δ = Δ_star ∧ traj = R_star) := by
  intro Δ_star R_star
  have hPQ := isValidOCPConstraint_ideal proj f hγ₀ hγ₁
  have hfeas_star := idealFeedbackControl_infiniteOCP_feasible proj f hγ₀ hγ₁ hr₀
  have hcost_star := idealFeedbackControl_infiniteOCPCost_eq_zero proj f hγ₀ hγ₁ r₀
  refine ⟨hfeas_star, ?_, ?_⟩
  · intro traj Δ _
    rw [hcost_star]
    exact zero_le
  · intro traj Δ hfeas hle
    have hcost0 : infiniteOCPCost proj traj = 0 :=
      le_antisymm (hle.trans_eq hcost_star) zero_le
    rw [infiniteOCPCost_def, tsum_eq_zero_iff] at hcost0
    have htraj_np := infiniteOCPFeasible_traj_nonpos proj f hγ₀ hγ₁ hPQ hr₀ hfeas
    have hstage0 : ∀ t : ℕ, stageCost proj (traj (t + 1)) = 0 := fun t ↦
      le_antisymm (ENNReal.ofReal_eq_zero.mp (hcost0 t))
        (stageCost_nonneg_of_nonpos proj (htraj_np (t + 1)))
    have hopt0 : ∀ t : ℕ, optValue proj f hγ₀ hγ₁ (traj (t + 1)) = 0 := fun t ↦ by
      have hnorm : traj (t + 1) ∈ normalSet proj :=
        (stageCost_eq_zero_iff_mem_normalSet proj (htraj_np (t + 1))).mp (hstage0 t)
      exact (isNormalMDP_iff proj f hγ₀ hγ₁ _).mp
        ((mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ _).mp hnorm)
    have hΔ : Δ = Δ_star := by
      ext t x
      cases t with
      | zero =>
        have h1 := hopt0 0
        rw [hfeas.step 0, hfeas.init, optValue_rewardTransform] at h1
        have h0 : Δ 0 = optValue proj f hγ₀ hγ₁ r₀ := (sub_eq_zero.mp h1).symm
        dsimp only [Δ_star]
        rw [h0, idealFeedbackControl_zero]
      | succ t =>
        have hcur := hopt0 t
        have hnxt := hopt0 (t + 1)
        rw [hfeas.step (t + 1), optValue_rewardTransform, hcur, zero_sub, neg_eq_zero] at hnxt
        dsimp only [Δ_star]
        rw [idealFeedbackControl_succ]
        exact congr_fun hnxt x
    refine ⟨hΔ, funext fun t ↦ ?_⟩
    rw [hfeas.traj_eq_rewardOrbitTrajectory t, hΔ]

end InfiniteHorizonOCPDefs

section UniformContractionCone

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

lemma contraction_of_hmax_mem_constraintFeasibleSet {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ} {r : U → ℝ}
    (hb : hmax proj r ∈ constraintFeasibleSet P Q r) :
    ∃ α ∈ Set.Ico (0 : ℝ) 1, ∃ Δ ∈ constraintFeasibleSet P Q r,
      ‖optValue proj f hγ₀ hγ₁ r - Δ‖ ≤ α * ‖optValue proj f hγ₀ hγ₁ r‖ :=
  ⟨γ, ⟨hγ₀, hγ₁⟩, hmax proj r, hb, norm_optValue_sub_hmax_le proj f hγ₀ hγ₁ r⟩

omit [Fintype U] [DecidableEq X] in
/-- Linear dependence `r ↦ policyValue proj f hγ₀ hγ₁ r π` as an `ℝ`-linear map. -/
def policyValueLinear (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy proj) : (U → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun r := policyValue proj f hγ₀ hγ₁ r π
  map_add' r₁ r₂ := by
    symm
    refine policyValue_unique proj f hγ₀ hγ₁ (r₁ + r₂) π ?_
    ext x
    rw [policyBellmanOp_apply, bellmanActionVal_def, Pi.add_apply, Pi.add_apply,
      policyValue_eq_bellman proj f hγ₀ hγ₁ r₁ π x,
      policyValue_eq_bellman proj f hγ₀ hγ₁ r₂ π x]
    simp only [Pi.add_apply]
    have hsum : ∑ z : X, (f (π x) z).toReal *
          (policyValue proj f hγ₀ hγ₁ r₁ π z + policyValue proj f hγ₀ hγ₁ r₂ π z) =
        ∑ z : X, (f (π x) z).toReal * policyValue proj f hγ₀ hγ₁ r₁ π z +
          ∑ z : X, (f (π x) z).toReal * policyValue proj f hγ₀ hγ₁ r₂ π z := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsum]
    ring
  map_smul' c r := by
    symm
    refine policyValue_unique proj f hγ₀ hγ₁ (c • r) π ?_
    ext x
    rw [policyBellmanOp_apply, bellmanActionVal_def, RingHom.id_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [policyValue_eq_bellman proj f hγ₀ hγ₁ r π x]
    have hsum : ∑ z : X, (f (π x) z).toReal * (c * policyValue proj f hγ₀ hγ₁ r π z) =
        c * ∑ z : X, (f (π x) z).toReal * policyValue proj f hγ₀ hγ₁ r π z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hsum]
    ring

omit [Fintype U] [DecidableEq X] in
@[simp]
lemma policyValueLinear_apply (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy proj) (r : U → ℝ) :
    policyValueLinear proj f hγ₀ hγ₁ π r = policyValue proj f hγ₀ hγ₁ r π := (rfl)

theorem policyValue_eq_optValue_iff_bellman_le (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) :
    policyValue proj f hγ₀ hγ₁ r π = optValue proj f hγ₀ hγ₁ r ↔
      ∀ u : U, bellmanActionVal f r γ (policyValue proj f hγ₀ hγ₁ r π) u ≤
        policyValue proj f hγ₀ hγ₁ r π (proj u) := by
  constructor
  · intro heq u
    rw [heq]
    have hle := bellmanActionVal_le_optBellmanOp proj f r γ (optValue proj f hγ₀ hγ₁ r)
      (rfl : proj u = proj u)
    rwa [optBellmanOp_optValue] at hle
  · intro hbell
    refine le_antisymm (policyValue_le_optValue proj f hγ₀ hγ₁ r π) ?_
    refine optValue_le_of_optBellmanOp_le proj f hγ₀ hγ₁ r fun x ↦ ?_
    rw [optBellmanOp_apply]
    refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
    rw [← mem_fiberFinset.mp hu]
    exact hbell u

omit [Fintype U] [DecidableEq X] in
/-- Polyhedral cone `K_{π, x₀}` of nonpositive rewards for which `π` is optimal and `-v^*` attains
its supremum norm at state `x₀`. -/
def policyOptMaxCone (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy proj) (x₀ : X) : PointedCone ℝ (U → ℝ) :=
  PointedCone.ofConeComb
    {r : U → ℝ |
      (∀ u : U, r u ≤ 0) ∧
      (∀ u : U, bellmanActionVal f r γ (policyValue proj f hγ₀ hγ₁ r π) u ≤
        policyValue proj f hγ₀ hγ₁ r π (proj u)) ∧
      (∀ x : X, -policyValue proj f hγ₀ hγ₁ r π x ≤ -policyValue proj f hγ₀ hγ₁ r π x₀)}
    ⟨0, by
      refine ⟨fun _ ↦ le_rfl, fun u ↦ ?_, fun x ↦ ?_⟩
      · simp [bellmanActionVal_def, policyValue_eq_zero_of_reward_eq_zero]
      · simp [policyValue_eq_zero_of_reward_eq_zero]⟩
    (by
      rintro r₁ ⟨h1a, h1b, h1c⟩ r₂ ⟨h2a, h2b, h2c⟩ a ha b hb
      have hlin : ∀ r : U → ℝ, policyValue proj f hγ₀ hγ₁ r π =
          policyValueLinear proj f hγ₀ hγ₁ π r := fun _ ↦ rfl
      refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun x ↦ ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [h1a u, h2a u]
      · have hvadd : policyValue proj f hγ₀ hγ₁ (a • r₁ + b • r₂) π =
            a • policyValue proj f hγ₀ hγ₁ r₁ π + b • policyValue proj f hγ₀ hγ₁ r₂ π := by
          rw [hlin, map_add, map_smul, map_smul]
          rfl
        rw [bellmanActionVal_def, hvadd]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsum : ∑ y : X, (f u y).toReal *
              (a * policyValue proj f hγ₀ hγ₁ r₁ π y + b * policyValue proj f hγ₀ hγ₁ r₂ π y) =
            a * ∑ y : X, (f u y).toReal * policyValue proj f hγ₀ hγ₁ r₁ π y +
              b * ∑ y : X, (f u y).toReal * policyValue proj f hγ₀ hγ₁ r₂ π y := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun _ _ ↦ by ring)
            (Finset.sum_congr rfl fun _ _ ↦ by ring)
        rw [hsum]
        have h1 := h1b u
        have h2 := h2b u
        rw [bellmanActionVal_def] at h1 h2
        nlinarith
      · have hvadd : policyValue proj f hγ₀ hγ₁ (a • r₁ + b • r₂) π =
            a • policyValue proj f hγ₀ hγ₁ r₁ π + b • policyValue proj f hγ₀ hγ₁ r₂ π := by
          rw [hlin, map_add, map_smul, map_smul]
          rfl
        rw [hvadd]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [h1c x, h2c x])

omit [Fintype U] [DecidableEq X] in
@[simp]
lemma mem_policyOptMaxCone_iff (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy proj) (x₀ : X) (r : U → ℝ) :
    r ∈ policyOptMaxCone proj f hγ₀ hγ₁ π x₀ ↔
      (∀ u : U, r u ≤ 0) ∧
      (∀ u : U, bellmanActionVal f r γ (policyValue proj f hγ₀ hγ₁ r π) u ≤
        policyValue proj f hγ₀ hγ₁ r π (proj u)) ∧
      (∀ x : X, -policyValue proj f hγ₀ hγ₁ r π x ≤ -policyValue proj f hγ₀ hγ₁ r π x₀) :=
  Iff.rfl

private def coneNonposFunctional (u : U) : Module.Dual ℝ (U → ℝ) :=
  -(LinearMap.proj u : (U → ℝ) →ₗ[ℝ] ℝ)

private def coneBellmanFunctional (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Policy proj) (u : U) : Module.Dual ℝ (U → ℝ) :=
  (LinearMap.proj (proj u)).comp (policyValueLinear proj f hγ₀ hγ₁ π) -
    ((LinearMap.proj u : (U → ℝ) →ₗ[ℝ] ℝ) +
      γ • ∑ y : X, (f u y).toReal •
        ((LinearMap.proj y).comp (policyValueLinear proj f hγ₀ hγ₁ π)))

private def coneMaxFunctional (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Policy proj) (x₀ x : X) : Module.Dual ℝ (U → ℝ) :=
  (LinearMap.proj x).comp (policyValueLinear proj f hγ₀ hγ₁ π) -
    (LinearMap.proj x₀).comp (policyValueLinear proj f hγ₀ hγ₁ π)

omit [Fintype U] [DecidableEq X] in
theorem policyOptMaxCone_fg [Finite U] (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Policy proj) (x₀ : X) :
    (policyOptMaxCone proj f hγ₀ hγ₁ π x₀).FG := by
  classical
  have : Fintype U := Fintype.ofFinite U
  let S₁ : Finset (Module.Dual ℝ (U → ℝ)) := Finset.univ.image (coneNonposFunctional (U := U))
  let S₂ : Finset (Module.Dual ℝ (U → ℝ)) :=
    Finset.univ.image (coneBellmanFunctional proj f hγ₀ hγ₁ π)
  let S₃ : Finset (Module.Dual ℝ (U → ℝ)) :=
    Finset.univ.image (coneMaxFunctional proj f hγ₀ hγ₁ π x₀)
  let S : Finset (Module.Dual ℝ (U → ℝ)) := S₁ ∪ S₂ ∪ S₃
  have hdual : policyOptMaxCone proj f hγ₀ hγ₁ π x₀ =
      PointedCone.dual (LinearMap.id : Module.Dual ℝ (U → ℝ) →ₗ[ℝ] Module.Dual ℝ (U → ℝ))
        (S : Set (Module.Dual ℝ (U → ℝ))) := by
    refine PointedCone.ext fun r ↦ ?_
    rw [mem_policyOptMaxCone_iff, PointedCone.mem_dual]
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      LinearMap.id_apply, S, S₁, S₂, S₃]
    constructor
    · rintro ⟨h1, h2, h3⟩ φ ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨x, rfl⟩)
      · simpa [coneNonposFunctional] using h1 u
      · have h2u := h2 u
        rw [bellmanActionVal_def] at h2u
        simpa [coneBellmanFunctional, Finset.sum_apply, sub_nonneg] using h2u
      · simpa [coneMaxFunctional, sub_nonneg] using neg_le_neg_iff.mp (h3 x)
    · intro h
      refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun x ↦ ?_⟩
      · have hu := h (Or.inl (Or.inl ⟨u, rfl⟩))
        simpa [coneNonposFunctional] using hu
      · have hu := h (Or.inl (Or.inr ⟨u, rfl⟩))
        rw [bellmanActionVal_def]
        simpa [coneBellmanFunctional, Finset.sum_apply, sub_nonneg] using hu
      · have hx := h (Or.inr ⟨x, rfl⟩)
        simpa [coneMaxFunctional, sub_nonneg, neg_le_neg_iff] using hx
  rw [hdual]
  exact PointedCone.DualFG.fg (PointedCone.DualFG.dual_of_finset LinearMap.id S)

private lemma norm_optValue_eq_neg_apply_of_mem_policyOptMaxCone (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Policy proj} {x₀ : X} {r : U → ℝ} (hr : r ∈ policyOptMaxCone proj f hγ₀ hγ₁ π x₀) :
    optValue proj f hγ₀ hγ₁ r = policyValue proj f hγ₀ hγ₁ r π ∧
      ‖optValue proj f hγ₀ hγ₁ r‖ = -optValue proj f hγ₀ hγ₁ r x₀ := by
  rcases (mem_policyOptMaxCone_iff proj f hγ₀ hγ₁ π x₀ r).mp hr with ⟨hnp, hbell, hmax_val⟩
  have hopt_eq : policyValue proj f hγ₀ hγ₁ r π = optValue proj f hγ₀ hγ₁ r :=
    (policyValue_eq_optValue_iff_bellman_le proj f hγ₀ hγ₁ r π).mpr hbell
  have hopt_np : optValue proj f hγ₀ hγ₁ r ≤ 0 := optValue_nonpos_of_nonpos proj f hγ₀ hγ₁ hnp
  refine ⟨hopt_eq.symm, le_antisymm ?_ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (neg_nonneg.mpr (hopt_np x₀))).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (hopt_np x), ← hopt_eq]
    exact hmax_val x
  · rw [← abs_of_nonpos (hopt_np x₀), ← Real.norm_eq_abs]
    exact norm_le_pi_norm (optValue proj f hγ₀ hγ₁ r) x₀

/-- Uniform contraction theorem: pointwise condition `(a)` over all nonpositive rewards `r ≤ 0`
implies a single uniform contraction constant `ᾱ ∈ [0, 1)` independent of `r`
(via polyhedral cone finite generation `PointedCone.DualFG.fg`). -/
theorem exists_uniform_contraction_of_pointwise {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hpt : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      ∃ α ∈ Set.Ico (0 : ℝ) 1, ∃ Δ ∈ constraintFeasibleSet P Q r,
        ‖optValue proj f hγ₀ hγ₁ r - Δ‖ ≤ α * ‖optValue proj f hγ₀ hγ₁ r‖) :
    ∃ αbar ∈ Set.Ico (0 : ℝ) 1, ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      ∃ Δ ∈ constraintFeasibleSet P Q r,
        ‖optValue proj f hγ₀ hγ₁ r - Δ‖ ≤ αbar * ‖optValue proj f hγ₀ hγ₁ r‖ := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun r hr ↦ ?_⟩
    obtain ⟨_, _, Δ, hΔmem, _⟩ := hpt r hr
    have hopt0 : optValue proj f hγ₀ hγ₁ r = 0 := Subsingleton.elim _ _
    have hΔ0 : Δ = 0 := Subsingleton.elim _ _
    refine ⟨Δ, hΔmem, ?_⟩
    rw [hopt0, hΔ0, sub_zero, norm_zero, mul_zero]
  · let G : Policy proj → X → Finset (U → ℝ) := fun π x₀ ↦
      (policyOptMaxCone_fg proj f hγ₀ hγ₁ π x₀).choose
    have hG : ∀ π x₀,
        PointedCone.hull ℝ (G π x₀ : Set (U → ℝ)) = policyOptMaxCone proj f hγ₀ hγ₁ π x₀ :=
      fun π x₀ ↦ (policyOptMaxCone_fg proj f hγ₀ hγ₁ π x₀).choose_spec
    let S_all : Finset (Σ _ : Policy proj, Σ _ : X, U → ℝ) :=
      Finset.univ.sigma fun π ↦ Finset.univ.sigma fun x₀ ↦ G π x₀
    have hS_np : ∀ p ∈ S_all, ∀ u : U, p.2.2 u ≤ 0 := fun ⟨π, x₀, g⟩ hp ↦ by
      simp only [S_all, Finset.mem_sigma, Finset.mem_univ, true_and] at hp
      have hg_cone : g ∈ policyOptMaxCone proj f hγ₀ hγ₁ π x₀ := by
        rw [← hG π x₀]
        exact PointedCone.subset_hull hp
      exact ((mem_policyOptMaxCone_iff proj f hγ₀ hγ₁ π x₀ g).mp hg_cone).1
    let α_choice : (Σ _ : Policy proj, Σ _ : X, U → ℝ) → ℝ := fun p ↦
      if hp : p ∈ S_all then (hpt p.2.2 (hS_np p hp)).choose else 0
    let Δ_choice : (Σ _ : Policy proj, Σ _ : X, U → ℝ) → (X → ℝ) := fun p ↦
      if hp : p ∈ S_all then (hpt p.2.2 (hS_np p hp)).choose_spec.2.choose else 0
    have hα_mem : ∀ p ∈ S_all, α_choice p ∈ Set.Ico (0 : ℝ) 1 := fun p hp ↦ by
      dsimp only [α_choice]
      split_ifs
      exact (hpt p.2.2 (hS_np p hp)).choose_spec.1
    have hΔ_mem : ∀ p ∈ S_all, Δ_choice p ∈ constraintFeasibleSet P Q p.2.2 := fun p hp ↦ by
      dsimp only [Δ_choice]
      split_ifs
      exact (hpt p.2.2 (hS_np p hp)).choose_spec.2.choose_spec.1
    have hΔ_le : ∀ p ∈ S_all,
        ‖optValue proj f hγ₀ hγ₁ p.2.2 - Δ_choice p‖ ≤
          α_choice p * ‖optValue proj f hγ₀ hγ₁ p.2.2‖ := fun p hp ↦ by
      dsimp only [α_choice, Δ_choice]
      split_ifs
      exact (hpt p.2.2 (hS_np p hp)).choose_spec.2.choose_spec.2
    let αbar : ℝ := if hne : S_all.Nonempty then S_all.sup' hne α_choice else 0
    have hαbar_mem : αbar ∈ Set.Ico (0 : ℝ) 1 := by
      dsimp only [αbar]
      split_ifs with hne
      · have hne' : S_all.Nonempty := hne
        obtain ⟨p₀, hp₀⟩ := hne'
        obtain ⟨p₁, hp₁, hsup⟩ := Finset.exists_mem_eq_sup' hne α_choice
        refine ⟨(hα_mem p₀ hp₀).1.trans (Finset.le_sup' α_choice hp₀), ?_⟩
        rw [hsup]
        exact (hα_mem p₁ hp₁).2
      · exact ⟨le_rfl, zero_lt_one⟩
    have hα_le : ∀ p ∈ S_all, α_choice p ≤ αbar := fun p hp ↦ by
      dsimp only [αbar]
      split_ifs with hne
      · exact Finset.le_sup' α_choice hp
      · exact absurd ⟨p, hp⟩ hne
    refine ⟨αbar, hαbar_mem, fun r hr ↦ ?_⟩
    let π := optPolicy proj f hγ₀ hγ₁ r
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun x : X ↦ -policyValue proj f hγ₀ hγ₁ r π x
    have hr_cone : r ∈ policyOptMaxCone proj f hγ₀ hγ₁ π x₀ := by
      rw [mem_policyOptMaxCone_iff]
      refine ⟨hr, ?_, fun x ↦ ?_⟩
      · exact (policyValue_eq_optValue_iff_bellman_le proj f hγ₀ hγ₁ r π).mp
          (policyValue_optPolicy proj f hγ₀ hγ₁ r)
      · rw [← hx₀]
        exact Finset.le_sup' (fun z ↦ -policyValue proj f hγ₀ hγ₁ r π z) (Finset.mem_univ x)
    have hr_hull : r ∈ PointedCone.hull ℝ (G π x₀ : Set (U → ℝ)) := by
      rwa [hG π x₀]
    obtain ⟨c, hsupp, hc_nn, hcsum⟩ := PointedCone.mem_hull_set.mp hr_hull
    have hr_sum : r = ∑ g ∈ G π x₀, c g • g := by
      rw [← hcsum, Finsupp.sum_of_support_subset c (Finset.coe_subset.mp hsupp)
        (fun m a ↦ a • m) fun _ _ ↦ zero_smul ℝ _]
    let Δ : X → ℝ := ∑ g ∈ G π x₀, c g • Δ_choice ⟨π, x₀, g⟩
    have hΔ_feas : Δ ∈ constraintFeasibleSet P Q r := by
      rw [mem_constraintFeasibleSet_iff]
      intro l
      have hP : P *ᵥ r = ∑ g ∈ G π x₀, c g • (P *ᵥ g) := by
        calc P *ᵥ r
            = Matrix.mulVecLin P (∑ g ∈ G π x₀, c g • g) := by rw [← hr_sum]; rfl
          _ = ∑ g ∈ G π x₀, c g • (P *ᵥ g) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun g _ ↦ by rw [map_smul]; rfl
      have hQ : Q *ᵥ Δ = ∑ g ∈ G π x₀, c g • (Q *ᵥ Δ_choice ⟨π, x₀, g⟩) := by
        calc Q *ᵥ Δ
            = Matrix.mulVecLin Q (∑ g ∈ G π x₀, c g • Δ_choice ⟨π, x₀, g⟩) := rfl
          _ = ∑ g ∈ G π x₀, c g • (Q *ᵥ Δ_choice ⟨π, x₀, g⟩) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun g _ ↦ by rw [map_smul]; rfl
      rw [Pi.add_apply, hP, hQ, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_nonpos fun g hg ↦ ?_
      have hp : (⟨π, x₀, g⟩ : Σ _ : Policy proj, Σ _ : X, U → ℝ) ∈ S_all := by
        simp [S_all, hg]
      have hle_l := (mem_constraintFeasibleSet_iff P Q g _).mp (hΔ_mem ⟨π, x₀, g⟩ hp) l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (hc_nn g) hle_l
    refine ⟨Δ, hΔ_feas, ?_⟩
    have hr_norm := norm_optValue_eq_neg_apply_of_mem_policyOptMaxCone proj f hγ₀ hγ₁ hr_cone
    have hg_cone : ∀ g ∈ G π x₀, g ∈ policyOptMaxCone proj f hγ₀ hγ₁ π x₀ := fun g hg ↦ by
      rw [← hG π x₀]
      exact PointedCone.subset_hull hg
    have hopt_sum : optValue proj f hγ₀ hγ₁ r =
        ∑ g ∈ G π x₀, c g • optValue proj f hγ₀ hγ₁ g := by
      calc optValue proj f hγ₀ hγ₁ r
          = policyValueLinear proj f hγ₀ hγ₁ π r := by rw [hr_norm.1, policyValueLinear_apply]
        _ = ∑ g ∈ G π x₀, c g • policyValueLinear proj f hγ₀ hγ₁ π g := by
            conv_lhs => rw [hr_sum, map_sum]
            refine Finset.sum_congr rfl fun g _ ↦ map_smul _ _ _
        _ = ∑ g ∈ G π x₀, c g • optValue proj f hγ₀ hγ₁ g := by
            refine Finset.sum_congr rfl fun g hg ↦ ?_
            rw [policyValueLinear_apply,
              (norm_optValue_eq_neg_apply_of_mem_policyOptMaxCone proj f hγ₀ hγ₁
                (hg_cone g hg)).1]
    have hdiff : optValue proj f hγ₀ hγ₁ r - Δ =
        ∑ g ∈ G π x₀, c g • (optValue proj f hγ₀ hγ₁ g - Δ_choice ⟨π, x₀, g⟩) := by
      rw [hopt_sum, show Δ = ∑ g ∈ G π x₀, c g • Δ_choice ⟨π, x₀, g⟩ from rfl,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ by rw [smul_sub]
    calc ‖optValue proj f hγ₀ hγ₁ r - Δ‖
        ≤ ∑ g ∈ G π x₀, ‖c g • (optValue proj f hγ₀ hγ₁ g - Δ_choice ⟨π, x₀, g⟩)‖ := by
          rw [hdiff]
          exact norm_sum_le _ _
      _ = ∑ g ∈ G π x₀, c g * ‖optValue proj f hγ₀ hγ₁ g - Δ_choice ⟨π, x₀, g⟩‖ := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hc_nn g)]
      _ ≤ ∑ g ∈ G π x₀, c g * (αbar * ‖optValue proj f hγ₀ hγ₁ g‖) := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          have hp : (⟨π, x₀, g⟩ : Σ _ : Policy proj, Σ _ : X, U → ℝ) ∈ S_all := by
            simp [S_all, hg]
          refine mul_le_mul_of_nonneg_left ?_ (hc_nn g)
          exact (hΔ_le ⟨π, x₀, g⟩ hp).trans
            (mul_le_mul_of_nonneg_right (hα_le ⟨π, x₀, g⟩ hp) (norm_nonneg _))
      _ = αbar * (-∑ g ∈ G π x₀, c g * optValue proj f hγ₀ hγ₁ g x₀) := by
          rw [← Finset.sum_neg_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          rw [(norm_optValue_eq_neg_apply_of_mem_policyOptMaxCone proj f hγ₀ hγ₁
            (hg_cone g hg)).2]
          ring
      _ = αbar * ‖optValue proj f hγ₀ hγ₁ r‖ := by
          rw [hr_norm.2, hopt_sum, Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul]

theorem exists_uniform_contraction_of_sufficient_conditions {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hsuff : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      (∃ α ∈ Set.Ico (0 : ℝ) 1, ∃ Δ ∈ constraintFeasibleSet P Q r,
        ‖optValue proj f hγ₀ hγ₁ r - Δ‖ ≤ α * ‖optValue proj f hγ₀ hγ₁ r‖) ∨
      hmax proj r ∈ constraintFeasibleSet P Q r) :
    ∃ αbar ∈ Set.Ico (0 : ℝ) 1, ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      ∃ Δ ∈ constraintFeasibleSet P Q r,
        ‖optValue proj f hγ₀ hγ₁ r - Δ‖ ≤ αbar * ‖optValue proj f hγ₀ hγ₁ r‖ := by
  refine exists_uniform_contraction_of_pointwise proj f hγ₀ hγ₁ fun r hr ↦ ?_
  rcases hsuff r hr with ha | hb
  · exact ha
  · exact contraction_of_hmax_mem_constraintFeasibleSet proj f hγ₀ hγ₁ hb

end UniformContractionCone

section GeometricStageCostBound

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

/-- Given a uniform contraction factor `αbar ∈ [0, 1)`, constructs a feasible infinite-horizon
trajectory with geometrically decaying `‖v^*_{R_t}‖` and stage cost `c(R_{t+1})`, hence finite
`infiniteOCPCost`. -/
theorem exists_infiniteOCPFeasible_geom_bound {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hPQ : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      (constraintFeasibleSet P Q r).Nonempty ∧
        constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r)
    {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) {αbar : ℝ} (hα₀ : 0 ≤ αbar) (hα₁ : αbar < 1)
    (hstep : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      ∃ Δ ∈ constraintFeasibleSet P Q r,
        ‖optValue proj f hγ₀ hγ₁ r - Δ‖ ≤ αbar * ‖optValue proj f hγ₀ hγ₁ r‖) :
    ∃ (traj : ℕ → U → ℝ) (Δ : ℕ → X → ℝ),
      InfiniteOCPFeasible proj f γ P Q r₀ traj Δ ∧
        (∀ t : ℕ, ‖optValue proj f hγ₀ hγ₁ (traj t)‖ ≤
          αbar ^ t * ‖optValue proj f hγ₀ hγ₁ r₀‖) ∧
        (∀ t : ℕ, stageCost proj (traj (t + 1)) ≤
          (Fintype.card X : ℝ) * (1 + γ) * ‖optValue proj f hγ₀ hγ₁ r₀‖ *
            αbar ^ (t + 1)) ∧
        infiniteOCPCost proj traj < ⊤ := by
  classical
  let StateNP := {r : U → ℝ // ∀ u : U, r u ≤ 0}
  let chooseΔ : StateNP → (X → ℝ) := fun s ↦ (hstep s.1 s.2).choose
  have hchooseΔ_mem : ∀ s : StateNP, chooseΔ s ∈ constraintFeasibleSet P Q s.1 :=
    fun s ↦ (hstep s.1 s.2).choose_spec.1
  have hchooseΔ_le : ∀ s : StateNP,
      ‖optValue proj f hγ₀ hγ₁ s.1 - chooseΔ s‖ ≤
        αbar * ‖optValue proj f hγ₀ hγ₁ s.1‖ :=
    fun s ↦ (hstep s.1 s.2).choose_spec.2
  let stepState : StateNP → StateNP := fun s ↦
    ⟨rewardTransform proj f γ (chooseΔ s) s.1, by
      have hadm := (hPQ s.1 s.2).2 (hchooseΔ_mem s)
      exact ((mem_admissibleSet_iff proj f hγ₀ hγ₁ _ _).mp hadm).1⟩
  let seqState : ℕ → StateNP := Nat.rec ⟨r₀, hr₀⟩ fun _ s ↦ stepState s
  let traj : ℕ → U → ℝ := fun t ↦ (seqState t).1
  let Δ : ℕ → X → ℝ := fun t ↦ chooseΔ (seqState t)
  have hfeas : InfiniteOCPFeasible proj f γ P Q r₀ traj Δ :=
    ⟨rfl, fun _ ↦ rfl, fun t ↦ hchooseΔ_mem (seqState t)⟩
  have hnorm_v : ∀ t : ℕ,
      ‖optValue proj f hγ₀ hγ₁ (traj t)‖ ≤ αbar ^ t * ‖optValue proj f hγ₀ hγ₁ r₀‖ := by
    intro t
    induction t with
    | zero => simp [traj, seqState]
    | succ t ih =>
      rw [hfeas.step t, optValue_rewardTransform, pow_succ', mul_assoc]
      calc ‖optValue proj f hγ₀ hγ₁ (traj t) - Δ t‖
          ≤ αbar * ‖optValue proj f hγ₀ hγ₁ (traj t)‖ := hchooseΔ_le (seqState t)
        _ ≤ αbar * (αbar ^ t * ‖optValue proj f hγ₀ hγ₁ r₀‖) :=
            mul_le_mul_of_nonneg_left ih hα₀
  have hstage : ∀ t : ℕ, stageCost proj (traj (t + 1)) ≤
      (Fintype.card X : ℝ) * (1 + γ) * ‖optValue proj f hγ₀ hγ₁ r₀‖ * αbar ^ (t + 1) := by
    intro t
    let S : X → ℝ := ∑ τ ∈ Finset.range (t + 1), Δ τ
    have htraj_sum : traj (t + 1) = rewardTransform proj f γ S r₀ := by
      rw [hfeas.traj_eq_rewardOrbitTrajectory (t + 1),
        rewardOrbitTrajectory_eq_rewardTransform_sum]
    have hrew : traj (t + 1) = fun u ↦ bellmanActionVal f r₀ γ S u + (-S) (proj u) := by
      ext u
      rw [htraj_sum, rewardTransform_apply, bellmanActionVal_def, Pi.neg_apply]
      ring
    have hhmax : ∀ x : X, -hmax proj (traj (t + 1)) x =
        S x - optBellmanOp proj f r₀ γ S x := fun x ↦ by
      rw [hrew, hmax_add_comp_proj]
      simp [optBellmanOp_apply, hmax_apply, bellmanActionVal_def, ← sub_eq_add_neg]
    have hopt_sum : optValue proj f hγ₀ hγ₁ r₀ - S =
        optValue proj f hγ₀ hγ₁ (traj (t + 1)) := by
      rw [hfeas.traj_eq_rewardOrbitTrajectory (t + 1), optValue_rewardOrbitTrajectory]
    have hx_bound : ∀ x : X, -hmax proj (traj (t + 1)) x ≤
        (1 + γ) * ‖optValue proj f hγ₀ hγ₁ r₀‖ * αbar ^ (t + 1) := fun x ↦ by
      have hfix : optBellmanOp proj f r₀ γ (optValue proj f hγ₀ hγ₁ r₀) x =
          optValue proj f hγ₀ hγ₁ r₀ x :=
        congr_fun (optBellmanOp_optValue proj f hγ₀ hγ₁ r₀) x
      have hdecomp : -hmax proj (traj (t + 1)) x =
          (S x - optValue proj f hγ₀ hγ₁ r₀ x) +
            (optBellmanOp proj f r₀ γ (optValue proj f hγ₀ hγ₁ r₀) x -
              optBellmanOp proj f r₀ γ S x) := by
        rw [hhmax x, hfix]
        ring
      have h1 : S x - optValue proj f hγ₀ hγ₁ r₀ x ≤ ‖optValue proj f hγ₀ hγ₁ r₀ - S‖ := by
        have hn := norm_le_pi_norm (optValue proj f hγ₀ hγ₁ r₀ - S) x
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
        exact (le_abs_self _).trans hn
      have h2 : optBellmanOp proj f r₀ γ (optValue proj f hγ₀ hγ₁ r₀) x -
            optBellmanOp proj f r₀ γ S x ≤
          γ * ‖optValue proj f hγ₀ hγ₁ r₀ - S‖ := by
        have hn := norm_le_pi_norm
          (optBellmanOp proj f r₀ γ (optValue proj f hγ₀ hγ₁ r₀) -
            optBellmanOp proj f r₀ γ S) x
        rw [Pi.sub_apply, Real.norm_eq_abs] at hn
        exact ((le_abs_self _).trans hn).trans (norm_optBellmanOp_sub_le proj f r₀ hγ₀ _ _)
      have h3 : ‖optValue proj f hγ₀ hγ₁ r₀ - S‖ ≤
          αbar ^ (t + 1) * ‖optValue proj f hγ₀ hγ₁ r₀‖ := by
        rw [hopt_sum]
        exact hnorm_v (t + 1)
      nlinarith [hdecomp]
    rw [stageCost_def, ← Finset.sum_neg_distrib]
    calc ∑ x : X, -hmax proj (traj (t + 1)) x
        ≤ ∑ _x : X, (1 + γ) * ‖optValue proj f hγ₀ hγ₁ r₀‖ * αbar ^ (t + 1) :=
          Finset.sum_le_sum fun x _ ↦ hx_bound x
      _ = (Fintype.card X : ℝ) * (1 + γ) * ‖optValue proj f hγ₀ hγ₁ r₀‖ * αbar ^ (t + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  let C : ℝ := (Fintype.card X : ℝ) * (1 + γ) * ‖optValue proj f hγ₀ hγ₁ r₀‖ * αbar
  have hs_geom : Summable fun t : ℕ ↦ C * αbar ^ t :=
    (summable_geometric_of_lt_one hα₀ hα₁).mul_left C
  have hs_cost : Summable fun t : ℕ ↦ stageCost proj (traj (t + 1)) := by
    refine Summable.of_nonneg_of_le (fun t ↦ ?_) (fun t ↦ ?_) hs_geom
    · exact stageCost_nonneg_of_nonpos proj fun u ↦ (seqState (t + 1)).2 u
    · refine (hstage t).trans_eq ?_
      rw [pow_succ]
      simp only [C]
      ring
  refine ⟨traj, Δ, hfeas, hnorm_v, hstage, ?_⟩
  rw [infiniteOCPCost_def]
  exact hs_cost.tsum_ofReal_lt_top

end GeometricStageCostBound

section InfiniteHorizonOCPExistence

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

omit [DecidableEq X] in
/-- Reachable reward set `ℜ_t(r₀)` at step `t` under constraints `(P, Q)`. -/
def reachableSet {ι : Type*} (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (r₀ : U → ℝ) : ℕ → Set (U → ℝ)
  | 0 => {r₀}
  | t + 1 =>
    {r' : U → ℝ | ∃ r ∈ reachableSet proj f γ P Q r₀ t,
      ∃ δ ∈ constraintFeasibleSet P Q r, r' = rewardTransform proj f γ δ r}

omit [DecidableEq X] in
@[simp]
lemma reachableSet_zero {ι : Type*} (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (r₀ : U → ℝ) :
    reachableSet proj f γ P Q r₀ 0 = {r₀} := (rfl)

omit [DecidableEq X] in
lemma reachableSet_succ {ι : Type*} (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (r₀ : U → ℝ) (t : ℕ) :
    reachableSet proj f γ P Q r₀ (t + 1) =
      {r' : U → ℝ | ∃ r ∈ reachableSet proj f γ P Q r₀ t,
        ∃ δ ∈ constraintFeasibleSet P Q r, r' = rewardTransform proj f γ δ r} := (rfl)

omit [DecidableEq X] in
/-- Joint stage state-control feasible set `𝔖_t(r₀) = {(R, Δ) | R ∈ ℜ_t(r₀) ∧ Δ ∈ ℱ(R)}`. -/
def stageFeasibleSet {ι : Type*} (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (r₀ : U → ℝ) (t : ℕ) :
    Set ((U → ℝ) × (X → ℝ)) :=
  {p : (U → ℝ) × (X → ℝ) |
    p.1 ∈ reachableSet proj f γ P Q r₀ t ∧ p.2 ∈ constraintFeasibleSet P Q p.1}

omit [DecidableEq X] in
@[simp]
lemma mem_stageFeasibleSet_iff {ι : Type*} (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (r₀ : U → ℝ) (t : ℕ) (p : (U → ℝ) × (X → ℝ)) :
    p ∈ stageFeasibleSet proj f γ P Q r₀ t ↔
      p.1 ∈ reachableSet proj f γ P Q r₀ t ∧ p.2 ∈ constraintFeasibleSet P Q p.1 := Iff.rfl

omit [DecidableEq X] in
/-- Space `Ω_∞(r₀)` of all `InfiniteOCPFeasible` state-control sequences in
`ℕ → (U → ℝ) × (X → ℝ)`. -/
def infiniteOCPSeqSet {ι : Type*} (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (r₀ : U → ℝ) :
    Set (ℕ → (U → ℝ) × (X → ℝ)) :=
  {seq : ℕ → (U → ℝ) × (X → ℝ) |
    InfiniteOCPFeasible proj f γ P Q r₀ (fun t ↦ (seq t).1) (fun t ↦ (seq t).2)}

omit [DecidableEq X] in
@[simp]
lemma mem_infiniteOCPSeqSet_iff {ι : Type*} (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ) (r₀ : U → ℝ) (seq : ℕ → (U → ℝ) × (X → ℝ)) :
    seq ∈ infiniteOCPSeqSet proj f γ P Q r₀ ↔
      InfiniteOCPFeasible proj f γ P Q r₀ (fun t ↦ (seq t).1) (fun t ↦ (seq t).2) := Iff.rfl

private lemma reachableSet_nonpos_and_optValue_le {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hPQ : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      (constraintFeasibleSet P Q r).Nonempty ∧
        constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r)
    {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) (t : ℕ) :
    ∀ r ∈ reachableSet proj f γ P Q r₀ t,
      (∀ u : U, r u ≤ 0) ∧ optValue proj f hγ₀ hγ₁ r₀ ≤ optValue proj f hγ₀ hγ₁ r := by
  induction t with
  | zero =>
    intro r hr
    rw [reachableSet_zero, mem_singleton_iff] at hr
    subst hr
    exact ⟨hr₀, le_rfl⟩
  | succ t ih =>
    rintro r' hr'
    rw [reachableSet_succ] at hr'
    obtain ⟨r, hr_reach, δ, hδ_feas, rfl⟩ := hr'
    obtain ⟨hr_np, hr_opt⟩ := ih r hr_reach
    have hadm := (hPQ r hr_np).2 hδ_feas
    have hδ_np : δ ≤ 0 := by
      have hadm' := hadm
      rw [admissibleSet_eq_nonpos_and_transform_nonpos proj f hγ₀ hγ₁ hr_np] at hadm'
      exact hadm'.1
    refine ⟨((mem_admissibleSet_iff proj f hγ₀ hγ₁ _ _).mp hadm).1, fun x ↦ ?_⟩
    rw [optValue_rewardTransform, Pi.sub_apply]
    have hdx : δ x ≤ 0 := hδ_np x
    linarith [hr_opt x]

private lemma stageFeasibleSet_eq_inter {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hPQ : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      (constraintFeasibleSet P Q r).Nonempty ∧
        constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r)
    {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) (t : ℕ) :
    stageFeasibleSet proj f γ P Q r₀ t =
      (reachableSet proj f γ P Q r₀ t ×ˢ valueContractionBall proj f hγ₀ hγ₁ r₀) ∩
        {p : (U → ℝ) × (X → ℝ) | P *ᵥ p.1 + Q *ᵥ p.2 ≤ 0} := by
  ext ⟨r, δ⟩
  simp only [mem_stageFeasibleSet_iff, mem_inter_iff, mem_prod, mem_ofPred_eq]
  constructor
  · rintro ⟨hr_reach, hδ_constr⟩
    refine ⟨⟨hr_reach, ?_⟩, (mem_constraintFeasibleSet_iff P Q r δ).mp hδ_constr⟩
    obtain ⟨hr_np, hr_opt⟩ :=
      reachableSet_nonpos_and_optValue_le proj f hγ₀ hγ₁ hPQ hr₀ t r hr_reach
    have hadm := (hPQ r hr_np).2 hδ_constr
    have hδ_np : δ ≤ 0 := by
      have hadm' := hadm
      rw [admissibleSet_eq_nonpos_and_transform_nonpos proj f hγ₀ hγ₁ hr_np] at hadm'
      exact hadm'.1
    have hδ_ov : optValue proj f hγ₀ hγ₁ r ≤ δ := by
      have hc : δ ∈ nonposTransformSet proj f γ r := by
        rw [admissibleSet_def] at hadm
        exact hadm.1
      exact (mem_overestimateSet_iff proj f hγ₀ hγ₁ r δ).mp
        (nonposTransformSet_subset_overestimateSet proj f hγ₀ hγ₁ r hc)
    have hv₀_np : optValue proj f hγ₀ hγ₁ r₀ ≤ 0 := optValue_nonpos_of_nonpos proj f hγ₀ hγ₁ hr₀
    rw [mem_valueContractionBall_iff]
    intro x
    have hv0 : optValue proj f hγ₀ hγ₁ r₀ x ≤ 0 := hv₀_np x
    have hle1 : optValue proj f hγ₀ hγ₁ r₀ x ≤ δ x := (hr_opt x).trans (hδ_ov x)
    have hle2 : δ x ≤ 0 := hδ_np x
    rw [abs_of_nonpos hv0, abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith
  · rintro ⟨⟨hr_reach, _⟩, hδ_constr⟩
    exact ⟨hr_reach, (mem_constraintFeasibleSet_iff P Q r δ).mpr hδ_constr⟩

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (g : β → α → ℝ) (hg : ∀ y ∈ s, Continuous (g y)) :
    Continuous fun a : α ↦ ∑ y ∈ s, g y a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert y s hy ih =>
    simp_rw [Finset.sum_insert hy]
    exact (hg y (Finset.mem_insert_self y s)).add
      (ih fun z hz ↦ hg z (Finset.mem_insert_of_mem hz))

omit [DecidableEq X] in
private lemma continuous_mulVec_add_mulVec {ι : Type*} (P : Matrix ι U ℝ) (Q : Matrix ι X ℝ)
    (l : ι) :
    Continuous fun p : (U → ℝ) × (X → ℝ) ↦ (P *ᵥ p.1 + Q *ᵥ p.2) l := by
  have h1 : Continuous fun p : (U → ℝ) × (X → ℝ) ↦ ∑ u : U, P l u * p.1 u :=
    continuous_sum_finset Finset.univ (fun u (p : (U → ℝ) × (X → ℝ)) ↦ P l u * p.1 u)
      fun u _ ↦ continuous_const.mul ((continuous_apply u).comp continuous_fst)
  have h2 : Continuous fun p : (U → ℝ) × (X → ℝ) ↦ ∑ x : X, Q l x * p.2 x :=
    continuous_sum_finset Finset.univ (fun x (p : (U → ℝ) × (X → ℝ)) ↦ Q l x * p.2 x)
      fun x _ ↦ continuous_const.mul ((continuous_apply x).comp continuous_snd)
  have hfun : (fun p : (U → ℝ) × (X → ℝ) ↦ (P *ᵥ p.1 + Q *ᵥ p.2) l) =
      fun p ↦ (∑ u : U, P l u * p.1 u) + (∑ x : X, Q l x * p.2 x) :=
    funext fun p ↦ by simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  exact h1.add h2

omit [Fintype U] [DecidableEq X] in
private lemma continuous_rewardTransform_pair (proj : U → X) (f : U → PMF X) (γ : ℝ) :
    Continuous fun p : (U → ℝ) × (X → ℝ) ↦ rewardTransform proj f γ p.2 p.1 := by
  have h : (fun p : (U → ℝ) × (X → ℝ) ↦ rewardTransform proj f γ p.2 p.1) =
      fun p ↦ p.1 + rewardShiftOp proj f γ p.2 := by
    ext p u
    rw [rewardTransform_def]
  rw [h]
  exact continuous_fst.add ((continuous_rewardShiftOp proj f γ).comp continuous_snd)

theorem isCompact_reachableSet_and_stageFeasibleSet {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hPQ : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      (constraintFeasibleSet P Q r).Nonempty ∧
        constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r)
    {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) (t : ℕ) :
    IsCompact (reachableSet proj f γ P Q r₀ t) ∧
      IsCompact (stageFeasibleSet proj f γ P Q r₀ t) := by
  have hclosed_constr : IsClosed {p : (U → ℝ) × (X → ℝ) | P *ᵥ p.1 + Q *ᵥ p.2 ≤ 0} := by
    have heq : {p : (U → ℝ) × (X → ℝ) | P *ᵥ p.1 + Q *ᵥ p.2 ≤ 0} =
        ⋂ l : ι, {p : (U → ℝ) × (X → ℝ) | (P *ᵥ p.1 + Q *ᵥ p.2) l ≤ 0} := by
      ext p; simp [Pi.le_def]
    rw [heq]
    exact isClosed_iInter fun l ↦
      isClosed_le (continuous_mulVec_add_mulVec P Q l) continuous_const
  induction t with
  | zero =>
    have hR0 : IsCompact (reachableSet proj f γ P Q r₀ 0) := isCompact_singleton
    refine ⟨hR0, ?_⟩
    rw [stageFeasibleSet_eq_inter proj f hγ₀ hγ₁ hPQ hr₀ 0]
    exact (hR0.prod (isCompact_valueContractionBall proj f hγ₀ hγ₁ r₀)).inter_right hclosed_constr
  | succ t ih =>
    have himg : reachableSet proj f γ P Q r₀ (t + 1) =
        (fun p : (U → ℝ) × (X → ℝ) ↦ rewardTransform proj f γ p.2 p.1) ''
          stageFeasibleSet proj f γ P Q r₀ t := by
      ext r'
      simp only [reachableSet_succ, mem_ofPred_eq, mem_image, mem_stageFeasibleSet_iff,
        Prod.exists]
      constructor
      · rintro ⟨r, hr, δ, hδ, rfl⟩
        exact ⟨r, δ, ⟨hr, hδ⟩, rfl⟩
      · rintro ⟨r, δ, ⟨hr, hδ⟩, rfl⟩
        exact ⟨r, hr, δ, hδ, rfl⟩
    have hR : IsCompact (reachableSet proj f γ P Q r₀ (t + 1)) := by
      rw [himg]
      exact ih.2.image (continuous_rewardTransform_pair proj f γ)
    refine ⟨hR, ?_⟩
    rw [stageFeasibleSet_eq_inter proj f hγ₀ hγ₁ hPQ hr₀ (t + 1)]
    exact (hR.prod (isCompact_valueContractionBall proj f hγ₀ hγ₁ r₀)).inter_right hclosed_constr

theorem isCompact_infiniteOCPSeqSet {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hPQ : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      (constraintFeasibleSet P Q r).Nonempty ∧
        constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r)
    {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) :
    IsCompact (infiniteOCPSeqSet proj f γ P Q r₀) := by
  let prodSet : Set (ℕ → (U → ℝ) × (X → ℝ)) :=
    {seq | ∀ t : ℕ, seq t ∈ stageFeasibleSet proj f γ P Q r₀ t}
  let InitSet : Set (ℕ → (U → ℝ) × (X → ℝ)) := {seq | (seq 0).1 = r₀}
  let StepSet : Set (ℕ → (U → ℝ) × (X → ℝ)) :=
    ⋂ t : ℕ, {seq | (seq (t + 1)).1 = rewardTransform proj f γ (seq t).2 (seq t).1}
  have heq : infiniteOCPSeqSet proj f γ P Q r₀ = prodSet ∩ (InitSet ∩ StepSet) := by
    ext seq
    simp only [mem_infiniteOCPSeqSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, prodSet,
      InitSet, StepSet]
    constructor
    · intro hfeas
      have hstage : ∀ t : ℕ, seq t ∈ stageFeasibleSet proj f γ P Q r₀ t := fun t ↦ by
        induction t with
        | zero =>
          refine ⟨?_, hfeas.constr 0⟩
          rw [reachableSet_zero, mem_singleton_iff, hfeas.init]
        | succ t ih =>
          refine ⟨?_, hfeas.constr (t + 1)⟩
          rw [reachableSet_succ]
          exact ⟨(seq t).1, ih.1, (seq t).2, ih.2, hfeas.step t⟩
      exact ⟨hstage, hfeas.init, hfeas.step⟩
    · rintro ⟨hstage, hinit, hstep⟩
      exact ⟨hinit, hstep, fun t ↦ (hstage t).2⟩
  have hProd : IsCompact prodSet :=
    isCompact_pi_infinite fun t ↦
      (isCompact_reachableSet_and_stageFeasibleSet proj f hγ₀ hγ₁ hPQ hr₀ t).2
  have hInit : IsClosed InitSet :=
    isClosed_eq (continuous_fst.comp (continuous_apply 0)) continuous_const
  have hStep : IsClosed StepSet :=
    isClosed_iInter fun t ↦ isClosed_eq
      (continuous_fst.comp (continuous_apply (t + 1)))
      ((continuous_rewardTransform_pair proj f γ).comp (continuous_apply t))
  rw [heq]
  exact hProd.inter_right (hInit.inter hStep)

theorem lowerSemicontinuous_infiniteOCPCost (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] :
    LowerSemicontinuous
      (fun seq : ℕ → (U → ℝ) × (X → ℝ) ↦ infiniteOCPCost proj (fun t ↦ (seq t).1)) := by
  have hstage_cont : Continuous (stageCost proj) := by
    have hfun : stageCost proj = fun r ↦ -∑ x : X, hmax proj r x :=
      funext (stageCost_def proj)
    rw [hfun]
    exact (continuous_sum_finset Finset.univ (fun x r ↦ hmax proj r x) fun x _ ↦
      (continuous_apply x).comp (continuous_hmax proj)).neg
  simp_rw [infiniteOCPCost_def]
  refine lowerSemicontinuous_tsum fun t ↦ Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp
    (hstage_cont.comp (continuous_fst.comp (continuous_apply (t + 1))))

theorem exists_infiniteOCPFeasible_of_valid {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hPQ : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      (constraintFeasibleSet P Q r).Nonempty ∧
        constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r)
    {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) :
    ∃ (traj : ℕ → U → ℝ) (Δ : ℕ → X → ℝ), InfiniteOCPFeasible proj f γ P Q r₀ traj Δ := by
  let StateNP := {r : U → ℝ // ∀ u : U, r u ≤ 0}
  let chooseΔ : StateNP → (X → ℝ) := fun s ↦ (hPQ s.1 s.2).1.some
  have hchoose_mem : ∀ s : StateNP, chooseΔ s ∈ constraintFeasibleSet P Q s.1 :=
    fun s ↦ (hPQ s.1 s.2).1.some_mem
  let stepState : StateNP → StateNP := fun s ↦
    ⟨rewardTransform proj f γ (chooseΔ s) s.1,
      ((mem_admissibleSet_iff proj f hγ₀ hγ₁ _ _).mp ((hPQ s.1 s.2).2 (hchoose_mem s))).1⟩
  let seqState : ℕ → StateNP := Nat.rec ⟨r₀, hr₀⟩ fun _ s ↦ stepState s
  exact ⟨fun t ↦ (seqState t).1, fun t ↦ chooseΔ (seqState t),
    ⟨rfl, fun _ ↦ rfl, fun t ↦ hchoose_mem (seqState t)⟩⟩

/-- Theorem `th:sufficient_conditions_feasibility`: if `P, Q` satisfy
Equation `eq:feasibility_of_general_constraint` and for every `r ≤ 0` either condition `(a)` or
condition `(b)` holds, then for every `r₀ ≤ 0` the infinite-horizon OCP is feasible, has a
finite-cost feasible trajectory, and attains its minimum at an optimal solution
`(traj_star, Δ_star)` with finite cost. -/
theorem sufficient_conditions_infiniteOCP_feasible_and_optimal {ι : Type*} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {P : Matrix ι U ℝ} {Q : Matrix ι X ℝ}
    (hPQ : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      (constraintFeasibleSet P Q r).Nonempty ∧
        constraintFeasibleSet P Q r ⊆ admissibleSet proj f hγ₀ hγ₁ r)
    (hsuff : ∀ r : U → ℝ, (∀ u : U, r u ≤ 0) →
      (∃ α ∈ Set.Ico (0 : ℝ) 1, ∃ Δ ∈ constraintFeasibleSet P Q r,
        ‖optValue proj f hγ₀ hγ₁ r - Δ‖ ≤ α * ‖optValue proj f hγ₀ hγ₁ r‖) ∨
      hmax proj r ∈ constraintFeasibleSet P Q r)
    {r₀ : U → ℝ} (hr₀ : ∀ u : U, r₀ u ≤ 0) :
    ∃ (traj_star : ℕ → U → ℝ) (Δ_star : ℕ → X → ℝ),
      InfiniteOCPFeasible proj f γ P Q r₀ traj_star Δ_star ∧
        infiniteOCPCost proj traj_star < ⊤ ∧
        (∀ (traj : ℕ → U → ℝ) (Δ : ℕ → X → ℝ),
          InfiniteOCPFeasible proj f γ P Q r₀ traj Δ →
          infiniteOCPCost proj traj_star ≤ infiniteOCPCost proj traj) := by
  obtain ⟨αbar, hαbar, hstep⟩ :=
    exists_uniform_contraction_of_sufficient_conditions proj f hγ₀ hγ₁ hsuff
  obtain ⟨traj_bar, Δ_bar, hfeas_bar, _, _, hcost_bar⟩ :=
    exists_infiniteOCPFeasible_geom_bound proj f hγ₀ hγ₁ hPQ hr₀ hαbar.1 hαbar.2 hstep
  have hne : (infiniteOCPSeqSet proj f γ P Q r₀).Nonempty :=
    ⟨fun t ↦ (traj_bar t, Δ_bar t), hfeas_bar⟩
  have hcomp : IsCompact (infiniteOCPSeqSet proj f γ P Q r₀) :=
    isCompact_infiniteOCPSeqSet proj f hγ₀ hγ₁ hPQ hr₀
  have hlsc := (lowerSemicontinuous_infiniteOCPCost proj).lowerSemicontinuousOn
    (infiniteOCPSeqSet proj f γ P Q r₀)
  obtain ⟨seq_star, hseq_mem, hmin⟩ := hlsc.exists_isMinOn hne hcomp
  have hmin_iff := isMinOn_iff.mp hmin
  refine ⟨fun t ↦ (seq_star t).1, fun t ↦ (seq_star t).2, hseq_mem, ?_, ?_⟩
  · exact (hmin_iff (fun t ↦ (traj_bar t, Δ_bar t)) hfeas_bar).trans_lt hcost_bar
  · intro traj Δ hfeas
    exact hmin_iff (fun t ↦ (traj t, Δ t)) hfeas

end InfiniteHorizonOCPExistence

end Papers.arxiv_2604_20433

end
