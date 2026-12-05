module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Studt, Georg Schildbach, "Provably Safe
   Decentralized Contingency MPC under State-Only Information and Limited Sensing for Nonlinear
   Multi-agent Systems", arXiv:2608.30874, https://arxiv.org/abs/2608.30874. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
public import PaperLib.Optimization.Control.StateRollout
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Nonlinear Multi-Agent Model, Safe-Set Generators, and Local Contingency MPC

This module formalizes the discrete-time nonlinear multi-agent model, standing assumptions,
state-dependent safe-set generators, and the local finite-horizon contingency model predictive
control (MPC) problem under standard Lean axioms.

## Main declarations

- **Agent model and safe equilibria**:
  - `Papers.arxiv_2608_30874.DiscreteAgent`: discrete-time nonlinear agent with state map `f_i`,
    linear position readout `C_i`, constraint sets `𝒳_i, 𝒰_i`, positive body radius `r_i > 0`, and
    reference state `x_i^{\mathrm{ref}}`.
  - `Papers.arxiv_2608_30874.DiscreteAgent.pos`,
    `Papers.arxiv_2608_30874.DiscreteAgent.bodyBall`,
    `Papers.arxiv_2608_30874.DiscreteAgent.refPos`.
  - `Papers.arxiv_2608_30874.DiscreteAgent.IsEquilibrium`,
    `Papers.arxiv_2608_30874.DiscreteAgent.IsAdmissibleEquilibrium`,
    `Papers.arxiv_2608_30874.DiscreteAgent.HasAdmissibleRef`,
    `Papers.arxiv_2608_30874.DiscreteAgent.IsAdmissibleSafeEquilibrium`,
    `Papers.arxiv_2608_30874.DiscreteAgent.stateRollout_const_of_isAdmissibleSafeEquilibrium`,
    `Papers.arxiv_2608_30874.DiscreteAgent.disjoint_bodyBall_of_disjoint`.
- **Standing assumptions and safe-set generators**:
  - `Papers.arxiv_2608_30874.DiscreteAgent.IsExactTrajectory`,
    `Papers.arxiv_2608_30874.DiscreteAgent.isExactTrajectory_iff_eq_stateRollout`.
  - `Papers.arxiv_2608_30874.DiscreteAgent.HasPositionInvariance`,
    `Papers.arxiv_2608_30874.DiscreteAgent.stateRollout_add_embedding`.
  - `Papers.arxiv_2608_30874.SensingGraph`.
  - `Papers.arxiv_2608_30874.SafeSetGenerator`,
    `Papers.arxiv_2608_30874.SafeSetGenerator.HasRadiusBound`,
    `Papers.arxiv_2608_30874.closedBallSafeSetGenerator`.
- **Local finite-horizon contingency MPC and nominal completion**:
  - `Papers.arxiv_2608_30874.AgentCosts`,
    `Papers.arxiv_2608_30874.AgentCosts.HasZeroOriginStageCost`,
    `Papers.arxiv_2608_30874.AgentCosts.HasNonnegContingencyCosts`.
  - `Papers.arxiv_2608_30874.ContingencyPlan`,
    `Papers.arxiv_2608_30874.ContingencyMPCPlan`,
    `Papers.arxiv_2608_30874.ContingencyMPCPlan.toContingencyPlan`.
  - `Papers.arxiv_2608_30874.localObjective`,
    `Papers.arxiv_2608_30874.contingencyCost`,
    `Papers.arxiv_2608_30874.nextLyapunovBound`.
  - `Papers.arxiv_2608_30874.IsFeasibleContingencyPlan`,
    `Papers.arxiv_2608_30874.IsFeasibleLocalMPC`,
    `Papers.arxiv_2608_30874.IsOptimalLocalMPC`,
    `Papers.arxiv_2608_30874.bodyBall_subset_of_isFeasibleLocalMPC`.
  - `Papers.arxiv_2608_30874.nominalCompletion`,
    `Papers.arxiv_2608_30874.isFeasibleLocalMPC_nominalCompletion`,
    `Papers.arxiv_2608_30874.exists_feasibleLocalMPC_iff_exists_feasibleContingencyPlan`.

## Source correspondence

In `root.tex`:
- Section II.A: `DiscreteAgent`,
  `DiscreteAgent.pos`, `DiscreteAgent.bodyBall`, `DiscreteAgent.refPos`,
  `DiscreteAgent.IsEquilibrium`, `DiscreteAgent.IsAdmissibleEquilibrium`,
  `DiscreteAgent.HasAdmissibleRef`.
- Section II.B:
  `DiscreteAgent.IsExactTrajectory`, `DiscreteAgent.isExactTrajectory_iff_eq_stateRollout`,
  `DiscreteAgent.HasPositionInvariance`, `DiscreteAgent.dynamics_add_embedding_of_equilibrium`,
  `DiscreteAgent.stateRollout_add_embedding`, `SensingGraph`.
- Section II.C: `SafeSetGenerator`,
  `SafeSetGenerator.HasRadiusBound`, `closedBallSafeSetGenerator`,
  `DiscreteAgent.IsAdmissibleSafeEquilibrium`,
  `DiscreteAgent.stateRollout_const_of_isAdmissibleSafeEquilibrium`,
  `DiscreteAgent.disjoint_bodyBall_of_disjoint`.
- Section III:
  `AgentCosts`, `ContingencyPlan`, `ContingencyMPCPlan`, `localObjective`, `contingencyCost`,
  `nextLyapunovBound`, `IsFeasibleContingencyPlan`, `IsFeasibleLocalMPC`, `IsOptimalLocalMPC`,
  `bodyBall_subset_of_isFeasibleLocalMPC`.
- Section V.B, Remark 1: `nominalCompletion`,
  `isFeasibleLocalMPC_nominalCompletion`,
  `exists_feasibleLocalMPC_iff_exists_feasibleContingencyPlan`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_30874

open PaperLib

/-! ### Agent specification, equilibria, and safe equilibria -/

/-- Discrete-time nonlinear agent specification with position dimension `n_p`, state dimension
`n_i`, and input dimension `m_i`, bundling the nonlinear transition map `dynamics`, linear
position readout `posMap`, state and input constraint sets `stateSet` and `inputSet`, positive
physical body radius `bodyRadius > 0`, and assigned reference state `refState`. -/
@[ext]
structure DiscreteAgent (n_p n_i m_i : ℕ) where
  /-- One-step nonlinear state transition map `f_i(x_i, u_i)`. -/
  dynamics : EuclideanSpace ℝ (Fin n_i) → EuclideanSpace ℝ (Fin m_i) → EuclideanSpace ℝ (Fin n_i)
  /-- Linear position readout operator `C_i : ℝ^{n_i} →ₗ[ℝ] ℝ^{n_p}`. -/
  posMap : EuclideanSpace ℝ (Fin n_i) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p)
  /-- Admissible state constraint set `𝒳_i ⊆ ℝ^{n_i}`. -/
  stateSet : Set (EuclideanSpace ℝ (Fin n_i))
  /-- Admissible input constraint set `𝒰_i ⊆ ℝ^{m_i}`. -/
  inputSet : Set (EuclideanSpace ℝ (Fin m_i))
  /-- Physical Euclidean body radius `r_i` in position space. -/
  bodyRadius : ℝ
  /-- Strict positivity `0 < r_i` of the agent body radius. -/
  bodyRadius_pos : 0 < bodyRadius
  /-- Assigned reference state `x_i^{\mathrm{ref}}`. -/
  refState : EuclideanSpace ℝ (Fin n_i)

section AgentDefs

variable {n_p n_i m_i : ℕ}

/-- Nonnegativity `0 ≤ A.bodyRadius` of an agent's physical body radius. -/
theorem DiscreteAgent.bodyRadius_nonneg (A : DiscreteAgent n_p n_i m_i) :
    0 ≤ A.bodyRadius :=
  A.bodyRadius_pos.le

/-- Position `p_i = C_i x_i` associated with state `x` of agent `A`. -/
def DiscreteAgent.pos (A : DiscreteAgent n_p n_i m_i)
    (x : EuclideanSpace ℝ (Fin n_i)) : EuclideanSpace ℝ (Fin n_p) :=
  A.posMap x

/-- Function-level definitional identity for `DiscreteAgent.pos`. -/
theorem DiscreteAgent.pos_def (A : DiscreteAgent n_p n_i m_i) :
    A.pos = A.posMap := by rfl

@[simp, grind =]
lemma DiscreteAgent.pos_apply (A : DiscreteAgent n_p n_i m_i)
    (x : EuclideanSpace ℝ (Fin n_i)) :
    A.pos x = A.posMap x := by rfl

/-- Closed Euclidean body ball `𝔹(C_i x, r_i)` occupied by agent `A` at state `x`. -/
noncomputable def DiscreteAgent.bodyBall (A : DiscreteAgent n_p n_i m_i)
    (x : EuclideanSpace ℝ (Fin n_i)) : Set (EuclideanSpace ℝ (Fin n_p)) :=
  Metric.closedBall (A.posMap x) A.bodyRadius

/-- Function-level definitional identity for `DiscreteAgent.bodyBall`. -/
theorem DiscreteAgent.bodyBall_def (A : DiscreteAgent n_p n_i m_i) :
    A.bodyBall = fun x ↦ Metric.closedBall (A.posMap x) A.bodyRadius := by rfl

@[simp, grind =]
lemma DiscreteAgent.bodyBall_apply (A : DiscreteAgent n_p n_i m_i)
    (x : EuclideanSpace ℝ (Fin n_i)) :
    A.bodyBall x = Metric.closedBall (A.posMap x) A.bodyRadius := by rfl

/-- The center position `A.posMap x` belongs to the agent's physical body ball `A.bodyBall x`. -/
theorem DiscreteAgent.pos_mem_bodyBall (A : DiscreteAgent n_p n_i m_i)
    (x : EuclideanSpace ℝ (Fin n_i)) :
    A.posMap x ∈ A.bodyBall x :=
  Metric.mem_closedBall_self A.bodyRadius_nonneg

/-- Every physical body ball `A.bodyBall x` is nonempty. -/
theorem DiscreteAgent.bodyBall_nonempty (A : DiscreteAgent n_p n_i m_i)
    (x : EuclideanSpace ℝ (Fin n_i)) :
    (A.bodyBall x).Nonempty :=
  ⟨A.posMap x, A.pos_mem_bodyBall x⟩

/-- Reference position `p_i^{\mathrm{ref}} = C_i x_i^{\mathrm{ref}}` of agent `A`. -/
def DiscreteAgent.refPos (A : DiscreteAgent n_p n_i m_i) : EuclideanSpace ℝ (Fin n_p) :=
  A.posMap A.refState

/-- Definitional identity for `DiscreteAgent.refPos`. -/
@[simp, grind =]
theorem DiscreteAgent.refPos_def (A : DiscreteAgent n_p n_i m_i) :
    A.refPos = A.posMap A.refState := by rfl

/-- State-input pair `(xBar, uBar)` is an equilibrium `f_i(xBar, uBar) = xBar` of agent `A`. -/
def DiscreteAgent.IsEquilibrium (A : DiscreteAgent n_p n_i m_i)
    (xBar : EuclideanSpace ℝ (Fin n_i)) (uBar : EuclideanSpace ℝ (Fin m_i)) : Prop :=
  A.dynamics xBar uBar = xBar

/-- Function-level definitional identity for `DiscreteAgent.IsEquilibrium`. -/
theorem DiscreteAgent.isEquilibrium_def (A : DiscreteAgent n_p n_i m_i) :
    A.IsEquilibrium = fun xBar uBar ↦ A.dynamics xBar uBar = xBar := by rfl

@[simp, grind =]
lemma DiscreteAgent.isEquilibrium_iff (A : DiscreteAgent n_p n_i m_i)
    (xBar : EuclideanSpace ℝ (Fin n_i)) (uBar : EuclideanSpace ℝ (Fin m_i)) :
    A.IsEquilibrium xBar uBar ↔ A.dynamics xBar uBar = xBar := by rfl

/-- State-input pair `(xBar, uBar)` is an admissible equilibrium of agent `A`:
`xBar ∈ A.stateSet`, `uBar ∈ A.inputSet`, and `A.dynamics xBar uBar = xBar`. -/
def DiscreteAgent.IsAdmissibleEquilibrium (A : DiscreteAgent n_p n_i m_i)
    (xBar : EuclideanSpace ℝ (Fin n_i)) (uBar : EuclideanSpace ℝ (Fin m_i)) : Prop :=
  xBar ∈ A.stateSet ∧ uBar ∈ A.inputSet ∧ A.dynamics xBar uBar = xBar

/-- Function-level definitional identity for `DiscreteAgent.IsAdmissibleEquilibrium`. -/
theorem DiscreteAgent.isAdmissibleEquilibrium_def (A : DiscreteAgent n_p n_i m_i) :
    A.IsAdmissibleEquilibrium =
      fun xBar uBar ↦ xBar ∈ A.stateSet ∧ uBar ∈ A.inputSet ∧ A.dynamics xBar uBar = xBar := by rfl

@[simp, grind =]
lemma DiscreteAgent.isAdmissibleEquilibrium_iff (A : DiscreteAgent n_p n_i m_i)
    (xBar : EuclideanSpace ℝ (Fin n_i)) (uBar : EuclideanSpace ℝ (Fin m_i)) :
    A.IsAdmissibleEquilibrium xBar uBar ↔
      xBar ∈ A.stateSet ∧ uBar ∈ A.inputSet ∧ A.dynamics xBar uBar = xBar := by rfl

/-- Every admissible equilibrium is an equilibrium of the agent dynamics. -/
theorem DiscreteAgent.IsAdmissibleEquilibrium.isEquilibrium {A : DiscreteAgent n_p n_i m_i}
    {xBar : EuclideanSpace ℝ (Fin n_i)} {uBar : EuclideanSpace ℝ (Fin m_i)}
    (h : A.IsAdmissibleEquilibrium xBar uBar) :
    A.IsEquilibrium xBar uBar :=
  h.2.2

/-- Reference-admissibility condition: there exists an admissible input `uRef` making
`(A.refState, uRef)` an admissible equilibrium of agent `A`. -/
def DiscreteAgent.HasAdmissibleRef (A : DiscreteAgent n_p n_i m_i) : Prop :=
  ∃ uRef, A.IsAdmissibleEquilibrium A.refState uRef

/-- Definitional identity for `DiscreteAgent.HasAdmissibleRef`. -/
theorem DiscreteAgent.hasAdmissibleRef_def (A : DiscreteAgent n_p n_i m_i) :
    A.HasAdmissibleRef = ∃ uRef, A.IsAdmissibleEquilibrium A.refState uRef := by rfl

@[simp, grind =]
lemma DiscreteAgent.hasAdmissibleRef_iff (A : DiscreteAgent n_p n_i m_i) :
    A.HasAdmissibleRef ↔
      ∃ uRef, A.refState ∈ A.stateSet ∧ uRef ∈ A.inputSet ∧
        A.dynamics A.refState uRef = A.refState := by rfl

/-- Admissible safe equilibrium of agent `A` with respect to position-space safe set `safeSet`:
`(xBar, uBar)` lies in `A.stateSet × A.inputSet`, is a fixed point of `A.dynamics`, and keeps the
agent's closed body ball `𝔹(C_i xBar, r_i)` inside `safeSet`. -/
def DiscreteAgent.IsAdmissibleSafeEquilibrium {n_p n_i m_i : ℕ}
    (A : DiscreteAgent n_p n_i m_i)
    (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (xBar : EuclideanSpace ℝ (Fin n_i))
    (uBar : EuclideanSpace ℝ (Fin m_i)) : Prop :=
  xBar ∈ A.stateSet ∧ uBar ∈ A.inputSet ∧ A.dynamics xBar uBar = xBar ∧
    Metric.closedBall (A.posMap xBar) A.bodyRadius ⊆ safeSet

/-- Function-level definitional identity for `DiscreteAgent.IsAdmissibleSafeEquilibrium`. -/
theorem DiscreteAgent.isAdmissibleSafeEquilibrium_def (A : DiscreteAgent n_p n_i m_i) :
    A.IsAdmissibleSafeEquilibrium = fun safeSet xBar uBar ↦
      xBar ∈ A.stateSet ∧ uBar ∈ A.inputSet ∧ A.dynamics xBar uBar = xBar ∧
        Metric.closedBall (A.posMap xBar) A.bodyRadius ⊆ safeSet := by rfl

@[simp, grind =]
lemma DiscreteAgent.isAdmissibleSafeEquilibrium_iff (A : DiscreteAgent n_p n_i m_i)
    (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (xBar : EuclideanSpace ℝ (Fin n_i)) (uBar : EuclideanSpace ℝ (Fin m_i)) :
    A.IsAdmissibleSafeEquilibrium safeSet xBar uBar ↔
      xBar ∈ A.stateSet ∧ uBar ∈ A.inputSet ∧ A.dynamics xBar uBar = xBar ∧
        Metric.closedBall (A.posMap xBar) A.bodyRadius ⊆ safeSet := by rfl

/-- An admissible safe equilibrium is an admissible equilibrium. -/
theorem DiscreteAgent.IsAdmissibleSafeEquilibrium.isAdmissibleEquilibrium
    {A : DiscreteAgent n_p n_i m_i} {safeSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {xBar : EuclideanSpace ℝ (Fin n_i)} {uBar : EuclideanSpace ℝ (Fin m_i)}
    (h : A.IsAdmissibleSafeEquilibrium safeSet xBar uBar) :
    A.IsAdmissibleEquilibrium xBar uBar :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Monotonicity of `DiscreteAgent.IsAdmissibleSafeEquilibrium` with respect to enlarging the
ambient safe set `S₁ ⊆ S₂`. -/
theorem DiscreteAgent.IsAdmissibleSafeEquilibrium.mono
    {A : DiscreteAgent n_p n_i m_i} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    {xBar : EuclideanSpace ℝ (Fin n_i)} {uBar : EuclideanSpace ℝ (Fin m_i)}
    (h : A.IsAdmissibleSafeEquilibrium S₁ xBar uBar) (hS : S₁ ⊆ S₂) :
    A.IsAdmissibleSafeEquilibrium S₂ xBar uBar :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hS⟩

/-- Rolling out `Dynamics.stateRollout` from an equilibrium `xBar` under constant control `uBar`
holds the state identically at `xBar` for all discrete steps `k : ℕ`. -/
theorem DiscreteAgent.stateRollout_const_of_isEquilibrium
    {A : DiscreteAgent n_p n_i m_i}
    {xBar : EuclideanSpace ℝ (Fin n_i)} {uBar : EuclideanSpace ℝ (Fin m_i)}
    (hEq : A.IsEquilibrium xBar uBar) (k : ℕ) :
    Dynamics.stateRollout (fun _ ↦ A.dynamics) xBar (fun _ ↦ uBar) k = xBar := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Dynamics.stateRollout_succ, ih, hEq]

/-- Applying the constant equilibrium input `fun _ ↦ uBar` from an admissible safe equilibrium
`xBar` keeps `Dynamics.stateRollout` equal to `xBar`, admissible in `A.stateSet`, and with physical
body ball `A.bodyBall` inside `safeSet` for all `k : ℕ`. -/
theorem DiscreteAgent.stateRollout_const_of_isAdmissibleSafeEquilibrium
    {A : DiscreteAgent n_p n_i m_i} {safeSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {xBar : EuclideanSpace ℝ (Fin n_i)} {uBar : EuclideanSpace ℝ (Fin m_i)}
    (h : A.IsAdmissibleSafeEquilibrium safeSet xBar uBar) (k : ℕ) :
    Dynamics.stateRollout (fun _ ↦ A.dynamics) xBar (fun _ ↦ uBar) k = xBar ∧
      Dynamics.stateRollout (fun _ ↦ A.dynamics) xBar (fun _ ↦ uBar) k ∈ A.stateSet ∧
      A.bodyBall (Dynamics.stateRollout (fun _ ↦ A.dynamics) xBar (fun _ ↦ uBar) k) ⊆ safeSet := by
  have hroll : Dynamics.stateRollout (fun _ ↦ A.dynamics) xBar (fun _ ↦ uBar) k = xBar :=
    A.stateRollout_const_of_isEquilibrium h.2.2.1 k
  rw [hroll]
  exact ⟨rfl, h.1, h.2.2.2⟩

/-- Geometric collision-avoidance implication: if two agents keep their physical body balls inside
disjoint active safe sets `S₁` and `S₂`, then their physical body balls are disjoint. -/
theorem DiscreteAgent.disjoint_bodyBall_of_disjoint {n_i₁ m_i₁ n_i₂ m_i₂ : ℕ}
    {A₁ : DiscreteAgent n_p n_i₁ m_i₁} {A₂ : DiscreteAgent n_p n_i₂ m_i₂}
    {x₁ : EuclideanSpace ℝ (Fin n_i₁)} {x₂ : EuclideanSpace ℝ (Fin n_i₂)}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (h₁ : A₁.bodyBall x₁ ⊆ S₁) (h₂ : A₂.bodyBall x₂ ⊆ S₂) (hDisj : Disjoint S₁ S₂) :
    Disjoint (A₁.bodyBall x₁) (A₂.bodyBall x₂) :=
  Disjoint.mono h₁ h₂ hDisj

/-- Disjointness of two agents' physical body balls implies strict center-to-center separation
exceeding the sum of their body radii `r₁ + r₂ < dist (C₁ x₁) (C₂ x₂)`. -/
theorem DiscreteAgent.add_bodyRadius_lt_dist_of_disjoint_bodyBall {n_i₁ m_i₁ n_i₂ m_i₂ : ℕ}
    {A₁ : DiscreteAgent n_p n_i₁ m_i₁} {A₂ : DiscreteAgent n_p n_i₂ m_i₂}
    {x₁ : EuclideanSpace ℝ (Fin n_i₁)} {x₂ : EuclideanSpace ℝ (Fin n_i₂)}
    (hDisj : Disjoint (A₁.bodyBall x₁) (A₂.bodyBall x₂)) :
    A₁.bodyRadius + A₂.bodyRadius < dist (A₁.posMap x₁) (A₂.posMap x₂) := by
  by_contra hle
  push Not at hle
  set p₁ := A₁.posMap x₁
  set p₂ := A₂.posMap x₂
  set r₁ := A₁.bodyRadius
  set r₂ := A₂.bodyRadius
  have hr₁ : 0 < r₁ := A₁.bodyRadius_pos
  have hr₂ : 0 < r₂ := A₂.bodyRadius_pos
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  let q : EuclideanSpace ℝ (Fin n_p) :=
    (r₂ / (r₁ + r₂)) • p₁ + (r₁ / (r₁ + r₂)) • p₂
  have hq₁ : q - p₁ = (r₁ / (r₁ + r₂)) • (p₂ - p₁) := by
    have hcoeff : r₂ / (r₁ + r₂) - 1 = -(r₁ / (r₁ + r₂)) := by
      field_simp [hsum.ne']
      ring
    calc
      q - p₁ = (r₂ / (r₁ + r₂) - 1) • p₁ + (r₁ / (r₁ + r₂)) • p₂ := by
        simp [q, sub_smul, add_sub_right_comm]
      _ = (r₁ / (r₁ + r₂)) • (p₂ - p₁) := by
        rw [hcoeff, neg_smul, smul_sub]
        abel
  have hq₂ : q - p₂ = (r₂ / (r₁ + r₂)) • (p₁ - p₂) := by
    have hcoeff : r₁ / (r₁ + r₂) - 1 = -(r₂ / (r₁ + r₂)) := by
      field_simp [hsum.ne']
      ring
    calc
      q - p₂ = (r₂ / (r₁ + r₂)) • p₁ + (r₁ / (r₁ + r₂) - 1) • p₂ := by
        simp [q, sub_smul, add_sub_assoc]
      _ = (r₂ / (r₁ + r₂)) • (p₁ - p₂) := by
        rw [hcoeff, neg_smul, smul_sub]
        abel
  have hmem₁ : q ∈ A₁.bodyBall x₁ := by
    rw [DiscreteAgent.bodyBall_apply, Metric.mem_closedBall, dist_eq_norm, hq₁, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr₁.le hsum.le), ← dist_eq_norm, dist_comm,
      div_mul_eq_mul_div, div_le_iff₀ hsum]
    exact mul_le_mul_of_nonneg_left hle hr₁.le
  have hmem₂ : q ∈ A₂.bodyBall x₂ := by
    rw [DiscreteAgent.bodyBall_apply, Metric.mem_closedBall, dist_eq_norm, hq₂, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr₂.le hsum.le), ← dist_eq_norm,
      div_mul_eq_mul_div, div_le_iff₀ hsum]
    exact mul_le_mul_of_nonneg_left hle hr₂.le
  exact Set.disjoint_left.mp hDisj hmem₁ hmem₂

/-! ### Standing assumptions and state-dependent safe-set generators -/

/-- Exact closed-loop dynamics condition: the state trajectory `x` evolves under control sequence
`u` via `x (t + 1) = A.dynamics (x t) (u t)` at every discrete time `t : ℕ`, with zero disturbance
or model mismatch. -/
def DiscreteAgent.IsExactTrajectory (A : DiscreteAgent n_p n_i m_i)
    (x : ℕ → EuclideanSpace ℝ (Fin n_i)) (u : ℕ → EuclideanSpace ℝ (Fin m_i)) : Prop :=
  ∀ t, x (t + 1) = A.dynamics (x t) (u t)

/-- Function-level definitional identity for `DiscreteAgent.IsExactTrajectory`. -/
theorem DiscreteAgent.isExactTrajectory_def (A : DiscreteAgent n_p n_i m_i) :
    A.IsExactTrajectory = fun x u ↦ ∀ t, x (t + 1) = A.dynamics (x t) (u t) := by rfl

@[simp, grind =]
lemma DiscreteAgent.isExactTrajectory_iff (A : DiscreteAgent n_p n_i m_i)
    (x : ℕ → EuclideanSpace ℝ (Fin n_i)) (u : ℕ → EuclideanSpace ℝ (Fin m_i)) :
    A.IsExactTrajectory x u ↔ ∀ t, x (t + 1) = A.dynamics (x t) (u t) := by rfl

/-- Bridge from `DiscreteAgent.IsExactTrajectory` to `Dynamics.stateRollout`: a sequence `x`
satisfies exact agent dynamics under `u` if and only if `x` equals the state rollout starting from
`x 0` under time-invariant transition map `fun _ ↦ A.dynamics`. -/
theorem DiscreteAgent.isExactTrajectory_iff_eq_stateRollout
    (A : DiscreteAgent n_p n_i m_i)
    (x : ℕ → EuclideanSpace ℝ (Fin n_i)) (u : ℕ → EuclideanSpace ℝ (Fin m_i)) :
    A.IsExactTrajectory x u ↔ x = Dynamics.stateRollout (fun _ ↦ A.dynamics) (x 0) u := by
  rw [← Dynamics.isStateTrajectory_iff_eq_stateRollout (fun _ ↦ A.dynamics) (x 0) u x,
    DiscreteAgent.isExactTrajectory_iff]
  exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩

/-- Initialized bridge between `DiscreteAgent.IsExactTrajectory` with `x 0 = x₀` and
`Dynamics.stateRollout`. -/
theorem DiscreteAgent.init_and_isExactTrajectory_iff_eq_stateRollout
    (A : DiscreteAgent n_p n_i m_i) (x₀ : EuclideanSpace ℝ (Fin n_i))
    (x : ℕ → EuclideanSpace ℝ (Fin n_i)) (u : ℕ → EuclideanSpace ℝ (Fin m_i)) :
    (x 0 = x₀ ∧ A.IsExactTrajectory x u) ↔
      x = Dynamics.stateRollout (fun _ ↦ A.dynamics) x₀ u :=
  Dynamics.isStateTrajectory_iff_eq_stateRollout (fun _ ↦ A.dynamics) x₀ u x

/-- Position-translation invariance of agent `A`: there exists an embedding
`φ : ℝ^{n_p} → ℝ^{n_i}` right-inverting `A.posMap` (`C_i (φ δ) = δ`) and commuting with
`A.dynamics` on all admissible state-input pairs `(x, u) ∈ A.stateSet × A.inputSet`. -/
def DiscreteAgent.HasPositionInvariance (A : DiscreteAgent n_p n_i m_i) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_i),
    (∀ δ, A.posMap (φ δ) = δ) ∧
      ∀ x ∈ A.stateSet, ∀ u ∈ A.inputSet, ∀ δ,
        A.dynamics (x + φ δ) u = A.dynamics x u + φ δ

/-- Definitional identity for `DiscreteAgent.HasPositionInvariance`. -/
theorem DiscreteAgent.hasPositionInvariance_def (A : DiscreteAgent n_p n_i m_i) :
    A.HasPositionInvariance =
      ∃ φ : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_i),
        (∀ δ, A.posMap (φ δ) = δ) ∧
          ∀ x ∈ A.stateSet, ∀ u ∈ A.inputSet, ∀ δ,
            A.dynamics (x + φ δ) u = A.dynamics x u + φ δ := by rfl

@[simp, grind =]
lemma DiscreteAgent.hasPositionInvariance_iff (A : DiscreteAgent n_p n_i m_i) :
    A.HasPositionInvariance ↔
      ∃ φ : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_i),
        (∀ δ, A.posMap (φ δ) = δ) ∧
          ∀ x ∈ A.stateSet, ∀ u ∈ A.inputSet, ∀ δ,
            A.dynamics (x + φ δ) u = A.dynamics x u + φ δ := by rfl

/-- Translating a state `x` by an embedding `φ` satisfying `C_i (φ δ) = δ` translates its position
readout by `δ`. -/
theorem DiscreteAgent.posMap_add_embedding (A : DiscreteAgent n_p n_i m_i)
    {φ : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_i)}
    (hφ_pos : ∀ δ, A.posMap (φ δ) = δ)
    (x : EuclideanSpace ℝ (Fin n_i)) (δ : EuclideanSpace ℝ (Fin n_p)) :
    A.posMap (x + φ δ) = A.posMap x + δ := by
  rw [map_add, hφ_pos]

/-- Equilibrium translation under a position-invariance embedding `φ`: if `(xBar, uBar)` is an
admissible equilibrium of `A`, then `(xBar + φ δ, uBar)` is an equilibrium of `A` with position
`A.posMap xBar + δ`. -/
theorem DiscreteAgent.dynamics_add_embedding_of_equilibrium (A : DiscreteAgent n_p n_i m_i)
    {φ : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_i)}
    (hφ_pos : ∀ δ, A.posMap (φ δ) = δ)
    (hφ_dyn : ∀ x ∈ A.stateSet, ∀ u ∈ A.inputSet, ∀ δ,
      A.dynamics (x + φ δ) u = A.dynamics x u + φ δ)
    {xBar : EuclideanSpace ℝ (Fin n_i)} {uBar : EuclideanSpace ℝ (Fin m_i)}
    (hx : xBar ∈ A.stateSet) (hu : uBar ∈ A.inputSet) (hEq : A.dynamics xBar uBar = xBar)
    (δ : EuclideanSpace ℝ (Fin n_p)) :
    A.dynamics (xBar + φ δ) uBar = xBar + φ δ ∧
      A.posMap (xBar + φ δ) = A.posMap xBar + δ := by
  refine ⟨?_, A.posMap_add_embedding hφ_pos xBar δ⟩
  rw [hφ_dyn xBar hx uBar hu δ, hEq]

/-- Existential equilibrium translation directly from `DiscreteAgent.HasPositionInvariance`. -/
theorem DiscreteAgent.exists_equilibrium_translation_of_hasPositionInvariance
    {A : DiscreteAgent n_p n_i m_i} (hInv : A.HasPositionInvariance) :
    ∃ φ : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_i),
      (∀ δ, A.posMap (φ δ) = δ) ∧
      ∀ {xBar : EuclideanSpace ℝ (Fin n_i)} {uBar : EuclideanSpace ℝ (Fin m_i)},
        A.IsAdmissibleEquilibrium xBar uBar → ∀ δ,
          A.dynamics (xBar + φ δ) uBar = xBar + φ δ ∧
            A.posMap (xBar + φ δ) = A.posMap xBar + δ := by
  rcases hInv with ⟨φ, hφ_pos, hφ_dyn⟩
  exact ⟨φ, hφ_pos, fun ⟨hx, hu, hEq⟩ δ ↦
    A.dynamics_add_embedding_of_equilibrium hφ_pos hφ_dyn hx hu hEq δ⟩

/-- Finite-horizon rollout translation under a position-invariance embedding `φ`: if the unshifted
rollout stays in `A.stateSet` and controls stay in `A.inputSet` for all steps `t < T`, then for
all `k ≤ T` shifting the initial state by `φ δ` shifts both the rolled-out state by `φ δ` and its
position readout by `δ`. -/
theorem DiscreteAgent.stateRollout_add_embedding (A : DiscreteAgent n_p n_i m_i)
    {φ : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_i)}
    (hφ_pos : ∀ δ, A.posMap (φ δ) = δ)
    (hφ_dyn : ∀ x ∈ A.stateSet, ∀ u ∈ A.inputSet, ∀ δ,
      A.dynamics (x + φ δ) u = A.dynamics x u + φ δ)
    {x₀ : EuclideanSpace ℝ (Fin n_i)} {u : ℕ → EuclideanSpace ℝ (Fin m_i)} {T : ℕ}
    (hx : ∀ t < T, Dynamics.stateRollout (fun _ ↦ A.dynamics) x₀ u t ∈ A.stateSet)
    (hu : ∀ t < T, u t ∈ A.inputSet)
    (δ : EuclideanSpace ℝ (Fin n_p)) {k : ℕ} (hk : k ≤ T) :
    Dynamics.stateRollout (fun _ ↦ A.dynamics) (x₀ + φ δ) u k =
        Dynamics.stateRollout (fun _ ↦ A.dynamics) x₀ u k + φ δ ∧
      A.posMap (Dynamics.stateRollout (fun _ ↦ A.dynamics) (x₀ + φ δ) u k) =
        A.posMap (Dynamics.stateRollout (fun _ ↦ A.dynamics) x₀ u k) + δ := by
  have hstate :
      Dynamics.stateRollout (fun _ ↦ A.dynamics) (x₀ + φ δ) u k =
        Dynamics.stateRollout (fun _ ↦ A.dynamics) x₀ u k + φ δ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_succ, ih hk_lt.le,
        hφ_dyn _ (hx k hk_lt) _ (hu k hk_lt) δ]
  refine ⟨hstate, ?_⟩
  rw [hstate, A.posMap_add_embedding hφ_pos]

/-- Infinite-horizon trajectory translation under a position-invariance embedding `φ`: translating
an admissible exact trajectory `x` pointwise by `φ δ` yields an exact trajectory under the same
input sequence `u` whose positions are translated by `δ`. -/
theorem DiscreteAgent.isExactTrajectory_add_embedding (A : DiscreteAgent n_p n_i m_i)
    {φ : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_i)}
    (hφ_pos : ∀ δ, A.posMap (φ δ) = δ)
    (hφ_dyn : ∀ x ∈ A.stateSet, ∀ u ∈ A.inputSet, ∀ δ,
      A.dynamics (x + φ δ) u = A.dynamics x u + φ δ)
    {x : ℕ → EuclideanSpace ℝ (Fin n_i)} {u : ℕ → EuclideanSpace ℝ (Fin m_i)}
    (hExact : A.IsExactTrajectory x u)
    (hx : ∀ t, x t ∈ A.stateSet) (hu : ∀ t, u t ∈ A.inputSet)
    (δ : EuclideanSpace ℝ (Fin n_p)) :
    A.IsExactTrajectory (fun t ↦ x t + φ δ) u ∧
      ∀ t, A.posMap (x t + φ δ) = A.posMap (x t) + δ :=
  ⟨fun t ↦ by dsimp only; rw [hφ_dyn (x t) (hx t) (u t) (hu t) δ, hExact t],
   fun t ↦ A.posMap_add_embedding hφ_pos (x t) δ⟩

end AgentDefs

/-- Time-varying finite-sensing neighborhood graph `𝒩_i(t) ⊆ ℐ \ {i}` over an agent index type
`I`, excluding self-sensing `i ∉ 𝒩_i(t)` at every discrete time `t`. -/
@[ext]
structure SensingGraph (I : Type*) where
  /-- Sensing neighborhood `𝒩_i(t)` of agent `i` at discrete time `t`. -/
  neighbors : ℕ → I → Set I
  /-- Irreflexivity `i ∉ 𝒩_i(t)`: no agent belongs to its own sensing neighborhood. -/
  not_mem_self : ∀ t i, i ∉ neighbors t i

/-- Any sensed neighbor `j ∈ G.neighbors t i` is distinct from `i`. -/
theorem SensingGraph.ne_of_mem {I : Type*} {G : SensingGraph I} {t : ℕ} {i j : I}
    (hj : j ∈ G.neighbors t i) :
    j ≠ i :=
  fun h ↦ G.not_mem_self t i (h ▸ hj)

/-- Every sensing neighborhood `G.neighbors t i` is contained in `{i}ᶜ`. -/
theorem SensingGraph.neighbors_subset_compl_singleton {I : Type*}
    (G : SensingGraph I) (t : ℕ) (i : I) :
    G.neighbors t i ⊆ {i}ᶜ :=
  fun _ hj hmem ↦ G.ne_of_mem hj hmem

/-- Deterministic state-dependent safe-set generator `Γ_i : ℝ^{n_i} → Set ℝ^{n_p}` assigning to
each state `x` a nonempty, compact, convex safe set `Γ_i(x) ⊆ ℝ^{n_p}` in position space. -/
@[ext]
structure SafeSetGenerator (n_p n_i : ℕ) where
  /-- State-induced safe-set map `x ↦ Γ_i(x) ⊆ ℝ^{n_p}`. -/
  gen : EuclideanSpace ℝ (Fin n_i) → Set (EuclideanSpace ℝ (Fin n_p))
  /-- Nonemptiness of every generated safe set `Γ_i(x)`. -/
  nonempty_gen : ∀ x, (gen x).Nonempty
  /-- Compactness of every generated safe set `Γ_i(x)`. -/
  isCompact_gen : ∀ x, IsCompact (gen x)
  /-- Convexity of every generated safe set `Γ_i(x)`. -/
  convex_gen : ∀ x, Convex ℝ (gen x)

section SafeSetGeneratorLemmas

variable {n_p n_i : ℕ}

/-- Every safe set `Γ.gen x` produced by a `SafeSetGenerator` is closed. -/
theorem SafeSetGenerator.isClosed_gen (Γ : SafeSetGenerator n_p n_i)
    (x : EuclideanSpace ℝ (Fin n_i)) :
    IsClosed (Γ.gen x) :=
  (Γ.isCompact_gen x).isClosed

/-- Spatial radius bound `Rmax` on a `SafeSetGenerator`: for every state `x`, the generated safe
set `Γ.gen x` is contained in the closed ball `𝔹(posMap x, Rmax)` around the agent's position. -/
def SafeSetGenerator.HasRadiusBound {n_p n_i : ℕ}
    (Γ : SafeSetGenerator n_p n_i)
    (posMap : EuclideanSpace ℝ (Fin n_i) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p))
    (Rmax : ℝ) : Prop :=
  ∀ x, Γ.gen x ⊆ Metric.closedBall (posMap x) Rmax

/-- Definitional identity for `SafeSetGenerator.HasRadiusBound`. -/
theorem SafeSetGenerator.hasRadiusBound_def
    (Γ : SafeSetGenerator n_p n_i)
    (posMap : EuclideanSpace ℝ (Fin n_i) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p))
    (Rmax : ℝ) :
    Γ.HasRadiusBound posMap Rmax = ∀ x, Γ.gen x ⊆ Metric.closedBall (posMap x) Rmax := by rfl

@[simp, grind =]
lemma SafeSetGenerator.hasRadiusBound_iff
    (Γ : SafeSetGenerator n_p n_i)
    (posMap : EuclideanSpace ℝ (Fin n_i) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p))
    (Rmax : ℝ) :
    Γ.HasRadiusBound posMap Rmax ↔ ∀ x, Γ.gen x ⊆ Metric.closedBall (posMap x) Rmax := by rfl

/-- Monotonicity of `SafeSetGenerator.HasRadiusBound` in the bounding radius `R₁ ≤ R₂`. -/
theorem SafeSetGenerator.HasRadiusBound.mono
    {Γ : SafeSetGenerator n_p n_i}
    {posMap : EuclideanSpace ℝ (Fin n_i) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p)}
    {R₁ R₂ : ℝ} (h : Γ.HasRadiusBound posMap R₁) (hR : R₁ ≤ R₂) :
    Γ.HasRadiusBound posMap R₂ :=
  fun x ↦ (h x).trans (Metric.closedBall_subset_closedBall hR)

/-- Under a uniform spatial radius bound `Rmax` on two safe-set generators, any overlap between
`Γ₁.gen x₁` and `Γ₂.gen x₂` forces the inter-agent distance `dist (C₁ x₁) (C₂ x₂)` to be at most
`2 * Rmax`. -/
theorem SafeSetGenerator.dist_le_two_mul_of_inter_nonempty {n_i₁ n_i₂ : ℕ}
    {Γ₁ : SafeSetGenerator n_p n_i₁} {Γ₂ : SafeSetGenerator n_p n_i₂}
    {posMap₁ : EuclideanSpace ℝ (Fin n_i₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p)}
    {posMap₂ : EuclideanSpace ℝ (Fin n_i₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p)}
    {Rmax : ℝ} (h₁ : Γ₁.HasRadiusBound posMap₁ Rmax) (h₂ : Γ₂.HasRadiusBound posMap₂ Rmax)
    {x₁ : EuclideanSpace ℝ (Fin n_i₁)} {x₂ : EuclideanSpace ℝ (Fin n_i₂)}
    (hOv : (Γ₁.gen x₁ ∩ Γ₂.gen x₂).Nonempty) :
    dist (posMap₁ x₁) (posMap₂ x₂) ≤ 2 * Rmax := by
  rcases hOv with ⟨p, hp₁, hp₂⟩
  have hb₁ : dist p (posMap₁ x₁) ≤ Rmax := Metric.mem_closedBall.mp (h₁ x₁ hp₁)
  have hb₂ : dist p (posMap₂ x₂) ≤ Rmax := Metric.mem_closedBall.mp (h₂ x₂ hp₂)
  calc
    dist (posMap₁ x₁) (posMap₂ x₂) ≤ dist (posMap₁ x₁) p + dist p (posMap₂ x₂) :=
      dist_triangle (posMap₁ x₁) p (posMap₂ x₂)
    _ = dist p (posMap₁ x₁) + dist p (posMap₂ x₂) := by rw [dist_comm (posMap₁ x₁) p]
    _ ≤ Rmax + Rmax := add_le_add hb₁ hb₂
    _ = 2 * Rmax := (two_mul Rmax).symm

/-- Canonical closed-ball safe-set generator `x ↦ 𝔹(posMap x, rad x)` built from a linear position
map `posMap` and any nonnegative state-dependent radius function `rad : ℝ^{n_i} → ℝ`. -/
noncomputable def closedBallSafeSetGenerator {n_p n_i : ℕ}
    (posMap : EuclideanSpace ℝ (Fin n_i) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p))
    (rad : EuclideanSpace ℝ (Fin n_i) → ℝ)
    (hrad : ∀ x, 0 ≤ rad x) : SafeSetGenerator n_p n_i where
  gen x := Metric.closedBall (posMap x) (rad x)
  nonempty_gen x := Metric.nonempty_closedBall.mpr (hrad x)
  isCompact_gen x := isCompact_closedBall (posMap x) (rad x)
  convex_gen x := convex_closedBall (posMap x) (rad x)

@[simp, grind =]
lemma closedBallSafeSetGenerator_gen
    (posMap : EuclideanSpace ℝ (Fin n_i) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p))
    (rad : EuclideanSpace ℝ (Fin n_i) → ℝ) (hrad : ∀ x, 0 ≤ rad x)
    (x : EuclideanSpace ℝ (Fin n_i)) :
    (closedBallSafeSetGenerator posMap rad hrad).gen x =
      Metric.closedBall (posMap x) (rad x) := by rfl

/-- If `rad x ≤ Rmax` for all states `x`, then `closedBallSafeSetGenerator posMap rad hrad`
satisfies `SafeSetGenerator.HasRadiusBound posMap Rmax`. -/
theorem hasRadiusBound_closedBallSafeSetGenerator
    (posMap : EuclideanSpace ℝ (Fin n_i) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_p))
    (rad : EuclideanSpace ℝ (Fin n_i) → ℝ) (hrad : ∀ x, 0 ≤ rad x)
    {Rmax : ℝ} (hR : ∀ x, rad x ≤ Rmax) :
    (closedBallSafeSetGenerator posMap rad hrad).HasRadiusBound posMap Rmax :=
  fun x ↦ Metric.closedBall_subset_closedBall (hR x)

end SafeSetGeneratorLemmas

/-! ### Local finite-horizon contingency MPC problem -/

/-- Nominal stage/terminal costs, contingency stage/offset costs, and offset preference weight `γ`
defining an agent's local finite-horizon contingency MPC objective and Lyapunov cost. -/
@[ext]
structure AgentCosts (n_i m_i : ℕ) where
  /-- Nominal stage cost `ℓ_i^{\mathrm{n}}(x_i, u_i)`. -/
  nomStageCost : EuclideanSpace ℝ (Fin n_i) → EuclideanSpace ℝ (Fin m_i) → ℝ
  /-- Nominal terminal cost `V_i^{\mathrm{n}}(x_N, x_i^{\mathrm{ref}})`. -/
  nomTermCost : EuclideanSpace ℝ (Fin n_i) → EuclideanSpace ℝ (Fin n_i) → ℝ
  /-- Contingency stage cost `ℓ_i^{\mathrm{c}}(Δx_i, Δu_i)` relative to the terminal equilibrium. -/
  contStageCost : EuclideanSpace ℝ (Fin n_i) → EuclideanSpace ℝ (Fin m_i) → ℝ
  /-- Contingency terminal-equilibrium offset cost
  `V_i^{\mathrm{c}}(x̄_i^{\mathrm{c}}, x_i^{\mathrm{ref}})`. -/
  contOffsetCost : EuclideanSpace ℝ (Fin n_i) → EuclideanSpace ℝ (Fin n_i) → ℝ
  /-- Weighting parameter `γ` multiplying `contOffsetCost` in the local MPC objective. -/
  offsetWeight : ℝ

/-- Zero-at-origin condition `ℓ_i^{\mathrm{c}}(0, 0) = 0` on the contingency stage cost, ensuring
zero appended stage cost at the terminal contingency equilibrium. -/
def AgentCosts.HasZeroOriginStageCost {n_i m_i : ℕ} (C : AgentCosts n_i m_i) : Prop :=
  C.contStageCost 0 0 = 0

/-- Definitional identity for `AgentCosts.HasZeroOriginStageCost`. -/
theorem AgentCosts.hasZeroOriginStageCost_def {n_i m_i : ℕ} (C : AgentCosts n_i m_i) :
    C.HasZeroOriginStageCost = (C.contStageCost 0 0 = 0) := by rfl

@[simp, grind =]
lemma AgentCosts.hasZeroOriginStageCost_iff {n_i m_i : ℕ} (C : AgentCosts n_i m_i) :
    C.HasZeroOriginStageCost ↔ C.contStageCost 0 0 = 0 := by rfl

/-- Global nonnegativity of the contingency stage cost `ℓ_i^{\mathrm{c}}` and terminal offset cost
`V_i^{\mathrm{c}}`. -/
def AgentCosts.HasNonnegContingencyCosts {n_i m_i : ℕ} (C : AgentCosts n_i m_i) : Prop :=
  (∀ dx du, 0 ≤ C.contStageCost dx du) ∧ ∀ xBar xRef, 0 ≤ C.contOffsetCost xBar xRef

/-- Definitional identity for `AgentCosts.HasNonnegContingencyCosts`. -/
theorem AgentCosts.hasNonnegContingencyCosts_def {n_i m_i : ℕ} (C : AgentCosts n_i m_i) :
    C.HasNonnegContingencyCosts =
      ((∀ dx du, 0 ≤ C.contStageCost dx du) ∧ ∀ xBar xRef, 0 ≤ C.contOffsetCost xBar xRef) := by rfl

@[simp, grind =]
lemma AgentCosts.hasNonnegContingencyCosts_iff {n_i m_i : ℕ} (C : AgentCosts n_i m_i) :
    C.HasNonnegContingencyCosts ↔
      (∀ dx du, 0 ≤ C.contStageCost dx du) ∧ ∀ xBar xRef, 0 ≤ C.contOffsetCost xBar xRef := by
  rfl

/-- Contingency prediction plan over horizon `Nc`, consisting of predicted contingency states
`contState`, contingency inputs `contInput`, and terminal contingency equilibrium
`(termState, termInput)`. -/
@[ext]
structure ContingencyPlan (n_i m_i Nc : ℕ) where
  /-- Predicted contingency state trajectory `{x^{\mathrm{c}}_{i,(k|t)}}_{k=0}^{Nc}`. -/
  contState : Fin (Nc + 1) → EuclideanSpace ℝ (Fin n_i)
  /-- Predicted contingency input sequence `{u^{\mathrm{c}}_{i,(k|t)}}_{k=0}^{Nc-1}`. -/
  contInput : Fin Nc → EuclideanSpace ℝ (Fin m_i)
  /-- Decision variable `x̄_i^{\mathrm{c}}` for the terminal contingency equilibrium state. -/
  termState : EuclideanSpace ℝ (Fin n_i)
  /-- Decision variable `ū_i^{\mathrm{c}}` for the terminal contingency equilibrium input. -/
  termInput : EuclideanSpace ℝ (Fin m_i)

/-- Joint nominal-and-contingency finite-horizon MPC decision plan with nominal horizon `Nn` and
contingency horizon `Nc`. -/
@[ext]
structure ContingencyMPCPlan (n_i m_i Nn Nc : ℕ) where
  /-- Predicted nominal state trajectory `{x^{\mathrm{n}}_{i,(k|t)}}_{k=0}^{Nn}`. -/
  nomState : Fin (Nn + 1) → EuclideanSpace ℝ (Fin n_i)
  /-- Predicted nominal input sequence `{u^{\mathrm{n}}_{i,(k|t)}}_{k=0}^{Nn-1}`. -/
  nomInput : Fin Nn → EuclideanSpace ℝ (Fin m_i)
  /-- Predicted contingency state trajectory `{x^{\mathrm{c}}_{i,(k|t)}}_{k=0}^{Nc}`. -/
  contState : Fin (Nc + 1) → EuclideanSpace ℝ (Fin n_i)
  /-- Predicted contingency input sequence `{u^{\mathrm{c}}_{i,(k|t)}}_{k=0}^{Nc-1}`. -/
  contInput : Fin Nc → EuclideanSpace ℝ (Fin m_i)
  /-- Decision variable `x̄_i^{\mathrm{c}}` for the terminal contingency equilibrium state. -/
  termState : EuclideanSpace ℝ (Fin n_i)
  /-- Decision variable `ū_i^{\mathrm{c}}` for the terminal contingency equilibrium input. -/
  termInput : EuclideanSpace ℝ (Fin m_i)

/-- Projection forgetting the nominal branch of a `ContingencyMPCPlan` and retaining its
`ContingencyPlan` components. -/
def ContingencyMPCPlan.toContingencyPlan {n_i m_i Nn Nc : ℕ}
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) : ContingencyPlan n_i m_i Nc where
  contState := plan.contState
  contInput := plan.contInput
  termState := plan.termState
  termInput := plan.termInput

/-- Definitional identity for `ContingencyMPCPlan.toContingencyPlan`. -/
theorem ContingencyMPCPlan.toContingencyPlan_def {n_i m_i Nn Nc : ℕ}
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) :
    plan.toContingencyPlan =
      ⟨plan.contState, plan.contInput, plan.termState, plan.termInput⟩ := by rfl

@[simp, grind =]
lemma ContingencyMPCPlan.toContingencyPlan_contState {n_i m_i Nn Nc : ℕ}
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) :
    plan.toContingencyPlan.contState = plan.contState := by rfl

@[simp, grind =]
lemma ContingencyMPCPlan.toContingencyPlan_contInput {n_i m_i Nn Nc : ℕ}
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) :
    plan.toContingencyPlan.contInput = plan.contInput := by rfl

@[simp, grind =]
lemma ContingencyMPCPlan.toContingencyPlan_termState {n_i m_i Nn Nc : ℕ}
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) :
    plan.toContingencyPlan.termState = plan.termState := by rfl

@[simp, grind =]
lemma ContingencyMPCPlan.toContingencyPlan_termInput {n_i m_i Nn Nc : ℕ}
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) :
    plan.toContingencyPlan.termInput = plan.termInput := by rfl

section MPCProblem

variable {n_p n_i m_i Nn Nc : ℕ}

/-- Local finite-horizon MPC objective `J_i(t)` summing the nominal stage costs over `Fin Nn`,
nominal terminal cost at `Fin.last Nn`, and `γ`-weighted contingency terminal offset cost. -/
def localObjective {n_p n_i m_i Nn Nc : ℕ}
    (A : DiscreteAgent n_p n_i m_i) (C : AgentCosts n_i m_i)
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) : ℝ :=
  (∑ k : Fin Nn, C.nomStageCost (plan.nomState k.castSucc) (plan.nomInput k)) +
    C.nomTermCost (plan.nomState (Fin.last Nn)) A.refState +
    C.offsetWeight * C.contOffsetCost plan.termState A.refState

/-- Function-level definitional identity for `localObjective`. -/
theorem localObjective_def (A : DiscreteAgent n_p n_i m_i) (C : AgentCosts n_i m_i) :
    localObjective (Nn := Nn) (Nc := Nc) A C = fun plan ↦
      (∑ k : Fin Nn, C.nomStageCost (plan.nomState k.castSucc) (plan.nomInput k)) +
        C.nomTermCost (plan.nomState (Fin.last Nn)) A.refState +
        C.offsetWeight * C.contOffsetCost plan.termState A.refState := by rfl

@[simp, grind =]
lemma localObjective_apply (A : DiscreteAgent n_p n_i m_i) (C : AgentCosts n_i m_i)
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) :
    localObjective A C plan =
      (∑ k : Fin Nn, C.nomStageCost (plan.nomState k.castSucc) (plan.nomInput k)) +
        C.nomTermCost (plan.nomState (Fin.last Nn)) A.refState +
        C.offsetWeight * C.contOffsetCost plan.termState A.refState := by rfl

/-- Contingency Lyapunov cost `J_i^{\mathrm{c}}(t)` summing stage deviations from the terminal
contingency equilibrium `(termState, termInput)` over `Fin Nc` plus the terminal offset cost
relative to `A.refState`. -/
def contingencyCost {n_p n_i m_i Nc : ℕ}
    (A : DiscreteAgent n_p n_i m_i) (C : AgentCosts n_i m_i)
    (cplan : ContingencyPlan n_i m_i Nc) : ℝ :=
  (∑ k : Fin Nc,
      C.contStageCost (cplan.contState k.castSucc - cplan.termState)
        (cplan.contInput k - cplan.termInput)) +
    C.contOffsetCost cplan.termState A.refState

/-- Function-level definitional identity for `contingencyCost`. -/
theorem contingencyCost_def (A : DiscreteAgent n_p n_i m_i) (C : AgentCosts n_i m_i) :
    contingencyCost (Nc := Nc) A C = fun cplan ↦
      (∑ k : Fin Nc,
          C.contStageCost (cplan.contState k.castSucc - cplan.termState)
            (cplan.contInput k - cplan.termInput)) +
        C.contOffsetCost cplan.termState A.refState := by rfl

@[simp, grind =]
lemma contingencyCost_apply (A : DiscreteAgent n_p n_i m_i) (C : AgentCosts n_i m_i)
    (cplan : ContingencyPlan n_i m_i Nc) :
    contingencyCost A C cplan =
      (∑ k : Fin Nc,
          C.contStageCost (cplan.contState k.castSucc - cplan.termState)
            (cplan.contInput k - cplan.termInput)) +
        C.contOffsetCost cplan.termState A.refState := by rfl

/-- Under `AgentCosts.HasNonnegContingencyCosts`, the contingency cost `contingencyCost A C cplan`
is nonnegative for every contingency plan `cplan`. -/
theorem contingencyCost_nonneg (A : DiscreteAgent n_p n_i m_i) {C : AgentCosts n_i m_i}
    (hC : C.HasNonnegContingencyCosts) (cplan : ContingencyPlan n_i m_i Nc) :
    0 ≤ contingencyCost A C cplan :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ hC.1 _ _) (hC.2 _ _)

/-- Recursive Lyapunov cost bound update
`Ĵ_i^{\mathrm{c}}(t^+) = J_i^{\mathrm{c}}(t) -`
`ℓ_i^{\mathrm{c}}(x_i(t) - x̄_i^{\mathrm{c}}, u_i(t) - ū_i^{\mathrm{c}})`
after applying `(xCur, uCur)`. -/
def nextLyapunovBound {n_p n_i m_i Nc : ℕ}
    (A : DiscreteAgent n_p n_i m_i) (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i)) (uCur : EuclideanSpace ℝ (Fin m_i))
    (cplan : ContingencyPlan n_i m_i Nc) : ℝ :=
  contingencyCost A C cplan -
    C.contStageCost (xCur - cplan.termState) (uCur - cplan.termInput)

/-- Definitional identity for `nextLyapunovBound` in terms of `contingencyCost`. -/
theorem nextLyapunovBound_def (A : DiscreteAgent n_p n_i m_i) (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i)) (uCur : EuclideanSpace ℝ (Fin m_i))
    (cplan : ContingencyPlan n_i m_i Nc) :
    nextLyapunovBound A C xCur uCur cplan =
      contingencyCost A C cplan -
        C.contStageCost (xCur - cplan.termState) (uCur - cplan.termInput) := by rfl

/-- When the contingency stage cost is nonnegative, `nextLyapunovBound` does not exceed
`contingencyCost`. -/
theorem nextLyapunovBound_le_contingencyCost (A : DiscreteAgent n_p n_i m_i)
    {C : AgentCosts n_i m_i} (hC : C.HasNonnegContingencyCosts)
    (xCur : EuclideanSpace ℝ (Fin n_i)) (uCur : EuclideanSpace ℝ (Fin m_i))
    (cplan : ContingencyPlan n_i m_i Nc) :
    nextLyapunovBound A C xCur uCur cplan ≤ contingencyCost A C cplan :=
  sub_le_self _ (hC.1 _ _)

/-- Feasibility of a contingency candidate `cplan` from measured state `xCur` with active safe set
`safeSet` and Lyapunov cost bound `jHat`, collecting initial state matching, contingency dynamics,
state/input constraints, body containment in `safeSet`, terminal equilibrium matching and safe
admissibility, stagewise tail containment in `Γ.gen`, and the Lyapunov bound
`contingencyCost A C cplan ≤ jHat`. -/
def IsFeasibleContingencyPlan {n_p n_i m_i Nc : ℕ}
    (A : DiscreteAgent n_p n_i m_i)
    (Γ : SafeSetGenerator n_p n_i)
    (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i))
    (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (jHat : ℝ)
    (cplan : ContingencyPlan n_i m_i Nc) : Prop :=
  cplan.contState 0 = xCur ∧
    (∀ k : Fin Nc,
      cplan.contState k.succ = A.dynamics (cplan.contState k.castSucc) (cplan.contInput k)) ∧
    (∀ k : Fin Nc,
      cplan.contState k.succ ∈ A.stateSet ∧ cplan.contInput k ∈ A.inputSet) ∧
    (∀ k : Fin (Nc + 1),
      Metric.closedBall (A.posMap (cplan.contState k)) A.bodyRadius ⊆ safeSet) ∧
    cplan.contState (Fin.last Nc) = cplan.termState ∧
    A.IsAdmissibleSafeEquilibrium safeSet cplan.termState cplan.termInput ∧
    (∀ k ℓ : Fin (Nc + 1), k ≤ ℓ →
      Metric.closedBall (A.posMap (cplan.contState ℓ)) A.bodyRadius ⊆
        Γ.gen (cplan.contState k)) ∧
    contingencyCost A C cplan ≤ jHat

/-- Definitional identity for `IsFeasibleContingencyPlan`. -/
theorem isFeasibleContingencyPlan_def
    (A : DiscreteAgent n_p n_i m_i) (Γ : SafeSetGenerator n_p n_i) (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i)) (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (jHat : ℝ) (cplan : ContingencyPlan n_i m_i Nc) :
    IsFeasibleContingencyPlan A Γ C xCur safeSet jHat cplan =
      (cplan.contState 0 = xCur ∧
        (∀ k : Fin Nc,
          cplan.contState k.succ = A.dynamics (cplan.contState k.castSucc) (cplan.contInput k)) ∧
        (∀ k : Fin Nc,
          cplan.contState k.succ ∈ A.stateSet ∧ cplan.contInput k ∈ A.inputSet) ∧
        (∀ k : Fin (Nc + 1),
          Metric.closedBall (A.posMap (cplan.contState k)) A.bodyRadius ⊆ safeSet) ∧
        cplan.contState (Fin.last Nc) = cplan.termState ∧
        A.IsAdmissibleSafeEquilibrium safeSet cplan.termState cplan.termInput ∧
        (∀ k ℓ : Fin (Nc + 1), k ≤ ℓ →
          Metric.closedBall (A.posMap (cplan.contState ℓ)) A.bodyRadius ⊆
            Γ.gen (cplan.contState k)) ∧
        contingencyCost A C cplan ≤ jHat) := by rfl

/-- Initial body-ball containment in `safeSet` extracted from stage `k = 0` of a feasible
contingency plan. -/
theorem bodyBall_subset_of_isFeasibleContingencyPlan
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur : EuclideanSpace ℝ (Fin n_i)} {safeSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHat : ℝ} {cplan : ContingencyPlan n_i m_i Nc}
    (h : IsFeasibleContingencyPlan A Γ C xCur safeSet jHat cplan) :
    Metric.closedBall (A.posMap xCur) A.bodyRadius ⊆ safeSet := by
  have h0 := h.2.2.2.1 0
  rwa [h.1] at h0

/-- Initial body-ball containment in the generated safe set `Γ.gen xCur` extracted from `k = ℓ = 0`
of a feasible contingency plan. -/
theorem bodyBall_subset_gen_of_isFeasibleContingencyPlan
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur : EuclideanSpace ℝ (Fin n_i)} {safeSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHat : ℝ} {cplan : ContingencyPlan n_i m_i Nc}
    (h : IsFeasibleContingencyPlan A Γ C xCur safeSet jHat cplan) :
    Metric.closedBall (A.posMap xCur) A.bodyRadius ⊆ Γ.gen xCur := by
  have h0 := h.2.2.2.2.2.2.1 0 0 le_rfl
  rwa [h.1] at h0

/-- Monotonicity of `IsFeasibleContingencyPlan` under enlarging `safeSet` (`S₁ ⊆ S₂`) and relaxing
the Lyapunov cost bound (`jHat₁ ≤ jHat₂`). -/
theorem IsFeasibleContingencyPlan.mono
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur : EuclideanSpace ℝ (Fin n_i)} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHat₁ jHat₂ : ℝ} {cplan : ContingencyPlan n_i m_i Nc}
    (h : IsFeasibleContingencyPlan A Γ C xCur S₁ jHat₁ cplan)
    (hS : S₁ ⊆ S₂) (hj : jHat₁ ≤ jHat₂) :
    IsFeasibleContingencyPlan A Γ C xCur S₂ jHat₂ cplan :=
  ⟨h.1, h.2.1, h.2.2.1, fun k ↦ (h.2.2.2.1 k).trans hS, h.2.2.2.2.1,
   h.2.2.2.2.2.1.mono hS, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.trans hj⟩

/-- Full feasibility of a joint nominal-and-contingency plan `plan` for the local finite-horizon
contingency MPC problem from state `xCur` with active safe set `safeSet` and Lyapunov bound
`jHat`. -/
def IsFeasibleLocalMPC {n_p n_i m_i Nn Nc : ℕ}
    (A : DiscreteAgent n_p n_i m_i)
    (Γ : SafeSetGenerator n_p n_i)
    (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i))
    (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (jHat : ℝ)
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) : Prop :=
  plan.nomState 0 = xCur ∧
    (∀ (hNn : 0 < Nn) (hNc : 0 < Nc), plan.nomInput ⟨0, hNn⟩ = plan.contInput ⟨0, hNc⟩) ∧
    (∀ k : Fin Nn,
      plan.nomState k.succ = A.dynamics (plan.nomState k.castSucc) (plan.nomInput k)) ∧
    (∀ k : Fin Nn,
      plan.nomState k.succ ∈ A.stateSet ∧ plan.nomInput k ∈ A.inputSet) ∧
    IsFeasibleContingencyPlan A Γ C xCur safeSet jHat plan.toContingencyPlan

/-- Definitional identity for `IsFeasibleLocalMPC`. -/
theorem isFeasibleLocalMPC_def
    (A : DiscreteAgent n_p n_i m_i) (Γ : SafeSetGenerator n_p n_i) (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i)) (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (jHat : ℝ) (plan : ContingencyMPCPlan n_i m_i Nn Nc) :
    IsFeasibleLocalMPC A Γ C xCur safeSet jHat plan =
      (plan.nomState 0 = xCur ∧
        (∀ (hNn : 0 < Nn) (hNc : 0 < Nc), plan.nomInput ⟨0, hNn⟩ = plan.contInput ⟨0, hNc⟩) ∧
        (∀ k : Fin Nn,
          plan.nomState k.succ = A.dynamics (plan.nomState k.castSucc) (plan.nomInput k)) ∧
        (∀ k : Fin Nn,
          plan.nomState k.succ ∈ A.stateSet ∧ plan.nomInput k ∈ A.inputSet) ∧
        IsFeasibleContingencyPlan A Γ C xCur safeSet jHat plan.toContingencyPlan) := by rfl

/-- Feasibility of the local MPC problem at `xCur` certifies that the agent's current physical body
ball `𝔹(C_i xCur, r_i)` is contained in `safeSet`. -/
theorem bodyBall_subset_of_isFeasibleLocalMPC
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur : EuclideanSpace ℝ (Fin n_i)} {safeSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHat : ℝ} {plan : ContingencyMPCPlan n_i m_i Nn Nc}
    (h : IsFeasibleLocalMPC A Γ C xCur safeSet jHat plan) :
    Metric.closedBall (A.posMap xCur) A.bodyRadius ⊆ safeSet :=
  bodyBall_subset_of_isFeasibleContingencyPlan h.2.2.2.2

/-- Monotonicity of `IsFeasibleLocalMPC` under enlarging `safeSet` (`S₁ ⊆ S₂`) and relaxing the
Lyapunov cost bound (`jHat₁ ≤ jHat₂`). -/
theorem IsFeasibleLocalMPC.mono
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur : EuclideanSpace ℝ (Fin n_i)} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHat₁ jHat₂ : ℝ} {plan : ContingencyMPCPlan n_i m_i Nn Nc}
    (h : IsFeasibleLocalMPC A Γ C xCur S₁ jHat₁ plan)
    (hS : S₁ ⊆ S₂) (hj : jHat₁ ≤ jHat₂) :
    IsFeasibleLocalMPC A Γ C xCur S₂ jHat₂ plan :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.mono hS hj⟩

/-- Applying the shared first nominal input `plan.nomInput ⟨0, hNn⟩` from `xCur` reaches the first
predicted contingency state `plan.contState ⟨1, Nat.succ_lt_succ hNc⟩`. -/
theorem dynamics_first_input_eq_contState_one
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur : EuclideanSpace ℝ (Fin n_i)} {safeSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHat : ℝ} {plan : ContingencyMPCPlan n_i m_i Nn Nc}
    (h : IsFeasibleLocalMPC A Γ C xCur safeSet jHat plan)
    (hNn : 0 < Nn) (hNc : 0 < Nc) :
    A.dynamics xCur (plan.nomInput ⟨0, hNn⟩) =
      plan.contState ⟨1, Nat.succ_lt_succ hNc⟩ := by
  have hshared := h.2.1 hNn hNc
  have hdyn := h.2.2.2.2.2.1 ⟨0, hNc⟩
  have hinit : plan.contState (⟨0, hNc⟩ : Fin Nc).castSucc = xCur := h.2.2.2.2.1
  rw [hshared, ← hinit]
  exact hdyn.symm

/-- Optimality of `plan` for the local finite-horizon contingency MPC problem: `plan` is feasible
and minimizes `localObjective A C` over all feasible plans. -/
def IsOptimalLocalMPC {n_p n_i m_i Nn Nc : ℕ}
    (A : DiscreteAgent n_p n_i m_i)
    (Γ : SafeSetGenerator n_p n_i)
    (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i))
    (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (jHat : ℝ)
    (plan : ContingencyMPCPlan n_i m_i Nn Nc) : Prop :=
  IsFeasibleLocalMPC A Γ C xCur safeSet jHat plan ∧
    IsMinOn (localObjective A C) {z | IsFeasibleLocalMPC A Γ C xCur safeSet jHat z} plan

/-- Definitional identity for `IsOptimalLocalMPC`. -/
theorem isOptimalLocalMPC_def
    (A : DiscreteAgent n_p n_i m_i) (Γ : SafeSetGenerator n_p n_i) (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i)) (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (jHat : ℝ) (plan : ContingencyMPCPlan n_i m_i Nn Nc) :
    IsOptimalLocalMPC A Γ C xCur safeSet jHat plan =
      (IsFeasibleLocalMPC A Γ C xCur safeSet jHat plan ∧
        IsMinOn (localObjective A C)
          {z | IsFeasibleLocalMPC A Γ C xCur safeSet jHat z} plan) := by rfl

@[simp, grind =]
lemma isOptimalLocalMPC_iff
    (A : DiscreteAgent n_p n_i m_i) (Γ : SafeSetGenerator n_p n_i) (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i)) (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (jHat : ℝ) (plan : ContingencyMPCPlan n_i m_i Nn Nc) :
    IsOptimalLocalMPC A Γ C xCur safeSet jHat plan ↔
      IsFeasibleLocalMPC A Γ C xCur safeSet jHat plan ∧
        IsMinOn (localObjective A C)
          {z | IsFeasibleLocalMPC A Γ C xCur safeSet jHat z} plan := by rfl

/-- Every optimal local MPC plan achieves `localObjective A C plan ≤ localObjective A C other`
against any feasible candidate `other`. -/
theorem IsOptimalLocalMPC.localObjective_le
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur : EuclideanSpace ℝ (Fin n_i)} {safeSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHat : ℝ} {plan other : ContingencyMPCPlan n_i m_i Nn Nc}
    (hOpt : IsOptimalLocalMPC A Γ C xCur safeSet jHat plan)
    (hFeas : IsFeasibleLocalMPC A Γ C xCur safeSet jHat other) :
    localObjective A C plan ≤ localObjective A C other :=
  hOpt.2 hFeas

/-! ### Nominal completion of a feasible contingency plan -/

/-- Nominal completion of a contingency plan `cplan` to any nominal horizon `Nn : ℕ`: the nominal
trajectory tracks `(cplan.contState, cplan.contInput)` while within the contingency horizon `Nc`
and holds the terminal equilibrium `(cplan.termState, cplan.termInput)` thereafter. -/
def nominalCompletion {n_i m_i : ℕ} (Nn : ℕ) {Nc : ℕ}
    (cplan : ContingencyPlan n_i m_i Nc) : ContingencyMPCPlan n_i m_i Nn Nc where
  nomState k :=
    if hk : k.1 ≤ Nc then cplan.contState ⟨k.1, Nat.lt_succ_of_le hk⟩ else cplan.termState
  nomInput k :=
    if hk : k.1 < Nc then cplan.contInput ⟨k.1, hk⟩ else cplan.termInput
  contState := cplan.contState
  contInput := cplan.contInput
  termState := cplan.termState
  termInput := cplan.termInput

@[simp, grind =]
lemma nominalCompletion_toContingencyPlan (Nn : ℕ) (cplan : ContingencyPlan n_i m_i Nc) :
    (nominalCompletion Nn cplan).toContingencyPlan = cplan := by rfl

@[simp, grind =]
lemma nominalCompletion_nomState (Nn : ℕ) (cplan : ContingencyPlan n_i m_i Nc)
    (k : Fin (Nn + 1)) :
    (nominalCompletion Nn cplan).nomState k =
      if hk : k.1 ≤ Nc then cplan.contState ⟨k.1, Nat.lt_succ_of_le hk⟩
      else cplan.termState := by rfl

@[simp, grind =]
lemma nominalCompletion_nomInput (Nn : ℕ) (cplan : ContingencyPlan n_i m_i Nc)
    (k : Fin Nn) :
    (nominalCompletion Nn cplan).nomInput k =
      if hk : k.1 < Nc then cplan.contInput ⟨k.1, hk⟩ else cplan.termInput := by rfl

/-- For every nominal horizon `Nn` and contingency horizon `Nc` (with no ordering assumption
between `Nn` and `Nc`), `nominalCompletion Nn cplan` extends any feasible contingency plan `cplan`
to a feasible joint plan for the local MPC problem. -/
theorem isFeasibleLocalMPC_nominalCompletion
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur : EuclideanSpace ℝ (Fin n_i)} {safeSet : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHat : ℝ} {cplan : ContingencyPlan n_i m_i Nc} (Nn : ℕ)
    (h : IsFeasibleContingencyPlan A Γ C xCur safeSet jHat cplan) :
    IsFeasibleLocalMPC A Γ C xCur safeSet jHat (nominalCompletion Nn cplan) := by
  refine ⟨?_, ?_, ?_, ?_, h⟩
  · simp only [nominalCompletion_nomState, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact h.1
  · intro hNn hNc
    simp [nominalCompletion, hNc]
  · intro k
    by_cases hk : k.1 < Nc
    · have hk_succ : k.1 + 1 ≤ Nc := hk
      have hk_cast : k.1 ≤ Nc := hk.le
      simp only [nominalCompletion_nomState, nominalCompletion_nomInput, Fin.val_succ,
        Fin.val_castSucc, hk, hk_succ, hk_cast, ↓reduceDIte]
      exact h.2.1 ⟨k.1, hk⟩
    · have hk_ge : Nc ≤ k.1 := Nat.le_of_not_lt hk
      have hk_succ : ¬ k.1 + 1 ≤ Nc := by omega
      have hcast_eq : (nominalCompletion Nn cplan).nomState k.castSucc = cplan.termState := by
        simp only [nominalCompletion_nomState, Fin.val_castSucc]
        split_ifs with hle
        · have heq : k.1 = Nc := Nat.le_antisymm hle hk_ge
          have hfin : (⟨k.1, Nat.lt_succ_of_le hle⟩ : Fin (Nc + 1)) = Fin.last Nc := by
            ext
            exact heq
          rw [hfin, h.2.2.2.2.1]
        · rfl
      rw [hcast_eq]
      simp only [nominalCompletion_nomState, nominalCompletion_nomInput, Fin.val_succ,
        hk_succ, hk, ↓reduceDIte]
      exact h.2.2.2.2.2.1.2.2.1.symm
  · intro k
    by_cases hk : k.1 < Nc
    · have hk_succ : k.1 + 1 ≤ Nc := hk
      simp only [nominalCompletion_nomState, nominalCompletion_nomInput, Fin.val_succ, hk,
        hk_succ, ↓reduceDIte]
      exact h.2.2.1 ⟨k.1, hk⟩
    · have hk_succ : ¬ k.1 + 1 ≤ Nc := by omega
      simp only [nominalCompletion_nomState, nominalCompletion_nomInput, Fin.val_succ,
        hk_succ, hk, ↓reduceDIte]
      exact ⟨h.2.2.2.2.2.1.1, h.2.2.2.2.2.1.2.1⟩

/-- Existence of a feasible joint local MPC plan over horizons `(Nn, Nc)` is equivalent to
existence of a feasible contingency plan over horizon `Nc`. -/
theorem exists_feasibleLocalMPC_iff_exists_feasibleContingencyPlan
    (A : DiscreteAgent n_p n_i m_i) (Γ : SafeSetGenerator n_p n_i) (C : AgentCosts n_i m_i)
    (xCur : EuclideanSpace ℝ (Fin n_i)) (safeSet : Set (EuclideanSpace ℝ (Fin n_p)))
    (jHat : ℝ) (Nn : ℕ) :
    (∃ plan : ContingencyMPCPlan n_i m_i Nn Nc,
        IsFeasibleLocalMPC A Γ C xCur safeSet jHat plan) ↔
      ∃ cplan : ContingencyPlan n_i m_i Nc,
        IsFeasibleContingencyPlan A Γ C xCur safeSet jHat cplan :=
  ⟨fun ⟨plan, hplan⟩ ↦ ⟨plan.toContingencyPlan, hplan.2.2.2.2⟩,
   fun ⟨cplan, hcplan⟩ ↦
     ⟨nominalCompletion Nn cplan, isFeasibleLocalMPC_nominalCompletion Nn hcplan⟩⟩

end MPCProblem

/-! ### Non-degenerate planar kinematic benchmark witness -/

section BenchmarkWitness

private noncomputable def planarPosProj :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ x ⟨i.1, by omega⟩
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

private noncomputable def planarPosEmbed
    (δ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun j ↦
    if hj : j.1 < 2 then δ ⟨j.1, hj⟩ else 0

private noncomputable def planarKinematicDyn (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun j ↦
    match j with
    | ⟨0, _⟩ => x 0 + x 2
    | ⟨1, _⟩ => x 1 + x 3
    | ⟨2, _⟩ => x 2 + u 0
    | ⟨3, _⟩ => x 3 + u 1

/-- Joint satisfiability witness on a non-degenerate planar (`n_p = 2`), four-state (`n_i = 4`),
two-input (`m_i = 2`) discrete-time double-integrator agent with velocity-bounded state set,
input norm bound, closed-ball safe-set generator, positive quadratic costs, and arbitrary horizons
`Nn, Nc : ℕ`: all standing assumptions (`HasAdmissibleRef`, `HasPositionInvariance`,
`HasRadiusBound`, `HasZeroOriginStageCost`, `HasNonnegContingencyCosts`) and `IsOptimalLocalMPC`
hold simultaneously. -/
theorem exists_planar_kinematic_optimal_mpc_witness (Nn Nc : ℕ) :
    ∃ (A : DiscreteAgent 2 4 2) (Γ : SafeSetGenerator 2 4) (C : AgentCosts 4 2)
      (plan : ContingencyMPCPlan 4 2 Nn Nc),
      A.HasAdmissibleRef ∧
      A.HasPositionInvariance ∧
      Γ.HasRadiusBound A.posMap 2 ∧
      C.HasZeroOriginStageCost ∧
      C.HasNonnegContingencyCosts ∧
      IsOptimalLocalMPC A Γ C 0 (Γ.gen 0) 0 plan := by
  let A : DiscreteAgent 2 4 2 :=
    { dynamics := planarKinematicDyn
      posMap := planarPosProj
      stateSet := {x | |x 2| ≤ 3 ∧ |x 3| ≤ 3}
      inputSet := {u | ‖u‖ ≤ 2}
      bodyRadius := 2 / 5
      bodyRadius_pos := by norm_num
      refState := 0 }
  let Γ : SafeSetGenerator 2 4 :=
    closedBallSafeSetGenerator A.posMap (fun _ ↦ 2) (fun _ ↦ by norm_num)
  let C : AgentCosts 4 2 :=
    { nomStageCost := fun x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
      nomTermCost := fun x xRef ↦ ‖x - xRef‖ ^ 2
      contStageCost := fun dx du ↦ ‖dx‖ ^ 2 + ‖du‖ ^ 2
      contOffsetCost := fun xBar xRef ↦ ‖xBar - xRef‖ ^ 2
      offsetWeight := 1 }
  let cplan : ContingencyPlan 4 2 Nc :=
    { contState := fun _ ↦ 0
      contInput := fun _ ↦ 0
      termState := 0
      termInput := 0 }
  let plan : ContingencyMPCPlan 4 2 Nn Nc := nominalCompletion Nn cplan
  have hzero_dyn : A.dynamics 0 0 = 0 := by
    ext j
    fin_cases j <;> simp [A, planarKinematicDyn]
  have hzero_state : (0 : EuclideanSpace ℝ (Fin 4)) ∈ A.stateSet := by simp [A]
  have hzero_input : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A.inputSet := by simp [A]
  have hRef : A.HasAdmissibleRef := ⟨0, hzero_state, hzero_input, hzero_dyn⟩
  have hInv : A.HasPositionInvariance := by
    refine ⟨planarPosEmbed, fun δ ↦ ?_, fun x _ u _ δ ↦ ?_⟩
    · ext i
      fin_cases i <;> simp [A, planarPosProj, planarPosEmbed]
    · ext j
      fin_cases j <;> simp [A, planarKinematicDyn, planarPosEmbed, add_right_comm]
  have hRad : Γ.HasRadiusBound A.posMap 2 :=
    hasRadiusBound_closedBallSafeSetGenerator A.posMap (fun _ ↦ 2) (fun _ ↦ by norm_num)
      (fun _ ↦ le_rfl)
  have hZeroOrig : C.HasZeroOriginStageCost := by simp [AgentCosts.HasZeroOriginStageCost, C]
  have hNonneg : C.HasNonnegContingencyCosts :=
    ⟨fun dx du ↦ add_nonneg (sq_nonneg _) (sq_nonneg _), fun xBar xRef ↦ sq_nonneg _⟩
  have hBall : Metric.closedBall (A.posMap 0) A.bodyRadius ⊆ Γ.gen 0 := by
    simp only [Γ, closedBallSafeSetGenerator_gen]
    exact Metric.closedBall_subset_closedBall (by norm_num [A])
  have hcFeas : IsFeasibleContingencyPlan A Γ C 0 (Γ.gen 0) 0 cplan := by
    refine ⟨rfl, fun _ ↦ hzero_dyn.symm, fun _ ↦ ⟨hzero_state, hzero_input⟩,
      fun _ ↦ hBall, rfl, ⟨hzero_state, hzero_input, hzero_dyn, hBall⟩,
      fun _ _ _ ↦ hBall, ?_⟩
    simp [contingencyCost, C, cplan, A]
  have hFeas : IsFeasibleLocalMPC A Γ C 0 (Γ.gen 0) 0 plan :=
    isFeasibleLocalMPC_nominalCompletion Nn hcFeas
  have hObjZero : localObjective A C plan = 0 := by
    simp [localObjective, plan, nominalCompletion, cplan, C, A]
  have hOpt : IsOptimalLocalMPC A Γ C 0 (Γ.gen 0) 0 plan := by
    refine ⟨hFeas, fun z _ ↦ ?_⟩
    change localObjective A C plan ≤ localObjective A C z
    rw [hObjZero]
    simp only [localObjective_apply, C, one_mul]
    exact add_nonneg
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg _))
      (sq_nonneg _)
  exact ⟨A, Γ, C, plan, hRef, hInv, hRad, hZeroOrig, hNonneg, hOpt⟩

end BenchmarkWitness

end Papers.arxiv_2608_30874
