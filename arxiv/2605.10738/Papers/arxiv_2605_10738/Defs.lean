module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Studt, Georg Schildbach, "Decentralized
   Contingency MPC based on Safe Sets for Nonlinear Multi-agent Collision Avoidance",
   arXiv:2605.10738, https://arxiv.org/abs/2605.10738. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Data.Matrix.Mul
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.StateRollout

/-!
# Core Definitions for Decentralized Contingency MPC with Safe Sets

Foundational geometric, dynamical, optimization, and regularity definitions for the decentralized
contingency Model Predictive Control (MPC) framework over Euclidean state, input, and position
spaces (`EuclideanSpace ℝ (Fin d)`), reusing `ODE.IsClassKInf`, `Dynamics.stateRollout`, and
`Metric.closedBall`:

1. **Euclidean balls and safety geometry**: `SafeBall`, `bodyBall`, `workspaceBodyFeasible`,
   exact closed-ball disjointness and non-disjointness characterizations (`safeBall_disjoint_iff`,
   `not_disjoint_safeBall_iff`), and closed-ball containment (`closedBall_subset_closedBall_iff`).
2. **Agent configuration and equilibria**: `AgentCfg`, `AgentCfg.pos`, `IsEquilibrium`,
   `IsAdmissibleEquilibrium`, `IsAdmissibleSafeEquilibrium`, and constant-input rollout invariance
   (`stateRollout_const_of_isEquilibrium`).
3. **Contingency and nominal MPC plans, objectives, and FHOCP constraints**: `ContPlan`,
   `MpcPlan`, `MpcPlan.totalObjective`, `ContPlan.cost`, `lyapBoundUpdate`,
   `IsFeasibleContPlan`, `IsFeasibleNomPart`, `IsFeasiblePlan`, `IsLocallyFeasible`,
   `IsOptimalPlan`, `admissibleContEquilibria`, `IsOptimalContEquilibrium`, and trajectory
   connections to `Dynamics.stateRollout`.
4. **Standing and regularity assumptions**: `IsExactDynamics`, `IsPositionInvariant`,
   `IsContingencyRecoverableAt`, `IsPairwiseDisjointSafeSets`, `IsInitiallyFeasible`,
   `HasNominalCompletion`, and `HasRegularityAndCoercivity`.

## Main declarations

- `Papers.arxiv_2605_10738.SafeBall`, `Papers.arxiv_2605_10738.bodyBall`,
  `Papers.arxiv_2605_10738.workspaceBodyFeasible`,
  `Papers.arxiv_2605_10738.safeBall_disjoint_iff`,
  `Papers.arxiv_2605_10738.not_disjoint_safeBall_iff`,
  `Papers.arxiv_2605_10738.closedBall_subset_closedBall_iff`.
- `Papers.arxiv_2605_10738.AgentCfg`, `Papers.arxiv_2605_10738.IsEquilibrium`,
  `Papers.arxiv_2605_10738.IsAdmissibleSafeEquilibrium`.
- `Papers.arxiv_2605_10738.ContPlan`, `Papers.arxiv_2605_10738.MpcPlan`,
  `Papers.arxiv_2605_10738.IsFeasibleContPlan`, `Papers.arxiv_2605_10738.IsFeasiblePlan`,
  `Papers.arxiv_2605_10738.IsOptimalPlan`,
  `Papers.arxiv_2605_10738.IsOptimalContEquilibrium`.
- `Papers.arxiv_2605_10738.IsPositionInvariant`,
  `Papers.arxiv_2605_10738.IsInitiallyFeasible`,
  `Papers.arxiv_2605_10738.HasNominalCompletion`,
  `Papers.arxiv_2605_10738.HasRegularityAndCoercivity`.

## Source correspondence

`autosam.tex`:
- Section 2:
  `SafeBall`, `bodyBall`, `workspaceBodyFeasible`, `AgentCfg`, `IsEquilibrium`,
  `IsExactDynamics`, `IsPositionInvariant`, `not_disjoint_safeBall_iff`.
- Section 3: `AgentCfg.safeGen`,
  `IsAdmissibleSafeEquilibrium`, `IsContingencyRecoverableAt`,
  `closedBall_subset_closedBall_iff`.
- Section 4:
  `ContPlan`, `MpcPlan`, `MpcPlan.totalObjective`, `ContPlan.cost`, `lyapBoundUpdate`,
  `IsFeasibleContPlan`, `IsFeasiblePlan`, `IsLocallyFeasible`, `IsOptimalPlan`,
  `admissibleContEquilibria`, `IsOptimalContEquilibrium`.
- Section 6: `IsInitiallyFeasible`,
  `HasNominalCompletion`, `ODE.IsClassKInf`, `HasRegularityAndCoercivity`.
-/

@[expose] public section

open Metric Set Topology PaperLib

namespace Papers.arxiv_2605_10738

/-! ## 1. Safe Balls and Euclidean Ball Geometry -/

section SafeBalls

/-- A closed Euclidean ball in position space $\mathbb{R}^{n_p}$, parameterized by its center
`center` and radius `radius`. -/
@[ext]
structure SafeBall (np : ℕ) where
  /-- Center of the Euclidean ball in $\mathbb{R}^{n_p}$. -/
  center : EuclideanSpace ℝ (Fin np)
  /-- Radius of the Euclidean ball. -/
  radius : ℝ

/-- The subset of $\mathbb{R}^{n_p}$ represented by a `SafeBall`, namely the closed Euclidean
ball $\mathbb{B}(c, R)$. -/
noncomputable def SafeBall.set {np : ℕ} (S : SafeBall np) : Set (EuclideanSpace ℝ (Fin np)) :=
  Metric.closedBall S.center S.radius

/-- Definitional characterization of `SafeBall.set`. -/
theorem safeBall_set_def {np : ℕ} (S : SafeBall np) :
    S.set = Metric.closedBall S.center S.radius := rfl

@[simp, grind =]
theorem mem_safeBall_set_iff {np : ℕ} {S : SafeBall np} {p : EuclideanSpace ℝ (Fin np)} :
    p ∈ S.set ↔ dist p S.center ≤ S.radius := Iff.rfl

/-- The closed Euclidean ball $\mathcal{B}_i(t) = \mathbb{B}(p, r)$ occupied by an agent of
radius `r` at position `p`. -/
def bodyBall {np : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin np)) : SafeBall np :=
  ⟨p, r⟩

/-- Definitional characterization of `bodyBall`. -/
theorem bodyBall_def {np : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    bodyBall r p = ⟨p, r⟩ := rfl

@[simp, grind =]
theorem bodyBall_center {np : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    (bodyBall r p).center = p := rfl

@[simp, grind =]
theorem bodyBall_radius {np : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    (bodyBall r p).radius = r := rfl

@[simp, grind =]
theorem bodyBall_set {np : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    (bodyBall r p).set = Metric.closedBall p r := rfl

/-- The body-feasible position set $\mathcal{W}_i = \{p \in \mathbb{R}^{n_p} \mid
\mathbb{B}(p, r) \subseteq \mathcal{W}\}$. -/
noncomputable def workspaceBodyFeasible {np : ℕ} (r : ℝ) (W : Set (EuclideanSpace ℝ (Fin np))) :
    Set (EuclideanSpace ℝ (Fin np)) :=
  {p | (bodyBall r p).set ⊆ W}

/-- Definitional characterization of `workspaceBodyFeasible`. -/
theorem workspaceBodyFeasible_def {np : ℕ} (r : ℝ) (W : Set (EuclideanSpace ℝ (Fin np))) :
    workspaceBodyFeasible r W = {p | (bodyBall r p).set ⊆ W} := rfl

@[simp, grind =]
theorem mem_workspaceBodyFeasible_iff {np : ℕ} {r : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin np))} {p : EuclideanSpace ℝ (Fin np)} :
    p ∈ workspaceBodyFeasible r W ↔ Metric.closedBall p r ⊆ W := Iff.rfl

/-- Exact Euclidean distance characterization for disjointness of two nonnegative-radius closed
balls. -/
theorem safeBall_disjoint_iff {np : ℕ} {S₁ S₂ : SafeBall np}
    (h₁ : 0 ≤ S₁.radius) (h₂ : 0 ≤ S₂.radius) :
    Disjoint S₁.set S₂.set ↔ S₁.radius + S₂.radius < dist S₁.center S₂.center :=
  disjoint_closedBall_closedBall_iff h₁ h₂

/-- Exact Euclidean distance characterization for non-disjointness of two nonnegative-radius
closed balls: intersection is equivalent to the non-strict inequality `≤` (repairing the strict
`<` condition stated in the paper). -/
theorem not_disjoint_safeBall_iff {np : ℕ} {S₁ S₂ : SafeBall np}
    (h₁ : 0 ≤ S₁.radius) (h₂ : 0 ≤ S₂.radius) :
    ¬ Disjoint S₁.set S₂.set ↔ dist S₁.center S₂.center ≤ S₁.radius + S₂.radius := by
  rw [safeBall_disjoint_iff h₁ h₂, not_lt]

/-- Non-disjointness of two closed `SafeBall`s implies `S₁.set ∩ S₂.set` is nonempty. -/
theorem safeBall_inter_nonempty_iff {np : ℕ} {S₁ S₂ : SafeBall np}
    (h₁ : 0 ≤ S₁.radius) (h₂ : 0 ≤ S₂.radius) :
    (S₁.set ∩ S₂.set).Nonempty ↔ dist S₁.center S₂.center ≤ S₁.radius + S₂.radius := by
  rw [← Set.not_disjoint_iff_nonempty_inter, not_disjoint_safeBall_iff h₁ h₂]

/-- Two `SafeBall`s are disjoint if and only if their intersection is empty. -/
theorem safeBall_disjoint_iff_inter_eq_empty {np : ℕ} (S₁ S₂ : SafeBall np) :
    Disjoint S₁.set S₂.set ↔ S₁.set ∩ S₂.set = ∅ :=
  Set.disjoint_iff_inter_eq_empty

/-- In any nontrivial real normed space (in particular $\mathbb{R}^{n_p}$ for $n_p \ge 1$), a
closed ball $\mathbb{B}(p, r)$ with $r \ge 0$ is contained in $\mathbb{B}(c, R)$ if and only if
$\|p - c\| \le R - r$. -/
theorem closedBall_subset_closedBall_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {p c : E} {r R : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall p r ⊆ Metric.closedBall c R ↔ dist p c ≤ R - r := by
  classical
  constructor
  · intro hsub
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e : E := if p = c then (‖v‖⁻¹) • v else (dist p c)⁻¹ • (p - c)
    have he_norm : ‖e‖ = 1 := by
      by_cases hpc : p = c
      · simp only [e, hpc, ↓reduceIte, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hv_norm.ne'
      · simp only [e, hpc, ↓reduceIte, norm_smul, norm_inv, ← dist_eq_norm,
          Real.norm_of_nonneg dist_nonneg]
        exact inv_mul_cancel₀ (dist_pos.mpr hpc).ne'
    let q : E := p + r • e
    have hqp : dist q p ≤ r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, he_norm, mul_one]
    have hqc : dist q c ≤ R := hsub hqp
    have hdist_qc : dist q c = dist p c + r := by
      by_cases hpc : p = c
      · subst hpc
        rw [dist_self, zero_add, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr, he_norm, mul_one]
      · have he_def : e = (dist p c)⁻¹ • (p - c) := by simp only [e, hpc, ↓reduceIte]
        have hd_pos : 0 < dist p c := dist_pos.mpr hpc
        have hq_sub : q - c = (1 + r / dist p c) • (p - c) := by
          dsimp only [q]
          rw [he_def, add_sub_right_comm, smul_smul, div_eq_mul_inv, add_smul, one_smul]
        rw [dist_eq_norm, hq_sub, norm_smul, Real.norm_of_nonneg (by positivity),
          ← dist_eq_norm, add_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
    linarith
  · intro hle
    exact Metric.closedBall_subset_closedBall' (by linarith)

/-- Specialization of `closedBall_subset_closedBall_iff` to `SafeBall`: for `np ≥ 1` and `r ≥ 0`,
`(bodyBall r p).set ⊆ S.set` if and only if `dist p S.center ≤ S.radius - r`. -/
theorem bodyBall_subset_safeBall_iff {np : ℕ} [NeZero np] {p : EuclideanSpace ℝ (Fin np)}
    {r : ℝ} {S : SafeBall np} (hr : 0 ≤ r) :
    (bodyBall r p).set ⊆ S.set ↔ dist p S.center ≤ S.radius - r :=
  closedBall_subset_closedBall_iff hr

end SafeBalls

/-! ## 2. Agent Configuration and Equilibria -/

section AgentConfig

/-- Configuration of a single nonlinear discrete-time agent in position space
$\mathbb{R}^{n_p}$. Admissible state/input sets and workspace constraints are kept explicit in
predicates and theorems. -/
structure AgentCfg (np : ℕ) where
  /-- State-space dimension $n_i$. -/
  stateDim : ℕ
  /-- Input-space dimension $m_i$. -/
  inputDim : ℕ
  /-- Discrete-time dynamics $f_i(x, u)$. -/
  dynamics : EuclideanSpace ℝ (Fin stateDim) → EuclideanSpace ℝ (Fin inputDim) →
    EuclideanSpace ℝ (Fin stateDim)
  /-- Position output matrix $C_i \in \mathbb{R}^{n_p \times n_i}$. -/
  posMatrix : Matrix (Fin np) (Fin stateDim) ℝ
  /-- Agent body radius $r_i$. -/
  bodyRadius : ℝ
  /-- Nominal prediction horizon $N_{\mathrm{n}}$. -/
  nomHorizon : ℕ
  /-- Contingency prediction horizon $N_{\mathrm{c}}$. -/
  contHorizon : ℕ
  /-- State-dependent safe-set generator $\Gamma_i(x) = \mathbb{B}(c_i(x), R_i(x))$. -/
  safeGen : EuclideanSpace ℝ (Fin stateDim) → SafeBall np
  /-- Continuous obstacle-avoidance function $h$ (`0 ≤ h(p)` when obstacle-free). -/
  obstacleFun : EuclideanSpace ℝ (Fin np) → ℝ
  /-- Nominal stage cost $\ell_i^{\mathrm{n}}(x, u)$. -/
  nomStageCost : EuclideanSpace ℝ (Fin stateDim) → EuclideanSpace ℝ (Fin inputDim) → ℝ
  /-- Nominal terminal tracking cost $V_i^{\mathrm{n}}(x, x^{\mathrm{ref}})$. -/
  nomTermCost : EuclideanSpace ℝ (Fin stateDim) → EuclideanSpace ℝ (Fin stateDim) → ℝ
  /-- Contingency stage cost $\ell_i^{\mathrm{c}}(e, \delta u)$. -/
  contStageCost : EuclideanSpace ℝ (Fin stateDim) → EuclideanSpace ℝ (Fin inputDim) → ℝ
  /-- Contingency equilibrium offset cost $V_i^{\mathrm{c}}(\bar x, x^{\mathrm{ref}})$. -/
  offsetCost : EuclideanSpace ℝ (Fin stateDim) → EuclideanSpace ℝ (Fin stateDim) → ℝ
  /-- Weight $\gamma > 0$ on the contingency equilibrium offset cost. -/
  gamma : ℝ
  /-- Individual global reference state $x_i^{\mathrm{ref}}$. -/
  refState : EuclideanSpace ℝ (Fin stateDim)

/-- Position $p_i = C_i x_i \in \mathbb{R}^{n_p}$ extracted from agent state `x`. -/
def AgentCfg.pos {np : ℕ} (A : AgentCfg np) (x : EuclideanSpace ℝ (Fin A.stateDim)) :
    EuclideanSpace ℝ (Fin np) :=
  WithLp.toLp 2 (Matrix.mulVec A.posMatrix x.ofLp)

/-- Definitional identity for `AgentCfg.pos`. -/
theorem AgentCfg.pos_def {np : ℕ} (A : AgentCfg np) (x : EuclideanSpace ℝ (Fin A.stateDim)) :
    A.pos x = WithLp.toLp 2 (Matrix.mulVec A.posMatrix x.ofLp) := rfl

/-- Center $c_i(x)$ of the state-generated safe set $\Gamma_i(x)$. -/
def AgentCfg.genCenter {np : ℕ} (A : AgentCfg np) (x : EuclideanSpace ℝ (Fin A.stateDim)) :
    EuclideanSpace ℝ (Fin np) :=
  (A.safeGen x).center

/-- Radius $R_i(x)$ of the state-generated safe set $\Gamma_i(x)$. -/
def AgentCfg.genRadius {np : ℕ} (A : AgentCfg np) (x : EuclideanSpace ℝ (Fin A.stateDim)) : ℝ :=
  (A.safeGen x).radius

/-- Reference position $p_i^{\mathrm{ref}} = C_i x_i^{\mathrm{ref}}$. -/
def AgentCfg.refPos {np : ℕ} (A : AgentCfg np) : EuclideanSpace ℝ (Fin np) :=
  A.pos A.refState

@[simp, grind =]
theorem AgentCfg.genCenter_eq {np : ℕ} (A : AgentCfg np)
    (x : EuclideanSpace ℝ (Fin A.stateDim)) :
    A.genCenter x = (A.safeGen x).center := rfl

@[simp, grind =]
theorem AgentCfg.genRadius_eq {np : ℕ} (A : AgentCfg np)
    (x : EuclideanSpace ℝ (Fin A.stateDim)) :
    A.genRadius x = (A.safeGen x).radius := rfl

/-- An equilibrium pair $(\bar x, \bar u)$ satisfies $\bar x = f_i(\bar x, \bar u)$. -/
def IsEquilibrium {np : ℕ} (A : AgentCfg np) (xBar : EuclideanSpace ℝ (Fin A.stateDim))
    (uBar : EuclideanSpace ℝ (Fin A.inputDim)) : Prop :=
  xBar = A.dynamics xBar uBar

theorem isEquilibrium_def {np : ℕ} (A : AgentCfg np)
    (xBar : EuclideanSpace ℝ (Fin A.stateDim)) (uBar : EuclideanSpace ℝ (Fin A.inputDim)) :
    IsEquilibrium A xBar uBar = (xBar = A.dynamics xBar uBar) := rfl

@[simp, grind =]
theorem isEquilibrium_iff {np : ℕ} {A : AgentCfg np}
    {xBar : EuclideanSpace ℝ (Fin A.stateDim)} {uBar : EuclideanSpace ℝ (Fin A.inputDim)} :
    IsEquilibrium A xBar uBar ↔ xBar = A.dynamics xBar uBar := Iff.rfl

/-- An admissible equilibrium pair $(\bar x, \bar u) \in \mathcal{X}_i \times \mathcal{U}_i$
satisfying $\bar x = f_i(\bar x, \bar u)$. -/
def IsAdmissibleEquilibrium {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (xBar : EuclideanSpace ℝ (Fin A.stateDim))
    (uBar : EuclideanSpace ℝ (Fin A.inputDim)) : Prop :=
  xBar ∈ X ∧ uBar ∈ U ∧ IsEquilibrium A xBar uBar

theorem isAdmissibleEquilibrium_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (xBar : EuclideanSpace ℝ (Fin A.stateDim))
    (uBar : EuclideanSpace ℝ (Fin A.inputDim)) :
    IsAdmissibleEquilibrium A X U xBar uBar =
      (xBar ∈ X ∧ uBar ∈ U ∧ IsEquilibrium A xBar uBar) := rfl

@[simp, grind =]
theorem isAdmissibleEquilibrium_iff {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {xBar : EuclideanSpace ℝ (Fin A.stateDim)}
    {uBar : EuclideanSpace ℝ (Fin A.inputDim)} :
    IsAdmissibleEquilibrium A X U xBar uBar ↔
      xBar ∈ X ∧ uBar ∈ U ∧ IsEquilibrium A xBar uBar := Iff.rfl

/-- An admissible safe equilibrium with respect to an active safe set `S` and workspace `W`:
$(\bar x, \bar u)$ is an admissible equilibrium whose position $\bar p = C_i \bar x$ lies in `S`
and whose body ball $\mathbb{B}(\bar p, r_i)$ is contained in $S \cap \mathcal{W}_i$. -/
def IsAdmissibleSafeEquilibrium {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (W : Set (EuclideanSpace ℝ (Fin np)))
    (S : SafeBall np)
    (xBar : EuclideanSpace ℝ (Fin A.stateDim))
    (uBar : EuclideanSpace ℝ (Fin A.inputDim)) : Prop :=
  IsAdmissibleEquilibrium A X U xBar uBar ∧
    A.pos xBar ∈ S.set ∧
    (bodyBall A.bodyRadius (A.pos xBar)).set ⊆ S.set ∩ workspaceBodyFeasible A.bodyRadius W

theorem isAdmissibleSafeEquilibrium_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (W : Set (EuclideanSpace ℝ (Fin np)))
    (S : SafeBall np)
    (xBar : EuclideanSpace ℝ (Fin A.stateDim))
    (uBar : EuclideanSpace ℝ (Fin A.inputDim)) :
    IsAdmissibleSafeEquilibrium A X U W S xBar uBar =
      (IsAdmissibleEquilibrium A X U xBar uBar ∧
        A.pos xBar ∈ S.set ∧
        (bodyBall A.bodyRadius (A.pos xBar)).set ⊆ S.set ∩ workspaceBodyFeasible A.bodyRadius W) :=
  rfl

/-- Under the constant equilibrium input `fun _ ↦ uBar`, `Dynamics.stateRollout` starting from
an equilibrium `xBar` stays at `xBar` for all future discrete times (and hence inside `S`). -/
theorem stateRollout_const_of_isEquilibrium {np : ℕ} {A : AgentCfg np}
    {xBar : EuclideanSpace ℝ (Fin A.stateDim)} {uBar : EuclideanSpace ℝ (Fin A.inputDim)}
    (heq : IsEquilibrium A xBar uBar) (k : ℕ) :
    Dynamics.stateRollout (fun _ ↦ A.dynamics) xBar (fun _ ↦ uBar) k = xBar := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Dynamics.stateRollout_succ, ih]; exact heq.symm

end AgentConfig

/-! ## 3. Contingency and Nominal MPC Plans, Objectives, and Constraints -/

section MpcPlans

/-- A contingency prediction plan consisting of the contingency state/input sequences
$(X^{\mathrm{c}}, U^{\mathrm{c}})$ and terminal contingency equilibrium pair
$(\bar x^{\mathrm{c}}, \bar u^{\mathrm{c}})$. -/
@[ext]
structure ContPlan {np : ℕ} (A : AgentCfg np) where
  /-- Contingency predicted states $x^{\mathrm{c}}_{(k|t)}$ for $k = 0, \dots, N_{\mathrm{c}}$. -/
  xCont : Fin (A.contHorizon + 1) → EuclideanSpace ℝ (Fin A.stateDim)
  /-- Contingency predicted inputs $u^{\mathrm{c}}_{(k|t)}$ for
  $k = 0, \dots, N_{\mathrm{c}} - 1$. -/
  uCont : Fin A.contHorizon → EuclideanSpace ℝ (Fin A.inputDim)
  /-- Terminal contingency equilibrium state $\bar x^{\mathrm{c}}$. -/
  xBar : EuclideanSpace ℝ (Fin A.stateDim)
  /-- Terminal contingency equilibrium input $\bar u^{\mathrm{c}}$. -/
  uBar : EuclideanSpace ℝ (Fin A.inputDim)

/-- Full local FHOCP decision tuple pairing a contingency plan with nominal state and input
sequences $(X^{\mathrm{n}}, U^{\mathrm{n}})$. -/
@[ext]
structure MpcPlan {np : ℕ} (A : AgentCfg np) where
  /-- Nominal predicted states $x^{\mathrm{n}}_{(k|t)}$ for $k = 0, \dots, N_{\mathrm{n}}$. -/
  xNom : Fin (A.nomHorizon + 1) → EuclideanSpace ℝ (Fin A.stateDim)
  /-- Nominal predicted inputs $u^{\mathrm{n}}_{(k|t)}$ for $k = 0, \dots, N_{\mathrm{n}} - 1$. -/
  uNom : Fin A.nomHorizon → EuclideanSpace ℝ (Fin A.inputDim)
  /-- Coupled contingency plan $(X^{\mathrm{c}}, U^{\mathrm{c}}, \bar x^{\mathrm{c}},
  \bar u^{\mathrm{c}})$. -/
  cont : ContPlan A

/-- Contingency cost functional $J_i^{\mathrm{c}}$ for a contingency plan. -/
def ContPlan.cost {np : ℕ} (A : AgentCfg np) (c : ContPlan A) : ℝ :=
  (∑ k : Fin A.contHorizon, A.contStageCost (c.xCont k.castSucc - c.xBar) (c.uCont k - c.uBar)) +
    A.offsetCost c.xBar A.refState

/-- Definitional formula for `ContPlan.cost`. -/
theorem ContPlan.cost_def {np : ℕ} (A : AgentCfg np) (c : ContPlan A) :
    c.cost A =
      (∑ k : Fin A.contHorizon, A.contStageCost (c.xCont k.castSucc - c.xBar)
        (c.uCont k - c.uBar)) + A.offsetCost c.xBar A.refState := rfl

/-- Local FHOCP objective $J_i(X^{\mathrm{n}}, U^{\mathrm{n}}, \bar x^{\mathrm{c}},
x^{\mathrm{ref}})$. -/
def MpcPlan.totalObjective {np : ℕ} (A : AgentCfg np) (p : MpcPlan A) : ℝ :=
  (∑ k : Fin A.nomHorizon, A.nomStageCost (p.xNom k.castSucc) (p.uNom k)) +
    A.nomTermCost (p.xNom (Fin.last A.nomHorizon)) A.refState +
    A.gamma * A.offsetCost p.cont.xBar A.refState

/-- Definitional formula for `MpcPlan.totalObjective`. -/
theorem MpcPlan.totalObjective_def {np : ℕ} (A : AgentCfg np) (p : MpcPlan A) :
    p.totalObjective A =
      (∑ k : Fin A.nomHorizon, A.nomStageCost (p.xNom k.castSucc) (p.uNom k)) +
        A.nomTermCost (p.xNom (Fin.last A.nomHorizon)) A.refState +
        A.gamma * A.offsetCost p.cont.xBar A.refState := rfl

/-- Shifted-tail Lyapunov bound update $\hat J_i^{\mathrm{c}}(t^+) = J_i^{\mathrm{c}}(t) -
\ell_i^{\mathrm{c}}(x_i(t) - \bar x_i^{\mathrm{c}}(t), u_i(t) - \bar u_i^{\mathrm{c}}(t))$. -/
def lyapBoundUpdate {np : ℕ} (A : AgentCfg np)
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (c : ContPlan A)
    (u0 : EuclideanSpace ℝ (Fin A.inputDim)) : ℝ :=
  c.cost A - A.contStageCost (x - c.xBar) (u0 - c.uBar)

/-- Definitional formula for `lyapBoundUpdate`. -/
theorem lyapBoundUpdate_def {np : ℕ} (A : AgentCfg np)
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (c : ContPlan A)
    (u0 : EuclideanSpace ℝ (Fin A.inputDim)) :
    lyapBoundUpdate A x c u0 = c.cost A - A.contStageCost (x - c.xBar) (u0 - c.uBar) := rfl

/-- Feasibility of the contingency portion of the local FHOCP at state `x` and active safe set `S`:
initialization at `x`, discrete dynamics, stagewise admissible state/input bounds, static obstacle
avoidance, terminal equilibrium and safe-set membership, active safe-set containment with margin
$r_i$, and tail containment in generated safe sets $\Gamma_i(x^{\mathrm{c}}_{(k|t)})$. -/
def IsFeasibleContPlan {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) (c : ContPlan A) : Prop :=
  c.xCont 0 = x ∧
  (∀ k : Fin A.contHorizon, c.xCont k.succ = A.dynamics (c.xCont k.castSucc) (c.uCont k)) ∧
  (∀ k : Fin A.contHorizon, c.xCont k.succ ∈ X ∧ c.uCont k ∈ U) ∧
  (∀ k : Fin (A.contHorizon + 1), 0 ≤ A.obstacleFun (A.pos (c.xCont k))) ∧
  c.xCont (Fin.last A.contHorizon) = c.xBar ∧
  IsAdmissibleEquilibrium A X U c.xBar c.uBar ∧
  A.pos c.xBar ∈ S.set ∧
  (∀ k : Fin (A.contHorizon + 1),
    dist (A.pos (c.xCont k)) S.center ≤ S.radius - A.bodyRadius) ∧
  (∀ k l : Fin (A.contHorizon + 1), k ≤ l →
    dist (A.pos (c.xCont l)) (A.genCenter (c.xCont k)) ≤
      A.genRadius (c.xCont k) - A.bodyRadius)

theorem isFeasibleContPlan_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) (c : ContPlan A) :
    IsFeasibleContPlan A X U x S c = (
      c.xCont 0 = x ∧
      (∀ k : Fin A.contHorizon, c.xCont k.succ = A.dynamics (c.xCont k.castSucc) (c.uCont k)) ∧
      (∀ k : Fin A.contHorizon, c.xCont k.succ ∈ X ∧ c.uCont k ∈ U) ∧
      (∀ k : Fin (A.contHorizon + 1), 0 ≤ A.obstacleFun (A.pos (c.xCont k))) ∧
      c.xCont (Fin.last A.contHorizon) = c.xBar ∧
      IsAdmissibleEquilibrium A X U c.xBar c.uBar ∧
      A.pos c.xBar ∈ S.set ∧
      (∀ k : Fin (A.contHorizon + 1),
        dist (A.pos (c.xCont k)) S.center ≤ S.radius - A.bodyRadius) ∧
      (∀ k l : Fin (A.contHorizon + 1), k ≤ l →
        dist (A.pos (c.xCont l)) (A.genCenter (c.xCont k)) ≤
          A.genRadius (c.xCont k) - A.bodyRadius)) := rfl

/-- Feasibility of the nominal state/input trajectory starting at `x` with shared first input
`u0`. -/
def IsFeasibleNomPart {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim))
    (u0 : EuclideanSpace ℝ (Fin A.inputDim))
    (xNom : Fin (A.nomHorizon + 1) → EuclideanSpace ℝ (Fin A.stateDim))
    (uNom : Fin A.nomHorizon → EuclideanSpace ℝ (Fin A.inputDim)) : Prop :=
  xNom 0 = x ∧
  (∀ hNn : 0 < A.nomHorizon, uNom ⟨0, hNn⟩ = u0) ∧
  (∀ k : Fin A.nomHorizon, xNom k.succ = A.dynamics (xNom k.castSucc) (uNom k)) ∧
  (∀ k : Fin A.nomHorizon, xNom k.succ ∈ X ∧ uNom k ∈ U)

theorem isFeasibleNomPart_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim))
    (u0 : EuclideanSpace ℝ (Fin A.inputDim))
    (xNom : Fin (A.nomHorizon + 1) → EuclideanSpace ℝ (Fin A.stateDim))
    (uNom : Fin A.nomHorizon → EuclideanSpace ℝ (Fin A.inputDim)) :
    IsFeasibleNomPart A X U x u0 xNom uNom = (
      xNom 0 = x ∧
      (∀ hNn : 0 < A.nomHorizon, uNom ⟨0, hNn⟩ = u0) ∧
      (∀ k : Fin A.nomHorizon, xNom k.succ = A.dynamics (xNom k.castSucc) (uNom k)) ∧
      (∀ k : Fin A.nomHorizon, xNom k.succ ∈ X ∧ uNom k ∈ U)) := rfl

/-- Full feasibility of an `MpcPlan` for the local FHOCP at state `x`, active safe set `S`, and
contingency-cost bound `Jhat`. -/
def IsFeasiblePlan {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) (Jhat : ℝ)
    (p : MpcPlan A) : Prop :=
  (0 < A.contHorizon) ∧
  (∀ hNc : 0 < A.contHorizon,
    IsFeasibleNomPart A X U x (p.cont.uCont ⟨0, hNc⟩) p.xNom p.uNom) ∧
  IsFeasibleContPlan A X U x S p.cont ∧
  p.cont.cost A ≤ Jhat

theorem isFeasiblePlan_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) (Jhat : ℝ)
    (p : MpcPlan A) :
    IsFeasiblePlan A X U x S Jhat p = (
      (0 < A.contHorizon) ∧
      (∀ hNc : 0 < A.contHorizon,
        IsFeasibleNomPart A X U x (p.cont.uCont ⟨0, hNc⟩) p.xNom p.uNom) ∧
      IsFeasibleContPlan A X U x S p.cont ∧
      p.cont.cost A ≤ Jhat) := rfl

/-- Local FHOCP feasibility predicate at `(x, S, Jhat)`. -/
def IsLocallyFeasible {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) (Jhat : ℝ) : Prop :=
  ∃ p : MpcPlan A, IsFeasiblePlan A X U x S Jhat p

theorem isLocallyFeasible_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) (Jhat : ℝ) :
    IsLocallyFeasible A X U x S Jhat = (∃ p : MpcPlan A, IsFeasiblePlan A X U x S Jhat p) := rfl

/-- Optimality of an `MpcPlan` for the local FHOCP at `(x, S, Jhat)`. -/
def IsOptimalPlan {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) (Jhat : ℝ)
    (p : MpcPlan A) : Prop :=
  IsFeasiblePlan A X U x S Jhat p ∧
    ∀ q : MpcPlan A, IsFeasiblePlan A X U x S Jhat q → p.totalObjective A ≤ q.totalObjective A

theorem isOptimalPlan_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) (Jhat : ℝ)
    (p : MpcPlan A) :
    IsOptimalPlan A X U x S Jhat p = (IsFeasiblePlan A X U x S Jhat p ∧
      ∀ q : MpcPlan A, IsFeasiblePlan A X U x S Jhat q →
        p.totalObjective A ≤ q.totalObjective A) := rfl

/-- Set $\mathcal{Z}_i^{\mathrm{c}}(t)$ of admissible reachable terminal contingency equilibrium
pairs from state `x` inside active safe set `S`. -/
def admissibleContEquilibria {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) :
    Set (EuclideanSpace ℝ (Fin A.stateDim) × EuclideanSpace ℝ (Fin A.inputDim)) :=
  {eq | ∃ c : ContPlan A, IsFeasibleContPlan A X U x S c ∧ c.xBar = eq.1 ∧ c.uBar = eq.2}

/-- An optimal reachable contingency equilibrium minimizes $V_i^{\mathrm{c}}(\bar x,
x_i^{\mathrm{ref}})$ over $\mathcal{Z}_i^{\mathrm{c}}(t)$. -/
def IsOptimalContEquilibrium {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np)
    (eq : EuclideanSpace ℝ (Fin A.stateDim) × EuclideanSpace ℝ (Fin A.inputDim)) : Prop :=
  IsMinOn (fun e ↦ A.offsetCost e.1 A.refState) (admissibleContEquilibria A X U x S) eq

theorem isOptimalContEquilibrium_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np)
    (eq : EuclideanSpace ℝ (Fin A.stateDim) × EuclideanSpace ℝ (Fin A.inputDim)) :
    IsOptimalContEquilibrium A X U x S eq =
      IsMinOn (fun e ↦ A.offsetCost e.1 A.refState) (admissibleContEquilibria A X U x S) eq := rfl

/-- Every feasible contingency plan's states coincide with `Dynamics.stateRollout` over the
contingency horizon. -/
theorem ContPlan.xCont_eq_stateRollout {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hc : IsFeasibleContPlan A X U x S c) (uExt : ℕ → EuclideanSpace ℝ (Fin A.inputDim))
    (hu : ∀ k : Fin A.contHorizon, uExt k = c.uCont k) {k : ℕ} (hk : k ≤ A.contHorizon) :
    c.xCont ⟨k, Nat.lt_succ_of_le hk⟩ = Dynamics.stateRollout (fun _ ↦ A.dynamics) x uExt k := by
  let xExt : ℕ → EuclideanSpace ℝ (Fin A.stateDim) := fun j ↦
    if hj : j ≤ A.contHorizon then c.xCont ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  have hx0 : xExt 0 = x := by
    simp only [xExt, Nat.zero_le, ↓reduceDIte]; exact hc.1
  have hstep : ∀ j < A.contHorizon, xExt (j + 1) = A.dynamics (xExt j) (uExt j) := by
    intro j hj
    dsimp only [xExt]
    rw [dite_eq_left (Nat.succ_le_of_lt hj), dite_eq_left hj.le]
    have hdyn := hc.2.1 ⟨j, hj⟩
    rw [Fin.succ_mk] at hdyn
    rw [hdyn, hu ⟨j, hj⟩]
    rfl
  simpa only [xExt, hk, ↓reduceDIte] using
    Dynamics.eq_stateRollout_of_lt (f := fun _ ↦ A.dynamics) hx0 hstep hk

/-- A feasible contingency plan implies footprint containment
$\mathcal{B}_i(t) \subseteq S_i^\ast(t)$ at the initial step $k = 0$ (in nontrivial position
space `np ≥ 1` with `0 ≤ r_i`). -/
theorem IsFeasibleContPlan.bodyBall_subset_safeBall {np : ℕ} [NeZero np] {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hc : IsFeasibleContPlan A X U x S c) (hr : 0 ≤ A.bodyRadius) :
    (bodyBall A.bodyRadius (A.pos x)).set ⊆ S.set := by
  rw [bodyBall_subset_safeBall_iff hr, ← hc.1]
  exact hc.2.2.2.2.2.2.2.1 0

end MpcPlans

/-! ## 4. Paper Assumptions and Regularity Conditions -/

section Assumptions

/-- Exact nominal discrete-time closed-loop dynamics and state/input admissibility along `t : ℕ`. -/
def IsExactDynamics {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : ℕ → EuclideanSpace ℝ (Fin A.stateDim))
    (u : ℕ → EuclideanSpace ℝ (Fin A.inputDim)) : Prop :=
  ∀ t : ℕ, x (t + 1) = A.dynamics (x t) (u t) ∧ x t ∈ X ∧ u t ∈ U

theorem isExactDynamics_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (x : ℕ → EuclideanSpace ℝ (Fin A.stateDim))
    (u : ℕ → EuclideanSpace ℝ (Fin A.inputDim)) :
    IsExactDynamics A X U x u =
      (∀ t : ℕ, x (t + 1) = A.dynamics (x t) (u t) ∧ x t ∈ X ∧ u t ∈ U) := rfl

/-- Translation invariance of the agent dynamics with respect to position shifts via an
embedding $\phi_i : \mathbb{R}^{n_p} \to \mathbb{R}^{n_i}$ satisfying $C_i \phi_i(\delta) = \delta$
and $f_i(x + \phi_i(\delta), u) = f_i(x, u) + \phi_i(\delta)$. -/
def IsPositionInvariant {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim))) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin A.stateDim),
    (∀ δ : EuclideanSpace ℝ (Fin np), A.pos (φ δ) = δ) ∧
    ∀ x ∈ X, ∀ u ∈ U, ∀ δ : EuclideanSpace ℝ (Fin np),
      A.dynamics (x + φ δ) u = A.dynamics x u + φ δ

theorem isPositionInvariant_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim))) :
    IsPositionInvariant A X U =
      (∃ φ : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin A.stateDim),
        (∀ δ : EuclideanSpace ℝ (Fin np), A.pos (φ δ) = δ) ∧
        ∀ x ∈ X, ∀ u ∈ U, ∀ δ : EuclideanSpace ℝ (Fin np),
          A.dynamics (x + φ δ) u = A.dynamics x u + φ δ) := rfl

/-- Contingency recoverability at `(x, S)`: existence of a feasible contingency trajectory
staying inside `S` and terminating at an admissible safe equilibrium inside `S ∩ W_i`. -/
def IsContingencyRecoverableAt {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
    (W : Set (EuclideanSpace ℝ (Fin np)))
    (x : EuclideanSpace ℝ (Fin A.stateDim)) (S : SafeBall np) : Prop :=
  ∃ c : ContPlan A, IsFeasibleContPlan A X U x S c ∧
    IsAdmissibleSafeEquilibrium A X U W S c.xBar c.uBar

/-- Pairwise disjointness of active safe sets across the active agent index set `I`. -/
def IsPairwiseDisjointSafeSets {ι : Type*} {np : ℕ} (I : Finset ι)
    (S : ι → SafeBall np) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i).set (S j).set

theorem isPairwiseDisjointSafeSets_def {ι : Type*} {np : ℕ} (I : Finset ι)
    (S : ι → SafeBall np) :
    IsPairwiseDisjointSafeSets I S =
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i).set (S j).set) := rfl

@[simp, grind =]
theorem isPairwiseDisjointSafeSets_iff {ι : Type*} {np : ℕ} {I : Finset ι}
    {S : ι → SafeBall np} :
    IsPairwiseDisjointSafeSets I S ↔
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i).set (S j).set := Iff.rfl

/-- Initial feasibility of every active agent's local FHOCP and pairwise disjointness of the
initial active safe sets. -/
def IsInitiallyFeasible {ι : Type*} {np : ℕ} (I : Finset ι)
    (agents : ι → AgentCfg np)
    (X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim)))
    (U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim)))
    (x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim))
    (S0 : ι → SafeBall np) (Jhat0 : ι → ℝ) : Prop :=
  (∀ i ∈ I, IsLocallyFeasible (agents i) (X i) (U i) (x0 i) (S0 i) (Jhat0 i)) ∧
  IsPairwiseDisjointSafeSets I S0

theorem isInitiallyFeasible_def {ι : Type*} {np : ℕ} (I : Finset ι)
    (agents : ι → AgentCfg np)
    (X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim)))
    (U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim)))
    (x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim))
    (S0 : ι → SafeBall np) (Jhat0 : ι → ℝ) :
    IsInitiallyFeasible I agents X U x0 S0 Jhat0 =
      ((∀ i ∈ I, IsLocallyFeasible (agents i) (X i) (U i) (x0 i) (S0 i) (Jhat0 i)) ∧
        IsPairwiseDisjointSafeSets I S0) := rfl

/-- Nominal completion assumption: every feasible contingency candidate `(c)` satisfying the
Lyapunov cost bound `c.cost A ≤ Jhat` admits a feasible nominal trajectory sharing its first input
and yielding a full feasible `MpcPlan`. -/
def HasNominalCompletion {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim))) : Prop :=
  0 < A.contHorizon →
  ∀ x S Jhat, ∀ c : ContPlan A,
    IsFeasibleContPlan A X U x S c → c.cost A ≤ Jhat →
    ∃ p : MpcPlan A, p.cont = c ∧ IsFeasiblePlan A X U x S Jhat p

theorem hasNominalCompletion_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim))) :
    HasNominalCompletion A X U =
      (0 < A.contHorizon →
        ∀ x S Jhat, ∀ c : ContPlan A,
          IsFeasibleContPlan A X U x S c → c.cost A ≤ Jhat →
          ∃ p : MpcPlan A, p.cont = c ∧ IsFeasiblePlan A X U x S Jhat p) := rfl

/-- Regularity and coercivity of the dynamics, contingency stage cost, and offset cost:
continuity on the relevant admissible sets, nonnegativity, incremental $\mathcal{K}_\infty$
continuity of `dynamics`, and $\mathcal{K}_\infty$ upper/lower sandwich bounds on `contStageCost`
and `offsetCost`. -/
def HasRegularityAndCoercivity {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim))) : Prop :=
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin A.stateDim) × EuclideanSpace ℝ (Fin A.inputDim) ↦
    A.dynamics p.1 p.2) (closure X ×ˢ closure U) ∧
  (ContinuousOn (fun p : EuclideanSpace ℝ (Fin A.stateDim) × EuclideanSpace ℝ (Fin A.inputDim) ↦
    A.contStageCost p.1 p.2)
    {p | ∃ x ∈ closure X, ∃ x' ∈ closure X, ∃ u ∈ closure U, ∃ u' ∈ closure U,
      p = (x - x', u - u')} ∧
    ∀ e δu, 0 ≤ A.contStageCost e δu) ∧
  (ContinuousOn (fun p : EuclideanSpace ℝ (Fin A.stateDim) × EuclideanSpace ℝ (Fin A.stateDim) ↦
    A.offsetCost p.1 p.2) (closure X ×ˢ closure X) ∧
    ∀ x x', 0 ≤ A.offsetCost x x') ∧
  (∃ αf : ℝ → ℝ, ODE.IsClassKInf αf ∧
    ∀ x ∈ closure X, ∀ u ∈ closure U, ∀ x' ∈ closure X, ∀ u' ∈ closure U,
      dist (A.dynamics x u) (A.dynamics x' u') ≤ αf ‖WithLp.toLp 2 (x - x', u - u')‖) ∧
  (∃ αlLo αlHi : ℝ → ℝ, ODE.IsClassKInf αlLo ∧ ODE.IsClassKInf αlHi ∧
    ∀ x ∈ closure X, ∀ u ∈ closure U, ∀ x' ∈ closure X, ∀ u' ∈ closure U,
      αlLo ‖WithLp.toLp 2 (x - x', u - u')‖ ≤ A.contStageCost (x - x') (u - u') ∧
        A.contStageCost (x - x') (u - u') ≤ αlHi ‖WithLp.toLp 2 (x - x', u - u')‖) ∧
  (∃ αvLo αvHi : ℝ → ℝ, ODE.IsClassKInf αvLo ∧ ODE.IsClassKInf αvHi ∧
    ∀ xBar ∈ closure X,
      αvLo (dist xBar A.refState) ≤ A.offsetCost xBar A.refState ∧
        A.offsetCost xBar A.refState ≤ αvHi (dist xBar A.refState))

theorem hasRegularityAndCoercivity_def {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim))) :
    HasRegularityAndCoercivity A X U = (
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin A.stateDim) ×
          EuclideanSpace ℝ (Fin A.inputDim) ↦ A.dynamics p.1 p.2) (closure X ×ˢ closure U) ∧
      (ContinuousOn (fun p : EuclideanSpace ℝ (Fin A.stateDim) ×
          EuclideanSpace ℝ (Fin A.inputDim) ↦ A.contStageCost p.1 p.2)
          {p | ∃ x ∈ closure X, ∃ x' ∈ closure X, ∃ u ∈ closure U, ∃ u' ∈ closure U,
            p = (x - x', u - u')} ∧
        ∀ e δu, 0 ≤ A.contStageCost e δu) ∧
      (ContinuousOn (fun p : EuclideanSpace ℝ (Fin A.stateDim) ×
          EuclideanSpace ℝ (Fin A.stateDim) ↦ A.offsetCost p.1 p.2) (closure X ×ˢ closure X) ∧
        ∀ x x', 0 ≤ A.offsetCost x x') ∧
      (∃ αf : ℝ → ℝ, ODE.IsClassKInf αf ∧
        ∀ x ∈ closure X, ∀ u ∈ closure U, ∀ x' ∈ closure X, ∀ u' ∈ closure U,
          dist (A.dynamics x u) (A.dynamics x' u') ≤ αf ‖WithLp.toLp 2 (x - x', u - u')‖) ∧
      (∃ αlLo αlHi : ℝ → ℝ, ODE.IsClassKInf αlLo ∧ ODE.IsClassKInf αlHi ∧
        ∀ x ∈ closure X, ∀ u ∈ closure U, ∀ x' ∈ closure X, ∀ u' ∈ closure U,
          αlLo ‖WithLp.toLp 2 (x - x', u - u')‖ ≤ A.contStageCost (x - x') (u - u') ∧
            A.contStageCost (x - x') (u - u') ≤ αlHi ‖WithLp.toLp 2 (x - x', u - u')‖) ∧
      (∃ αvLo αvHi : ℝ → ℝ, ODE.IsClassKInf αvLo ∧ ODE.IsClassKInf αvHi ∧
        ∀ xBar ∈ closure X,
          αvLo (dist xBar A.refState) ≤ A.offsetCost xBar A.refState ∧
            A.offsetCost xBar A.refState ≤ αvHi (dist xBar A.refState))) := rfl

/-- Regularity and coercivity implies $\ell_i^{\mathrm{c}}(0, 0) = 0$ whenever $\mathcal{X}_i$
and $\mathcal{U}_i$ are nonempty. -/
theorem contStageCost_zero_zero_of_hasRegularityAndCoercivity {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    (hReg : HasRegularityAndCoercivity A X U) (hX : X.Nonempty) (hU : U.Nonempty) :
    A.contStageCost 0 0 = 0 := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨u, hu⟩ := hU
  obtain ⟨_, αlHi, _, hHi, hbound⟩ := hReg.2.2.2.2.1
  have hle := (hbound x (subset_closure hx) u (subset_closure hu)
    x (subset_closure hx) u (subset_closure hu)).2
  have hnorm : ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin A.stateDim)),
      (0 : EuclideanSpace ℝ (Fin A.inputDim)))‖ = 0 := by
    simp only [norm_eq_zero]; rfl
  rw [sub_self, sub_self] at hle
  rw [hnorm, hHi.isClassK.map_zero] at hle
  exact le_antisymm hle (hReg.2.1.2 0 0)

/-- Regularity and coercivity implies `0 ≤ c.cost A` for every contingency plan `c`. -/
theorem ContPlan.cost_nonneg_of_hasRegularityAndCoercivity {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    (hReg : HasRegularityAndCoercivity A X U) (c : ContPlan A) :
    0 ≤ c.cost A :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ hReg.2.1.2 _ _)
    (hReg.2.2.1.2 _ _)

end Assumptions

end Papers.arxiv_2605_10738
