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

public import Papers.arxiv_2605_10738.Defs

/-!
# Planar Double-Integrator Instantiation and Joint Assumption Verification

Concrete instantiation of the decentralized contingency MPC framework on the discrete-time planar
double-integrator agent model from the simulation study, together with proofs that all standing
structural, invariance, regularity, coercivity, completion, recoverability, and multi-agent
initial-feasibility assumptions are jointly satisfied on genuine moving planar agents:

1. **Planar double-integrator state, input, and matrices**: `diPosVec`, `diVelVec`, `diState`,
   `diA`, `diB`, `diC`, and `diDynamics`, with component, vector-norm, linearity, and continuity
   identities (`diDynamics_eq_diState`, `norm_sq_eq_diPosVec_add_diVelVec`,
   `continuous_diDynamics`).
2. **Admissible sets, stopping radii, costs, and `diAgentCfg`**: `diAdmissibleStates`,
   `diAdmissibleInputs`, `diInputStoppingRadius`, `diSafeRadius` (with the comparison
   `diInputStoppingRadius_le_diSafeRadius`), quadratic stage/terminal/offset costs
   (`diNomStageCost`, `diNomTermCost`, `diContStageCost`, `diOffsetCost`), and `diAgentCfg`.
3. **Verification of all general framework assumptions**:
   - Exact equilibrium characterization (`diAgentCfg_isEquilibrium_iff`: `v = 0 ∧ u = 0` for
     `Ts ≠ 0`).
   - Position translation invariance (`diAgentCfg_isPositionInvariant` via `δ ↦ diState δ 0`).
   - Regularity and $\mathcal{K}_\infty$ coercivity (`diAgentCfg_hasRegularityAndCoercivity`).
   - Nominal completion (`diAgentCfg_hasNominalCompletion`).
4. **Braking contingency trajectories, recoverability, and local feasibility**: explicit discrete
   greedy-braking rollout (`diBrakePlan`), exact telescoping displacement bound, contingency
   recoverability (`diAgentCfg_isContingencyRecoverableAt_safeGen`), local FHOCP feasibility at
   arbitrary admissible states (`diAgentCfg_isLocallyFeasible_safeGen`), and stopped-state
   feasibility (`diAgentCfg_isFeasiblePlan_of_stopped`).
5. **Simulation parameters and two-agent joint witness**: paper numerical constants (`simTs`,
   `simBodyRadius`, `simVMax`, `simAMax`, `simNomHorizon`, `simContHorizon`, `simQs`, `simRs`,
   `simGamma`) and `diSim_twoAgent_joint_assumptions` exhibiting two genuinely moving, oppositely
   directed planar agents satisfying all assumptions jointly.

## Main declarations

- `Papers.arxiv_2605_10738.diPosVec`, `Papers.arxiv_2605_10738.diVelVec`,
  `Papers.arxiv_2605_10738.diState`, `Papers.arxiv_2605_10738.diA`,
  `Papers.arxiv_2605_10738.diB`, `Papers.arxiv_2605_10738.diC`,
  `Papers.arxiv_2605_10738.diDynamics`.
- `Papers.arxiv_2605_10738.diAdmissibleStates`,
  `Papers.arxiv_2605_10738.diAdmissibleInputs`,
  `Papers.arxiv_2605_10738.diInputStoppingRadius`,
  `Papers.arxiv_2605_10738.diSafeRadius`,
  `Papers.arxiv_2605_10738.diInputStoppingRadius_le_diSafeRadius`.
- `Papers.arxiv_2605_10738.diNomStageCost`, `Papers.arxiv_2605_10738.diNomTermCost`,
  `Papers.arxiv_2605_10738.diContStageCost`, `Papers.arxiv_2605_10738.diOffsetCost`,
  `Papers.arxiv_2605_10738.diAgentCfg`.
- `Papers.arxiv_2605_10738.diAgentCfg_isEquilibrium_iff`,
  `Papers.arxiv_2605_10738.diAgentCfg_isPositionInvariant`,
  `Papers.arxiv_2605_10738.diAgentCfg_hasRegularityAndCoercivity`,
  `Papers.arxiv_2605_10738.diAgentCfg_hasNominalCompletion`.
- `Papers.arxiv_2605_10738.diBrakePlan`,
  `Papers.arxiv_2605_10738.diAgentCfg_isContingencyRecoverableAt_safeGen`,
  `Papers.arxiv_2605_10738.diAgentCfg_isLocallyFeasible_safeGen`,
  `Papers.arxiv_2605_10738.diAgentCfg_isFeasiblePlan_of_stopped`,
  `Papers.arxiv_2605_10738.diSim_twoAgent_joint_assumptions`.

## Source correspondence

`autosam.tex`:
- Section 7.1 (`\label{subsec:sim_setup}`, lines 1161--1302): `diPosVec`, `diVelVec`, `diState`,
  `diA`, `diB`,
  `diC`, `diDynamics`, `diAdmissibleStates`, `diAdmissibleInputs`, `diInputStoppingRadius`,
  `diSafeRadius`, `diNomStageCost`, `diNomTermCost`, `diContStageCost`, `diOffsetCost`,
  `diAgentCfg`, `simTs`, `simBodyRadius`, `simVMax`, `simAMax`, `simNomHorizon`,
  `simContHorizon`, `simQs`, `simRs`, `simGamma`.
- Sections 2, 3, 6: verified concretely on `diAgentCfg` and `diSimAgentCfg` via
  `diAgentCfg_isPositionInvariant`, `diAgentCfg_hasRegularityAndCoercivity`,
  `diAgentCfg_hasNominalCompletion`, `diAgentCfg_isContingencyRecoverableAt_safeGen`, and
  `diSim_twoAgent_joint_assumptions`.

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set Topology PaperLib

namespace Papers.arxiv_2605_10738

noncomputable section

/-! ## 1. Planar Double-Integrator State, Input, and Dynamics -/

section DoubleIntegratorDynamics

/-- Position subvector $p \in \mathbb{R}^2$ extracted from a planar double-integrator state
$x = [p^\top, v^\top]^\top \in \mathbb{R}^4$. -/
def diPosVec (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1]

theorem diPosVec_def (x : EuclideanSpace ℝ (Fin 4)) :
    diPosVec x = WithLp.toLp 2 ![x 0, x 1] := rfl

@[simp, grind =]
theorem diPosVec_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 2) :
    diPosVec x i = ![x 0, x 1] i := rfl

@[simp] theorem diPosVec_zero : diPosVec 0 = 0 := by ext i; fin_cases i <;> rfl
theorem diPosVec_add (x y : EuclideanSpace ℝ (Fin 4)) :
    diPosVec (x + y) = diPosVec x + diPosVec y := by ext i; fin_cases i <;> rfl
theorem diPosVec_sub (x y : EuclideanSpace ℝ (Fin 4)) :
    diPosVec (x - y) = diPosVec x - diPosVec y := by ext i; fin_cases i <;> rfl
theorem diPosVec_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    diPosVec (c • x) = c • diPosVec x := by ext i; fin_cases i <;> rfl

/-- Velocity subvector $v \in \mathbb{R}^2$ extracted from a planar double-integrator state
$x = [p^\top, v^\top]^\top \in \mathbb{R}^4$. -/
def diVelVec (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 2, x 3]

theorem diVelVec_def (x : EuclideanSpace ℝ (Fin 4)) :
    diVelVec x = WithLp.toLp 2 ![x 2, x 3] := rfl

@[simp, grind =]
theorem diVelVec_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 2) :
    diVelVec x i = ![x 2, x 3] i := rfl

@[simp] theorem diVelVec_zero : diVelVec 0 = 0 := by ext i; fin_cases i <;> rfl
theorem diVelVec_add (x y : EuclideanSpace ℝ (Fin 4)) :
    diVelVec (x + y) = diVelVec x + diVelVec y := by ext i; fin_cases i <;> rfl
theorem diVelVec_sub (x y : EuclideanSpace ℝ (Fin 4)) :
    diVelVec (x - y) = diVelVec x - diVelVec y := by ext i; fin_cases i <;> rfl
theorem diVelVec_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    diVelVec (c • x) = c • diVelVec x := by ext i; fin_cases i <;> rfl

/-- Planar double-integrator state vector $[p^\top, v^\top]^\top \in \mathbb{R}^4$ built from
position $p \in \mathbb{R}^2$ and velocity $v \in \mathbb{R}^2$. -/
def diState (p v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![p 0, p 1, v 0, v 1]

theorem diState_def (p v : EuclideanSpace ℝ (Fin 2)) :
    diState p v = WithLp.toLp 2 ![p 0, p 1, v 0, v 1] := rfl

@[simp, grind =]
theorem diState_apply (p v : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    diState p v i = ![p 0, p 1, v 0, v 1] i := rfl

@[simp] theorem diState_zero : diState 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem diPosVec_diState (p v : EuclideanSpace ℝ (Fin 2)) : diPosVec (diState p v) = p := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem diVelVec_diState (p v : EuclideanSpace ℝ (Fin 2)) : diVelVec (diState p v) = v := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem diState_diPosVec_diVelVec (x : EuclideanSpace ℝ (Fin 4)) :
    diState (diPosVec x) (diVelVec x) = x := by
  ext i; fin_cases i <;> rfl

theorem diState_add (p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    diState (p₁ + p₂) (v₁ + v₂) = diState p₁ v₁ + diState p₂ v₂ := by
  ext i; fin_cases i <;> rfl

theorem diState_sub (p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    diState (p₁ - p₂) (v₁ - v₂) = diState p₁ v₁ - diState p₂ v₂ := by
  ext i; fin_cases i <;> rfl

theorem diState_smul (c : ℝ) (p v : EuclideanSpace ℝ (Fin 2)) :
    diState (c • p) (c • v) = c • diState p v := by
  ext i; fin_cases i <;> rfl

theorem diState_inj {p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin 2)} :
    diState p₁ v₁ = diState p₂ v₂ ↔ p₁ = p₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg diPosVec h, by simpa using congrArg diVelVec h⟩,
   fun ⟨hp, hv⟩ ↦ hp ▸ hv ▸ rfl⟩

/-- Euclidean norm squared decomposes orthogonally into position and velocity parts. -/
theorem norm_sq_eq_diPosVec_add_diVelVec (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = ‖diPosVec x‖ ^ 2 + ‖diVelVec x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_two, diPosVec_apply,
    diVelVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_sq_diState (p v : EuclideanSpace ℝ (Fin 2)) :
    ‖diState p v‖ ^ 2 = ‖p‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_sq_eq_diPosVec_add_diVelVec, diPosVec_diState, diVelVec_diState]

theorem diPosVec_norm_le (x : EuclideanSpace ℝ (Fin 4)) : ‖diPosVec x‖ ≤ ‖x‖ := by
  have hsq : ‖diPosVec x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_diPosVec_add_diVelVec]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (diPosVec x), norm_nonneg x]

theorem diVelVec_norm_le (x : EuclideanSpace ℝ (Fin 4)) : ‖diVelVec x‖ ≤ ‖x‖ := by
  have hsq : ‖diVelVec x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_diPosVec_add_diVelVec]; exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg (diVelVec x), norm_nonneg x]

theorem norm_diState_le (p v : EuclideanSpace ℝ (Fin 2)) : ‖diState p v‖ ≤ ‖p‖ + ‖v‖ := by
  have hsq : ‖diState p v‖ ^ 2 ≤ (‖p‖ + ‖v‖) ^ 2 := by
    rw [norm_sq_diState]; nlinarith [norm_nonneg p, norm_nonneg v]
  nlinarith [norm_nonneg (diState p v), norm_nonneg p, norm_nonneg v]

theorem continuous_diPosVec : Continuous diPosVec := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1

theorem continuous_diVelVec : Continuous diVelVec := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3

theorem continuous_diState :
    Continuous (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      diState q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd

/-- Discrete-time state transition matrix $A \in \mathbb{R}^{4 \times 4}$ for the planar double
integrator with sampling time `Ts`. -/
def diA (Ts : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, Ts, 0;
     0, 1, 0, Ts;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Discrete-time input matrix $B \in \mathbb{R}^{4 \times 2}$ for the planar double integrator
with sampling time `Ts`. -/
def diB (Ts : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![(1 / 2) * Ts ^ 2, 0;
     0, (1 / 2) * Ts ^ 2;
     Ts, 0;
     0, Ts]

/-- Position extraction matrix $C = [I_2 \ \ 0_2] \in \mathbb{R}^{2 \times 4}$. -/
def diC : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0]

/-- Discrete-time planar double-integrator dynamics $f(x, u) = A x + B u$. -/
def diDynamics (Ts : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Matrix.mulVec (diA Ts) x.ofLp + Matrix.mulVec (diB Ts) u.ofLp)

theorem diDynamics_def (Ts : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    diDynamics Ts x u =
      WithLp.toLp 2 (Matrix.mulVec (diA Ts) x.ofLp + Matrix.mulVec (diB Ts) u.ofLp) := rfl

/-- Applying `diC` extracts `diPosVec x`. -/
@[simp, grind =]
theorem diC_mulVec_eq_diPosVec (x : EuclideanSpace ℝ (Fin 4)) :
    WithLp.toLp 2 (Matrix.mulVec diC x.ofLp) = diPosVec x := by
  ext i
  fin_cases i <;>
    simp [diC, Matrix.mulVec, dotProduct, Fin.sum_univ_four, diPosVec_apply]

/-- Position update of `diDynamics`. -/
@[simp, grind =]
theorem diPosVec_diDynamics (Ts : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    diPosVec (diDynamics Ts x u) =
      diPosVec x + Ts • diVelVec x + ((1 / 2) * Ts ^ 2) • u := by
  ext i
  fin_cases i <;>
    simp [diPosVec_apply, diVelVec_apply, diDynamics, diA, diB, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two]

/-- Velocity update of `diDynamics`. -/
@[simp, grind =]
theorem diVelVec_diDynamics (Ts : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    diVelVec (diDynamics Ts x u) = diVelVec x + Ts • u := by
  ext i
  fin_cases i <;>
    simp [diVelVec_apply, diDynamics, diA, diB, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

/-- Closed-form decomposition of `diDynamics` into position and velocity components. -/
theorem diDynamics_eq_diState (Ts : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    diDynamics Ts x u =
      diState (diPosVec x + Ts • diVelVec x + ((1 / 2) * Ts ^ 2) • u) (diVelVec x + Ts • u) := by
  rw [← diState_diPosVec_diVelVec (diDynamics Ts x u), diPosVec_diDynamics, diVelVec_diDynamics]

/-- Linearity of `diDynamics` in `(x, u)` under differences. -/
theorem diDynamics_sub (Ts : ℝ) (x x' : EuclideanSpace ℝ (Fin 4))
    (u u' : EuclideanSpace ℝ (Fin 2)) :
    diDynamics Ts x u - diDynamics Ts x' u' = diDynamics Ts (x - x') (u - u') := by
  ext i
  fin_cases i <;>
    · simp [diDynamics, diA, diB, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      ring

/-- Continuity of `diDynamics Ts` on `EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_diDynamics (Ts : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
      diDynamics Ts p.1 p.2) := by
  have hfn : (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
      diDynamics Ts p.1 p.2) =
      fun p ↦ diState
        (diPosVec p.1 + Ts • diVelVec p.1 + ((1 / 2) * Ts ^ 2) • p.2)
        (diVelVec p.1 + Ts • p.2) := by
    ext p i; rw [diDynamics_eq_diState]
  rw [hfn]
  refine continuous_diState.comp (Continuous.prodMk ?_ ?_)
  · exact ((continuous_diPosVec.comp continuous_fst).add
      ((continuous_diVelVec.comp continuous_fst).const_smul Ts)).add
      (continuous_snd.const_smul ((1 / 2) * Ts ^ 2))
  · exact (continuous_diVelVec.comp continuous_fst).add (continuous_snd.const_smul Ts)

end DoubleIntegratorDynamics

/-! ## 2. Admissible Sets, Stopping Radii, Costs, and `AgentCfg` -/

section DoubleIntegratorConfig

/-- Admissible state set $\mathcal{X}(v_{\max}) = \{x \in \mathbb{R}^4 \mid \|v\| \le v_{\max}\}$.
-/
def diAdmissibleStates (vMax : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ‖diVelVec x‖ ≤ vMax}

theorem diAdmissibleStates_def (vMax : ℝ) :
    diAdmissibleStates vMax = {x | ‖diVelVec x‖ ≤ vMax} := rfl

@[simp, grind =]
theorem mem_diAdmissibleStates_iff {vMax : ℝ} {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ diAdmissibleStates vMax ↔ ‖diVelVec x‖ ≤ vMax := Iff.rfl

/-- Admissible input set $\mathcal{U}(a_{\max}) = \{u \in \mathbb{R}^2 \mid \|u\| \le a_{\max}\}$.
-/
def diAdmissibleInputs (aMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | ‖u‖ ≤ aMax}

theorem diAdmissibleInputs_def (aMax : ℝ) :
    diAdmissibleInputs aMax = {u | ‖u‖ ≤ aMax} := rfl

@[simp, grind =]
theorem mem_diAdmissibleInputs_iff {aMax : ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ diAdmissibleInputs aMax ↔ ‖u‖ ≤ aMax := Iff.rfl

/-- Input-dependent stopping radius
$\frac{1}{2} T_s^2 \|u\| + T_s \|v\| + \frac{\|v + T_s u\|^2}{2 a_{\max}} + r_i$. -/
def diInputStoppingRadius (Ts aMax r_i : ℝ) (v u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * Ts ^ 2 * ‖u‖ + Ts * ‖v‖ + ‖v + Ts • u‖ ^ 2 / (2 * aMax) + r_i

theorem diInputStoppingRadius_def (Ts aMax r_i : ℝ) (v u : EuclideanSpace ℝ (Fin 2)) :
    diInputStoppingRadius Ts aMax r_i v u =
      (1 / 2) * Ts ^ 2 * ‖u‖ + Ts * ‖v‖ + ‖v + Ts • u‖ ^ 2 / (2 * aMax) + r_i := rfl

/-- State-dependent conservative stopping radius obtained by bounding `‖u‖ ≤ aMax`:
$\frac{1}{2} T_s^2 a_{\max} + T_s \|v\| + \frac{(\|v\| + T_s a_{\max})^2}{2 a_{\max}} + r_i$. -/
def diSafeRadius (Ts aMax r_i : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * Ts ^ 2 * aMax + Ts * ‖v‖ + (‖v‖ + Ts * aMax) ^ 2 / (2 * aMax) + r_i

theorem diSafeRadius_def (Ts aMax r_i : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    diSafeRadius Ts aMax r_i v =
      (1 / 2) * Ts ^ 2 * aMax + Ts * ‖v‖ + (‖v‖ + Ts * aMax) ^ 2 / (2 * aMax) + r_i := rfl

/-- For any admissible input `‖u‖ ≤ aMax` with `0 ≤ Ts` and `0 < aMax`, `diInputStoppingRadius`
is bounded above by `diSafeRadius`. -/
theorem diInputStoppingRadius_le_diSafeRadius {Ts aMax r_i : ℝ} (hTs : 0 ≤ Ts) (haMax : 0 < aMax)
    {v u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ aMax) :
    diInputStoppingRadius Ts aMax r_i v u ≤ diSafeRadius Ts aMax r_i v := by
  unfold diInputStoppingRadius diSafeRadius
  have h1 : (1 / 2) * Ts ^ 2 * ‖u‖ ≤ (1 / 2) * Ts ^ 2 * aMax :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have hnorm : ‖v + Ts • u‖ ≤ ‖v‖ + Ts * aMax := by
    calc ‖v + Ts • u‖ ≤ ‖v‖ + ‖Ts • u‖ := norm_add_le v (Ts • u)
      _ = ‖v‖ + Ts * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hTs]
      _ ≤ ‖v‖ + Ts * aMax := by gcongr
  have h2 : ‖v + Ts • u‖ ^ 2 / (2 * aMax) ≤ (‖v‖ + Ts * aMax) ^ 2 / (2 * aMax) := by gcongr
  linarith

/-- Expanded quadratic identity for `diSafeRadius`. -/
theorem diSafeRadius_eq_expanded {Ts aMax r_i : ℝ} (haMax : aMax ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    diSafeRadius Ts aMax r_i v =
      Ts ^ 2 * aMax + 2 * Ts * ‖v‖ + ‖v‖ ^ 2 / (2 * aMax) + r_i := by
  unfold diSafeRadius
  field_simp [haMax]
  ring

theorem diSafeRadius_nonneg {Ts aMax r_i : ℝ} (hTs : 0 ≤ Ts) (haMax : 0 < aMax)
    (hr : 0 ≤ r_i) (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ diSafeRadius Ts aMax r_i v := by
  unfold diSafeRadius
  positivity

/-- Nominal stage cost $\ell^{\mathrm{n}}(x, u) = \|p - p^{\mathrm{ref}}\|^2 + \|v\|^2 + \|u\|^2$.
-/
def diNomStageCost (pRef : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖diPosVec x - pRef‖ ^ 2 + ‖diVelVec x‖ ^ 2 + ‖u‖ ^ 2

theorem diNomStageCost_def (pRef : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    diNomStageCost pRef x u = ‖diPosVec x - pRef‖ ^ 2 + ‖diVelVec x‖ ^ 2 + ‖u‖ ^ 2 := rfl

/-- Nominal terminal tracking cost
$V^{\mathrm{n}}(x, x^{\mathrm{ref}}) = \|p - p^{\mathrm{ref}}\|^2$. -/
def diNomTermCost (x xRef : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ‖diPosVec x - diPosVec xRef‖ ^ 2

theorem diNomTermCost_def (x xRef : EuclideanSpace ℝ (Fin 4)) :
    diNomTermCost x xRef = ‖diPosVec x - diPosVec xRef‖ ^ 2 := rfl

/-- Contingency stage cost $\ell^{\mathrm{c}}(e, \delta u) = q_s \|e\|^2 + r_s \|\delta u\|^2$.
-/
def diContStageCost (qs rs : ℝ) (e : EuclideanSpace ℝ (Fin 4))
    (du : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  qs * ‖e‖ ^ 2 + rs * ‖du‖ ^ 2

theorem diContStageCost_def (qs rs : ℝ) (e : EuclideanSpace ℝ (Fin 4))
    (du : EuclideanSpace ℝ (Fin 2)) :
    diContStageCost qs rs e du = qs * ‖e‖ ^ 2 + rs * ‖du‖ ^ 2 := rfl

/-- Contingency equilibrium offset cost $V^{\mathrm{c}}(\bar x, x^{\mathrm{ref}}) =
\|\bar x - x^{\mathrm{ref}}\|^2$. -/
def diOffsetCost (x xRef : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ‖x - xRef‖ ^ 2

theorem diOffsetCost_def (x xRef : EuclideanSpace ℝ (Fin 4)) :
    diOffsetCost x xRef = ‖x - xRef‖ ^ 2 := rfl

/-- Complete `AgentCfg 2` instance for the planar discrete-time double integrator with sampling
time `Ts`, input bound `aMax`, body radius `r_i`, horizons `Nn` and `Nc`, contingency weights `qs`
and `rs`, equilibrium offset weight `gamma`, target position `pRef`, and obstacle function `hObs`.
-/
def diAgentCfg (Ts aMax r_i : ℝ) (Nn Nc : ℕ) (qs rs gamma : ℝ)
    (pRef : EuclideanSpace ℝ (Fin 2))
    (hObs : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1) : AgentCfg 2 where
  stateDim := 4
  inputDim := 2
  dynamics := diDynamics Ts
  posMatrix := diC
  bodyRadius := r_i
  nomHorizon := Nn
  contHorizon := Nc
  safeGen := fun x ↦ ⟨diPosVec x, diSafeRadius Ts aMax r_i (diVelVec x)⟩
  obstacleFun := hObs
  nomStageCost := diNomStageCost pRef
  nomTermCost := diNomTermCost
  contStageCost := diContStageCost qs rs
  offsetCost := diOffsetCost
  gamma := gamma
  refState := diState pRef 0

@[simp, grind =]
theorem diAgentCfg_pos_eq (Ts aMax r_i : ℝ) (Nn Nc : ℕ) (qs rs gamma : ℝ)
    (pRef : EuclideanSpace ℝ (Fin 2)) (hObs : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs).pos x = diPosVec x :=
  diC_mulVec_eq_diPosVec x

@[simp, grind =]
theorem diAgentCfg_refPos_eq (Ts aMax r_i : ℝ) (Nn Nc : ℕ) (qs rs gamma : ℝ)
    (pRef : EuclideanSpace ℝ (Fin 2)) (hObs : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs).refPos = pRef := by
  change (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs).pos (diState pRef 0) = pRef
  rw [diAgentCfg_pos_eq, diPosVec_diState]

end DoubleIntegratorConfig

/-! ## 3. Verification of General Framework Assumptions -/

section FrameworkAssumptions

/-- For any nonzero sampling time `Ts ≠ 0`, an equilibrium pair `(x, u)` of `diAgentCfg` is
precisely a stopped state-input pair with zero velocity and zero acceleration. -/
theorem diAgentCfg_isEquilibrium_iff {Ts : ℝ} (hTs : Ts ≠ 0) (aMax r_i : ℝ) (Nn Nc : ℕ)
    (qs rs gamma : ℝ) (pRef : EuclideanSpace ℝ (Fin 2))
    (hObs : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    IsEquilibrium (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs) x u ↔
      diVelVec x = 0 ∧ u = 0 := by
  change x = diDynamics Ts x u ↔ diVelVec x = 0 ∧ u = 0
  constructor
  · intro h
    have hv : diVelVec x = diVelVec x + Ts • u := by
      simpa only [diVelVec_diDynamics] using congrArg diVelVec h
    have hTu : Ts • u = 0 := by
      have := congrArg (· - diVelVec x) hv
      simpa only [sub_self, add_sub_cancel_left] using this.symm
    have hu : u = 0 := (smul_eq_zero.mp hTu).resolve_left hTs
    subst hu
    have hp : diPosVec x = diPosVec x + Ts • diVelVec x := by
      have := congrArg diPosVec h
      simpa only [diPosVec_diDynamics, smul_zero, add_zero] using this
    have hTv : Ts • diVelVec x = 0 := by
      have := congrArg (· - diPosVec x) hp
      simpa only [sub_self, add_sub_cancel_left] using this.symm
    exact ⟨(smul_eq_zero.mp hTv).resolve_left hTs, rfl⟩
  · rintro ⟨hv, hu⟩
    apply (diState_diPosVec_diVelVec x).symm.trans
    rw [diDynamics_eq_diState, hv, hu]
    simp only [smul_zero, add_zero]

/-- Translation invariance (`IsPositionInvariant`) of `diAgentCfg` via `δ ↦ diState δ 0`. -/
theorem diAgentCfg_isPositionInvariant (Ts aMax r_i : ℝ) (Nn Nc : ℕ)
    (qs rs gamma : ℝ) (pRef : EuclideanSpace ℝ (Fin 2))
    (hObs : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 4))) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPositionInvariant (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs) X U := by
  dsimp only [diAgentCfg]
  rw [isPositionInvariant_def]
  refine ⟨fun δ ↦ diState δ 0, fun δ ↦ ?_, fun x _ u _ δ ↦ ?_⟩
  · simp [AgentCfg.pos_def]
  · change diDynamics Ts (x + diState δ 0) u = diDynamics Ts x u + diState δ 0
    rw [diDynamics_eq_diState, diDynamics_eq_diState, diPosVec_add, diVelVec_add, diPosVec_diState,
      diVelVec_diState, add_zero, ← diState_add]
    congr 1
    · abel
    · simp

/-- Regularity and $\mathcal{K}_\infty$ coercivity (`HasRegularityAndCoercivity`) of `diAgentCfg`
for any positive contingency weights `0 < qs` and `0 < rs`, any sampling time `Ts`, and arbitrary
admissible sets `X` and `U`. -/
theorem diAgentCfg_hasRegularityAndCoercivity {Ts aMax r_i : ℝ} (Nn Nc : ℕ)
    {qs rs : ℝ} (hqs : 0 < qs) (hrs : 0 < rs) (gamma : ℝ) (pRef : EuclideanSpace ℝ (Fin 2))
    (hObs : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 4))) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    HasRegularityAndCoercivity (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs) X U := by
  dsimp only [diAgentCfg]
  rw [hasRegularityAndCoercivity_def]
  refine ⟨(continuous_diDynamics Ts).continuousOn, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ((continuous_const.mul (continuous_fst.norm.pow 2)).add
      (continuous_const.mul (continuous_snd.norm.pow 2))).continuousOn
  · intro e δu; change 0 ≤ qs * ‖e‖ ^ 2 + rs * ‖δu‖ ^ 2; positivity
  · exact ((continuous_fst.sub continuous_snd).norm.pow 2).continuousOn
  · intro x x'; change 0 ≤ ‖x - x'‖ ^ 2; exact sq_nonneg _
  · let C : ℝ := 3 + 2 * |Ts| + (1 / 2) * Ts ^ 2
    have hC : 0 < C := by positivity
    refine ⟨fun r ↦ C * r, ODE.isClassKInf_mul_left hC, fun x _ u _ x' _ u' _ ↦ ?_⟩
    rw [dist_eq_norm, diDynamics_sub, diDynamics_eq_diState]
    set dx := x - x'
    set du := u - u'
    set n2 := ‖WithLp.toLp 2 (dx, du)‖
    have hn2_sq : n2 ^ 2 = ‖dx‖ ^ 2 + ‖du‖ ^ 2 := by
      simpa only [n2, WithLp.toLp_fst, WithLp.toLp_snd] using
        WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (dx, du))
    have hdx : ‖dx‖ ≤ n2 := by
      have hsq : ‖dx‖ ^ 2 ≤ n2 ^ 2 := by rw [hn2_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
      nlinarith [norm_nonneg dx, norm_nonneg (WithLp.toLp 2 (dx, du))]
    have hdu : ‖du‖ ≤ n2 := by
      have hsq : ‖du‖ ^ 2 ≤ n2 ^ 2 := by rw [hn2_sq]; exact le_add_of_nonneg_left (sq_nonneg _)
      nlinarith [norm_nonneg du, norm_nonneg (WithLp.toLp 2 (dx, du))]
    have hp_le : ‖diPosVec dx + Ts • diVelVec dx + ((1 / 2) * Ts ^ 2) • du‖ ≤
        (1 + |Ts| + (1 / 2) * Ts ^ 2) * n2 := by
      calc ‖diPosVec dx + Ts • diVelVec dx + ((1 / 2) * Ts ^ 2) • du‖
          ≤ ‖diPosVec dx + Ts • diVelVec dx‖ + ‖((1 / 2) * Ts ^ 2) • du‖ := norm_add_le _ _
        _ ≤ (‖diPosVec dx‖ + ‖Ts • diVelVec dx‖) + ‖((1 / 2) * Ts ^ 2) • du‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖diPosVec dx‖ + |Ts| * ‖diVelVec dx‖ + ((1 / 2) * Ts ^ 2) * ‖du‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2) * Ts ^ 2)]
        _ ≤ n2 + |Ts| * n2 + ((1 / 2) * Ts ^ 2) * n2 := by
            have hp0 := (diPosVec_norm_le dx).trans hdx
            have hv0 := (diVelVec_norm_le dx).trans hdx
            gcongr
        _ = (1 + |Ts| + (1 / 2) * Ts ^ 2) * n2 := by ring
    have hv_le : ‖diVelVec dx + Ts • du‖ ≤ (1 + |Ts|) * n2 := by
      calc ‖diVelVec dx + Ts • du‖ ≤ ‖diVelVec dx‖ + ‖Ts • du‖ := norm_add_le _ _
        _ = ‖diVelVec dx‖ + |Ts| * ‖du‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ n2 + |Ts| * n2 := by
            have hv0 := (diVelVec_norm_le dx).trans hdx
            gcongr
        _ = (1 + |Ts|) * n2 := by ring
    calc ‖diState (diPosVec dx + Ts • diVelVec dx + ((1 / 2) * Ts ^ 2) • du)
          (diVelVec dx + Ts • du)‖
        ≤ ‖diPosVec dx + Ts • diVelVec dx + ((1 / 2) * Ts ^ 2) • du‖ +
          ‖diVelVec dx + Ts • du‖ := norm_diState_le _ _
      _ ≤ (1 + |Ts| + (1 / 2) * Ts ^ 2) * n2 + (1 + |Ts|) * n2 := add_le_add hp_le hv_le
      _ ≤ C * n2 := by
          have hn0 : 0 ≤ n2 := norm_nonneg _
          dsimp only [C]
          nlinarith
  · refine ⟨fun r ↦ min qs rs * r ^ 2, fun r ↦ max qs rs * r ^ 2,
      (ODE.isClassKInf_pow two_ne_zero).const_mul (lt_min hqs hrs),
      (ODE.isClassKInf_pow two_ne_zero).const_mul (lt_max_of_lt_left hqs),
      fun x _ u _ x' _ u' _ ↦ ?_⟩
    change min qs rs * ‖WithLp.toLp 2 (x - x', u - u')‖ ^ 2 ≤
        qs * ‖x - x'‖ ^ 2 + rs * ‖u - u'‖ ^ 2 ∧
      qs * ‖x - x'‖ ^ 2 + rs * ‖u - u'‖ ^ 2 ≤
        max qs rs * ‖WithLp.toLp 2 (x - x', u - u')‖ ^ 2
    have hsq : ‖WithLp.toLp 2 (x - x', u - u')‖ ^ 2 = ‖x - x'‖ ^ 2 + ‖u - u'‖ ^ 2 := by
      simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using
        WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x - x', u - u'))
    rw [hsq]
    constructor
    · nlinarith [min_le_left qs rs, min_le_right qs rs, sq_nonneg ‖x - x'‖, sq_nonneg ‖u - u'‖]
    · nlinarith [le_max_left qs rs, le_max_right qs rs, sq_nonneg ‖x - x'‖, sq_nonneg ‖u - u'‖]
  · refine ⟨fun r ↦ r ^ 2, fun r ↦ r ^ 2,
      ODE.isClassKInf_pow two_ne_zero, ODE.isClassKInf_pow two_ne_zero, fun xBar _ ↦ ?_⟩
    change dist xBar (diState pRef 0) ^ 2 ≤ ‖xBar - diState pRef 0‖ ^ 2 ∧
      ‖xBar - diState pRef 0‖ ^ 2 ≤ dist xBar (diState pRef 0) ^ 2
    rw [dist_eq_norm]
    exact ⟨le_rfl, le_rfl⟩

private lemma hasNominalCompletion_any {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim))) :
    HasNominalCompletion A X U := by
  intro hNc x S Jhat c hc hcost
  let p : MpcPlan A :=
    { xNom := fun k ↦ if hk : k.val ≤ A.contHorizon
        then c.xCont ⟨k.val, Nat.lt_succ_of_le hk⟩
        else c.xBar
      uNom := fun k ↦ if hk : k.val < A.contHorizon
        then c.uCont ⟨k.val, hk⟩
        else c.uBar
      cont := c }
  refine ⟨p, rfl, hNc, fun _ ↦ ⟨?_, ?_, ?_, ?_⟩, hc, hcost⟩
  · dsimp only [p]
    rw [dite_eq_left (by simp only [Fin.val_zero, Nat.zero_le])]
    exact hc.1
  · intro _
    dsimp only [p]
    rw [dite_eq_left (by simpa only [Fin.val_zero] using hNc)]
  · intro k
    dsimp only [p]
    by_cases hk : k.val < A.contHorizon
    · have hk1 : k.succ.val ≤ A.contHorizon := by simpa [Fin.val_succ] using hk
      have hk0 : k.castSucc.val ≤ A.contHorizon := by
        simpa [Fin.val_castSucc] using hk.le
      rw [dite_eq_left hk1, dite_eq_left hk0, dite_eq_left hk]
      exact hc.2.1 ⟨k.val, hk⟩
    · have hk1 : ¬ k.succ.val ≤ A.contHorizon := by simp only [Fin.val_succ]; omega
      rw [dite_eq_right hk1, dite_eq_right hk]
      by_cases hkeq : k.val = A.contHorizon
      · have hk0 : k.castSucc.val ≤ A.contHorizon := by
          simp only [Fin.val_castSucc]; omega
        rw [dite_eq_left hk0]
        have hidx : (⟨k.castSucc.val, Nat.lt_succ_of_le hk0⟩ : Fin (A.contHorizon + 1)) =
            Fin.last A.contHorizon := Fin.ext (by simp [hkeq])
        rw [hidx, hc.2.2.2.2.1]
        exact hc.2.2.2.2.2.1.2.2
      · have hk0 : ¬ k.castSucc.val ≤ A.contHorizon := by
          simp only [Fin.val_castSucc]; omega
        rw [dite_eq_right hk0]
        exact hc.2.2.2.2.2.1.2.2
  · intro k
    dsimp only [p]
    by_cases hk : k.val < A.contHorizon
    · have hk1 : k.succ.val ≤ A.contHorizon := by simpa [Fin.val_succ] using hk
      rw [dite_eq_left hk1, dite_eq_left hk]
      exact hc.2.2.1 ⟨k.val, hk⟩
    · have hk1 : ¬ k.succ.val ≤ A.contHorizon := by simp only [Fin.val_succ]; omega
      rw [dite_eq_right hk1, dite_eq_right hk]
      exact ⟨hc.2.2.2.2.2.1.1, hc.2.2.2.2.2.1.2.1⟩

/-- Nominal completion (`HasNominalCompletion`) holds unconditionally for `diAgentCfg`: any feasible
contingency plan `c` extends to a feasible nominal trajectory by copying `c` up to `contHorizon`
and holding the terminal equilibrium `(c.xBar, c.uBar)` thereafter. -/
theorem diAgentCfg_hasNominalCompletion (Ts aMax r_i : ℝ) (Nn Nc : ℕ)
    (qs rs gamma : ℝ) (pRef : EuclideanSpace ℝ (Fin 2))
    (hObs : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 4))) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    HasNominalCompletion (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs) X U :=
  hasNominalCompletion_any (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs) X U

end FrameworkAssumptions

/-! ## 4. Discrete Greedy-Braking Contingency Plan, Recoverability, and Local Feasibility -/

section BrakingAndFeasibility

/-- Monotone discrete braking speed profile $s_k = \max(\|v_0\| - k a_{\max} T_s, 0)$. -/
def diBrakeSpeed (Ts aMax : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  max (‖v₀‖ - (k : ℝ) * (aMax * Ts)) 0

/-- Unit direction vector of `v₀`, or `0` if `v₀ = 0`. -/
def diBrakeDir (v₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if v₀ = 0 then 0 else (‖v₀‖⁻¹) • v₀

/-- Discrete greedy-braking acceleration input sequence starting from initial velocity `v₀`. -/
def diBrakeInput (Ts aMax : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  -((diBrakeSpeed Ts aMax v₀ k - diBrakeSpeed Ts aMax v₀ (k + 1)) / Ts) • diBrakeDir v₀

private lemma diBrakeDir_norm_le (v₀ : EuclideanSpace ℝ (Fin 2)) : ‖diBrakeDir v₀‖ ≤ 1 := by
  unfold diBrakeDir
  split_ifs with hv
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma norm_smul_diBrakeDir (v₀ : EuclideanSpace ℝ (Fin 2)) :
    ‖v₀‖ • diBrakeDir v₀ = v₀ := by
  unfold diBrakeDir
  split_ifs with hv
  · simp [hv]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

private lemma diBrakeSpeed_nonneg (Ts aMax : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    0 ≤ diBrakeSpeed Ts aMax v₀ k := le_max_right _ _

private lemma diBrakeSpeed_le_init {Ts aMax : ℝ} (hTs : 0 ≤ Ts) (haMax : 0 ≤ aMax)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    diBrakeSpeed Ts aMax v₀ k ≤ ‖v₀‖ := by
  unfold diBrakeSpeed
  refine max_le ?_ (norm_nonneg v₀)
  have : 0 ≤ (k : ℝ) * (aMax * Ts) := by positivity
  linarith

private lemma diBrakeSpeed_step_bounds {Ts aMax : ℝ} (hTs : 0 ≤ Ts) (haMax : 0 ≤ aMax)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    0 ≤ diBrakeSpeed Ts aMax v₀ k - diBrakeSpeed Ts aMax v₀ (k + 1) ∧
      diBrakeSpeed Ts aMax v₀ k - diBrakeSpeed Ts aMax v₀ (k + 1) ≤ aMax * Ts := by
  unfold diBrakeSpeed
  push_cast
  have hΔ : 0 ≤ aMax * Ts := mul_nonneg haMax hTs
  have hsub : ‖v₀‖ - ((k : ℝ) + 1) * (aMax * Ts) =
      ‖v₀‖ - (k : ℝ) * (aMax * Ts) - aMax * Ts := by ring
  rw [hsub]
  rcases le_or_gt (‖v₀‖ - (k : ℝ) * (aMax * Ts)) 0 with h1 | h1
  · have h2 : ‖v₀‖ - (k : ℝ) * (aMax * Ts) - aMax * Ts ≤ 0 := by linarith
    rw [max_eq_right h1, max_eq_right h2, sub_self]; exact ⟨le_rfl, hΔ⟩
  · rcases le_or_gt (‖v₀‖ - (k : ℝ) * (aMax * Ts) - aMax * Ts) 0 with h2 | h2
    · rw [max_eq_left h1.le, max_eq_right h2, sub_zero]; exact ⟨h1.le, by linarith⟩
    · rw [max_eq_left h1.le, max_eq_left h2.le]; exact ⟨by linarith, by linarith⟩

private lemma diBrakeSpeed_eq_zero_of_ge {Ts aMax : ℝ} (hTs : 0 < Ts) (haMax : 0 < aMax)
    {v₀ : EuclideanSpace ℝ (Fin 2)} {vMax : ℝ} (hv : ‖v₀‖ ≤ vMax)
    {k : ℕ} (hk : ⌈vMax / (aMax * Ts)⌉₊ ≤ k) :
    diBrakeSpeed Ts aMax v₀ k = 0 := by
  unfold diBrakeSpeed
  refine max_eq_right ?_
  have h1 : vMax / (aMax * Ts) ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have h2 : vMax ≤ (k : ℝ) * (aMax * Ts) := (div_le_iff₀ (mul_pos haMax hTs)).mp h1
  linarith

private lemma diBrakeInput_norm_le {Ts aMax : ℝ} (hTs : 0 < Ts) (haMax : 0 < aMax)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖diBrakeInput Ts aMax v₀ k‖ ≤ aMax := by
  unfold diBrakeInput
  have hb := diBrakeSpeed_step_bounds hTs.le haMax.le v₀ k
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hb.1 hTs.le)]
  calc ((diBrakeSpeed Ts aMax v₀ k - diBrakeSpeed Ts aMax v₀ (k + 1)) / Ts) * ‖diBrakeDir v₀‖
      ≤ ((aMax * Ts) / Ts) * 1 := by gcongr; exacts [hb.2, diBrakeDir_norm_le v₀]
    _ = aMax := by rw [mul_div_cancel_right₀ _ hTs.ne', mul_one]

private lemma diBrakeRollout_vel {Ts aMax : ℝ} (hTs : 0 < Ts)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (k : ℕ) :
    diVelVec (Dynamics.stateRollout (fun _ ↦ diDynamics Ts) x₀
      (diBrakeInput Ts aMax (diVelVec x₀)) k) =
      diBrakeSpeed Ts aMax (diVelVec x₀) k • diBrakeDir (diVelVec x₀) := by
  induction k with
  | zero =>
    change diVelVec x₀ = max (‖diVelVec x₀‖ - (0 : ℕ) * (aMax * Ts)) 0 • diBrakeDir (diVelVec x₀)
    simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_left (norm_nonneg (diVelVec x₀))]
    exact (norm_smul_diBrakeDir (diVelVec x₀)).symm
  | succ k ih =>
    rw [Dynamics.stateRollout_succ, diVelVec_diDynamics, ih]
    unfold diBrakeInput
    rw [smul_smul, ← add_smul]
    congr 1; field_simp [hTs.ne']; ring

private lemma diBrakeRollout_pos_step {Ts aMax : ℝ} (hTs : 0 < Ts)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (j : ℕ) :
    diPosVec (Dynamics.stateRollout (fun _ ↦ diDynamics Ts) x₀
        (diBrakeInput Ts aMax (diVelVec x₀)) (j + 1)) -
      diPosVec (Dynamics.stateRollout (fun _ ↦ diDynamics Ts) x₀
        (diBrakeInput Ts aMax (diVelVec x₀)) j) =
      (Ts * (diBrakeSpeed Ts aMax (diVelVec x₀) j +
        diBrakeSpeed Ts aMax (diVelVec x₀) (j + 1)) / 2) • diBrakeDir (diVelVec x₀) := by
  rw [Dynamics.stateRollout_succ, diPosVec_diDynamics, diBrakeRollout_vel hTs]
  unfold diBrakeInput
  rw [add_assoc, add_sub_cancel_left, smul_smul, smul_smul, ← add_smul]
  congr 1; field_simp [hTs.ne']; ring

private lemma diBrakeRollout_pos_diff {Ts aMax : ℝ} (hTs : 0 < Ts)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (k n : ℕ) :
    diPosVec (Dynamics.stateRollout (fun _ ↦ diDynamics Ts) x₀
        (diBrakeInput Ts aMax (diVelVec x₀)) (k + n)) -
      diPosVec (Dynamics.stateRollout (fun _ ↦ diDynamics Ts) x₀
        (diBrakeInput Ts aMax (diVelVec x₀)) k) =
      (∑ j ∈ Finset.range n,
        Ts * (diBrakeSpeed Ts aMax (diVelVec x₀) (k + j) +
          diBrakeSpeed Ts aMax (diVelVec x₀) (k + j + 1)) / 2) •
        diBrakeDir (diVelVec x₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_smul, ← ih, ← Nat.add_assoc,
      ← diBrakeRollout_pos_step hTs x₀ (k + n)]
    abel

private lemma diBrakeSpeed_sum_le {Ts aMax : ℝ} (hTs : 0 < Ts) (haMax : 0 < aMax)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (k n : ℕ) :
    (∑ j ∈ Finset.range n,
      Ts * (diBrakeSpeed Ts aMax v₀ (k + j) + diBrakeSpeed Ts aMax v₀ (k + j + 1)) / 2) ≤
      diBrakeSpeed Ts aMax v₀ k ^ 2 / (2 * aMax) -
        diBrakeSpeed Ts aMax v₀ (k + n) ^ 2 / (2 * aMax) + (1 / 2) * Ts ^ 2 * aMax := by
  induction n generalizing k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, sub_self, zero_add]
    positivity
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hsplit : ∀ j ∈ Finset.range n,
        Ts * (diBrakeSpeed Ts aMax v₀ (k + (j + 1)) +
          diBrakeSpeed Ts aMax v₀ (k + (j + 1) + 1)) / 2 =
        Ts * (diBrakeSpeed Ts aMax v₀ ((k + 1) + j) +
          diBrakeSpeed Ts aMax v₀ ((k + 1) + j + 1)) / 2 := by
      intro j _; simp only [Nat.add_assoc, Nat.add_comm 1 j]
    rw [Finset.sum_congr rfl hsplit]
    simp only [Nat.add_zero]
    by_cases hstep : aMax * Ts ≤ diBrakeSpeed Ts aMax v₀ k
    · have hpos : 0 < ‖v₀‖ - (k : ℝ) * (aMax * Ts) := by
        rcases le_or_gt (‖v₀‖ - (k : ℝ) * (aMax * Ts)) 0 with hle | hlt
        · unfold diBrakeSpeed at hstep
          rw [max_eq_right hle] at hstep
          linarith [mul_pos haMax hTs]
        · exact hlt
      have hk0 : diBrakeSpeed Ts aMax v₀ k = ‖v₀‖ - (k : ℝ) * (aMax * Ts) := by
        unfold diBrakeSpeed; exact max_eq_left hpos.le
      have hk1 : diBrakeSpeed Ts aMax v₀ (k + 1) = diBrakeSpeed Ts aMax v₀ k - aMax * Ts := by
        have h2 : 0 ≤ ‖v₀‖ - ((k + 1 : ℕ) : ℝ) * (aMax * Ts) := by
          push_cast; linarith
        unfold diBrakeSpeed at hk0 ⊢
        rw [max_eq_left h2, hk0]
        push_cast; ring
      have hexact :
          Ts * (diBrakeSpeed Ts aMax v₀ k + diBrakeSpeed Ts aMax v₀ (k + 1)) / 2 =
            diBrakeSpeed Ts aMax v₀ k ^ 2 / (2 * aMax) -
              diBrakeSpeed Ts aMax v₀ (k + 1) ^ 2 / (2 * aMax) := by
        rw [hk1]; field_simp [haMax.ne']; ring
      have htail := ih (k + 1)
      have hkn : k + 1 + n = k + (n + 1) := by omega
      rw [hkn] at htail
      linarith
    · have hlt : diBrakeSpeed Ts aMax v₀ k < aMax * Ts := lt_of_not_ge hstep
      have hzero : ∀ m : ℕ, k + 1 ≤ m → diBrakeSpeed Ts aMax v₀ m = 0 := by
        intro m hm
        unfold diBrakeSpeed
        refine max_eq_right ?_
        have hk_le : ‖v₀‖ - (k : ℝ) * (aMax * Ts) < aMax * Ts := by
          unfold diBrakeSpeed at hlt; exact lt_of_le_of_lt (le_max_left _ _) hlt
        have hm_cast : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
        have hΔ : 0 ≤ aMax * Ts := mul_nonneg haMax.le hTs.le
        nlinarith
      have htail_zero :
          (∑ j ∈ Finset.range n,
            Ts * (diBrakeSpeed Ts aMax v₀ ((k + 1) + j) +
              diBrakeSpeed Ts aMax v₀ ((k + 1) + j + 1)) / 2) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hzero (k + 1 + j) (by omega), hzero (k + 1 + j + 1) (by omega), add_zero, mul_zero,
          zero_div]
      rw [htail_zero, zero_add, hzero (k + 1) (by omega), hzero (k + (n + 1)) (by omega)]
      simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        sub_zero]
      have hsk_nonneg : 0 ≤ diBrakeSpeed Ts aMax v₀ k := diBrakeSpeed_nonneg Ts aMax v₀ k
      have hlast : Ts * diBrakeSpeed Ts aMax v₀ k / 2 ≤ (1 / 2) * Ts ^ 2 * aMax := by
        nlinarith [hTs.le, hlt.le]
      have hsq : 0 ≤ diBrakeSpeed Ts aMax v₀ k ^ 2 / (2 * aMax) := by positivity
      linarith

/-- Concrete discrete greedy-braking `ContPlan` from an admissible state `x₀` to a stopped
equilibrium. -/
def diBrakePlan (Ts aMax r_i : ℝ) (Nn Nc : ℕ) (qs rs gamma : ℝ)
    (pRef : EuclideanSpace ℝ (Fin 2)) (hObs : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) :
    ContPlan (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs) :=
  let rollout := Dynamics.stateRollout (fun _ ↦ diDynamics Ts) x₀
    (diBrakeInput Ts aMax (diVelVec x₀))
  { xCont := fun k ↦ rollout k.val
    uCont := fun k ↦ diBrakeInput Ts aMax (diVelVec x₀) k.val
    xBar := diState (diPosVec (rollout Nc)) 0
    uBar := 0 }

private lemma diBrakeRollout_tail_dist {Ts aMax r_i : ℝ} (hTs : 0 < Ts) (haMax : 0 < aMax)
    (x₀ : EuclideanSpace ℝ (Fin 4)) {k l : ℕ} (hkl : k ≤ l) :
    let rollout := Dynamics.stateRollout (fun _ ↦ diDynamics Ts) x₀
      (diBrakeInput Ts aMax (diVelVec x₀))
    dist (diPosVec (rollout l)) (diPosVec (rollout k)) ≤
      diSafeRadius Ts aMax r_i (diVelVec (rollout k)) - r_i := by
  intro rollout
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [dist_eq_norm, diBrakeRollout_pos_diff hTs x₀ k n, norm_smul]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range n,
      Ts * (diBrakeSpeed Ts aMax (diVelVec x₀) (k + j) +
        diBrakeSpeed Ts aMax (diVelVec x₀) (k + j + 1)) / 2 := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have h1 := diBrakeSpeed_nonneg Ts aMax (diVelVec x₀) (k + j)
    have h2 := diBrakeSpeed_nonneg Ts aMax (diVelVec x₀) (k + j + 1)
    positivity
  rw [Real.norm_of_nonneg hsum_nonneg]
  have h1 := mul_le_of_le_one_right hsum_nonneg (diBrakeDir_norm_le (diVelVec x₀))
  have h2 := diBrakeSpeed_sum_le hTs haMax (diVelVec x₀) k n
  have hsn_nonneg : 0 ≤ diBrakeSpeed Ts aMax (diVelVec x₀) (k + n) ^ 2 / (2 * aMax) := by
    positivity
  have hspeed_eq : ‖diVelVec (rollout k)‖ = diBrakeSpeed Ts aMax (diVelVec x₀) k := by
    rw [diBrakeRollout_vel hTs x₀ k, norm_smul,
      Real.norm_of_nonneg (diBrakeSpeed_nonneg Ts aMax _ k)]
    by_cases hv0 : diVelVec x₀ = 0
    · have hk0 : diBrakeSpeed Ts aMax (diVelVec x₀) k = 0 := by
        unfold diBrakeSpeed
        rw [hv0, norm_zero, zero_sub, max_eq_right]
        exact neg_nonpos.mpr (by positivity)
      simp [hk0]
    · have he1 : ‖diBrakeDir (diVelVec x₀)‖ = 1 := by
        unfold diBrakeDir
        rw [ite_eq_right hv0, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      rw [he1, mul_one]
  rw [diSafeRadius_eq_expanded haMax.ne', hspeed_eq]
  have hsk_nonneg : 0 ≤ diBrakeSpeed Ts aMax (diVelVec x₀) k :=
    diBrakeSpeed_nonneg Ts aMax _ k
  nlinarith [sq_nonneg Ts]

/-- Feasibility of `diBrakePlan` whenever `0 < Ts`, `0 < aMax`, `0 ≤ vMax`, `0 ≤ r_i`,
`⌈vMax / (aMax * Ts)⌉₊ ≤ Nc`, `x₀ ∈ diAdmissibleStates vMax`, and `hObs` is nonnegative. -/
theorem diBrakePlan_feasible {Ts aMax vMax r_i : ℝ} (hTs : 0 < Ts) (haMax : 0 < aMax)
    (hvMax : 0 ≤ vMax) (hr : 0 ≤ r_i) (Nn Nc : ℕ) (hNc : ⌈vMax / (aMax * Ts)⌉₊ ≤ Nc)
    (qs rs gamma : ℝ) (pRef : EuclideanSpace ℝ (Fin 2))
    {hObs : EuclideanSpace ℝ (Fin 2) → ℝ} (hhObs : ∀ p, 0 ≤ hObs p)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ diAdmissibleStates vMax) :
    IsFeasibleContPlan (diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs)
      (diAdmissibleStates vMax) (diAdmissibleInputs aMax)
      x₀ ((diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs).safeGen x₀)
      (diBrakePlan Ts aMax r_i Nn Nc qs rs gamma pRef hObs x₀) := by
  let rollout := Dynamics.stateRollout (fun _ ↦ diDynamics Ts) x₀
    (diBrakeInput Ts aMax (diVelVec x₀))
  have hvel_norm : ∀ k : ℕ, ‖diVelVec (rollout k)‖ ≤ diBrakeSpeed Ts aMax (diVelVec x₀) k := by
    intro k
    rw [diBrakeRollout_vel hTs x₀ k, norm_smul,
      Real.norm_of_nonneg (diBrakeSpeed_nonneg Ts aMax _ k)]
    exact mul_le_of_le_one_right (diBrakeSpeed_nonneg Ts aMax _ k) (diBrakeDir_norm_le _)
  have hroll_adm : ∀ k : ℕ, rollout k ∈ diAdmissibleStates vMax := fun k ↦
    (hvel_norm k).trans ((diBrakeSpeed_le_init hTs.le haMax.le (diVelVec x₀) k).trans hx₀)
  have hterm_vel : diVelVec (rollout Nc) = 0 := by
    rw [diBrakeRollout_vel hTs x₀ Nc,
      diBrakeSpeed_eq_zero_of_ge hTs haMax hx₀ hNc, zero_smul]
  dsimp only [diAgentCfg, diBrakePlan]
  rw [isFeasibleContPlan_def, isAdmissibleEquilibrium_def]
  refine ⟨rfl, fun k ↦ rfl, fun k ↦ ⟨hroll_adm _, diBrakeInput_norm_le hTs haMax _ _⟩,
    fun k ↦ hhObs _, ?_, ⟨?_, ?_, ?_⟩, ?_, fun k ↦ ?_, fun k l hkl ↦ ?_⟩
  · change rollout Nc = diState (diPosVec (rollout Nc)) 0
    rw [← hterm_vel, diState_diPosVec_diVelVec]
  · change diState (diPosVec (rollout Nc)) 0 ∈ diAdmissibleStates vMax
    simp [mem_diAdmissibleStates_iff, hvMax]
  · change (0 : EuclideanSpace ℝ (Fin 2)) ∈ diAdmissibleInputs aMax
    simp [mem_diAdmissibleInputs_iff, haMax.le]
  · change diState (diPosVec (rollout Nc)) 0 = diDynamics Ts (diState (diPosVec (rollout Nc)) 0) 0
    rw [diDynamics_eq_diState]; simp
  · rw [AgentCfg.pos_def, diC_mulVec_eq_diPosVec, diPosVec_diState]
    have hbar := diBrakeRollout_tail_dist (r_i := r_i) hTs haMax x₀ (Nat.zero_le Nc)
    change dist (diPosVec (rollout Nc)) (diPosVec x₀) ≤
      diSafeRadius Ts aMax r_i (diVelVec x₀) - r_i at hbar
    change dist (diPosVec (rollout Nc)) (diPosVec x₀) ≤ diSafeRadius Ts aMax r_i (diVelVec x₀)
    linarith
  · rw [AgentCfg.pos_def, diC_mulVec_eq_diPosVec]
    simpa [rollout] using diBrakeRollout_tail_dist (r_i := r_i) hTs haMax x₀ (Nat.zero_le k.val)
  · rw [AgentCfg.pos_def, diC_mulVec_eq_diPosVec]
    exact diBrakeRollout_tail_dist (r_i := r_i) hTs haMax x₀ hkl

/-- Explicit upper bound on the contingency cost of `diBrakePlan` in terms of `vMax`, `aMax`,
`Ts`, `Nc`, `qs`, `rs`, and `dist (diPosVec x₀) pRef`. -/
theorem diBrakePlan_cost_le {Ts aMax vMax r_i : ℝ} (hTs : 0 < Ts) (haMax : 0 < aMax)
    (Nn Nc : ℕ) {qs rs : ℝ} (hqs : 0 ≤ qs) (hrs : 0 ≤ rs)
    (gamma : ℝ) (pRef : EuclideanSpace ℝ (Fin 2)) (hObs : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ diAdmissibleStates vMax) :
    let A := diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs
    let Rmax := Ts ^ 2 * aMax + 2 * Ts * vMax + vMax ^ 2 / (2 * aMax)
    (diBrakePlan Ts aMax r_i Nn Nc qs rs gamma pRef hObs x₀).cost A ≤
      (Nc : ℝ) * (qs * (Rmax ^ 2 + vMax ^ 2) + rs * aMax ^ 2) +
        (Rmax + dist (diPosVec x₀) pRef) ^ 2 := by
  intro A Rmax
  let c := diBrakePlan Ts aMax r_i Nn Nc qs rs gamma pRef hObs x₀
  let rollout := Dynamics.stateRollout (fun _ ↦ diDynamics Ts) x₀
    (diBrakeInput Ts aMax (diVelVec x₀))
  have hdisp : ∀ k l : ℕ, k ≤ l → dist (diPosVec (rollout l)) (diPosVec (rollout k)) ≤ Rmax := by
    intro k l hkl
    have htail := diBrakeRollout_tail_dist (r_i := r_i) hTs haMax x₀ hkl
    have hvel : ‖diVelVec (rollout k)‖ ≤ vMax := by
      rw [diBrakeRollout_vel hTs x₀ k, norm_smul,
        Real.norm_of_nonneg (diBrakeSpeed_nonneg Ts aMax _ k)]
      exact (mul_le_of_le_one_right (diBrakeSpeed_nonneg Ts aMax _ k)
        (diBrakeDir_norm_le _)).trans
        ((diBrakeSpeed_le_init hTs.le haMax.le (diVelVec x₀) k).trans hx₀)
    have hr_le : diSafeRadius Ts aMax r_i (diVelVec (rollout k)) - r_i ≤ Rmax := by
      rw [diSafeRadius_eq_expanded haMax.ne']
      have hsq : ‖diVelVec (rollout k)‖ ^ 2 / (2 * aMax) ≤ vMax ^ 2 / (2 * aMax) := by gcongr
      dsimp only [Rmax]
      linarith [mul_le_mul_of_nonneg_left hvel (by positivity : 0 ≤ 2 * Ts)]
    exact htail.trans hr_le
  have hterm_le : (∑ k : Fin Nc, A.contStageCost (c.xCont k.castSucc - c.xBar)
      (c.uCont k - c.uBar)) ≤ (Nc : ℝ) * (qs * (Rmax ^ 2 + vMax ^ 2) + rs * aMax ^ 2) := by
    calc (∑ k : Fin Nc, A.contStageCost (c.xCont k.castSucc - c.xBar) (c.uCont k - c.uBar))
        ≤ ∑ _k : Fin Nc, (qs * (Rmax ^ 2 + vMax ^ 2) + rs * aMax ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          change qs * ‖rollout k.val - diState (diPosVec (rollout Nc)) 0‖ ^ 2 +
            rs * ‖diBrakeInput Ts aMax (diVelVec x₀) k.val - 0‖ ^ 2 ≤
            qs * (Rmax ^ 2 + vMax ^ 2) + rs * aMax ^ 2
          have hxsq : ‖rollout k.val - diState (diPosVec (rollout Nc)) 0‖ ^ 2 ≤
              Rmax ^ 2 + vMax ^ 2 := by
            rw [norm_sq_eq_diPosVec_add_diVelVec, diPosVec_sub, diVelVec_sub, diPosVec_diState,
              diVelVec_diState, sub_zero]
            have hp_norm : ‖diPosVec (rollout k.val) - diPosVec (rollout Nc)‖ ≤ Rmax := by
              rw [norm_sub_rev, ← dist_eq_norm]
              exact hdisp k.val Nc k.isLt.le
            have hv_norm : ‖diVelVec (rollout k.val)‖ ≤ vMax := by
              rw [diBrakeRollout_vel hTs x₀ k.val, norm_smul,
                Real.norm_of_nonneg (diBrakeSpeed_nonneg Ts aMax _ k.val)]
              exact (mul_le_of_le_one_right (diBrakeSpeed_nonneg Ts aMax _ k.val)
                (diBrakeDir_norm_le _)).trans
                ((diBrakeSpeed_le_init hTs.le haMax.le (diVelVec x₀) k.val).trans hx₀)
            exact add_le_add (by gcongr) (by gcongr)
          have husq : ‖diBrakeInput Ts aMax (diVelVec x₀) k.val - 0‖ ^ 2 ≤ aMax ^ 2 := by
            rw [sub_zero]
            have := diBrakeInput_norm_le hTs haMax (diVelVec x₀) k.val
            gcongr
          gcongr
      _ = (Nc : ℝ) * (qs * (Rmax ^ 2 + vMax ^ 2) + rs * aMax ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hoff_le : A.offsetCost c.xBar A.refState ≤ (Rmax + dist (diPosVec x₀) pRef) ^ 2 := by
    change ‖diState (diPosVec (rollout Nc)) 0 - diState pRef 0‖ ^ 2 ≤
      (Rmax + dist (diPosVec x₀) pRef) ^ 2
    rw [← diState_sub, sub_self, norm_sq_diState, norm_zero, zero_pow two_ne_zero, add_zero,
      ← dist_eq_norm]
    have h0 : dist (diPosVec (rollout Nc)) (diPosVec x₀) ≤ Rmax := by
      simpa [rollout] using hdisp 0 Nc (Nat.zero_le Nc)
    have htri : dist (diPosVec (rollout Nc)) pRef ≤ Rmax + dist (diPosVec x₀) pRef := by
      linarith [dist_triangle (diPosVec (rollout Nc)) (diPosVec x₀) pRef, h0]
    gcongr
  rw [ContPlan.cost_def]
  exact add_le_add hterm_le hoff_le

/-- Contingency recoverability (`IsContingencyRecoverableAt`) holds for `diAgentCfg` at every
admissible state `x₀ ∈ diAdmissibleStates vMax` with generated safe ball `A.safeGen x₀` and
unconstrained workspace `Set.univ` whenever `⌈vMax / (aMax * Ts)⌉₊ ≤ Nc`. -/
theorem diAgentCfg_isContingencyRecoverableAt_safeGen {Ts aMax vMax r_i : ℝ}
    (hTs : 0 < Ts) (haMax : 0 < aMax) (hvMax : 0 ≤ vMax) (hr : 0 ≤ r_i)
    (Nn Nc : ℕ) (hNc : ⌈vMax / (aMax * Ts)⌉₊ ≤ Nc)
    (qs rs gamma : ℝ) (pRef : EuclideanSpace ℝ (Fin 2))
    {hObs : EuclideanSpace ℝ (Fin 2) → ℝ} (hhObs : ∀ p, 0 ≤ hObs p)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ diAdmissibleStates vMax) :
    let A := diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs
    IsContingencyRecoverableAt A (diAdmissibleStates vMax) (diAdmissibleInputs aMax)
      Set.univ x₀ (A.safeGen x₀) := by
  intro A
  have hc := diBrakePlan_feasible hTs haMax hvMax hr Nn Nc hNc qs rs gamma pRef hhObs hx₀
  refine ⟨diBrakePlan Ts aMax r_i Nn Nc qs rs gamma pRef hObs x₀, hc, ?_⟩
  refine ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, ?_⟩
  rw [Set.subset_inter_iff]
  refine ⟨?_, fun _ _ _ _ ↦ Set.mem_univ _⟩
  dsimp only [A, diAgentCfg]
  rw [bodyBall_subset_safeBall_iff hr, AgentCfg.pos_def, diC_mulVec_eq_diPosVec,
    diBrakePlan, diPosVec_diState]
  simpa using diBrakeRollout_tail_dist (r_i := r_i) hTs haMax x₀ (Nat.zero_le Nc)

/-- Local FHOCP feasibility (`IsLocallyFeasible`) holds for `diAgentCfg` at every admissible state
`x₀ ∈ diAdmissibleStates vMax`, safe ball `A.safeGen x₀`, and Lyapunov bound `Jhat` above the
explicit braking-plan cost bound whenever `0 < Nc` and `⌈vMax / (aMax * Ts)⌉₊ ≤ Nc`. -/
theorem diAgentCfg_isLocallyFeasible_safeGen {Ts aMax vMax r_i : ℝ}
    (hTs : 0 < Ts) (haMax : 0 < aMax) (hvMax : 0 ≤ vMax) (hr : 0 ≤ r_i)
    (Nn Nc : ℕ) (hNcPos : 0 < Nc) (hNc : ⌈vMax / (aMax * Ts)⌉₊ ≤ Nc)
    {qs rs : ℝ} (hqs : 0 ≤ qs) (hrs : 0 ≤ rs)
    (gamma : ℝ) (pRef : EuclideanSpace ℝ (Fin 2))
    {hObs : EuclideanSpace ℝ (Fin 2) → ℝ} (hhObs : ∀ p, 0 ≤ hObs p)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ diAdmissibleStates vMax)
    {Jhat : ℝ}
    (hJhat :
      let Rmax := Ts ^ 2 * aMax + 2 * Ts * vMax + vMax ^ 2 / (2 * aMax)
      (Nc : ℝ) * (qs * (Rmax ^ 2 + vMax ^ 2) + rs * aMax ^ 2) +
        (Rmax + dist (diPosVec x₀) pRef) ^ 2 ≤ Jhat) :
    let A := diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs
    IsLocallyFeasible A (diAdmissibleStates vMax) (diAdmissibleInputs aMax)
      x₀ (A.safeGen x₀) Jhat := by
  intro A
  have hc := diBrakePlan_feasible hTs haMax hvMax hr Nn Nc hNc qs rs gamma pRef hhObs hx₀
  have hcost := (diBrakePlan_cost_le (r_i := r_i) hTs haMax Nn Nc hqs hrs gamma pRef
    hObs hx₀).trans hJhat
  obtain ⟨p, _, hp⟩ := diAgentCfg_hasNominalCompletion Ts aMax r_i Nn Nc qs rs gamma pRef hObs
    (diAdmissibleStates vMax) (diAdmissibleInputs aMax) hNcPos x₀ (A.safeGen x₀) Jhat _ hc hcost
  exact ⟨p, hp⟩

/-- Explicit stationary `IsFeasiblePlan` witness for `diAgentCfg` at any stopped state
`x₀ = diState p₀ 0` inside an active safe ball `S` with body-ball margin `dist p₀ S.center ≤
S.radius - r_i`, for any `0 < Nc`, `0 ≤ vMax`, `0 ≤ aMax`, and `‖x₀ - A.refState‖ ^ 2 ≤ Jhat`. -/
theorem diAgentCfg_isFeasiblePlan_of_stopped {Ts aMax vMax r_i : ℝ}
    (haMax : 0 ≤ aMax) (hvMax : 0 ≤ vMax) (hr : 0 ≤ r_i)
    (Nn Nc : ℕ) (hNcPos : 0 < Nc) (qs rs gamma : ℝ) (pRef : EuclideanSpace ℝ (Fin 2))
    {hObs : EuclideanSpace ℝ (Fin 2) → ℝ} (p₀ : EuclideanSpace ℝ (Fin 2))
    (hpObs : 0 ≤ hObs p₀) {S : SafeBall 2} (hS : dist p₀ S.center ≤ S.radius - r_i)
    {Jhat : ℝ} (hJhat : ‖diState p₀ 0 - diState pRef 0‖ ^ 2 ≤ Jhat) :
    let A := diAgentCfg Ts aMax r_i Nn Nc qs rs gamma pRef hObs
    let x₀ := diState p₀ 0
    let c : ContPlan A :=
      { xCont := fun _ ↦ x₀
        uCont := fun _ ↦ 0
        xBar := x₀
        uBar := 0 }
    IsFeasiblePlan A (diAdmissibleStates vMax) (diAdmissibleInputs aMax) x₀ S Jhat
      { xNom := fun _ ↦ x₀
        uNom := fun _ ↦ 0
        cont := c } := by
  intro A x₀ c
  have heq : diDynamics Ts x₀ 0 = x₀ := by
    rw [diDynamics_eq_diState]; simp [x₀]
  have hx₀_adm : x₀ ∈ diAdmissibleStates vMax := by
    simp [x₀, mem_diAdmissibleStates_iff, hvMax]
  have hu₀_adm : (0 : EuclideanSpace ℝ (Fin 2)) ∈ diAdmissibleInputs aMax := by
    simp [mem_diAdmissibleInputs_iff, haMax]
  dsimp only [A, c, diAgentCfg]
  rw [isFeasiblePlan_def]
  refine ⟨hNcPos, fun _ ↦ ?_, ?_, ?_⟩
  · rw [isFeasibleNomPart_def]
    exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ heq.symm, fun _ ↦ ⟨hx₀_adm, hu₀_adm⟩⟩
  · rw [isFeasibleContPlan_def, isAdmissibleEquilibrium_def, isEquilibrium_def]
    refine ⟨rfl, fun _ ↦ heq.symm, fun _ ↦ ⟨hx₀_adm, hu₀_adm⟩, fun _ ↦ ?_, rfl,
      ⟨hx₀_adm, hu₀_adm, heq.symm⟩, ?_, fun _ ↦ ?_, fun _ _ _ ↦ ?_⟩
    · rw [AgentCfg.pos_def, diC_mulVec_eq_diPosVec, diPosVec_diState]; exact hpObs
    · rw [mem_safeBall_set_iff, AgentCfg.pos_def, diC_mulVec_eq_diPosVec, diPosVec_diState]
      linarith
    · rw [AgentCfg.pos_def, diC_mulVec_eq_diPosVec, diPosVec_diState]; exact hS
    · rw [AgentCfg.pos_def, diC_mulVec_eq_diPosVec, AgentCfg.genCenter_eq, AgentCfg.genRadius_eq]
      dsimp only
      rw [diPosVec_diState, diVelVec_diState, dist_self]
      unfold diSafeRadius
      simp only [norm_zero, mul_zero, add_zero, zero_add]
      have hrad : 0 ≤ (1 / 2) * Ts ^ 2 * aMax + (Ts * aMax) ^ 2 / (2 * aMax) := by
        rcases eq_or_lt_of_le haMax with rfl | hpos
        · simp
        · positivity
      linarith
  · rw [ContPlan.cost_def]
    have h0 : diContStageCost qs rs (x₀ - x₀) (0 - 0) = 0 := by
      unfold diContStageCost; simp
    change (∑ _k : Fin Nc, diContStageCost qs rs (x₀ - x₀) (0 - 0)) +
      diOffsetCost x₀ (diState pRef 0) ≤ Jhat
    rw [h0, Finset.sum_const_zero, zero_add]
    exact hJhat

end BrakingAndFeasibility

/-! ## 5. Simulation Parameters and Two-Agent Joint Verification -/

section SimulationSetup

/-- Sampling time $T_s = 0.1\,\mathrm{s}$ from the simulation study. -/
def simTs : ℝ := 1 / 10
/-- Agent body radius $r_i = 0.2\,\mathrm{m}$ from the simulation study. -/
def simBodyRadius : ℝ := 1 / 5
/-- Maximum speed $v_{\max} = 3\,\mathrm{m/s}$ from the simulation study. -/
def simVMax : ℝ := 3
/-- Maximum acceleration $a_{\max} = 3.5\,\mathrm{m/s}^2$ from the simulation study. -/
def simAMax : ℝ := 7 / 2
/-- Nominal prediction horizon $N_{\mathrm{n}} = 20$ from the simulation study. -/
def simNomHorizon : ℕ := 20
/-- Contingency prediction horizon $N_{\mathrm{c}} = 10$ satisfying the braking-step condition. -/
def simContHorizon : ℕ := 10
/-- Contingency state-error weight $q_s = 0.1$ ($Q_s = 0.1 I_4$). -/
def simQs : ℝ := 1 / 10
/-- Contingency input weight $r_s = 0.1$ ($R_s = 0.1 I_2$). -/
def simRs : ℝ := 1 / 10
/-- Terminal contingency offset weight $\gamma = 0.1$. -/
def simGamma : ℝ := 1 / 10

/-- Verification that `simContHorizon = 10` satisfies the braking horizon condition
$N_{\mathrm{c}} \ge 1 + \lceil v_{\max} / (a_{\max} T_s) \rceil$. -/
theorem simContHorizon_spec :
    1 + ⌈simVMax / (simAMax * simTs)⌉₊ ≤ simContHorizon := by
  have hceil : ⌈simVMax / (simAMax * simTs)⌉₊ ≤ 9 := by
    rw [Nat.ceil_le]
    norm_num [simVMax, simAMax, simTs]
  dsimp only [simContHorizon]
  omega

/-- Planar double-integrator `AgentCfg 2` instantiated with the exact numerical parameters of the
simulation study and unobstructed workspace `hObs := fun _ ↦ 1`. -/
def diSimAgentCfg (pRef : EuclideanSpace ℝ (Fin 2)) : AgentCfg 2 :=
  diAgentCfg simTs simAMax simBodyRadius simNomHorizon simContHorizon simQs simRs simGamma pRef

/-- Joint non-vacuity and intended-domain verification on two genuinely moving, oppositely
directed planar double-integrator agents under the exact simulation parameters (`simTs = 0.1`,
`simBodyRadius = 0.2`, `simVMax = 3`, `simAMax = 3.5`, `simNomHorizon = 20`, `simContHorizon = 10`,
`simQs = 0.1`, `simRs = 0.1`, `simGamma = 0.1`): `IsInitiallyFeasible`, `IsPositionInvariant`,
`HasNominalCompletion`, `HasRegularityAndCoercivity`, and `IsContingencyRecoverableAt` hold
simultaneously at distinct initial positions and nonzero initial velocities. -/
theorem diSim_twoAgent_joint_assumptions :
    let p₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[10, 0]]
    let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[-1, 0]]
    let pRef : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[10, 0], !₂[0, 0]]
    let agents : Fin 2 → AgentCfg 2 := fun i ↦ diSimAgentCfg (pRef i)
    let X : ∀ _ : Fin 2, Set (EuclideanSpace ℝ (Fin 4)) := fun _ ↦ diAdmissibleStates simVMax
    let U : ∀ _ : Fin 2, Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ diAdmissibleInputs simAMax
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun i ↦ diState (p₀ i) (v₀ i)
    let S₀ : Fin 2 → SafeBall 2 := fun i ↦ (agents i).safeGen (x₀ i)
    let Jhat₀ : Fin 2 → ℝ := fun _ ↦ 200
    IsInitiallyFeasible (Finset.univ : Finset (Fin 2)) agents X U x₀ S₀ Jhat₀ ∧
      (∀ i, IsPositionInvariant (agents i) (X i) (U i)) ∧
      (∀ i, HasNominalCompletion (agents i) (X i) (U i)) ∧
      (∀ i, HasRegularityAndCoercivity (agents i) (X i) (U i)) ∧
      (∀ i, IsContingencyRecoverableAt (agents i) (X i) (U i) Set.univ (x₀ i) (S₀ i)) ∧
      (diVelVec (x₀ 0) ≠ 0 ∧ diVelVec (x₀ 1) ≠ 0 ∧
        (agents 0).pos (x₀ 0) ≠ (agents 1).pos (x₀ 1)) := by
  intro p₀ v₀ pRef agents X U x₀ S₀ Jhat₀
  have hTs : 0 < simTs := by norm_num [simTs]
  have haMax : 0 < simAMax := by norm_num [simAMax]
  have hvMax : 0 ≤ simVMax := by norm_num [simVMax]
  have hr : 0 ≤ simBodyRadius := by norm_num [simBodyRadius]
  have hqs : 0 < simQs := by norm_num [simQs]
  have hrs : 0 < simRs := by norm_num [simRs]
  have hNcPos : 0 < simContHorizon := by decide
  have hNc : ⌈simVMax / (simAMax * simTs)⌉₊ ≤ simContHorizon :=
    le_trans (Nat.le_add_left _ 1) simContHorizon_spec
  have hv_norm : ∀ i : Fin 2, ‖v₀ i‖ = 1 := by
    intro i
    have hsq : ‖v₀ i‖ ^ 2 = 1 := by
      fin_cases i <;> simp [v₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [norm_nonneg (v₀ i)]
  have hx₀_adm : ∀ i : Fin 2, x₀ i ∈ X i := by
    intro i
    rw [mem_diAdmissibleStates_iff]
    dsimp only [x₀]
    rw [diVelVec_diState, hv_norm i]
    norm_num [simVMax]
  have hp_dist : dist (p₀ 0) (p₀ 1) = 10 := by
    rw [dist_eq_norm]
    have hsq : ‖p₀ 0 - p₀ 1‖ ^ 2 = 100 := by
      simp [p₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (p₀ 0 - p₀ 1)]
  have hp_ref : ∀ i : Fin 2, dist (diPosVec (x₀ i)) (pRef i) = 10 := by
    intro i
    dsimp only [x₀]
    rw [diPosVec_diState, dist_eq_norm]
    have hsq : ‖p₀ i - pRef i‖ ^ 2 = 100 := by
      fin_cases i <;> (simp [p₀, pRef, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num)
    nlinarith [norm_nonneg (p₀ i - pRef i)]
  have hJhat_bound : ∀ i : Fin 2,
      let Rmax := simTs ^ 2 * simAMax + 2 * simTs * simVMax + simVMax ^ 2 / (2 * simAMax)
      (simContHorizon : ℝ) * (simQs * (Rmax ^ 2 + simVMax ^ 2) + simRs * simAMax ^ 2) +
        (Rmax + dist (diPosVec (x₀ i)) (pRef i)) ^ 2 ≤ Jhat₀ i := by
    intro i
    rw [hp_ref i]
    norm_num [Jhat₀, simContHorizon, simQs, simRs, simTs, simAMax, simVMax]
  have hS_rad : ∀ i : Fin 2, (S₀ i).radius < 1 := by
    intro i
    dsimp only [S₀, agents, diSimAgentCfg, diAgentCfg, x₀, diSafeRadius]
    rw [diVelVec_diState, hv_norm i]
    norm_num [simTs, simAMax, simBodyRadius]
  have hS_disj : IsPairwiseDisjointSafeSets (Finset.univ : Finset (Fin 2)) S₀ := by
    intro i _ j _ hij
    rw [safeBall_disjoint_iff
      (diSafeRadius_nonneg hTs.le haMax hr _)
      (diSafeRadius_nonneg hTs.le haMax hr _)]
    have hsum : (S₀ i).radius + (S₀ j).radius < 2 := by
      linarith [hS_rad i, hS_rad j]
    have hdist : dist (S₀ i).center (S₀ j).center = 10 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [S₀, agents, diSimAgentCfg, diAgentCfg, x₀] using hp_dist
      · simpa [S₀, agents, diSimAgentCfg, diAgentCfg, x₀, dist_comm] using hp_dist
      · exact absurd rfl hij
    linarith
  refine ⟨⟨fun i _ ↦ ?_, hS_disj⟩, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
  · exact diAgentCfg_isLocallyFeasible_safeGen hTs haMax hvMax hr simNomHorizon simContHorizon
      hNcPos hNc hqs.le hrs.le simGamma (pRef i) (fun _ ↦ by norm_num) (hx₀_adm i) (hJhat_bound i)
  · exact diAgentCfg_isPositionInvariant simTs simAMax simBodyRadius simNomHorizon simContHorizon
      simQs simRs simGamma (pRef i) _ (X i) (U i)
  · exact diAgentCfg_hasNominalCompletion simTs simAMax simBodyRadius simNomHorizon simContHorizon
      simQs simRs simGamma (pRef i) _ (X i) (U i)
  · exact diAgentCfg_hasRegularityAndCoercivity simNomHorizon simContHorizon hqs hrs simGamma
      (pRef i) _ (X i) (U i)
  · exact diAgentCfg_isContingencyRecoverableAt_safeGen hTs haMax hvMax hr simNomHorizon
      simContHorizon hNc simQs simRs simGamma (pRef i) (fun _ ↦ by norm_num) (hx₀_adm i)
  · intro h0
    have hnorm : ‖diVelVec (x₀ 0)‖ = 0 := by simp [h0]
    dsimp only [x₀] at hnorm
    rw [diVelVec_diState, hv_norm 0] at hnorm
    norm_num at hnorm
  · intro h1
    have hnorm : ‖diVelVec (x₀ 1)‖ = 0 := by simp [h1]
    dsimp only [x₀] at hnorm
    rw [diVelVec_diState, hv_norm 1] at hnorm
    norm_num at hnorm
  · intro hpos
    have hd : dist ((agents 0).pos (x₀ 0)) ((agents 1).pos (x₀ 1)) = 0 := by
      rw [hpos, dist_self]
    have hd10 : dist ((agents 0).pos (x₀ 0)) ((agents 1).pos (x₀ 1)) = 10 := by
      simpa [agents, diSimAgentCfg, diAgentCfg_pos_eq, x₀, diPosVec_diState] using hp_dist
    linarith

end SimulationSetup

end

end Papers.arxiv_2605_10738
