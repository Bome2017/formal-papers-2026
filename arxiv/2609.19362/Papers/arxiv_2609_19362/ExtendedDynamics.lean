module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Leonardo Colombo,
   "Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs",
   arXiv:2609.19362 (v1), https://arxiv.org/abs/2609.19362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2609_19362.Dynamics

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Torque-Aware Dynamic Extension and Fourth-Order Barrier Calculus

Formalizes the dynamically extended multi-quadrotor system $z_i = (p_i, v_i, R_i, \Omega_i, f_i,
q_i)$ with extended input $w_i = (\nu_i, \tau_i) \in \mathbb{R} \times \mathbb{R}^3$, full-team
input packing, reference fourth-order barrier dynamics $h_{ij,\mathrm{ref}}^{(4)}$, extended input
row $A_{ij}^{\mathrm{ext}}(z)$, and rigorous four-times time-differentiation chains along true and
reference trajectories from Section III-A and III-B of Omayra Yago Nieto and Leonardo Colombo,
*"Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs"*
(`arXiv:2609.19362v1`).

## Main declarations

- `ExtendedInput`, `ExtendedQuadrotorAgent`, `extendedToBase`, `pairExtendedInput`: extended
  agent state $z_i$, single-agent input $w_i = (\nu_i, \tau_i)$, and pair vector $w_{ij}$.
- `teamNu`, `teamTau`, `teamAgentSlice`, `teamAgentInput`, `fullExtendedInputRow`: embedding of
  agent and pairwise extended inputs in `EuclideanSpace ℝ (Fin (4 * N))`.
- `rotThrustDrift`, `specificThrust`, `specificThrustDeriv`, `specificThrustSecondDerivDrift`,
  `extendedInputRow`, `fourthOrderRefDrift`, `fourthOrderRefDeriv`: Section III-A Eqs. (10)–(11).
- `IsExtendedQuadrotorTraj`: trajectory predicate coupling `IsQuadrotorTraj` with $\dot{f}_i = q_i$,
  $\dot{q}_i = \nu_i$, and $C^2$ translational perturbations $\Delta_{f,i}(p_i, v_i)$.
- `hasDerivWithinAt_h0`, `hasDerivWithinAt_hDot`, `hasDerivWithinAt_hDDotTrue`,
  `hasDerivWithinAt_h3DotTrue`: genuine fourth-order derivative chain along any extended quadrotor
  trajectory, proving relative degree four along reference dynamics.

## Source correspondence

- `paper.tex`:
  - Section II-A regularity assumption $\Delta_{f,i} \in C^2$ (lines 343–355)
  - Section III-A dynamic extension, Eqs. `\eqref{eq:h4_affine}`–`\eqref{eq:Aext}` (lines 590–660)
  - Section III-B time derivatives of $\Delta_{f,i}$ and $\ddot{\zeta}_i$ (lines 805–829)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19362

open scoped InnerProductSpace Matrix BigOperators

/-! ### Extended State, Pairwise Input, and Team Packing -/

/-- Extended control input $w_i = (\nu_i, \tau_i) \in \mathbb{R} \times \mathbb{R}^3$ for a single
quadrotor agent, where $\nu_i = \ddot{f}_i$ is thrust acceleration and $\tau_i$ is body torque. -/
abbrev ExtendedInput := ℝ × Vec3

/-- Dynamically extended quadrotor state $z_i = (p_i, v_i, R_i, \Omega_i, f_i, q_i)$. -/
@[ext]
structure ExtendedQuadrotorAgent extends QuadrotorAgent where
  /-- Thrust magnitude state $f_i \in \mathbb{R}$. -/
  f : ℝ
  /-- Thrust rate state $q_i = \dot{f}_i \in \mathbb{R}$. -/
  q : ℝ

/-- Projection of an extended state profile $z$ onto the underlying rigid-body states $x$. -/
def extendedToBase {N : ℕ} (z : Fin N → ExtendedQuadrotorAgent) : Fin N → QuadrotorAgent :=
  fun i ↦ (z i).toQuadrotorAgent

theorem extendedToBase_def {N : ℕ} (z : Fin N → ExtendedQuadrotorAgent) :
    extendedToBase z = fun i ↦ (z i).toQuadrotorAgent := by rfl

@[simp]
theorem extendedToBase_apply {N : ℕ} (z : Fin N → ExtendedQuadrotorAgent) (i : Fin N) :
    extendedToBase z i = (z i).toQuadrotorAgent := by rfl

/-- Pairwise extended control vector $w_{ij} = (\nu_i, \nu_j, \tau_i, \tau_j) \in \mathbb{R}^8$
with coordinates $(\nu_i, \nu_j, \tau_{i,0}, \tau_{i,1}, \tau_{i,2}, \tau_{j,0}, \tau_{j,1},
\tau_{j,2})$. -/
noncomputable def pairExtendedInput (wi wj : ExtendedInput) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![wi.1, wj.1, wi.2 0, wi.2 1, wi.2 2, wj.2 0, wj.2 1, wj.2 2]

theorem pairExtendedInput_def (wi wj : ExtendedInput) :
    pairExtendedInput wi wj =
      WithLp.toLp 2 ![wi.1, wj.1, wi.2 0, wi.2 1, wi.2 2, wj.2 0, wj.2 1, wj.2 2] := by rfl

/-- Encode `ExtendedInput` into `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def agentInputToLp (w : ExtendedInput) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![w.1, w.2 0, w.2 1, w.2 2]

/-- Decode `EuclideanSpace ℝ (Fin 4)` into `ExtendedInput`. -/
noncomputable def lpToAgentInput (u : EuclideanSpace ℝ (Fin 4)) : ExtendedInput :=
  (u 0, WithLp.toLp 2 ![u 1, u 2, u 3])

theorem lpToAgentInput_def (u : EuclideanSpace ℝ (Fin 4)) :
    lpToAgentInput u = (u 0, WithLp.toLp 2 ![u 1, u 2, u 3]) := by rfl

theorem lpToAgentInput_agentInputToLp (w : ExtendedInput) :
    lpToAgentInput (agentInputToLp w) = w := by
  ext k
  · rfl
  · fin_cases k <;> rfl

theorem agentInputToLp_lpToAgentInput (u : EuclideanSpace ℝ (Fin 4)) :
    agentInputToLp (lpToAgentInput u) = u := by
  ext k; fin_cases k <;> simp [agentInputToLp, lpToAgentInput]

/-- Global coordinate index of agent `i`'s local coordinate `k : Fin 4` in `Fin (4 * N)`. -/
def agentCoordIndex {N : ℕ} (i : Fin N) (k : Fin 4) : Fin (4 * N) :=
  ⟨4 * i.1 + k.1, by omega⟩

theorem agentCoordIndex_def {N : ℕ} (i : Fin N) (k : Fin 4) :
    agentCoordIndex i k = ⟨4 * i.1 + k.1, by omega⟩ := by rfl

@[simp]
theorem agentCoordIndex_val {N : ℕ} (i : Fin N) (k : Fin 4) :
    (agentCoordIndex i k).1 = 4 * i.1 + k.1 := by rfl

private def agentCoordEquiv (N : ℕ) : Fin N × Fin 4 ≃ Fin (4 * N) where
  toFun p := agentCoordIndex p.1 p.2
  invFun r := (⟨r.1 / 4, by omega⟩, ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩)
  left_inv p := by
    ext <;> dsimp [agentCoordIndex] <;> omega
  right_inv r := by
    ext; dsimp [agentCoordIndex]; omega

private lemma agentCoordEquiv_apply (N : ℕ) (p : Fin N) (k : Fin 4) :
    agentCoordEquiv N (p, k) = agentCoordIndex p k := rfl

/-- Thrust acceleration $\nu_i$ extracted from the team extended input vector
$w \in \mathbb{R}^{4N}$. -/
def teamNu {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) : ℝ :=
  w (agentCoordIndex i 0)

/-- Body torque $\tau_i$ extracted from the team extended input vector $w \in \mathbb{R}^{4N}$. -/
noncomputable def teamTau {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) : Vec3 :=
  WithLp.toLp 2 ![w (agentCoordIndex i 1), w (agentCoordIndex i 2), w (agentCoordIndex i 3)]

/-- Four-dimensional block $w_i \in \mathbb{R}^4$ of agent $i$ in the team vector $w \in
\mathbb{R}^{4N}$. -/
noncomputable def teamAgentSlice {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 ↦ w (agentCoordIndex i k)

/-- Agent extended input $w_i = (\nu_i, \tau_i)$ extracted from $w \in \mathbb{R}^{4N}$. -/
noncomputable def teamAgentInput {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    ExtendedInput :=
  (teamNu w i, teamTau w i)

theorem teamNu_def {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    teamNu w i = w (agentCoordIndex i 0) := by rfl

@[simp]
theorem teamNu_add {N : ℕ} (u v : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    teamNu (u + v) i = teamNu u i + teamNu v i := by rfl

@[simp]
theorem teamNu_smul {N : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    teamNu (c • u) i = c * teamNu u i := by rfl

theorem continuous_teamNu {N : ℕ} (i : Fin N) :
    Continuous (fun w : EuclideanSpace ℝ (Fin (4 * N)) ↦ teamNu w i) :=
  (EuclideanSpace.proj (agentCoordIndex i 0)).continuous

theorem teamTau_def {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    teamTau w i =
      WithLp.toLp 2 ![w (agentCoordIndex i 1), w (agentCoordIndex i 2), w (agentCoordIndex i 3)] :=
  by rfl

@[simp]
theorem teamTau_apply {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) (c : Fin 3) :
    teamTau w i c = w (agentCoordIndex i ⟨c.1 + 1, by omega⟩) := by
  fin_cases c <;> rfl

theorem teamAgentSlice_def {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    teamAgentSlice w i = WithLp.toLp 2 fun k : Fin 4 ↦ w (agentCoordIndex i k) := by rfl

@[simp]
theorem teamAgentSlice_apply {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) (k : Fin 4) :
    teamAgentSlice w i k = w (agentCoordIndex i k) := by rfl

theorem teamAgentInput_def {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    teamAgentInput w i = (teamNu w i, teamTau w i) := by rfl

@[simp]
theorem teamAgentInput_fst {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    (teamAgentInput w i).1 = teamNu w i := by rfl

@[simp]
theorem teamAgentInput_snd {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    (teamAgentInput w i).2 = teamTau w i := by rfl

theorem teamAgentInput_eq_lpToAgentInput {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N)))
    (i : Fin N) :
    teamAgentInput w i = lpToAgentInput (teamAgentSlice w i) := by
  ext <;> simp [teamAgentInput, teamNu, teamTau, lpToAgentInput, teamAgentSlice]

theorem agentInputToLp_teamAgentInput {N : ℕ} (w : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    agentInputToLp (teamAgentInput w i) = teamAgentSlice w i := by
  rw [teamAgentInput_eq_lpToAgentInput, agentInputToLp_lpToAgentInput]

theorem continuous_teamAgentSlice {N : ℕ} (i : Fin N) :
    Continuous (fun w : EuclideanSpace ℝ (Fin (4 * N)) ↦ teamAgentSlice w i) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun k ↦ (EuclideanSpace.proj (agentCoordIndex i k)).continuous)

theorem teamAgentSlice_add {N : ℕ} (u v : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    teamAgentSlice (u + v) i = teamAgentSlice u i + teamAgentSlice v i := by
  ext k; simp [teamAgentSlice]

theorem teamAgentSlice_smul {N : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin (4 * N))) (i : Fin N) :
    teamAgentSlice (c • u) i = c • teamAgentSlice u i := by
  ext k; simp [teamAgentSlice]

/-! ### Reference Fourth-Order Derivatives and $A_{ij}^{\mathrm{ext}}(z)$ (Section III-A) -/

/-- First time derivative of thrust direction $\dot{\zeta}_i = -R_i \widehat{e}_3 \Omega_i$. -/
noncomputable def thrustDirDeriv (R : Rot3) (Ω : Vec3) : Vec3 :=
  WithLp.toLp 2 (-((R.1 * hat e3) *ᵥ Ω.ofLp))

theorem thrustDirDeriv_def (R : Rot3) (Ω : Vec3) :
    thrustDirDeriv R Ω = WithLp.toLp 2 (-((R.1 * hat e3) *ᵥ Ω.ofLp)) := by rfl

/-- Reference rotational drift vector
$d_{\zeta,i} = -R_i \widehat{\Omega}_i \widehat{e_3} \Omega_i +
R_i \widehat{e_3} J_i^{-1}(\Omega_i \times J_i \Omega_i) \in \mathbb{R}^3$ (Section III-A). -/
noncomputable def rotThrustDrift (J : Matrix (Fin 3) (Fin 3) ℝ) (a : QuadrotorAgent) : Vec3 :=
  WithLp.toLp 2 (-((a.R.1 * hat a.Ω * hat e3) *ᵥ a.Ω.ofLp) +
    (a.R.1 * hat e3 * J⁻¹) *ᵥ (cross3 a.Ω (WithLp.toLp 2 (J *ᵥ a.Ω.ofLp))).ofLp)

theorem rotThrustDrift_def (J : Matrix (Fin 3) (Fin 3) ℝ) (a : QuadrotorAgent) :
    rotThrustDrift J a = WithLp.toLp 2 (-((a.R.1 * hat a.Ω * hat e3) *ᵥ a.Ω.ofLp) +
      (a.R.1 * hat e3 * J⁻¹) *ᵥ (cross3 a.Ω (WithLp.toLp 2 (J *ᵥ a.Ω.ofLp))).ofLp) := by rfl

/-- Reference thrust-direction second derivative
$\ddot{\zeta}_{i,\mathrm{ref}} = d_{\zeta,i} - R_i \widehat{e_3} J_i^{-1} \tau_i$. -/
noncomputable def thrustDirSecondDerivRef (J : Matrix (Fin 3) (Fin 3) ℝ)
    (a : QuadrotorAgent) (τ : Vec3) : Vec3 :=
  rotThrustDrift J a - WithLp.toLp 2 ((a.R.1 * hat e3 * J⁻¹) *ᵥ τ.ofLp)

theorem thrustDirSecondDerivRef_def (J : Matrix (Fin 3) (Fin 3) ℝ)
    (a : QuadrotorAgent) (τ : Vec3) :
    thrustDirSecondDerivRef J a τ =
      rotThrustDrift J a - WithLp.toLp 2 ((a.R.1 * hat e3 * J⁻¹) *ᵥ τ.ofLp) := by rfl

/-- Specific thrust force $a_i = \frac{f_i}{m_i} \zeta_i \in \mathbb{R}^3$. -/
noncomputable def specificThrust (m : ℝ) (z : ExtendedQuadrotorAgent) : Vec3 :=
  (z.f / m) • thrustDir z.R

/-- First time derivative of specific thrust $\dot{a}_i = \frac{q_i}{m_i} \zeta_i -
\frac{f_i}{m_i} R_i \widehat{e_3} \Omega_i$. -/
noncomputable def specificThrustDeriv (m : ℝ) (z : ExtendedQuadrotorAgent) : Vec3 :=
  (z.q / m) • thrustDir z.R + (z.f / m) • thrustDirDeriv z.R z.Ω

/-- Reference drift component of $\ddot{a}_i$ (independent of $w_i = (\nu_i, \tau_i)$). -/
noncomputable def specificThrustSecondDerivDrift (m : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (z : ExtendedQuadrotorAgent) : Vec3 :=
  (2 * z.q / m) • thrustDirDeriv z.R z.Ω + (z.f / m) • rotThrustDrift J z.toQuadrotorAgent

/-- Fourth-order reference drift $\ell_{ij,\mathrm{ref}}^{(4)}(z)$ in Eq. `(10)`. -/
noncomputable def fourthOrderRefDrift {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : ℝ :=
  let x := extendedToBase z
  let aij := specificThrust (m i) (z i) - specificThrust (m j) (z j)
  let daij := specificThrustDeriv (m i) (z i) - specificThrustDeriv (m j) (z j)
  let ddaij0 := specificThrustSecondDerivDrift (m i) (J i) (z i) -
    specificThrustSecondDerivDrift (m j) (J j) (z j)
  6 * ⟪aij, aij⟫_ℝ + 8 * ⟪relVel x i j, daij⟫_ℝ + 2 * ⟪relPos x i j, ddaij0⟫_ℝ

theorem specificThrust_def (m : ℝ) (z : ExtendedQuadrotorAgent) :
    specificThrust m z = (z.f / m) • thrustDir z.R := by rfl

theorem specificThrustDeriv_def (m : ℝ) (z : ExtendedQuadrotorAgent) :
    specificThrustDeriv m z =
      (z.q / m) • thrustDir z.R + (z.f / m) • thrustDirDeriv z.R z.Ω := by rfl

theorem specificThrustSecondDerivDrift_def (m : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (z : ExtendedQuadrotorAgent) :
    specificThrustSecondDerivDrift m J z =
      (2 * z.q / m) • thrustDirDeriv z.R z.Ω +
        (z.f / m) • rotThrustDrift J z.toQuadrotorAgent := by rfl

theorem fourthOrderRefDrift_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) :
    fourthOrderRefDrift m J z i j =
      let x := extendedToBase z
      let aij := specificThrust (m i) (z i) - specificThrust (m j) (z j)
      let daij := specificThrustDeriv (m i) (z i) - specificThrustDeriv (m j) (z j)
      let ddaij0 := specificThrustSecondDerivDrift (m i) (J i) (z i) -
        specificThrustSecondDerivDrift (m j) (J j) (z j)
      6 * ⟪aij, aij⟫_ℝ + 8 * ⟪relVel x i j, daij⟫_ℝ + 2 * ⟪relPos x i j, ddaij0⟫_ℝ := by rfl

/-- Pairwise torque-aware extended input row $A_{ij}^{\mathrm{ext}}(z) \in \mathbb{R}^8$
from Eq. `(11)`:
$$A_{ij}^{\mathrm{ext}}(z) = 2\left[\frac{p_{ij}^\top R_i e_3}{m_i},
-\frac{p_{ij}^\top R_j e_3}{m_j},
-\frac{f_i}{m_i} p_{ij}^\top R_i \widehat{e_3} J_i^{-1},
\frac{f_j}{m_j} p_{ij}^\top R_j \widehat{e_3} J_j^{-1}\right].$$ -/
noncomputable def extendedInputRow {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : EuclideanSpace ℝ (Fin 8) :=
  let pij := relPos (extendedToBase z) i j
  let ci : Vec3 := WithLp.toLp 2 (((z i).R.1 * hat e3 * (J i)⁻¹)ᵀ *ᵥ pij.ofLp)
  let cj : Vec3 := WithLp.toLp 2 (((z j).R.1 * hat e3 * (J j)⁻¹)ᵀ *ᵥ pij.ofLp)
  WithLp.toLp 2 ![
    2 * ⟪pij, thrustDir (z i).R⟫_ℝ / m i,
    -(2 * ⟪pij, thrustDir (z j).R⟫_ℝ / m j),
    -(2 * (z i).f / m i) * ci 0,
    -(2 * (z i).f / m i) * ci 1,
    -(2 * (z i).f / m i) * ci 2,
    (2 * (z j).f / m j) * cj 0,
    (2 * (z j).f / m j) * cj 1,
    (2 * (z j).f / m j) * cj 2
  ]

theorem extendedInputRow_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) :
    extendedInputRow m J z i j =
      let pij := relPos (extendedToBase z) i j
      let ci : Vec3 := WithLp.toLp 2 (((z i).R.1 * hat e3 * (J i)⁻¹)ᵀ *ᵥ pij.ofLp)
      let cj : Vec3 := WithLp.toLp 2 (((z j).R.1 * hat e3 * (J j)⁻¹)ᵀ *ᵥ pij.ofLp)
      WithLp.toLp 2 ![
        2 * ⟪pij, thrustDir (z i).R⟫_ℝ / m i,
        -(2 * ⟪pij, thrustDir (z j).R⟫_ℝ / m j),
        -(2 * (z i).f / m i) * ci 0,
        -(2 * (z i).f / m i) * ci 1,
        -(2 * (z i).f / m i) * ci 2,
        (2 * (z j).f / m j) * cj 0,
        (2 * (z j).f / m j) * cj 1,
        (2 * (z j).f / m j) * cj 2
      ] := by rfl

private def blockEntry {N : ℕ} (i : Fin N) (v : Fin 4 → ℝ) (r : Fin (4 * N)) : ℝ :=
  if r.1 / 4 = i.1 then v ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩ else 0

/-- Full-team extended input row $\bar{A}_{ij}^{\mathrm{ext}}(z) \in \mathbb{R}^{4N}$ embedding
$A_{ij}^{\mathrm{ext}}(z)$ into agent blocks $i$ and $j$. -/
noncomputable def fullExtendedInputRow {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : EuclideanSpace ℝ (Fin (4 * N)) :=
  let row := extendedInputRow m J z i j
  WithLp.toLp 2 fun r : Fin (4 * N) ↦
    blockEntry i ![row 0, row 2, row 3, row 4] r +
      blockEntry j ![row 1, row 5, row 6, row 7] r

theorem fullExtendedInputRow_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) :
    fullExtendedInputRow m J z i j =
      let row := extendedInputRow m J z i j
      WithLp.toLp 2 fun r : Fin (4 * N) ↦
        (if r.1 / 4 = i.1 then
          ![row 0, row 2, row 3, row 4] ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩ else 0) +
        (if r.1 / 4 = j.1 then
          ![row 1, row 5, row 6, row 7] ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩ else 0) := by rfl

@[simp]
theorem fullExtendedInputRow_apply {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) (r : Fin (4 * N)) :
    fullExtendedInputRow m J z i j r =
      let row := extendedInputRow m J z i j
      (if r.1 / 4 = i.1 then
        ![row 0, row 2, row 3, row 4] ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩ else 0) +
      (if r.1 / 4 = j.1 then
        ![row 1, row 5, row 6, row 7] ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩ else 0) := by rfl

theorem inner_fullExtendedInputRow {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) (w : EuclideanSpace ℝ (Fin (4 * N))) :
    ⟪fullExtendedInputRow m J z i j, w⟫_ℝ =
      ⟪extendedInputRow m J z i j,
        pairExtendedInput (teamAgentInput w i) (teamAgentInput w j)⟫_ℝ := by
  let row := extendedInputRow m J z i j
  have hsum : ∀ (idx : Fin N) (v : Fin 4 → ℝ),
      ∑ r : Fin (4 * N), w r * blockEntry idx v r =
        ∑ k : Fin 4, v k * w (agentCoordIndex idx k) := fun idx v ↦ by
    rw [← Equiv.sum_comp (agentCoordEquiv N) (fun r ↦ w r * blockEntry idx v r)]
    rw [Fintype.sum_prod_type]
    have hblock : ∀ p : Fin N,
        (∑ k : Fin 4, w (agentCoordEquiv N (p, k)) * blockEntry idx v (agentCoordEquiv N (p, k))) =
          if p = idx then ∑ k : Fin 4, v k * w (agentCoordIndex idx k) else 0 := fun p ↦ by
      split_ifs with hp
      · subst hp
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : k.1 < 4 := k.isLt
        have hdiv : (4 * p.1 + k.1) / 4 = p.1 := by omega
        have hmod : (4 * p.1 + k.1) % 4 = k.1 := by omega
        rw [agentCoordEquiv_apply]
        dsimp only [blockEntry, agentCoordIndex]
        have hfin : (⟨(4 * p.1 + k.1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = k :=
          Fin.ext hmod
        simp only [hdiv, hfin, ↓reduceIte]
        ring
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk : k.1 < 4 := k.isLt
        rw [agentCoordEquiv_apply]
        dsimp only [blockEntry, agentCoordIndex]
        have hne : (4 * p.1 + k.1) / 4 ≠ idx.1 := fun h ↦ hp (Fin.ext (by omega))
        simp only [hne, ↓reduceIte, mul_zero]
    simp_rw [hblock]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, fullExtendedInputRow, WithLp.ofLp_toLp]
  simp_rw [mul_add, Finset.sum_add_distrib, hsum]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, pairExtendedInput_def, WithLp.ofLp_toLp,
    teamAgentInput, teamNu, teamTau, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Fourth-order reference derivative $h_{ij,\mathrm{ref}}^{(4)}(z, w_{ij})$ along the
dynamically extended reference dynamics (Eq. `(10)`). -/
noncomputable def fourthOrderRefDeriv {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) (wi wj : ExtendedInput) : ℝ :=
  fourthOrderRefDrift m J z i j +
    ⟪extendedInputRow m J z i j, pairExtendedInput wi wj⟫_ℝ

theorem fourthOrderRefDeriv_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) (wi wj : ExtendedInput) :
    fourthOrderRefDeriv m J z i j wi wj =
      fourthOrderRefDrift m J z i j +
        ⟪extendedInputRow m J z i j, pairExtendedInput wi wj⟫_ℝ := by rfl

/-- Exact affine representation of $h_{ij,\mathrm{ref}}^{(4)}$ (Eqs. `(10)`–`(11)`). -/
theorem fourthOrderRefDeriv_eq_expanded {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) (wi wj : ExtendedInput) :
    let x := extendedToBase z
    let aij := specificThrust (m i) (z i) - specificThrust (m j) (z j)
    let daij := specificThrustDeriv (m i) (z i) - specificThrustDeriv (m j) (z j)
    let ddai := (wi.1 / m i) • thrustDir (z i).R +
      specificThrustSecondDerivDrift (m i) (J i) (z i) -
      ((z i).f / m i) • WithLp.toLp 2 (((z i).R.1 * hat e3 * (J i)⁻¹) *ᵥ wi.2.ofLp)
    let ddaj := (wj.1 / m j) • thrustDir (z j).R +
      specificThrustSecondDerivDrift (m j) (J j) (z j) -
      ((z j).f / m j) • WithLp.toLp 2 (((z j).R.1 * hat e3 * (J j)⁻¹) *ᵥ wj.2.ofLp)
    6 * ⟪aij, aij⟫_ℝ + 8 * ⟪relVel x i j, daij⟫_ℝ + 2 * ⟪relPos x i j, ddai - ddaj⟫_ℝ =
      fourthOrderRefDeriv m J z i j wi wj := by
  dsimp only [fourthOrderRefDeriv, fourthOrderRefDrift, extendedInputRow, pairExtendedInput]
  set pij := relPos (extendedToBase z) i j
  have hinner_M : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3),
      ⟪pij, WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℝ =
        ∑ k : Fin 3, (Mᵀ *ᵥ pij.ofLp) k * v k := fun M v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.transpose_apply]
    ring
  set d0 := specificThrustSecondDerivDrift (m i) (J i) (z i) -
    specificThrustSecondDerivDrift (m j) (J j) (z j)
  set d1 := (wi.1 / m i) • thrustDir (z i).R - (wj.1 / m j) • thrustDir (z j).R
  set d2 := ((z i).f / m i) • WithLp.toLp 2 (((z i).R.1 * hat e3 * (J i)⁻¹) *ᵥ wi.2.ofLp) -
    ((z j).f / m j) • WithLp.toLp 2 (((z j).R.1 * hat e3 * (J j)⁻¹) *ᵥ wj.2.ofLp)
  have hdecomp :
      (((wi.1 / m i) • thrustDir (z i).R + specificThrustSecondDerivDrift (m i) (J i) (z i) -
          ((z i).f / m i) • WithLp.toLp 2 (((z i).R.1 * hat e3 * (J i)⁻¹) *ᵥ wi.2.ofLp)) -
        ((wj.1 / m j) • thrustDir (z j).R + specificThrustSecondDerivDrift (m j) (J j) (z j) -
          ((z j).f / m j) • WithLp.toLp 2 (((z j).R.1 * hat e3 * (J j)⁻¹) *ᵥ wj.2.ofLp))) =
      (d0 + d1) - d2 := by
    simp only [d0, d1, d2]; abel
  have hinner_split : ⟪pij, (d0 + d1) - d2⟫_ℝ = ⟪pij, d0⟫_ℝ + ⟪pij, d1⟫_ℝ - ⟪pij, d2⟫_ℝ := by
    rw [inner_sub_right, inner_add_right]
  rw [hdecomp, hinner_split]
  have hd1 : ⟪pij, d1⟫_ℝ =
      (wi.1 / m i) * ⟪pij, thrustDir (z i).R⟫_ℝ - (wj.1 / m j) * ⟪pij, thrustDir (z j).R⟫_ℝ := by
    simp only [d1, inner_sub_right, inner_smul_right]
  have hd2 : ⟪pij, d2⟫_ℝ =
      ((z i).f / m i) * ∑ k : Fin 3, (((z i).R.1 * hat e3 * (J i)⁻¹)ᵀ *ᵥ pij.ofLp) k * wi.2 k -
      ((z j).f / m j) * ∑ k : Fin 3, (((z j).R.1 * hat e3 * (J j)⁻¹)ᵀ *ᵥ pij.ofLp) k * wj.2 k := by
    simp only [d2, inner_sub_right, inner_smul_right, hinner_M]
  rw [hd1, hd2]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_eight,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### Dynamically Extended Trajectory and Fourth-Order Differentiation Chain -/

/-- Dynamically extended quadrotor trajectory on $[0, \infty)$ satisfying
Eqs. `\eqref{eq:quad_kin}`–`\eqref{eq:quad_rot}` together with $\dot{f}_i = q_i$,
$\dot{q}_i = \nu_i$, and $C^2$ translational force perturbations $\Delta_{f,i}(p_i, v_i)$. -/
structure IsExtendedQuadrotorTraj {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ : ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (Δτ : Fin N → QuadrotorAgent → Vec3)
    (ν : ℝ → Fin N → ℝ) (τ : ℝ → Fin N → Vec3)
    (z : ℝ → Fin N → ExtendedQuadrotorAgent) : Prop where
  /-- Base rigid-body quadrotor trajectory equations `(1)`–`(3)`. -/
  base : IsQuadrotorTraj m J g₀ Δf Δτ (fun t i ↦ (z t i).f) τ (fun t ↦ extendedToBase (z t))
  /-- First thrust-integrator equation $\dot{f}_i = q_i$. -/
  deriv_f : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun s ↦ (z s i).f) (z t i).q (Set.Ici 0) t
  /-- Second thrust-integrator equation $\dot{q}_i = \nu_i$. -/
  deriv_q : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun s ↦ (z s i).q) (ν t i) (Set.Ici 0) t
  /-- Translational perturbation regularity $\Delta_{f,i}(p_i, v_i) \in C^2$. -/
  Δf_c2 : ∀ i, ContDiff ℝ 2 (fun pv : Vec3 × Vec3 ↦ Δf i pv.1 pv.2)

private lemma hasDerivWithinAt_mat_mulVec {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M' : Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → Vec3} {v' : Vec3} {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r ↦ WithLp.toLp 2 (M r *ᵥ (v r).ofLp))
      (WithLp.toLp 2 (M' *ᵥ (v t).ofLp + M t *ᵥ v'.ofLp)) s t := by
  have hM_coord : ∀ k c : Fin 3, HasDerivWithinAt (fun r ↦ M r k c) (M' k c) s t :=
    fun k c ↦ (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hM) k)) c
  have hv_coord : ∀ c : Fin 3, HasDerivWithinAt (fun r ↦ (v r) c) (v' c) s t := fun c ↦
    ((EuclideanSpace.proj c : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hv)
  have hcoord : HasDerivWithinAt (fun r (k : Fin 3) ↦ (M r *ᵥ (v r).ofLp) k)
      (M' *ᵥ (v t).ofLp + M t *ᵥ v'.ofLp) s t := by
    rw [hasDerivWithinAt_pi]
    intro k
    have hsum := HasDerivWithinAt.sum (u := (Finset.univ : Finset (Fin 3))) fun c _ ↦
      (hM_coord k c).mul (hv_coord c)
    convert hsum using 1
    · ext r; simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivWithinAt
    t hcoord

private lemma hasDerivWithinAt_mat_mul_const {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M' : Matrix (Fin 3) (Fin 3) ℝ} (C : Matrix (Fin 3) (Fin 3) ℝ) {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' s t) :
    HasDerivWithinAt (fun r ↦ M r * C) (M' * C) s t := by
  have hM_coord : ∀ k c : Fin 3, HasDerivWithinAt (fun r ↦ M r k c) (M' k c) s t :=
    fun k c ↦ (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hM) k)) c
  refine hasDerivWithinAt_pi.mpr fun k ↦ hasDerivWithinAt_pi.mpr fun l ↦ ?_
  have hsum := HasDerivWithinAt.sum (u := (Finset.univ : Finset (Fin 3))) fun c _ ↦
    (hM_coord k c).mul_const (C c l)
  convert hsum using 1
  · ext r; simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]

private lemma hat_e3_anticomm (Ω : Vec3) : hat Ω *ᵥ e3.ofLp = -((hat e3) *ᵥ Ω.ofLp) := by
  ext k
  fin_cases k <;> simp [hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e3_apply]

theorem hasDerivWithinAt_thrustDir {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ thrustDir (z s i).R)
      (thrustDirDeriv (z t i).R (z t i).Ω) (Set.Ici 0) t := by
  have hc := hasDerivWithinAt_mat_mulVec (htraj.base.deriv_R i t ht)
    (hasDerivWithinAt_const t (Set.Ici 0) e3)
  have heq : (fun s ↦ thrustDir (z s i).R) =
      fun s ↦ WithLp.toLp 2 ((z s i).R.1 *ᵥ e3.ofLp) := by
    ext s k; simp [thrustDir_def, rotMulVec_apply]
  rw [heq]
  refine hc.congr_deriv ?_
  ext k
  change (((z t i).R.1 * hat (z t i).Ω) *ᵥ e3.ofLp + (z t i).R.1 *ᵥ (0 : Vec3).ofLp) k =
    (-(((z t i).R.1 * hat e3) *ᵥ (z t i).Ω.ofLp)) k
  rw [show (0 : Vec3).ofLp = 0 from rfl, Matrix.mulVec_zero, add_zero,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hat_e3_anticomm, Matrix.mulVec_neg,
    Pi.neg_apply]

theorem hasDerivWithinAt_thrustDirDeriv {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ thrustDirDeriv (z s i).R (z s i).Ω)
      (thrustDirSecondDerivRef (J i) (z t i).toQuadrotorAgent (τ t i) -
        WithLp.toLp 2 (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ
          (Δτ i (z t i).toQuadrotorAgent).ofLp))
      (Set.Ici 0) t := by
  have hM : HasDerivWithinAt (fun s ↦ (z s i).R.1 * hat e3)
      ((z t i).R.1 * hat (z t i).Ω * hat e3) (Set.Ici 0) t :=
    hasDerivWithinAt_mat_mul_const (hat e3) (htraj.base.deriv_R i t ht)
  have hmv := (hasDerivWithinAt_mat_mulVec hM (htraj.base.deriv_Ω i t ht)).neg
  have heq : (fun s ↦ thrustDirDeriv (z s i).R (z s i).Ω) =
      fun s ↦ -WithLp.toLp 2 (((z s i).R.1 * hat e3) *ᵥ (z s i).Ω.ofLp) := by
    ext s k; rfl
  rw [heq]
  refine hmv.congr_deriv ?_
  ext k
  simp only [PiLp.neg_apply, PiLp.sub_apply, thrustDirSecondDerivRef, rotThrustDrift_def,
    extendedToBase_apply]
  have hmul : (((z t i).R.1 * hat e3) *ᵥ ((J i)⁻¹ *ᵥ
      ((τ t i + Δτ i (z t i).toQuadrotorAgent -
        cross3 (z t i).Ω (WithLp.toLp 2 (J i *ᵥ (z t i).Ω.ofLp))).ofLp))) k =
      (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ (τ t i).ofLp) k +
      (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ (Δτ i (z t i).toQuadrotorAgent).ofLp) k -
      (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ
        (cross3 (z t i).Ω (WithLp.toLp 2 (J i *ᵥ (z t i).Ω.ofLp))).ofLp) k := by
    rw [Matrix.mulVec_mulVec]
    have hsplit : (τ t i + Δτ i (z t i).toQuadrotorAgent -
        cross3 (z t i).Ω (WithLp.toLp 2 (J i *ᵥ (z t i).Ω.ofLp))).ofLp =
        (τ t i).ofLp + (Δτ i (z t i).toQuadrotorAgent).ofLp -
          (cross3 (z t i).Ω (WithLp.toLp 2 (J i *ᵥ (z t i).Ω.ofLp))).ofLp := rfl
    rw [hsplit, Matrix.mulVec_sub, Matrix.mulVec_add]; rfl
  change -(((((z t i).R.1 * hat (z t i).Ω * hat e3) *ᵥ (z t i).Ω.ofLp) k +
      (((z t i).R.1 * hat e3) *ᵥ ((J i)⁻¹ *ᵥ ((τ t i + Δτ i (z t i).toQuadrotorAgent -
        cross3 (z t i).Ω (WithLp.toLp 2 (J i *ᵥ (z t i).Ω.ofLp))).ofLp))) k)) = _
  rw [hmul]
  change -((((z t i).R.1 * hat (z t i).Ω * hat e3) *ᵥ (z t i).Ω.ofLp) k +
      ((((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ (τ t i).ofLp) k +
        (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ (Δτ i (z t i).toQuadrotorAgent).ofLp) k -
        (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ
          (cross3 (z t i).Ω (WithLp.toLp 2 (J i *ᵥ (z t i).Ω.ofLp))).ofLp) k)) =
    (-(((z t i).R.1 * hat (z t i).Ω * hat e3) *ᵥ (z t i).Ω.ofLp) +
      ((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ
        (cross3 (z t i).Ω (WithLp.toLp 2 (J i *ᵥ (z t i).Ω.ofLp))).ofLp) k -
      (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ (τ t i).ofLp) k -
      (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ (Δτ i (z t i).toQuadrotorAgent).ofLp) k
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

theorem hasDerivWithinAt_specificThrust {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ specificThrust (m i) (z s i))
      (specificThrustDeriv (m i) (z t i)) (Set.Ici 0) t := by
  have hf := (htraj.deriv_f i t ht).div_const (m i)
  have hζ := hasDerivWithinAt_thrustDir htraj i ht
  refine (hf.smul hζ).congr_deriv ?_
  simp only [specificThrustDeriv]
  rw [add_comm]

theorem hasDerivWithinAt_specificThrustDeriv {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ specificThrustDeriv (m i) (z s i))
      ((ν t i / m i) • thrustDir (z t i).R +
        specificThrustSecondDerivDrift (m i) (J i) (z t i) -
        ((z t i).f / m i) • WithLp.toLp 2 (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ (τ t i).ofLp) -
        ((z t i).f / m i) • WithLp.toLp 2 (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ
          (Δτ i (z t i).toQuadrotorAgent).ofLp))
      (Set.Ici 0) t := by
  have h1 := ((htraj.deriv_q i t ht).div_const (m i)).smul (hasDerivWithinAt_thrustDir htraj i ht)
  have h2 := ((htraj.deriv_f i t ht).div_const (m i)).smul
    (hasDerivWithinAt_thrustDirDeriv htraj i ht)
  refine (h1.add h2).congr_deriv ?_
  simp only [specificThrustSecondDerivDrift, thrustDirSecondDerivRef, smul_sub]
  have hc : ((z t i).q / m i) • thrustDirDeriv (z t i).R (z t i).Ω +
      ((z t i).q / m i) • thrustDirDeriv (z t i).R (z t i).Ω =
      (2 * (z t i).q / m i) • thrustDirDeriv (z t i).R (z t i).Ω := by
    rw [← add_smul]; ring_nf
  rw [← hc]
  abel

/-- True translational acceleration $\dot{v}_i = \frac{f_i}{m_i} \zeta_i + g +
\frac{1}{m_i} \Delta_{f,i}(p_i, v_i)$. -/
noncomputable def velDerivTrue (m g₀ : ℝ) (Δf : Vec3 → Vec3 → Vec3)
    (z : ExtendedQuadrotorAgent) : Vec3 :=
  specificThrust m z + gravityVec g₀ + (1 / m) • Δf z.p z.v

/-- First time derivative of $\Delta_{f,i}(p_i, v_i)$ along the true dynamics:
$\dot{\Delta}_{f,i} = D\Delta_{f,i}(p_i, v_i)(v_i, \dot{v}_i)$. -/
noncomputable def forcePerturbDeriv (m g₀ : ℝ) (Δf : Vec3 → Vec3 → Vec3)
    (z : ExtendedQuadrotorAgent) : Vec3 :=
  (fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf pv.1 pv.2) (z.p, z.v))
    (z.v, velDerivTrue m g₀ Δf z)

/-- True second velocity derivative $\ddot{v}_i = \dot{a}_i + \frac{1}{m_i} \dot{\Delta}_{f,i}$
(independent of $w_i$). -/
noncomputable def velSecondDerivTrue (m g₀ : ℝ) (Δf : Vec3 → Vec3 → Vec3)
    (z : ExtendedQuadrotorAgent) : Vec3 :=
  specificThrustDeriv m z + (1 / m) • forcePerturbDeriv m g₀ Δf z

/-- Second time derivative of $\Delta_{f,i}(p_i, v_i)$ along the true dynamics (independent of
$w_i = (\nu_i, \tau_i)$). -/
noncomputable def forcePerturbSecondDeriv (m g₀ : ℝ) (Δf : Vec3 → Vec3 → Vec3)
    (z : ExtendedQuadrotorAgent) : Vec3 :=
  let u' := (z.v, velDerivTrue m g₀ Δf z)
  let u'' := (velDerivTrue m g₀ Δf z, velSecondDerivTrue m g₀ Δf z)
  (fderiv ℝ (fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf pv.1 pv.2)) (z.p, z.v)) u' u' +
    (fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf pv.1 pv.2) (z.p, z.v)) u''

theorem velDerivTrue_def (m g₀ : ℝ) (Δf : Vec3 → Vec3 → Vec3) (z : ExtendedQuadrotorAgent) :
    velDerivTrue m g₀ Δf z = specificThrust m z + gravityVec g₀ + (1 / m) • Δf z.p z.v := by
  rfl

theorem forcePerturbDeriv_def (m g₀ : ℝ) (Δf : Vec3 → Vec3 → Vec3)
    (z : ExtendedQuadrotorAgent) :
    forcePerturbDeriv m g₀ Δf z =
      (fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf pv.1 pv.2) (z.p, z.v))
        (z.v, velDerivTrue m g₀ Δf z) := by rfl

theorem velSecondDerivTrue_def (m g₀ : ℝ) (Δf : Vec3 → Vec3 → Vec3)
    (z : ExtendedQuadrotorAgent) :
    velSecondDerivTrue m g₀ Δf z =
      specificThrustDeriv m z + (1 / m) • forcePerturbDeriv m g₀ Δf z := by rfl

theorem forcePerturbSecondDeriv_def (m g₀ : ℝ) (Δf : Vec3 → Vec3 → Vec3)
    (z : ExtendedQuadrotorAgent) :
    forcePerturbSecondDeriv m g₀ Δf z =
      let u' := (z.v, velDerivTrue m g₀ Δf z)
      let u'' := (velDerivTrue m g₀ Δf z, velSecondDerivTrue m g₀ Δf z)
      (fderiv ℝ (fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf pv.1 pv.2)) (z.p, z.v)) u' u' +
        (fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf pv.1 pv.2) (z.p, z.v)) u'' := by rfl

theorem hasDerivWithinAt_forcePerturb {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ Δf i (z s i).p (z s i).v)
      (forcePerturbDeriv (m i) g₀ (Δf i) (z t i)) (Set.Ici 0) t := by
  have huv : HasDerivWithinAt (fun s ↦ ((z s i).p, (z s i).v))
      ((z t i).v, velDerivTrue (m i) g₀ (Δf i) (z t i)) (Set.Ici 0) t :=
    (htraj.base.deriv_p i t ht).prodMk (htraj.base.deriv_v i t ht)
  have hF : DifferentiableAt ℝ (fun pv : Vec3 × Vec3 ↦ Δf i pv.1 pv.2) ((z t i).p, (z t i).v) :=
    (htraj.Δf_c2 i).differentiable (by norm_num) _
  exact hF.hasFDerivAt.comp_hasDerivWithinAt t huv

theorem hasDerivWithinAt_velDerivTrue {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ velDerivTrue (m i) g₀ (Δf i) (z s i))
      (velSecondDerivTrue (m i) g₀ (Δf i) (z t i)) (Set.Ici 0) t := by
  have ha := hasDerivWithinAt_specificThrust htraj i ht
  have hd := (hasDerivWithinAt_forcePerturb htraj i ht).const_smul (1 / m i)
  convert (ha.add_const (gravityVec g₀)).add hd using 1
  · ext s k; simp [velDerivTrue]
  · simp [velSecondDerivTrue]

theorem hasDerivWithinAt_forcePerturbDeriv {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ forcePerturbDeriv (m i) g₀ (Δf i) (z s i))
      (forcePerturbSecondDeriv (m i) g₀ (Δf i) (z t i)) (Set.Ici 0) t := by
  have huv : HasDerivWithinAt (fun s ↦ ((z s i).p, (z s i).v))
      ((z t i).v, velDerivTrue (m i) g₀ (Δf i) (z t i)) (Set.Ici 0) t :=
    (htraj.base.deriv_p i t ht).prodMk (htraj.base.deriv_v i t ht)
  have hu' : HasDerivWithinAt (fun s ↦ ((z s i).v, velDerivTrue (m i) g₀ (Δf i) (z s i)))
      (velDerivTrue (m i) g₀ (Δf i) (z t i), velSecondDerivTrue (m i) g₀ (Δf i) (z t i))
      (Set.Ici 0) t :=
    (htraj.base.deriv_v i t ht).prodMk (hasDerivWithinAt_velDerivTrue htraj i ht)
  have hdf_c1 : ContDiff ℝ 1 (fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf i pv.1 pv.2)) :=
    (htraj.Δf_c2 i).fderiv_right (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf i pv.1 pv.2))
      ((z t i).p, (z t i).v) :=
    hdf_c1.differentiable (by norm_num) _
  have hL : HasDerivWithinAt
      (fun s ↦ fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf i pv.1 pv.2) ((z s i).p, (z s i).v))
      (fderiv ℝ (fderiv ℝ (fun pv : Vec3 × Vec3 ↦ Δf i pv.1 pv.2)) ((z t i).p, (z t i).v)
        ((z t i).v, velDerivTrue (m i) g₀ (Δf i) (z t i)))
      (Set.Ici 0) t :=
    hdf_diff.hasFDerivAt.comp_hasDerivWithinAt t huv
  exact hL.clm_apply hu'

/-! ### Pairwise Higher-Order Derivatives of $h_{ij}$ Along True Trajectories -/

/-- True relative acceleration $a_{ij}^{\mathrm{true}}(z) =
(a_i + \frac{1}{m_i}\Delta_{f,i}) - (a_j + \frac{1}{m_j}\Delta_{f,j})$. -/
noncomputable def relAccelTrue {N : ℕ} (m : Fin N → ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : Vec3 :=
  (specificThrust (m i) (z i) + (1 / m i) • Δf i (z i).p (z i).v) -
    (specificThrust (m j) (z j) + (1 / m j) • Δf j (z j).p (z j).v)

/-- First time derivative $\dot{a}_{ij}^{\mathrm{true}}(z)$ (independent of $w$). -/
noncomputable def relAccelDerivTrue {N : ℕ} (m : Fin N → ℝ) (g₀ : ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : Vec3 :=
  velSecondDerivTrue (m i) g₀ (Δf i) (z i) - velSecondDerivTrue (m j) g₀ (Δf j) (z j)

/-- Drift part of $\ddot{a}_{ij}^{\mathrm{true}}(z)$ (independent of $w = (\nu, \tau)$). -/
noncomputable def relAccelSecondDerivDriftTrue {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ : ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (Δτ : Fin N → QuadrotorAgent → Vec3) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : Vec3 :=
  (specificThrustSecondDerivDrift (m i) (J i) (z i) +
      (1 / m i) • forcePerturbSecondDeriv (m i) g₀ (Δf i) (z i) -
      ((z i).f / m i) • WithLp.toLp 2 (((z i).R.1 * hat e3 * (J i)⁻¹) *ᵥ
        (Δτ i (z i).toQuadrotorAgent).ofLp)) -
    (specificThrustSecondDerivDrift (m j) (J j) (z j) +
      (1 / m j) • forcePerturbSecondDeriv (m j) g₀ (Δf j) (z j) -
      ((z j).f / m j) • WithLp.toLp 2 (((z j).R.1 * hat e3 * (J j)⁻¹) *ᵥ
        (Δτ j (z j).toQuadrotorAgent).ofLp))

/-- First time derivative $\dot{h}_{ij}(z) = 2 \langle p_{ij}, v_{ij} \rangle$. -/
noncomputable def hDot {N : ℕ} (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : ℝ :=
  2 * ⟪relPos (extendedToBase z) i j, relVel (extendedToBase z) i j⟫_ℝ

/-- Second time derivative $\ddot{h}_{ij}^{\mathrm{true}}(z) = 2\|v_{ij}\|^2 +
2\langle p_{ij}, a_{ij}^{\mathrm{true}}(z) \rangle$. -/
noncomputable def hDDotTrue {N : ℕ} (m : Fin N → ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : ℝ :=
  2 * ‖relVel (extendedToBase z) i j‖ ^ 2 +
    2 * ⟪relPos (extendedToBase z) i j, relAccelTrue m Δf z i j⟫_ℝ

/-- Third time derivative $h_{ij}^{(3),\mathrm{true}}(z) =
6 \langle v_{ij}, a_{ij}^{\mathrm{true}} \rangle +
2 \langle p_{ij}, \dot{a}_{ij}^{\mathrm{true}} \rangle$. -/
noncomputable def h3DotTrue {N : ℕ} (m : Fin N → ℝ) (g₀ : ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : ℝ :=
  6 * ⟪relVel (extendedToBase z) i j, relAccelTrue m Δf z i j⟫_ℝ +
    2 * ⟪relPos (extendedToBase z) i j, relAccelDerivTrue m g₀ Δf z i j⟫_ℝ

/-- Drift term of the fourth time derivative $h_{ij}^{(4),\mathrm{true}}(z, w_{ij})$. -/
noncomputable def h4DotTrueDrift {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ : ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (Δτ : Fin N → QuadrotorAgent → Vec3) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : ℝ :=
  6 * ‖relAccelTrue m Δf z i j‖ ^ 2 +
    8 * ⟪relVel (extendedToBase z) i j, relAccelDerivTrue m g₀ Δf z i j⟫_ℝ +
    2 * ⟪relPos (extendedToBase z) i j, relAccelSecondDerivDriftTrue m J g₀ Δf Δτ z i j⟫_ℝ

theorem relAccelTrue_def {N : ℕ} (m : Fin N → ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    relAccelTrue m Δf z i j =
      (specificThrust (m i) (z i) + (1 / m i) • Δf i (z i).p (z i).v) -
        (specificThrust (m j) (z j) + (1 / m j) • Δf j (z j).p (z j).v) := by rfl

theorem relAccelDerivTrue_def {N : ℕ} (m : Fin N → ℝ) (g₀ : ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) :
    relAccelDerivTrue m g₀ Δf z i j =
      velSecondDerivTrue (m i) g₀ (Δf i) (z i) -
        velSecondDerivTrue (m j) g₀ (Δf j) (z j) := by rfl

theorem relAccelSecondDerivDriftTrue_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ : ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (Δτ : Fin N → QuadrotorAgent → Vec3) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) :
    relAccelSecondDerivDriftTrue m J g₀ Δf Δτ z i j =
      (specificThrustSecondDerivDrift (m i) (J i) (z i) +
          (1 / m i) • forcePerturbSecondDeriv (m i) g₀ (Δf i) (z i) -
          ((z i).f / m i) • WithLp.toLp 2 (((z i).R.1 * hat e3 * (J i)⁻¹) *ᵥ
            (Δτ i (z i).toQuadrotorAgent).ofLp)) -
        (specificThrustSecondDerivDrift (m j) (J j) (z j) +
          (1 / m j) • forcePerturbSecondDeriv (m j) g₀ (Δf j) (z j) -
          ((z j).f / m j) • WithLp.toLp 2 (((z j).R.1 * hat e3 * (J j)⁻¹) *ᵥ
            (Δτ j (z j).toQuadrotorAgent).ofLp)) := by rfl

theorem hDot_def {N : ℕ} (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    hDot z i j = 2 * ⟪relPos (extendedToBase z) i j, relVel (extendedToBase z) i j⟫_ℝ := by rfl

theorem hDDotTrue_def {N : ℕ} (m : Fin N → ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    hDDotTrue m Δf z i j =
      2 * ‖relVel (extendedToBase z) i j‖ ^ 2 +
        2 * ⟪relPos (extendedToBase z) i j, relAccelTrue m Δf z i j⟫_ℝ := by rfl

theorem h3DotTrue_def {N : ℕ} (m : Fin N → ℝ) (g₀ : ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    h3DotTrue m g₀ Δf z i j =
      6 * ⟪relVel (extendedToBase z) i j, relAccelTrue m Δf z i j⟫_ℝ +
        2 * ⟪relPos (extendedToBase z) i j, relAccelDerivTrue m g₀ Δf z i j⟫_ℝ := by rfl

theorem h4DotTrueDrift_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ : ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3)
    (Δτ : Fin N → QuadrotorAgent → Vec3) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) :
    h4DotTrueDrift m J g₀ Δf Δτ z i j =
      6 * ‖relAccelTrue m Δf z i j‖ ^ 2 +
        8 * ⟪relVel (extendedToBase z) i j, relAccelDerivTrue m g₀ Δf z i j⟫_ℝ +
        2 * ⟪relPos (extendedToBase z) i j,
          relAccelSecondDerivDriftTrue m J g₀ Δf Δτ z i j⟫_ℝ := by rfl

private lemma hasDerivWithinAt_relPos {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ relPos (extendedToBase (z s)) i j)
      (relVel (extendedToBase (z t)) i j) (Set.Ici 0) t := by
  have heq : (fun s ↦ relPos (extendedToBase (z s)) i j) =
      fun s ↦ (extendedToBase (z s) i).p - (extendedToBase (z s) j).p := by
    ext s; rw [relPos_def]
  have heq' : relVel (extendedToBase (z t)) i j =
      (extendedToBase (z t) i).v - (extendedToBase (z t) j).v := relVel_def _ i j
  rw [heq, heq']
  exact (htraj.base.deriv_p i t ht).sub (htraj.base.deriv_p j t ht)

private lemma hasDerivWithinAt_relVel {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ relVel (extendedToBase (z s)) i j)
      (relAccelTrue m Δf (z t) i j) (Set.Ici 0) t := by
  have heq : (fun s ↦ relVel (extendedToBase (z s)) i j) =
      fun s ↦ (extendedToBase (z s) i).v - (extendedToBase (z s) j).v := by
    ext s; rw [relVel_def]
  rw [heq]
  refine ((htraj.base.deriv_v i t ht).sub (htraj.base.deriv_v j t ht)).congr_deriv ?_
  simp only [relAccelTrue, specificThrust, extendedToBase_apply]
  abel

theorem hasDerivWithinAt_h0 {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ dMin : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ pairwiseBarrier dMin (extendedToBase (z s)) i j)
      (hDot (z t) i j) (Set.Ici 0) t :=
  hasDerivWithinAt_pairwiseBarrier htraj.base i j ht

theorem hasDerivWithinAt_hDot {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ hDot (z s) i j) (hDDotTrue m Δf (z t) i j) (Set.Ici 0) t := by
  have hpij := hasDerivWithinAt_relPos htraj i j ht
  have hvij := hasDerivWithinAt_relVel htraj i j ht
  refine ((hpij.inner ℝ hvij).const_mul 2).congr_deriv ?_
  simp only [hDDotTrue, real_inner_self_eq_norm_sq, real_inner_comm (relVel _ i j)]
  ring

theorem hasDerivWithinAt_hDDotTrue {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ hDDotTrue m Δf (z s) i j)
      (h3DotTrue m g₀ Δf (z t) i j) (Set.Ici 0) t := by
  have hpij := hasDerivWithinAt_relPos htraj i j ht
  have hvij := hasDerivWithinAt_relVel htraj i j ht
  have haij : HasDerivWithinAt (fun s ↦ relAccelTrue m Δf (z s) i j)
      (relAccelDerivTrue m g₀ Δf (z t) i j) (Set.Ici 0) t := by
    have hi := (hasDerivWithinAt_specificThrust htraj i ht).add
      ((hasDerivWithinAt_forcePerturb htraj i ht).const_smul (1 / m i))
    have hj := (hasDerivWithinAt_specificThrust htraj j ht).add
      ((hasDerivWithinAt_forcePerturb htraj j ht).const_smul (1 / m j))
    exact hi.sub hj
  have hn := ((hvij.inner ℝ hvij).const_mul 2).add ((hpij.inner ℝ haij).const_mul 2)
  have heq : (fun s ↦ hDDotTrue m Δf (z s) i j) =
      fun s ↦ 2 * ⟪relVel (extendedToBase (z s)) i j, relVel (extendedToBase (z s)) i j⟫_ℝ +
        2 * ⟪relPos (extendedToBase (z s)) i j, relAccelTrue m Δf (z s) i j⟫_ℝ := by
    ext s; simp only [hDDotTrue, real_inner_self_eq_norm_sq]
  rw [heq]
  refine hn.congr_deriv ?_
  simp only [h3DotTrue, real_inner_comm (relAccelTrue _ _ _ _ _)]
  ring

theorem hasDerivWithinAt_h3DotTrue {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ h3DotTrue m g₀ Δf (z s) i j)
      (h4DotTrueDrift m J g₀ Δf Δτ (z t) i j +
        ⟪extendedInputRow m J (z t) i j,
          pairExtendedInput (ν t i, τ t i) (ν t j, τ t j)⟫_ℝ)
      (Set.Ici 0) t := by
  have hpij := hasDerivWithinAt_relPos htraj i j ht
  have hvij := hasDerivWithinAt_relVel htraj i j ht
  have haij : HasDerivWithinAt (fun s ↦ relAccelTrue m Δf (z s) i j)
      (relAccelDerivTrue m g₀ Δf (z t) i j) (Set.Ici 0) t :=
    ((hasDerivWithinAt_specificThrust htraj i ht).add
      ((hasDerivWithinAt_forcePerturb htraj i ht).const_smul (1 / m i))).sub
      ((hasDerivWithinAt_specificThrust htraj j ht).add
        ((hasDerivWithinAt_forcePerturb htraj j ht).const_smul (1 / m j)))
  have hdaij : HasDerivWithinAt (fun s ↦ relAccelDerivTrue m g₀ Δf (z s) i j)
      (relAccelSecondDerivDriftTrue m J g₀ Δf Δτ (z t) i j +
        (((ν t i / m i) • thrustDir (z t i).R -
            ((z t i).f / m i) • WithLp.toLp 2 (((z t i).R.1 * hat e3 * (J i)⁻¹) *ᵥ
              (τ t i).ofLp)) -
          ((ν t j / m j) • thrustDir (z t j).R -
            ((z t j).f / m j) • WithLp.toLp 2 (((z t j).R.1 * hat e3 * (J j)⁻¹) *ᵥ
              (τ t j).ofLp))))
      (Set.Ici 0) t := by
    have hi := (hasDerivWithinAt_specificThrustDeriv htraj i ht).add
      ((hasDerivWithinAt_forcePerturbDeriv htraj i ht).const_smul (1 / m i))
    have hj := (hasDerivWithinAt_specificThrustDeriv htraj j ht).add
      ((hasDerivWithinAt_forcePerturbDeriv htraj j ht).const_smul (1 / m j))
    refine (hi.sub hj).congr_deriv ?_
    simp only [relAccelSecondDerivDriftTrue]
    abel
  refine (((hvij.inner ℝ haij).const_mul 6).add ((hpij.inner ℝ hdaij).const_mul 2)).congr_deriv ?_
  set pij := relPos (extendedToBase (z t)) i j
  set wi : ExtendedInput := (ν t i, τ t i)
  set wj : ExtendedInput := (ν t j, τ t j)
  have hinner_M : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3),
      ⟪pij, WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℝ = ∑ k : Fin 3, (Mᵀ *ᵥ pij.ofLp) k * v k := fun M v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.transpose_apply]
    ring
  rw [inner_add_right, inner_sub_right, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    hinner_M, hinner_M]
  simp only [h4DotTrueDrift, ← real_inner_self_eq_norm_sq, extendedInputRow_def,
    pairExtendedInput_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_eight,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [pij, wi, wj]
  ring

theorem h4DotTrueDrift_ref_eq {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ : ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) :
    h4DotTrueDrift m J g₀ (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) z i j =
      fourthOrderRefDrift m J z i j := by
  have hzero : ∀ (k : Fin N) (a : ExtendedQuadrotorAgent),
      forcePerturbSecondDeriv (m k) g₀ (fun _ _ ↦ (0 : Vec3)) a = 0 := fun k a ↦ by
    simp [forcePerturbSecondDeriv]
  simp only [h4DotTrueDrift, fourthOrderRefDrift, relAccelTrue, relAccelDerivTrue,
    relAccelSecondDerivDriftTrue, velSecondDerivTrue, forcePerturbDeriv,
    smul_zero, add_zero, hzero, real_inner_self_eq_norm_sq]
  simp [WithLp.toLp_zero]

end Papers.arxiv_2609_19362
