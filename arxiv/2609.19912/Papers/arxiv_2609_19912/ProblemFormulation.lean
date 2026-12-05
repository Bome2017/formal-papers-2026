module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorit Geurts, Danilo Saccani, Melanie N.
   Zeilinger, Andrea Carron, "Distributed Model Predictive Control with Connectivity-based
   Contracts", arXiv:2609.19912 (v1), https://arxiv.org/abs/2609.19912v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.Optimization.Control.StateRollout

/-!
# Problem Formulation: Connectivity-Constrained Multi-Agent MPC

This module formalizes Section II (`\section{Problem formulation}`) and the
kinematic bicycle position-invariance model in Section IV-A of J. Geurts, D. Saccani,
M. N. Zeilinger, and A. Carron, *"Distributed Model Predictive Control with Connectivity-based
Contracts"*, `arXiv:2609.19912v1`.

## Main declarations

- `Euc`, `posProjMatrix`, `posProj`, `posEmbed`, `swarmPosProj`, `SwarmSystem`,
  `SwarmSystem.agentPos`, `SwarmSystem.agentEmbed`, `SwarmSystem.jointPos`,
  `SwarmSystem.agentStateRollout`, `SwarmSystem.agentPosRollout`: discrete-time agent dynamics,
  position projection $C_i = [I_{n_p}\ 0]$, translation embedding $\varphi_i(\Delta p)$, and
  rollouts bridged to `Dynamics.stateRollout` and `Dynamics.rolledOutOutput`.
- `SwarmSystem.PositionInvariant`, `SwarmSystem.PositionInvariantOn`,
  `SwarmSystem.PositionInvariant.agentStateRollout_add_agentEmbed`,
  `SwarmSystem.PositionInvariant.steadyState_translate`: Assumption 1 and
  its rollout/equilibrium consequences.
- `kinematicBicycleStep`, `kinematicBicycleStep_position_invariant`, `kinematicBicycleODE`,
  `rk4Step_position_invariant`, `kinematicBicycleRK4Step_position_invariant`: Euler and canonical
  fourth-order Runge--Kutta (`rk4Step`) verification of Assumption 1 for the kinematic bicycle
  model of Section IV-A.
- `SwarmSystem.SatisfiesLocalConstraints`, `SwarmSystem.SatisfiesCollisionConstraint`,
  `commGraph`, `commNeighbors`, `commLaplacian`, `fiedlerEigenvalue`,
  `fiedlerEigenvalue_eq_ascLapEigenvalue_one`, `fiedlerEigenvalue_pos_iff_connected`,
  `fiedlerEigenvalue_pos_of_connected_subgraph`: constraints, time-varying communication graph
  $\mathcal{G}(p(t))$, Laplacian $L(p(t))$, and Fiedler eigenvalue $\lambda_2(L(p(t)))$.
- `SwarmSystem.centralizedCost`, `SwarmSystem.CentralizedFHOCPFeasible`,
  `SwarmSystem.IsCentralizedFHOCPOptimal`: centralized FHOCP (Equations 11a–11g).

## Source correspondence

- Section II, Equations 1–2 (`\label{eq:agent_dyn}`, `main.tex:278–288`):
  `posProjMatrix`, `posProj`, `posEmbed`, `SwarmSystem`, `SwarmSystem.agentStateRollout`,
  `SwarmSystem.agentPosRollout`.
- Section II, Assumption 1, Equation 3 (`\label{ass:posinv}`,
  `main.tex:290–307`): `SwarmSystem.PositionInvariant`, `SwarmSystem.PositionInvariantOn`,
  `SwarmSystem.PositionInvariant.agentStateRollout_add_agentEmbed`,
  `SwarmSystem.PositionInvariant.steadyState_translate`.
- Section II, Equations 4–5 (`\label{eq:local_constraints}`,
  `main.tex:309–325`): `SwarmSystem.SatisfiesLocalConstraints`,
  `SwarmSystem.SatisfiesCollisionConstraint`.
- Section II-A, Equations 6–10 (`\label{eq:connectivity_constraint}`, `main.tex:327–360`):
  `commGraph`, `commNeighbors`, `commLaplacian`, `fiedlerEigenvalue`,
  `fiedlerEigenvalue_eq_ascLapEigenvalue_one`, `fiedlerEigenvalue_pos_iff_connected`,
  `fiedlerEigenvalue_pos_of_connected_subgraph`.
- Section II-B, Equations 11a–11g (`\label{eq:centralized_fhocp}`, `main.tex:363–404`):
  `SwarmSystem.centralizedCost`, `SwarmSystem.CentralizedFHOCPFeasible`,
  `SwarmSystem.IsCentralizedFHOCPOptimal`.
- Section IV-A (`main.tex:1023–1028`): `kinematicBicycleStep`,
  `kinematicBicycleStep_position_invariant`, `kinematicBicycleODE`, `rk4Step_position_invariant`,
  `kinematicBicycleRK4Step_position_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19912

open Matrix SimpleGraph PaperLib.Dynamics
open scoped BigOperators

variable {M : Type*}

/-! ## Section II: State, Input, and Position Carriers and Projection Operators -/

/-- Canonical Euclidean space $\mathbb{R}^d$ equipped with the $\ell_2$ inner product and norm. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The block position projection matrix $C_i = [I_{n_p}\ 0] \in \mathbb{R}^{n_p \times n_i}$
extracting the first $n_p$ position coordinates of a state vector in $\mathbb{R}^{n_i}$
(Section II, p. 2). -/
def posProjMatrix (n_p n_i : ℕ) : Matrix (Fin n_p) (Fin n_i) ℝ :=
  Matrix.of fun r c ↦ if (r : ℕ) = (c : ℕ) then 1 else 0

@[simp]
theorem posProjMatrix_apply (n_p n_i : ℕ) (r : Fin n_p) (c : Fin n_i) :
    posProjMatrix n_p n_i r c = if (r : ℕ) = (c : ℕ) then 1 else 0 := rfl

/-- The linear position projection map $C_i : \mathbb{R}^{n_i} \to \mathbb{R}^{n_p}$ assigning to a
state $x_i \in \mathbb{R}^{n_i}$ its position $p_i = C_i x_i \in \mathbb{R}^{n_p}$
(Equation 2). -/
noncomputable def posProj (n_p n_i : ℕ) : Euc n_i →ₗ[ℝ] Euc n_p where
  toFun x := WithLp.toLp 2 fun r : Fin n_p ↦
    if h : (r : ℕ) < n_i then x ⟨r, h⟩ else 0
  map_add' x y := by
    ext r
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    ext r
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
theorem posProj_apply (n_p n_i : ℕ) (x : Euc n_i) (r : Fin n_p) :
    posProj n_p n_i x r = if h : (r : ℕ) < n_i then x ⟨r, h⟩ else 0 := rfl

/-- When $n_p \le n_i$, the $r$-th coordinate of $C_i x_i$ is the $r$-th entry of $x_i$. -/
theorem posProj_apply_of_le {n_p n_i : ℕ} (hnp : n_p ≤ n_i) (x : Euc n_i) (r : Fin n_p) :
    posProj n_p n_i x r = x (Fin.castLE hnp r) := by
  have hr : (r : ℕ) < n_i := lt_of_lt_of_le r.isLt hnp
  simp [posProj_apply, hr, Fin.castLE]

/-- The linear map `posProj n_p n_i` agrees coordinatewise with multiplication by the block matrix
$C_i = [I_{n_p}\ 0]$ (`posProjMatrix n_p n_i`). -/
theorem posProj_eq_posProjMatrix_mulVec (n_p n_i : ℕ) (x : Euc n_i) :
    (posProj n_p n_i x).ofLp = posProjMatrix n_p n_i *ᵥ x.ofLp := by
  ext r
  simp only [posProj_apply, mulVec, dotProduct, posProjMatrix_apply]
  by_cases hr : (r : ℕ) < n_i
  · simp only [hr, ↓reduceDIte]
    let c₀ : Fin n_i := ⟨r, hr⟩
    have hsum :
        (∑ c : Fin n_i, (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) * x c) =
          ∑ c : Fin n_i, if c = c₀ then x c else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c = c₀
      · subst hc
        simp [c₀]
      · have hne : (r : ℕ) ≠ (c : ℕ) := fun h ↦ hc (Fin.ext h.symm)
        simp [hc, hne]
    rw [hsum]
    simp [c₀]
  · simp only [hr, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : (r : ℕ) ≠ (c : ℕ) := fun h ↦ hr (h ▸ c.isLt)
    simp [hne]

/-- The position translation embedding $\varphi_i : \mathbb{R}^{n_p} \to \mathbb{R}^{n_i}$ defined
by $\varphi_i(\Delta p) := [\Delta p^\top\ 0^\top]^\top \in \mathbb{R}^{n_i}$
(Assumption 1). -/
noncomputable def posEmbed (n_p n_i : ℕ) : Euc n_p →ₗ[ℝ] Euc n_i where
  toFun Δp := WithLp.toLp 2 fun c : Fin n_i ↦
    if h : (c : ℕ) < n_p then Δp ⟨c, h⟩ else 0
  map_add' x y := by
    ext c
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    ext c
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
theorem posEmbed_apply (n_p n_i : ℕ) (Δp : Euc n_p) (c : Fin n_i) :
    posEmbed n_p n_i Δp c = if h : (c : ℕ) < n_p then Δp ⟨c, h⟩ else 0 := rfl

/-- The embedding $\varphi_i(\Delta p) = [\Delta p^\top\ 0^\top]^\top$ agrees coordinatewise with
multiplication by $C_i^\top$. -/
theorem posEmbed_eq_transpose_posProjMatrix_mulVec (n_p n_i : ℕ) (Δp : Euc n_p) :
    (posEmbed n_p n_i Δp).ofLp = (posProjMatrix n_p n_i)ᵀ *ᵥ Δp.ofLp := by
  ext c
  dsimp only [mulVec, dotProduct]
  simp only [posEmbed_apply, transpose_apply, posProjMatrix_apply]
  by_cases hc : (c : ℕ) < n_p
  · simp only [hc, ↓reduceDIte]
    let r₀ : Fin n_p := ⟨c, hc⟩
    have hsum :
        (∑ r : Fin n_p, (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) * Δp r) =
          ∑ r : Fin n_p, if r = r₀ then Δp r else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r = r₀
      · subst hr
        simp [r₀]
      · have hne : (r : ℕ) ≠ (c : ℕ) := fun h ↦ hr (Fin.ext h)
        simp [hr, hne]
    rw [hsum]
    simp [r₀]
  · simp only [hc, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (r : ℕ) ≠ (c : ℕ) := fun h ↦ hc (h ▸ r.isLt)
    simp [hne]

/-- When $n_p \le n_i$, projecting the embedded position vector recovers the translation:
$C_i \varphi_i(\Delta p) = \Delta p$. -/
@[simp]
theorem posProj_posEmbed {n_p n_i : ℕ} (hnp : n_p ≤ n_i) (Δp : Euc n_p) :
    posProj n_p n_i (posEmbed n_p n_i Δp) = Δp := by
  ext r
  have hr : (r : ℕ) < n_i := lt_of_lt_of_le r.isLt hnp
  simp [posProj_apply, posEmbed_apply, hr, r.isLt]

/-- Translating a state $x_i$ by $\varphi_i(\Delta p)$ shifts its projected position $C_i x_i$
by $\Delta p$: $C_i(x_i + \varphi_i(\Delta p)) = C_i x_i + \Delta p$. -/
@[simp]
theorem posProj_add_posEmbed {n_p n_i : ℕ} (hnp : n_p ≤ n_i) (x : Euc n_i) (Δp : Euc n_p) :
    posProj n_p n_i (x + posEmbed n_p n_i Δp) = posProj n_p n_i x + Δp := by
  rw [map_add, posProj_posEmbed hnp]

/-- Stacked swarm position operator $C = \mathrm{diag}(C_1, \ldots, C_M)$ mapping a joint state
profile $x : \prod_{i \in \mathcal{M}} \mathbb{R}^{n_i}$ to the joint position profile
$p = C x : \mathcal{M} \to \mathbb{R}^{n_p}$ (Section II-B, p. 2). -/
noncomputable def swarmPosProj {n : M → ℕ} (n_p : ℕ) (x : ∀ i : M, Euc (n i)) :
    M → Euc n_p :=
  fun i ↦ posProj n_p (n i) (x i)

@[simp]
theorem swarmPosProj_apply {n : M → ℕ} (n_p : ℕ) (x : ∀ i : M, Euc (n i)) (i : M) :
    swarmPosProj n_p x i = posProj n_p (n i) (x i) := rfl

/-! ## Section II: Multi-Agent System Model and Assumption 1 (Position Invariance) -/

/-- A multi-agent discrete-time dynamical system with local constraints and coupled collision
constraints as formulated in Section II (`\label{sec:problem}`, Equations 1–5):
- `n_p` is the dimension of the common position space $\mathbb{R}^{n_p}$,
- `n i` is the state dimension of agent $i \in \mathcal{M}$ with $n_p \le n_i$,
- `m i` is the input dimension of agent $i \in \mathcal{M}$,
- `f i : \mathbb{R}^{n_i} \to \mathbb{R}^{m_i} \to \mathbb{R}^{n_i}$ is the discrete-time state
  transition map $x_i(t+1) = f_i(x_i(t), u_i(t))$ (Equation 1),
- `X i \subseteq \mathbb{R}^{n_i}$ and `U i \subseteq \mathbb{R}^{m_i}$ are the local state and
  input constraint sets (Equation 4),
- `n_c` is the number of scalar collision-avoidance constraints and
  `c : (\mathcal{M} \to \mathbb{R}^{n_p}) \to (\text{Fin } n_c \to \mathbb{R})` is the coupled
  collision-avoidance map $c(p(t)) \le 0$ (Equation 5),
- `r_com` is the communication radius $r_{\mathrm{com}} > 0$ (Section II-A, Equation 6). -/
structure SwarmSystem (M : Type*) where
  /-- Common Euclidean position dimension $n_p$. -/
  n_p : ℕ
  /-- Per-agent state dimension $n_i$. -/
  n : M → ℕ
  /-- Each agent's state vector contains the $n_p$ position coordinates as its first $n_p$
  entries. -/
  hnp : ∀ i : M, n_p ≤ n i
  /-- Per-agent control input dimension $m_i$. -/
  m : M → ℕ
  /-- Per-agent discrete-time dynamics $f_i(x_i, u_i)$ (Equation 1). -/
  f : ∀ i : M, Euc (n i) → Euc (m i) → Euc (n i)
  /-- Per-agent admissible state constraint set $\mathcal{X}_i \subseteq \mathbb{R}^{n_i}$
  (Equation 4). -/
  X : ∀ i : M, Set (Euc (n i))
  /-- Per-agent admissible input constraint set $\mathcal{U}_i \subseteq \mathbb{R}^{m_i}$
  (Equation 4). -/
  U : ∀ i : M, Set (Euc (m i))
  /-- Number of coupled collision-avoidance inequality components $n_c$. -/
  n_c : ℕ
  /-- Coupled collision-avoidance constraint function $c : \mathbb{R}^{M n_p} \to \mathbb{R}^{n_c}$
  (Equation 5). -/
  c : (M → Euc n_p) → (Fin n_c → ℝ)
  /-- Communication radius $r_{\mathrm{com}}$ (Section II-A). -/
  r_com : ℝ
  /-- Strictly positive communication radius $r_{\mathrm{com}} > 0$. -/
  hr_com : 0 < r_com

namespace SwarmSystem

variable (sys : SwarmSystem M)

/-- Agent $i$'s position projection $C_i x_i \in \mathbb{R}^{n_p}$
(Equation 2). -/
noncomputable def agentPos (i : M) (x_i : Euc (sys.n i)) : Euc sys.n_p :=
  posProj sys.n_p (sys.n i) x_i

theorem agentPos_def (i : M) (x_i : Euc (sys.n i)) :
    sys.agentPos i x_i = posProj sys.n_p (sys.n i) x_i := rfl

/-- Agent $i$'s position translation embedding
$\varphi_i(\Delta p) = [\Delta p^\top\ 0^\top]^\top \in \mathbb{R}^{n_i}$
(Assumption 1). -/
noncomputable def agentEmbed (i : M) (Δp : Euc sys.n_p) : Euc (sys.n i) :=
  posEmbed sys.n_p (sys.n i) Δp

theorem agentEmbed_def (i : M) (Δp : Euc sys.n_p) :
    sys.agentEmbed i Δp = posEmbed sys.n_p (sys.n i) Δp := rfl

/-- Stacked swarm position vector $p = C x : \mathcal{M} \to \mathbb{R}^{n_p}$. -/
noncomputable def jointPos (x : ∀ i : M, Euc (sys.n i)) : M → Euc sys.n_p :=
  swarmPosProj sys.n_p x

@[simp]
theorem jointPos_apply (x : ∀ i : M, Euc (sys.n i)) (i : M) :
    sys.jointPos x i = sys.agentPos i (x i) := rfl

@[simp]
theorem agentPos_agentEmbed (i : M) (Δp : Euc sys.n_p) :
    sys.agentPos i (sys.agentEmbed i Δp) = Δp :=
  posProj_posEmbed (sys.hnp i) Δp

@[simp]
theorem agentPos_add_agentEmbed (i : M) (x_i : Euc (sys.n i)) (Δp : Euc sys.n_p) :
    sys.agentPos i (x_i + sys.agentEmbed i Δp) = sys.agentPos i x_i + Δp :=
  posProj_add_posEmbed (sys.hnp i) x_i Δp

/-- Decomposition of an agent state $x_i$ after shifting its position component to a target
position $p_{\mathrm{target}} \in \mathbb{R}^{n_p}$ via
$x_i + \varphi_i(p_{\mathrm{target}} - C_i x_i)$. -/
theorem agentPos_translate_to (i : M) (x_i : Euc (sys.n i)) (p_target : Euc sys.n_p) :
    sys.agentPos i (x_i + sys.agentEmbed i (p_target - sys.agentPos i x_i)) = p_target := by
  rw [sys.agentPos_add_agentEmbed, add_sub_cancel]

/-- Agent $i$'s open-loop state rollout from initial state $x_{i,0}$ under input sequence $u_i$,
expressed via the canonical `Dynamics.stateRollout` carrier (Equation 1). -/
def agentStateRollout (i : M) (x₀ : Euc (sys.n i)) (u : ℕ → Euc (sys.m i)) :
    ℕ → Euc (sys.n i) :=
  PaperLib.Dynamics.stateRollout (fun _ x v ↦ sys.f i x v) x₀ u

/-- Agent $i$'s open-loop position rollout $p_i(t) = C_i x_i(t)$, expressed via the canonical
`Dynamics.rolledOutOutput` carrier (Equations 1–2). -/
noncomputable def agentPosRollout (i : M) (x₀ : Euc (sys.n i)) (u : ℕ → Euc (sys.m i)) :
    ℕ → Euc sys.n_p :=
  PaperLib.Dynamics.rolledOutOutput
    (fun _ x _ ↦ sys.agentPos i x) (fun _ x v ↦ sys.f i x v) x₀ u

@[simp]
theorem agentStateRollout_zero (i : M) (x₀ : Euc (sys.n i)) (u : ℕ → Euc (sys.m i)) :
    sys.agentStateRollout i x₀ u 0 = x₀ :=
  PaperLib.Dynamics.stateRollout_zero _ x₀ u

@[simp]
theorem agentStateRollout_succ (i : M) (x₀ : Euc (sys.n i)) (u : ℕ → Euc (sys.m i)) (t : ℕ) :
    sys.agentStateRollout i x₀ u (t + 1) = sys.f i (sys.agentStateRollout i x₀ u t) (u t) :=
  PaperLib.Dynamics.stateRollout_succ _ x₀ u t

@[simp]
theorem agentPosRollout_apply (i : M) (x₀ : Euc (sys.n i)) (u : ℕ → Euc (sys.m i)) (t : ℕ) :
    sys.agentPosRollout i x₀ u t = sys.agentPos i (sys.agentStateRollout i x₀ u t) :=
  PaperLib.Dynamics.rolledOutOutput_apply _ _ x₀ u t

/-- **Assumption 1 (Position invariance)** (`\label{ass:posinv}`, Equation 3
`\label{eq:position_invariance}`):
For each agent $i \in \mathcal{M}$ and translation $\Delta p \in \mathbb{R}^{n_p}$,
$f_i(x_i + \varphi_i(\Delta p), u_i) = f_i(x_i, u_i) + \varphi_i(\Delta p)$. -/
def PositionInvariant : Prop :=
  ∀ (i : M) (x_i : Euc (sys.n i)) (u_i : Euc (sys.m i)) (Δp : Euc sys.n_p),
    sys.f i (x_i + sys.agentEmbed i Δp) u_i = sys.f i x_i u_i + sys.agentEmbed i Δp

/-- Admissible-domain formulation of **Assumption 1**: position invariance
holds for all admissible states $x_i \in \mathcal{X}_i$, admissible inputs $u_i \in \mathcal{U}_i$,
and translations $\Delta p \in \mathbb{R}^{n_p}$ such that
$x_i + \varphi_i(\Delta p) \in \mathcal{X}_i$. -/
def PositionInvariantOn : Prop :=
  ∀ (i : M) (x_i : Euc (sys.n i)) (u_i : Euc (sys.m i)) (Δp : Euc sys.n_p),
    x_i ∈ sys.X i → x_i + sys.agentEmbed i Δp ∈ sys.X i → u_i ∈ sys.U i →
    sys.f i (x_i + sys.agentEmbed i Δp) u_i = sys.f i x_i u_i + sys.agentEmbed i Δp

/-- Global position invariance (`PositionInvariant`) implies admissible-domain position invariance
(`PositionInvariantOn`). -/
theorem PositionInvariant.positionInvariantOn {sys : SwarmSystem M}
    (h : sys.PositionInvariant) :
    sys.PositionInvariantOn :=
  fun i x_i u_i Δp _ _ _ ↦ h i x_i u_i Δp

/-- Under Assumption 1 (`PositionInvariant`), multi-step state rollouts commute with any position
translation $\varphi_i(\Delta p)$. -/
theorem PositionInvariant.agentStateRollout_add_agentEmbed {sys : SwarmSystem M}
    (h : sys.PositionInvariant)
    (i : M) (x₀ : Euc (sys.n i)) (u : ℕ → Euc (sys.m i)) (Δp : Euc sys.n_p) (t : ℕ) :
    sys.agentStateRollout i (x₀ + sys.agentEmbed i Δp) u t =
      sys.agentStateRollout i x₀ u t + sys.agentEmbed i Δp := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [agentStateRollout_succ, ih, h, ← agentStateRollout_succ]

/-- Under Assumption 1 (`PositionInvariant`), translating the initial state by $\varphi_i(\Delta p)$
translates the entire rolled-out position trajectory by $\Delta p$. -/
theorem PositionInvariant.agentPosRollout_add_agentEmbed {sys : SwarmSystem M}
    (h : sys.PositionInvariant)
    (i : M) (x₀ : Euc (sys.n i)) (u : ℕ → Euc (sys.m i)) (Δp : Euc sys.n_p) (t : ℕ) :
    sys.agentPosRollout i (x₀ + sys.agentEmbed i Δp) u t =
      sys.agentPosRollout i x₀ u t + Δp := by
  rw [agentPosRollout_apply, h.agentStateRollout_add_agentEmbed, agentPos_add_agentEmbed,
    ← agentPosRollout_apply]

/-- Under Assumption 1 (`PositionInvariant`), any steady-state equilibrium
$(\bar x_i, \bar u_i)$ satisfying $\bar x_i = f_i(\bar x_i, \bar u_i)$ remains a steady-state
equilibrium with the same steady-state input $\bar u_i$ after any position translation
$\bar x_i + \varphi_i(\Delta p)$ (Section III-B, p. 4). -/
theorem PositionInvariant.steadyState_translate {sys : SwarmSystem M}
    (h : sys.PositionInvariant)
    (i : M) {x_bar : Euc (sys.n i)} {u_bar : Euc (sys.m i)}
    (hss : x_bar = sys.f i x_bar u_bar) (Δp : Euc sys.n_p) :
    x_bar + sys.agentEmbed i Δp = sys.f i (x_bar + sys.agentEmbed i Δp) u_bar := by
  rw [h i x_bar u_bar Δp, ← hss]

/-- Admissible-domain version of `PositionInvariant.steadyState_translate` under
`PositionInvariantOn` (Assumption 1, `main.tex:303`): for admissible $\bar x_i \in \mathcal{X}_i$,
$\bar x_i + \varphi_i(\Delta p) \in \mathcal{X}_i$, and $\bar u_i \in \mathcal{U}_i$, translating a
steady state preserves equilibrium with the same steady-state input $\bar u_i$. -/
theorem PositionInvariantOn.steadyState_translate {sys : SwarmSystem M}
    (h : sys.PositionInvariantOn)
    (i : M) {x_bar : Euc (sys.n i)} {u_bar : Euc (sys.m i)}
    (hx : x_bar ∈ sys.X i) (hu : u_bar ∈ sys.U i)
    (hss : x_bar = sys.f i x_bar u_bar) (Δp : Euc sys.n_p)
    (hx' : x_bar + sys.agentEmbed i Δp ∈ sys.X i) :
    x_bar + sys.agentEmbed i Δp = sys.f i (x_bar + sys.agentEmbed i Δp) u_bar := by
  rw [h i x_bar u_bar Δp hx hx' hu, ← hss]

/-- Local state and input constraint satisfaction at time $t$
(Equation 4):
$x_i(t) \in \mathcal{X}_i$ and $u_i(t) \in \mathcal{U}_i$ for all $i \in \mathcal{M}$. -/
def SatisfiesLocalConstraints (x : ∀ i : M, Euc (sys.n i)) (u : ∀ i : M, Euc (sys.m i)) : Prop :=
  ∀ i : M, x i ∈ sys.X i ∧ u i ∈ sys.U i

/-- Coupled collision-avoidance constraint satisfaction
(Equation 5): $c(p) \le 0$ componentwise. -/
def SatisfiesCollisionConstraint (p : M → Euc sys.n_p) : Prop :=
  sys.c p ≤ 0

@[simp]
theorem satisfiesCollisionConstraint_iff (p : M → Euc sys.n_p) :
    sys.SatisfiesCollisionConstraint p ↔ ∀ r : Fin sys.n_c, sys.c p r ≤ 0 :=
  Iff.rfl

end SwarmSystem

/-! ## Section IV-A: Kinematic Bicycle Model Satisfies Position Invariance -/

/-- Discrete-time Euler-integrated kinematic bicycle dynamics for miniature autonomous car-like
robots as described in Section IV-A (p. 5):
state $x_i = [p_{i,x}, p_{i,y}, \psi_i, v_i]^\top \in \mathbb{R}^4$ with position dimension
$n_p = 2$, heading $\psi_i$, velocity $v_i$, and control input
$u_i = [\delta_i, a_i]^\top \in \mathbb{R}^2$ (steering angle $\delta_i$, longitudinal acceleration
$a_i$) with sampling period $\Delta t$ and wheelbase $L_{\mathrm{wb}}$. -/
noncomputable def kinematicBicycleStep (dt L_wb : ℝ) (x : Euc 4) (u : Euc 2) : Euc 4 :=
  WithLp.toLp 2 fun k : Fin 4 ↦
    match k with
    | ⟨0, _⟩ => x 0 + dt * x 3 * Real.cos (x 2)
    | ⟨1, _⟩ => x 1 + dt * x 3 * Real.sin (x 2)
    | ⟨2, _⟩ => x 2 + dt * (x 3 / L_wb) * Real.tan (u 0)
    | ⟨3, _⟩ => x 3 + dt * u 1

/-- The discrete-time kinematic bicycle model of Section IV-A satisfies Assumption 1
(`eq:position_invariance`): its dynamics are invariant under arbitrary 2D translations
$\Delta p \in \mathbb{R}^2$ of the absolute position $(p_{i,x}, p_{i,y})$. -/
theorem kinematicBicycleStep_position_invariant (dt L_wb : ℝ)
    (x : Euc 4) (u : Euc 2) (Δp : Euc 2) :
    kinematicBicycleStep dt L_wb (x + posEmbed 2 4 Δp) u =
      kinematicBicycleStep dt L_wb x u + posEmbed 2 4 Δp := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | _ | _ | k
  · simp [kinematicBicycleStep, posEmbed_apply]
    ring
  · simp [kinematicBicycleStep, posEmbed_apply]
    ring
  · simp [kinematicBicycleStep, posEmbed_apply]
  · simp [kinematicBicycleStep, posEmbed_apply]
  · omega

/-- If a continuous-time vector field $g(x, u)$ is independent of absolute position
(i.e., $g(x + \varphi_i(\Delta p), u) = g(x, u)$), then its explicit fourth-order Runge--Kutta
discretization via canonical `_root_.rk4Step` satisfies **Assumption 1** (`eq:position_invariance`)
for any time coordinate $t_0 \in \mathbb{R}$ and step size `dt`. -/
theorem rk4Step_position_invariant {n_p n_i m_i : ℕ}
    (g : Euc n_i → Euc m_i → Euc n_i)
    (hg : ∀ x u Δp, g (x + posEmbed n_p n_i Δp) u = g x u)
    (dt t₀ : ℝ) (x : Euc n_i) (u : Euc m_i) (Δp : Euc n_p) :
    rk4Step (fun _ z ↦ g z u) dt t₀ (x + posEmbed n_p n_i Δp) =
      rk4Step (fun _ z ↦ g z u) dt t₀ x + posEmbed n_p n_i Δp := by
  have hg' : ∀ y : Euc n_i, g (x + posEmbed n_p n_i Δp + y) u = g (x + y) u := fun y ↦ by
    rw [add_right_comm]
    exact hg (x + y) u Δp
  rw [rk4Step_eq_add_div_six_smul, rk4Step_eq_add_div_six_smul]
  simp only [rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply]
  rw [hg x u Δp, hg', hg', hg']
  abel

/-- Continuous-time kinematic bicycle vector field for state
$x = [p_x, p_y, \psi, v]^\top \in \mathbb{R}^4$ and input
$u = [\delta, a]^\top \in \mathbb{R}^2$ (Section IV-A, lines 1024–1028). -/
noncomputable def kinematicBicycleODE (L_wb : ℝ) (x : Euc 4) (u : Euc 2) : Euc 4 :=
  WithLp.toLp 2 fun k : Fin 4 ↦
    match k with
    | ⟨0, _⟩ => x 3 * Real.cos (x 2)
    | ⟨1, _⟩ => x 3 * Real.sin (x 2)
    | ⟨2, _⟩ => (x 3 / L_wb) * Real.tan (u 0)
    | ⟨3, _⟩ => u 1

/-- The fourth-order Runge--Kutta discretization (`rk4Step`) of the kinematic bicycle model
(Section IV-A, line 1028) satisfies **Assumption 1** (`eq:position_invariance`). -/
theorem kinematicBicycleRK4Step_position_invariant (dt L_wb t₀ : ℝ)
    (x : Euc 4) (u : Euc 2) (Δp : Euc 2) :
    rk4Step (fun _ z ↦ kinematicBicycleODE L_wb z u) dt t₀ (x + posEmbed 2 4 Δp) =
      rk4Step (fun _ z ↦ kinematicBicycleODE L_wb z u) dt t₀ x + posEmbed 2 4 Δp := by
  refine rk4Step_position_invariant (kinematicBicycleODE L_wb) (fun x' u' Δp' ↦ ?_) dt t₀ x u Δp
  ext ⟨k, hk⟩
  rcases k with _ | _ | _ | _ | k
  · simp [kinematicBicycleODE, posEmbed_apply]
  · simp [kinematicBicycleODE, posEmbed_apply]
  · simp [kinematicBicycleODE, posEmbed_apply]
  · simp [kinematicBicycleODE, posEmbed_apply]
  · omega

/-! ## Section II-A: Communication Graph and Fiedler Eigenvalue (Equations 6–10) -/

/-- The time-varying undirected communication graph $\mathcal{G}(p) = (\mathcal{M}, \mathcal{E}(p))$
induced by agent positions $p : \mathcal{M} \to \mathbb{R}^{n_p}$ and communication radius
$r_{\mathrm{com}}$ (Equations 6–8):
$\mathcal{E}(p) = \{(i, j) \in \mathcal{M} \times \mathcal{M} :
i \ne j,\ \|p_j - p_i\|_2 \le r_{\mathrm{com}}\}$. -/
def commGraph {n_p : ℕ} (r_com : ℝ) (p : M → Euc n_p) : SimpleGraph M where
  Adj i j := i ≠ j ∧ ‖p j - p i‖ ≤ r_com
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem commGraph_adj {n_p : ℕ} (r_com : ℝ) (p : M → Euc n_p) (i j : M) :
    (commGraph r_com p).Adj i j ↔ i ≠ j ∧ ‖p j - p i‖ ≤ r_com := Iff.rfl

/-- Equivalent symmetric formulation of the communication edge relation using $\|p_i - p_j\|_2$. -/
theorem commGraph_adj_iff_norm_sub_le {n_p : ℕ} (r_com : ℝ) (p : M → Euc n_p) (i j : M) :
    (commGraph r_com p).Adj i j ↔ i ≠ j ∧ ‖p i - p j‖ ≤ r_com := by
  rw [commGraph_adj, norm_sub_rev]

/-- Classical decidability of adjacency in the communication proximity graph `commGraph`. -/
noncomputable instance instDecidableRelCommGraphAdj [DecidableEq M] {n_p : ℕ} (r_com : ℝ)
    (p : M → Euc n_p) : DecidableRel (commGraph r_com p).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ ‖p j - p i‖ ≤ r_com))

/-- Monotonicity of the communication graph $\mathcal{G}(p)$ with respect to the communication
radius $r_{\mathrm{com}}$: enlarging the communication radius adds edges. -/
theorem commGraph_mono_radius {n_p : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (p : M → Euc n_p) :
    commGraph r₁ p ≤ commGraph r₂ p :=
  fun _ _ h ↦ ⟨h.1, le_trans h.2 hr⟩

/-- Translation invariance of the communication graph $\mathcal{G}(p)$: shifting all agent
positions by a common vector $\Delta p \in \mathbb{R}^{n_p}$ leaves all pairwise relative
positions and hence $\mathcal{G}(p)$ unchanged. -/
@[simp]
theorem commGraph_translate {n_p : ℕ} (r_com : ℝ) (p : M → Euc n_p) (Δp : Euc n_p) :
    commGraph r_com (fun i ↦ p i + Δp) = commGraph r_com p := by
  ext i j
  simp [add_sub_add_right_eq_sub]

/-- The set of communication neighbors of agent $i$ at configuration $p$ (Equation 9):
$\mathcal{N}_i^{\mathcal{G}}(p) := \{j \in \mathcal{M} : (i, j) \in \mathcal{E}(p)\}$. -/
def commNeighbors {n_p : ℕ} (r_com : ℝ) (p : M → Euc n_p) (i : M) : Set M :=
  (commGraph r_com p).neighborSet i

@[simp]
theorem mem_commNeighbors_iff {n_p : ℕ} (r_com : ℝ) (p : M → Euc n_p) (i j : M) :
    j ∈ commNeighbors r_com p i ↔ i ≠ j ∧ ‖p j - p i‖ ≤ r_com := Iff.rfl

/-- The finite set of communication neighbors $\mathcal{N}_i^{\mathcal{G}}(p)$ when $\mathcal{M}$
is a finite index type. -/
noncomputable def commNeighborFinset [Fintype M] [DecidableEq M] {n_p : ℕ} (r_com : ℝ)
    (p : M → Euc n_p) (i : M) : Finset M :=
  (commGraph r_com p).neighborFinset i

@[simp]
theorem mem_commNeighborFinset_iff [Fintype M] [DecidableEq M] {n_p : ℕ} (r_com : ℝ)
    (p : M → Euc n_p) (i j : M) :
    j ∈ commNeighborFinset r_com p i ↔ i ≠ j ∧ ‖p j - p i‖ ≤ r_com := by
  simp [commNeighborFinset]

/-- The graph Laplacian matrix $L(p)$ of the communication network $\mathcal{G}(p)$
(Section II-A, p. 2). -/
noncomputable def commLaplacian [Fintype M] [DecidableEq M] {n_p : ℕ} (r_com : ℝ)
    (p : M → Euc n_p) : Matrix M M ℝ :=
  (commGraph r_com p).lapMatrix ℝ

/-- The Fiedler eigenvalue $\lambda_2(L(p))$ of the communication graph Laplacian $L(p)$
(Section II-A, Equation 10), defined via the canonical
`SimpleGraph.algebraicConnectivity` carrier. -/
noncomputable def fiedlerEigenvalue [Fintype M] {n_p : ℕ} (r_com : ℝ)
    (p : M → Euc n_p) : ℝ :=
  (commGraph r_com p).algebraicConnectivity

/-- The Fiedler eigenvalue $\lambda_2(L(p))$ coincides with the second-smallest ascending Laplacian
eigenvalue `SimpleGraph.ascLapEigenvalue ⟨1, ...⟩` of $\mathcal{G}(p)$ for any swarm with at least
two agents. -/
theorem fiedlerEigenvalue_eq_ascLapEigenvalue_one [Fintype M] [Nontrivial M] {n_p : ℕ}
    (r_com : ℝ) (p : M → Euc n_p) :
    fiedlerEigenvalue r_com p =
      (commGraph r_com p).ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ :=
  ((commGraph r_com p).ascLapEigenvalue_one_eq_algebraicConnectivity).symm

/-- Nonnegativity of the Fiedler eigenvalue: $\lambda_2(L(p)) \ge 0$. -/
theorem fiedlerEigenvalue_nonneg [Fintype M] {n_p : ℕ} (r_com : ℝ) (p : M → Euc n_p) :
    0 ≤ fiedlerEigenvalue r_com p :=
  (commGraph r_com p).algebraicConnectivity_nonneg

/-- **Fiedler Connectivity Characterization** (Section II-A, Equation 10):
For a swarm $\mathcal{M}$ with at least two agents, the communication graph $\mathcal{G}(p)$ is
connected if and only if the Fiedler eigenvalue $\lambda_2(L(p))$ is strictly positive:
$\lambda_2(L(p)) > 0 \iff \mathcal{G}(p)\text{ is connected}$. -/
theorem fiedlerEigenvalue_pos_iff_connected [Fintype M] [Nontrivial M] {n_p : ℕ}
    (r_com : ℝ) (p : M → Euc n_p) :
    0 < fiedlerEigenvalue r_com p ↔ (commGraph r_com p).Connected :=
  (commGraph r_com p).algebraicConnectivity_pos_iff_connected

/-- If a connected graph $\mathcal{T}$ on $\mathcal{M}$ is a spanning subgraph of the communication
graph $\mathcal{G}(p)$ (i.e. every edge $(i, j)$ of $\mathcal{T}$ satisfies
$\|p_j - p_i\|_2 \le r_{\mathrm{com}}$), then $\mathcal{G}(p)$ is connected and its Fiedler
eigenvalue satisfies $\lambda_2(L(p)) \ge \lambda_2(L(\mathcal{T})) > 0$. -/
theorem fiedlerEigenvalue_pos_of_connected_subgraph [Fintype M] [Nontrivial M] {n_p : ℕ}
    {r_com : ℝ} {p : M → Euc n_p} {T : SimpleGraph M}
    (hT : T.Connected) (hsub : T ≤ commGraph r_com p) :
    0 < fiedlerEigenvalue r_com p := by
  rw [fiedlerEigenvalue_pos_iff_connected]
  exact hT.mono hsub

/-- Monotonicity of the Fiedler eigenvalue under spanning subgraph inclusion
$\mathcal{T} \le \mathcal{G}(p)$: $\lambda_2(L(\mathcal{T})) \le \lambda_2(L(p))$. -/
theorem algebraicConnectivity_le_fiedlerEigenvalue_of_subgraph [Fintype M] {n_p : ℕ}
    {r_com : ℝ} {p : M → Euc n_p} {T : SimpleGraph M} (hsub : T ≤ commGraph r_com p) :
    T.algebraicConnectivity ≤ fiedlerEigenvalue r_com p :=
  SimpleGraph.algebraicConnectivity_mono hsub

/-! ## Section II-B: Centralized Finite-Horizon Optimal Control Problem (Equations 11a–11g) -/

namespace SwarmSystem

variable (sys : SwarmSystem M)

/-- The centralized finite-horizon objective cost
(Equation 11a):
$\sum_{k=0}^{N-1} \ell(x_{k|t}, u_{k|t}) + \ell_f(x_{N|t})$. -/
def centralizedCost (N : ℕ)
    (ℓ : (∀ i : M, Euc (sys.n i)) → (∀ i : M, Euc (sys.m i)) → ℝ)
    (ℓ_f : (∀ i : M, Euc (sys.n i)) → ℝ)
    (x_pred : ℕ → ∀ i : M, Euc (sys.n i))
    (u_pred : ℕ → ∀ i : M, Euc (sys.m i)) : ℝ :=
  (∑ k ∈ Finset.range N, ℓ (x_pred k) (u_pred k)) + ℓ_f (x_pred N)

theorem centralizedCost_def (N : ℕ)
    (ℓ : (∀ i : M, Euc (sys.n i)) → (∀ i : M, Euc (sys.m i)) → ℝ)
    (ℓ_f : (∀ i : M, Euc (sys.n i)) → ℝ)
    (x_pred : ℕ → ∀ i : M, Euc (sys.n i))
    (u_pred : ℕ → ∀ i : M, Euc (sys.m i)) :
    sys.centralizedCost N ℓ ℓ_f x_pred u_pred =
      (∑ k ∈ Finset.range N, ℓ (x_pred k) (u_pred k)) + ℓ_f (x_pred N) := rfl

variable [Fintype M]

/-- **Centralized FHOCP Feasibility** (Section II-B, Equations 11b–11g):
At time $t$ with current swarm state $x_t$, a predicted joint state trajectory
$x_{0:N|t}$ and input trajectory $u_{0:N-1|t}$ over horizon $N \in \mathbb{N}$ satisfy:
- `(init)` Equation 11b:
  $x_{i,0|t} = x_i(t)$ for all $i \in \mathcal{M}$,
- `(dyn)` Equation 11c:
  $x_{i,k+1|t} = f_i(x_{i,k|t}, u_{i,k|t})$ for all $i \in \mathcal{M}$ and
  $k \in \mathbb{N}_0^{N-1}$,
- `(input_mem)` Equation 11d:
  $u_{i,k|t} \in \mathcal{U}_i$ for all $i \in \mathcal{M}$ and $k \in \mathbb{N}_0^{N-1}$,
- `(state_mem)` Equation 11e:
  $x_{i,k|t} \in \mathcal{X}_i$ for all $i \in \mathcal{M}$ and $k \in \mathbb{N}_0^N$,
- `(collision)` Equation 11f:
  $c(p_{k|t}) \le 0$ for all $k \in \mathbb{N}_0^N$, where $p_{k|t} = C x_{k|t}$,
- `(connectivity)` Equation 11g:
  $\lambda_2(L(p_{k|t})) > 0$ for all $k \in \mathbb{N}_0^N$. -/
structure CentralizedFHOCPFeasible (N : ℕ) (x_t : ∀ i : M, Euc (sys.n i))
    (x_pred : ℕ → ∀ i : M, Euc (sys.n i))
    (u_pred : ℕ → ∀ i : M, Euc (sys.m i)) : Prop where
  /-- Equation 11b: $x_{i,0|t} = x_i(t)$. -/
  init : ∀ i : M, x_pred 0 i = x_t i
  /-- Equation 11c:
  $x_{i,k+1|t} = f_i(x_{i,k|t}, u_{i,k|t})$ for $k < N$. -/
  dyn : ∀ (i : M) (k : ℕ), k < N → x_pred (k + 1) i = sys.f i (x_pred k i) (u_pred k i)
  /-- Equation 11d:
  $u_{i,k|t} \in \mathcal{U}_i$ for $k < N$. -/
  input_mem : ∀ (i : M) (k : ℕ), k < N → u_pred k i ∈ sys.U i
  /-- Equation 11e:
  $x_{i,k|t} \in \mathcal{X}_i$ for $k \le N$. -/
  state_mem : ∀ (i : M) (k : ℕ), k ≤ N → x_pred k i ∈ sys.X i
  /-- Equation 11f:
  $c(p_{k|t}) \le 0$ for $k \le N$. -/
  collision : ∀ k : ℕ, k ≤ N → sys.SatisfiesCollisionConstraint (sys.jointPos (x_pred k))
  /-- Equation 11g:
  $\lambda_2(L(p_{k|t})) > 0$ for $k \le N$. -/
  connectivity : ∀ k : ℕ, k ≤ N → 0 < fiedlerEigenvalue sys.r_com (sys.jointPos (x_pred k))

/-- Along any feasible solution of the centralized FHOCP (Equations 11b–11c), each agent's
predicted state trajectory $x_{i,k|t}$ coincides with the open-loop rollout
`sys.agentStateRollout` for all $k \le N$. -/
theorem CentralizedFHOCPFeasible.eq_agentStateRollout
    {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {x_pred : ℕ → ∀ i : M, Euc (sys.n i)}
    {u_pred : ℕ → ∀ i : M, Euc (sys.m i)}
    (hfeas : sys.CentralizedFHOCPFeasible N x_t x_pred u_pred)
    (i : M) {k : ℕ} (hk : k ≤ N) :
    x_pred k i = sys.agentStateRollout i (x_t i) (fun s ↦ u_pred s i) k :=
  PaperLib.Dynamics.eq_stateRollout_of_lt (x := fun s ↦ x_pred s i)
    (hfeas.init i) (fun s hs ↦ hfeas.dyn i s hs) hk

/-- Along any feasible solution of the centralized FHOCP, the predicted communication graph
$\mathcal{G}(p_{k|t})$ is connected at every prediction step $k \in \mathbb{N}_0^N$. -/
theorem CentralizedFHOCPFeasible.commGraph_connected [Nontrivial M]
    {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {x_pred : ℕ → ∀ i : M, Euc (sys.n i)}
    {u_pred : ℕ → ∀ i : M, Euc (sys.m i)}
    (hfeas : sys.CentralizedFHOCPFeasible N x_t x_pred u_pred)
    {k : ℕ} (hk : k ≤ N) :
    (commGraph sys.r_com (sys.jointPos (x_pred k))).Connected :=
  (fiedlerEigenvalue_pos_iff_connected sys.r_com (sys.jointPos (x_pred k))).mp
    (hfeas.connectivity k hk)

/-- Optimality predicate for the centralized FHOCP (Equations 11a–11g): $(x^\star_{0:N|t},
u^\star_{0:N-1|t})$ is feasible and minimizes
the centralized cost (Equation 11a) over all feasible trajectories. -/
def IsCentralizedFHOCPOptimal (N : ℕ)
    (ℓ : (∀ i : M, Euc (sys.n i)) → (∀ i : M, Euc (sys.m i)) → ℝ)
    (ℓ_f : (∀ i : M, Euc (sys.n i)) → ℝ)
    (x_t : ∀ i : M, Euc (sys.n i))
    (x_star : ℕ → ∀ i : M, Euc (sys.n i))
    (u_star : ℕ → ∀ i : M, Euc (sys.m i)) : Prop :=
  sys.CentralizedFHOCPFeasible N x_t x_star u_star ∧
    ∀ (x_pred : ℕ → ∀ i : M, Euc (sys.n i)) (u_pred : ℕ → ∀ i : M, Euc (sys.m i)),
      sys.CentralizedFHOCPFeasible N x_t x_pred u_pred →
      sys.centralizedCost N ℓ ℓ_f x_star u_star ≤ sys.centralizedCost N ℓ ℓ_f x_pred u_pred

end SwarmSystem

end Papers.arxiv_2609_19912
