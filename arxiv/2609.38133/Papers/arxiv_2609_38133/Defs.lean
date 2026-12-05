module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Lin, Magnus Egerstedt, Fabio
   Pasqualetti, "Multi-Agent Flow Matching with Decoupled Generative Guidance", arXiv:2609.38133
   (v1), https://arxiv.org/abs/2609.38133v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ExtendedClassK
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Multi-Agent Flow Matching and Disentangled Control Guidance: Formulation

Core carriers, dynamical definitions, differential chain rules, factor-graph incidence structures,
and positive-definite quadratic program primitives for *Multi-Agent Flow Matching with Decoupled
Generative Guidance* (`arXiv:2609.38133v1`).

## Main declarations

- `Papers.arxiv_2609_38133.AgentState`, `Papers.arxiv_2609_38133.JointState`,
  `Papers.arxiv_2609_38133.SubState`: Euclidean single-agent, joint $N$-agent, and factor-subset
  generative state spaces equipped with the Euclidean $L^2$ norm.
- `Papers.arxiv_2609_38133.jointDomain`, `Papers.arxiv_2609_38133.subDomain`,
  `Papers.arxiv_2609_38133.subStateRestrict`: state-domain products $\mathcal{Z}^N$ and
  subvector projections $\mathbf{z}_{\mathcal{S}}$.
- `Papers.arxiv_2609_38133.marginalDensity`, `Papers.arxiv_2609_38133.marginalVectorField`,
  `Papers.arxiv_2609_38133.macfmLoss`: marginal probability path density, marginal flow-matching
  vector field, and multi-agent conditional flow matching (MAC-FM) training objective.
- `Papers.arxiv_2609_38133.controlAct`, `Papers.arxiv_2609_38133.controlTransposeAct`,
  `Papers.arxiv_2609_38133.IsGuidedTrajectory`: control-affine guided generative dynamics.
- `Papers.arxiv_2609_38133.timePartial`, `Papers.arxiv_2609_38133.jointAgentGrad`,
  `Papers.arxiv_2609_38133.subAgentGrad`,
  `Papers.arxiv_2609_38133.hasDerivWithinAt_comp_subState`,
  `Papers.arxiv_2609_38133.hasDerivWithinAt_comp_jointState`: partial time/agent derivatives and
  $C^1$ trajectory chain rules on $[0, 1] \times \mathcal{Z}^N$.
- `Papers.arxiv_2609_38133.SEFactorGraph`, `Papers.arxiv_2609_38133.SatisfiesSELocal`,
  `Papers.arxiv_2609_38133.SatisfiesSEAllocation`: shared-entangled (SE) factor-graph guidance.
- `Papers.arxiv_2609_38133.IsSubadditiveClassKInf`, `Papers.arxiv_2609_38133.peTotalViolation`,
  `Papers.arxiv_2609_38133.peRhs`, `Papers.arxiv_2609_38133.SatisfiesPELocal`:
  private-entangled (PE) guidance.
- `Papers.arxiv_2609_38133.quadObj`, `Papers.arxiv_2609_38133.existsUnique_quadObj_minimizer`:
  positive-definite quadratic objective $u^\top H u$ and unique minimization on closed convex sets.

## Source correspondence

- `sections/DeGGFlow/MACFlow.tex`: joint generative states, marginal vector
  field, and MAC-FM loss (`arXiv:2609.38133v1`).
- `sections/DeGGFlow/disentangled.tex`: control-affine guided
  generative dynamics (`arXiv:2609.38133v1`).
- `results/SEguide.tex`: factor-graph SE
  guidance conditions (`arXiv:2609.38133v1`).
- `results/PEguide.tex`: PE guidance conditions and
  subadditive class-$\mathcal{K}_\infty$ dissipation (`arXiv:2609.38133v1`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_38133

open MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix

public section

/-! ## 1. Euclidean Generative State Spaces and Subvector Projections -/

/-- Single-agent generative state space $\mathbb{R}^{d_z}$ with Euclidean $L^2$ norm. -/
abbrev AgentState (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Joint $N$-agent generative state space $\mathbb{R}^{N d_z} \cong (\mathbb{R}^{d_z})^N$ equipped
with the Euclidean $L^2$ norm $\|\mathbf{z}\|^2 = \sum_{i=1}^N \|z_i\|^2$. -/
abbrev JointState (N d : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ AgentState d)

/-- Subvector generative state space $\prod_{i \in S} \mathbb{R}^{d_z}$ over a subset $S$ of agents
equipped with the Euclidean $L^2$ norm. -/
abbrev SubState {N : ℕ} (S : Finset (Fin N)) (d : ℕ) : Type :=
  PiLp 2 (fun _ : S ↦ AgentState d)

/-- Squared Euclidean norm decomposition $\|\mathbf{z}\|^2 = \sum_i \|z_i\|^2$ on `JointState`. -/
theorem jointState_norm_sq {N d : ℕ} (z : JointState N d) :
    ‖z‖ ^ 2 = ∑ i : Fin N, ‖z i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ AgentState d) z

/-- Product state domain $\mathcal{Z}^N \subseteq \mathbb{R}^{N d_z}$ of an agent domain
$\mathcal{Z} \subseteq \mathbb{R}^{d_z}$. -/
def jointDomain (N : ℕ) {d : ℕ} (Z : Set (AgentState d)) : Set (JointState N d) :=
  {z | ∀ i : Fin N, z i ∈ Z}

theorem jointDomain_def (N : ℕ) {d : ℕ} (Z : Set (AgentState d)) :
    jointDomain N Z = {z | ∀ i : Fin N, z i ∈ Z} := by rfl

@[simp] theorem mem_jointDomain_iff {N d : ℕ} {Z : Set (AgentState d)} {z : JointState N d} :
    z ∈ jointDomain N Z ↔ ∀ i : Fin N, z i ∈ Z := by rfl

@[simp] theorem jointDomain_univ (N d : ℕ) :
    jointDomain N (univ : Set (AgentState d)) = univ := by
  ext z; simp

theorem isOpen_jointDomain {N d : ℕ} {Z : Set (AgentState d)} (hZ : IsOpen Z) :
    IsOpen (jointDomain N Z) := by
  have heq : jointDomain N Z = ⋂ i : Fin N, (fun z : JointState N d ↦ z i) ⁻¹' Z := by
    ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    hZ.preimage (PiLp.continuous_apply 2 (fun _ : Fin N ↦ AgentState d) i)

theorem measurableSet_jointDomain {N d : ℕ} {Z : Set (AgentState d)} (hZ : MeasurableSet Z) :
    MeasurableSet (jointDomain N Z) := by
  have heq : jointDomain N Z = ⋂ i : Fin N, (fun z : JointState N d ↦ z i) ⁻¹' Z := by
    ext z; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    hZ.preimage (PiLp.continuous_apply 2 (fun _ : Fin N ↦ AgentState d) i).measurable

/-- Subvector product domain $\prod_{i \in S} \mathcal{Z}$ on an agent subset $S$. -/
def subDomain {N d : ℕ} (S : Finset (Fin N)) (Z : Set (AgentState d)) : Set (SubState S d) :=
  {w | ∀ i : S, w i ∈ Z}

theorem subDomain_def {N d : ℕ} (S : Finset (Fin N)) (Z : Set (AgentState d)) :
    subDomain S Z = {w | ∀ i : S, w i ∈ Z} := by rfl

@[simp] theorem mem_subDomain_iff {N d : ℕ} {S : Finset (Fin N)} {Z : Set (AgentState d)}
    {w : SubState S d} :
    w ∈ subDomain S Z ↔ ∀ i : S, w i ∈ Z := by rfl

@[simp] theorem subDomain_univ {N d : ℕ} (S : Finset (Fin N)) :
    subDomain S (univ : Set (AgentState d)) = univ := by
  ext w; simp

theorem isOpen_subDomain {N d : ℕ} {S : Finset (Fin N)} {Z : Set (AgentState d)} (hZ : IsOpen Z) :
    IsOpen (subDomain S Z) := by
  have heq : subDomain S Z = ⋂ i : S, (fun w : SubState S d ↦ w i) ⁻¹' Z := by
    ext w; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    hZ.preimage (PiLp.continuous_apply 2 (fun _ : S ↦ AgentState d) i)

/-- Continuous linear restriction $\mathbf{z} \mapsto \mathbf{z}_S$ extracting the subvector of
agents in $S \subseteq \{1, \dots, N\}$. -/
noncomputable def subStateRestrict {N d : ℕ} (S : Finset (Fin N)) :
    JointState N d →L[ℝ] SubState S d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : S ↦ z i.1)
      map_add' := fun _ _ ↦ by ext i k; rfl
      map_smul' := fun _ _ ↦ by ext i k; rfl }

@[simp] theorem subStateRestrict_apply {N d : ℕ} (S : Finset (Fin N)) (z : JointState N d)
    (i : S) :
    subStateRestrict S z i = z i.1 := by rfl

theorem subStateRestrict_mem_subDomain {N d : ℕ} (S : Finset (Fin N)) {Z : Set (AgentState d)}
    {z : JointState N d} (hz : z ∈ jointDomain N Z) :
    subStateRestrict S z ∈ subDomain S Z := fun i ↦ hz i.1

/-- Replace agent $i$'s component in a joint state $\mathbf{z}$ by $x \in \mathbb{R}^{d_z}$. -/
def jointUpdate {N d : ℕ} (z : JointState N d) (i : Fin N) (x : AgentState d) :
    JointState N d :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp z) i x)

@[simp] theorem jointUpdate_self {N d : ℕ} (z : JointState N d) (i : Fin N) :
    jointUpdate z i (z i) = z := by
  ext j k; simp [jointUpdate]

@[simp] theorem jointUpdate_apply_same {N d : ℕ} (z : JointState N d) (i : Fin N)
    (x : AgentState d) :
    jointUpdate z i x i = x := by
  simp [jointUpdate]

@[simp] theorem jointUpdate_apply_ne {N d : ℕ} (z : JointState N d) {i j : Fin N}
    (x : AgentState d) (h : j ≠ i) :
    jointUpdate z i x j = z j := by
  simp [jointUpdate, h]

/-- Replace agent $i$'s component in a subvector state $w \in \prod_{j \in S} \mathbb{R}^{d_z}$
by $x \in \mathbb{R}^{d_z}$. -/
def subUpdate {N d : ℕ} {S : Finset (Fin N)} (w : SubState S d) (i : S) (x : AgentState d) :
    SubState S d :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp w) i x)

@[simp] theorem subUpdate_self {N d : ℕ} {S : Finset (Fin N)} (w : SubState S d) (i : S) :
    subUpdate w i (w i) = w := by
  ext j k; simp [subUpdate]

@[simp] theorem subUpdate_apply_same {N d : ℕ} {S : Finset (Fin N)} (w : SubState S d) (i : S)
    (x : AgentState d) :
    subUpdate w i x i = x := by
  simp [subUpdate]

@[simp] theorem subUpdate_apply_ne {N d : ℕ} {S : Finset (Fin N)} (w : SubState S d) {i j : S}
    (x : AgentState d) (h : j ≠ i) :
    subUpdate w i x j = w j := by
  simp [subUpdate, h]

/-! ## 2. Marginal Flow-Matching Vector Field and MAC-FM Loss -/

/-- Marginal probability density $p(\tau, \mathbf{x} \mid \chi) =
\int p(\tau, \mathbf{x} \mid \mathbf{z}, \chi) \, \mathrm{d}p_{\mathrm{data}}(\mathbf{z})$ along a
conditional probability path. -/
noncomputable def marginalDensity {N d : ℕ} {C : Type*}
    (pCond : ℝ → JointState N d → JointState N d → C → ℝ)
    (pData : Measure (JointState N d)) (τ : ℝ) (x : JointState N d) (χ : C) : ℝ :=
  ∫ z, pCond τ x z χ ∂pData

theorem marginalDensity_def {N d : ℕ} {C : Type*}
    (pCond : ℝ → JointState N d → JointState N d → C → ℝ)
    (pData : Measure (JointState N d)) (τ : ℝ) (x : JointState N d) (χ : C) :
    marginalDensity pCond pData τ x χ = ∫ z, pCond τ x z χ ∂pData := by rfl

/-- Marginal flow-matching vector field
$f(\tau, \mathbf{x} \mid \chi) = p(\tau, \mathbf{x} \mid \chi)^{-1}
\int p(\tau, \mathbf{x} \mid \mathbf{z}, \chi) v(\tau, \mathbf{x} \mid \mathbf{z}, \chi) \,
\mathrm{d}p_{\mathrm{data}}(\mathbf{z})$. -/
noncomputable def marginalVectorField {N d : ℕ} {C : Type*}
    (v : ℝ → JointState N d → JointState N d → C → JointState N d)
    (pCond : ℝ → JointState N d → JointState N d → C → ℝ)
    (pData : Measure (JointState N d)) (τ : ℝ) (x : JointState N d) (χ : C) :
    JointState N d :=
  (marginalDensity pCond pData τ x χ)⁻¹ • ∫ z, pCond τ x z χ • v τ x z χ ∂pData

theorem marginalVectorField_def {N d : ℕ} {C : Type*}
    (v : ℝ → JointState N d → JointState N d → C → JointState N d)
    (pCond : ℝ → JointState N d → JointState N d → C → ℝ)
    (pData : Measure (JointState N d)) (τ : ℝ) (x : JointState N d) (χ : C) :
    marginalVectorField v pCond pData τ x χ =
      (marginalDensity pCond pData τ x χ)⁻¹ • ∫ z, pCond τ x z χ • v τ x z χ ∂pData := by rfl

/-- When the conditional vector field is independent of the target state $\mathbf{z}$ and the
marginal density is nonzero, the marginal vector field reproduces that vector field. -/
theorem marginalVectorField_const_target {N d : ℕ} {C : Type*}
    (v₀ : ℝ → JointState N d → C → JointState N d)
    (pCond : ℝ → JointState N d → JointState N d → C → ℝ)
    (pData : Measure (JointState N d)) (τ : ℝ) (x : JointState N d) (χ : C)
    (hpos : marginalDensity pCond pData τ x χ ≠ 0) :
    marginalVectorField (fun t y _ c ↦ v₀ t y c) pCond pData τ x χ = v₀ τ x χ := by
  rw [marginalVectorField_def, integral_smul_const, smul_smul, ← marginalDensity_def,
    inv_mul_cancel₀ hpos, one_smul]

/-- Multi-agent conditional flow matching (MAC-FM) loss
$\mathcal{L}_{\mathrm{MAC}}(\theta \mid \chi)$ taking the expectation of the agent-averaged squared
Euclidean vector-field error with respect to a joint sample measure $\mu$. -/
noncomputable def macfmLoss {N d : ℕ} {Θ C : Type*}
    (fθ : Θ → ℝ → JointState N d → C → JointState N d)
    (v : ℝ → JointState N d → JointState N d → C → JointState N d)
    (μ : Measure (ℝ × JointState N d × JointState N d)) (θ : Θ) (χ : C) : ℝ :=
  ∫ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖fθ θ ω.1 ω.2.1 χ i - v ω.1 ω.2.1 ω.2.2 χ i‖ ^ 2 ∂μ

theorem macfmLoss_def {N d : ℕ} {Θ C : Type*}
    (fθ : Θ → ℝ → JointState N d → C → JointState N d)
    (v : ℝ → JointState N d → JointState N d → C → JointState N d)
    (μ : Measure (ℝ × JointState N d × JointState N d)) (θ : Θ) (χ : C) :
    macfmLoss fθ v μ θ χ =
      ∫ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖fθ θ ω.1 ω.2.1 χ i - v ω.1 ω.2.1 ω.2.2 χ i‖ ^ 2 ∂μ := by rfl

/-- On `JointState N d`, the agent-averaged squared error in `macfmLoss` equals
$N^{-1} \|f^\theta - v\|^2$. -/
theorem macfmLoss_eq_inv_norm_sq {N d : ℕ} {Θ C : Type*}
    (fθ : Θ → ℝ → JointState N d → C → JointState N d)
    (v : ℝ → JointState N d → JointState N d → C → JointState N d)
    (μ : Measure (ℝ × JointState N d × JointState N d)) (θ : Θ) (χ : C) :
    macfmLoss fθ v μ θ χ =
      ∫ ω, (N : ℝ)⁻¹ * ‖fθ θ ω.1 ω.2.1 χ - v ω.1 ω.2.1 ω.2.2 χ‖ ^ 2 ∂μ := by
  rw [macfmLoss_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [jointState_norm_sq]
  rfl

theorem macfmLoss_nonneg {N d : ℕ} {Θ C : Type*}
    (fθ : Θ → ℝ → JointState N d → C → JointState N d)
    (v : ℝ → JointState N d → JointState N d → C → JointState N d)
    (μ : Measure (ℝ × JointState N d × JointState N d)) (θ : Θ) (χ : C) :
    0 ≤ macfmLoss fθ v μ θ χ :=
  integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ## 3. Control-Affine Guided Generative Dynamics -/

/-- Action of a control-effectiveness matrix $G \in \mathbb{R}^{d \times m}$ on a guidance input
$u \in \mathbb{R}^m$ in Euclidean coordinates. -/
noncomputable def controlAct {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) (u : AgentState m) :
    AgentState d :=
  Matrix.toEuclideanLin G u

theorem controlAct_def {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) (u : AgentState m) :
    controlAct G u = Matrix.toEuclideanLin G u := by rfl

@[simp] theorem controlAct_zero {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) :
    controlAct G 0 = 0 := by
  simp [controlAct_def]

theorem controlAct_add {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) (u₁ u₂ : AgentState m) :
    controlAct G (u₁ + u₂) = controlAct G u₁ + controlAct G u₂ :=
  map_add (Matrix.toEuclideanLin G) u₁ u₂

theorem controlAct_smul {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) (c : ℝ) (u : AgentState m) :
    controlAct G (c • u) = c • controlAct G u :=
  map_smul (Matrix.toEuclideanLin G) c u

/-- Transpose action $G^\top v \in \mathbb{R}^m$ of $G \in \mathbb{R}^{d \times m}$ on a gradient
vector $v \in \mathbb{R}^d$. -/
noncomputable def controlTransposeAct {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) (v : AgentState d) :
    AgentState m :=
  Matrix.toEuclideanLin G.transpose v

theorem controlTransposeAct_def {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) (v : AgentState d) :
    controlTransposeAct G v = Matrix.toEuclideanLin G.transpose v := by rfl

/-- Euclidean adjoint identity $\langle v, G u \rangle = \langle G^\top v, u \rangle$. -/
theorem inner_controlAct_eq {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ)
    (v : AgentState d) (u : AgentState m) :
    ⟪v, controlAct G u⟫_ℝ = ⟪controlTransposeAct G v, u⟫_ℝ := by
  rw [controlAct_def, controlTransposeAct_def]
  have hct : G.conjTranspose = G.transpose := by ext i j; simp [Matrix.conjTranspose]
  have hadj : Matrix.toEuclideanLin G.transpose =
      LinearMap.adjoint (Matrix.toEuclideanLin G) := by
    rw [← hct]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint G
  rw [hadj, LinearMap.adjoint_inner_left]

/-- Control-affine guided generative trajectory on $[0, 1]$ inside $\mathcal{Z}^N$:
$\dot{z}_i(\tau) = f_i^\theta(\tau, \mathbf{z}(\tau) \mid \chi) +
g_i(\tau, \mathbf{z}(\tau) \mid \chi) u_i(\tau)$ for all $i \in \{1, \dots, N\}$ and
$\tau \in [0, 1]$. -/
def IsGuidedTrajectory {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (Z : Set (AgentState d))
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (χ : C) (u : (i : Fin N) → ℝ → AgentState (m i))
    (z : ℝ → JointState N d) : Prop :=
  (∀ τ ∈ Icc (0 : ℝ) 1, z τ ∈ jointDomain N Z) ∧
    ∀ (i : Fin N), ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ z s i)
        (fθ i τ (z τ) χ + controlAct (g i τ (z τ) χ) (u i τ)) (Icc 0 1) τ

theorem isGuidedTrajectory_def {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (Z : Set (AgentState d))
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (χ : C) (u : (i : Fin N) → ℝ → AgentState (m i))
    (z : ℝ → JointState N d) :
    IsGuidedTrajectory Z fθ g χ u z =
      ((∀ τ ∈ Icc (0 : ℝ) 1, z τ ∈ jointDomain N Z) ∧
        ∀ (i : Fin N), ∀ τ ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s ↦ z s i)
            (fθ i τ (z τ) χ + controlAct (g i τ (z τ) χ) (u i τ)) (Icc 0 1) τ) := by rfl

@[simp] theorem isGuidedTrajectory_iff {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {χ : C} {u : (i : Fin N) → ℝ → AgentState (m i)}
    {z : ℝ → JointState N d} :
    IsGuidedTrajectory Z fθ g χ u z ↔
      (∀ τ ∈ Icc (0 : ℝ) 1, z τ ∈ jointDomain N Z) ∧
        ∀ (i : Fin N), ∀ τ ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s ↦ z s i)
            (fθ i τ (z τ) χ + controlAct (g i τ (z τ) χ) (u i τ)) (Icc 0 1) τ := by rfl

/-! ## 4. Partial Derivatives and $C^1$ Trajectory Chain Rules -/

/-- Partial derivative $\partial_\tau F(\tau, w)$ with respect to generative time
$\tau \in [0, 1]$. -/
noncomputable def timePartial {W : Type*} (F : ℝ → W → ℝ) (τ : ℝ) (w : W) : ℝ :=
  derivWithin (fun s ↦ F s w) (Icc 0 1) τ

theorem timePartial_def {W : Type*} (F : ℝ → W → ℝ) (τ : ℝ) (w : W) :
    timePartial F τ w = derivWithin (fun s ↦ F s w) (Icc 0 1) τ := by rfl

@[simp] theorem timePartial_const {W : Type*} (G : W → ℝ) (τ : ℝ) (w : W) :
    timePartial (fun _ ↦ G) τ w = 0 := by
  simp [timePartial_def]

/-- Spatial gradient $\nabla_{z_i} F(\mathbf{z}) \in \mathbb{R}^{d_z}$ with respect to agent $i$'s
state component in a joint state $\mathbf{z}$. -/
noncomputable def jointAgentGrad {N d : ℕ} (F : JointState N d → ℝ) (i : Fin N)
    (z : JointState N d) : AgentState d :=
  gradient (fun x ↦ F (jointUpdate z i x)) (z i)

theorem jointAgentGrad_def {N d : ℕ} (F : JointState N d → ℝ) (i : Fin N)
    (z : JointState N d) :
    jointAgentGrad F i z = gradient (fun x ↦ F (jointUpdate z i x)) (z i) := by rfl

/-- Spatial gradient $\nabla_{z_i} F(\mathbf{z}_S) \in \mathbb{R}^{d_z}$ with respect to agent
$i \in S$'s state component in a subvector state $\mathbf{z}_S$. -/
noncomputable def subAgentGrad {N d : ℕ} {S : Finset (Fin N)} (F : SubState S d → ℝ) (i : S)
    (w : SubState S d) : AgentState d :=
  gradient (fun x ↦ F (subUpdate w i x)) (w i)

theorem subAgentGrad_def {N d : ℕ} {S : Finset (Fin N)} (F : SubState S d → ℝ) (i : S)
    (w : SubState S d) :
    subAgentGrad F i w = gradient (fun x ↦ F (subUpdate w i x)) (w i) := by rfl

private noncomputable def subSingleCLM {N d : ℕ} {S : Finset (Fin N)} (i : S) :
    AgentState d →L[ℝ] SubState S d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ PiLp.single 2 i v
      map_add' := fun a b ↦ by ext j k; by_cases h : j = i <;> simp [h]
      map_smul' := fun (c : ℝ) a ↦ by ext j k; by_cases h : j = i <;> simp [h] }

private noncomputable def jointSingleCLM {N d : ℕ} (i : Fin N) :
    AgentState d →L[ℝ] JointState N d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ PiLp.single 2 i v
      map_add' := fun a b ↦ by ext j k; by_cases h : j = i <;> simp [h]
      map_smul' := fun (c : ℝ) a ↦ by ext j k; by_cases h : j = i <;> simp [h] }

private lemma hasFDerivAt_subUpdate {N d : ℕ} {S : Finset (Fin N)} (w : SubState S d) (i : S) :
    HasFDerivAt (subUpdate w i) (subSingleCLM i) (w i) := by
  have heq : subUpdate w i = fun x ↦ (w - subSingleCLM i (w i)) + subSingleCLM i x := by
    ext x j k
    by_cases h : j = i
    · subst h; simp [subUpdate, subSingleCLM]
    · simp [subUpdate, subSingleCLM, h]
  rw [heq]
  exact ((subSingleCLM i).hasFDerivAt (x := w i)).const_add (w - subSingleCLM i (w i))

private lemma hasFDerivAt_jointUpdate {N d : ℕ} (z : JointState N d) (i : Fin N) :
    HasFDerivAt (jointUpdate z i) (jointSingleCLM i) (z i) := by
  have heq : jointUpdate z i = fun x ↦ (z - jointSingleCLM i (z i)) + jointSingleCLM i x := by
    ext x j k
    by_cases h : j = i
    · subst h; simp [jointUpdate, jointSingleCLM]
    · simp [jointUpdate, jointSingleCLM, h]
  rw [heq]
  exact ((jointSingleCLM i).hasFDerivAt (x := z i)).const_add (z - jointSingleCLM i (z i))

private lemma subState_eq_sum_single {N d : ℕ} {S : Finset (Fin N)} (v : SubState S d) :
    v = ∑ i : S, subSingleCLM i (v i) := by
  ext j k
  simp [subSingleCLM, Finset.sum_apply]

private lemma jointState_eq_sum_single {N d : ℕ} (v : JointState N d) :
    v = ∑ i : Fin N, jointSingleCLM i (v i) := by
  ext j k
  simp [jointSingleCLM, Finset.sum_apply]

private lemma hasDerivWithinAt_subState_of_coord {N d : ℕ} {S : Finset (Fin N)}
    {w : ℝ → SubState S d} {w' : S → AgentState d} {s : Set ℝ} {τ : ℝ}
    (h : ∀ i : S, HasDerivWithinAt (fun t ↦ w t i) (w' i) s τ) :
    HasDerivWithinAt w (WithLp.toLp 2 w') s τ := by
  have hsum : HasDerivWithinAt
      (fun t ↦ ∑ i : S, subSingleCLM i (w t i))
      (∑ i : S, subSingleCLM i (w' i)) s τ := by
    convert HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦
      (subSingleCLM i).hasFDerivAt.comp_hasDerivWithinAt τ (h i)
    simp
  have hfun : (fun t ↦ ∑ i : S, subSingleCLM i (w t i)) = w := by
    funext t; exact (subState_eq_sum_single (w t)).symm
  have hval : (∑ i : S, subSingleCLM i (w' i)) = WithLp.toLp 2 w' :=
    (subState_eq_sum_single (WithLp.toLp 2 w')).symm
  rwa [hfun, hval] at hsum

private lemma hasDerivWithinAt_jointState_of_coord {N d : ℕ}
    {z : ℝ → JointState N d} {z' : Fin N → AgentState d} {s : Set ℝ} {τ : ℝ}
    (h : ∀ i : Fin N, HasDerivWithinAt (fun t ↦ z t i) (z' i) s τ) :
    HasDerivWithinAt z (WithLp.toLp 2 z') s τ := by
  have hsum : HasDerivWithinAt
      (fun t ↦ ∑ i : Fin N, jointSingleCLM i (z t i))
      (∑ i : Fin N, jointSingleCLM i (z' i)) s τ := by
    convert HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦
      (jointSingleCLM i).hasFDerivAt.comp_hasDerivWithinAt τ (h i)
    simp
  have hfun : (fun t ↦ ∑ i : Fin N, jointSingleCLM i (z t i)) = z := by
    funext t; exact (jointState_eq_sum_single (z t)).symm
  have hval : (∑ i : Fin N, jointSingleCLM i (z' i)) = WithLp.toLp 2 z' :=
    (jointState_eq_sum_single (WithLp.toLp 2 z')).symm
  rwa [hfun, hval] at hsum

/-- Subtracting a purely time-dependent function $\beta(\tau)$ leaves the subvector spatial
gradient unchanged: $\nabla_{z_i}(q(\tau, w) - \beta(\tau)) = \nabla_{z_i} q(\tau, w)$. -/
theorem subAgentGrad_sub_time {N d : ℕ} {S : Finset (Fin N)}
    (q : ℝ → SubState S d → ℝ) (β : ℝ → ℝ) (τ : ℝ) (i : S) (w : SubState S d)
    (hq : DifferentiableAt ℝ (fun x ↦ q τ (subUpdate w i x)) (w i)) :
    subAgentGrad (fun x ↦ q τ x - β τ) i w = subAgentGrad (q τ) i w := by
  rw [subAgentGrad_def, subAgentGrad_def]
  have h1 : HasGradientAt (fun x ↦ q τ (subUpdate w i x) - β τ)
      (gradient (fun x ↦ q τ (subUpdate w i x)) (w i)) (w i) :=
    hasGradientAt_iff_hasFDerivAt.mpr
      ((hasGradientAt_iff_hasFDerivAt.mp hq.hasGradientAt).sub_const (β τ))
  exact h1.gradient

/-- **$C^1$ trajectory chain rule on $[0, 1] \times \mathcal{Z}^S$**: along any trajectory
$w : \mathbb{R} \to \prod_{i \in S} \mathbb{R}^{d_z}$ remaining in `subDomain S Z` on $[0, 1]$ with
componentwise derivatives $w'_i$, a $C^1$ function $F(\tau, w)$ has `[0, 1]`-derivative
$\partial_\tau F(\tau, w(\tau)) +
\sum_{i \in S} \langle \nabla_{z_i} F(\tau, w(\tau)), w'_i \rangle$. -/
theorem hasDerivWithinAt_comp_subState {N d : ℕ} {S : Finset (Fin N)} {Z : Set (AgentState d)}
    (hZ : IsOpen Z) {F : ℝ → SubState S d → ℝ}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × SubState S d ↦ F p.1 p.2) (Icc 0 1 ×ˢ subDomain S Z))
    {w : ℝ → SubState S d} {w' : S → AgentState d} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hw_mem : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ subDomain S Z)
    (hw_deriv : ∀ i : S, HasDerivWithinAt (fun s ↦ w s i) (w' i) (Icc 0 1) τ) :
    HasDerivWithinAt (fun s ↦ F s (w s))
      (timePartial F τ (w τ) + ∑ i : S, ⟪subAgentGrad (F τ) i (w τ), w' i⟫_ℝ) (Icc 0 1) τ := by
  let D : Set (ℝ × SubState S d) := Icc 0 1 ×ˢ subDomain S Z
  have hU : IsOpen (subDomain S Z) := isOpen_subDomain hZ
  have hp_mem : (τ, w τ) ∈ D := ⟨hτ, hw_mem τ hτ⟩
  have hDiff : DifferentiableWithinAt ℝ (fun p : ℝ × SubState S d ↦ F p.1 p.2) D (τ, w τ) :=
    (hF.differentiableOn (by simp)) (τ, w τ) hp_mem
  let L := fderivWithin ℝ (fun p : ℝ × SubState S d ↦ F p.1 p.2) D (τ, w τ)
  have hFD : HasFDerivWithinAt (fun p : ℝ × SubState S d ↦ F p.1 p.2) L D (τ, w τ) :=
    hDiff.hasFDerivWithinAt
  have h_time : timePartial F τ (w τ) = L (1, 0) := by
    have hmap : MapsTo (fun s : ℝ ↦ (s, w τ)) (Icc 0 1) D := fun s hs ↦ ⟨hs, hw_mem τ hτ⟩
    have hcomp : HasDerivWithinAt (fun s ↦ F s (w τ)) (L (1, 0)) (Icc 0 1) τ := by
      have hpair : HasDerivWithinAt (fun s : ℝ ↦ (s, w τ)) (1, 0) (Icc 0 1) τ :=
        (hasDerivWithinAt_id τ (Icc 0 1)).prodMk (hasDerivWithinAt_const τ (Icc 0 1) (w τ))
      exact hFD.comp_hasDerivWithinAt τ hpair hmap
    exact hcomp.derivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) τ hτ)
  have h_space : ∀ i : S, ⟪subAgentGrad (F τ) i (w τ), w' i⟫_ℝ = L (0, subSingleCLM i (w' i)) := by
    intro i
    have h_upd_nhds : {x : AgentState d | (τ, subUpdate (w τ) i x) ∈ D} ∈ nhds (w τ i) := by
      have hsub_nhds : subUpdate (w τ) i ⁻¹' subDomain S Z ∈ nhds (w τ i) :=
        (hasFDerivAt_subUpdate (w τ) i).continuousAt.preimage_mem_nhds
          (by rw [subUpdate_self]; exact hU.mem_nhds (hw_mem τ hτ))
      exact Filter.mem_of_superset hsub_nhds fun x hx ↦ ⟨hτ, hx⟩
    have h_pair_fd : HasFDerivAt (fun x : AgentState d ↦ (τ, subUpdate (w τ) i x))
        ((ContinuousLinearMap.inr ℝ ℝ (SubState S d)).comp (subSingleCLM i)) (w τ i) :=
      (hasFDerivAt_const τ (w τ i)).prodMk (hasFDerivAt_subUpdate (w τ) i)
    have h_within : HasFDerivWithinAt (fun x ↦ F τ (subUpdate (w τ) i x))
        (L.comp ((ContinuousLinearMap.inr ℝ ℝ (SubState S d)).comp (subSingleCLM i)))
        {x | (τ, subUpdate (w τ) i x) ∈ D} (w τ i) := by
      have hcomp : HasFDerivWithinAt ((fun p : ℝ × SubState S d ↦ F p.1 p.2) ∘
          fun x : AgentState d ↦ (τ, subUpdate (w τ) i x))
          (L.comp ((ContinuousLinearMap.inr ℝ ℝ (SubState S d)).comp (subSingleCLM i)))
          {x | (τ, subUpdate (w τ) i x) ∈ D} (w τ i) :=
        HasFDerivWithinAt.comp (w τ i) (by simpa [subUpdate_self] using hFD)
          h_pair_fd.hasFDerivWithinAt (fun _ hx ↦ hx)
      simpa [Function.comp_def] using hcomp
    have h_at : HasFDerivAt (fun x ↦ F τ (subUpdate (w τ) i x))
        (L.comp ((ContinuousLinearMap.inr ℝ ℝ (SubState S d)).comp (subSingleCLM i))) (w τ i) :=
      h_within.hasFDerivAt h_upd_nhds
    have h_grad : HasGradientAt (fun x ↦ F τ (subUpdate (w τ) i x))
        ((InnerProductSpace.toDual ℝ (AgentState d)).symm
          (L.comp ((ContinuousLinearMap.inr ℝ ℝ (SubState S d)).comp (subSingleCLM i)))) (w τ i) :=
      hasGradientAt_iff_hasFDerivAt.mpr (by simpa using h_at)
    rw [subAgentGrad_def, h_grad.gradient, InnerProductSpace.toDual_symm_apply]
    rfl
  have hw_all : HasDerivWithinAt w (WithLp.toLp 2 w') (Icc 0 1) τ :=
    hasDerivWithinAt_subState_of_coord hw_deriv
  have hpair_traj : HasDerivWithinAt (fun s ↦ (s, w s)) (1, WithLp.toLp 2 w') (Icc 0 1) τ :=
    (hasDerivWithinAt_id τ (Icc 0 1)).prodMk hw_all
  have hmap_traj : MapsTo (fun s : ℝ ↦ (s, w s)) (Icc 0 1) D := fun s hs ↦ ⟨hs, hw_mem s hs⟩
  have hcomp_traj : HasDerivWithinAt (fun s ↦ F s (w s)) (L (1, WithLp.toLp 2 w')) (Icc 0 1) τ := by
    simpa [Function.comp_def] using hFD.comp_hasDerivWithinAt τ hpair_traj hmap_traj
  have hL_eq : L (1, WithLp.toLp 2 w') =
      timePartial F τ (w τ) + ∑ i : S, ⟪subAgentGrad (F τ) i (w τ), w' i⟫_ℝ := by
    rw [h_time,
      show (1, WithLp.toLp 2 w') = ((1 : ℝ), (0 : SubState S d)) + (0, WithLp.toLp 2 w') by
        ext <;> simp,
      map_add, subState_eq_sum_single (WithLp.toLp 2 w')]
    congr 1
    have h0_sum : ((0 : ℝ), ∑ i : S, subSingleCLM i (WithLp.toLp 2 w' i)) =
        ∑ i : S, ((0 : ℝ), subSingleCLM i (w' i)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]; simp
      · rw [Prod.snd_sum]
    rw [h0_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (h_space i).symm
  rwa [← hL_eq]

/-- **$C^1$ trajectory chain rule on $[0, 1] \times \mathcal{Z}^N$**: along any trajectory
$\mathbf{z} : \mathbb{R} \to \mathbb{R}^{N d_z}$ remaining in `jointDomain N Z` on $[0, 1]$ with
componentwise derivatives $z'_i$, a $C^1$ function $F(\tau, \mathbf{z})$ has `[0, 1]`-derivative
$\partial_\tau F(\tau, \mathbf{z}(\tau)) +
\sum_{i=1}^N \langle \nabla_{z_i} F(\tau, \mathbf{z}(\tau)), z'_i \rangle$. -/
theorem hasDerivWithinAt_comp_jointState {N d : ℕ} {Z : Set (AgentState d)}
    (hZ : IsOpen Z) {F : ℝ → JointState N d → ℝ}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × JointState N d ↦ F p.1 p.2) (Icc 0 1 ×ˢ jointDomain N Z))
    {z : ℝ → JointState N d} {z' : Fin N → AgentState d} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hz_mem : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ jointDomain N Z)
    (hz_deriv : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ z s i) (z' i) (Icc 0 1) τ) :
    HasDerivWithinAt (fun s ↦ F s (z s))
      (timePartial F τ (z τ) + ∑ i : Fin N, ⟪jointAgentGrad (F τ) i (z τ), z' i⟫_ℝ)
      (Icc 0 1) τ := by
  let D : Set (ℝ × JointState N d) := Icc 0 1 ×ˢ jointDomain N Z
  have hU : IsOpen (jointDomain N Z) := isOpen_jointDomain hZ
  have hp_mem : (τ, z τ) ∈ D := ⟨hτ, hz_mem τ hτ⟩
  have hDiff : DifferentiableWithinAt ℝ (fun p : ℝ × JointState N d ↦ F p.1 p.2) D (τ, z τ) :=
    (hF.differentiableOn (by simp)) (τ, z τ) hp_mem
  let L := fderivWithin ℝ (fun p : ℝ × JointState N d ↦ F p.1 p.2) D (τ, z τ)
  have hFD : HasFDerivWithinAt (fun p : ℝ × JointState N d ↦ F p.1 p.2) L D (τ, z τ) :=
    hDiff.hasFDerivWithinAt
  have h_time : timePartial F τ (z τ) = L (1, 0) := by
    have hmap : MapsTo (fun s : ℝ ↦ (s, z τ)) (Icc 0 1) D := fun s hs ↦ ⟨hs, hz_mem τ hτ⟩
    have hcomp : HasDerivWithinAt (fun s ↦ F s (z τ)) (L (1, 0)) (Icc 0 1) τ := by
      have hpair : HasDerivWithinAt (fun s : ℝ ↦ (s, z τ)) (1, 0) (Icc 0 1) τ :=
        (hasDerivWithinAt_id τ (Icc 0 1)).prodMk (hasDerivWithinAt_const τ (Icc 0 1) (z τ))
      exact hFD.comp_hasDerivWithinAt τ hpair hmap
    exact hcomp.derivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) τ hτ)
  have h_space : ∀ i : Fin N,
      ⟪jointAgentGrad (F τ) i (z τ), z' i⟫_ℝ = L (0, jointSingleCLM i (z' i)) := by
    intro i
    have h_upd_nhds : {x : AgentState d | (τ, jointUpdate (z τ) i x) ∈ D} ∈ nhds (z τ i) := by
      have hsub_nhds : jointUpdate (z τ) i ⁻¹' jointDomain N Z ∈ nhds (z τ i) :=
        (hasFDerivAt_jointUpdate (z τ) i).continuousAt.preimage_mem_nhds
          (by rw [jointUpdate_self]; exact hU.mem_nhds (hz_mem τ hτ))
      exact Filter.mem_of_superset hsub_nhds fun x hx ↦ ⟨hτ, hx⟩
    have h_pair_fd : HasFDerivAt (fun x : AgentState d ↦ (τ, jointUpdate (z τ) i x))
        ((ContinuousLinearMap.inr ℝ ℝ (JointState N d)).comp (jointSingleCLM i)) (z τ i) :=
      (hasFDerivAt_const τ (z τ i)).prodMk (hasFDerivAt_jointUpdate (z τ) i)
    have h_within : HasFDerivWithinAt (fun x ↦ F τ (jointUpdate (z τ) i x))
        (L.comp ((ContinuousLinearMap.inr ℝ ℝ (JointState N d)).comp (jointSingleCLM i)))
        {x | (τ, jointUpdate (z τ) i x) ∈ D} (z τ i) := by
      have hcomp : HasFDerivWithinAt ((fun p : ℝ × JointState N d ↦ F p.1 p.2) ∘
          fun x : AgentState d ↦ (τ, jointUpdate (z τ) i x))
          (L.comp ((ContinuousLinearMap.inr ℝ ℝ (JointState N d)).comp (jointSingleCLM i)))
          {x | (τ, jointUpdate (z τ) i x) ∈ D} (z τ i) :=
        HasFDerivWithinAt.comp (z τ i) (by simpa [jointUpdate_self] using hFD)
          h_pair_fd.hasFDerivWithinAt (fun _ hx ↦ hx)
      simpa [Function.comp_def] using hcomp
    have h_at : HasFDerivAt (fun x ↦ F τ (jointUpdate (z τ) i x))
        (L.comp ((ContinuousLinearMap.inr ℝ ℝ (JointState N d)).comp (jointSingleCLM i))) (z τ i) :=
      h_within.hasFDerivAt h_upd_nhds
    have h_grad : HasGradientAt (fun x ↦ F τ (jointUpdate (z τ) i x))
        ((InnerProductSpace.toDual ℝ (AgentState d)).symm
          (L.comp ((ContinuousLinearMap.inr ℝ ℝ (JointState N d)).comp (jointSingleCLM i))))
        (z τ i) :=
      hasGradientAt_iff_hasFDerivAt.mpr (by simpa using h_at)
    rw [jointAgentGrad_def, h_grad.gradient, InnerProductSpace.toDual_symm_apply]
    rfl
  have hz_all : HasDerivWithinAt z (WithLp.toLp 2 z') (Icc 0 1) τ :=
    hasDerivWithinAt_jointState_of_coord hz_deriv
  have hpair_traj : HasDerivWithinAt (fun s ↦ (s, z s)) (1, WithLp.toLp 2 z') (Icc 0 1) τ :=
    (hasDerivWithinAt_id τ (Icc 0 1)).prodMk hz_all
  have hmap_traj : MapsTo (fun s : ℝ ↦ (s, z s)) (Icc 0 1) D := fun s hs ↦ ⟨hs, hz_mem s hs⟩
  have hcomp_traj : HasDerivWithinAt (fun s ↦ F s (z s)) (L (1, WithLp.toLp 2 z')) (Icc 0 1) τ := by
    simpa [Function.comp_def] using hFD.comp_hasDerivWithinAt τ hpair_traj hmap_traj
  have hL_eq : L (1, WithLp.toLp 2 z') =
      timePartial F τ (z τ) + ∑ i : Fin N, ⟪jointAgentGrad (F τ) i (z τ), z' i⟫_ℝ := by
    rw [h_time,
      show (1, WithLp.toLp 2 z') = ((1 : ℝ), (0 : JointState N d)) + (0, WithLp.toLp 2 z') by
        ext <;> simp,
      map_add, jointState_eq_sum_single (WithLp.toLp 2 z')]
    congr 1
    have h0_sum : ((0 : ℝ), ∑ i : Fin N, jointSingleCLM i (WithLp.toLp 2 z' i)) =
        ∑ i : Fin N, ((0 : ℝ), jointSingleCLM i (z' i)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]; simp
      · rw [Prod.snd_sum]
    rw [h0_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (h_space i).symm
  rwa [← hL_eq]

/-! ## 5. Shared-Entangled (SE) and Private-Entangled (PE) Guidance Conditions -/

/-- Factor graph $\mathcal{G}_{\mathrm{F}}^{\mathrm{SE}} = (\mathcal{N}, \mathcal{A}^{\mathrm{SE}},
\mathcal{I}^{\mathrm{SE}})$ for shared-entangled (SE) guidance, where every factor
$a \in \mathcal{A}^{\mathrm{SE}}$ has a nonempty set of incident agents
$\mathcal{S}_a^{\mathrm{SE}} \neq \varnothing$. -/
@[ext] structure SEFactorGraph (N : ℕ) (A : Type*) [Fintype A] [DecidableEq A] where
  /-- Incidence relation $\mathcal{I}^{\mathrm{SE}} \subseteq
  \mathcal{N} \times \mathcal{A}^{\mathrm{SE}}$. -/
  incidence : Finset (Fin N × A)
  /-- Nonemptiness of every factor's incident agent set
  $\mathcal{S}_a^{\mathrm{SE}} \neq \varnothing$. -/
  incidentAgents_nonempty :
    ∀ a : A, (Finset.univ.filter fun i : Fin N ↦ (i, a) ∈ incidence).Nonempty

namespace SEFactorGraph

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (G : SEFactorGraph N A)

/-- Incident agent set
$\mathcal{S}_a^{\mathrm{SE}} = \{i \in \mathcal{N} : (i, a) \in \mathcal{I}^{\mathrm{SE}}\}$
of an SE factor $a$. -/
def incidentAgents (a : A) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ (i, a) ∈ G.incidence

/-- Incident factor set
$\mathcal{A}_i^{\mathrm{SE}} =
\{a \in \mathcal{A}^{\mathrm{SE}} : i \in \mathcal{S}_a^{\mathrm{SE}}\}$
of an agent $i$. -/
def incidentFactors (i : Fin N) : Finset A :=
  Finset.univ.filter fun a : A ↦ (i, a) ∈ G.incidence

@[simp] theorem mem_incidentAgents_iff {a : A} {i : Fin N} :
    i ∈ G.incidentAgents a ↔ (i, a) ∈ G.incidence := by
  simp [incidentAgents]

@[simp] theorem mem_incidentFactors_iff {i : Fin N} {a : A} :
    a ∈ G.incidentFactors i ↔ i ∈ G.incidentAgents a := by
  simp [incidentFactors]

theorem incidentAgents_nonempty' (a : A) : (G.incidentAgents a).Nonempty :=
  G.incidentAgents_nonempty a

end SEFactorGraph

/-- Agent-local SE guidance condition
$\nabla_{z_i} V_a^{\mathrm{SE}}(\tau, \mathbf{z}_{\mathcal{S}_a} \mid \chi)^\top
(f_i^\theta(\tau, \mathbf{z} \mid \chi) + g_i(\tau, \mathbf{z} \mid \chi) u_i) +
\zeta_{a,i}^{\mathrm{SE}}(\tau, \mathbf{z} \mid \chi) \le 0$ for an incident agent
$i \in \mathcal{S}_a^{\mathrm{SE}}$. -/
def SatisfiesSELocal {N d : ℕ} {m : Fin N → ℕ} {C A : Type*} [Fintype A] [DecidableEq A]
    (G : SEFactorGraph N A)
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (V : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ)
    (ζ : A → Fin N → ℝ → JointState N d → C → ℝ)
    (χ : C) (a : A) (i : G.incidentAgents a) (τ : ℝ) (z : JointState N d)
    (u_i : AgentState (m i.1)) : Prop :=
  ⟪subAgentGrad (fun w ↦ V a τ w χ) i (subStateRestrict (G.incidentAgents a) z),
    fθ i.1 τ z χ + controlAct (g i.1 τ z χ) u_i⟫_ℝ + ζ a i.1 τ z χ ≤ 0

theorem satisfiesSELocal_def {N d : ℕ} {m : Fin N → ℕ} {C A : Type*} [Fintype A] [DecidableEq A]
    (G : SEFactorGraph N A)
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (V : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ)
    (ζ : A → Fin N → ℝ → JointState N d → C → ℝ)
    (χ : C) (a : A) (i : G.incidentAgents a) (τ : ℝ) (z : JointState N d)
    (u_i : AgentState (m i.1)) :
    SatisfiesSELocal G fθ g V ζ χ a i τ z u_i =
      (⟪subAgentGrad (fun w ↦ V a τ w χ) i (subStateRestrict (G.incidentAgents a) z),
        fθ i.1 τ z χ + controlAct (g i.1 τ z χ) u_i⟫_ℝ + ζ a i.1 τ z χ ≤ 0) := by rfl

@[simp] theorem satisfiesSELocal_iff {N d : ℕ} {m : Fin N → ℕ} {C A : Type*}
    [Fintype A] [DecidableEq A] {G : SEFactorGraph N A}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {V : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ}
    {ζ : A → Fin N → ℝ → JointState N d → C → ℝ}
    {χ : C} {a : A} {i : G.incidentAgents a} {τ : ℝ} {z : JointState N d}
    {u_i : AgentState (m i.1)} :
    SatisfiesSELocal G fθ g V ζ χ a i τ z u_i ↔
      ⟪subAgentGrad (fun w ↦ V a τ w χ) i (subStateRestrict (G.incidentAgents a) z),
        fθ i.1 τ z χ + controlAct (g i.1 τ z χ) u_i⟫_ℝ + ζ a i.1 τ z χ ≤ 0 := by rfl

/-- SE constraint allocation identity
$\sum_{i \in \mathcal{S}_a^{\mathrm{SE}}} \zeta_{a,i}^{\mathrm{SE}}(\tau, \mathbf{z} \mid \chi) =
\partial_\tau V_a^{\mathrm{SE}}(\tau, \mathbf{z}_{\mathcal{S}_a} \mid \chi) +
\alpha_a^{\mathrm{SE}}(V_a^{\mathrm{SE}}(\tau, \mathbf{z}_{\mathcal{S}_a} \mid \chi))$. -/
def SatisfiesSEAllocation {N d : ℕ} {C A : Type*} [Fintype A] [DecidableEq A]
    (G : SEFactorGraph N A)
    (V : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ)
    (α : A → ℝ → ℝ)
    (ζ : A → Fin N → ℝ → JointState N d → C → ℝ)
    (χ : C) (a : A) (τ : ℝ) (z : JointState N d) : Prop :=
  ∑ i ∈ G.incidentAgents a, ζ a i τ z χ =
    timePartial (fun s w ↦ V a s w χ) τ (subStateRestrict (G.incidentAgents a) z) +
      α a (V a τ (subStateRestrict (G.incidentAgents a) z) χ)

theorem satisfiesSEAllocation_def {N d : ℕ} {C A : Type*} [Fintype A] [DecidableEq A]
    (G : SEFactorGraph N A)
    (V : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ)
    (α : A → ℝ → ℝ)
    (ζ : A → Fin N → ℝ → JointState N d → C → ℝ)
    (χ : C) (a : A) (τ : ℝ) (z : JointState N d) :
    SatisfiesSEAllocation G V α ζ χ a τ z =
      (∑ i ∈ G.incidentAgents a, ζ a i τ z χ =
        timePartial (fun s w ↦ V a s w χ) τ (subStateRestrict (G.incidentAgents a) z) +
          α a (V a τ (subStateRestrict (G.incidentAgents a) z) χ)) := by rfl

@[simp] theorem satisfiesSEAllocation_iff {N d : ℕ} {C A : Type*} [Fintype A] [DecidableEq A]
    {G : SEFactorGraph N A}
    {V : (a : A) → ℝ → SubState (G.incidentAgents a) d → C → ℝ}
    {α : A → ℝ → ℝ}
    {ζ : A → Fin N → ℝ → JointState N d → C → ℝ}
    {χ : C} {a : A} {τ : ℝ} {z : JointState N d} :
    SatisfiesSEAllocation G V α ζ χ a τ z ↔
      ∑ i ∈ G.incidentAgents a, ζ a i τ z χ =
        timePartial (fun s w ↦ V a s w χ) τ (subStateRestrict (G.incidentAgents a) z) +
          α a (V a τ (subStateRestrict (G.incidentAgents a) z) χ) := by rfl

/-- Subadditive class-$\mathcal{K}_\infty$ function on $\mathbb{R}_{\ge 0}$: belongs to
`ODE.IsClassKInf` and satisfies $\alpha(x + y) \le \alpha(x) + \alpha(y)$ for all $x, y \ge 0$. -/
def IsSubadditiveClassKInf (α : ℝ → ℝ) : Prop :=
  ODE.IsClassKInf α ∧ ∀ x ≥ 0, ∀ y ≥ 0, α (x + y) ≤ α x + α y

theorem isSubadditiveClassKInf_def (α : ℝ → ℝ) :
    IsSubadditiveClassKInf α =
      (ODE.IsClassKInf α ∧ ∀ x ≥ 0, ∀ y ≥ 0, α (x + y) ≤ α x + α y) := by rfl

@[simp] theorem isSubadditiveClassKInf_iff {α : ℝ → ℝ} :
    IsSubadditiveClassKInf α ↔
      ODE.IsClassKInf α ∧ ∀ x ≥ 0, ∀ y ≥ 0, α (x + y) ≤ α x + α y := by rfl

/-- Finite-sum subadditivity $\alpha(\sum_{i \in s} x_i) \le \sum_{i \in s} \alpha(x_i)$ for
nonnegative summands under `IsSubadditiveClassKInf`. -/
theorem IsSubadditiveClassKInf.map_sum_le {α : ℝ → ℝ} (hα : IsSubadditiveClassKInf α)
    {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    α (∑ i ∈ s, x i) ≤ ∑ i ∈ s, α (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hα.1.isClassK.map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have h1 := hα.2 (x a) ha0 (∑ i ∈ s, x i) hs0
    have h2 := ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    linarith

/-- Total PE violation $V^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi) =
\sum_{i=1}^N V_i^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi)$. -/
def peTotalViolation {N d : ℕ} {C : Type*}
    (Vi : Fin N → ℝ → JointState N d → C → ℝ) (τ : ℝ) (z : JointState N d) (χ : C) : ℝ :=
  ∑ i : Fin N, Vi i τ z χ

theorem peTotalViolation_def {N d : ℕ} {C : Type*}
    (Vi : Fin N → ℝ → JointState N d → C → ℝ) (τ : ℝ) (z : JointState N d) (χ : C) :
    peTotalViolation Vi τ z χ = ∑ i : Fin N, Vi i τ z χ := by rfl

@[simp] theorem peTotalViolation_apply {N d : ℕ} {C : Type*}
    (Vi : Fin N → ℝ → JointState N d → C → ℝ) (τ : ℝ) (z : JointState N d) (χ : C) :
    peTotalViolation Vi τ z χ = ∑ i : Fin N, Vi i τ z χ := by rfl

/-- PE dissipation right-hand side
$\zeta_i^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi) =
\partial_\tau V_i^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi) +
\omega^{\mathrm{PE}}(\tau) \alpha^{\mathrm{PE}}(V_i^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi))$. -/
noncomputable def peRhs {N d : ℕ} {C : Type*}
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (ω α : ℝ → ℝ) (i : Fin N) (τ : ℝ) (z : JointState N d) (χ : C) : ℝ :=
  timePartial (fun s y ↦ Vi i s y χ) τ z + ω τ * α (Vi i τ z χ)

theorem peRhs_def {N d : ℕ} {C : Type*}
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (ω α : ℝ → ℝ) (i : Fin N) (τ : ℝ) (z : JointState N d) (χ : C) :
    peRhs Vi ω α i τ z χ =
      timePartial (fun s y ↦ Vi i s y χ) τ z + ω τ * α (Vi i τ z χ) := by rfl

/-- Agent-local PE guidance condition
$\nabla_{z_i} V^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi)^\top
(f_i^\theta(\tau, \mathbf{z} \mid \chi) + g_i(\tau, \mathbf{z} \mid \chi) u_i) +
\zeta_i^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi) \le 0$. -/
def SatisfiesPELocal {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (ω α : ℝ → ℝ) (χ : C) (i : Fin N) (τ : ℝ) (z : JointState N d)
    (u_i : AgentState (m i)) : Prop :=
  ⟪jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i z,
    fθ i τ z χ + controlAct (g i τ z χ) u_i⟫_ℝ + peRhs Vi ω α i τ z χ ≤ 0

theorem satisfiesPELocal_def {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (ω α : ℝ → ℝ) (χ : C) (i : Fin N) (τ : ℝ) (z : JointState N d)
    (u_i : AgentState (m i)) :
    SatisfiesPELocal fθ g Vi ω α χ i τ z u_i =
      (⟪jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i z,
        fθ i τ z χ + controlAct (g i τ z χ) u_i⟫_ℝ + peRhs Vi ω α i τ z χ ≤ 0) := by rfl

@[simp] theorem satisfiesPELocal_iff {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {Vi : Fin N → ℝ → JointState N d → C → ℝ}
    {ω α : ℝ → ℝ} {χ : C} {i : Fin N} {τ : ℝ} {z : JointState N d}
    {u_i : AgentState (m i)} :
    SatisfiesPELocal fθ g Vi ω α χ i τ z u_i ↔
      ⟪jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i z,
        fθ i τ z χ + controlAct (g i τ z χ) u_i⟫_ℝ + peRhs Vi ω α i τ z χ ≤ 0 := by rfl

/-! ## 6. Positive-Definite Quadratic Objective and Unique Convex Minimization -/

/-- Quadratic program objective $u^\top H u = \langle u, H u \rangle$ for
$H \in \mathbb{R}^{m \times m}$ and $u \in \mathbb{R}^m$. -/
noncomputable def quadObj {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (u : AgentState m) : ℝ :=
  ⟪u, Matrix.toEuclideanLin H u⟫_ℝ

theorem quadObj_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (u : AgentState m) :
    quadObj H u = ⟪u, Matrix.toEuclideanLin H u⟫_ℝ := by rfl

@[simp] theorem quadObj_zero {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : quadObj H 0 = 0 := by
  simp [quadObj_def]

/-- Equality of `quadObj H u` with the matrix dot product `u ⬝ᵥ (H *ᵥ u)`. -/
theorem quadObj_eq_dotProduct {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (u : AgentState m) :
    quadObj H u = dotProduct (WithLp.ofLp u) (H *ᵥ WithLp.ofLp u) := by
  rw [quadObj_def, PiLp.inner_apply]
  simp [Matrix.toLpLin_apply, dotProduct, mul_comm]

theorem quadObj_smul {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (u : AgentState m) :
    quadObj H (c • u) = c ^ 2 * quadObj H u := by
  rw [quadObj_def, quadObj_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem quadObj_pos_of_ne_zero {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    {u : AgentState m} (hu : u ≠ 0) :
    0 < quadObj H u := by
  rw [quadObj_eq_dotProduct]
  have hne : WithLp.ofLp u ≠ 0 := fun h ↦ hu (WithLp.ofLp_injective 2 h)
  simpa using hH.dotProduct_mulVec_pos hne

theorem quadObj_nonneg {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (u : AgentState m) :
    0 ≤ quadObj H u := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (quadObj_pos_of_ne_zero hH hu).le

private lemma exists_pos_coercive_of_posDef {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) :
    ∃ c > 0, ∀ u : AgentState m, c * ‖u‖ ^ 2 ≤ quadObj H u := by
  by_cases hm : m = 0
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    have hu : u = 0 := by ext i; exact Fin.elim0 (hm ▸ i)
    simp [hu]
  · have hL_cont : Continuous (Matrix.toEuclideanLin H) :=
      (Matrix.toEuclideanLin H).continuous_of_finiteDimensional
    have h_cont : Continuous (quadObj H) := continuous_id.inner hL_cont
    let S : Set (AgentState m) := sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i0 1, by simp [S]⟩
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne h_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0; rw [h0] at hv₀_mem; simp [S] at hv₀_mem
    refine ⟨quadObj H v₀, quadObj_pos_of_ne_zero hH hv₀_ne, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hunit : (‖u‖⁻¹ • u) ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hn.ne']
      have hmin : quadObj H v₀ ≤ quadObj H (‖u‖⁻¹ • u) := hv₀_min hunit
      rw [quadObj_smul] at hmin
      have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hn
      calc
        quadObj H v₀ * ‖u‖ ^ 2 ≤ ((‖u‖⁻¹) ^ 2 * quadObj H u) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin hsq.le
        _ = quadObj H u := by field_simp [hn.ne']

private lemma quadObj_midpoint_identity {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsHermitian) (u v : AgentState m) :
    quadObj H ((2 : ℝ)⁻¹ • (u + v)) + quadObj H ((2 : ℝ)⁻¹ • (u - v)) =
      (2 : ℝ)⁻¹ * quadObj H u + (2 : ℝ)⁻¹ * quadObj H v := by
  have hsym : ∀ x y : AgentState m,
      ⟪x, Matrix.toEuclideanLin H y⟫_ℝ = ⟪y, Matrix.toEuclideanLin H x⟫_ℝ := by
    intro x y
    have hadj : Matrix.toEuclideanLin H = LinearMap.adjoint (Matrix.toEuclideanLin H) := by
      have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint H
      rwa [hH.eq] at h1
    conv_lhs => rw [hadj]
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
  simp only [quadObj_def, map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real]
  linarith [hsym u v]

/-- **Existence and uniqueness of the minimizer of a positive-definite quadratic program** over any
nonempty closed convex subset $K \subseteq \mathbb{R}^m$. -/
theorem existsUnique_quadObj_minimizer {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    {K : Set (AgentState m)} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_ne : K.Nonempty) :
    ∃! uStar : AgentState m, uStar ∈ K ∧ ∀ u ∈ K, quadObj H uStar ≤ quadObj H u := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_coercive_of_posDef hH
  obtain ⟨u₀, hu₀⟩ := hK_ne
  have hL_cont : Continuous (Matrix.toEuclideanLin H) :=
    (Matrix.toEuclideanLin H).continuous_of_finiteDimensional
  have h_cont : Continuous (quadObj H) := continuous_id.inner hL_cont
  let S : Set (AgentState m) := K ∩ {u | quadObj H u ≤ quadObj H u₀}
  have hS_ne : S.Nonempty := ⟨u₀, hu₀, le_refl (quadObj H u₀)⟩
  have hS_closed : IsClosed S :=
    hK_closed.inter (isClosed_le h_cont continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (quadObj H u₀ / c), fun u hu ↦ ?_⟩
    have h1 : c * ‖u‖ ^ 2 ≤ quadObj H u₀ := (hcoer u).trans hu.2
    have h2 : ‖u‖ ^ 2 ≤ quadObj H u₀ / c := (le_div_iff₀ hc).mpr (by linarith)
    simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt h2
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨uStar, huStar_S, huStar_min⟩ := hS_comp.exists_isMinOn hS_ne h_cont.continuousOn
  refine ⟨uStar, ⟨huStar_S.1, fun u hu ↦ ?_⟩, fun v ⟨hv_K, hv_min⟩ ↦ ?_⟩
  · by_cases hle : quadObj H u ≤ quadObj H u₀
    · exact huStar_min ⟨hu, hle⟩
    · push Not at hle
      exact huStar_S.2.trans hle.le
  · by_contra hne
    have h_eq : quadObj H v = quadObj H uStar :=
      le_antisymm (hv_min uStar huStar_S.1) (huStar_min ⟨hv_K, hv_min u₀ hu₀⟩)
    have hmid_mem : (2 : ℝ)⁻¹ • (v + uStar) ∈ K := by
      have hconv := hK_conv hv_K huStar_S.1 (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹)
        (by positivity) (by positivity) (by norm_num)
      simpa [smul_add] using hconv
    have hdiff_ne : (2 : ℝ)⁻¹ • (v - uStar) ≠ 0 :=
      smul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
    have hdiff_pos : 0 < quadObj H ((2 : ℝ)⁻¹ • (v - uStar)) :=
      quadObj_pos_of_ne_zero hH hdiff_ne
    have hmid_le : quadObj H uStar ≤ quadObj H ((2 : ℝ)⁻¹ • (v + uStar)) := by
      by_cases hle : quadObj H ((2 : ℝ)⁻¹ • (v + uStar)) ≤ quadObj H u₀
      · exact huStar_min ⟨hmid_mem, hle⟩
      · push Not at hle; exact huStar_S.2.trans hle.le
    have hid := quadObj_midpoint_identity hH.1 v uStar
    linarith

end

end Papers.arxiv_2609_38133
