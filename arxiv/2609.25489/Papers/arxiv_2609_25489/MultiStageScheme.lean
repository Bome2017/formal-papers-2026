module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Jing, Leiyi Dong, Jia Zhao,
   "High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient
   Flows", arXiv:2609.25489, https://arxiv.org/abs/2609.25489. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2609_25489.DiscreteHMinusOne
public import Papers.arxiv_2609_25489.VariableScaledResNet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Stage Variational Extrapolation Objectives, Coercivity, and Network Stage Loss

This module formalizes the $k$-stage variational extrapolation scheme and sampled network stage
loss from Section 3.2 (, `\eqref{eq:k_stage_problem}`, `\eqref{eq:row-sum}`,
`\eqref{eq:network-stage-loss}`, ) of `arXiv:2609.25489`
(*High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient Flows*
by Xiaobo Jing, Leiyi Dong, and Jia Zhao).

Specifically, it formalizes:
- The lower-triangular row sums $S_m = \sum_{i=0}^{m-1} \gamma_{m,i}$ (`stageRowSum`),
  multi-anchor quadratic movement penalty (`stagePenalty`), and stage variational objective
  (`stageObj`, `IsExactKStageStep`, `IsConstrainedKStageStep`).
- Exact quadratic expansion and coercivity of the multi-anchor movement penalty whenever
  $\tau > 0$ and $S_m > 0$ (`stagePenalty_eq_quadratic`, `stagePenalty_quadratic_lower_bound`,
  `stageObj_coercive`).
- The boundary-augmented energy $G_h(U) = E_h(U) + P_{\mathrm{BC},h}(U)$ (`networkAugEnergy`),
  stage network functional $J_{m,h}(U)$ (`networkStageFunctional`), sampled network stage loss
  $L_{m,h}(\theta_m)$ (`networkStageLoss`), and stage-wise descent condition
  `IsNetworkKStageStep`.
- Concrete VS-EVNN network state realizations (`vsEvnnGridState`, `vsEvnnMassConservingState`,
  `ac1dBoundaryPenalty`, `vsEvnnStageLoss`) instantiating `networkStageLoss` directly on
  `CoordResNet` parameters with variable coordinate scaling and discrete mean-value mass
  projection.

## Main declarations

- **Multi-stage variational scheme and coercivity**:
  `stageRowSum`, `stageRowSum_def`, `stagePenalty`, `stagePenalty_def`, `stagePenalty_prev`,
  `stageObj`, `stageObj_def`, `stageObj_prev`, `IsExactKStageStep`, `IsConstrainedKStageStep`,
  `stagePenalty_eq_quadratic`, `stagePenalty_quadratic_lower_bound`, `stageObj_coercive`.
- **Sampled network stage loss and acceptance**:
  `networkAugEnergy`, `networkAugEnergy_def`, `networkAugEnergy_of_pBC_zero`,
  `networkStageFunctional`, `networkStageFunctional_def`, `networkStageFunctional_eq_stageObj`,
  `networkStageLoss`, `networkStageLoss_def`, `networkStageLoss_eq_functional`,
  `IsNetworkKStageStep`, `isNetworkKStageStep_of_stageLoss_descent`,
  `isNetworkKStageStep_of_exact`, `isNetworkKStageStep_of_constrained`.
- **Concrete VS-EVNN network stage-loss realization**:
  `vsEvnnGridState`, `vsEvnnMassConservingState`, `vsEvnnMassConservingState_mem_massManifold`,
  `ac1dBoundaryPenalty`, `ac1dBoundaryPenalty_nonneg`, `vsEvnnStageLoss`,
  `vsEvnnStageLoss_eq_networkStageLoss`.

## Source correspondence

From `arXiv:2609.25489` (Section 3.2 & Section 4.1.2):

- , `\eqref{eq:k_stage_problem}`:
  `stagePenalty`, `stageObj`, `IsExactKStageStep`, `IsConstrainedKStageStep`.
- `\eqref{eq:row-sum}`:
  `stageRowSum`, `stagePenalty_eq_quadratic`, `stagePenalty_quadratic_lower_bound`,
  `stageObj_coercive`.
- `\eqref{eq:network-stage-loss}`, :
  `networkAugEnergy`, `networkStageFunctional`, `networkStageLoss`, `IsNetworkKStageStep`,
  `isNetworkKStageStep_of_stageLoss_descent`, `isNetworkKStageStep_of_exact`,
  `isNetworkKStageStep_of_constrained`, `vsEvnnStageLoss`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_25489

open InnerProductSpace
open scoped RealInnerProductSpace

private lemma fin_Iic_eq_insert_Iio {k : ℕ} (m : Fin k) :
    Finset.Iic m = insert m (Finset.Iio m) := by
  ext i
  simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, Fin.le_def, Fin.lt_def, Fin.ext_iff]
  omega

/-! ### Multi-Stage Variational Objectives, Row Sums, and Quadratic Growth -/

section KStageScheme

variable {k : ℕ}

/-- Row sum `S_m = ∑_{i=0}^{m-1} γ_{m,i}` of the lower-triangular stage coefficient matrix `γ`,
where `m : Fin k` indexes 1-based stage `m.1 + 1` and `i ≤ m` indexes 0-based anchor `i.1`. -/
def stageRowSum (γ : Fin k → Fin k → ℝ) (m : Fin k) : ℝ :=
  ∑ i ∈ Finset.Iic m, γ m i

/-- Definitional expansion of `stageRowSum`. -/
lemma stageRowSum_def (γ : Fin k → Fin k → ℝ) (m : Fin k) :
    stageRowSum γ m = ∑ i ∈ Finset.Iic m, γ m i := by
  unfold stageRowSum; rfl

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Multi-anchor quadratic movement penalty at stage `m`:
`∑_{i=0}^{m-1} (γ_{m,i} / (2τ)) * ‖φ - U_i‖^2`. -/
def stagePenalty (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → X)
    (m : Fin k) (φ : X) : ℝ :=
  ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖φ - U i.castSucc‖ ^ 2

/-- Definitional expansion of `stagePenalty`. -/
lemma stagePenalty_def (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → X)
    (m : Fin k) (φ : X) :
    stagePenalty γ τ U m φ =
      ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖φ - U i.castSucc‖ ^ 2 := by
  unfold stagePenalty; rfl

/-- Evaluating `stagePenalty` at the preceding stage state `U m.castSucc` drops the `i = m`
summand because `‖U m.castSucc - U m.castSucc‖^2 = 0`. -/
@[simp]
lemma stagePenalty_prev (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → X) (m : Fin k) :
    stagePenalty γ τ U m (U m.castSucc) =
      ∑ i ∈ Finset.Iio m, (γ m i / (2 * τ)) * ‖U m.castSucc - U i.castSucc‖ ^ 2 := by
  rw [stagePenalty_def, fin_Iic_eq_insert_Iio, Finset.sum_insert Finset.notMem_Iio_self]
  simp

/-- Stage `m` variational extrapolation objective:
`E(φ) + ∑_{i=0}^{m-1} (γ_{m,i} / (2τ)) * ‖φ - U_i‖^2`. -/
def stageObj (E : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → X)
    (m : Fin k) (φ : X) : ℝ :=
  E φ + stagePenalty γ τ U m φ

/-- Definitional expansion of `stageObj`. -/
lemma stageObj_def (E : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → X)
    (m : Fin k) (φ : X) :
    stageObj E γ τ U m φ =
      E φ + ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖φ - U i.castSucc‖ ^ 2 := by
  unfold stageObj stagePenalty; rfl

/-- Evaluating `stageObj` at the preceding stage state `U m.castSucc`. -/
@[simp]
lemma stageObj_prev (E : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → X)
    (m : Fin k) :
    stageObj E γ τ U m (U m.castSucc) =
      E (U m.castSucc) +
        ∑ i ∈ Finset.Iio m, (γ m i / (2 * τ)) * ‖U m.castSucc - U i.castSucc‖ ^ 2 := by
  unfold stageObj
  rw [stagePenalty_prev]

/-- Exact `k`-stage variational extrapolation step starting from `U 0`: each stage `U m.succ`
globally minimizes `stageObj E γ τ U m` over `X`. -/
def IsExactKStageStep (E : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) : Prop :=
  ∀ m : Fin k, ∀ φ : X, stageObj E γ τ U m (U m.succ) ≤ stageObj E γ τ U m φ

/-- Definitional expansion of `IsExactKStageStep`. -/
lemma isExactKStageStep_def (E : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) :
    IsExactKStageStep E γ τ U ↔
      ∀ m : Fin k, ∀ φ : X, stageObj E γ τ U m (U m.succ) ≤ stageObj E γ τ U m φ := by
  unfold IsExactKStageStep; rfl

/-- Admissible-set `k`-stage variational step: all states `U idx` lie in an admissible trial set
`A`, and each stage `U m.succ` minimizes `stageObj E γ τ U m` over `A`. -/
def IsConstrainedKStageStep (E : X → ℝ) (A : Set X) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) : Prop :=
  (∀ idx : Fin (k + 1), U idx ∈ A) ∧
    ∀ m : Fin k, ∀ φ ∈ A, stageObj E γ τ U m (U m.succ) ≤ stageObj E γ τ U m φ

/-- Definitional expansion of `IsConstrainedKStageStep`. -/
lemma isConstrainedKStageStep_def (E : X → ℝ) (A : Set X) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) :
    IsConstrainedKStageStep E A γ τ U ↔
      (∀ idx : Fin (k + 1), U idx ∈ A) ∧
        ∀ m : Fin k, ∀ φ ∈ A, stageObj E γ τ U m (U m.succ) ≤ stageObj E γ τ U m φ := by
  unfold IsConstrainedKStageStep; rfl

end Seminormed

section Coercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact quadratic expansion of the multi-anchor movement penalty in a real inner product space,
showing that the leading quadratic term has coefficient `stageRowSum γ m / (2 * τ)`. -/
theorem stagePenalty_eq_quadratic (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → H)
    (m : Fin k) (φ : H) :
    stagePenalty γ τ U m φ =
      (stageRowSum γ m / (2 * τ)) * ‖φ‖ ^ 2 -
        (1 / τ) * ⟪φ, ∑ i ∈ Finset.Iic m, γ m i • U i.castSucc⟫ +
        ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖U i.castSucc‖ ^ 2 := by
  rw [stagePenalty_def, stageRowSum_def]
  have hterm : ∀ i ∈ Finset.Iic m,
      (γ m i / (2 * τ)) * ‖φ - U i.castSucc‖ ^ 2 =
        (γ m i / (2 * τ)) * ‖φ‖ ^ 2 - (1 / τ) * ⟪φ, γ m i • U i.castSucc⟫ +
          (γ m i / (2 * τ)) * ‖U i.castSucc‖ ^ 2 := by
    intro i _
    rw [norm_sub_sq_real, inner_smul_right]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, inner_sum, ← Finset.mul_sum]

/-- When `0 < τ` and `0 < stageRowSum γ m`, the movement penalty satisfies a strict quadratic
lower bound `(stageRowSum γ m / (4 * τ)) * ‖φ‖ ^ 2 - C ≤ stagePenalty γ τ U m φ`. -/
theorem stagePenalty_quadratic_lower_bound {γ : Fin k → Fin k → ℝ} {τ : ℝ} (hτ : 0 < τ)
    {m : Fin k} (hS : 0 < stageRowSum γ m) (U : Fin (k + 1) → H) :
    ∃ C : ℝ, ∀ φ : H,
      (stageRowSum γ m / (4 * τ)) * ‖φ‖ ^ 2 - C ≤ stagePenalty γ τ U m φ := by
  set w : H := ∑ i ∈ Finset.Iic m, γ m i • U i.castSucc
  set c₀ : ℝ := ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖U i.castSucc‖ ^ 2
  refine ⟨(1 / (τ * stageRowSum γ m)) * ‖w‖ ^ 2 - c₀, fun φ ↦ ?_⟩
  rw [stagePenalty_eq_quadratic]
  have hcs : ⟪φ, w⟫ ≤ ‖φ‖ * ‖w‖ := real_inner_le_norm φ w
  have h1 : (1 / τ) * ⟪φ, w⟫ ≤ (1 / τ) * (‖φ‖ * ‖w‖) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsq : 0 ≤ (stageRowSum γ m * ‖φ‖ - 2 * ‖w‖) ^ 2 / (4 * τ * stageRowSum γ m) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have halg :
      (stageRowSum γ m / (4 * τ)) * ‖φ‖ ^ 2 -
          ((1 / (τ * stageRowSum γ m)) * ‖w‖ ^ 2 - c₀) +
        (stageRowSum γ m * ‖φ‖ - 2 * ‖w‖) ^ 2 / (4 * τ * stageRowSum γ m) =
      (stageRowSum γ m / (2 * τ)) * ‖φ‖ ^ 2 - (1 / τ) * (‖φ‖ * ‖w‖) + c₀ := by
    have hτne : τ ≠ 0 := hτ.ne'
    have hSne : stageRowSum γ m ≠ 0 := hS.ne'
    field_simp [hτne, hSne]
    ring
  linarith

/-- Coercivity of the stage objective: if `E` is bounded below on `H`, `0 < τ`, and
`0 < stageRowSum γ m`, then `stageObj E γ τ U m φ → ∞` as `‖φ‖ → ∞`. -/
theorem stageObj_coercive {E : H → ℝ} {E_min : ℝ} (hE : ∀ φ : H, E_min ≤ E φ)
    {γ : Fin k → Fin k → ℝ} {τ : ℝ} (hτ : 0 < τ) {m : Fin k} (hS : 0 < stageRowSum γ m)
    (U : Fin (k + 1) → H) (B : ℝ) :
    ∃ R : ℝ, ∀ φ : H, R ≤ ‖φ‖ → B ≤ stageObj E γ τ U m φ := by
  obtain ⟨C, hC⟩ := stagePenalty_quadratic_lower_bound hτ hS U
  set a : ℝ := stageRowSum γ m / (4 * τ)
  have ha : 0 < a := by positivity
  refine ⟨max 1 ((|B - E_min + C| + 1) / a), fun φ hφ ↦ ?_⟩
  have h1 : 1 ≤ ‖φ‖ := (le_max_left _ _).trans hφ
  have hφ1 : (|B - E_min + C| + 1) / a ≤ ‖φ‖ := (le_max_right _ _).trans hφ
  have hφ2 : |B - E_min + C| + 1 ≤ a * ‖φ‖ := by
    have h := (div_le_iff₀ ha).mp hφ1
    linarith [mul_comm a ‖φ‖]
  have hsq : ‖φ‖ ≤ ‖φ‖ ^ 2 := by nlinarith
  have hmul : a * ‖φ‖ ≤ a * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hsq ha.le
  have habs : B - E_min + C ≤ |B - E_min + C| := le_abs_self _
  have hpen := hC φ
  have hEφ := hE φ
  rw [stageObj_def, ← stagePenalty_def]
  linarith

end Coercivity

end KStageScheme

/-! ### Sampled Network Stage Loss and Network Acceptance -/

section NetworkStageLoss

variable {k : ℕ} {X : Type*}

/-- Boundary-augmented discrete energy `G_h(U) = E_h(U) + P_{BC,h}(U)` of Remark 2. -/
def networkAugEnergy (Eh pBC : X → ℝ) (u : X) : ℝ :=
  Eh u + pBC u

/-- Definitional expansion of `networkAugEnergy`. -/
lemma networkAugEnergy_def (Eh pBC : X → ℝ) (u : X) :
    networkAugEnergy Eh pBC u = Eh u + pBC u := by
  unfold networkAugEnergy; rfl

/-- When the boundary penalty vanishes identically, `networkAugEnergy` reduces to `Eh`. -/
@[simp]
lemma networkAugEnergy_of_pBC_zero (Eh : X → ℝ) (u : X) :
    networkAugEnergy Eh (fun _ ↦ 0) u = Eh u := by
  simp [networkAugEnergy]

section NormedNetwork

variable [SeminormedAddCommGroup X]

/-- Stage `m` network functional `J_{m,h}(U) = G_h(U) + ∑_{i=0}^{m-1} (γ_{m,i}/(2τ)) ‖U - U_i‖^2`
of Remark 2. -/
def networkStageFunctional (Eh pBC : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) (m : Fin k) (u : X) : ℝ :=
  networkAugEnergy Eh pBC u +
    ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖u - U i.castSucc‖ ^ 2

/-- Definitional expansion of `networkStageFunctional`. -/
lemma networkStageFunctional_def (Eh pBC : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) (m : Fin k) (u : X) :
    networkStageFunctional Eh pBC γ τ U m u =
      networkAugEnergy Eh pBC u +
        ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖u - U i.castSucc‖ ^ 2 := by
  unfold networkStageFunctional; rfl

/-- `networkStageFunctional` equals `stageObj` applied to `networkAugEnergy Eh pBC`. -/
lemma networkStageFunctional_eq_stageObj (Eh pBC : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) (m : Fin k) (u : X) :
    networkStageFunctional Eh pBC γ τ U m u =
      stageObj (networkAugEnergy Eh pBC) γ τ U m u := by
  rw [networkStageFunctional_def, stageObj_def]

/-- Sampled network stage loss `L_{m,h}(θ_m)` of Eq. (17):
`E_h(Ũ_{m,θ_m}) + ∑_{i=0}^{m-1} (γ_{m,i}/(2τ)) ‖Ũ_{m,θ_m} - Ũ_i‖^2 + P_{BC,h}(Ũ_{m,θ_m})`. -/
def networkStageLoss (Eh pBC : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) (m : Fin k) {Θ : Type*} (netState : Θ → X) (θ : Θ) : ℝ :=
  Eh (netState θ) +
    ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖netState θ - U i.castSucc‖ ^ 2 +
    pBC (netState θ)

/-- Definitional expansion of `networkStageLoss`. -/
lemma networkStageLoss_def (Eh pBC : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) (m : Fin k) {Θ : Type*} (netState : Θ → X) (θ : Θ) :
    networkStageLoss Eh pBC γ τ U m netState θ =
      Eh (netState θ) +
        ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖netState θ - U i.castSucc‖ ^ 2 +
        pBC (netState θ) := by
  unfold networkStageLoss; rfl

/-- Evaluating `networkStageLoss` at parameters `θ` coincides with evaluating
`networkStageFunctional` at the realized network state `netState θ`. -/
@[simp]
lemma networkStageLoss_eq_functional (Eh pBC : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) (m : Fin k) {Θ : Type*} (netState : Θ → X) (θ : Θ) :
    networkStageLoss Eh pBC γ τ U m netState θ =
      networkStageFunctional Eh pBC γ τ U m (netState θ) := by
  simp only [networkStageLoss_def, networkStageFunctional_def, networkAugEnergy_def]
  ring

/-- Stage-wise acceptance condition `J_{m,h}(U_m) ≤ J_{m,h}(U_{m-1})` for `m = 1, ..., k` in
Remark 2. -/
def IsNetworkKStageStep (Eh pBC : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) : Prop :=
  ∀ m : Fin k,
    networkStageFunctional Eh pBC γ τ U m (U m.succ) ≤
      networkStageFunctional Eh pBC γ τ U m (U m.castSucc)

/-- Definitional expansion of `IsNetworkKStageStep`. -/
lemma isNetworkKStageStep_def (Eh pBC : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → X) :
    IsNetworkKStageStep Eh pBC γ τ U ↔
      ∀ m : Fin k,
        networkStageFunctional Eh pBC γ τ U m (U m.succ) ≤
          networkStageFunctional Eh pBC γ τ U m (U m.castSucc) := by
  unfold IsNetworkKStageStep; rfl

/-- If every stage network `θ m` reduces `networkStageLoss` below the previous stage's parameters
`θ_prev m` in the same trial class, then the realized states satisfy `IsNetworkKStageStep`. -/
theorem isNetworkKStageStep_of_stageLoss_descent {Θ : Type*} (netState : Θ → X)
    (Eh pBC : X → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → X)
    (θ θ_prev : Fin k → Θ)
    (hcurr : ∀ m : Fin k, U m.succ = netState (θ m))
    (hprev : ∀ m : Fin k, U m.castSucc = netState (θ_prev m))
    (hdescent : ∀ m : Fin k,
      networkStageLoss Eh pBC γ τ U m netState (θ m) ≤
        networkStageLoss Eh pBC γ τ U m netState (θ_prev m)) :
    IsNetworkKStageStep Eh pBC γ τ U := by
  intro m
  rw [hcurr m, hprev m, ← networkStageLoss_eq_functional, ← networkStageLoss_eq_functional]
  exact hdescent m

/-- Any exact minimizer trajectory for `networkAugEnergy Eh pBC` satisfies `IsNetworkKStageStep`. -/
theorem isNetworkKStageStep_of_exact {Eh pBC : X → ℝ} {γ : Fin k → Fin k → ℝ} {τ : ℝ}
    {U : Fin (k + 1) → X} (hexact : IsExactKStageStep (networkAugEnergy Eh pBC) γ τ U) :
    IsNetworkKStageStep Eh pBC γ τ U := by
  intro m
  simpa [networkStageFunctional_eq_stageObj] using hexact m (U m.castSucc)

/-- Any constrained minimizer trajectory on `A` for `networkAugEnergy Eh pBC` satisfies
`IsNetworkKStageStep`. -/
theorem isNetworkKStageStep_of_constrained {Eh pBC : X → ℝ} {A : Set X}
    {γ : Fin k → Fin k → ℝ} {τ : ℝ} {U : Fin (k + 1) → X}
    (hcon : IsConstrainedKStageStep (networkAugEnergy Eh pBC) A γ τ U) :
    IsNetworkKStageStep Eh pBC γ τ U := by
  intro m
  simpa [networkStageFunctional_eq_stageObj] using hcon.2 m (U m.castSucc) (hcon.1 m.castSucc)

end NormedNetwork

end NetworkStageLoss

/-! ### Concrete VS-EVNN Grid Realization and Dirichlet Boundary Penalty -/

section VSEvnnStageLoss

/-- Sampled grid state `j ↦ N.eval act (scaleCoord c s (grid j)) 0` of a scalar-output
coordinate residual network `N : CoordResNet d width 1` on `M` quadrature nodes `grid`. -/
def vsEvnnGridState {d width M : ℕ} (act : ℝ → ℝ) (c : Fin d → ℝ) (s : ℝ)
    (grid : Fin M → Fin d → ℝ) (N : CoordResNet d width 1) : Fin M → ℝ :=
  fun j ↦ N.eval act (scaleCoord c s (grid j)) 0

/-- Mass-conserving VS-EVNN grid state obtained by applying `meanProject m₀` to
`vsEvnnGridState act c s grid N`, enforcing `gridMean = m₀` identically for Cahn–Hilliard flows. -/
def vsEvnnMassConservingState {d width M : ℕ} (act : ℝ → ℝ) (c : Fin d → ℝ) (s : ℝ)
    (grid : Fin M → Fin d → ℝ) (m₀ : ℝ) (N : CoordResNet d width 1) : Fin M → ℝ :=
  meanProject m₀ (vsEvnnGridState act c s grid N)

/-- For `0 < M`, `vsEvnnMassConservingState` always lies on the discrete mass manifold
`massManifold M m₀`. -/
theorem vsEvnnMassConservingState_mem_massManifold {d width M : ℕ} (hM : 0 < M)
    (act : ℝ → ℝ) (c : Fin d → ℝ) (s : ℝ) (grid : Fin M → Fin d → ℝ) (m₀ : ℝ)
    (N : CoordResNet d width 1) :
    vsEvnnMassConservingState act c s grid m₀ N ∈ massManifold M m₀ :=
  meanProject_mem_massManifold hM m₀ _

/-- Nonnegative quadratic boundary penalty `P_{BC,h}(u) = (w_bc / 2) * ((u 0 - g_left)^2 +
(u ⟨M - 1, _⟩ - g_right)^2)` for 1D Dirichlet boundary conditions on a grid of `M` points. -/
def ac1dBoundaryPenalty {M : ℕ} (hM : 0 < M) (w_bc g_left g_right : ℝ) (u : Fin M → ℝ) : ℝ :=
  (w_bc / 2) * ((u ⟨0, hM⟩ - g_left) ^ 2 + (u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ - g_right) ^ 2)

/-- For `0 ≤ w_bc`, `ac1dBoundaryPenalty` is always nonnegative. -/
theorem ac1dBoundaryPenalty_nonneg {M : ℕ} (hM : 0 < M) {w_bc : ℝ} (hw : 0 ≤ w_bc)
    (g_left g_right : ℝ) (u : Fin M → ℝ) :
    0 ≤ ac1dBoundaryPenalty hM w_bc g_left g_right u := by
  unfold ac1dBoundaryPenalty
  positivity

/-- Concrete VS-EVNN stage loss `L_{m,h}(N)` on `EuclideanSpace ℝ (Fin M)` for a coordinate
residual network `N : CoordResNet d width 1`. -/
def vsEvnnStageLoss {k d width M : ℕ} (Eh pBC : EuclideanSpace ℝ (Fin M) → ℝ)
    (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → EuclideanSpace ℝ (Fin M)) (m : Fin k)
    (act : ℝ → ℝ) (c : Fin d → ℝ) (s : ℝ) (grid : Fin M → Fin d → ℝ)
    (N : CoordResNet d width 1) : ℝ :=
  networkStageLoss Eh pBC γ τ U m
    (fun net : CoordResNet d width 1 ↦ WithLp.toLp 2 (vsEvnnGridState act c s grid net)) N

/-- Definitional expansion of `vsEvnnStageLoss`. -/
lemma vsEvnnStageLoss_def {k d width M : ℕ} (Eh pBC : EuclideanSpace ℝ (Fin M) → ℝ)
    (γ : Fin k → Fin k → ℝ) (τ : ℝ) (U : Fin (k + 1) → EuclideanSpace ℝ (Fin M)) (m : Fin k)
    (act : ℝ → ℝ) (c : Fin d → ℝ) (s : ℝ) (grid : Fin M → Fin d → ℝ)
    (N : CoordResNet d width 1) :
    vsEvnnStageLoss Eh pBC γ τ U m act c s grid N =
      networkStageLoss Eh pBC γ τ U m
        (fun net : CoordResNet d width 1 ↦ WithLp.toLp 2 (vsEvnnGridState act c s grid net)) N := by
  unfold vsEvnnStageLoss; rfl

/-- `vsEvnnStageLoss` equals `networkStageFunctional` evaluated at the VS-EVNN grid state. -/
theorem vsEvnnStageLoss_eq_networkStageFunctional {k d width M : ℕ}
    (Eh pBC : EuclideanSpace ℝ (Fin M) → ℝ) (γ : Fin k → Fin k → ℝ) (τ : ℝ)
    (U : Fin (k + 1) → EuclideanSpace ℝ (Fin M)) (m : Fin k)
    (act : ℝ → ℝ) (c : Fin d → ℝ) (s : ℝ) (grid : Fin M → Fin d → ℝ)
    (N : CoordResNet d width 1) :
    vsEvnnStageLoss Eh pBC γ τ U m act c s grid N =
      networkStageFunctional Eh pBC γ τ U m
        (WithLp.toLp 2 (vsEvnnGridState act c s grid N)) := by
  unfold vsEvnnStageLoss
  exact networkStageLoss_eq_functional Eh pBC γ τ U m _ N

end VSEvnnStageLoss

end Papers.arxiv_2609_25489
