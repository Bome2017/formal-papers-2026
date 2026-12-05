module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635, https://arxiv.org/abs/2605.29635. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2605_29635.Defs

/-!
# Momentum-Based Single-Loop Stochastic Penalty Algorithms (`arXiv:2605.29635`)

This module formalizes the unified proximal-gradient transition, algorithmic recursions,
criticality residuals, randomized output laws, oracle counters, i.i.d. sample-stream conditions,
and parameter-coupling schedules for **MoSSP-P** (Polyak momentum) and **MoSSP-R** (recursive
STORM momentum) from Luxuan Li, Chunfeng Cui, and Xiao Wang, *"MoSSP: A Momentum-Based Single-Loop
Stochastic Penalty Method for Nonconvex Constrained DC-Regularized Optimization"*
(`arXiv:2605.29635`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29635.mosspStepX`, `Papers.arxiv_2605_29635.mosspStepZ`,
  `Papers.arxiv_2605_29635.mosspJointStep`, `Papers.arxiv_2605_29635.mosspUnifiedResidual`:
  unified primal-auxiliary transition and criticality residual.
- `Papers.arxiv_2605_29635.smoothingDrift`, `Papers.arxiv_2605_29635.minPenalty`:
  smoothing-parameter drift `Δ_{k+1}` and minimum penalty `ρ̲_K`.
- `Papers.arxiv_2605_29635.mosspPIter`, `Papers.arxiv_2605_29635.polyakMomentum`,
  `Papers.arxiv_2605_29635.polyakPenaltyEst`, `Papers.arxiv_2605_29635.mosspPError`,
  `Papers.arxiv_2605_29635.mosspPResidual`: **MoSSP-P** (Polyak momentum) recursion and API.
- `Papers.arxiv_2605_29635.mosspRIter`, `Papers.arxiv_2605_29635.stormMomentum`,
  `Papers.arxiv_2605_29635.stormPenaltyEst`, `Papers.arxiv_2605_29635.mosspRError`,
  `Papers.arxiv_2605_29635.mosspRResidual`: **MoSSP-R** (STORM momentum) recursion and API.
- `Papers.arxiv_2605_29635.randomizedOutputMeasure`,
  `Papers.arxiv_2605_29635.randomizedOutput`, `Papers.arxiv_2605_29635.randomizedStep`,
  `Papers.arxiv_2605_29635.polyakOracleCalls`, `Papers.arxiv_2605_29635.stormOracleCalls`,
  `Papers.arxiv_2605_29635.IsIIDSampleSeq`, `Papers.arxiv_2605_29635.IsIIDStormSampleSeq`:
  uniformly sampled output measure, first-order oracle call counts, and i.i.d. sample laws.
- `Papers.arxiv_2605_29635.HasMonotoneStepBounds`,
  `Papers.arxiv_2605_29635.HasPolyakCoupling`,
  `Papers.arxiv_2605_29635.HasStormCoupling`: parameter schedule conditions.

## Source correspondence

- Equations `\label{Eq: The basic update of x}` and `\label{eq:bz_update}`
  (`sections/algorithm.tex:32-49`): `mosspStepX`, `mosspStepZ`, `mosspJointStep`.
- Algorithm `\label{alg:mossp-p}` and `\label{Eq: u-define-stochastic-polyak}`
  (`sections/algorithm.tex:55-105`): `mosspPIter`, `polyakMomentum`, `polyakPenaltyEst`,
  `mosspPError`, `mosspPResidual`, `polyakOracleCalls`.
- Algorithm `\label{alg:mossp-r}` and `\label{Eq: u-define-stochastic-storm}`
  (`sections/algorithm.tex:198-246`): `mosspRIter`, `stormMomentum`, `stormPenaltyEst`,
  `mosspRError`, `mosspRResidual`, `stormOracleCalls`.
- Parameter schedules `\label{Eq: basic parameter conditions for both algorithms}`, and
  `\label{Eq: the additional parameters assumptions in storm}`
  (`sections/appendices/complexity_analysis.tex:228-234, 582-585, 798-801`):
  `HasMonotoneStepBounds`, `HasPolyakCoupling`, `HasStormCoupling`.

## Formalization notes

None in algorithmic definitions.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open MeasureTheory ProbabilityTheory VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### Unified MoSSP Step, MoSSP-P, MoSSP-R, and Parameter Schedules -/

/-- Single proximal-gradient primal update `x^{k+1} = prox_{μ_k h}(z^k - μ_k G^k)`. -/
def mosspStepX {n : ℕ} (h : PrimalSpace n → EReal) (μ : ℝ)
    (z G_est : PrimalSpace n) : PrimalSpace n :=
  proxOp μ h (z - μ • G_est)

lemma mosspStepX_def {n : ℕ} (h : PrimalSpace n → EReal) (μ : ℝ) (z G_est : PrimalSpace n) :
    mosspStepX h μ z G_est = proxOp μ h (z - μ • G_est) := by rfl

@[simp]
lemma mosspStepX_apply {n : ℕ} (h : PrimalSpace n → EReal) (μ : ℝ) (z G_est : PrimalSpace n) :
    mosspStepX h μ z G_est = proxOp μ h (z - μ • G_est) := by rfl

/-- Single DME-inspired auxiliary update `z^{k+1} = z^k - β (prox_{μ_k g}(z^k) - x^{k+1})`. -/
def mosspStepZ {n : ℕ} (g : PrimalSpace n → ℝ) (μ β : ℝ)
    (z xNext : PrimalSpace n) : PrimalSpace n :=
  z - β • (proxOp μ (realToEReal g) z - xNext)

lemma mosspStepZ_def {n : ℕ} (g : PrimalSpace n → ℝ) (μ β : ℝ) (z xNext : PrimalSpace n) :
    mosspStepZ g μ β z xNext = z - β • (proxOp μ (realToEReal g) z - xNext) := by rfl

@[simp]
lemma mosspStepZ_apply {n : ℕ} (g : PrimalSpace n → ℝ) (μ β : ℝ) (z xNext : PrimalSpace n) :
    mosspStepZ g μ β z xNext = z - β • (proxOp μ (realToEReal g) z - xNext) := by rfl

/-- One-step joint `(x, z)` transition driven by a penalty-gradient estimator `G_est`. -/
def mosspJointStep {n : ℕ} (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (μ β : ℝ) (w : JointSpace n) (G_est : PrimalSpace n) : JointSpace n :=
  let xNext := mosspStepX h μ w.snd G_est
  mkJoint xNext (mosspStepZ g μ β w.snd xNext)

lemma mosspJointStep_def {n : ℕ} (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (μ β : ℝ) (w : JointSpace n) (G_est : PrimalSpace n) :
    mosspJointStep h g μ β w G_est =
      mkJoint (mosspStepX h μ w.snd G_est)
        (mosspStepZ g μ β w.snd (mosspStepX h μ w.snd G_est)) := by rfl

@[simp]
lemma mosspJointStep_fst {n : ℕ} (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (μ β : ℝ) (w : JointSpace n) (G_est : PrimalSpace n) :
    (mosspJointStep h g μ β w G_est).fst = mosspStepX h μ w.snd G_est := by
  simp [mosspJointStep]

@[simp]
lemma mosspJointStep_snd {n : ℕ} (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (μ β : ℝ) (w : JointSpace n) (G_est : PrimalSpace n) :
    (mosspJointStep h g μ β w G_est).snd =
      mosspStepZ g μ β w.snd (mosspStepX h μ w.snd G_est) := by
  simp [mosspJointStep]

/-- Unified criticality residual
`u^{k+1} := ∇Q_{ρ_k}(x^{k+1}) - G^k + μ_k⁻¹ (prox_{μ_k g}(z^k) - x^{k+1})`. -/
def mosspUnifiedResidual {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (g : PrimalSpace n → ℝ) (ρ μ : ℝ)
    (z_k x_next G_est : PrimalSpace n) : PrimalSpace n :=
  ∇ (quadPenalty f c ρ) x_next - G_est +
    μ⁻¹ • (proxOp μ (realToEReal g) z_k - x_next)

lemma mosspUnifiedResidual_def {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (g : PrimalSpace n → ℝ) (ρ μ : ℝ)
    (z_k x_next G_est : PrimalSpace n) :
    mosspUnifiedResidual f c g ρ μ z_k x_next G_est =
      ∇ (quadPenalty f c ρ) x_next - G_est +
        μ⁻¹ • (proxOp μ (realToEReal g) z_k - x_next) := by rfl

/-- Smoothing-parameter drift term
`Δ_{k+1} := (|μ_k - μ_{k+1}| / (2 μ_{k+1}²)) (C² + ‖x^{k+1} - z^{k+1}‖²)`. -/
def smoothingDrift {n : ℕ} (μ_k μ_next C : ℝ) (w_next : JointSpace n) : ℝ :=
  |μ_k - μ_next| / (2 * μ_next ^ 2) * (C ^ 2 + ‖w_next.fst - w_next.snd‖ ^ 2)

lemma smoothingDrift_def {n : ℕ} (μ_k μ_next C : ℝ) (w_next : JointSpace n) :
    smoothingDrift μ_k μ_next C w_next =
      |μ_k - μ_next| / (2 * μ_next ^ 2) * (C ^ 2 + ‖w_next.fst - w_next.snd‖ ^ 2) := by rfl

@[simp]
lemma smoothingDrift_self {n : ℕ} (μ C : ℝ) (w_next : JointSpace n) :
    smoothingDrift μ μ C w_next = 0 := by
  simp [smoothingDrift]

/-- Minimum penalty parameter `ρ̲_K := min_{0 ≤ k ≤ K - 1} ρ_k` for `K ≥ 1` (defaulting to `ρ 0`
at `K = 0`). -/
def minPenalty (ρ : ℕ → ℝ) (K : ℕ) : ℝ :=
  if hK : 0 < K then (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') ρ else ρ 0

lemma minPenalty_def (ρ : ℕ → ℝ) (K : ℕ) :
    minPenalty ρ K =
      if hK : 0 < K then (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') ρ
      else ρ 0 := by rfl

lemma minPenalty_le_of_lt {ρ : ℕ → ℝ} {k K : ℕ} (hk : k < K) :
    minPenalty ρ K ≤ ρ k := by
  have hK : 0 < K := Nat.zero_lt_of_lt hk
  simp only [minPenalty, hK, ↓reduceDIte]
  exact Finset.inf'_le ρ (Finset.mem_range.mpr hk)

@[simp]
lemma minPenalty_const (ρVal : ℝ) {K : ℕ} (hK : 0 < K) :
    minPenalty (fun _ ↦ ρVal) K = ρVal := by
  simp [minPenalty, hK]

/-- Internal coupled recursion `(w^k, s^k)` for the Polyak-momentum single-loop penalty method. -/
private def mosspPRec {n m : ℕ} {Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ξ) :
    ℕ → JointSpace n × PrimalSpace n
  | 0 => (w₀, ∇ (fun y ↦ tf y (ξ 0)) w₀.fst)
  | k + 1 =>
    let prev := mosspPRec tf c h g ρ μ α β w₀ ξ k
    let S_k := prev.2 + ρ k • constraintAdjoint c prev.1.fst (c prev.1.fst)
    let wNext := mosspJointStep h g (μ k) β prev.1 S_k
    let sNext := (1 - α k) • prev.2 + α k • ∇ (fun y ↦ tf y (ξ (k + 1))) wNext.fst
    (wNext, sNext)

/-- Joint iterate `w^k = (x^k, z^k)` of **MoSSP-P** at step `k` on sample path `ω`. -/
def mosspPIter {n m : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (ω : Ω) : JointSpace n :=
  (mosspPRec tf c h g ρ μ α β w₀ (fun j ↦ ξ j ω) k).1

/-- Polyak momentum gradient estimator `s^k` of **MoSSP-P** at step `k` on sample path `ω`. -/
def polyakMomentum {n m : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (ω : Ω) : PrimalSpace n :=
  (mosspPRec tf c h g ρ μ α β w₀ (fun j ↦ ξ j ω) k).2

/-- Penalized Polyak gradient estimator `S^k := s^k + ρ_k ∇c(x^k) c(x^k)` in **MoSSP-P**. -/
def polyakPenaltyEst {n m : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (ω : Ω) : PrimalSpace n :=
  let x_k := (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst
  polyakMomentum tf c h g ρ μ α β w₀ ξ k ω + ρ k • constraintAdjoint c x_k (c x_k)

@[simp]
lemma mosspPIter_zero {n m : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    mosspPIter tf c h g ρ μ α β w₀ ξ 0 ω = w₀ := by rfl

@[simp]
lemma polyakMomentum_zero {n m : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    polyakMomentum tf c h g ρ μ α β w₀ ξ 0 ω = ∇ (fun y ↦ tf y (ξ 0 ω)) w₀.fst := by rfl

@[simp]
lemma mosspPIter_succ {n m : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω =
      mosspJointStep h g (μ k) β (mosspPIter tf c h g ρ μ α β w₀ ξ k ω)
        (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω) := by rfl

@[simp]
lemma polyakMomentum_succ {n m : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    polyakMomentum tf c h g ρ μ α β w₀ ξ (k + 1) ω =
      (1 - α k) • polyakMomentum tf c h g ρ μ α β w₀ ξ k ω +
        α k • ∇ (fun y ↦ tf y (ξ (k + 1) ω))
          (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst := by rfl

lemma polyakPenaltyEst_def {n m : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω =
      polyakMomentum tf c h g ρ μ α β w₀ ξ k ω +
        ρ k • constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst
          (c (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) := by rfl

/-- Stochastic gradient estimation error `e^k := S^k - ∇Q_{ρ_k}(x^k)` in **MoSSP-P**. -/
def mosspPError {n m : ℕ} {Ω Ξ : Type*}
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : PrimalSpace n :=
  polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω -
    ∇ (quadPenalty f c (ρ k)) (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst

lemma mosspPError_def {n m : ℕ} {Ω Ξ : Type*}
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    mosspPError f tf c h g ρ μ α β w₀ ξ k ω =
      polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω -
        ∇ (quadPenalty f c (ρ k)) (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst := by rfl

/-- Criticality residual `u^{k+1}` of **MoSSP-P** at step `k` (corresponding to `x^{k+1}`). -/
def mosspPResidual {n m : ℕ} {Ω Ξ : Type*}
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : PrimalSpace n :=
  mosspUnifiedResidual f c g (ρ k) (μ k)
    (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).snd
    (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst
    (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω)

lemma mosspPResidual_def {n m : ℕ} {Ω Ξ : Type*}
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    mosspPResidual f tf c h g ρ μ α β w₀ ξ k ω =
      mosspUnifiedResidual f c g (ρ k) (μ k)
        (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).snd
        (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst
        (polyakPenaltyEst tf c h g ρ μ α β w₀ ξ k ω) := by rfl

/-- Internal coupled recursion `(w^k, d^k)` for the recursive-momentum STORM penalty method. -/
private def mosspRRec {n m b₀ : ℕ} {Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ₀ : Fin b₀ → Ξ) (ξ : ℕ → Ξ) :
    ℕ → JointSpace n × PrimalSpace n
  | 0 =>
    (w₀, (b₀ : ℝ)⁻¹ • ∑ j : Fin b₀, ∇ (fun y ↦ tf y (ξ₀ j)) w₀.fst)
  | k + 1 =>
    let prev := mosspRRec tf c h g ρ μ α β w₀ ξ₀ ξ k
    let D_k := prev.2 + ρ k • constraintAdjoint c prev.1.fst (c prev.1.fst)
    let wNext := mosspJointStep h g (μ k) β prev.1 D_k
    let dNext := ∇ (fun y ↦ tf y (ξ (k + 1))) wNext.fst +
      (1 - α k) • (prev.2 - ∇ (fun y ↦ tf y (ξ (k + 1))) prev.1.fst)
    (wNext, dNext)

/-- Joint iterate `w^k = (x^k, z^k)` of **MoSSP-R** at step `k` on sample path `ω`. -/
def mosspRIter {n m b₀ : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : JointSpace n :=
  (mosspRRec tf c h g ρ μ α β w₀ (fun j ↦ ξ₀ j ω) (fun j ↦ ξ j ω) k).1

/-- Recursive STORM momentum estimator `d^k` of **MoSSP-R** at step `k` on sample path `ω`. -/
def stormMomentum {n m b₀ : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : PrimalSpace n :=
  (mosspRRec tf c h g ρ μ α β w₀ (fun j ↦ ξ₀ j ω) (fun j ↦ ξ j ω) k).2

/-- Penalized recursive-momentum estimator `D^k := d^k + ρ_k ∇c(x^k) c(x^k)` in **MoSSP-R**. -/
def stormPenaltyEst {n m b₀ : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : PrimalSpace n :=
  let x_k := (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst
  stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k ω + ρ k • constraintAdjoint c x_k (c x_k)

@[simp]
lemma mosspRIter_zero {n m b₀ : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω = w₀ := by rfl

@[simp]
lemma stormMomentum_zero {n m b₀ : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω =
      (b₀ : ℝ)⁻¹ • ∑ j : Fin b₀, ∇ (fun y ↦ tf y (ξ₀ j ω)) w₀.fst := by rfl

@[simp]
lemma mosspRIter_succ {n m b₀ : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω =
      mosspJointStep h g (μ k) β (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω)
        (stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k ω) := by rfl

@[simp]
lemma stormMomentum_succ {n m b₀ : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω =
      ∇ (fun y ↦ tf y (ξ (k + 1) ω))
          (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst +
        (1 - α k) • (stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k ω -
          ∇ (fun y ↦ tf y (ξ (k + 1) ω))
            (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) := by rfl

lemma stormPenaltyEst_def {n m b₀ : ℕ} {Ω Ξ : Type*}
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k ω =
      stormMomentum tf c h g ρ μ α β w₀ ξ₀ ξ k ω +
        ρ k • constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst
          (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) := by rfl

/-- Stochastic gradient estimation error `e^k := D^k - ∇Q_{ρ_k}(x^k)` in **MoSSP-R**. -/
def mosspRError {n m b₀ : ℕ} {Ω Ξ : Type*}
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : PrimalSpace n :=
  stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k ω -
    ∇ (quadPenalty f c (ρ k)) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst

lemma mosspRError_def {n m b₀ : ℕ} {Ω Ξ : Type*}
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω =
      stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k ω -
        ∇ (quadPenalty f c (ρ k)) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst := by rfl

/-- Criticality residual `u^{k+1}` of **MoSSP-R** at step `k` (corresponding to `x^{k+1}`). -/
def mosspRResidual {n m b₀ : ℕ} {Ω Ξ : Type*}
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : PrimalSpace n :=
  mosspUnifiedResidual f c g (ρ k) (μ k)
    (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).snd
    (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst
    (stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k ω)

lemma mosspRResidual_def {n m b₀ : ℕ} {Ω Ξ : Type*}
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ k ω =
      mosspUnifiedResidual f c g (ρ k) (μ k)
        (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).snd
        (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst
        (stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k ω) := by rfl

/-- Product probability measure `P × Uniform(Fin K)` governing the sample trajectory together
with the independently drawn uniform output index `R ∈ {0, …, K - 1}`. -/
def randomizedOutputMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : ℕ) : Measure (Ω × Fin K) :=
  P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K)))

lemma randomizedOutputMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : ℕ) :
    randomizedOutputMeasure P K =
      P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))) := by rfl

/-- For `K ≥ 1` and a probability measure `P`, `randomizedOutputMeasure P K` is a probability
measure on `Ω × Fin K`. -/
lemma isProbabilityMeasure_randomizedOutputMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) :
    IsProbabilityMeasure (randomizedOutputMeasure P K) := by
  have hne : (Set.univ : Set (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Set.mem_univ _⟩
  have hunif : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ hne
  rw [randomizedOutputMeasure_def]
  infer_instance

/-- Uniformly selected random iterate `x^{R+1}` from `{x¹, …, x^K}` on `Ω × Fin K`. -/
def randomizedOutput {α : Type*} {Ω : Type*} {K : ℕ}
    (xSeq : ℕ → Ω → α) (p : Ω × Fin K) : α :=
  xSeq (p.2.val + 1) p.1

@[simp]
lemma randomizedOutput_apply {α : Type*} {Ω : Type*} {K : ℕ}
    (xSeq : ℕ → Ω → α) (p : Ω × Fin K) :
    randomizedOutput xSeq p = xSeq (p.2.val + 1) p.1 := by rfl

/-- Uniformly selected step-indexed quantity `Y_R` from `{Y_0, …, Y_{K-1}}` on `Ω × Fin K`. -/
def randomizedStep {α : Type*} {Ω : Type*} {K : ℕ}
    (ySeq : ℕ → Ω → α) (p : Ω × Fin K) : α :=
  ySeq p.2.val p.1

@[simp]
lemma randomizedStep_apply {α : Type*} {Ω : Type*} {K : ℕ}
    (ySeq : ℕ → Ω → α) (p : Ω × Fin K) :
    randomizedStep ySeq p = ySeq p.2.val p.1 := by rfl

/-- Total stochastic first-order oracle evaluations `K` performed by **MoSSP-P** in `K` steps
(one sample gradient `∇f̃(x^k, ξ^k)` per step `k = 0, …, K - 1`). -/
def polyakOracleCalls (K : ℕ) : ℕ := K

@[simp]
lemma polyakOracleCalls_eq (K : ℕ) : polyakOracleCalls K = K := by rfl

/-- Upper bound `b₀ + 2 * K` on the total stochastic first-order oracle evaluations performed by
**MoSSP-R**: `b₀` sample gradients at `k = 0` and two sample gradients `∇f̃(x^k, ξ^k)`,
`∇f̃(x^{k-1}, ξ^k)` per step `k = 1, …, K - 1`. -/
def stormOracleCalls (b₀ K : ℕ) : ℕ := b₀ + 2 * K

@[simp]
lemma stormOracleCalls_eq (b₀ K : ℕ) : stormOracleCalls b₀ K = b₀ + 2 * K := by rfl

/-- Independent and identically distributed sample sequence `{ξ^k}_{k ∈ ℕ}` with common law `ν`
on measurable space `(Ω, P)`. -/
structure IsIIDSampleSeq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (ν : Measure Ξ) (ξ : ℕ → Ω → Ξ) : Prop where
  /-- Mutual independence of `{ξ^k}_{k ∈ ℕ}` under `P`. -/
  indep : ProbabilityTheory.iIndepFun ξ P
  /-- Measurability of each sample `ξ^k`. -/
  measurable : ∀ k, Measurable (ξ k)
  /-- Identical marginal law `P ∘ (ξ^k)⁻¹ = ν`. -/
  map_eq : ∀ k, Measure.map (ξ k) P = ν

/-- Independent and identically distributed initial batch `{ξ^0_j}_{j ∈ Fin b₀}` and per-step
samples `{ξ^{k+1}}_{k ∈ ℕ}` with common law `ν` on measurable space `(Ω, P)`. -/
structure IsIIDStormSampleSeq {b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (ν : Measure Ξ)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) : Prop where
  /-- Mutual independence of the initial batch and all subsequent per-step samples under `P`. -/
  indep : ProbabilityTheory.iIndepFun (Sum.elim ξ₀ (fun k ↦ ξ (k + 1))) P
  /-- Measurability of each initial-batch sample `ξ^0_j`. -/
  measurable_init : ∀ j, Measurable (ξ₀ j)
  /-- Measurability of each per-step sample `ξ^{k+1}`. -/
  measurable_step : ∀ k, Measurable (ξ (k + 1))
  /-- Marginal law `P ∘ (ξ^0_j)⁻¹ = ν` for the initial batch. -/
  map_init : ∀ j, Measure.map (ξ₀ j) P = ν
  /-- Marginal law `P ∘ (ξ^{k+1})⁻¹ = ν` for each subsequent step. -/
  map_step : ∀ k, Measure.map (ξ (k + 1)) P = ν

/-- Base parameter schedule conditions shared by both single-loop penalty methods:
`0 < ρ₀ ≤ ρ_k ≤ ρ_{k+1}`, `0 < μ_{k+1} ≤ μ_k`, `μ_k L_{ρ_k} ≤ 1 / 4`, and `0 < β ≤ 1`. -/
structure HasMonotoneStepBounds (ρ μ : ℕ → ℝ) (ρ₀ L_f G C L_c β : ℝ) : Prop where
  /-- Positive base penalty lower bound `ρ₀ > 0`. -/
  pos_rho0 : 0 < ρ₀
  /-- Lower bound `ρ₀ ≤ ρ_k` for all `k`. -/
  rho0_le : ∀ k, ρ₀ ≤ ρ k
  /-- Nondecreasing penalty schedule `ρ_k ≤ ρ_{k+1}`. -/
  mono_rho : ∀ k, ρ k ≤ ρ (k + 1)
  /-- Strictly positive smoothing schedule `0 < μ_k`. -/
  pos_mu : ∀ k, 0 < μ k
  /-- Nonincreasing smoothing schedule `μ_{k+1} ≤ μ_k`. -/
  anti_mu : ∀ k, μ (k + 1) ≤ μ k
  /-- Step-size product bound `μ_k L_{ρ_k} ≤ 1 / 4`. -/
  mu_mul_smooth_le : ∀ k, μ k * penaltySmoothConst (ρ k) ρ₀ L_f G C L_c ≤ 1 / 4
  /-- Auxiliary stepsize positivity `0 < β`. -/
  pos_beta : 0 < β
  /-- Auxiliary stepsize upper bound `β ≤ 1`. -/
  beta_le_one : β ≤ 1

/-- Additional Polyak-momentum coupling conditions: `α_k ∈ (0, 1)`, `1 / α_k ≤ 1 / (2 μ_k)`,
and `L_{ρ_k} + (2 / α_k) L_f² ≤ (3 / 4) (1 / (2 μ_k))`. -/
structure HasPolyakCoupling (ρ μ α : ℕ → ℝ) (ρ₀ L_f G C L_c : ℝ) : Prop where
  /-- Momentum weight positivity `0 < α_k`. -/
  pos_alpha : ∀ k, 0 < α k
  /-- Momentum weight upper bound `α_k < 1`. -/
  alpha_lt_one : ∀ k, α k < 1
  /-- Reciprocal coupling `1 / α_k ≤ 1 / (2 μ_k)`. -/
  inv_alpha_le : ∀ k, (α k)⁻¹ ≤ (2 * μ k)⁻¹
  /-- Combined smoothness-momentum bound `L_{ρ_k} + (2 / α_k) L_f² ≤ (3 / 4) (2 μ_k)⁻¹`. -/
  smooth_add_le : ∀ k,
    penaltySmoothConst (ρ k) ρ₀ L_f G C L_c + 2 / α k * L_f ^ 2 ≤ (3 / 4) * (2 * μ k)⁻¹

/-- Additional recursive-momentum (STORM) coupling conditions: `0 < 32 μ_k² L_f² ≤ α_k ≤ 1`
(with `0 < α_k` covering `L_f = 0`). -/
structure HasStormCoupling (μ α : ℕ → ℝ) (L_f : ℝ) : Prop where
  /-- Momentum weight positivity `0 < α_k`. -/
  pos_alpha : ∀ k, 0 < α k
  /-- Momentum weight upper bound `α_k ≤ 1`. -/
  alpha_le_one : ∀ k, α k ≤ 1
  /-- Quadratic coupling `32 μ_k² L_f² ≤ α_k`. -/
  sq_mu_le_alpha : ∀ k, 32 * μ k ^ 2 * L_f ^ 2 ≤ α k

end Papers.arxiv_2605_29635

end
