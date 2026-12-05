module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chen Li, Jeffrey Fang, Sasanka
   Polisetti, Yuexi Song, Glen Chou, "Robustness without Wrinkles: Parallel Simulation and
   Robust MPC for Certified Deformable Manipulation", arXiv:2606.14188 (v1),
   https://arxiv.org/abs/2606.14188v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differentiable Deformable-Object Simulation Core

Formalization of Section 2 (`preliminaries.tex`) and Section 3.1 (`method.tex`) of
`arXiv:2606.14188v1`:

1. **Uncertain closed-loop dynamics and causal output policies**: Euclidean unit-ball disturbance
   sets `unitEuclideanBall`, causal policies `CausalOutputPolicy`, mutually recursive trajectories
   `closedLoopState` and `closedLoopMeas`, closed-loop control readout `closedLoopControl`, nominal
   bridge `closedLoopState_eq_stateRollout_of_zero_disturbance` to `Dynamics.stateRollout`, and
   strict causality congruence `closedLoopState_congr`.
2. **Anitescu friction cone and conic duality**: `ContactVec`, `normalContactVec`,
   `frictionCone`, `dualFrictionCone`, exact inner-dual identities `innerDual_frictionCone` and
   `innerDual_dualFrictionCone` for all `μ ≥ 0`, recovery of `ProperCone.secondOrderCone` at
   `μ = 1` (`frictionCone_one_eq_secondOrderCone`), regularity and salience for `0 < μ`
   (`isRegular_frictionCone`, `isSalient_dualFrictionCone`), and failure of dual salience at `μ = 0`
   (`not_isSalient_dualFrictionCone_zero`).
3. **Implicit quasi-static dynamics and cone complementarity**: `IsHolonomicComplementarity`,
   `IsContactComplementarity`, `IsQuasiStaticDynamics`, pairing nonnegativity
   `inner_nonneg_of_mem_dualFrictionCone_of_mem_frictionCone`, projection characterization
   `isContactComplementarity_iff_proj`, and variational characterization
   `isContactComplementarity_iff_variational`.
4. **Two-stage differentiable solver**: `firstStageResidual`, `firstStageJacobian`,
   `adjointRealCLM`, `adjointFlipCLM`, exact Fréchet derivatives `hasFDerivAt_firstStageResidual`
   and `hasFDerivAt_firstStageResidual_params`, second-stage conic QP `secondStageObj`,
   `secondStageFeasible`, `IsSecondStageKKT`, global optimality `secondStage_globalMin_of_kkt`,
   strict-PD uniqueness `secondStage_unique_globalMin_of_kkt`, and variational necessity
   `secondStage_variational_ineq_of_min`.

## Main declarations

- `unitEuclideanBall`, `CausalOutputPolicy`, `closedLoopState`, `closedLoopMeas`,
  `closedLoopControl`, `closedLoopState_eq_stateRollout_of_zero_disturbance`,
  `closedLoopState_congr`, `closedLoopMeas_congr`.
- `ContactVec`, `normalContactVec`, `frictionCone`, `dualFrictionCone`, `innerDual_frictionCone`,
  `innerDual_dualFrictionCone`, `frictionCone_one_eq_secondOrderCone`,
  `dualFrictionCone_one_eq_secondOrderCone`, `isSalient_frictionCone`, `isSolid_dualFrictionCone`,
  `isSolid_frictionCone`, `isRegular_frictionCone`, `isSalient_dualFrictionCone`,
  `isRegular_dualFrictionCone`, `not_isSalient_dualFrictionCone_zero`,
  `not_isSolid_frictionCone_zero`, `not_isRegular_frictionCone_zero`.
- `IsHolonomicComplementarity`, `IsContactComplementarity`, `IsQuasiStaticDynamics`,
  `inner_nonneg_of_mem_dualFrictionCone_of_mem_frictionCone`, `cone_complementarity_iff_proj`,
  `cone_complementarity_iff_variational`, `isContactComplementarity_iff_proj`,
  `isContactComplementarity_iff_variational`.
- `firstStageResidual`, `firstStageJacobian`, `adjointRealCLM`, `adjointFlipCLM`,
  `hasFDerivAt_firstStageResidual`, `hasFDerivAt_firstStageResidual_params`, `secondStageObj`,
  `secondStageFeasible`, `IsSecondStageKKT`, `secondStage_globalMin_of_kkt`,
  `secondStage_unique_globalMin_of_kkt`, `secondStage_variational_ineq_of_min`.

## Source correspondence

- `contents/preliminaries.tex` (`\eqref{eq:dynamics_real}`, `\eqref{eq:measurements_real}`,
  `\eqref{eq:dynamics_sim}`, `\eqref{eq:output_feedback_ideal}`): Section 1.
- `contents/method.tex` Section 3.1 (`\eqref{eq:dynamics}`–`\eqref{eq:dynamics-second-stage}`):
  Sections 2–4.

## Formalization Notes

None.
-/

@[expose] public section

open Filter PaperLib
open scoped Matrix Topology

namespace Papers.arxiv_2606_14188

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-! ### 1. Closed-loop uncertain dynamics and causal output policies -/

section ClosedLoopDynamics

/-- Closed Euclidean unit ball `{w : EuclideanSpace ℝ (Fin d) | ‖w‖ ≤ 1}`. -/
def unitEuclideanBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}

/-- Definitional equality for `unitEuclideanBall`. -/
lemma unitEuclideanBall_def (d : ℕ) :
    unitEuclideanBall d = {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} := rfl

/-- Membership characterization for `unitEuclideanBall`. -/
@[simp, grind =] lemma mem_unitEuclideanBall_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitEuclideanBall d ↔ ‖x‖ ≤ 1 := .rfl

/-- Zero belongs to `unitEuclideanBall d`. -/
theorem zero_mem_unitEuclideanBall (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ unitEuclideanBall d := by
  simp only [mem_unitEuclideanBall_iff, norm_zero, zero_le_one]

/-- Causal time-indexed output-feedback policy `π = (π_0, π_1, ...)` mapping measurement histories
`(y_0, ..., y_k)` to control inputs `u_k`. -/
abbrev CausalOutputPolicy (ny nu : ℕ) : Type :=
  ∀ k : ℕ, (Fin (k + 1) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin nu)

section RolloutRecursion

variable {nq nu ny : ℕ}
  (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
  (h : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin ny))
  (E : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
  (F : EuclideanSpace ℝ (Fin nq) → Matrix (Fin ny) (Fin ny) ℝ)
  (q₀ : EuclideanSpace ℝ (Fin nq)) (y₀ : EuclideanSpace ℝ (Fin ny))
  (π : CausalOutputPolicy ny nu)
  (w : ℕ → EuclideanSpace ℝ (Fin nq)) (e : ℕ → EuclideanSpace ℝ (Fin ny))

mutual

/-- Closed-loop state trajectory under uncertain dynamics `q_{k+1} = f(q_k, u_k) + E(q_k) w_k`
driven by causal output-feedback `u_k = π_k(y_0, ..., y_k)`. -/
def closedLoopState : ℕ → EuclideanSpace ℝ (Fin nq)
  | 0 => q₀
  | k + 1 =>
    let qk := closedLoopState k
    let uk := π k (fun i : Fin (k + 1) ↦ closedLoopMeas i.val)
    f qk uk + WithLp.toLp 2 (E qk *ᵥ (w k).ofLp)
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self _
  · exact i.isLt

/-- Closed-loop measurement sequence `y_{k+1} = h(q_k) + F(q_k) e_k` coupled to
`closedLoopState`. -/
def closedLoopMeas : ℕ → EuclideanSpace ℝ (Fin ny)
  | 0 => y₀
  | k + 1 =>
    let qk := closedLoopState k
    h qk + WithLp.toLp 2 (F qk *ᵥ (e k).ofLp)
termination_by k => k
decreasing_by exact Nat.lt_succ_self _

end

/-- Definitional value of `closedLoopState` at step `0`. -/
@[simp, grind =] lemma closedLoopState_zero :
    closedLoopState f h E F q₀ y₀ π w e 0 = q₀ := by rw [closedLoopState]

/-- One-step recurrence for `closedLoopState`. -/
@[simp, grind =] lemma closedLoopState_succ (k : ℕ) :
    closedLoopState f h E F q₀ y₀ π w e (k + 1) =
      f (closedLoopState f h E F q₀ y₀ π w e k)
        (π k (fun i : Fin (k + 1) ↦ closedLoopMeas f h E F q₀ y₀ π w e i.val)) +
      WithLp.toLp 2 (E (closedLoopState f h E F q₀ y₀ π w e k) *ᵥ (w k).ofLp) := by
  rw [closedLoopState]

/-- Definitional value of `closedLoopMeas` at step `0`. -/
@[simp, grind =] lemma closedLoopMeas_zero :
    closedLoopMeas f h E F q₀ y₀ π w e 0 = y₀ := by rw [closedLoopMeas]

/-- One-step recurrence for `closedLoopMeas`. -/
@[simp, grind =] lemma closedLoopMeas_succ (k : ℕ) :
    closedLoopMeas f h E F q₀ y₀ π w e (k + 1) =
      h (closedLoopState f h E F q₀ y₀ π w e k) +
        WithLp.toLp 2 (F (closedLoopState f h E F q₀ y₀ π w e k) *ᵥ (e k).ofLp) := by
  rw [closedLoopMeas]

/-- Closed-loop control input `u_k = π_k(y_0, ..., y_k)` generated along the coupled rollout. -/
def closedLoopControl (k : ℕ) : EuclideanSpace ℝ (Fin nu) :=
  π k (fun i : Fin (k + 1) ↦ closedLoopMeas f h E F q₀ y₀ π w e i.val)

/-- Definitional equality for `closedLoopControl`. -/
lemma closedLoopControl_def :
    closedLoopControl f h E F q₀ y₀ π w e =
      fun k ↦ π k (fun i : Fin (k + 1) ↦ closedLoopMeas f h E F q₀ y₀ π w e i.val) := rfl

/-- Evaluation formula for `closedLoopControl`. -/
@[simp, grind =] lemma closedLoopControl_apply (k : ℕ) :
    closedLoopControl f h E F q₀ y₀ π w e k =
      π k (fun i : Fin (k + 1) ↦ closedLoopMeas f h E F q₀ y₀ π w e i.val) := rfl

end RolloutRecursion

/-- Under zero process disturbance (`w = 0`) and an open-loop policy `π k _ = v k`,
`closedLoopState` recovers the nominal simulator rollout `Dynamics.stateRollout`. -/
theorem closedLoopState_eq_stateRollout_of_zero_disturbance {nq nu ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (h : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin ny))
    (E : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (F : EuclideanSpace ℝ (Fin nq) → Matrix (Fin ny) (Fin ny) ℝ)
    (q₀ : EuclideanSpace ℝ (Fin nq)) (y₀ : EuclideanSpace ℝ (Fin ny))
    (v : ℕ → EuclideanSpace ℝ (Fin nu)) (e : ℕ → EuclideanSpace ℝ (Fin ny)) (k : ℕ) :
    closedLoopState f h E F q₀ y₀ (fun t _ ↦ v t) (fun _ ↦ 0) e k =
      Dynamics.stateRollout (fun _ q u ↦ f q u) q₀ v k := by
  induction k with
  | zero => rw [closedLoopState_zero, Dynamics.stateRollout_zero]
  | succ k ih =>
    rw [closedLoopState_succ, ih, Dynamics.stateRollout_succ]
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, add_zero]

private lemma closedLoop_congr_upto {nq nu ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (h : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin ny))
    (E : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (F : EuclideanSpace ℝ (Fin nq) → Matrix (Fin ny) (Fin ny) ℝ)
    (q₀ : EuclideanSpace ℝ (Fin nq)) (y₀ : EuclideanSpace ℝ (Fin ny))
    {π₁ π₂ : CausalOutputPolicy ny nu}
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin nq)} {e₁ e₂ : ℕ → EuclideanSpace ℝ (Fin ny)}
    (k : ℕ) (hπ : ∀ t < k, π₁ t = π₂ t) (hw : ∀ t < k, w₁ t = w₂ t)
    (he : ∀ t < k, e₁ t = e₂ t) :
    ∀ m ≤ k,
      closedLoopState f h E F q₀ y₀ π₁ w₁ e₁ m = closedLoopState f h E F q₀ y₀ π₂ w₂ e₂ m ∧
      closedLoopMeas f h E F q₀ y₀ π₁ w₁ e₁ m = closedLoopMeas f h E F q₀ y₀ π₂ w₂ e₂ m := by
  induction k with
  | zero =>
    intro m hm; obtain rfl : m = 0 := Nat.le_zero.mp hm
    rw [closedLoopState_zero, closedLoopState_zero, closedLoopMeas_zero, closedLoopMeas_zero]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hih := ih (fun t ht ↦ hπ t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hw t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ he t (Nat.lt_succ_of_lt ht))
    intro m hm
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hih m (Nat.le_of_lt_succ hlt)
    · have hqk := (hih k le_rfl).1
      have hy :
          (fun i : Fin (k + 1) ↦ closedLoopMeas f h E F q₀ y₀ π₁ w₁ e₁ i.val) =
            (fun i : Fin (k + 1) ↦ closedLoopMeas f h E F q₀ y₀ π₂ w₂ e₂ i.val) :=
        funext fun i ↦ (hih i.val (Nat.le_of_lt_succ i.isLt)).2
      refine ⟨?_, ?_⟩
      · rw [closedLoopState_succ, closedLoopState_succ, hqk, hy,
          hπ k (Nat.lt_succ_self k), hw k (Nat.lt_succ_self k)]
      · rw [closedLoopMeas_succ, closedLoopMeas_succ, hqk, he k (Nat.lt_succ_self k)]

/-- Strict causality of `closedLoopState`: the state at step `k` depends only on policies,
process disturbances, and measurement noises at times `t < k`. -/
theorem closedLoopState_congr {nq nu ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (h : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin ny))
    (E : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (F : EuclideanSpace ℝ (Fin nq) → Matrix (Fin ny) (Fin ny) ℝ)
    (q₀ : EuclideanSpace ℝ (Fin nq)) (y₀ : EuclideanSpace ℝ (Fin ny))
    {π₁ π₂ : CausalOutputPolicy ny nu}
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin nq)} {e₁ e₂ : ℕ → EuclideanSpace ℝ (Fin ny)}
    {k : ℕ} (hπ : ∀ t < k, π₁ t = π₂ t) (hw : ∀ t < k, w₁ t = w₂ t)
    (he : ∀ t < k, e₁ t = e₂ t) :
    closedLoopState f h E F q₀ y₀ π₁ w₁ e₁ k = closedLoopState f h E F q₀ y₀ π₂ w₂ e₂ k :=
  (closedLoop_congr_upto f h E F q₀ y₀ k hπ hw he k le_rfl).1

/-- Strict causality of `closedLoopMeas`: the measurement at step `k` depends only on policies,
process disturbances, and measurement noises at times `t < k`. -/
theorem closedLoopMeas_congr {nq nu ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (h : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin ny))
    (E : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (F : EuclideanSpace ℝ (Fin nq) → Matrix (Fin ny) (Fin ny) ℝ)
    (q₀ : EuclideanSpace ℝ (Fin nq)) (y₀ : EuclideanSpace ℝ (Fin ny))
    {π₁ π₂ : CausalOutputPolicy ny nu}
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin nq)} {e₁ e₂ : ℕ → EuclideanSpace ℝ (Fin ny)}
    {k : ℕ} (hπ : ∀ t < k, π₁ t = π₂ t) (hw : ∀ t < k, w₁ t = w₂ t)
    (he : ∀ t < k, e₁ t = e₂ t) :
    closedLoopMeas f h E F q₀ y₀ π₁ w₁ e₁ k = closedLoopMeas f h E F q₀ y₀ π₂ w₂ e₂ k :=
  (closedLoop_congr_upto f h E F q₀ y₀ k hπ hw he k le_rfl).2

end ClosedLoopDynamics

/-! ### 2. Anitescu friction cone and conic duality -/

section FrictionCones

/-- Three-dimensional contact force/velocity Hilbert space `ℝ × ℝ²` with `L²` norm and inner
product. -/
abbrev ContactVec : Type := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))

/-- Normal contact embedding `φ ↦ (φ, 0)` representing `[φ, 0, 0]ᵀ`. -/
def normalContactVec (φ : ℝ) : ContactVec :=
  WithLp.toLp 2 (φ, (0 : EuclideanSpace ℝ (Fin 2)))

/-- Definitional equality for `normalContactVec`. -/
lemma normalContactVec_def (φ : ℝ) :
    normalContactVec φ = WithLp.toLp 2 (φ, (0 : EuclideanSpace ℝ (Fin 2))) := rfl

/-- Normal component of `normalContactVec`. -/
@[simp, grind =] lemma normalContactVec_fst (φ : ℝ) : (normalContactVec φ).fst = φ := rfl

/-- Tangential component of `normalContactVec`. -/
@[simp, grind =] lemma normalContactVec_snd (φ : ℝ) : (normalContactVec φ).snd = 0 := rfl

/-- Anitescu Coulomb friction cone `{z : ContactVec | 0 ≤ z.fst ∧ ‖z.snd‖ ≤ μ * z.fst}` for
friction coefficient `μ ≥ 0`. -/
def frictionCone (μ : ℝ) (hμ : 0 ≤ μ) : ProperCone ℝ ContactVec where
  carrier := {z | 0 ≤ z.fst ∧ ‖z.snd‖ ≤ μ * z.fst}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd] at ha hb ⊢
    refine ⟨add_nonneg ha.1 hb.1, ?_⟩
    calc ‖a.snd + b.snd‖ ≤ ‖a.snd‖ + ‖b.snd‖ := norm_add_le a.snd b.snd
      _ ≤ μ * a.fst + μ * b.fst := add_le_add ha.2 hb.2
      _ = μ * (a.fst + b.fst) := by ring
  zero_mem' := by simp only [Set.mem_ofPred_eq, WithLp.zero_fst, le_refl, WithLp.zero_snd,
    norm_zero, mul_zero, and_self]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change 0 ≤ c.1 * a.fst ∧ ‖c.1 • a.snd‖ ≤ μ * (c.1 * a.fst)
    refine ⟨mul_nonneg c.2 ha.1, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg c.2]
    calc c.1 * ‖a.snd‖ ≤ c.1 * (μ * a.fst) := mul_le_mul_of_nonneg_left ha.2 c.2
      _ = μ * (c.1 * a.fst) := by ring
  isClosed' := by
    have hμ_nonneg : 0 ≤ μ := hμ
    exact (isClosed_le continuous_const (WithLp.fstL 2 ℝ _ _).continuous).inter
      (isClosed_le (WithLp.sndL 2 ℝ _ _).continuous.norm
        (continuous_const.mul (WithLp.fstL 2 ℝ _ _).continuous))

/-- Definitional carrier equality for `frictionCone`. -/
lemma frictionCone_def (μ : ℝ) (hμ : 0 ≤ μ) :
    (frictionCone μ hμ : Set ContactVec) = {z | 0 ≤ z.fst ∧ ‖z.snd‖ ≤ μ * z.fst} := rfl

/-- Membership characterization for `frictionCone`. -/
@[simp, grind =] lemma mem_frictionCone_iff {μ : ℝ} (hμ : 0 ≤ μ) {z : ContactVec} :
    z ∈ frictionCone μ hμ ↔ 0 ≤ z.fst ∧ ‖z.snd‖ ≤ μ * z.fst := .rfl

/-- Dual friction cone `{w : ContactVec | μ * ‖w.snd‖ ≤ w.fst}` for friction coefficient
`μ ≥ 0`. -/
def dualFrictionCone (μ : ℝ) (hμ : 0 ≤ μ) : ProperCone ℝ ContactVec where
  carrier := {w | μ * ‖w.snd‖ ≤ w.fst}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.add_snd, WithLp.add_fst] at ha hb ⊢
    calc μ * ‖a.snd + b.snd‖ ≤ μ * (‖a.snd‖ + ‖b.snd‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le a.snd b.snd) hμ
      _ = μ * ‖a.snd‖ + μ * ‖b.snd‖ := by ring
      _ ≤ a.fst + b.fst := add_le_add ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, WithLp.zero_snd, norm_zero, mul_zero,
    WithLp.zero_fst, le_refl]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change μ * ‖c.1 • a.snd‖ ≤ c.1 * a.fst
    rw [norm_smul, Real.norm_of_nonneg c.2]
    calc μ * (c.1 * ‖a.snd‖) = c.1 * (μ * ‖a.snd‖) := by ring
      _ ≤ c.1 * a.fst := mul_le_mul_of_nonneg_left ha c.2
  isClosed' :=
    isClosed_le (continuous_const.mul (WithLp.sndL 2 ℝ _ _).continuous.norm)
      (WithLp.fstL 2 ℝ _ _).continuous

/-- Definitional carrier equality for `dualFrictionCone`. -/
lemma dualFrictionCone_def (μ : ℝ) (hμ : 0 ≤ μ) :
    (dualFrictionCone μ hμ : Set ContactVec) = {w | μ * ‖w.snd‖ ≤ w.fst} := rfl

/-- Membership characterization for `dualFrictionCone`. -/
@[simp, grind =] lemma mem_dualFrictionCone_iff {μ : ℝ} (hμ : 0 ≤ μ) {w : ContactVec} :
    w ∈ dualFrictionCone μ hμ ↔ μ * ‖w.snd‖ ≤ w.fst := .rfl

/-- For every `μ ≥ 0` (including `μ = 0`), the inner dual cone of `frictionCone μ hμ` is
`dualFrictionCone μ hμ`. -/
@[simp] theorem innerDual_frictionCone (μ : ℝ) (hμ : 0 ≤ μ) :
    ProperCone.innerDual (frictionCone μ hμ : Set ContactVec) = dualFrictionCone μ hμ := by
  ext w
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_frictionCone_iff,
    mem_dualFrictionCone_iff]
  refine ⟨fun h ↦ ?_, fun hw z ⟨hz0, hz⟩ ↦ ?_⟩
  · rcases eq_or_ne w.snd 0 with hw0 | hw0
    · have h₁ : 0 ≤ inner ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) w :=
        h ⟨zero_le_one, by
          simp only [WithLp.toLp_snd, norm_zero, WithLp.toLp_fst, mul_one]; exact hμ⟩
      rw [WithLp.prod_inner_apply] at h₁
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_zero_left, add_zero, RCLike.inner_apply,
        RCLike.conj_to_real, mul_one, hw0, norm_zero, mul_zero] at h₁ ⊢
      exact h₁
    · have hpos : 0 < ‖w.snd‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℝ (Fin 2) := -(‖w.snd‖⁻¹ • w.snd)
      have hu : ‖u‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have hmem : WithLp.toLp 2 ((1 : ℝ), μ • u) ∈ frictionCone μ hμ := by
        rw [mem_frictionCone_iff]; refine ⟨zero_le_one, ?_⟩
        simp only [WithLp.toLp_snd, WithLp.toLp_fst, norm_smul, Real.norm_of_nonneg hμ, hu, mul_one]
        exact le_rfl
      have h₁ : 0 ≤ inner ℝ (WithLp.toLp 2 ((1 : ℝ), μ • u)) w := h hmem
      rw [WithLp.prod_inner_apply] at h₁
      simp only [u, WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, RCLike.conj_to_real,
        mul_one, inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq] at h₁
      have hcancel : ‖w.snd‖⁻¹ * ‖w.snd‖ ^ 2 = ‖w.snd‖ := by rw [sq, inv_mul_cancel_left₀ hpos.ne']
      rw [hcancel] at h₁; linarith
  · change 0 ≤ inner ℝ z w; rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, RCLike.conj_to_real]
    have hcs : -(‖z.snd‖ * ‖w.snd‖) ≤ inner ℝ z.snd w.snd :=
      (abs_le.mp (abs_real_inner_le_norm z.snd w.snd)).1
    have hmul : ‖z.snd‖ * ‖w.snd‖ ≤ z.fst * w.fst := by
      calc ‖z.snd‖ * ‖w.snd‖ ≤ (μ * z.fst) * ‖w.snd‖ :=
          mul_le_mul_of_nonneg_right hz (norm_nonneg _)
        _ = z.fst * (μ * ‖w.snd‖) := by ring
        _ ≤ z.fst * w.fst := mul_le_mul_of_nonneg_left hw hz0
    linarith

/-- For every `μ ≥ 0` (including `μ = 0`), the inner dual cone of `dualFrictionCone μ hμ` is
`frictionCone μ hμ`. -/
@[simp] theorem innerDual_dualFrictionCone (μ : ℝ) (hμ : 0 ≤ μ) :
    ProperCone.innerDual (dualFrictionCone μ hμ : Set ContactVec) = frictionCone μ hμ := by
  rw [← innerDual_frictionCone μ hμ, ProperCone.innerDual_innerDual]

/-- At `μ = 1`, `frictionCone` recovers `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem frictionCone_one_eq_secondOrderCone :
    frictionCone 1 zero_le_one = ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  ext z; rw [mem_frictionCone_iff, ProperCone.mem_secondOrderCone_iff, one_mul]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(norm_nonneg z.snd).trans h, h⟩⟩

/-- At `μ = 1`, `dualFrictionCone` recovers `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`.
-/
theorem dualFrictionCone_one_eq_secondOrderCone :
    dualFrictionCone 1 zero_le_one = ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  ext z; rw [mem_dualFrictionCone_iff, ProperCone.mem_secondOrderCone_iff, one_mul]

/-- For every `μ ≥ 0`, `frictionCone μ hμ` is salient. -/
theorem isSalient_frictionCone (μ : ℝ) (hμ : 0 ≤ μ) : (frictionCone μ hμ).IsSalient := by
  rw [ProperCone.isSalient_iff]; intro z hz hnz
  rw [mem_frictionCone_iff] at hz hnz; rw [WithLp.neg_fst, WithLp.neg_snd, norm_neg] at hnz
  have hfst : z.fst = 0 := by linarith
  have hsnd : z.snd = 0 := norm_le_zero_iff.mp (by nlinarith [hz.2, hfst])
  exact prodLp_ext hfst hsnd

/-- For every `μ ≥ 0`, `dualFrictionCone μ hμ` is solid. -/
theorem isSolid_dualFrictionCone (μ : ℝ) (hμ : 0 ≤ μ) : (dualFrictionCone μ hμ).IsSolid := by
  rw [ProperCone.isSolid_iff]; refine ⟨normalContactVec 1, mem_interior.mpr ?_⟩
  refine ⟨{z | μ * ‖z.snd‖ < z.fst}, fun z hz ↦ le_of_lt (Set.mem_ofPred_eq.mp hz), ?_, ?_⟩
  · exact isOpen_lt (continuous_const.mul (WithLp.sndL 2 ℝ _ _).continuous.norm)
      (WithLp.fstL 2 ℝ _ _).continuous
  · simp only [Set.mem_ofPred_eq, normalContactVec_snd, norm_zero, mul_zero,
      normalContactVec_fst, zero_lt_one]

/-- For every `μ > 0`, `frictionCone μ hμ` is solid. -/
theorem isSolid_frictionCone {μ : ℝ} (hμ : 0 < μ) : (frictionCone μ hμ.le).IsSolid := by
  rw [ProperCone.isSolid_iff]; refine ⟨normalContactVec 1, mem_interior.mpr ?_⟩
  refine ⟨{z | 0 < z.fst ∧ ‖z.snd‖ < μ * z.fst},
    fun z hz ↦ ⟨(Set.mem_ofPred_eq.mp hz).1.le, (Set.mem_ofPred_eq.mp hz).2.le⟩, ?_, ?_⟩
  · exact (isOpen_lt continuous_const (WithLp.fstL 2 ℝ _ _).continuous).inter
      (isOpen_lt (WithLp.sndL 2 ℝ _ _).continuous.norm
        (continuous_const.mul (WithLp.fstL 2 ℝ _ _).continuous))
  · simp only [Set.mem_ofPred_eq, normalContactVec_fst, zero_lt_one, normalContactVec_snd,
      norm_zero, mul_one, hμ, and_self]

/-- For every `μ > 0`, `frictionCone μ hμ.le` is regular (both salient and solid). -/
theorem isRegular_frictionCone {μ : ℝ} (hμ : 0 < μ) : (frictionCone μ hμ.le).IsRegular := by
  rw [ProperCone.isRegular_iff]; exact ⟨isSalient_frictionCone μ hμ.le, isSolid_frictionCone hμ⟩

/-- For every `μ > 0`, `dualFrictionCone μ hμ.le` is salient. -/
theorem isSalient_dualFrictionCone {μ : ℝ} (hμ : 0 < μ) :
    (dualFrictionCone μ hμ.le).IsSalient := by
  rw [← innerDual_frictionCone μ hμ.le, ProperCone.isSalient_innerDual_iff_isSolid]
  exact isSolid_frictionCone hμ

/-- For every `μ > 0`, `dualFrictionCone μ hμ.le` is regular. -/
theorem isRegular_dualFrictionCone {μ : ℝ} (hμ : 0 < μ) :
    (dualFrictionCone μ hμ.le).IsRegular := by
  rw [ProperCone.isRegular_iff]
  exact ⟨isSalient_dualFrictionCone hμ, isSolid_dualFrictionCone μ hμ.le⟩

/-- At `μ = 0`, `dualFrictionCone 0 le_rfl` fails to be salient (contains the tangential plane). -/
theorem not_isSalient_dualFrictionCone_zero : ¬ (dualFrictionCone 0 le_rfl).IsSalient := by
  rw [ProperCone.isSalient_iff]; intro h
  let z : ContactVec := WithLp.toLp 2 ((0 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
  have hz : z ∈ dualFrictionCone 0 le_rfl := by
    simp only [z, mem_dualFrictionCone_iff, zero_mul, WithLp.toLp_fst, le_refl]
  have hnz : -z ∈ dualFrictionCone 0 le_rfl := by
    simp only [z, mem_dualFrictionCone_iff, zero_mul, WithLp.neg_fst, WithLp.toLp_fst, neg_zero,
      le_refl]
  have h0 := congrArg (fun w : ContactVec ↦ w.snd.ofLp 0) (h hz hnz)
  simp only [z, WithLp.toLp_snd, WithLp.zero_snd, PiLp.zero_apply,
    Matrix.cons_val_zero] at h0
  exact one_ne_zero h0

/-- At `μ = 0`, `frictionCone 0 le_rfl` has empty interior and is not solid. -/
theorem not_isSolid_frictionCone_zero : ¬ (frictionCone 0 le_rfl).IsSolid := by
  rw [← innerDual_dualFrictionCone 0 le_rfl, ProperCone.isSolid_innerDual_iff_isSalient]
  exact not_isSalient_dualFrictionCone_zero

/-- At `μ = 0`, `frictionCone 0 le_rfl` is not regular. -/
theorem not_isRegular_frictionCone_zero : ¬ (frictionCone 0 le_rfl).IsRegular := by
  rw [ProperCone.isRegular_iff]; exact fun h ↦ not_isSolid_frictionCone_zero h.2

end FrictionCones

/-! ### 3. Implicit quasi-static dynamics and cone complementarity -/

section ComplementarityAndDynamics

section CompPredicates
variable {nq : ℕ}
  (Jh : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
  (ch : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
  (Jc : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec))
  (phi : EuclideanSpace ℝ (Fin nq) → ℝ)

/-- Holonomic equality complementarity `0 = J(q)(q⁺ - q) + c(q) ⟂ λ ∈ ℝ³`. -/
def IsHolonomicComplementarity (q qPlus : EuclideanSpace ℝ (Fin nq))
    (lam : EuclideanSpace ℝ (Fin 3)) : Prop :=
  Jh q (qPlus - q) + ch q = 0 ∧ inner ℝ (Jh q (qPlus - q) + ch q) lam = 0

/-- Definitional equality for `IsHolonomicComplementarity`. -/
lemma isHolonomicComplementarity_def (q qPlus : EuclideanSpace ℝ (Fin nq))
    (lam : EuclideanSpace ℝ (Fin 3)) :
    IsHolonomicComplementarity Jh ch q qPlus lam =
      (Jh q (qPlus - q) + ch q = 0 ∧ inner ℝ (Jh q (qPlus - q) + ch q) lam = 0) := rfl

/-- Characterization of `IsHolonomicComplementarity`: equivalent to `J(q)(q⁺ - q) + c(q) = 0`. -/
@[simp, grind =] lemma isHolonomicComplementarity_iff {q qPlus : EuclideanSpace ℝ (Fin nq)}
    {lam : EuclideanSpace ℝ (Fin 3)} :
    IsHolonomicComplementarity Jh ch q qPlus lam ↔ Jh q (qPlus - q) + ch q = 0 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, inner_zero_left]⟩⟩

/-- Anitescu conic contact complementarity
`F_μ^* ∋ J(q)(q⁺ - q) + [φ(q), 0, 0]ᵀ ⟂ λ ∈ F_μ`. -/
def IsContactComplementarity (μ : ℝ) (hμ : 0 ≤ μ)
    (q qPlus : EuclideanSpace ℝ (Fin nq)) (lam : ContactVec) : Prop :=
  let s := Jc q (qPlus - q) + normalContactVec (phi q)
  s ∈ dualFrictionCone μ hμ ∧ lam ∈ frictionCone μ hμ ∧ inner ℝ s lam = 0

/-- Definitional equality for `IsContactComplementarity`. -/
lemma isContactComplementarity_def (μ : ℝ) (hμ : 0 ≤ μ)
    (q qPlus : EuclideanSpace ℝ (Fin nq)) (lam : ContactVec) :
    IsContactComplementarity Jc phi μ hμ q qPlus lam =
      (Jc q (qPlus - q) + normalContactVec (phi q) ∈ dualFrictionCone μ hμ ∧
        lam ∈ frictionCone μ hμ ∧
        inner ℝ (Jc q (qPlus - q) + normalContactVec (phi q)) lam = 0) := rfl

/-- Unfolding characterization for `IsContactComplementarity`. -/
@[simp, grind =] lemma isContactComplementarity_iff {μ : ℝ} (hμ : 0 ≤ μ)
    {q qPlus : EuclideanSpace ℝ (Fin nq)} {lam : ContactVec} :
    IsContactComplementarity Jc phi μ hμ q qPlus lam ↔
      Jc q (qPlus - q) + normalContactVec (phi q) ∈ dualFrictionCone μ hμ ∧
        lam ∈ frictionCone μ hμ ∧
        inner ℝ (Jc q (qPlus - q) + normalContactVec (phi q)) lam = 0 := .rfl

end CompPredicates

section QuasiStaticDef
variable {nq nu nh nc : ℕ} (μ : ℝ) (hμ : 0 ≤ μ)
  (M : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
  (gradE : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq))
  (tau : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq)) (δt : ℝ)
  (Jh : Fin nh → EuclideanSpace ℝ (Fin nq) →
    (EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
  (ch : Fin nh → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
  (Jc : Fin nc → EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec))
  (phi : Fin nc → EuclideanSpace ℝ (Fin nq) → ℝ)

/-- Implicit quasi-static deformable dynamics with `nh` holonomic constraints and `nc` contact
constraints. -/
def IsQuasiStaticDynamics (q qPlus : EuclideanSpace ℝ (Fin nq))
    (u : EuclideanSpace ℝ (Fin nu)) (lamh : Fin nh → EuclideanSpace ℝ (Fin 3))
    (lamc : Fin nc → ContactVec) : Prop :=
  ((1 / δt ^ 2) • M (qPlus - q) + gradE qPlus =
    tau u + (∑ i : Fin nh, (Jh i q).adjoint (lamh i)) +
      ∑ j : Fin nc, (Jc j q).adjoint (lamc j)) ∧
  (∀ i : Fin nh, IsHolonomicComplementarity (Jh i) (ch i) q qPlus (lamh i)) ∧
  (∀ j : Fin nc, IsContactComplementarity (Jc j) (phi j) μ hμ q qPlus (lamc j))

/-- Definitional equality for `IsQuasiStaticDynamics`. -/
lemma isQuasiStaticDynamics_def (q qPlus : EuclideanSpace ℝ (Fin nq))
    (u : EuclideanSpace ℝ (Fin nu)) (lamh : Fin nh → EuclideanSpace ℝ (Fin 3))
    (lamc : Fin nc → ContactVec) :
    IsQuasiStaticDynamics μ hμ M gradE tau δt Jh ch Jc phi q qPlus u lamh lamc =
      (((1 / δt ^ 2) • M (qPlus - q) + gradE qPlus =
        tau u + (∑ i : Fin nh, (Jh i q).adjoint (lamh i)) +
          ∑ j : Fin nc, (Jc j q).adjoint (lamc j)) ∧
      (∀ i : Fin nh, IsHolonomicComplementarity (Jh i) (ch i) q qPlus (lamh i)) ∧
      (∀ j : Fin nc, IsContactComplementarity (Jc j) (phi j) μ hμ q qPlus (lamc j))) := rfl

/-- Characterization of `IsQuasiStaticDynamics`. -/
@[simp, grind =] lemma isQuasiStaticDynamics_iff {q qPlus : EuclideanSpace ℝ (Fin nq)}
    {u : EuclideanSpace ℝ (Fin nu)} {lamh : Fin nh → EuclideanSpace ℝ (Fin 3)}
    {lamc : Fin nc → ContactVec} :
    IsQuasiStaticDynamics μ hμ M gradE tau δt Jh ch Jc phi q qPlus u lamh lamc ↔
      ((1 / δt ^ 2) • M (qPlus - q) + gradE qPlus =
        tau u + (∑ i : Fin nh, (Jh i q).adjoint (lamh i)) +
          ∑ j : Fin nc, (Jc j q).adjoint (lamc j)) ∧
      (∀ i : Fin nh, IsHolonomicComplementarity (Jh i) (ch i) q qPlus (lamh i)) ∧
      (∀ j : Fin nc, IsContactComplementarity (Jc j) (phi j) μ hμ q qPlus (lamc j)) := .rfl

end QuasiStaticDef

/-- Nonnegativity of the pairing on `dualFrictionCone μ hμ × frictionCone μ hμ` for all `μ ≥ 0`. -/
theorem inner_nonneg_of_mem_dualFrictionCone_of_mem_frictionCone {μ : ℝ} (hμ : 0 ≤ μ)
    {s lam : ContactVec} (hs : s ∈ dualFrictionCone μ hμ) (hlam : lam ∈ frictionCone μ hμ) :
    0 ≤ inner ℝ s lam := by
  have hs' : s ∈ ProperCone.innerDual (frictionCone μ hμ : Set ContactVec) := by
    rwa [innerDual_frictionCone μ hμ]
  rw [real_inner_comm]
  exact ProperCone.mem_innerDual.mp hs' hlam

/-- Cone-projection characterization of friction-cone complementarity:
`s ∈ F_μ^*`, `lam ∈ F_μ`, and `inner ℝ s lam = 0` iff `lam = (F_μ).proj (lam - s)`. -/
theorem cone_complementarity_iff_proj {μ : ℝ} (hμ : 0 ≤ μ) {s lam : ContactVec} :
    (s ∈ dualFrictionCone μ hμ ∧ lam ∈ frictionCone μ hμ ∧ inner ℝ s lam = 0) ↔
      lam = (frictionCone μ hμ).proj (lam - s) := by
  rw [ProperCone.eq_proj_iff, ProperCone.mem_polar_iff_neg_mem_innerDual,
    innerDual_frictionCone μ hμ, sub_sub_cancel_left, neg_neg, inner_neg_left, neg_eq_zero]
  tauto

/-- Variational inequality characterization of friction-cone complementarity:
`s ∈ F_μ^*`, `lam ∈ F_μ`, and `inner ℝ s lam = 0` iff `lam ∈ F_μ` and `0 ≤ ⟪s, v - lam⟫` for all
`v ∈ F_μ`. -/
theorem cone_complementarity_iff_variational {μ : ℝ} (hμ : 0 ≤ μ) {s lam : ContactVec} :
    (s ∈ dualFrictionCone μ hμ ∧ lam ∈ frictionCone μ hμ ∧ inner ℝ s lam = 0) ↔
      lam ∈ frictionCone μ hμ ∧ ∀ v ∈ frictionCone μ hμ, 0 ≤ inner ℝ s (v - lam) := by
  refine ⟨fun ⟨hs, hlam, h0⟩ ↦ ⟨hlam, fun v hv ↦ ?_⟩, fun ⟨hlam, hvar⟩ ↦ ?_⟩
  · rw [inner_sub_right, h0, sub_zero]
    exact inner_nonneg_of_mem_dualFrictionCone_of_mem_frictionCone hμ hs hv
  · have h1 : 0 ≤ inner ℝ s ((0 : ContactVec) - lam) := hvar 0 (frictionCone μ hμ).zero_mem
    have h2 : 0 ≤ inner ℝ s ((2 : ℝ) • lam - lam) :=
      hvar ((2 : ℝ) • lam) ((frictionCone μ hμ).smul_mem hlam zero_le_two)
    rw [zero_sub, inner_neg_right, neg_nonneg] at h1
    rw [two_smul, add_sub_cancel_right] at h2
    have h0 : inner ℝ s lam = 0 := le_antisymm h1 h2
    refine ⟨?_, hlam, h0⟩
    rw [← innerDual_frictionCone μ hμ, ProperCone.mem_innerDual]
    intro v hv
    have hsum := hvar (v + lam) ((frictionCone μ hμ).add_mem hv hlam)
    rwa [add_sub_cancel_right, real_inner_comm] at hsum

/-- Projection characterization of `IsContactComplementarity`. -/
theorem isContactComplementarity_iff_proj {nq : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {J : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : EuclideanSpace ℝ (Fin nq) → ℝ}
    {q qPlus : EuclideanSpace ℝ (Fin nq)} {lam : ContactVec} :
    IsContactComplementarity J phi μ hμ q qPlus lam ↔
      lam = (frictionCone μ hμ).proj (lam - (J q (qPlus - q) + normalContactVec (phi q))) := by
  rw [isContactComplementarity_iff, cone_complementarity_iff_proj hμ]

/-- Variational characterization of `IsContactComplementarity`. -/
theorem isContactComplementarity_iff_variational {nq : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {J : EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : EuclideanSpace ℝ (Fin nq) → ℝ}
    {q qPlus : EuclideanSpace ℝ (Fin nq)} {lam : ContactVec} :
    IsContactComplementarity J phi μ hμ q qPlus lam ↔
      lam ∈ frictionCone μ hμ ∧
        ∀ v ∈ frictionCone μ hμ,
          0 ≤ inner ℝ (J q (qPlus - q) + normalContactVec (phi q)) (v - lam) := by
  rw [isContactComplementarity_iff, cone_complementarity_iff_variational hμ]

end ComplementarityAndDynamics

/-! ### 4. Two-stage differentiable solver and second-stage conic QP -/

section TwoStageSolver

section FirstStage
variable {nq nu nh : ℕ}
  (M : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
  (gradE : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq))
  (tau : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq)) (δt : ℝ)
  (J : Fin nh → EuclideanSpace ℝ (Fin nq) →
    (EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
  (D : Fin nh → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  (c : Fin nh → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))

/-- First-stage residual `F(q*; q, u)` resolving elastic forces and holonomic constraints. -/
noncomputable def firstStageResidual (qStar q : EuclideanSpace ℝ (Fin nq))
    (u : EuclideanSpace ℝ (Fin nu)) : EuclideanSpace ℝ (Fin nq) :=
  (1 / δt ^ 2) • M (qStar - q) + gradE qStar - tau u +
    ∑ i : Fin nh, (J i q).adjoint (D i (J i q (qStar - q) + c i q))

/-- Definitional equality for `firstStageResidual`. -/
lemma firstStageResidual_def (qStar q : EuclideanSpace ℝ (Fin nq))
    (u : EuclideanSpace ℝ (Fin nu)) :
    firstStageResidual M gradE tau δt J D c qStar q u =
      (1 / δt ^ 2) • M (qStar - q) + gradE qStar - tau u +
        ∑ i : Fin nh, (J i q).adjoint (D i (J i q (qStar - q) + c i q)) := rfl

/-- Evaluation formula for `firstStageResidual`. -/
@[simp, grind =] lemma firstStageResidual_apply (qStar q : EuclideanSpace ℝ (Fin nq))
    (u : EuclideanSpace ℝ (Fin nu)) :
    firstStageResidual M gradE tau δt J D c qStar q u =
      (1 / δt ^ 2) • M (qStar - q) + gradE qStar - tau u +
        ∑ i : Fin nh, (J i q).adjoint (D i (J i q (qStar - q) + c i q)) := rfl

/-- Exact Jacobian `∂F/∂q* = (1 / δt²) M + H_E + ∑ i, J_i(q)ᵀ D_i J_i(q)` of the first-stage
residual with respect to `q*`. -/
noncomputable def firstStageJacobian
    (H_E : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (q : EuclideanSpace ℝ (Fin nq)) :
    EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq) :=
  (1 / δt ^ 2) • M + H_E + ∑ i : Fin nh, (J i q).adjoint.comp ((D i).comp (J i q))

/-- Definitional equality for `firstStageJacobian`. -/
lemma firstStageJacobian_def
    (H_E : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (q : EuclideanSpace ℝ (Fin nq)) :
    firstStageJacobian M δt J D H_E q =
      (1 / δt ^ 2) • M + H_E + ∑ i : Fin nh, (J i q).adjoint.comp ((D i).comp (J i q)) := rfl

/-- Evaluation formula for `firstStageJacobian`. -/
@[simp, grind =] lemma firstStageJacobian_apply
    (H_E : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (q v : EuclideanSpace ℝ (Fin nq)) :
    firstStageJacobian M δt J D H_E q v =
      (1 / δt ^ 2) • M v + H_E v + ∑ i : Fin nh, (J i q).adjoint (D i (J i q v)) := by
  simp only [firstStageJacobian_def, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply]

/-- Exact Fréchet derivative of `q* ↦ firstStageResidual ... q* q u`. -/
theorem hasFDerivAt_firstStageResidual
    (H_E : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (qStar q : EuclideanSpace ℝ (Fin nq)) (u : EuclideanSpace ℝ (Fin nu))
    (hE : HasFDerivAt gradE H_E qStar) :
    HasFDerivAt (fun x ↦ firstStageResidual M gradE tau δt J D c x q u)
      (firstStageJacobian M δt J D H_E q) qStar := by
  have hsub : HasFDerivAt (fun x ↦ x - q) (ContinuousLinearMap.id ℝ _) qStar :=
    ((hasFDerivAt_id (𝕜 := ℝ) qStar).fun_sub (hasFDerivAt_const q qStar)).congr_fderiv
      (sub_zero _)
  have h1 : HasFDerivAt (fun x ↦ (1 / δt ^ 2) • M (x - q)) ((1 / δt ^ 2) • M) qStar :=
    ((M.hasFDerivAt.comp qStar hsub).const_smul (1 / δt ^ 2)).congr_fderiv
      (by simp only [ContinuousLinearMap.comp_id])
  have hbase : HasFDerivAt (fun x ↦ (1 / δt ^ 2) • M (x - q) + gradE x - tau u)
      ((1 / δt ^ 2) • M + H_E) qStar :=
    ((h1.fun_add hE).fun_sub (hasFDerivAt_const (tau u) qStar)).congr_fderiv (sub_zero _)
  have hsum : HasFDerivAt
      (fun x ↦ ∑ i : Fin nh, (J i q).adjoint (D i (J i q (x - q) + c i q)))
      (∑ i : Fin nh, (J i q).adjoint.comp ((D i).comp (J i q))) qStar := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hin : HasFDerivAt (fun x ↦ J i q (x - q) + c i q) (J i q) qStar :=
      (((J i q).hasFDerivAt.comp qStar hsub).fun_add (hasFDerivAt_const (c i q) qStar)).congr_fderiv
        (by simp only [ContinuousLinearMap.comp_id, add_zero])
    exact ((J i q).adjoint.comp (D i)).hasFDerivAt.comp qStar hin
  exact hbase.fun_add hsum

end FirstStage

/-- Real-linear adjoint operator `A ↦ A.adjoint` packaged as a continuous linear map
`(E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E)`. -/
noncomputable def adjointRealCLM (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add ContinuousLinearMap.adjoint
  map_smul' r A := by simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, star_trivial]
  cont := ContinuousLinearMap.adjoint.continuous

/-- Definitional equality for `adjointRealCLM`. -/
lemma adjointRealCLM_def (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    (adjointRealCLM E F : (E →L[ℝ] F) → (F →L[ℝ] E)) = ContinuousLinearMap.adjoint := rfl

/-- Evaluation formula for `adjointRealCLM`. -/
@[simp, grind =] lemma adjointRealCLM_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) : adjointRealCLM E F A = A.adjoint := rfl

/-- Continuous linear map `δ ↦ (dJ δ).adjoint g` representing the adjoint directional derivative
of an operator-valued constraint Jacobian `J`. -/
noncomputable def adjointFlipCLM {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (dJ : E →L[ℝ] (E →L[ℝ] F)) (g : F) : E →L[ℝ] E :=
  ((adjointRealCLM E F).comp dJ).flip g

/-- Definitional equality for `adjointFlipCLM`. -/
lemma adjointFlipCLM_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (dJ : E →L[ℝ] (E →L[ℝ] F)) (g : F) :
    adjointFlipCLM dJ g = ((adjointRealCLM E F).comp dJ).flip g := rfl

/-- Evaluation formula for `adjointFlipCLM`: `adjointFlipCLM dJ g δ = (dJ δ).adjoint g`. -/
@[simp, grind =] lemma adjointFlipCLM_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (dJ : E →L[ℝ] (E →L[ℝ] F)) (g : F) (δ : E) :
    adjointFlipCLM dJ g δ = (dJ δ).adjoint g := by
  simp only [adjointFlipCLM_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, adjointRealCLM_apply]

/-- Exact Fréchet derivative of `(q, u) ↦ firstStageResidual ... qStar q u` with respect to the
inputs `(q, u)`. -/
theorem hasFDerivAt_firstStageResidual_params {nq nu nh : ℕ}
    (M : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (gradE : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq))
    (tau : EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (dtau : EuclideanSpace ℝ (Fin nu) →L[ℝ] EuclideanSpace ℝ (Fin nq)) (δt : ℝ)
    (J : Fin nh → EuclideanSpace ℝ (Fin nq) →
      (EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (dJ : Fin nh → EuclideanSpace ℝ (Fin nq) →L[ℝ]
      (EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (D : Fin nh → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (c : Fin nh → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
    (dc : Fin nh → EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (qStar q : EuclideanSpace ℝ (Fin nq)) (u : EuclideanSpace ℝ (Fin nu))
    (htau : HasFDerivAt tau dtau u) (hJ : ∀ i, HasFDerivAt (J i) (dJ i) q)
    (hc : ∀ i, HasFDerivAt (c i) (dc i) q) :
    let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin nq)) (EuclideanSpace ℝ (Fin nu))
    let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nq)) (EuclideanSpace ℝ (Fin nu))
    let dSumQ : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq) :=
      ∑ i : Fin nh,
        ((J i q).adjoint.comp ((D i).comp (-(J i q) + (dJ i).flip (qStar - q) + dc i)) +
          adjointFlipCLM (dJ i) (D i (J i q (qStar - q) + c i q)))
    HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin nq) × EuclideanSpace ℝ (Fin nu) ↦
        firstStageResidual M gradE tau δt J D c qStar θ.1 θ.2)
      ((-((1 / δt ^ 2) • M).comp fst) - dtau.comp snd + dSumQ.comp fst) (q, u) := by
  intro fst snd dSumQ
  have hdiff : HasFDerivAt (fun x ↦ qStar - x) (-ContinuousLinearMap.id ℝ _) q :=
    ((hasFDerivAt_const qStar q).fun_sub (hasFDerivAt_id (𝕜 := ℝ) q)).congr_fderiv (zero_sub _)
  have hm : HasFDerivAt (fun x ↦ (1 / δt ^ 2) • M (qStar - x)) (-((1 / δt ^ 2) • M)) q := by
    refine ((M.hasFDerivAt.comp q hdiff).const_smul (1 / δt ^ 2)).congr_fderiv ?_
    ext v; simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_neg, smul_neg]
  have hsumQ : HasFDerivAt
      (fun x ↦ ∑ i : Fin nh, (J i x).adjoint (D i (J i x (qStar - x) + c i x))) dSumQ q := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hJx : HasFDerivAt (fun x ↦ J i x (qStar - x))
        (-(J i q) + (dJ i).flip (qStar - q)) q := by
      refine ((hJ i).clm_apply hdiff).congr_fderiv ?_
      ext v; simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_neg, ContinuousLinearMap.flip_apply]
    have hg : HasFDerivAt (fun x ↦ D i (J i x (qStar - x) + c i x))
        ((D i).comp (-(J i q) + (dJ i).flip (qStar - q) + dc i)) q :=
      (D i).hasFDerivAt.comp q (hJx.fun_add (hc i))
    have hadj : HasFDerivAt (fun x ↦ (J i x).adjoint) ((adjointRealCLM _ _).comp (dJ i)) q :=
      ((adjointRealCLM _ _).hasFDerivAt.comp q (hJ i)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ adjointRealCLM_apply (J i x))
    exact hadj.clm_apply hg
  have hq : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin nq) × EuclideanSpace ℝ (Fin nu) ↦
      (1 / δt ^ 2) • M (qStar - θ.1) + gradE qStar - tau θ.2)
      ((-((1 / δt ^ 2) • M).comp fst) - dtau.comp snd) (q, u) := by
    have h1 := hm.comp (q, u) (ContinuousLinearMap.hasFDerivAt fst)
    have h2 := htau.comp (q, u) (ContinuousLinearMap.hasFDerivAt snd)
    exact ((h1.fun_add (hasFDerivAt_const (gradE qStar) (q, u))).fun_sub h2).congr_fderiv
      (by rw [add_zero]; ext v i <;> rfl)
  have h3 : HasFDerivAt
      (fun θ : EuclideanSpace ℝ (Fin nq) × EuclideanSpace ℝ (Fin nu) ↦
        ∑ i : Fin nh, (J i θ.1).adjoint (D i (J i θ.1 (qStar - θ.1) + c i θ.1)))
      (dSumQ.comp fst) (q, u) :=
    HasFDerivAt.comp (q, u)
      (g := fun x ↦ ∑ i : Fin nh, (J i x).adjoint (D i (J i x (qStar - x) + c i x)))
      hsumQ (ContinuousLinearMap.hasFDerivAt fst)
  exact hq.fun_add h3

section SecondStage
variable {nq nc : ℕ}

/-- Second-stage conic QP objective `(1 / 2) * ⟪q⁺ - q*, P (q⁺ - q*)⟫`. -/
noncomputable def secondStageObj (P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (qStar qPlus : EuclideanSpace ℝ (Fin nq)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (qPlus - qStar) (P (qPlus - qStar))

/-- Definitional equality for `secondStageObj`. -/
lemma secondStageObj_def (P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (qStar qPlus : EuclideanSpace ℝ (Fin nq)) :
    secondStageObj P qStar qPlus = (1 / 2 : ℝ) * inner ℝ (qPlus - qStar) (P (qPlus - qStar)) :=
  rfl

/-- Evaluation formula for `secondStageObj`. -/
@[simp, grind =] lemma secondStageObj_apply
    (P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (qStar qPlus : EuclideanSpace ℝ (Fin nq)) :
    secondStageObj P qStar qPlus = (1 / 2 : ℝ) * inner ℝ (qPlus - qStar) (P (qPlus - qStar)) :=
  rfl

section SecondStageFeasKKT
variable (μ : ℝ) (hμ : 0 ≤ μ)
  (J : Fin nc → EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec))
  (phi : Fin nc → EuclideanSpace ℝ (Fin nq) → ℝ)

/-- Feasibility for the second-stage conic QP: for every contact `i`,
`J_i(q*)(q' - q*) + [φ_i(q*), 0, 0]ᵀ ∈ F_μ^*`. -/
def secondStageFeasible (qStar q' : EuclideanSpace ℝ (Fin nq)) : Prop :=
  ∀ i : Fin nc, J i qStar (q' - qStar) + normalContactVec (phi i qStar) ∈ dualFrictionCone μ hμ

/-- Definitional equality for `secondStageFeasible`. -/
lemma secondStageFeasible_def (qStar q' : EuclideanSpace ℝ (Fin nq)) :
    secondStageFeasible μ hμ J phi qStar q' =
      (∀ i : Fin nc,
        J i qStar (q' - qStar) + normalContactVec (phi i qStar) ∈ dualFrictionCone μ hμ) := rfl

/-- Characterization of `secondStageFeasible`. -/
@[simp, grind =] lemma secondStageFeasible_iff {qStar q' : EuclideanSpace ℝ (Fin nq)} :
    secondStageFeasible μ hμ J phi qStar q' ↔
      ∀ i : Fin nc,
        J i qStar (q' - qStar) + normalContactVec (phi i qStar) ∈ dualFrictionCone μ hμ := .rfl

/-- Second-stage conic KKT optimality conditions at `(q⁺, λ)` parameterized by `q*`. -/
def IsSecondStageKKT (P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (qStar qPlus : EuclideanSpace ℝ (Fin nq)) (lam : Fin nc → ContactVec) : Prop :=
  IsSelfAdjoint P ∧
  (P (qPlus - qStar) = ∑ i : Fin nc, (J i qStar).adjoint (lam i)) ∧
  secondStageFeasible μ hμ J phi qStar qPlus ∧
  (∀ i : Fin nc, lam i ∈ frictionCone μ hμ) ∧
  (∀ i : Fin nc,
    inner ℝ (J i qStar (qPlus - qStar) + normalContactVec (phi i qStar)) (lam i) = 0)

/-- Definitional equality for `IsSecondStageKKT`. -/
lemma isSecondStageKKT_def (P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq))
    (qStar qPlus : EuclideanSpace ℝ (Fin nq)) (lam : Fin nc → ContactVec) :
    IsSecondStageKKT μ hμ J phi P qStar qPlus lam =
      (IsSelfAdjoint P ∧
      (P (qPlus - qStar) = ∑ i : Fin nc, (J i qStar).adjoint (lam i)) ∧
      secondStageFeasible μ hμ J phi qStar qPlus ∧
      (∀ i : Fin nc, lam i ∈ frictionCone μ hμ) ∧
      (∀ i : Fin nc,
        inner ℝ (J i qStar (qPlus - qStar) + normalContactVec (phi i qStar)) (lam i) = 0)) := rfl

/-- Characterization of `IsSecondStageKKT`. -/
@[simp, grind =] lemma isSecondStageKKT_iff
    {P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq)}
    {qStar qPlus : EuclideanSpace ℝ (Fin nq)} {lam : Fin nc → ContactVec} :
    IsSecondStageKKT μ hμ J phi P qStar qPlus lam ↔
      IsSelfAdjoint P ∧
      (P (qPlus - qStar) = ∑ i : Fin nc, (J i qStar).adjoint (lam i)) ∧
      secondStageFeasible μ hμ J phi qStar qPlus ∧
      (∀ i : Fin nc, lam i ∈ frictionCone μ hμ) ∧
      (∀ i : Fin nc,
        inner ℝ (J i qStar (qPlus - qStar) + normalContactVec (phi i qStar)) (lam i) = 0) := .rfl

end SecondStageFeasKKT

private lemma secondStageObj_sub_eq
    {P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq)}
    (hSA : IsSelfAdjoint P) (qStar qPlus q' : EuclideanSpace ℝ (Fin nq)) :
    secondStageObj P qStar q' - secondStageObj P qStar qPlus =
      inner ℝ (P (qPlus - qStar)) (q' - qPlus) +
        (1 / 2 : ℝ) * inner ℝ (q' - qPlus) (P (q' - qPlus)) := by
  have hcross : inner ℝ (qPlus - qStar) (P (q' - qPlus)) =
      inner ℝ (P (qPlus - qStar)) (q' - qPlus) := by
    rw [← ContinuousLinearMap.adjoint_inner_left P (q' - qPlus) (qPlus - qStar),
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hSA, real_inner_comm]
  have hsymm : inner ℝ (q' - qPlus) (P (qPlus - qStar)) =
      inner ℝ (P (qPlus - qStar)) (q' - qPlus) := real_inner_comm _ _
  have hsplit : q' - qStar = (qPlus - qStar) + (q' - qPlus) := by abel
  simp only [secondStageObj_apply]
  rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, hcross, hsymm]; ring

private lemma secondStage_kkt_lin_nonneg {μ : ℝ} (hμ : 0 ≤ μ)
    {P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq)}
    {J : Fin nc → EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : Fin nc → EuclideanSpace ℝ (Fin nq) → ℝ}
    {qStar qPlus q' : EuclideanSpace ℝ (Fin nq)} {lam : Fin nc → ContactVec}
    (hstat : P (qPlus - qStar) = ∑ i : Fin nc, (J i qStar).adjoint (lam i))
    (hlam : ∀ i : Fin nc, lam i ∈ frictionCone μ hμ)
    (hcomp : ∀ i : Fin nc,
      inner ℝ (J i qStar (qPlus - qStar) + normalContactVec (phi i qStar)) (lam i) = 0)
    (hq' : secondStageFeasible μ hμ J phi qStar q') :
    0 ≤ inner ℝ (P (qPlus - qStar)) (q' - qPlus) := by
  rw [hstat, sum_inner]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hdiff : J i qStar (q' - qPlus) =
      (J i qStar (q' - qStar) + normalContactVec (phi i qStar)) -
        (J i qStar (qPlus - qStar) + normalContactVec (phi i qStar)) := by
    rw [show q' - qPlus = (q' - qStar) - (qPlus - qStar) by abel, map_sub]; abel
  have hcomp' :
      inner ℝ (lam i) (J i qStar (qPlus - qStar) + normalContactVec (phi i qStar)) = 0 := by
    rw [real_inner_comm]; exact hcomp i
  rw [hdiff, inner_sub_right, hcomp', sub_zero, real_inner_comm]
  exact inner_nonneg_of_mem_dualFrictionCone_of_mem_frictionCone hμ (hq' i) (hlam i)

/-- Global optimality of any KKT point of the second-stage conic QP for every self-adjoint
positive semidefinite `P`. -/
theorem secondStage_globalMin_of_kkt {μ : ℝ} (hμ : 0 ≤ μ)
    {P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq)}
    (hPSD : ∀ x, 0 ≤ inner ℝ x (P x))
    {J : Fin nc → EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : Fin nc → EuclideanSpace ℝ (Fin nq) → ℝ}
    {qStar qPlus q' : EuclideanSpace ℝ (Fin nq)} {lam : Fin nc → ContactVec}
    (hkkt : IsSecondStageKKT μ hμ J phi P qStar qPlus lam)
    (hq' : secondStageFeasible μ hμ J phi qStar q') :
    secondStageObj P qStar qPlus ≤ secondStageObj P qStar q' := by
  rcases hkkt with ⟨hSA, hstat, _, hlam, hcomp⟩
  have hexp := secondStageObj_sub_eq hSA qStar qPlus q'
  have hlin := secondStage_kkt_lin_nonneg hμ hstat hlam hcomp hq'
  have hquad : 0 ≤ (1 / 2 : ℝ) * inner ℝ (q' - qPlus) (P (q' - qPlus)) :=
    mul_nonneg (by norm_num) (hPSD (q' - qPlus))
  linarith

/-- Uniqueness of the global minimizer among second-stage feasible points when `P` is self-adjoint
and strictly positive definite. -/
theorem secondStage_unique_globalMin_of_kkt {μ : ℝ} (hμ : 0 ≤ μ)
    {P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq)}
    (hPD : ∀ x ≠ 0, 0 < inner ℝ x (P x))
    {J : Fin nc → EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : Fin nc → EuclideanSpace ℝ (Fin nq) → ℝ}
    {qStar qPlus q' : EuclideanSpace ℝ (Fin nq)} {lam : Fin nc → ContactVec}
    (hkkt : IsSecondStageKKT μ hμ J phi P qStar qPlus lam)
    (hq' : secondStageFeasible μ hμ J phi qStar q')
    (hle : secondStageObj P qStar q' ≤ secondStageObj P qStar qPlus) :
    q' = qPlus := by
  rcases hkkt with ⟨hSA, hstat, _, hlam, hcomp⟩
  have hexp := secondStageObj_sub_eq hSA qStar qPlus q'
  have hlin := secondStage_kkt_lin_nonneg hμ hstat hlam hcomp hq'
  have hquad_nonpos : inner ℝ (q' - qPlus) (P (q' - qPlus)) ≤ 0 := by linarith
  by_contra hne; have hpos := hPD (q' - qPlus) (sub_ne_zero.mpr hne); linarith

/-- Variational inequality necessary condition for a minimizer of the second-stage conic QP, proved
via convex combinations `(1 - t) • qPlus + t • q'`. -/
theorem secondStage_variational_ineq_of_min {μ : ℝ} (hμ : 0 ≤ μ)
    {P : EuclideanSpace ℝ (Fin nq) →L[ℝ] EuclideanSpace ℝ (Fin nq)}
    (hSA : IsSelfAdjoint P)
    {J : Fin nc → EuclideanSpace ℝ (Fin nq) → (EuclideanSpace ℝ (Fin nq) →L[ℝ] ContactVec)}
    {phi : Fin nc → EuclideanSpace ℝ (Fin nq) → ℝ}
    {qStar qPlus q' : EuclideanSpace ℝ (Fin nq)}
    (hqPlus : secondStageFeasible μ hμ J phi qStar qPlus)
    (hmin : ∀ q'', secondStageFeasible μ hμ J phi qStar q'' →
      secondStageObj P qStar qPlus ≤ secondStageObj P qStar q'')
    (hq' : secondStageFeasible μ hμ J phi qStar q') :
    0 ≤ inner ℝ (P (qPlus - qStar)) (q' - qPlus) := by
  let a : ℝ := inner ℝ (P (qPlus - qStar)) (q' - qPlus)
  let b : ℝ := (1 / 2 : ℝ) * inner ℝ (q' - qPlus) (P (q' - qPlus))
  have hline : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + t * b := by
    intro t ht0 ht1
    let qt : EuclideanSpace ℝ (Fin nq) := (1 - t) • qPlus + t • q'
    have hqt_feas : secondStageFeasible μ hμ J phi qStar qt := by
      intro i
      have hsplit : qt - qStar = (1 - t) • (qPlus - qStar) + t • (q' - qStar) := by
        simp only [qt]; rw [smul_sub, smul_sub]; module
      have hcon : J i qStar (qt - qStar) + normalContactVec (phi i qStar) =
          (1 - t) • (J i qStar (qPlus - qStar) + normalContactVec (phi i qStar)) +
            t • (J i qStar (q' - qStar) + normalContactVec (phi i qStar)) := by
        have hsum1 : (1 - t) • normalContactVec (phi i qStar) + t • normalContactVec (phi i qStar) =
            normalContactVec (phi i qStar) := by rw [← add_smul, sub_add_cancel, one_smul]
        rw [hsplit, map_add, map_smul, map_smul, smul_add, smul_add]
        conv_lhs => rw [← hsum1]
        abel
      rw [hcon]
      exact (dualFrictionCone μ hμ).add_mem
        ((dualFrictionCone μ hμ).smul_mem (hqPlus i) (sub_nonneg.mpr ht1))
        ((dualFrictionCone μ hμ).smul_mem (hq' i) ht0.le)
    have hgap := sub_nonneg.mpr (hmin qt hqt_feas)
    rw [secondStageObj_sub_eq hSA qStar qPlus qt] at hgap
    have hdiff : qt - qPlus = t • (q' - qPlus) := by
      simp only [qt]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [hdiff, inner_smul_right, inner_smul_left, map_smul, inner_smul_right,
      RCLike.conj_to_real] at hgap
    have hrew : t * a + (1 / 2 : ℝ) * (t * (t * inner ℝ (q' - qPlus) (P (q' - qPlus)))) =
        t * (a + t * b) := by dsimp [a, b]; ring
    rw [hrew] at hgap
    exact (mul_nonneg_iff_of_pos_left ht0).mp hgap
  by_contra ha; push Not at ha
  let t : ℝ := min (1 : ℝ) ((-a / 2) / (|b| + 1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hle : t * |b| ≤ (-a) / 2 := by
    calc t * |b| ≤ ((-a / 2) / (|b| + 1)) * |b| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg b)
      _ = (-a / 2) * (|b| / (|b| + 1)) := by ring
      _ ≤ (-a / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by linarith)
      _ = (-a) / 2 := by ring
  have htb : t * b ≤ (-a) / 2 := by
    have h1 : t * b ≤ |t * b| := le_abs_self (t * b)
    rw [abs_mul, abs_of_nonneg ht0.le] at h1; linarith
  have hpos := hline t ht0 ht1; linarith

end SecondStage

end TwoStageSolver

end Papers.arxiv_2606_14188
