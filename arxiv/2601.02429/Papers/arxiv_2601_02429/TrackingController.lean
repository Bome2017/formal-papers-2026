module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parham Oveissi, Gohar T. Khokhar, Kyle
   Hanquist, Ankit Goel, "Thrust Regulation in a Solid Fuel Ramjet using Dynamic Mode Adaptive
   Control", arXiv:2601.02429, https://arxiv.org/abs/2601.02429. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# DMAC Tracking Controller, LQI Servo Augmentation, and Heat-Flux Modulation

Formalization of Section 3.2 (normalized DMAC state vector, discrete integrator, LQI servo
augmentation, DARE controller synthesis, steady-state step-tracking convergence) and Section 4
(heat-flux modulation law and piecewise/double-step thrust reference tracking) of Oveissi, Khokhar,
Hanquist, and Goel (`arXiv:2601.02429v1`). All theorems are proved under standard Lean axioms.

## Main declarations

- Normalized DMAC state vector: `normalizeSfrjState`, `normalizeSfrjState_self`,
  `unnormalizeSfrjState`, `unnormalizeSfrjState_normalizeSfrjState`,
  `normalizeSfrjState_unnormalizeSfrjState`, `normalizeSfrjState_eq_iff`.
- Output tracking error & integrator: `trackingError`, `integratorStep`, `integratorTraj`,
  `integratorTraj_eq_stateRollout`, `integratorTraj_eq_add_sum`,
  `trackingError_eq_zero_of_integrator_fixed`, `tendsto_trackingError_zero_of_integrator_tendsto`.
- DMAC feedback & LQI augmentation: `dmacControlLaw`, `lqiAugStateMat`, `lqiAugInputMat`,
  `lqiAugGainMat`, `dmacControlLaw_eq_neg_lqiAugGainMat`, `lqiAug_closedLoop_step`.
- DARE synthesis, step/eventually-constant tracking & optimality: `lqiStateGain`,
  `lqiIntegralGain`, `lqiAugGainMat_lqiStateGain_lqiIntegralGain`,
  `existsUnique_lqi_stabilizingDARE`, `existsUnique_lqi_stabilizingDARE_one`,
  `existsUnique_lqi_stabilizingDARE_of_posDef`, `posDef_lqi_stabilizingDARE_of_posDef`,
  `isUnit_one_sub_of_isSchurStable`, `lqi_step_tracking_zero_steady_state`,
  `lqi_eventually_const_tracking_zero_steady_state`,
  `lqi_dare_step_tracking_zero_steady_state`,
  `lqi_dare_eventually_const_tracking_zero_steady_state`, `lqi_dare_zeroRef_isOptimal`.
- Heat-flux modulation & benchmark: `heatFluxModulation`, `heatFluxModulation_zero`,
  `unmodulateHeatFlux`, `unmodulateHeatFlux_heatFluxModulation`,
  `heatFluxModulation_unmodulateHeatFlux`, `sfrjBenchmarkPlant_lqi_isControllable`,
  `sfrjBenchmarkPlant_deadbeat_step_tracking`.

## Source correspondence

In `2025_10_28_final_submission.tex`:
- Section 3.2, Fig. `\ref{fig:DMAC_architecture}`, Eqs. (9)–(10)
  (lines 401–413): `normalizeSfrjState`, `normalizeSfrjState_self`, `unnormalizeSfrjState`.
- Section 3.2, Eq. (11) (lines 418–425): `trackingError`, `integratorStep`, `integratorTraj`,
  `integratorTraj_eq_stateRollout`, `integratorTraj_eq_add_sum`,
  `trackingError_eq_zero_of_integrator_fixed`, `tendsto_trackingError_zero_of_integrator_tendsto`.
- Section 3.2, Eq. (8) and LQI synthesis (lines 397–444, 629): `dmacControlLaw`,
  `lqiAugStateMat`, `lqiAugInputMat`, `lqiAugGainMat`, `dmacControlLaw_eq_neg_lqiAugGainMat`,
  `lqiAug_closedLoop_step`, `lqiStateGain`, `lqiIntegralGain`,
  `lqiAugGainMat_lqiStateGain_lqiIntegralGain`, `existsUnique_lqi_stabilizingDARE`,
  `existsUnique_lqi_stabilizingDARE_one`, `existsUnique_lqi_stabilizingDARE_of_posDef`,
  `posDef_lqi_stabilizingDARE_of_posDef`, `isUnit_one_sub_of_isSchurStable`,
  `lqi_step_tracking_zero_steady_state`, `lqi_eventually_const_tracking_zero_steady_state`,
  `lqi_dare_step_tracking_zero_steady_state`,
  `lqi_dare_eventually_const_tracking_zero_steady_state`, `lqi_dare_zeroRef_isOptimal`.
- Section 4, Eq. (14) (lines 599–610): `heatFluxModulation`, `heatFluxModulation_zero`,
  `unmodulateHeatFlux`, inverse recovery, and concrete SFRJ-dimensioned witnesses.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_02429

open Filter
open scoped Topology Matrix

/-! ### Normalized DMAC state vector -/

section NormalizedState

/-- Normalized two-component state vector `[Vout / Vref, Pout / Pref]`. -/
noncomputable def normalizeSfrjState (Vref Pref Vout Pout : ℝ) : Fin 2 → ℝ :=
  ![Vout / Vref, Pout / Pref]

theorem normalizeSfrjState_def (Vref Pref Vout Pout : ℝ) :
    normalizeSfrjState Vref Pref Vout Pout = ![Vout / Vref, Pout / Pref] := rfl

@[simp, grind =]
lemma normalizeSfrjState_apply (Vref Pref Vout Pout : ℝ) (i : Fin 2) :
    normalizeSfrjState Vref Pref Vout Pout i = ![Vout / Vref, Pout / Pref] i := rfl

/-- Evaluating `normalizeSfrjState` at `(Vref, Pref)` yields `![1, 1]` when nonzero. -/
theorem normalizeSfrjState_self {Vref Pref : ℝ} (hV : Vref ≠ 0) (hP : Pref ≠ 0) :
    normalizeSfrjState Vref Pref Vref Pref = ![1, 1] := by
  ext i; fin_cases i <;> simp [div_self hV, div_self hP]

/-- Inverse scaling recovering physical velocity and pressure `(Vref * ξ 0, Pref * ξ 1)`. -/
def unnormalizeSfrjState (Vref Pref : ℝ) (ξ : Fin 2 → ℝ) : ℝ × ℝ := (Vref * ξ 0, Pref * ξ 1)

theorem unnormalizeSfrjState_def (Vref Pref : ℝ) (ξ : Fin 2 → ℝ) :
    unnormalizeSfrjState Vref Pref ξ = (Vref * ξ 0, Pref * ξ 1) := rfl

@[simp, grind =]
lemma unnormalizeSfrjState_apply (Vref Pref : ℝ) (ξ : Fin 2 → ℝ) :
    unnormalizeSfrjState Vref Pref ξ = (Vref * ξ 0, Pref * ξ 1) := rfl

/-- Left-inverse recovery of `(Vout, Pout)` from `normalizeSfrjState`. -/
theorem unnormalizeSfrjState_normalizeSfrjState {Vref Pref : ℝ} (hV : Vref ≠ 0) (hP : Pref ≠ 0)
    (Vout Pout : ℝ) :
    unnormalizeSfrjState Vref Pref (normalizeSfrjState Vref Pref Vout Pout) = (Vout, Pout) := by
  simp [unnormalizeSfrjState_apply, normalizeSfrjState_apply, mul_div_cancel₀ _ hV,
    mul_div_cancel₀ _ hP]

/-- Right-inverse recovery of normalized state `ξ` after unnormalizing and renormalizing. -/
theorem normalizeSfrjState_unnormalizeSfrjState {Vref Pref : ℝ} (hV : Vref ≠ 0) (hP : Pref ≠ 0)
    (ξ : Fin 2 → ℝ) :
    normalizeSfrjState Vref Pref
      (unnormalizeSfrjState Vref Pref ξ).1 (unnormalizeSfrjState Vref Pref ξ).2 = ξ := by
  ext i
  fin_cases i <;> simp [normalizeSfrjState_apply, unnormalizeSfrjState_apply, mul_div_cancel_left₀,
    hV, hP]

/-- Equivalence `normalizeSfrjState Vref Pref Vout Pout = ξ` iff
`(Vout, Pout) = unnormalizeSfrjState Vref Pref ξ`. -/
theorem normalizeSfrjState_eq_iff {Vref Pref : ℝ} (hV : Vref ≠ 0) (hP : Pref ≠ 0)
    (Vout Pout : ℝ) (ξ : Fin 2 → ℝ) :
    normalizeSfrjState Vref Pref Vout Pout = ξ ↔
      (Vout, Pout) = unnormalizeSfrjState Vref Pref ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, unnormalizeSfrjState_normalizeSfrjState hV hP]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    dsimp only at h1 h2; rw [h1, h2]
    exact normalizeSfrjState_unnormalizeSfrjState hV hP ξ

end NormalizedState

/-! ### Output tracking error and discrete-time integrator -/

section DiscreteIntegrator

open PaperLib

variable {ιy : Type*}

/-- Output tracking error `z = r - y` between reference `r` and measured output `y`. -/
def trackingError (r y : ιy → ℝ) : ιy → ℝ := r - y

theorem trackingError_def (r y : ιy → ℝ) : trackingError r y = r - y := rfl

@[simp, grind =]
lemma trackingError_apply (r y : ιy → ℝ) (i : ιy) : trackingError r y i = r i - y i := rfl

theorem trackingError_self (r : ιy → ℝ) : trackingError r r = 0 := sub_self r

theorem trackingError_eq_zero_iff (r y : ιy → ℝ) : trackingError r y = 0 ↔ r = y := sub_eq_zero

/-- Single discrete-time integrator update `q_next = q + (r - y)`. -/
def integratorStep (q r y : ιy → ℝ) : ιy → ℝ := q + trackingError r y

theorem integratorStep_def (q r y : ιy → ℝ) : integratorStep q r y = q + trackingError r y := rfl

@[simp, grind =]
lemma integratorStep_apply (q r y : ιy → ℝ) (i : ιy) :
    integratorStep q r y i = q i + (r i - y i) := rfl

theorem integratorStep_sub_self (q r y : ιy → ℝ) :
    integratorStep q r y - q = r - y := add_sub_cancel_left q (r - y)

/-- Discrete-time integrator state trajectory `q_{k+1} = q_k + (r_k - y_k)` from `q₀`. -/
def integratorTraj (q₀ : ιy → ℝ) (r y : ℕ → ιy → ℝ) : ℕ → ιy → ℝ
  | 0 => q₀
  | k + 1 => integratorStep (integratorTraj q₀ r y k) (r k) (y k)

theorem integratorTraj_def (q₀ : ιy → ℝ) (r y : ℕ → ιy → ℝ) :
    integratorTraj q₀ r y = Nat.rec q₀ (fun k qk ↦ integratorStep qk (r k) (y k)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [integratorTraj, ih]

@[simp, grind =]
lemma integratorTraj_zero (q₀ : ιy → ℝ) (r y : ℕ → ιy → ℝ) : integratorTraj q₀ r y 0 = q₀ := rfl

@[simp, grind =]
lemma integratorTraj_succ (q₀ : ιy → ℝ) (r y : ℕ → ιy → ℝ) (k : ℕ) :
    integratorTraj q₀ r y (k + 1) = integratorStep (integratorTraj q₀ r y k) (r k) (y k) := rfl

/-- Representation of `integratorTraj` as a `Dynamics.stateRollout`. -/
theorem integratorTraj_eq_stateRollout (q₀ : ιy → ℝ) (r y : ℕ → ιy → ℝ) :
    integratorTraj q₀ r y =
      Dynamics.stateRollout (fun _ q ry ↦ integratorStep q ry.1 ry.2) q₀ (fun k ↦ (r k, y k)) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => rw [integratorTraj_succ, Dynamics.stateRollout_succ, ih]

/-- Uniqueness of any sequence satisfying the one-step `integratorStep` recurrence. -/
theorem integratorTraj_eq_of_step {q : ℕ → ιy → ℝ} {r y : ℕ → ιy → ℝ}
    (h : ∀ k, q (k + 1) = integratorStep (q k) (r k) (y k)) : q = integratorTraj (q 0) r y := by
  funext k; induction k with | zero => rfl | succ k ih => rw [h k, ih, integratorTraj_succ]

/-- Cumulative-sum formula `integratorTraj q₀ r y k = q₀ + ∑ i ∈ Finset.range k, (r i - y i)`. -/
theorem integratorTraj_eq_add_sum (q₀ : ιy → ℝ) (r y : ℕ → ιy → ℝ) (k : ℕ) :
    integratorTraj q₀ r y k = q₀ + ∑ i ∈ Finset.range k, (r i - y i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [integratorTraj_succ, ih, integratorStep_def, trackingError_def, Finset.sum_range_succ,
      add_assoc]

/-- If the discrete integrator state is fixed (`integratorStep q r y = q`), then `r = y`. -/
theorem trackingError_eq_zero_of_integrator_fixed {q r y : ιy → ℝ}
    (h : integratorStep q r y = q) : r = y := by
  rw [integratorStep_def, trackingError_def, add_eq_left, sub_eq_zero] at h; exact h

/-- `integratorStep q r y = q` if and only if `r = y`. -/
theorem trackingError_eq_zero_iff_integrator_fixed (q r y : ιy → ℝ) :
    integratorStep q r y = q ↔ r = y :=
  ⟨trackingError_eq_zero_of_integrator_fixed, fun h ↦ by simp [integratorStep, trackingError, h]⟩

/-- If `integratorTraj q₀ r y` converges to `q_inf`, then `r k - y k` converges to `0`. -/
theorem tendsto_trackingError_zero_of_integrator_tendsto {q₀ : ιy → ℝ} {r y : ℕ → ιy → ℝ}
    {q_inf : ιy → ℝ} (hq : Tendsto (integratorTraj q₀ r y) atTop (𝓝 q_inf)) :
    Tendsto (fun k ↦ r k - y k) atTop (𝓝 0) := by
  have hq_succ := hq.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun k ↦ integratorTraj q₀ r y (k + 1) - integratorTraj q₀ r y k)
      atTop (𝓝 (q_inf - q_inf)) := hq_succ.sub hq
  rw [sub_self] at hdiff
  exact hdiff.congr fun k ↦ by rw [integratorTraj_succ, integratorStep_sub_self]

end DiscreteIntegrator

/-! ### Full-state feedback with integral action and LQI servo augmentation -/

section ServoAugmentation

variable {ιξ ιu ιy : Type*}

/-- Full-state feedback control law with integral action: `u = Kξ *ᵥ ξ + Kq *ᵥ q + v`. -/
def dmacControlLaw [Fintype ιξ] [Fintype ιy] (Kξ : Matrix ιu ιξ ℝ) (Kq : Matrix ιu ιy ℝ)
    (ξ : ιξ → ℝ) (q : ιy → ℝ) (v : ιu → ℝ) : ιu → ℝ := Kξ *ᵥ ξ + Kq *ᵥ q + v

theorem dmacControlLaw_def [Fintype ιξ] [Fintype ιy] (Kξ : Matrix ιu ιξ ℝ) (Kq : Matrix ιu ιy ℝ)
    (ξ : ιξ → ℝ) (q : ιy → ℝ) (v : ιu → ℝ) :
    dmacControlLaw Kξ Kq ξ q v = Kξ *ᵥ ξ + Kq *ᵥ q + v := rfl

@[simp, grind =]
lemma dmacControlLaw_apply [Fintype ιξ] [Fintype ιy] (Kξ : Matrix ιu ιξ ℝ) (Kq : Matrix ιu ιy ℝ)
    (ξ : ιξ → ℝ) (q : ιy → ℝ) (v : ιu → ℝ) (i : ιu) :
    dmacControlLaw Kξ Kq ξ q v i = (Kξ *ᵥ ξ + Kq *ᵥ q + v) i := rfl

/-- LQI servo-augmented state transition matrix `fromBlocks A 0 (-C) 1` on `ιξ ⊕ ιy`. -/
def lqiAugStateMat [DecidableEq ιy] (A : Matrix ιξ ιξ ℝ) (C : Matrix ιy ιξ ℝ) :
    Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ := Matrix.fromBlocks A 0 (-C) 1

theorem lqiAugStateMat_def [DecidableEq ιy] (A : Matrix ιξ ιξ ℝ)
    (C : Matrix ιy ιξ ℝ) : lqiAugStateMat A C = Matrix.fromBlocks A 0 (-C) 1 := rfl

/-- LQI servo-augmented input matrix `fromRows B 0` on `(ιξ ⊕ ιy) × ιu`. -/
def lqiAugInputMat (B : Matrix ιξ ιu ℝ) : Matrix (ιξ ⊕ ιy) ιu ℝ := Matrix.fromRows B 0

theorem lqiAugInputMat_def (B : Matrix ιξ ιu ℝ) :
    (lqiAugInputMat B : Matrix (ιξ ⊕ ιy) ιu ℝ) = Matrix.fromRows B 0 := rfl

/-- LQI augmented state-feedback gain `fromCols (-Kξ) (-Kq)`. -/
def lqiAugGainMat (Kξ : Matrix ιu ιξ ℝ) (Kq : Matrix ιu ιy ℝ) : Matrix ιu (ιξ ⊕ ιy) ℝ :=
  Matrix.fromCols (-Kξ) (-Kq)

theorem lqiAugGainMat_def (Kξ : Matrix ιu ιξ ℝ) (Kq : Matrix ιu ιy ℝ) :
    lqiAugGainMat Kξ Kq = Matrix.fromCols (-Kξ) (-Kq) := rfl

/-- Equivalence `dmacControlLaw Kξ Kq ξ q v = -(lqiAugGainMat Kξ Kq *ᵥ Sum.elim ξ q) + v`. -/
theorem dmacControlLaw_eq_neg_lqiAugGainMat [Fintype ιξ] [Fintype ιy]
    (Kξ : Matrix ιu ιξ ℝ) (Kq : Matrix ιu ιy ℝ) (ξ : ιξ → ℝ) (q : ιy → ℝ) (v : ιu → ℝ) :
    dmacControlLaw Kξ Kq ξ q v = -(lqiAugGainMat Kξ Kq *ᵥ Sum.elim ξ q) + v := by
  rw [dmacControlLaw_def, lqiAugGainMat_def, Matrix.fromCols_mulVec_sumElim, Matrix.neg_mulVec,
    Matrix.neg_mulVec, neg_add, neg_neg, neg_neg]

/-- Block expansion of `lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq`. -/
theorem lqiAugStateMat_sub_mul_lqiAugGainMat [Fintype ιu] [DecidableEq ιy]
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (C : Matrix ιy ιξ ℝ)
    (Kξ : Matrix ιu ιξ ℝ) (Kq : Matrix ιu ιy ℝ) :
    lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq =
      Matrix.fromBlocks (A + B * Kξ) (B * Kq) (-C) 1 := by
  rw [lqiAugStateMat_def, lqiAugInputMat_def, lqiAugGainMat_def, Matrix.fromRows_mul_fromCols,
    Matrix.mul_neg, Matrix.mul_neg, Matrix.zero_mul, Matrix.zero_mul]
  ext (i | j) (k | l) <;> simp [sub_eq_add_neg]

/-- One-step augmented closed-loop evolution under `dmacControlLaw`. -/
theorem lqiAug_closedLoop_step [Fintype ιξ] [Fintype ιu] [Fintype ιy] [DecidableEq ιy]
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (C : Matrix ιy ιξ ℝ)
    (Kξ : Matrix ιu ιξ ℝ) (Kq : Matrix ιu ιy ℝ)
    (ξ : ιξ → ℝ) (q : ιy → ℝ) (r : ιy → ℝ) (v : ιu → ℝ) :
    let u := dmacControlLaw Kξ Kq ξ q v
    let ξ_next := A *ᵥ ξ + B *ᵥ u
    let y := C *ᵥ ξ
    let q_next := integratorStep q r y
    Sum.elim ξ_next q_next =
      (lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq) *ᵥ Sum.elim ξ q +
        Sum.elim (B *ᵥ v) r := by
  intro u ξ_next y q_next
  rw [lqiAugStateMat_sub_mul_lqiAugGainMat, Matrix.fromBlocks_mulVec]
  ext (i | j)
  · simp [ξ_next, u, dmacControlLaw_def, Matrix.mulVec_add, Matrix.add_mulVec,
      Matrix.mulVec_mulVec, add_left_comm, add_comm]
  · simp [q_next, y, integratorStep_def, trackingError_def, Matrix.neg_mulVec, Matrix.one_mulVec,
      sub_eq_add_neg, add_left_comm, add_comm]

end ServoAugmentation

/-! ### LQI DARE synthesis and zero steady-state step-tracking convergence -/

section LQISynthesisAndTracking

/-- State-feedback gain block `Kξ` extracted from `-Matrix.lqrGain` on the LQI augmented pair. -/
noncomputable def lqiStateGain {ιξ ιu ιy : Type*} [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιu] [DecidableEq ιy]
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (C : Matrix ιy ιξ ℝ)
    (R₂ : Matrix ιu ιu ℝ) (P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ) : Matrix ιu ιξ ℝ :=
  Matrix.toCols₁ (-Matrix.lqrGain (lqiAugStateMat A C) (lqiAugInputMat B) R₂ P)

theorem lqiStateGain_def {ιξ ιu ιy : Type*} [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιu] [DecidableEq ιy]
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (C : Matrix ιy ιξ ℝ)
    (R₂ : Matrix ιu ιu ℝ) (P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ) :
    lqiStateGain A B C R₂ P =
      Matrix.toCols₁ (-Matrix.lqrGain (lqiAugStateMat A C) (lqiAugInputMat B) R₂ P) := rfl

/-- Integrator gain block `Kq` extracted from `-Matrix.lqrGain` on the LQI augmented pair. -/
noncomputable def lqiIntegralGain {ιξ ιu ιy : Type*} [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιu] [DecidableEq ιy]
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (C : Matrix ιy ιξ ℝ)
    (R₂ : Matrix ιu ιu ℝ) (P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ) : Matrix ιu ιy ℝ :=
  Matrix.toCols₂ (-Matrix.lqrGain (lqiAugStateMat A C) (lqiAugInputMat B) R₂ P)

theorem lqiIntegralGain_def {ιξ ιu ιy : Type*} [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιu] [DecidableEq ιy]
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (C : Matrix ιy ιξ ℝ)
    (R₂ : Matrix ιu ιu ℝ) (P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ) :
    lqiIntegralGain A B C R₂ P =
      Matrix.toCols₂ (-Matrix.lqrGain (lqiAugStateMat A C) (lqiAugInputMat B) R₂ P) := rfl

/-- Reassembling `lqiStateGain` and `lqiIntegralGain` recovers `Matrix.lqrGain`. -/
theorem lqiAugGainMat_lqiStateGain_lqiIntegralGain {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιu] [DecidableEq ιy]
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (C : Matrix ιy ιξ ℝ)
    (R₂ : Matrix ιu ιu ℝ) (P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ) :
    lqiAugGainMat (lqiStateGain A B C R₂ P) (lqiIntegralGain A B C R₂ P) =
      Matrix.lqrGain (lqiAugStateMat A C) (lqiAugInputMat B) R₂ P := by
  rw [lqiAugGainMat_def, lqiStateGain_def, lqiIntegralGain_def, ← Matrix.fromCols_neg,
    Matrix.fromCols_toCols, neg_neg]

/-- A stabilizing DARE solution yields a Schur-stable LQI closed-loop augmented matrix. -/
theorem isSchurStable_lqiAug_closedLoop_of_isStabilizingDARE {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {Q : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ} {R₂ : Matrix ιu ιu ℝ}
    {P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ}
    (hP : Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) Q R₂ P) :
    (lqiAugStateMat A C -
      lqiAugInputMat B *
        lqiAugGainMat (lqiStateGain A B C R₂ P) (lqiIntegralGain A B C R₂ P)).IsSchurStable := by
  rw [lqiAugGainMat_lqiStateGain_lqiIntegralGain]
  exact hP.2.2

/-- Every square matrix `M` is observable with respect to the identity output matrix `1`. -/
theorem isObservable_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    Matrix.IsObservable M (1 : Matrix n n ℝ) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx; simpa using hx 0

/-- Existence and uniqueness of the stabilizing DARE solution for the LQI servo-augmented system
with state weight `C_wᵀ * C_w` and control weight `R₂`. -/
theorem existsUnique_lqi_stabilizingDARE {ιξ ιu ιy ιw : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy] [Fintype ιw]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {C_w : Matrix ιw (ιξ ⊕ ιy) ℝ} {R₂ : Matrix ιu ιu ℝ}
    (hctrl : Matrix.IsControllable (lqiAugStateMat A C) (lqiAugInputMat B))
    (hobs : Matrix.IsObservable (lqiAugStateMat A C) C_w) (hR₂ : R₂.PosDef) :
    ∃! P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ,
      Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) (C_wᵀ * C_w) R₂ P :=
  Matrix.existsUnique_isStabilizingDARE hR₂ hctrl.isStabilizable hobs.isDetectable

/-- Under controllability, observability of `(lqiAugStateMat A C, C_w)`, and `R₂.PosDef`, any
stabilizing DARE solution `P` is strictly positive definite. -/
theorem posDef_lqi_stabilizingDARE {ιξ ιu ιy ιw : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy] [Fintype ιw]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {C_w : Matrix ιw (ιξ ⊕ ιy) ℝ} {R₂ : Matrix ιu ιu ℝ}
    {P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ}
    (hctrl : Matrix.IsControllable (lqiAugStateMat A C) (lqiAugInputMat B))
    (hobs : Matrix.IsObservable (lqiAugStateMat A C) C_w) (hR₂ : R₂.PosDef)
    (hP : Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) (C_wᵀ * C_w) R₂ P) :
    P.PosDef := by
  have heq : P = Matrix.loewnerLim
      (Matrix.riccatiIter (lqiAugStateMat A C) (lqiAugInputMat B) (C_wᵀ * C_w) R₂ 0) :=
    Matrix.eq_of_isStabilizingDARE
      (by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self C_w)
      hR₂ hP
      (Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR₂ hctrl.isStabilizable hobs.isDetectable)
  rw [heq]
  exact Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hR₂ hctrl.isStabilizable hobs

/-- Existence and uniqueness of the LQI stabilizing DARE solution with identity state weight `1`. -/
theorem existsUnique_lqi_stabilizingDARE_one {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ} {R₂ : Matrix ιu ιu ℝ}
    (hctrl : Matrix.IsControllable (lqiAugStateMat A C) (lqiAugInputMat B)) (hR₂ : R₂.PosDef) :
    ∃! P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ,
      Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) 1 R₂ P := by
  simpa using existsUnique_lqi_stabilizingDARE hctrl (isObservable_one _) hR₂

private lemma exists_factor_posDef_isObservable {ιξ ιy : Type*}
    [Fintype ιξ] [Fintype ιy] [DecidableEq ιξ] [DecidableEq ιy]
    (A : Matrix ιξ ιξ ℝ) (C : Matrix ιy ιξ ℝ)
    {R₁ : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ} (hR₁ : R₁.PosDef) :
    ∃ C_w : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ,
      C_wᵀ * C_w = R₁ ∧ Matrix.IsObservable (lqiAugStateMat A C) C_w := by
  let U : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ := hR₁.1.eigenvectorUnitary
  let d : ιξ ⊕ ιy → ℝ := fun i ↦ √(hR₁.1.eigenvalues i)
  let C_w : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ := Matrix.diagonal d * Uᵀ
  have hU_star : (star U : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_mul : U * Uᵀ = 1 := by
    rw [← hU_star]; exact Unitary.coe_mul_star_self hR₁.1.eigenvectorUnitary
  have hCw_sq : C_wᵀ * C_w = R₁ := by
    have hdiag : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal hR₁.1.eigenvalues := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [d, Real.mul_self_sqrt (hR₁.posSemidef.eigenvalues_nonneg i)]
      · simp [hij]
    calc C_wᵀ * C_w
        = (U * Matrix.diagonal d) * (Matrix.diagonal d * Uᵀ) := by
          simp [C_w, Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U * Matrix.diagonal hR₁.1.eigenvalues * Uᵀ := by rw [hdiag]
      _ = R₁ := by
          have hspec := hR₁.1.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          simpa [U, hU_star, RCLike.ofReal_real_eq_id, Function.comp_id] using hspec.symm
  have hobs : Matrix.IsObservable (lqiAugStateMat A C) C_w := by
    rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx
    have h1 : Matrix.diagonal d *ᵥ (Uᵀ *ᵥ x) = 0 := by
      simpa [C_w, Matrix.mulVec_mulVec] using hx 0
    have h2 : Uᵀ *ᵥ x = 0 := by
      ext i
      have hi : d i * (Uᵀ *ᵥ x) i = 0 := by simpa [Matrix.mulVec_diagonal] using congrFun h1 i
      exact (mul_eq_zero.mp hi).resolve_left (Real.sqrt_pos.mpr (hR₁.eigenvalues_pos i)).ne'
    calc x = (1 : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (U * Uᵀ) *ᵥ x := by rw [hU_mul]
      _ = U *ᵥ (Uᵀ *ᵥ x) := (Matrix.mulVec_mulVec x U Uᵀ).symm
      _ = 0 := by rw [h2, Matrix.mulVec_zero]
  exact ⟨C_w, hCw_sq, hobs⟩

/-- Existence and uniqueness of the LQI stabilizing DARE solution for any `R₁.PosDef` and
`R₂.PosDef`. -/
theorem existsUnique_lqi_stabilizingDARE_of_posDef {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {R₁ : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ} {R₂ : Matrix ιu ιu ℝ}
    (hctrl : Matrix.IsControllable (lqiAugStateMat A C) (lqiAugInputMat B))
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    ∃! P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ,
      Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) R₁ R₂ P := by
  obtain ⟨C_w, hCw_sq, hobs⟩ := exists_factor_posDef_isObservable A C hR₁
  simpa [hCw_sq] using existsUnique_lqi_stabilizingDARE hctrl hobs hR₂

/-- Under controllability and `R₁.PosDef`, `R₂.PosDef`, any stabilizing DARE solution `P` is
strictly positive definite. -/
theorem posDef_lqi_stabilizingDARE_of_posDef {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {R₁ : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ} {R₂ : Matrix ιu ιu ℝ}
    {P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ}
    (hctrl : Matrix.IsControllable (lqiAugStateMat A C) (lqiAugInputMat B))
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hP : Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) R₁ R₂ P) :
    P.PosDef := by
  obtain ⟨C_w, hCw_sq, hobs⟩ := exists_factor_posDef_isObservable A C hR₁
  rw [← hCw_sq] at hP
  exact posDef_lqi_stabilizingDARE hctrl hobs hR₂ hP

/-- Invertibility of `1 - A` for any Schur-stable real square matrix `A`. -/
theorem isUnit_one_sub_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) : IsUnit (1 - A) := by
  by_contra hnot
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  have hdet_zero : (1 - A).det = 0 := by
    by_contra hne; exact hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
  have hdetℂ_zero : (1 - Aℂ).det = 0 := by
    have hmap : (1 - A).map Complex.ofRealHom = 1 - Aℂ := by
      ext i j; by_cases hij : i = j <;> simp [Aℂ, hij]
    rw [← hmap]; change (Complex.ofRealHom.mapMatrix (1 - A)).det = 0
    rw [← RingHom.map_det, hdet_zero, map_zero]
  have hnotℂ : ¬ IsUnit (1 - Aℂ) := fun hu ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdetℂ_zero
  have hmem : (1 : ℂ) ∈ spectrum ℂ Aℂ := by rw [spectrum.mem_iff, map_one]; exact hnotℂ
  have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA 1 hmem
  norm_num at hlt

/-- Under Schur stability of `A_cl`, the LQI closed-loop augmented trajectory under constant
reference `r` and zero dither `v = 0` converges to `(1 - A_cl)⁻¹ *ᵥ Sum.elim 0 r`. -/
theorem tendsto_lqiAug_closedLoop_of_isSchurStable {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy] [DecidableEq ιξ] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {Kξ : Matrix ιu ιξ ℝ} {Kq : Matrix ιu ιy ℝ}
    {r : ιy → ℝ} {ξ_traj : ℕ → ιξ → ℝ} {q_traj : ℕ → ιy → ℝ}
    (h_stab : (lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq).IsSchurStable)
    (hξ : ∀ k, ξ_traj (k + 1) =
      A *ᵥ ξ_traj k + B *ᵥ dmacControlLaw Kξ Kq (ξ_traj k) (q_traj k) 0)
    (hq : ∀ k, q_traj (k + 1) = integratorStep (q_traj k) r (C *ᵥ ξ_traj k)) :
    let A_cl := lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq
    Tendsto (fun k ↦ Sum.elim (ξ_traj k) (q_traj k)) atTop
      (𝓝 ((1 - A_cl)⁻¹ *ᵥ Sum.elim 0 r)) := by
  intro A_cl
  let b : ιξ ⊕ ιy → ℝ := Sum.elim 0 r
  let z : ℕ → (ιξ ⊕ ιy → ℝ) := fun k ↦ Sum.elim (ξ_traj k) (q_traj k)
  let z_eq : ιξ ⊕ ιy → ℝ := (1 - A_cl)⁻¹ *ᵥ b
  have hunit : IsUnit (1 - A_cl) := isUnit_one_sub_of_isSchurStable h_stab
  have hz_eq : z_eq = A_cl *ᵥ z_eq + b := by
    have hmul : (1 - A_cl) *ᵥ z_eq = b := by
      dsimp only [z_eq]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
    exact (eq_add_of_sub_eq hmul).trans (add_comm b (A_cl *ᵥ z_eq))
  have hz_step : ∀ k, z (k + 1) = A_cl *ᵥ z k + b := fun k ↦ by
    have hstep := lqiAug_closedLoop_step A B C Kξ Kq (ξ_traj k) (q_traj k) r 0
    dsimp only at hstep; rw [← hξ k, ← hq k, Matrix.mulVec_zero] at hstep; exact hstep
  have herr_pow : ∀ k, z k - z_eq = (A_cl ^ k) *ᵥ (z 0 - z_eq) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc z (k + 1) - z_eq
          = (A_cl *ᵥ z k + b) - (A_cl *ᵥ z_eq + b) := by rw [hz_step k, ← hz_eq]
        _ = A_cl *ᵥ (z k - z_eq) := by rw [Matrix.mulVec_sub]; abel
        _ = (A_cl ^ (k + 1)) *ᵥ (z 0 - z_eq) := by rw [ih, Matrix.mulVec_mulVec, ← pow_succ']
  have hpow_zero : Tendsto (fun k : ℕ ↦ (A_cl ^ k) *ᵥ (z 0 - z_eq)) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ ↦ M *ᵥ (z 0 - z_eq)) := by
      fun_prop
    simpa only [Function.comp_def, Matrix.zero_mulVec] using
      (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp h_stab)
  have herr_zero : Tendsto (fun k ↦ z k - z_eq) atTop (𝓝 0) :=
    hpow_zero.congr fun k ↦ (herr_pow k).symm
  simpa using herr_zero.add_const z_eq

/-- **Zero steady-state step-tracking error for LQI servo control**: when the closed-loop augmented
matrix is Schur stable, the output `C *ᵥ ξ_traj k` converges to any constant reference `r`. -/
theorem lqi_step_tracking_zero_steady_state {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy] [DecidableEq ιξ] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {Kξ : Matrix ιu ιξ ℝ} {Kq : Matrix ιu ιy ℝ}
    {r : ιy → ℝ} {ξ_traj : ℕ → ιξ → ℝ} {q_traj : ℕ → ιy → ℝ}
    (h_stab : (lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq).IsSchurStable)
    (hξ : ∀ k, ξ_traj (k + 1) =
      A *ᵥ ξ_traj k + B *ᵥ dmacControlLaw Kξ Kq (ξ_traj k) (q_traj k) 0)
    (hq : ∀ k, q_traj (k + 1) = integratorStep (q_traj k) r (C *ᵥ ξ_traj k)) :
    Tendsto (fun k ↦ C *ᵥ ξ_traj k) atTop (𝓝 r) := by
  let A_cl := lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq
  let z_eq : ιξ ⊕ ιy → ℝ := (1 - A_cl)⁻¹ *ᵥ Sum.elim 0 r
  have hz_lim : Tendsto (fun k ↦ Sum.elim (ξ_traj k) (q_traj k)) atTop (𝓝 z_eq) :=
    tendsto_lqiAug_closedLoop_of_isSchurStable h_stab hξ hq
  have hproj : Continuous (fun w : ιξ ⊕ ιy → ℝ ↦ w ∘ Sum.inr) :=
    continuous_pi fun j ↦ continuous_apply (Sum.inr j)
  have hq_lim : Tendsto q_traj atTop (𝓝 (z_eq ∘ Sum.inr)) := (hproj.tendsto z_eq).comp hz_lim
  rw [integratorTraj_eq_of_step hq] at hq_lim
  have herr_lim := tendsto_trackingError_zero_of_integrator_tendsto hq_lim
  have hy_lim : Tendsto (fun k ↦ r - (r - C *ᵥ ξ_traj k)) atTop (𝓝 (r - 0)) :=
    tendsto_const_nhds.sub herr_lim
  rw [sub_zero] at hy_lim
  exact hy_lim.congr fun k ↦ sub_sub_cancel r (C *ᵥ ξ_traj k)

/-- Zero steady-state tracking error for any eventually constant reference signal `r`
(such as a piecewise step or double-step command) under a Schur-stable LQI closed loop. -/
theorem lqi_eventually_const_tracking_zero_steady_state {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy] [DecidableEq ιξ] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {Kξ : Matrix ιu ιξ ℝ} {Kq : Matrix ιu ιy ℝ}
    {r : ℕ → ιy → ℝ} {r_inf : ιy → ℝ} {ξ_traj : ℕ → ιξ → ℝ} {q_traj : ℕ → ιy → ℝ}
    (h_stab : (lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq).IsSchurStable)
    (hr : ∀ᶠ k in atTop, r k = r_inf)
    (hξ : ∀ k, ξ_traj (k + 1) =
      A *ᵥ ξ_traj k + B *ᵥ dmacControlLaw Kξ Kq (ξ_traj k) (q_traj k) 0)
    (hq : ∀ k, q_traj (k + 1) = integratorStep (q_traj k) (r k) (C *ᵥ ξ_traj k)) :
    Tendsto (fun k ↦ C *ᵥ ξ_traj k) atTop (𝓝 r_inf) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hr
  have h_shift := lqi_step_tracking_zero_steady_state
    (ξ_traj := fun k ↦ ξ_traj (k + K)) (q_traj := fun k ↦ q_traj (k + K)) (r := r_inf)
    h_stab
    (fun k ↦ by simpa only [Nat.add_right_comm] using hξ (k + K))
    (fun k ↦ by
      have hqk := hq (k + K)
      rw [Nat.add_right_comm, hK (k + K) (Nat.le_add_left K k)] at hqk
      exact hqk)
  exact (tendsto_add_atTop_iff_nat K).mp h_shift

/-- Zero steady-state step-tracking error when the LQI gains `(Kξ, Kq)` are synthesized from
any stabilizing DARE solution `P` of the augmented system. -/
theorem lqi_dare_step_tracking_zero_steady_state {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {Q : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ} {R₂ : Matrix ιu ιu ℝ}
    {P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ}
    {r : ιy → ℝ} {ξ_traj : ℕ → ιξ → ℝ} {q_traj : ℕ → ιy → ℝ}
    (hP : Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) Q R₂ P)
    (hξ : ∀ k, ξ_traj (k + 1) =
      A *ᵥ ξ_traj k +
        B *ᵥ dmacControlLaw (lqiStateGain A B C R₂ P) (lqiIntegralGain A B C R₂ P)
          (ξ_traj k) (q_traj k) 0)
    (hq : ∀ k, q_traj (k + 1) = integratorStep (q_traj k) r (C *ᵥ ξ_traj k)) :
    Tendsto (fun k ↦ C *ᵥ ξ_traj k) atTop (𝓝 r) :=
  lqi_step_tracking_zero_steady_state
    (isSchurStable_lqiAug_closedLoop_of_isStabilizingDARE hP) hξ hq

/-- Zero steady-state tracking error for any eventually constant reference signal `r` when
the LQI gains `(Kξ, Kq)` are synthesized from a stabilizing DARE solution `P`. -/
theorem lqi_dare_eventually_const_tracking_zero_steady_state {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {Q : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ} {R₂ : Matrix ιu ιu ℝ}
    {P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ}
    {r : ℕ → ιy → ℝ} {r_inf : ιy → ℝ} {ξ_traj : ℕ → ιξ → ℝ} {q_traj : ℕ → ιy → ℝ}
    (hP : Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) Q R₂ P)
    (hr : ∀ᶠ k in atTop, r k = r_inf)
    (hξ : ∀ k, ξ_traj (k + 1) =
      A *ᵥ ξ_traj k +
        B *ᵥ dmacControlLaw (lqiStateGain A B C R₂ P) (lqiIntegralGain A B C R₂ P)
          (ξ_traj k) (q_traj k) 0)
    (hq : ∀ k, q_traj (k + 1) = integratorStep (q_traj k) (r k) (C *ᵥ ξ_traj k)) :
    Tendsto (fun k ↦ C *ᵥ ξ_traj k) atTop (𝓝 r_inf) :=
  lqi_eventually_const_tracking_zero_steady_state
    (isSchurStable_lqiAug_closedLoop_of_isStabilizingDARE hP) hr hξ hq

/-- **Infinite-horizon LQI quadratic optimality for zero reference (`r = 0`)**: under
`Q.PosSemidef`, `R₂.PosDef`, and a stabilizing DARE solution `P` on
`(lqiAugStateMat A C, lqiAugInputMat B)`, the LQI closed-loop feedback from `x₀ = Sum.elim ξ₀ q₀`
achieves infinite-horizon quadratic cost `x₀ ⬝ᵥ (P *ᵥ x₀)`, which is `≤` the infinite-horizon
stage cost of any stabilizing control sequence `u : ℕ → ιu → ℝ`. -/
theorem lqi_dare_zeroRef_isOptimal {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {A : Matrix ιξ ιξ ℝ} {B : Matrix ιξ ιu ℝ} {C : Matrix ιy ιξ ℝ}
    {Q : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ} {R₂ : Matrix ιu ιu ℝ}
    {P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ}
    (hQ : Q.PosSemidef) (hR₂ : R₂.PosDef)
    (hP : Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) Q R₂ P)
    (ξ₀ : ιξ → ℝ) (q₀ : ιy → ℝ) :
    let Aa := lqiAugStateMat A C
    let Ba := lqiAugInputMat B
    let x₀ := Sum.elim ξ₀ q₀
    let Kξ := lqiStateGain A B C R₂ P
    let Kq := lqiIntegralGain A B C R₂ P
    let Astar := Aa - Ba * lqiAugGainMat Kξ Kq
    let uStar : ℕ → ιu → ℝ := fun k ↦
      dmacControlLaw Kξ Kq (((Astar ^ k) *ᵥ x₀) ∘ Sum.inl) (((Astar ^ k) *ᵥ x₀) ∘ Sum.inr) 0
    (∑' k : ℕ,
        (((Astar ^ k) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((Astar ^ k) *ᵥ x₀)) +
          uStar k ⬝ᵥ (R₂ *ᵥ uStar k))) = x₀ ⬝ᵥ (P *ᵥ x₀) ∧
      ∀ (u : ℕ → ιu → ℝ),
        Tendsto (Matrix.controlTrajectory Aa Ba x₀ u) atTop (𝓝 0) →
        Summable (fun k : ℕ ↦
          Matrix.controlTrajectory Aa Ba x₀ u k ⬝ᵥ
            (Q *ᵥ Matrix.controlTrajectory Aa Ba x₀ u k) + u k ⬝ᵥ (R₂ *ᵥ u k)) →
        x₀ ⬝ᵥ (P *ᵥ x₀) ≤
          ∑' k : ℕ,
            (Matrix.controlTrajectory Aa Ba x₀ u k ⬝ᵥ
              (Q *ᵥ Matrix.controlTrajectory Aa Ba x₀ u k) + u k ⬝ᵥ (R₂ *ᵥ u k)) := by
  intro Aa Ba x₀ Kξ Kq Astar uStar
  have hK : lqiAugGainMat Kξ Kq = Matrix.lqrGain Aa Ba R₂ P :=
    lqiAugGainMat_lqiStateGain_lqiIntegralGain A B C R₂ P
  have hu : ∀ k, uStar k =
      -(Matrix.lqrGain Aa Ba R₂ P *ᵥ (((Aa - Ba * Matrix.lqrGain Aa Ba R₂ P) ^ k) *ᵥ x₀)) := by
    intro k
    have helim :
        Sum.elim (((Astar ^ k) *ᵥ x₀) ∘ Sum.inl) (((Astar ^ k) *ᵥ x₀) ∘ Sum.inr) =
          (Astar ^ k) *ᵥ x₀ := by ext (i | j) <;> rfl
    dsimp only [uStar]
    rw [dmacControlLaw_eq_neg_lqiAugGainMat, helim, add_zero]
    dsimp only [Astar]
    rw [hK]
  refine ⟨?_, fun u hu_lim hu_sum ↦
    Matrix.le_tsum_stageCost_of_isStabilizingDARE hR₂ hP hu_lim hu_sum⟩
  have htsum := Matrix.tsum_stageCost_of_isStabilizingDARE hQ hR₂ hP x₀
  dsimp only at htsum
  simpa only [Astar, hK, hu] using htsum

end LQISynthesisAndTracking

/-! ### Heat-flux modulation and SFRJ-dimensioned benchmark witness -/

section HeatFluxAndBenchmark

/-- Linear heat-flux modulation law `w = w₀ - Kw * u`. -/
def heatFluxModulation (w₀ Kw u : ℝ) : ℝ := w₀ - Kw * u

theorem heatFluxModulation_def (w₀ Kw u : ℝ) :
    heatFluxModulation w₀ Kw u = w₀ - Kw * u := rfl

@[simp, grind =]
lemma heatFluxModulation_apply (w₀ Kw u : ℝ) :
    heatFluxModulation w₀ Kw u = w₀ - Kw * u := rfl

/-- Zero control input yields the nominal heat flux `w₀`. -/
theorem heatFluxModulation_zero (w₀ Kw : ℝ) :
    heatFluxModulation w₀ Kw 0 = w₀ := by simp [heatFluxModulation_apply]

/-- Inverse heat-flux demodulation map `(w₀ - w) / Kw`. -/
noncomputable def unmodulateHeatFlux (w₀ Kw w : ℝ) : ℝ := (w₀ - w) / Kw

theorem unmodulateHeatFlux_def (w₀ Kw w : ℝ) : unmodulateHeatFlux w₀ Kw w = (w₀ - w) / Kw := rfl

@[simp, grind =]
lemma unmodulateHeatFlux_apply (w₀ Kw w : ℝ) : unmodulateHeatFlux w₀ Kw w = (w₀ - w) / Kw := rfl

/-- Left-inverse recovery of `u` from `heatFluxModulation w₀ Kw u` when `Kw ≠ 0`. -/
theorem unmodulateHeatFlux_heatFluxModulation {Kw : ℝ} (hKw : Kw ≠ 0) (w₀ u : ℝ) :
    unmodulateHeatFlux w₀ Kw (heatFluxModulation w₀ Kw u) = u := by
  simp [unmodulateHeatFlux_apply, heatFluxModulation_apply, mul_div_cancel_left₀ u hKw]

/-- Right-inverse recovery of `w` from `unmodulateHeatFlux w₀ Kw w` when `Kw ≠ 0`. -/
theorem heatFluxModulation_unmodulateHeatFlux {Kw : ℝ} (hKw : Kw ≠ 0) (w₀ w : ℝ) :
    heatFluxModulation w₀ Kw (unmodulateHeatFlux w₀ Kw w) = w := by
  simp [heatFluxModulation_apply, unmodulateHeatFlux_apply, mul_div_cancel₀ _ hKw]

/-- Equivalence `heatFluxModulation w₀ Kw u = w ↔ u = unmodulateHeatFlux w₀ Kw w` for `Kw ≠ 0`. -/
theorem heatFluxModulation_eq_iff {Kw : ℝ} (hKw : Kw ≠ 0) (w₀ u w : ℝ) :
    heatFluxModulation w₀ Kw u = w ↔ u = unmodulateHeatFlux w₀ Kw w := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, unmodulateHeatFlux_heatFluxModulation hKw]
  · rw [h]; exact heatFluxModulation_unmodulateHeatFlux hKw w₀ w

/-- Non-vacuity witness on SFRJ dimensions (`Fin 2` normalized state, `Fin 1` control input,
`Fin 1` thrust output): for `A = !![0, 0; 1, 0]`, `B = !![1; 0]`, `C = !![0, 1]`, the LQI
augmented pair is controllable and admits a unique `PosDef` stabilizing DARE solution for `R₁ = 1`,
`R₂ = 1`. -/
theorem sfrjBenchmarkPlant_lqi_isControllable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    Matrix.IsControllable (lqiAugStateMat A C) (lqiAugInputMat (ιy := Fin 1) B) ∧
      (∃! P : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ,
        Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) 1 1 P ∧ P.PosDef) := by
  intro A B C
  let Aa := lqiAugStateMat A C
  let Ba : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ := lqiAugInputMat B
  let e : Fin 1 → ℝ := fun _ ↦ 1
  have hv0 : (Aa ^ 0 * Ba) *ᵥ e = Sum.elim ![1, 0] ![0] := by
    ext (i | j)
    · fin_cases i <;>
        simp [Aa, Ba, A, B, C, e, lqiAugStateMat_def, lqiAugInputMat_def, Matrix.mulVec, dotProduct]
    · fin_cases j;
        simp [Aa, Ba, A, B, C, e, lqiAugStateMat_def, lqiAugInputMat_def, Matrix.mulVec, dotProduct]
  have hv1 : (Aa ^ 1 * Ba) *ᵥ e = Sum.elim ![0, 1] ![0] := by
    rw [pow_one, ← Matrix.mulVec_mulVec, show Ba *ᵥ e = Sum.elim ![1, 0] ![0] by simpa using hv0]
    ext (i | j)
    · fin_cases i <;> simp [Aa, A, C, lqiAugStateMat_def, Matrix.mulVec, dotProduct]
    · fin_cases j; simp [Aa, A, C, lqiAugStateMat_def, Matrix.mulVec, dotProduct]
  have hv2 : (Aa ^ 2 * Ba) *ᵥ e = Sum.elim ![0, 0] ![-1] := by
    rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv1]; ext (i | j)
    · fin_cases i <;> simp [Aa, A, C, lqiAugStateMat_def, Matrix.mulVec, dotProduct]
    · fin_cases j; simp [Aa, A, C, lqiAugStateMat_def, Matrix.mulVec, dotProduct]
  have hctrl : Matrix.IsControllable Aa Ba := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro x
    have hx : x = x (Sum.inl 0) • ((Aa ^ 0 * Ba) *ᵥ e) +
        x (Sum.inl 1) • ((Aa ^ 1 * Ba) *ᵥ e) + (-x (Sum.inr 0)) • ((Aa ^ 2 * Ba) *ᵥ e) := by
      rw [hv0, hv1, hv2]; ext (i | j)
      · fin_cases i <;> simp
      · fin_cases j; simp
    rw [hx]
    exact add_mem (add_mem
        (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule Aa Ba 0 e))
        (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule Aa Ba 1 e)))
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule Aa Ba 2 e))
  refine ⟨hctrl, ?_⟩
  obtain ⟨P, hP, huniq⟩ := existsUnique_lqi_stabilizingDARE_one hctrl Matrix.PosDef.one
  have hP_pos := posDef_lqi_stabilizingDARE hctrl (isObservable_one Aa) Matrix.PosDef.one
    (by simpa using hP)
  exact ⟨P, ⟨hP, hP_pos⟩, fun Q ⟨hQ, _⟩ ↦ huniq Q hQ⟩

/-- Deadbeat LQI step-tracking witness on SFRJ dimensions (`Fin 2`, `Fin 1`, `Fin 1`) together
with nominal heat-flux modulation (`w₀ = 2 × 10⁶`, `Kw = 10⁵`): from any initial `(ξ₀, q₀)` and
commanded thrust `r`, the closed-loop trajectory converges to `r` as `k → ∞`. -/
theorem sfrjBenchmarkPlant_deadbeat_step_tracking (ξ₀ : Fin 2 → ℝ) (q₀ r : Fin 1 → ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let Kξ : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -1]
    let Kq : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    ∃ (ξ_traj : ℕ → Fin 2 → ℝ) (q_traj : ℕ → Fin 1 → ℝ),
      ξ_traj 0 = ξ₀ ∧ q_traj 0 = q₀ ∧
      (∀ k, ξ_traj (k + 1) =
        A *ᵥ ξ_traj k + B *ᵥ dmacControlLaw Kξ Kq (ξ_traj k) (q_traj k) 0) ∧
      (∀ k, q_traj (k + 1) = integratorStep (q_traj k) r (C *ᵥ ξ_traj k)) ∧
      Tendsto (fun k ↦ C *ᵥ ξ_traj k) atTop (𝓝 r) ∧
      heatFluxModulation 2000000 100000 0 = 2000000 := by
  intro A B C Kξ Kq
  let A_cl := lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq
  let z : ℕ → Fin 2 ⊕ Fin 1 → ℝ :=
    Nat.rec (Sum.elim ξ₀ q₀) fun _ zk ↦ A_cl *ᵥ zk + Sum.elim (0 : Fin 2 → ℝ) r
  let ξ_traj : ℕ → Fin 2 → ℝ := fun k ↦ z k ∘ Sum.inl
  let q_traj : ℕ → Fin 1 → ℝ := fun k ↦ z k ∘ Sum.inr
  have hz_decomp : ∀ k, z (k + 1) = Sum.elim
      (A *ᵥ ξ_traj k + B *ᵥ dmacControlLaw Kξ Kq (ξ_traj k) (q_traj k) 0)
      (integratorStep (q_traj k) r (C *ᵥ ξ_traj k)) := fun k ↦ by
    have h := lqiAug_closedLoop_step A B C Kξ Kq (ξ_traj k) (q_traj k) r 0
    have hzk : Sum.elim (ξ_traj k) (q_traj k) = z k := by ext (i | j) <;> rfl
    rw [hzk, Matrix.mulVec_zero] at h; exact h.symm
  have hξ_step : ∀ k, ξ_traj (k + 1) =
      A *ᵥ ξ_traj k + B *ᵥ dmacControlLaw Kξ Kq (ξ_traj k) (q_traj k) 0 := fun k ↦
    funext fun i ↦ congrFun (hz_decomp k) (Sum.inl i)
  have hq_step : ∀ k, q_traj (k + 1) = integratorStep (q_traj k) r (C *ᵥ ξ_traj k) := fun k ↦
    funext fun j ↦ congrFun (hz_decomp k) (Sum.inr j)
  have hnil : A_cl ^ 3 = 0 := by
    rw [pow_succ', pow_two]; dsimp only [A_cl]; rw [lqiAugStateMat_sub_mul_lqiAugGainMat]
    ext (i | j) (k | l)
    · fin_cases i <;> fin_cases k <;>
        simp [A, B, C, Kξ, Kq, Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
    · fin_cases i <;> fin_cases l <;>
        simp [A, B, C, Kξ, Kq, Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
    · fin_cases j; fin_cases k <;>
        simp [A, B, C, Kξ, Kq, Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
    · fin_cases j; fin_cases l
      simp [A, B, C, Kξ, Kq, Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
  exact ⟨ξ_traj, q_traj, rfl, rfl, hξ_step, hq_step,
    lqi_step_tracking_zero_steady_state (IsNilpotent.isSchurStable ⟨3, hnil⟩) hξ_step hq_step,
    heatFluxModulation_zero 2000000 100000⟩

end HeatFluxAndBenchmark
end Papers.arxiv_2601_02429
