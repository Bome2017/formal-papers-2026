module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou,
   Taejoon Kim, Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector
   Design for OTA-FL with Imperfect CSI", arXiv:2607.16983 (v2),
   https://arxiv.org/abs/2607.16983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_16983/README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2607_16983.ReceiveCombiningOpt
public import Papers.arxiv_2607_16983.SystemModel
public import Papers.arxiv_2607_16983.TransmitPowerOpt

import Mathlib.Analysis.Complex.Norm
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Alternating Optimization for Long-Term MSE Minimization

Formalization of the alternating optimization algorithm (`Algorithm 1`) for joint transmit
coefficient and receive combining vector design in OTA-FL with imperfect CSI, together with its
per-step feasibility, monotonic objective descent, asymptotic convergence, and computational
complexity operation counts from Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou, Taejoon Kim, and
Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector Design for OTA-FL
with Imperfect CSI", `arXiv:2607.16983v2`.

## Main declarations

1. **Multi-Device Transmit Update (`(P1)` via Theorem 2)**:
   - `altCoeffUpdate`, `altCoeffUpdate_def`, `altCoeffUpdate_apply`: per-device optimal transmit
     coefficient update given fixed receive combining vectors `b`.
   - `longTermMSE_eq_sum_deviceMSE_add`: decomposition of `longTermMSE` across devices.
   - `altCoeffUpdate_isPowerFeasible`, `longTermMSE_altCoeffUpdate_le`: power feasibility and
     global optimality of the multi-device transmit update over `(P1)`.

2. **Multi-Round Combining Update (`(P2)` via Theorem 3)**:
   - `altCombiningUpdate`, `altCombiningUpdate_def`, `altCombiningUpdate_apply`: per-round
     MMSE receive combining vector update given fixed transmit coefficients `mu`.
   - `longTermMSE_eq_sum_combiningRoundObj`, `longTermMSE_altCombiningUpdate_le`: per-round
     decomposition and global optimality of the combining update over `(P2)`.

3. **Algorithm 1 Alternating Optimization Loop, Convergence, and Complexity**:
   - `altOptState`, `altOptState_def`, `altOptState_zero`, `altOptState_succ`, `altOptObj`,
     `altOptObj_def`: recursive state trajectory and cumulative MSE sequence of `Algorithm 1`.
   - `altOptState_feasible`, `altOptObj_step_le`, `altOptObj_step_le_of_feasible`,
     `altOptObj_antitone`, `altOptObj_antitone_of_feasible`, `altOptObj_converges`:
     feasibility for all `q ≥ 1`, monotonic descent, and convergence to a non-negative limit.
   - `alg1ClosedFormCost`, `alg1BisectionCost`, `combiningUpdateCost`, `alg2CausalCost`:
     Section IV-D complexity operation counts with `_def`, non-negativity, monotonicity, and
     comparison lemmas (`alg1ClosedFormCost_le_alg1BisectionCost`,
     `alg2CausalCost_le_combiningUpdateCost`, `alg2CausalCost_le_alg1BisectionCost`).

4. **Concrete Non-Vacuity Witness**:
   - `exists_alg1_witness`: explicit `T = 2, K = 2, M = 2` imperfect-CSI instance verifying
     power feasibility and strict descent in the first iteration.

## Source correspondence

- `main.tex` Section III-B Problem `(P0)` (Eq. (20)),
  Section IV-A Problem `(P1)`, Section IV-B Problem `(P2)`, Algorithm 1, and
  Section IV-D Complexity Analysis.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace
open Finset Filter

namespace Papers.arxiv_2607_16983

/-! ### 1. Multi-Device Transmit Coefficient Update -/

section TransmitUpdate

/-- Multi-device optimal transmit coefficient update for fixed receive combining vectors
`b : Fin T → EuclideanSpace ℂ (Fin M)`, estimated channels `hHat`, CSI estimation error variance
`sigmaH2`, and per-device power budgets `Pmax, Pave`. -/
noncomputable def altCoeffUpdate {T K M : ℕ} (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (sigmaH2 : ℝ)
    (Pmax Pave : Fin K → ℝ) (t : Fin T) (k : Fin K) : ℂ :=
  optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ)
    (fun s ↦ sigmaH2 * ‖b s‖ ^ 2) (Pmax k) (Pave k) t

/-- Definitional unfolding of `altCoeffUpdate`. -/
theorem altCoeffUpdate_def {T K M : ℕ} (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (sigmaH2 : ℝ)
    (Pmax Pave : Fin K → ℝ) :
    altCoeffUpdate b hHat sigmaH2 Pmax Pave = fun t k ↦
      optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ)
        (fun s ↦ sigmaH2 * ‖b s‖ ^ 2) (Pmax k) (Pave k) t :=
  rfl

/-- Pointwise evaluation of `altCoeffUpdate`. -/
@[simp, grind =]
theorem altCoeffUpdate_apply {T K M : ℕ} (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (sigmaH2 : ℝ)
    (Pmax Pave : Fin K → ℝ) (t : Fin T) (k : Fin K) :
    altCoeffUpdate b hHat sigmaH2 Pmax Pave t k =
      optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ)
        (fun s ↦ sigmaH2 * ‖b s‖ ^ 2) (Pmax k) (Pave k) t :=
  rfl

/-- Decomposition of `longTermMSE` into the sum of per-device objectives `deviceMSE` plus the
receiver thermal noise term `∑ t, ‖b t‖ ^ 2 * sigma02`. -/
theorem longTermMSE_eq_sum_deviceMSE_add {T K M : ℕ}
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin T → Fin K → ℂ) (sigmaH2 sigma02 : ℝ) :
    longTermMSE b hHat mu sigmaH2 sigma02 =
      (∑ k : Fin K, deviceMSE (fun t ↦ ⟪b t, hHat t k⟫_ℂ)
        (fun t ↦ sigmaH2 * ‖b t‖ ^ 2) (fun t ↦ mu t k)) +
      ∑ t : Fin T, ‖b t‖ ^ 2 * sigma02 := by
  rw [longTermMSE_def]
  simp_rw [roundMSE_def, Finset.sum_add_distrib, deviceMSE_def]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun t k ↦ ‖⟪b t, hHat t k⟫_ℂ * mu t k - 1‖ ^ 2)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun t k ↦ ‖mu t k‖ ^ 2 * sigmaH2 * ‖b t‖ ^ 2)]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma optimalTransmitCoeff_feasible_of_pos {T : ℕ} (hT : 0 < T)
    (z : Fin T → ℂ) (c : Fin T → ℝ) {Pmax Pave : ℝ}
    (hPave : 0 ≤ Pave) (hPmax : Pave ≤ Pmax) :
    (∀ t, ‖optimalTransmitCoeff z c Pmax Pave t‖ ^ 2 ≤ Pmax) ∧
      (T : ℝ)⁻¹ * ∑ t : Fin T, ‖optimalTransmitCoeff z c Pmax Pave t‖ ^ 2 ≤ Pave := by
  by_cases hc : ∀ t, 0 ≤ c t
  · exact optimalTransmitCoeff_feasible z hc hPave hPmax
  · have hPmax0 : 0 ≤ Pmax := hPave.trans hPmax
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    set a : Fin T → ℝ := fun s ↦ ‖z s‖
    set P : Fin T → ℝ := optimalPowerSchedule a c Pmax Pave
    have hP_nonneg : ∀ t, 0 ≤ P t := by
      intro t
      dsimp [P]
      rw [optimalPowerSchedule_def]
      split_ifs
      · exact le_rfl
      · exact waterFillPower_nonneg hPmax0
      · exact waterFillPower_nonneg hPmax0
      · exact le_rfl
    have hNorm : ∀ t, ‖optimalTransmitCoeff z c Pmax Pave t‖ ^ 2 = P t := by
      intro t
      rw [optimalTransmitCoeff_def]
      exact norm_sq_alignedCoeff (hP_nonneg t) (z t)
    simp_rw [hNorm]
    dsimp [P]
    rw [optimalPowerSchedule_def]
    split_ifs with h1 h2 h3
    · refine ⟨fun _ ↦ hPmax0, ?_⟩
      simpa using hPave
    · refine ⟨fun t ↦ waterFillPower_le_max _ _ _ _, ?_⟩
      have hsum : (∑ t : Fin T, waterFillPower (a t) (c t) Pmax 0) ≤ (T : ℝ) * Pave := by
        simpa only [totalWaterFillPower_def] using h2
      calc
        (T : ℝ)⁻¹ * ∑ t : Fin T, waterFillPower (a t) (c t) Pmax 0
          ≤ (T : ℝ)⁻¹ * ((T : ℝ) * Pave) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
        _ = Pave := inv_mul_cancel_left₀ hTpos.ne' Pave
    · exact False.elim (hc (fun t ↦ (h3.2.2 t).2))
    · refine ⟨fun _ ↦ hPmax0, ?_⟩
      simpa using hPave

/-- Power feasibility of `altCoeffUpdate` whenever `0 < T` and `0 ≤ Pave k ≤ Pmax k` for every
device `k`. -/
theorem altCoeffUpdate_isPowerFeasible {T K M : ℕ} (hT : 0 < T)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (sigmaH2 : ℝ)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k) :
    IsPowerFeasible Pmax Pave (altCoeffUpdate b hHat sigmaH2 Pmax Pave) := by
  rw [isPowerFeasible_iff]
  have hEach : ∀ k : Fin K,
      (∀ t : Fin T, ‖altCoeffUpdate b hHat sigmaH2 Pmax Pave t k‖ ^ 2 ≤ Pmax k) ∧
        (T : ℝ)⁻¹ * ∑ t : Fin T,
          ‖altCoeffUpdate b hHat sigmaH2 Pmax Pave t k‖ ^ 2 ≤ Pave k := by
    intro k
    simp_rw [altCoeffUpdate_apply]
    exact optimalTransmitCoeff_feasible_of_pos hT
      (fun s ↦ ⟪b s, hHat s k⟫_ℂ) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
      (hBud k).1 (hBud k).2
  exact ⟨fun k t ↦ (hEach k).1 t, fun k ↦ (hEach k).2⟩

/-- Global optimality of `altCoeffUpdate`: when `0 ≤ sigmaH2`, updating transmit coefficients via
`altCoeffUpdate` does not increase `longTermMSE` relative to any power-feasible `mu`. -/
theorem longTermMSE_altCoeffUpdate_le {T K M : ℕ}
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {mu : Fin T → Fin K → ℂ} {sigmaH2 : ℝ} (sigma02 : ℝ)
    {Pmax Pave : Fin K → ℝ} (hsigmaH2 : 0 ≤ sigmaH2)
    (hFeas : IsPowerFeasible Pmax Pave mu) :
    longTermMSE b hHat (altCoeffUpdate b hHat sigmaH2 Pmax Pave) sigmaH2 sigma02 ≤
      longTermMSE b hHat mu sigmaH2 sigma02 := by
  rw [longTermMSE_eq_sum_deviceMSE_add, longTermMSE_eq_sum_deviceMSE_add]
  rw [isPowerFeasible_iff] at hFeas
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
  have hc : ∀ t : Fin T, 0 ≤ sigmaH2 * ‖b t‖ ^ 2 :=
    fun t ↦ mul_nonneg hsigmaH2 (sq_nonneg _)
  have hEq : (fun t ↦ altCoeffUpdate b hHat sigmaH2 Pmax Pave t k) =
      optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ)
        (fun s ↦ sigmaH2 * ‖b s‖ ^ 2) (Pmax k) (Pave k) := by
    ext t
    rw [altCoeffUpdate_apply]
  rw [hEq]
  exact theorem2_optimalCoeff_isMinOn hc (hFeas.1 k) (hFeas.2 k)

end TransmitUpdate

/-! ### 2. Multi-Round Receive Combining Update -/

section CombiningUpdate

/-- Multi-round optimal receive combining vector update given estimated channels `hHat`, transmit
coefficients `mu`, and noise/CSI variances `sigmaH2, sigma02`. -/
noncomputable def altCombiningUpdate {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin T → Fin K → ℂ) (sigmaH2 sigma02 : ℝ) (t : Fin T) :
    EuclideanSpace ℂ (Fin M) :=
  optimalCombiningVec (effChannel (hHat t) (mu t))
    (effNoiseVar (mu t) sigmaH2 sigma02)

/-- Definitional unfolding of `altCombiningUpdate`. -/
theorem altCombiningUpdate_def {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin T → Fin K → ℂ) (sigmaH2 sigma02 : ℝ) :
    altCombiningUpdate hHat mu sigmaH2 sigma02 = fun t ↦
      optimalCombiningVec (effChannel (hHat t) (mu t))
        (effNoiseVar (mu t) sigmaH2 sigma02) :=
  rfl

/-- Pointwise evaluation of `altCombiningUpdate`. -/
@[simp, grind =]
theorem altCombiningUpdate_apply {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin T → Fin K → ℂ) (sigmaH2 sigma02 : ℝ) (t : Fin T) :
    altCombiningUpdate hHat mu sigmaH2 sigma02 t =
      optimalCombiningVec (effChannel (hHat t) (mu t))
        (effNoiseVar (mu t) sigmaH2 sigma02) :=
  rfl

/-- Per-round decomposition of `longTermMSE` in terms of `combiningRoundObj`. -/
theorem longTermMSE_eq_sum_combiningRoundObj {T K M : ℕ}
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin T → Fin K → ℂ) (sigmaH2 sigma02 : ℝ) :
    longTermMSE b hHat mu sigmaH2 sigma02 =
      ∑ t : Fin T, combiningRoundObj (hHat t) (mu t) sigmaH2 sigma02 (b t) := by
  rw [longTermMSE_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [roundMSE_def, combiningRoundObj_apply]

/-- Global optimality of `altCombiningUpdate`: when `0 ≤ sigmaH2` and `0 < sigma02`, updating
receive combining vectors via `altCombiningUpdate` minimizes `longTermMSE` over all combining
vector trajectories `b`. -/
theorem longTermMSE_altCombiningUpdate_le {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin T → Fin K → ℂ) {sigmaH2 sigma02 : ℝ}
    (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 < sigma02)
    (b : Fin T → EuclideanSpace ℂ (Fin M)) :
    longTermMSE (altCombiningUpdate hHat mu sigmaH2 sigma02) hHat mu sigmaH2 sigma02 ≤
      longTermMSE b hHat mu sigmaH2 sigma02 := by
  rw [longTermMSE_eq_sum_combiningRoundObj, longTermMSE_eq_sum_combiningRoundObj]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [altCombiningUpdate_apply]
  exact theorem3_combiningVec_isMinOn (hHat t) (mu t) hsigmaH2 hsigma02.le
    (effNoiseVar_pos_of_pos (mu t) hsigmaH2 hsigma02) (b t)

end CombiningUpdate

/-! ### 3. Alternating Optimization Loop, Convergence, and Complexity -/

section Algorithm1

/-- Recursive alternating-optimization state sequence `(mu_q, b_q)` starting from initialization
`(mu₀, b₀)` and alternating between `altCoeffUpdate` and `altCombiningUpdate`. -/
noncomputable def altOptState {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaH2 sigma02 : ℝ) (Pmax Pave : Fin K → ℝ)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M))
    (q : ℕ) : (Fin T → Fin K → ℂ) × (Fin T → EuclideanSpace ℂ (Fin M)) :=
  Nat.rec (motive := fun _ ↦ (Fin T → Fin K → ℂ) × (Fin T → EuclideanSpace ℂ (Fin M)))
    (mu₀, b₀)
    (fun _ state ↦
      let muNext := altCoeffUpdate state.2 hHat sigmaH2 Pmax Pave
      (muNext, altCombiningUpdate hHat muNext sigmaH2 sigma02))
    q

/-- Definitional unfolding of `altOptState`. -/
theorem altOptState_def {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaH2 sigma02 : ℝ) (Pmax Pave : Fin K → ℝ)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M)) (q : ℕ) :
    altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q =
      Nat.rec (motive := fun _ ↦ (Fin T → Fin K → ℂ) × (Fin T → EuclideanSpace ℂ (Fin M)))
        (mu₀, b₀)
        (fun _ state ↦
          let muNext := altCoeffUpdate state.2 hHat sigmaH2 Pmax Pave
          (muNext, altCombiningUpdate hHat muNext sigmaH2 sigma02))
        q :=
  rfl

/-- Initial state of `altOptState` at iteration `q = 0`. -/
@[simp, grind =]
theorem altOptState_zero {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaH2 sigma02 : ℝ) (Pmax Pave : Fin K → ℝ)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M)) :
    altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ 0 = (mu₀, b₀) :=
  rfl

/-- One-step recurrence of `altOptState` at iteration `q + 1`. -/
@[simp, grind =]
theorem altOptState_succ {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaH2 sigma02 : ℝ) (Pmax Pave : Fin K → ℝ)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M)) (q : ℕ) :
    altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ (q + 1) =
      let muNext := altCoeffUpdate
        (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q).2
        hHat sigmaH2 Pmax Pave
      (muNext, altCombiningUpdate hHat muNext sigmaH2 sigma02) :=
  rfl

/-- Long-term MSE objective value at alternating-optimization iteration `q`. -/
noncomputable def altOptObj {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaH2 sigma02 : ℝ) (Pmax Pave : Fin K → ℝ)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M))
    (q : ℕ) : ℝ :=
  longTermMSE
    (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q).2
    hHat
    (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q).1
    sigmaH2 sigma02

/-- Definitional unfolding of `altOptObj`. -/
@[grind =]
theorem altOptObj_def {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaH2 sigma02 : ℝ) (Pmax Pave : Fin K → ℝ)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M))
    (q : ℕ) :
    altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q =
      longTermMSE
        (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q).2
        hHat
        (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q).1
        sigmaH2 sigma02 :=
  rfl

/-- For every iteration `q ≥ 1`, the transmit coefficients generated by `altOptState` satisfy the
joint peak and average power constraints. -/
theorem altOptState_feasible {T K M : ℕ} (hT : 0 < T)
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaH2 sigma02 : ℝ) {Pmax Pave : Fin K → ℝ}
    (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M))
    {q : ℕ} (hq : 1 ≤ q) :
    IsPowerFeasible Pmax Pave
      (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q).1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [altOptState_succ]
  exact altCoeffUpdate_isPowerFeasible hT
    (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ r).2
    hHat sigmaH2 hBud

/-- Single-step monotonic descent of `altOptObj`: for any `q ≥ 1` (or `q = 0` when the initial
transmit coefficients `mu₀` are power-feasible), iteration `q + 1` never increases the objective
relative to iteration `q`. -/
theorem altOptObj_step_le {T K M : ℕ} (hT : 0 < T)
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 < sigma02)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M))
    {q : ℕ} (hq : 1 ≤ q ∨ IsPowerFeasible Pmax Pave mu₀) :
    altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ (q + 1) ≤
      altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q := by
  have hFeas_q : IsPowerFeasible Pmax Pave
      (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q).1 := by
    rcases hq with h1 | h0
    · exact altOptState_feasible hT hHat sigmaH2 sigma02 hBud mu₀ b₀ h1
    · rcases q with rfl | r
      · simpa using h0
      · exact altOptState_feasible hT hHat sigmaH2 sigma02 hBud mu₀ b₀ (Nat.succ_pos r)
  set st := altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q
  set muNext := altCoeffUpdate st.2 hHat sigmaH2 Pmax Pave
  rw [altOptObj_def, altOptObj_def, altOptState_succ]
  change longTermMSE (altCombiningUpdate hHat muNext sigmaH2 sigma02) hHat muNext sigmaH2 sigma02 ≤
    longTermMSE st.2 hHat st.1 sigmaH2 sigma02
  calc
    longTermMSE (altCombiningUpdate hHat muNext sigmaH2 sigma02) hHat muNext sigmaH2 sigma02
      ≤ longTermMSE st.2 hHat muNext sigmaH2 sigma02 :=
        longTermMSE_altCombiningUpdate_le hHat muNext hsigmaH2 hsigma02 st.2
    _ ≤ longTermMSE st.2 hHat st.1 sigmaH2 sigma02 :=
        longTermMSE_altCoeffUpdate_le st.2 hHat sigma02 hsigmaH2 hFeas_q

/-- Single-step descent for all `q : ℕ` when the initialization `mu₀` is power-feasible. -/
theorem altOptObj_step_le_of_feasible {T K M : ℕ} (hT : 0 < T)
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 < sigma02)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    {mu₀ : Fin T → Fin K → ℂ} (hFeas₀ : IsPowerFeasible Pmax Pave mu₀)
    (b₀ : Fin T → EuclideanSpace ℂ (Fin M)) (q : ℕ) :
    altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ (q + 1) ≤
      altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q :=
  altOptObj_step_le hT hHat hsigmaH2 hsigma02 hBud mu₀ b₀ (Or.inr hFeas₀)

/-- Antitonicity of the alternating-optimization objective sequence from iteration `1` onward. -/
theorem altOptObj_antitone {T K M : ℕ} (hT : 0 < T)
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 < sigma02)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M)) :
    Antitone (fun q : ℕ ↦ altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ (q + 1)) :=
  antitone_nat_of_succ_le fun q ↦
    altOptObj_step_le hT hHat hsigmaH2 hsigma02 hBud mu₀ b₀ (Or.inl (Nat.succ_pos q))

/-- Antitonicity of the alternating-optimization objective sequence from iteration `0` onward when
`mu₀` is power-feasible. -/
theorem altOptObj_antitone_of_feasible {T K M : ℕ} (hT : 0 < T)
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 < sigma02)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    {mu₀ : Fin T → Fin K → ℂ} (hFeas₀ : IsPowerFeasible Pmax Pave mu₀)
    (b₀ : Fin T → EuclideanSpace ℂ (Fin M)) :
    Antitone (altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀) :=
  antitone_nat_of_succ_le
    (altOptObj_step_le_of_feasible hT hHat hsigmaH2 hsigma02 hBud hFeas₀ b₀)

/-- Convergence of alternating optimization: the cumulative MSE sequence `altOptObj ... q`
converges to a non-negative finite limit `mseLim ≥ 0` as `q → ∞`. -/
theorem altOptObj_converges {T K M : ℕ} (hT : 0 < T)
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 < sigma02)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (mu₀ : Fin T → Fin K → ℂ) (b₀ : Fin T → EuclideanSpace ℂ (Fin M)) :
    ∃ mseLim : ℝ, 0 ≤ mseLim ∧
      Filter.Tendsto
        (fun q : ℕ ↦ altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ q)
        Filter.atTop (nhds mseLim) := by
  set f : ℕ → ℝ := fun q ↦ altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ (q + 1)
  have hf_anti : Antitone f :=
    altOptObj_antitone hT hHat hsigmaH2 hsigma02 hBud mu₀ b₀
  have hf_nonneg : ∀ q : ℕ, 0 ≤ f q := fun q ↦ by
    dsimp only [f]
    rw [altOptObj_def]
    exact longTermMSE_nonneg _ hHat _ hsigmaH2 hsigma02.le
  have hf_bdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨q, rfl⟩; exact hf_nonneg q⟩
  refine ⟨⨅ q : ℕ, f q, le_ciInf hf_nonneg, ?_⟩
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf hf_anti hf_bdd)

/-! #### Computational Complexity Operation Counts -/

/-- Operation count `K * T` for the non-causal condition check and closed-form transmit update
when the average power constraint is inactive (`rho* = 0`). -/
def alg1ClosedFormCost (K T : ℕ) : ℝ :=
  (K : ℝ) * (T : ℝ)

@[simp, grind =]
theorem alg1ClosedFormCost_def (K T : ℕ) :
    alg1ClosedFormCost K T = (K : ℝ) * (T : ℝ) :=
  rfl

/-- Operation count `K * T * log (1 / eps)` for the non-causal bisection-based transmit update to
reach bisection accuracy `eps`. -/
noncomputable def alg1BisectionCost (K T : ℕ) (eps : ℝ) : ℝ :=
  (K : ℝ) * (T : ℝ) * Real.log (1 / eps)

@[simp, grind =]
theorem alg1BisectionCost_def (K T : ℕ) (eps : ℝ) :
    alg1BisectionCost K T eps = (K : ℝ) * (T : ℝ) * Real.log (1 / eps) :=
  rfl

/-- Operation count `T * (K * M ^ 2 + M ^ 3)` for updating the `M`-antenna receive combining
vectors across `T` rounds via outer-product accumulation and `M × M` matrix inversion. -/
def combiningUpdateCost (T K M : ℕ) : ℝ :=
  (T : ℝ) * ((K : ℝ) * (M : ℝ) ^ 2 + (M : ℝ) ^ 3)

@[simp, grind =]
theorem combiningUpdateCost_def (T K M : ℕ) :
    combiningUpdateCost T K M = (T : ℝ) * ((K : ℝ) * (M : ℝ) ^ 2 + (M : ℝ) ^ 3) :=
  rfl

/-- Operation count `T * K * (M + Q)` for the causal Lyapunov-based transmit coefficient update
with `Q` projected gradient descent iterations per round. -/
def alg2CausalCost (T K M Q : ℕ) : ℝ :=
  (T : ℝ) * (K : ℝ) * ((M : ℝ) + (Q : ℝ))

@[simp, grind =]
theorem alg2CausalCost_def (T K M Q : ℕ) :
    alg2CausalCost T K M Q = (T : ℝ) * (K : ℝ) * ((M : ℝ) + (Q : ℝ)) :=
  rfl

/-- Non-negativity of `alg1ClosedFormCost`. -/
theorem alg1ClosedFormCost_nonneg (K T : ℕ) : 0 ≤ alg1ClosedFormCost K T := by
  rw [alg1ClosedFormCost_def]
  positivity

/-- Non-negativity of `alg1BisectionCost` for tolerance `0 < eps ≤ 1`. -/
theorem alg1BisectionCost_nonneg {K T : ℕ} {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    0 ≤ alg1BisectionCost K T eps := by
  rw [alg1BisectionCost_def]
  have hlog : 0 ≤ Real.log (1 / eps) := Real.log_nonneg ((one_le_div heps0).mpr heps1)
  positivity

/-- Non-negativity of `combiningUpdateCost`. -/
theorem combiningUpdateCost_nonneg (T K M : ℕ) : 0 ≤ combiningUpdateCost T K M := by
  rw [combiningUpdateCost_def]
  positivity

/-- Non-negativity of `alg2CausalCost`. -/
theorem alg2CausalCost_nonneg (T K M Q : ℕ) : 0 ≤ alg2CausalCost T K M Q := by
  rw [alg2CausalCost_def]
  positivity

/-- Monotonicity of `alg1ClosedFormCost` in device count `K` and round count `T`. -/
theorem alg1ClosedFormCost_mono {K₁ K₂ T₁ T₂ : ℕ} (hK : K₁ ≤ K₂) (hT : T₁ ≤ T₂) :
    alg1ClosedFormCost K₁ T₁ ≤ alg1ClosedFormCost K₂ T₂ := by
  rw [alg1ClosedFormCost_def, alg1ClosedFormCost_def]
  gcongr

/-- Monotonicity of `alg1BisectionCost` in `(K, T)` and antitone scaling in tolerance `eps`. -/
theorem alg1BisectionCost_mono {K₁ K₂ T₁ T₂ : ℕ} {eps₁ eps₂ : ℝ}
    (hK : K₁ ≤ K₂) (hT : T₁ ≤ T₂)
    (heps2 : 0 < eps₂) (heps12 : eps₂ ≤ eps₁) (heps1 : eps₁ ≤ 1) :
    alg1BisectionCost K₁ T₁ eps₁ ≤ alg1BisectionCost K₂ T₂ eps₂ := by
  rw [alg1BisectionCost_def, alg1BisectionCost_def]
  have heps1_pos : 0 < eps₁ := lt_of_lt_of_le heps2 heps12
  have hdiv1 : 0 < 1 / eps₁ := one_div_pos.mpr heps1_pos
  have hdiv_le : 1 / eps₁ ≤ 1 / eps₂ := one_div_le_one_div_of_le heps2 heps12
  have hlog_le : Real.log (1 / eps₁) ≤ Real.log (1 / eps₂) := Real.log_le_log hdiv1 hdiv_le
  have hlog1_nonneg : 0 ≤ Real.log (1 / eps₁) := Real.log_nonneg ((one_le_div heps1_pos).mpr heps1)
  gcongr

/-- Monotonicity of `combiningUpdateCost` in round count `T`, device count `K`, and antenna count
`M`. -/
theorem combiningUpdateCost_mono {T₁ T₂ K₁ K₂ M₁ M₂ : ℕ}
    (hT : T₁ ≤ T₂) (hK : K₁ ≤ K₂) (hM : M₁ ≤ M₂) :
    combiningUpdateCost T₁ K₁ M₁ ≤ combiningUpdateCost T₂ K₂ M₂ := by
  rw [combiningUpdateCost_def, combiningUpdateCost_def]
  gcongr

/-- Monotonicity of `alg2CausalCost` in `(T, K, M, Q)`. -/
theorem alg2CausalCost_mono {T₁ T₂ K₁ K₂ M₁ M₂ Q₁ Q₂ : ℕ}
    (hT : T₁ ≤ T₂) (hK : K₁ ≤ K₂) (hM : M₁ ≤ M₂) (hQ : Q₁ ≤ Q₂) :
    alg2CausalCost T₁ K₁ M₁ Q₁ ≤ alg2CausalCost T₂ K₂ M₂ Q₂ := by
  rw [alg2CausalCost_def, alg2CausalCost_def]
  gcongr

/-- For bisection accuracy `0 < eps ≤ exp (-1)`, the closed-form transmit update cost never
exceeds the bisection update cost. -/
theorem alg1ClosedFormCost_le_alg1BisectionCost {K T : ℕ} {eps : ℝ}
    (heps0 : 0 < eps) (heps : eps ≤ Real.exp (-1)) :
    alg1ClosedFormCost K T ≤ alg1BisectionCost K T eps := by
  rw [alg1ClosedFormCost_def, alg1BisectionCost_def]
  have hexp : Real.exp 1 ≤ 1 / eps := by
    have hinv : (Real.exp (-1))⁻¹ ≤ eps⁻¹ := inv_anti₀ heps0 heps
    rw [one_div]
    simpa [Real.exp_neg] using hinv
  have hlog : 1 ≤ Real.log (1 / eps) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / eps) := Real.log_le_log (Real.exp_pos 1) hexp
  calc
    (K : ℝ) * (T : ℝ) = (K : ℝ) * (T : ℝ) * 1 := (mul_one _).symm
    _ ≤ (K : ℝ) * (T : ℝ) * Real.log (1 / eps) := by gcongr

/-- When `M + Q ≤ M ^ 2` (for instance, whenever `2 ≤ M` and `Q ≤ M`), the causal Lyapunov
transmit update cost is bounded above by the multi-antenna receive combining update cost. -/
theorem alg2CausalCost_le_combiningUpdateCost {T K M Q : ℕ} (hMQ : M + Q ≤ M ^ 2) :
    alg2CausalCost T K M Q ≤ combiningUpdateCost T K M := by
  rw [alg2CausalCost_def, combiningUpdateCost_def]
  have hMQ_real : (M : ℝ) + (Q : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hMQ
  calc
    (T : ℝ) * (K : ℝ) * ((M : ℝ) + (Q : ℝ))
      ≤ (T : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 := by gcongr
    _ ≤ (T : ℝ) * ((K : ℝ) * (M : ℝ) ^ 2 + (M : ℝ) ^ 3) := by
      rw [mul_add, ← mul_assoc]
      exact le_add_of_nonneg_right (by positivity)

/-- For tolerance `0 < eps` with `eps ≤ Real.exp (-((M : ℝ) + (Q : ℝ)))` (equivalently
`M + Q ≤ Real.log (1 / eps)`), the causal Lyapunov transmit cost is at most the non-causal
bisection cost. -/
theorem alg2CausalCost_le_alg1BisectionCost {T K M Q : ℕ} {eps : ℝ}
    (heps0 : 0 < eps) (heps : eps ≤ Real.exp (-((M : ℝ) + (Q : ℝ)))) :
    alg2CausalCost T K M Q ≤ alg1BisectionCost K T eps := by
  rw [alg2CausalCost_def, alg1BisectionCost_def, mul_comm (T : ℝ) (K : ℝ)]
  have hexp : Real.exp ((M : ℝ) + (Q : ℝ)) ≤ 1 / eps := by
    have hinv : (Real.exp (-((M : ℝ) + (Q : ℝ))))⁻¹ ≤ eps⁻¹ := inv_anti₀ heps0 heps
    rw [Real.exp_neg, inv_inv] at hinv
    rwa [one_div]
  have hlog : (M : ℝ) + (Q : ℝ) ≤ Real.log (1 / eps) := by
    calc
      (M : ℝ) + (Q : ℝ) = Real.log (Real.exp ((M : ℝ) + (Q : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (1 / eps) := Real.log_le_log (Real.exp_pos _) hexp
  gcongr

end Algorithm1

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `T = 2, K = 2, M = 2` imperfect-CSI witness for alternating optimization with
`sigmaH2 = 1 / 4`, `sigma02 = 1`, `Pmax = fun _ ↦ 2`, `Pave = fun _ ↦ 1`, orthogonal-imaginary
channels `ĥ_t,0 = (1, i)` and `ĥ_t,1 = (1, -i)`, and feasible initialization `(mu₀, b₀)`, proving
power feasibility at iteration `1` and strict descent `altOptObj ... 1 < altOptObj ... 0`. -/
theorem exists_alg1_witness :
    ∃ (hHat : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2))
      (sigmaH2 sigma02 : ℝ) (Pmax Pave : Fin 2 → ℝ)
      (mu₀ : Fin 2 → Fin 2 → ℂ) (b₀ : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      sigmaH2 = 1 / 4 ∧ sigma02 = 1 ∧
      Pmax = (fun _ ↦ 2) ∧ Pave = (fun _ ↦ 1) ∧
      IsPowerFeasible Pmax Pave mu₀ ∧
      IsPowerFeasible Pmax Pave
        (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ 1).1 ∧
      altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ 1 <
        altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ 0 := by
  let hHat : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ k ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦
      if k = 0 then (if i = 0 then (1 : ℂ) else Complex.I)
      else (if i = 0 then (1 : ℂ) else -Complex.I))
  let sigmaH2 : ℝ := 1 / 4
  let sigma02 : ℝ := 1
  let Pmax : Fin 2 → ℝ := fun _ ↦ 2
  let Pave : Fin 2 → ℝ := fun _ ↦ 1
  let mu₀ : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1
  let b₀ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0)
  have hBud : ∀ k : Fin 2, 0 ≤ Pave k ∧ Pave k ≤ Pmax k := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hFeas₀ : IsPowerFeasible Pmax Pave mu₀ := by
    rw [isPowerFeasible_iff]
    refine ⟨fun k t ↦ ?_, fun k ↦ ?_⟩
    · simp [mu₀, Pmax]
    · simp [mu₀, Pave]
  have hFeas₁ : IsPowerFeasible Pmax Pave
      (altOptState hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ 1).1 :=
    altOptState_feasible (by norm_num) hHat sigmaH2 sigma02 hBud mu₀ b₀ le_rfl
  have hb0_inner : ∀ s k : Fin 2, ⟪b₀ s, hHat s k⟫_ℂ = 1 := by
    intro s k
    fin_cases s <;> fin_cases k <;>
      · apply Complex.ext <;> simp [b₀, hHat, PiLp.inner_apply]
  have hb0_norm : ∀ s : Fin 2, ‖b₀ s‖ ^ 2 = 1 := by
    intro s
    rw [EuclideanSpace.norm_sq_eq]
    simp [b₀, Fin.sum_univ_two]
  have hObj₀ : altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ 0 = 3 := by
    rw [altOptObj_def, altOptState_zero, longTermMSE_def]
    simp_rw [roundMSE_def, hb0_inner, hb0_norm]
    simp [mu₀, sigmaH2, sigma02]
    norm_num
  have hmu₁ : ∀ t k : Fin 2,
      altCoeffUpdate b₀ hHat sigmaH2 Pmax Pave t k = (4 / 5 : ℂ) := by
    intro t k
    rw [altCoeffUpdate_apply, optimalTransmitCoeff_def]
    simp_rw [hb0_inner, hb0_norm]
    simp only [norm_one, mul_one, Pmax, Pave, sigmaH2]
    set a : Fin 2 → ℝ := fun _ ↦ 1
    set c : Fin 2 → ℝ := fun _ ↦ 1 / 4
    have hcond : totalWaterFillPower a c 2 0 ≤ (2 : ℝ) * 1 := by
      rw [totalWaterFillPower_def, Fin.sum_univ_two]
      simp only [waterFillPower_def, a, c]
      norm_num
    rw [optimalPowerSchedule_of_slack a c (by norm_num) hcond]
    have hw : waterFillPower (a t) (c t) 2 0 = 16 / 25 := by
      rw [waterFillPower_def]
      dsimp [a, c]
      norm_num
    dsimp only
    rw [hw, alignedCoeff_def, phaseAlign_def]
    simp only [one_ne_zero, ↓reduceIte, star_one, norm_one, Complex.ofReal_one, div_one, mul_one]
    have hsqrt : Real.sqrt (16 / 25) = 4 / 5 := by
      rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have hObj₁_lt : altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ 1 <
      altOptObj hHat sigmaH2 sigma02 Pmax Pave mu₀ b₀ 0 := by
    rw [altOptObj_def, altOptState_succ, altOptState_zero]
    dsimp only
    set muNext := altCoeffUpdate b₀ hHat sigmaH2 Pmax Pave
    have hComb :
        longTermMSE (altCombiningUpdate hHat muNext sigmaH2 sigma02)
          hHat muNext sigmaH2 sigma02 ≤
        longTermMSE b₀ hHat muNext sigmaH2 sigma02 :=
      longTermMSE_altCombiningUpdate_le hHat muNext (by norm_num) (by norm_num) b₀
    have hMid : longTermMSE b₀ hHat muNext sigmaH2 sigma02 = 14 / 5 := by
      rw [longTermMSE_def]
      simp_rw [roundMSE_def, hb0_inner, hb0_norm, hmu₁]
      have hnorm1 : ‖(1 : ℂ) * (4 / 5 : ℂ) - 1‖ ^ 2 = (1 / 25 : ℝ) := by
        rw [show (1 : ℂ) * (4 / 5 : ℂ) - 1 = ((-1 / 5 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        norm_num
      have hnorm2 : ‖(4 / 5 : ℂ)‖ ^ 2 = (16 / 25 : ℝ) := by
        rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        norm_num
      simp only [hnorm1, hnorm2, sigmaH2, sigma02, Fin.sum_univ_two]
      norm_num
    linarith
  exact ⟨hHat, sigmaH2, sigma02, Pmax, Pave, mu₀, b₀, rfl, rfl, rfl, rfl, hFeas₀, hFeas₁, hObj₁_lt⟩

end Witness

end Papers.arxiv_2607_16983
