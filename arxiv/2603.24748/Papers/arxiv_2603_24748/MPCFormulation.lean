module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lusine Poghosyan, Anna Manucharyan,
   Mikayel Aramyan, Naira Hovakimyan, and Tigran Bakaryan, "Distributed MPC For Coordinated
   Path-Following", arXiv:2603.24748 (v1, DistributedMPCForCoordinated.tex),
   https://arxiv.org/abs/2603.24748v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_24748.RandomWalkLaplacian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Basic

/-!
# Distributed MPC Formulation, Unconstrained K = 1 Optimizer, and Modal Decoupling

This module formalizes the distributed model predictive control (DMPC) problem formulation for
coordinated path-following in virtual-time deviation coordinates, the explicit unconstrained
horizon-`1` quadratic reduction and unique optimal feedback control law, the closed-loop network
recurrence, and the spectral modal decoupling into independent `2 × 2` subsystems.

## Main declarations

- **Virtual-time deviations and path-following correction**:
  `virtualTimeDev`, `virtualTimeRateDev`, `devRateMin`, `devRateMax`,
  `pathCorrection`, `pathCorrection_def`, `pathCorrection_self`, `pathCorrection_pos`,
  `pathCorrection_neg`, `abs_pathCorrection_le`.
- **Finite-horizon DMPC problem and corridor variants**:
  `inAdmissibleSet`, `satisfiesHorizonDynamics`, `syncCost`, `mpcCost`,
  `corridorIndicator`, `offlineOrderedSyncCost`, `competingGameSyncCost`.
- **Unconstrained `K = 1` reduction and unique global minimizer**:
  `unconstrainedCostK1`, `mpcCost_horizonOne_eq_unconstrainedCostK1`,
  `quadDenom`, `gainA`, `gainB`, `quadDenom_pos`, `gainA_pos`, `gainB_pos`,
  `unconstrainedControlLaw`, `unconstrainedCostK1_eq_quad_normal_form`,
  `unconstrainedCostK1_minimizer`, `unconstrainedCostK1_eq_min_iff`,
  `strictConvexOn_unconstrainedCostK1`.
- **Closed-loop network trajectory and modal decoupling**:
  `unconstrainedControlVec`, `unconstrainedControlVec_apply`,
  `unconstrainedTraj`, `unconstrainedDelta`, `unconstrainedRateDelta`,
  `unconstrainedControl`, `unconstrainedStepDelta0`, `unconstrainedStepRate0`,
  `modalDelta`, `modalRateDelta`, `modalAlpha`, `modeMatrix`, `disturbanceVec`,
  `modalState`, `modalState_succ`, `modalState_eq_pow_add_sum`.

## Source correspondence

Corresponds to Sections II, III, IV.A, and V.B of
`DistributedMPCForCoordinated.tex` (`arXiv:2603.24748v1`):
- Virtual-time deviation coordinates and bounds (lines 197–205, 260–264):
  `virtualTimeDev`, `virtualTimeRateDev`, `devRateMin`, `devRateMax`.
- Admissible set `A_i^k`, finite-horizon problem `\label{ProblemK}`, cost `\label{cost1}`,
  synchronization term `\label{synchron}`, and path-following correction `\label{def-a}`
  (lines 236–326): `inAdmissibleSet`, `satisfiesHorizonDynamics`, `syncCost`, `mpcCost`,
  `pathCorrection`, `pathCorrection_self`, `pathCorrection_pos`, `pathCorrection_neg`,
  `abs_pathCorrection_le`.
- Unconstrained `K = 1` problem `\label{DiscreteUn}`, scalar quadratic cost `\label{ProblemK1}`,
  and unique optimal control law `\label{control}` (lines 411–487):
  `unconstrainedCostK1`, `mpcCost_horizonOne_eq_unconstrainedCostK1`, `quadDenom`, `gainA`,
  `gainB`, `unconstrainedControlLaw`, `unconstrainedCostK1_minimizer`,
  `unconstrainedCostK1_eq_min_iff`, `strictConvexOn_unconstrainedCostK1`.
- Vectorized control law `\label{control2}`, closed-loop dynamics `\label{state}`–`\label{state2}`,
  modal transformation `\label{varsub}`, and decoupled `2 × 2` recurrence
  `\label{state3}`–`\label{vk_def}` (lines 493–705):
  `unconstrainedControlVec`, `unconstrainedControlVec_apply`, `unconstrainedTraj`,
  `unconstrainedDelta`, `unconstrainedRateDelta`, `unconstrainedControl`,
  `unconstrainedStepDelta0`, `unconstrainedStepRate0`, `modalDelta`, `modalRateDelta`,
  `modalAlpha`, `modeMatrix`, `disturbanceVec`, `modalState`, `modalState_succ`,
  `modalState_eq_pow_add_sum`.
- Corridor navigation objective variants `\label{eq:Fi1}`–`\label{eq:Fi2}` (lines 1526–1583):
  `corridorIndicator`, `offlineOrderedSyncCost`, `competingGameSyncCost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24748

open Finset Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### 1. Virtual-Time Deviation Coordinates and Path-Following Correction -/

section VirtualTime

/-- Virtual-time deviation `δ_i(t) = γ_i(t) - t` from the nominal mission clock. -/
def virtualTimeDev (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ t - t

/-- Virtual-time rate deviation `δ̇_i(t) = γ̇_i(t) - 1` from nominal unit pace. -/
def virtualTimeRateDev (γ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ' t - 1

/-- Lower bound `δ̇_{i,min} = γ̇_{i,min} - 1` on virtual-time rate deviations. -/
def devRateMin (γ'Min : ℝ) : ℝ :=
  γ'Min - 1

/-- Definitional expansion of `devRateMin`. -/
theorem devRateMin_def (γ'Min : ℝ) : devRateMin γ'Min = γ'Min - 1 :=
  rfl

/-- Upper bound `δ̇_{i,max} = γ̇_{i,max} - 1` on virtual-time rate deviations. -/
def devRateMax (γ'Max : ℝ) : ℝ :=
  γ'Max - 1

/-- Definitional expansion of `devRateMax`. -/
theorem devRateMax_def (γ'Max : ℝ) : devRateMax γ'Max = γ'Max - 1 :=
  rfl

/-- Path-following error correction term
`α_i^k = β ⟨x_{γ,i}(t_k) - x_i(t_k), ẋ_{γ,i}(t_k)⟩ / (‖ẋ_{γ,i}(t_k)‖ + δ)`. -/
noncomputable def pathCorrection (β δ : ℝ) (xRef xAct vRef : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  β * inner ℝ (xRef - xAct) vRef / (‖vRef‖ + δ)

/-- Definitional expansion of `pathCorrection`. -/
theorem pathCorrection_def (β δ : ℝ) (xRef xAct vRef : EuclideanSpace ℝ (Fin 3)) :
    pathCorrection β δ xRef xAct vRef = β * inner ℝ (xRef - xAct) vRef / (‖vRef‖ + δ) :=
  rfl

@[simp, grind =]
theorem pathCorrection_self (β δ : ℝ) (xRef vRef : EuclideanSpace ℝ (Fin 3)) :
    pathCorrection β δ xRef xRef vRef = 0 := by
  simp [pathCorrection_def]

/-- When `β > 0`, `δ > 0`, and the path-following error projects positively onto the reference
velocity (the UAV lags behind the reference point), `pathCorrection` is strictly positive. -/
theorem pathCorrection_pos {β δ : ℝ} {xRef xAct vRef : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β) (hδ : 0 < δ) (hinner : 0 < inner ℝ (xRef - xAct) vRef) :
    0 < pathCorrection β δ xRef xAct vRef := by
  rw [pathCorrection_def]
  exact div_pos (mul_pos hβ hinner) (by linarith [norm_nonneg vRef])

/-- When `β > 0`, `δ > 0`, and the path-following error projects negatively onto the reference
velocity (the UAV is ahead of the reference point), `pathCorrection` is strictly negative. -/
theorem pathCorrection_neg {β δ : ℝ} {xRef xAct vRef : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β) (hδ : 0 < δ) (hinner : inner ℝ (xRef - xAct) vRef < 0) :
    pathCorrection β δ xRef xAct vRef < 0 := by
  rw [pathCorrection_def]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ hinner) (by linarith [norm_nonneg vRef])

/-- Upper bound `|α_i^k| ≤ β ‖x_{γ,i}(t_k) - x_i(t_k)‖` for `β ≥ 0` and `δ > 0`. -/
theorem abs_pathCorrection_le {β δ : ℝ} {xRef xAct vRef : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 ≤ β) (hδ : 0 < δ) :
    |pathCorrection β δ xRef xAct vRef| ≤ β * ‖xRef - xAct‖ := by
  rw [pathCorrection_def, abs_div, abs_mul, abs_of_nonneg hβ]
  have hden_pos : 0 < ‖vRef‖ + δ := by linarith [norm_nonneg vRef]
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc β * |inner ℝ (xRef - xAct) vRef|
      ≤ β * (‖xRef - xAct‖ * ‖vRef‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hβ
    _ ≤ β * ‖xRef - xAct‖ * (‖vRef‖ + δ) := by
        have h1 : 0 ≤ β * ‖xRef - xAct‖ := mul_nonneg hβ (norm_nonneg _)
        nlinarith

end VirtualTime

/-! ### 2. Finite-Horizon DMPC Objective, Constraints, and Corridor Variants -/

section FiniteHorizonMPC

/-- Admissibility predicate `(δ̇, u) ∈ A_i^k` enforcing velocity-deviation bounds across
`τ = 0, …, K` and acceleration-input bounds across `τ = 0, …, K - 1`. -/
def inAdmissibleSet {K : ℕ} (dδMin dδMax uMax : ℝ)
    (dδ : Fin (K + 1) → ℝ) (u : Fin K → ℝ) : Prop :=
  (∀ τ : Fin (K + 1), dδMin ≤ dδ τ ∧ dδ τ ≤ dδMax) ∧
    (∀ τ : Fin K, |u τ| ≤ uMax)

/-- Discrete-time double-integrator prediction dynamics over horizon `K` starting from initial
conditions `(δ0, dδ0)`. -/
def satisfiesHorizonDynamics {K : ℕ} (h δ0 dδ0 : ℝ)
    (δ : Fin (K + 1) → ℝ) (dδ : Fin (K + 1) → ℝ) (u : Fin K → ℝ) : Prop :=
  δ 0 = δ0 ∧ dδ 0 = dδ0 ∧
    (∀ τ : Fin K, δ τ.succ = δ τ.castSucc + h * dδ τ.castSucc + (h ^ 2 / 2) * u τ) ∧
    (∀ τ : Fin K, dδ τ.succ = dδ τ.castSucc + h * u τ)

/-- Synchronization cost component
`F_i^{cm}(δ_i^k, δ_{-i}^{k-1}) = |𝒩_{i,k}|⁻¹ ∑_{j ∈ 𝒩_{i,k}} ‖δ_i^k - δ_j^{k-1}‖_2^2`. -/
noncomputable def syncCost {N K : ℕ} (N_i : Finset (Fin N))
    (δ_i : Fin (K + 1) → ℝ) (δ_others : Fin N → Fin (K + 1) → ℝ) : ℝ :=
  (N_i.card : ℝ)⁻¹ * ∑ j ∈ N_i, ∑ τ : Fin (K + 1), (δ_i τ - δ_others j τ) ^ 2

/-- Local finite-horizon DMPC objective
`J_i(z_i^k, δ_{-i}^{k-1}) = w₁ F_i^{cm}(δ_i^k, δ_{-i}^{k-1}) + w₂ ‖δ̇_i^k‖_2^2 + w₃ ‖u_i^k‖_2^2`. -/
noncomputable def mpcCost {N K : ℕ} (w₁ w₂ w₃ : ℝ) (N_i : Finset (Fin N))
    (δ_i : Fin (K + 1) → ℝ) (dδ_i : Fin (K + 1) → ℝ) (u_i : Fin K → ℝ)
    (δ_others : Fin N → Fin (K + 1) → ℝ) : ℝ :=
  w₁ * syncCost N_i δ_i δ_others +
    w₂ * ∑ τ : Fin (K + 1), (dδ_i τ) ^ 2 +
    w₃ * ∑ τ : Fin K, (u_i τ) ^ 2

/-- Corridor active-window indicator `ℐ_{iτ}^k = 1[γ₁^* ≤ δ_{iτ}^k + t_k ≤ γ₂^*]`. -/
noncomputable def corridorIndicator (γ₁Star γ₂Star tk δ_iτ : ℝ) : ℝ :=
  by
    classical
    exact if γ₁Star ≤ δ_iτ + tk ∧ δ_iτ + tk ≤ γ₂Star then 1 else 0

/-- Predefined-priority corridor synchronization objective from Section V.B.1. -/
noncomputable def offlineOrderedSyncCost {N K : ℕ} (γ₁Star γ₂Star tk Δ : ℝ) (i : Fin N)
    (δ_i : Fin (K + 1) → ℝ) (δ_others : Fin N → Fin (K + 1) → ℝ) : ℝ :=
  ∑ τ : Fin K,
    let ind := corridorIndicator γ₁Star γ₂Star tk (δ_i τ.succ)
    (1 - ind) * ∑ j ∈ Finset.univ.erase i, (δ_i τ.succ - δ_others j τ.succ) ^ 2 +
      ind * ∑ j ∈ Finset.univ.erase i,
        (δ_i τ.succ - δ_others j τ.succ + ((i.val : ℝ) - (j.val : ℝ)) * Δ) ^ 2

/-- Autonomous game-theoretic competing corridor objective from Section V.B.2. -/
noncomputable def competingGameSyncCost {N K : ℕ} (γ₁Star γ₂Star tk : ℝ) (ψ : Fin N → ℝ)
    (i : Fin N) (δ_i : Fin (K + 1) → ℝ) (δ_others : Fin N → Fin (K + 1) → ℝ) : ℝ :=
  by
    classical
    exact ∑ τ : Fin K,
      let ind := corridorIndicator γ₁Star γ₂Star tk (δ_i τ.succ)
      (1 - ind) * ∑ j ∈ Finset.univ.erase i, (δ_i τ.succ - δ_others j τ.succ) ^ 2 +
        ind * ∑ j ∈ Finset.univ.erase i,
          ((max 0 (δ_others j τ.succ - δ_i τ.succ)) ^ 2 +
            (if δ_others j τ.succ - δ_i τ.succ = 0 then 1 else 0) * ψ i)

end FiniteHorizonMPC

/-! ### 3. Unconstrained K = 1 Quadratic Reduction and Unique Global Minimizer -/

section UnconstrainedK1

/-- Reduced one-variable quadratic cost `J̄_i(u_{i,0}^k)` obtained at horizon `K = 1` by
substituting the discrete-time double-integrator dynamics into `mpcCost`. -/
noncomputable def unconstrainedCostK1 {N : ℕ} (w₁ w₂ w₃ h : ℝ) (N_i : Finset (Fin N))
    (δPrev dδPrev α : ℝ) (δOthersPrev : Fin N → ℝ) (u : ℝ) : ℝ :=
  w₂ * (dδPrev + h * u) ^ 2 + w₃ * u ^ 2 +
    w₁ * (N_i.card : ℝ)⁻¹ *
      ∑ j ∈ N_i, (δPrev + h * dδPrev - α + (h ^ 2 / 2) * u - δOthersPrev j) ^ 2

/-- At prediction horizon `K = 1`, along any trajectory satisfying the one-step dynamics from
`(δPrev - α, dδPrev)`, `mpcCost` decomposes as `unconstrainedCostK1` plus a constant independent
of the control action `u 0`. -/
theorem mpcCost_horizonOne_eq_unconstrainedCostK1 {N : ℕ} (w₁ w₂ w₃ h : ℝ)
    (N_i : Finset (Fin N)) (δPrev dδPrev α : ℝ)
    (δ dδ : Fin 2 → ℝ) (u : Fin 1 → ℝ) (δOthers : Fin N → Fin 2 → ℝ)
    (hdyn : satisfiesHorizonDynamics h (δPrev - α) dδPrev δ dδ u) :
    mpcCost w₁ w₂ w₃ N_i δ dδ u δOthers =
      unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α (fun j ↦ δOthers j 1) (u 0) +
        (w₁ * (N_i.card : ℝ)⁻¹ * ∑ j ∈ N_i, ((δPrev - α) - δOthers j 0) ^ 2 +
          w₂ * dδPrev ^ 2) := by
  rcases hdyn with ⟨hδ0, hdδ0, hδ1, hdδ1⟩
  have hδ_succ : δ 1 = δPrev + h * dδPrev - α + (h ^ 2 / 2) * u 0 := by
    have hstep := hδ1 0
    change δ 1 = δ 0 + h * dδ 0 + (h ^ 2 / 2) * u 0 at hstep
    rw [hδ0, hdδ0] at hstep
    linarith
  have hdδ_succ : dδ 1 = dδPrev + h * u 0 := by
    have hstep := hdδ1 0
    change dδ 1 = dδ 0 + h * u 0 at hstep
    rw [hdδ0] at hstep
    exact hstep
  simp only [mpcCost, syncCost, unconstrainedCostK1, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, Fin.succ_zero_eq_one]
  rw [Finset.sum_add_distrib]
  simp only [hδ0, hdδ0, hδ_succ, hdδ_succ]
  ring

/-- Quadratic denominator `w₃ + w₂ h² + w₁ h⁴ / 4` of the unconstrained `K = 1` objective. -/
noncomputable def quadDenom (w₁ w₂ w₃ h : ℝ) : ℝ :=
  w₃ + w₂ * h ^ 2 + w₁ * (h ^ 4 / 4)

/-- Definitional expansion of `quadDenom`. -/
theorem quadDenom_def (w₁ w₂ w₃ h : ℝ) :
    quadDenom w₁ w₂ w₃ h = w₃ + w₂ * h ^ 2 + w₁ * (h ^ 4 / 4) :=
  rfl

/-- Synchronization/disturbance feedback gain
`a^h = w₁ h² / (2 (w₃ + w₂ h² + w₁ h⁴ / 4))`. -/
noncomputable def gainA (w₁ w₂ w₃ h : ℝ) : ℝ :=
  w₁ * h ^ 2 / (2 * quadDenom w₁ w₂ w₃ h)

/-- Definitional expansion of `gainA`. -/
theorem gainA_def (w₁ w₂ w₃ h : ℝ) :
    gainA w₁ w₂ w₃ h = w₁ * h ^ 2 / (2 * quadDenom w₁ w₂ w₃ h) :=
  rfl

/-- Rate-damping feedback gain
`b^h = (w₂ h + w₁ h³ / 2) / (w₃ + w₂ h² + w₁ h⁴ / 4)`. -/
noncomputable def gainB (w₁ w₂ w₃ h : ℝ) : ℝ :=
  (w₂ * h + w₁ * (h ^ 3 / 2)) / quadDenom w₁ w₂ w₃ h

/-- Definitional expansion of `gainB`. -/
theorem gainB_def (w₁ w₂ w₃ h : ℝ) :
    gainB w₁ w₂ w₃ h = (w₂ * h + w₁ * (h ^ 3 / 2)) / quadDenom w₁ w₂ w₃ h :=
  rfl

/-- Positivity of `quadDenom` whenever `w₁, w₂, w₃ > 0`. -/
theorem quadDenom_pos {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (h : ℝ) :
    0 < quadDenom w₁ w₂ w₃ h := by
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hh4 : 0 ≤ h ^ 4 := by
    have : h ^ 4 = (h ^ 2) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  rw [quadDenom]
  nlinarith

/-- Positivity of `gainA` whenever `w₁, w₂, w₃ > 0` and `h ≠ 0`. -/
theorem gainA_pos {w₁ w₂ w₃ h : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hh : h ≠ 0) :
    0 < gainA w₁ w₂ w₃ h := by
  rw [gainA]
  exact div_pos (mul_pos hw₁ (sq_pos_of_ne_zero hh))
    (mul_pos two_pos (quadDenom_pos hw₁ hw₂ hw₃ h))

/-- Positivity of `gainB` whenever `w₁, w₂, w₃ > 0` and `0 < h`. -/
theorem gainB_pos {w₁ w₂ w₃ h : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hh : 0 < h) :
    0 < gainB w₁ w₂ w₃ h := by
  rw [gainB]
  have hh3 : 0 < h ^ 3 := pow_pos hh 3
  exact div_pos (by nlinarith) (quadDenom_pos hw₁ hw₂ hw₃ h)

/-- Explicit unconstrained `K = 1` optimal control law
`u_{i,0}^k = -a^h |𝒩_i|⁻¹ ∑_{j ∈ 𝒩_i} (δ_{i,1}^{k-1} - δ_{j,1}^{k-1}) - b^h δ̇_{i,1}^{k-1} +
a^h α_i^k`. -/
noncomputable def unconstrainedControlLaw {N : ℕ} (w₁ w₂ w₃ h : ℝ) (N_i : Finset (Fin N))
    (δPrev dδPrev α : ℝ) (δOthersPrev : Fin N → ℝ) : ℝ :=
  -gainA w₁ w₂ w₃ h * ((N_i.card : ℝ)⁻¹ * ∑ j ∈ N_i, (δPrev - δOthersPrev j)) -
    gainB w₁ w₂ w₃ h * dδPrev + gainA w₁ w₂ w₃ h * α

/-- Definitional expansion of `unconstrainedControlLaw`. -/
theorem unconstrainedControlLaw_def {N : ℕ} (w₁ w₂ w₃ h : ℝ) (N_i : Finset (Fin N))
    (δPrev dδPrev α : ℝ) (δOthersPrev : Fin N → ℝ) :
    unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev =
      -gainA w₁ w₂ w₃ h * ((N_i.card : ℝ)⁻¹ * ∑ j ∈ N_i, (δPrev - δOthersPrev j)) -
        gainB w₁ w₂ w₃ h * dδPrev + gainA w₁ w₂ w₃ h * α :=
  rfl

/-- Completion-of-squares normal form of `unconstrainedCostK1` around `unconstrainedControlLaw`
whenever `N_i` is nonempty and `quadDenom w₁ w₂ w₃ h ≠ 0`. -/
theorem unconstrainedCostK1_eq_quad_normal_form {N : ℕ} {w₁ w₂ w₃ h : ℝ}
    {N_i : Finset (Fin N)} (hN_i : N_i.Nonempty) (hden : quadDenom w₁ w₂ w₃ h ≠ 0)
    (δPrev dδPrev α : ℝ) (δOthersPrev : Fin N → ℝ) (u : ℝ) :
    unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev u =
      quadDenom w₁ w₂ w₃ h *
        (u - unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev) ^ 2 +
        unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev
          (unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev) := by
  have hcard : (N_i.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hN_i).ne'
  have hsum_expand : ∀ x : ℝ,
      (∑ j ∈ N_i, (δPrev + h * dδPrev - α + (h ^ 2 / 2) * x - δOthersPrev j) ^ 2) =
        (∑ j ∈ N_i, (δPrev - δOthersPrev j) ^ 2) +
          2 * (h * dδPrev - α + (h ^ 2 / 2) * x) *
            (∑ j ∈ N_i, (δPrev - δOthersPrev j)) +
          (N_i.card : ℝ) * (h * dδPrev - α + (h ^ 2 / 2) * x) ^ 2 := by
    intro x
    have hterm : ∀ j ∈ N_i,
        (δPrev + h * dδPrev - α + (h ^ 2 / 2) * x - δOthersPrev j) ^ 2 =
          (δPrev - δOthersPrev j) ^ 2 +
            2 * (h * dδPrev - α + (h ^ 2 / 2) * x) * (δPrev - δOthersPrev j) +
            (h * dδPrev - α + (h ^ 2 / 2) * x) ^ 2 := by
      intro j _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  simp only [unconstrainedCostK1, unconstrainedControlLaw, hsum_expand]
  generalize (∑ j ∈ N_i, (δPrev - δOthersPrev j)) = S
  generalize (∑ j ∈ N_i, (δPrev - δOthersPrev j) ^ 2) = Q
  set C₂ : ℝ := quadDenom w₁ w₂ w₃ h
  set C₁ : ℝ := 2 * w₂ * dδPrev * h +
    w₁ * (N_i.card : ℝ)⁻¹ * (h ^ 2 * S + (N_i.card : ℝ) * h ^ 2 * (h * dδPrev - α))
  set C₀ : ℝ := w₂ * dδPrev ^ 2 +
    w₁ * (N_i.card : ℝ)⁻¹ *
      (Q + 2 * (h * dδPrev - α) * S + (N_i.card : ℝ) * (h * dδPrev - α) ^ 2)
  have hpoly : ∀ x : ℝ,
      w₂ * (dδPrev + h * x) ^ 2 + w₃ * x ^ 2 +
        w₁ * (N_i.card : ℝ)⁻¹ *
          (Q + 2 * (h * dδPrev - α + h ^ 2 / 2 * x) * S +
            (N_i.card : ℝ) * (h * dδPrev - α + h ^ 2 / 2 * x) ^ 2) =
      C₂ * x ^ 2 + C₁ * x + C₀ := by
    intro x
    simp only [C₂, C₁, C₀, quadDenom]
    field_simp [hcard]
    ring
  have hC₁ :
      C₁ = -2 * C₂ *
        (-gainA w₁ w₂ w₃ h * ((N_i.card : ℝ)⁻¹ * S) - gainB w₁ w₂ w₃ h * dδPrev +
          gainA w₁ w₂ w₃ h * α) := by
    simp only [C₁, C₂, gainA, gainB]
    dsimp only [C₂] at hden
    generalize quadDenom w₁ w₂ w₃ h = D at hden ⊢
    field_simp [hcard, hden]
    ring
  rw [hpoly u, hpoly]
  generalize (-gainA w₁ w₂ w₃ h * ((N_i.card : ℝ)⁻¹ * S) - gainB w₁ w₂ w₃ h * dδPrev +
    gainA w₁ w₂ w₃ h * α) = uStar at hC₁ ⊢
  rw [hC₁]
  ring

/-- Global optimality of `unconstrainedControlLaw` for `unconstrainedCostK1`. -/
theorem unconstrainedCostK1_minimizer {N : ℕ} {w₁ w₂ w₃ h : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    {N_i : Finset (Fin N)} (hN_i : N_i.Nonempty)
    (δPrev dδPrev α : ℝ) (δOthersPrev : Fin N → ℝ) (u : ℝ) :
    unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev
        (unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev) ≤
      unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev u := by
  have hden := quadDenom_pos hw₁ hw₂ hw₃ h
  rw [unconstrainedCostK1_eq_quad_normal_form hN_i hden.ne' δPrev dδPrev α δOthersPrev u]
  linarith [mul_nonneg hden.le (sq_nonneg
    (u - unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev))]

/-- Uniqueness of the global minimizer `unconstrainedControlLaw` of `unconstrainedCostK1`. -/
theorem unconstrainedCostK1_eq_min_iff {N : ℕ} {w₁ w₂ w₃ h : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    {N_i : Finset (Fin N)} (hN_i : N_i.Nonempty)
    (δPrev dδPrev α : ℝ) (δOthersPrev : Fin N → ℝ) (u : ℝ) :
    unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev u =
        unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev
          (unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev) ↔
      u = unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev := by
  have hden := quadDenom_pos hw₁ hw₂ hw₃ h
  rw [unconstrainedCostK1_eq_quad_normal_form hN_i hden.ne' δPrev dδPrev α δOthersPrev u]
  constructor
  · intro heq
    have hsq0 : quadDenom w₁ w₂ w₃ h *
        (u - unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev) ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.mp hsq0 with h0 | hsq
    · exact absurd h0 hden.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hu
    subst hu
    ring

/-- Strict convexity of `unconstrainedCostK1` on `ℝ` when `w₁, w₂, w₃ > 0` and `N_i` is
nonempty. -/
theorem strictConvexOn_unconstrainedCostK1 {N : ℕ} {w₁ w₂ w₃ h : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    {N_i : Finset (Fin N)} (hN_i : N_i.Nonempty)
    (δPrev dδPrev α : ℝ) (δOthersPrev : Fin N → ℝ) :
    StrictConvexOn ℝ Set.univ
      (unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev) := by
  have hden := quadDenom_pos hw₁ hw₂ hw₃ h
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  rw [unconstrainedCostK1_eq_quad_normal_form hN_i hden.ne'
      δPrev dδPrev α δOthersPrev (a • x + b • y),
    unconstrainedCostK1_eq_quad_normal_form hN_i hden.ne' δPrev dδPrev α δOthersPrev x,
    unconstrainedCostK1_eq_quad_normal_form hN_i hden.ne' δPrev dδPrev α δOthersPrev y]
  simp only [smul_eq_mul]
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
  generalize unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev = uStar
  generalize unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δOthersPrev uStar = minVal
  generalize quadDenom w₁ w₂ w₃ h = D at hden ⊢
  have hlagrange :
      (a + b) * (a * (x - uStar) ^ 2 + b * (y - uStar) ^ 2) -
        (a * x + b * y - (a + b) * uStar) ^ 2 = a * b * (x - y) ^ 2 := by
    ring
  rw [hab, one_mul, one_mul] at hlagrange
  have hlin :
      a * (D * (x - uStar) ^ 2 + minVal) + b * (D * (y - uStar) ^ 2 + minVal) -
        (D * (a * x + b * y - uStar) ^ 2 + minVal) =
      D * (a * (x - uStar) ^ 2 + b * (y - uStar) ^ 2 - (a * x + b * y - uStar) ^ 2) +
        (a + b - 1) * minVal := by
    ring
  rw [hab, sub_self, zero_mul, add_zero, hlagrange] at hlin
  have hpos : 0 < D * (a * b * (x - y) ^ 2) :=
    mul_pos hden (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hdiff))
  linarith

end UnconstrainedK1

/-! ### 4. Closed-Loop Network Dynamics and Modal Decoupling -/

section ClosedLoopModal

/-- Vectorized unconstrained `K = 1` control law
`U^k = -a^h D⁻¹ L Δ^{k-1} - b^h Δ̇^{k-1} + a^h α^k`. -/
noncomputable def unconstrainedControlVec {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δPrev dδPrev αk : Fin N → ℝ) : Fin N → ℝ :=
  -gainA w₁ w₂ w₃ h • (randomWalkLapMatrix G *ᵥ δPrev) -
    gainB w₁ w₂ w₃ h • dδPrev + gainA w₁ w₂ w₃ h • αk

/-- Componentwise agreement between `unconstrainedControlVec` and `unconstrainedControlLaw`. -/
theorem unconstrainedControlVec_apply {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δPrev dδPrev αk : Fin N → ℝ) (i : Fin N) :
    unconstrainedControlVec G w₁ w₂ w₃ h δPrev dδPrev αk i =
      unconstrainedControlLaw w₁ w₂ w₃ h (G.neighborFinset i)
        (δPrev i) (dδPrev i) (αk i) δPrev := by
  simp only [unconstrainedControlVec, unconstrainedControlLaw, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, randomWalkLapMatrix_mulVec_apply G,
    G.card_neighborFinset_eq_degree]

/-- Recursive closed-loop trajectory `k ↦ (Δ^k, Δ̇^k)` of the unconstrained `K = 1` DMPC
scheme starting from `(δ0, dδ0)`. -/
noncomputable def unconstrainedTraj {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) :
    ℕ → (Fin N → ℝ) × (Fin N → ℝ)
  | 0 => (δ0, dδ0)
  | k + 1 =>
    let prev := unconstrainedTraj G w₁ w₂ w₃ h δ0 dδ0 α k
    let uk := unconstrainedControlVec G w₁ w₂ w₃ h prev.1 prev.2 (α (k + 1))
    (prev.1 - α (k + 1) + h • prev.2 + (h ^ 2 / 2) • uk, prev.2 + h • uk)

/-- Predicted virtual-time deviation vector `Δ^k = [δ_{1,1}^k, …, δ_{N,1}^k]^T`. -/
noncomputable def unconstrainedDelta {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) : Fin N → ℝ :=
  (unconstrainedTraj G w₁ w₂ w₃ h δ0 dδ0 α k).1

/-- Predicted virtual-time rate deviation vector `Δ̇^k = [δ̇_{1,1}^k, …, δ̇_{N,1}^k]^T`. -/
noncomputable def unconstrainedRateDelta {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) : Fin N → ℝ :=
  (unconstrainedTraj G w₁ w₂ w₃ h δ0 dδ0 α k).2

/-- Control action `U^{k+1}` computed at step `k + 1` (`k ≥ 0`). -/
noncomputable def unconstrainedControl {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) : Fin N → ℝ :=
  unconstrainedControlVec G w₁ w₂ w₃ h
    (unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k)
    (unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k)
    (α (k + 1))

/-- Definitional expansion of `unconstrainedControl`. -/
theorem unconstrainedControl_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) :
    unconstrainedControl G w₁ w₂ w₃ h δ0 dδ0 α k =
      unconstrainedControlVec G w₁ w₂ w₃ h
        (unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k)
        (unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k)
        (α (k + 1)) :=
  rfl

/-- Current-step virtual-time deviation `δ_{i,0}^{k+1} = δ_{i,1}^k - α_i^{k+1}` at step `k + 1`. -/
noncomputable def unconstrainedStepDelta0 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) (i : Fin N) : ℝ :=
  unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k i - α (k + 1) i

/-- Definitional expansion of `unconstrainedStepDelta0`. -/
theorem unconstrainedStepDelta0_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) (i : Fin N) :
    unconstrainedStepDelta0 G w₁ w₂ w₃ h δ0 dδ0 α k i =
      unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k i - α (k + 1) i :=
  rfl

/-- Current-step virtual-time rate deviation `δ̇_{i,0}^{k+1} = δ̇_{i,1}^k` at step `k + 1`. -/
noncomputable def unconstrainedStepRate0 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) (i : Fin N) : ℝ :=
  unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k i

/-- Definitional expansion of `unconstrainedStepRate0`. -/
theorem unconstrainedStepRate0_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) (i : Fin N) :
    unconstrainedStepRate0 G w₁ w₂ w₃ h δ0 dδ0 α k i =
      unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k i :=
  rfl

@[simp, grind =]
theorem unconstrainedDelta_zero {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) :
    unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α 0 = δ0 :=
  rfl

@[simp, grind =]
theorem unconstrainedRateDelta_zero {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) :
    unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α 0 = dδ0 :=
  rfl

/-- Step recurrence for `unconstrainedDelta`. -/
theorem unconstrainedDelta_succ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) :
    unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) =
      unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k - α (k + 1) +
        h • unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k +
        (h ^ 2 / 2) • unconstrainedControl G w₁ w₂ w₃ h δ0 dδ0 α k :=
  rfl

/-- Step recurrence for `unconstrainedRateDelta`. -/
theorem unconstrainedRateDelta_succ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) :
    unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) =
      unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k +
        h • unconstrainedControl G w₁ w₂ w₃ h δ0 dδ0 α k :=
  rfl

/-- Modal virtual-time deviation coordinates `Δ̄^k = V⁻¹ Δ^k`. -/
noncomputable def modalDelta {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) : Fin N → ℝ :=
  randomWalkEigenmatrixInv G *ᵥ unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k

/-- Definitional expansion of `modalDelta`. -/
theorem modalDelta_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) :
    modalDelta G w₁ w₂ w₃ h δ0 dδ0 α k =
      randomWalkEigenmatrixInv G *ᵥ unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k :=
  rfl

/-- Modal virtual-time rate deviation coordinates `Δ̇̄^k = V⁻¹ Δ̇^k`. -/
noncomputable def modalRateDelta {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) : Fin N → ℝ :=
  randomWalkEigenmatrixInv G *ᵥ unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k

/-- Definitional expansion of `modalRateDelta`. -/
theorem modalRateDelta_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) :
    modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k =
      randomWalkEigenmatrixInv G *ᵥ unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k :=
  rfl

/-- Modal disturbance coordinates `ᾱ^k = V⁻¹ α^k`. -/
noncomputable def modalAlpha {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : ℕ → Fin N → ℝ) (k : ℕ) : Fin N → ℝ :=
  randomWalkEigenmatrixInv G *ᵥ α k

/-- Definitional expansion of `modalAlpha`. -/
theorem modalAlpha_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : ℕ → Fin N → ℝ) (k : ℕ) :
    modalAlpha G α k = randomWalkEigenmatrixInv G *ᵥ α k :=
  rfl

/-- Decoupled `2 × 2` mode transition matrix
`Q_i^h = [[1 - (h²/2) a^h λ_i, h - (h²/2) b^h], [-h a^h λ_i, 1 - h b^h]]`. -/
noncomputable def modeMatrix (w₁ w₂ w₃ lam h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then
      if c = 0 then 1 - (h ^ 2 / 2) * gainA w₁ w₂ w₃ h * lam
      else h - (h ^ 2 / 2) * gainB w₁ w₂ w₃ h
    else
      if c = 0 then -h * gainA w₁ w₂ w₃ h * lam
      else 1 - h * gainB w₁ w₂ w₃ h

@[simp, grind =]
theorem modeMatrix_apply_zero_zero (w₁ w₂ w₃ lam h : ℝ) :
    modeMatrix w₁ w₂ w₃ lam h 0 0 = 1 - (h ^ 2 / 2) * gainA w₁ w₂ w₃ h * lam :=
  rfl

@[simp, grind =]
theorem modeMatrix_apply_zero_one (w₁ w₂ w₃ lam h : ℝ) :
    modeMatrix w₁ w₂ w₃ lam h 0 1 = h - (h ^ 2 / 2) * gainB w₁ w₂ w₃ h :=
  rfl

@[simp, grind =]
theorem modeMatrix_apply_one_zero (w₁ w₂ w₃ lam h : ℝ) :
    modeMatrix w₁ w₂ w₃ lam h 1 0 = -h * gainA w₁ w₂ w₃ h * lam :=
  rfl

@[simp, grind =]
theorem modeMatrix_apply_one_one (w₁ w₂ w₃ lam h : ℝ) :
    modeMatrix w₁ w₂ w₃ lam h 1 1 = 1 - h * gainB w₁ w₂ w₃ h :=
  rfl

/-- Disturbance input vector `B^h = [(a^h h²)/2 - 1, a^h h]^T` for each `2 × 2` mode. -/
noncomputable def disturbanceVec (w₁ w₂ w₃ h : ℝ) : Fin 2 → ℝ :=
  fun r ↦ if r = 0 then gainA w₁ w₂ w₃ h * (h ^ 2 / 2) - 1 else gainA w₁ w₂ w₃ h * h

/-- Two-dimensional modal state `[δ̄_{s,1}^k, δ̇̄_{s,1}^k]^T` of mode `s : Fin N` at step `k`. -/
noncomputable def modalState {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) (s : Fin N) :
    Fin 2 → ℝ :=
  fun r ↦ if r = 0 then modalDelta G w₁ w₂ w₃ h δ0 dδ0 α k s
    else modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k s

@[simp, grind =]
theorem modalState_apply_zero {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) (s : Fin N) :
    modalState G w₁ w₂ w₃ h δ0 dδ0 α k s 0 = modalDelta G w₁ w₂ w₃ h δ0 dδ0 α k s :=
  rfl

@[simp, grind =]
theorem modalState_apply_one {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (k : ℕ) (s : Fin N) :
    modalState G w₁ w₂ w₃ h δ0 dδ0 α k s 1 = modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k s :=
  rfl

private lemma eigenmatrixInv_mulVec_randomWalkLapMatrix {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hN : 2 ≤ N) (hG : G.Connected) (x : Fin N → ℝ) (s : Fin N) :
    (randomWalkEigenmatrixInv G *ᵥ (randomWalkLapMatrix G *ᵥ x)) s =
      randomWalkEigenvalues G s * (randomWalkEigenmatrixInv G *ᵥ x) s := by
  have hmul :
      randomWalkEigenmatrixInv G * randomWalkLapMatrix G =
        Matrix.diagonal (randomWalkEigenvalues G) * randomWalkEigenmatrixInv G := by
    calc randomWalkEigenmatrixInv G * randomWalkLapMatrix G
        = (randomWalkEigenmatrixInv G * randomWalkLapMatrix G * randomWalkEigenmatrix G) *
            randomWalkEigenmatrixInv G := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, randomWalkEigenmatrix_mul_inv G hN hG,
            Matrix.mul_one]
      _ = Matrix.diagonal (randomWalkEigenvalues G) * randomWalkEigenmatrixInv G := by
          rw [eigenmatrixInv_mul_randomWalkLapMatrix_mul_eigenmatrix G hN hG]
  have hvec :
      randomWalkEigenmatrixInv G *ᵥ (randomWalkLapMatrix G *ᵥ x) =
        (Matrix.diagonal (randomWalkEigenvalues G) * randomWalkEigenmatrixInv G) *ᵥ x := by
    rw [Matrix.mulVec_mulVec, hmul]
  rw [hvec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- One-step decoupled `2 × 2` recurrence for mode `s : Fin N`:
`[δ̄_{s,1}^{k+1}, δ̇̄_{s,1}^{k+1}]^T = Q_s^h [δ̄_{s,1}^k, δ̇̄_{s,1}^k]^T + ᾱ_s^{k+1} B^h`. -/
theorem modalState_succ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hG : G.Connected) (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ)
    (α : ℕ → Fin N → ℝ) (k : ℕ) (s : Fin N) :
    modalState G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) s =
      modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h *ᵥ
        modalState G w₁ w₂ w₃ h δ0 dδ0 α k s +
        modalAlpha G α (k + 1) s • disturbanceVec w₁ w₂ w₃ h := by
  ext r
  fin_cases r
  · simp only [modalState, modalDelta, modalRateDelta, modalAlpha, unconstrainedDelta_succ,
      unconstrainedControl, unconstrainedControlVec, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      eigenmatrixInv_mulVec_randomWalkLapMatrix G hN hG]
    simp only [modalState, modalDelta, modalRateDelta, modeMatrix, disturbanceVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.isValue,
      one_ne_zero]
    ring
  · simp only [modalState, modalDelta, modalRateDelta, modalAlpha, unconstrainedRateDelta_succ,
      unconstrainedControl, unconstrainedControlVec, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      eigenmatrixInv_mulVec_randomWalkLapMatrix G hN hG]
    simp only [modalState, modalDelta, modalRateDelta, modeMatrix, disturbanceVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, one_ne_zero, ↓reduceIte, Fin.mk_one,
      Fin.isValue]
    ring

/-- Explicit variation-of-constants closed form for each decoupled `2 × 2` mode:
`x_s^k = (Q_s^h)^k x_s^0 + ∑_{m=0}^{k-1} ᾱ_s^{m+1} (Q_s^h)^{k-1-m} B^h`. -/
theorem modalState_eq_pow_add_sum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hG : G.Connected) (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ)
    (α : ℕ → Fin N → ℝ) (k : ℕ) (s : Fin N) :
    modalState G w₁ w₂ w₃ h δ0 dδ0 α k s =
      (modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h ^ k) *ᵥ
        modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s +
        ∑ m ∈ Finset.range k,
          modalAlpha G α (m + 1) s •
            ((modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h ^ (k - 1 - m)) *ᵥ
              disturbanceVec w₁ w₂ w₃ h) := by
  induction k with
  | zero =>
    simp [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [modalState_succ G hN hG, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ' (modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h) k, Matrix.mulVec_sum,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec,
      add_assoc]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < k := Finset.mem_range.mp hm
    have hexp : k - 1 - m + 1 = k - m := by omega
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← pow_succ' (modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h) (k - 1 - m), hexp]

end ClosedLoopModal

end Papers.arxiv_2603_24748
