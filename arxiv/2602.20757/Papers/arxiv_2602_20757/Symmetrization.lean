module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.FluxDerivatives
public import Papers.arxiv_2602_20757.PrimConsMetric
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Variable Inversion, Hessian Positivity, and Godunov Symmetrization

Formalization of the GLM-CGL entropy variable inversion `U(V)`, the positive-definite entropy
Hessian `dV/dU` and inverse `dU/dV`, the non-symmetry of conservative flux Jacobians
`∂f_d/∂V`, and the Godunov-GLM symmetrization identity for `symJacX` and `symJacY`
(`cas-sc-main.tex:484-560`) under standard Lean axioms.

## Main declarations

* Entropy-variable domain and inverse: `IsEntropyVarDomain`, `consFromEntropyVar`,
  `entropyVar_mem_domain`, `consFromEntropyVar_mem_isPositiveState`,
  `consFromEntropyVar_entropyVar`, `entropyVar_consFromEntropyVar`.
* Entropy Hessian and inverse: `hessEntropyU`, `dUdV`, `hessEntropyU_eq_fderiv`,
  `hessEntropyU_mul_dUdV`, `dUdV_mul_hessEntropyU`, `dUdV_isSymm`, `dUdV_posDef`,
  `hessEntropyU_isSymm`, `hessEntropyU_posDef`.
* Conservative vs symmetrized flux Jacobians: `consFluxJacX`, `consFluxJacY`,
  `consFluxJacX_mulVec_eq`, `consFluxJacY_mulVec_eq`, `dFluxXdV`, `dFluxYdV`,
  `dFluxXdV_not_isSymm`, `dFluxYdV_not_isSymm`, `symJacX`, `symJacY`,
  `symJacX_mul_dUdV_isSymm`, `symJacY_mul_dUdV_isSymm`, `symJacX_eq_consFluxJacX_add`,
  `symJacY_eq_consFluxJacY_add`.

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 3.3 (`\label{sec:sym}`, `\eqref{eq:glm_cgl_con_part}`, `\eqref{eq:glm_cgl_mhd}`).
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Matrix Topology

private lemma matrix_eq_of_mulVec {A B : Matrix (Fin 10) (Fin 10) ℝ}
    (h : ∀ v : Fin 10 → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have hij := congrArg (fun f ↦ f i) (h (Pi.single j 1))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

private lemma fin10_val_3 : ((3 : Fin 10) : ℕ) = 3 := rfl
private lemma fin10_val_4 : ((4 : Fin 10) : ℕ) = 4 := rfl
private lemma fin10_val_5 : ((5 : Fin 10) : ℕ) = 5 := rfl
private lemma fin10_val_6 : ((6 : Fin 10) : ℕ) = 6 := rfl
private lemma fin10_val_7 : ((7 : Fin 10) : ℕ) = 7 := rfl
private lemma fin10_val_8 : ((8 : Fin 10) : ℕ) = 8 := rfl
private lemma fin10_val_9 : ((9 : Fin 10) : ℕ) = 9 := rfl

section EntropyVarInversion

/-- Open physical domain of entropy variables `V`: `V 5 < 0` and `-V 4 - V 5 / 2 > 0`. -/
def IsEntropyVarDomain (V : Fin 10 → ℝ) : Prop :=
  V 5 < 0 ∧ 0 < -V 4 - V 5 / 2

theorem isEntropyVarDomain_def (V : Fin 10 → ℝ) :
    IsEntropyVarDomain V = (V 5 < 0 ∧ 0 < -V 4 - V 5 / 2) := by rfl

@[simp] theorem isEntropyVarDomain_iff {V : Fin 10 → ℝ} :
    IsEntropyVarDomain V ↔ V 5 < 0 ∧ 0 < -V 4 - V 5 / 2 := by exact Iff.rfl

/-- Inverse map `U(V)` recovering conservative state variables from entropy variables `V`. -/
noncomputable def consFromEntropyVar (V : Fin 10 → ℝ) : Fin 10 → ℝ :=
  let bp := -V 5 / 2
  let ba := -V 4 - V 5 / 2
  let vx_ := -V 1 / V 5
  let vy_ := -V 2 / V 5
  let vz_ := -V 3 / V 5
  let vs := vx_ ^ 2 + vy_ ^ 2 + vz_ ^ 2
  let bx := -V 6 / V 5
  let by_ := -V 7 / V 5
  let bz := -V 8 / V 5
  let psi_ := -V 9 / V 5
  let s := 5 - V 0 - bp * vs
  let rho_ := Real.exp (-(s + Real.log ba + 2 * Real.log bp) / 2)
  let pq := rho_ / ba
  let pp := rho_ / bp
  let E := (1 / 2 : ℝ) * rho_ * vs + (1 / 2 : ℝ) * (bx ^ 2 + by_ ^ 2 + bz ^ 2) +
    (1 / 2 : ℝ) * pq + pp + (1 / 2 : ℝ) * psi_ ^ 2
  fun i ↦
    match i.1 with
    | 0 => rho_
    | 1 => rho_ * vx_
    | 2 => rho_ * vy_
    | 3 => rho_ * vz_
    | 4 => pq
    | 5 => E
    | 6 => bx
    | 7 => by_
    | 8 => bz
    | _ => psi_

theorem consFromEntropyVar_def (V : Fin 10 → ℝ) :
    consFromEntropyVar V =
      let bp := -V 5 / 2
      let ba := -V 4 - V 5 / 2
      let vx_ := -V 1 / V 5
      let vy_ := -V 2 / V 5
      let vz_ := -V 3 / V 5
      let vs := vx_ ^ 2 + vy_ ^ 2 + vz_ ^ 2
      let bx := -V 6 / V 5
      let by_ := -V 7 / V 5
      let bz := -V 8 / V 5
      let psi_ := -V 9 / V 5
      let s := 5 - V 0 - bp * vs
      let rho_ := Real.exp (-(s + Real.log ba + 2 * Real.log bp) / 2)
      let pq := rho_ / ba
      let pp := rho_ / bp
      let E := (1 / 2 : ℝ) * rho_ * vs + (1 / 2 : ℝ) * (bx ^ 2 + by_ ^ 2 + bz ^ 2) +
        (1 / 2 : ℝ) * pq + pp + (1 / 2 : ℝ) * psi_ ^ 2
      fun i ↦
        match i.1 with
        | 0 => rho_
        | 1 => rho_ * vx_
        | 2 => rho_ * vy_
        | 3 => rho_ * vz_
        | 4 => pq
        | 5 => E
        | 6 => bx
        | 7 => by_
        | 8 => bz
        | _ => psi_ := by rfl

@[simp] theorem consFromEntropyVar_apply (V : Fin 10 → ℝ) (i : Fin 10) :
    consFromEntropyVar V i =
      let bp := -V 5 / 2
      let ba := -V 4 - V 5 / 2
      let vx_ := -V 1 / V 5
      let vy_ := -V 2 / V 5
      let vz_ := -V 3 / V 5
      let vs := vx_ ^ 2 + vy_ ^ 2 + vz_ ^ 2
      let bx := -V 6 / V 5
      let by_ := -V 7 / V 5
      let bz := -V 8 / V 5
      let psi_ := -V 9 / V 5
      let s := 5 - V 0 - bp * vs
      let rho_ := Real.exp (-(s + Real.log ba + 2 * Real.log bp) / 2)
      let pq := rho_ / ba
      let pp := rho_ / bp
      let E := (1 / 2 : ℝ) * rho_ * vs + (1 / 2 : ℝ) * (bx ^ 2 + by_ ^ 2 + bz ^ 2) +
        (1 / 2 : ℝ) * pq + pp + (1 / 2 : ℝ) * psi_ ^ 2
      match i.1 with
      | 0 => rho_
      | 1 => rho_ * vx_
      | 2 => rho_ * vy_
      | 3 => rho_ * vz_
      | 4 => pq
      | 5 => E
      | 6 => bx
      | 7 => by_
      | 8 => bz
      | _ => psi_ := by rfl

private lemma pPerp_consFromEntropyVar (V : Fin 10 → ℝ) :
    pPerp (consFromEntropyVar V) =
      let bp := -V 5 / 2
      let ba := -V 4 - V 5 / 2
      let vs := (-V 1 / V 5) ^ 2 + (-V 2 / V 5) ^ 2 + (-V 3 / V 5) ^ 2
      let s := 5 - V 0 - bp * vs
      Real.exp (-(s + Real.log ba + 2 * Real.log bp) / 2) / bp := by
  rw [pPerp_apply]
  simp only [consFromEntropyVar_apply, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
    fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]
  set rho_ := Real.exp _
  have hrho0 : rho_ ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hrho0]
  ring

/-- The entropy variable map sends `IsPositiveState` into `IsEntropyVarDomain`. -/
theorem entropyVar_mem_domain {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    IsEntropyVarDomain (entropyVar U) := by
  obtain ⟨hρ, h4, hp⟩ := isPositiveState_iff.mp hU
  rw [isEntropyVarDomain_iff, entropyVar_five, entropyVar_four, betaPerp_apply, betaPar_apply]
  refine ⟨?_, ?_⟩
  · have h : 0 < U 0 / pPerp U := div_pos hρ hp
    linarith
  · have h : 0 < U 0 / U 4 := div_pos hρ h4
    linarith

/-- The inverse map `consFromEntropyVar` maps `IsEntropyVarDomain` into `IsPositiveState`. -/
theorem consFromEntropyVar_mem_isPositiveState {V : Fin 10 → ℝ} (hV : IsEntropyVarDomain V) :
    IsPositiveState (consFromEntropyVar V) := by
  obtain ⟨hV5, hba⟩ := isEntropyVarDomain_iff.mp hV
  have hbp : 0 < -V 5 / 2 := by linarith
  rw [isPositiveState_iff, pPerp_consFromEntropyVar]
  refine ⟨?_, ?_, ?_⟩
  · rw [consFromEntropyVar_apply]
    exact Real.exp_pos _
  · rw [consFromEntropyVar_apply]
    exact div_pos (Real.exp_pos _) hba
  · exact div_pos (Real.exp_pos _) hbp

/-- Left-inverse identity `consFromEntropyVar (entropyVar U) = U` on `IsPositiveState`. -/
theorem consFromEntropyVar_entropyVar {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    consFromEntropyVar (entropyVar U) = U := by
  obtain ⟨hρ, h4, hp⟩ := isPositiveState_iff.mp hU
  have hρ0 : U 0 ≠ 0 := hρ.ne'
  have h40 : U 4 ≠ 0 := h4.ne'
  have hp0 : pPerp U ≠ 0 := hp.ne'
  have hbp : -entropyVar U 5 / 2 = U 0 / pPerp U := by
    rw [entropyVar_five, betaPerp_apply]; ring
  have hba : -entropyVar U 4 - entropyVar U 5 / 2 = U 0 / U 4 := by
    rw [entropyVar_four, entropyVar_five, betaPar_apply, betaPerp_apply]; ring
  have hvx : -entropyVar U 1 / entropyVar U 5 = vx U := by
    rw [entropyVar_one, entropyVar_five, betaPerp_apply]
    field_simp [hρ0, hp0]
  have hvy : -entropyVar U 2 / entropyVar U 5 = vy U := by
    rw [entropyVar_two, entropyVar_five, betaPerp_apply]
    field_simp [hρ0, hp0]
  have hvz : -entropyVar U 3 / entropyVar U 5 = vz U := by
    rw [entropyVar_three, entropyVar_five, betaPerp_apply]
    field_simp [hρ0, hp0]
  have hbx : -entropyVar U 6 / entropyVar U 5 = U 6 := by
    rw [entropyVar_six, entropyVar_five, betaPerp_apply]
    field_simp [hρ0, hp0]
  have hby : -entropyVar U 7 / entropyVar U 5 = U 7 := by
    rw [entropyVar_seven, entropyVar_five, betaPerp_apply]
    field_simp [hρ0, hp0]
  have hbz : -entropyVar U 8 / entropyVar U 5 = U 8 := by
    rw [entropyVar_eight, entropyVar_five, betaPerp_apply]
    field_simp [hρ0, hp0]
  have hpsi : -entropyVar U 9 / entropyVar U 5 = U 9 := by
    rw [entropyVar_nine, entropyVar_five, betaPerp_apply]
    field_simp [hρ0, hp0]
  have hvs : vx U ^ 2 + vy U ^ 2 + vz U ^ 2 = velSq U := by
    rw [velSq_apply, vx_apply, vy_apply, vz_apply]
  have hs : 5 - entropyVar U 0 - U 0 / pPerp U * velSq U = specificEntropy U := by
    rw [entropyVar_zero, betaPerp_apply]; ring
  have hlog_s :
      specificEntropy U = Real.log (U 4) + 2 * Real.log (pPerp U) - 5 * Real.log (U 0) := by
    rw [specificEntropy_apply,
      Real.log_div (mul_pos h4 (pow_pos hp 2)).ne' (pow_pos hρ 5).ne',
      Real.log_mul h40 (pow_pos hp 2).ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  have hrho_exp :
      Real.exp
          (-(specificEntropy U + Real.log (U 0 / U 4) + 2 * Real.log (U 0 / pPerp U)) / 2) =
        U 0 := by
    rw [hlog_s, Real.log_div hρ0 h40, Real.log_div hρ0 hp0]
    have harg :
        -((Real.log (U 4) + 2 * Real.log (pPerp U) - 5 * Real.log (U 0) +
            (Real.log (U 0) - Real.log (U 4)) + 2 * (Real.log (U 0) - Real.log (pPerp U))) /
            2) =
          Real.log (U 0) := by ring
    rw [neg_div, harg, Real.exp_log hρ]
  ext i
  rw [consFromEntropyVar_apply]
  dsimp only
  rw [hbp, hba, hvx, hvy, hvz, hbx, hby, hbz, hpsi, hvs, hs, hrho_exp]
  fin_cases i
  · rfl
  · change U 0 * vx U = U 1; rw [vx_apply]; field_simp [hρ0]
  · change U 0 * vy U = U 2; rw [vy_apply]; field_simp [hρ0]
  · change U 0 * vz U = U 3; rw [vz_apply]; field_simp [hρ0]
  · change U 0 / (U 0 / U 4) = U 4; field_simp [hρ0]
  · change 1 / 2 * U 0 * velSq U + 1 / 2 * (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2) +
      1 / 2 * (U 0 / (U 0 / U 4)) + U 0 / (U 0 / pPerp U) + 1 / 2 * U 9 ^ 2 = U 5
    rw [pPerp_apply, velSq_apply]
    field_simp [hρ0]
    ring
  · rfl
  · rfl
  · rfl
  · rfl

/-- Right-inverse identity `entropyVar (consFromEntropyVar V) = V` on `IsEntropyVarDomain`. -/
theorem entropyVar_consFromEntropyVar {V : Fin 10 → ℝ} (hV : IsEntropyVarDomain V) :
    entropyVar (consFromEntropyVar V) = V := by
  obtain ⟨hV5, hba⟩ := isEntropyVarDomain_iff.mp hV
  have hV50 : V 5 ≠ 0 := hV5.ne
  have hbp : 0 < -V 5 / 2 := by linarith
  have hU : IsPositiveState (consFromEntropyVar V) :=
    consFromEntropyVar_mem_isPositiveState hV
  obtain ⟨hρ, h4, hp⟩ := isPositiveState_iff.mp hU
  set bp := -V 5 / 2
  set ba := -V 4 - V 5 / 2
  set vx_ := -V 1 / V 5
  set vy_ := -V 2 / V 5
  set vz_ := -V 3 / V 5
  set vs := vx_ ^ 2 + vy_ ^ 2 + vz_ ^ 2
  set s := 5 - V 0 - bp * vs
  set rho_ := Real.exp (-(s + Real.log ba + 2 * Real.log bp) / 2)
  have hrho_eq : consFromEntropyVar V 0 = rho_ := rfl
  have hrho_pos : 0 < rho_ := Real.exp_pos _
  have hrho_ne : rho_ ≠ 0 := hrho_pos.ne'
  have hvx : vx (consFromEntropyVar V) = vx_ := by
    rw [vx_apply, consFromEntropyVar_apply, consFromEntropyVar_apply]
    dsimp only
    exact mul_div_cancel_left₀ vx_ hrho_ne
  have hvy : vy (consFromEntropyVar V) = vy_ := by
    rw [vy_apply, consFromEntropyVar_apply, consFromEntropyVar_apply]
    dsimp only
    exact mul_div_cancel_left₀ vy_ hrho_ne
  have hvz : vz (consFromEntropyVar V) = vz_ := by
    rw [vz_apply, consFromEntropyVar_apply, consFromEntropyVar_apply]
    dsimp only
    exact mul_div_cancel_left₀ vz_ hrho_ne
  have hvelSq : velSq (consFromEntropyVar V) = vs := by
    rw [velSq_apply, ← vx_apply, ← vy_apply, ← vz_apply, hvx, hvy, hvz]
  have hpp_eq : pPerp (consFromEntropyVar V) = rho_ / bp := pPerp_consFromEntropyVar V
  have h4_eq : consFromEntropyVar V 4 = rho_ / ba := rfl
  have hbp_eq : betaPerp (consFromEntropyVar V) = bp := by
    rw [betaPerp_apply, hrho_eq, hpp_eq]
    field_simp [hrho_ne, hbp.ne']
  have hba_eq : betaPar (consFromEntropyVar V) = ba := by
    rw [betaPar_apply, hrho_eq, h4_eq]
    field_simp [hrho_ne, hba.ne']
  have hs_eq : specificEntropy (consFromEntropyVar V) = s := by
    rw [specificEntropy_apply,
      Real.log_div (mul_pos h4 (pow_pos hp 2)).ne' (pow_pos hρ 5).ne',
      Real.log_mul h4.ne' (pow_pos hp 2).ne', Real.log_pow, Real.log_pow,
      hrho_eq, h4_eq, hpp_eq, Real.log_div hrho_ne hba.ne', Real.log_div hrho_ne hbp.ne']
    have hlog_rho : Real.log rho_ = -(s + Real.log ba + 2 * Real.log bp) / 2 := Real.log_exp _
    push_cast
    rw [hlog_rho]
    ring
  ext i
  fin_cases i
  · change entropyVar (consFromEntropyVar V) 0 = V 0
    rw [entropyVar_zero, hs_eq, hbp_eq, hvelSq]
    dsimp only [s]; ring
  · change entropyVar (consFromEntropyVar V) 1 = V 1
    rw [entropyVar_one, hbp_eq, hvx]
    dsimp only [bp, vx_]; field_simp [hV50]
  · change entropyVar (consFromEntropyVar V) 2 = V 2
    rw [entropyVar_two, hbp_eq, hvy]
    dsimp only [bp, vy_]; field_simp [hV50]
  · change entropyVar (consFromEntropyVar V) 3 = V 3
    rw [entropyVar_three, hbp_eq, hvz]
    dsimp only [bp, vz_]; field_simp [hV50]
  · change entropyVar (consFromEntropyVar V) 4 = V 4
    rw [entropyVar_four, hba_eq, hbp_eq]
    dsimp only [ba, bp]; ring
  · change entropyVar (consFromEntropyVar V) 5 = V 5
    rw [entropyVar_five, hbp_eq]
    dsimp only [bp]; ring
  · change entropyVar (consFromEntropyVar V) 6 = V 6
    rw [entropyVar_six, hbp_eq, show consFromEntropyVar V 6 = -V 6 / V 5 from rfl]
    dsimp only [bp]
    rw [show 2 * (-V 5 / 2) * (-V 6 / V 5) = V 5 * (V 6 / V 5) by ring]
    exact mul_div_cancel₀ _ hV50
  · change entropyVar (consFromEntropyVar V) 7 = V 7
    rw [entropyVar_seven, hbp_eq, show consFromEntropyVar V 7 = -V 7 / V 5 from rfl]
    dsimp only [bp]
    rw [show 2 * (-V 5 / 2) * (-V 7 / V 5) = V 5 * (V 7 / V 5) by ring]
    exact mul_div_cancel₀ _ hV50
  · change entropyVar (consFromEntropyVar V) 8 = V 8
    rw [entropyVar_eight, hbp_eq, show consFromEntropyVar V 8 = -V 8 / V 5 from rfl]
    dsimp only [bp]
    rw [show 2 * (-V 5 / 2) * (-V 8 / V 5) = V 5 * (V 8 / V 5) by ring]
    exact mul_div_cancel₀ _ hV50
  · change entropyVar (consFromEntropyVar V) 9 = V 9
    rw [entropyVar_nine, hbp_eq, show consFromEntropyVar V 9 = -V 9 / V 5 from rfl]
    dsimp only [bp]
    rw [show 2 * (-V 5 / 2) * (-V 9 / V 5) = V 5 * (V 9 / V 5) by ring]
    exact mul_div_cancel₀ _ hV50

end EntropyVarInversion

section EntropyHessian

/-- Entropy Hessian `dV/dU = (dV/dw)(dw/dU)` on conservative states. -/
noncomputable def hessEntropyU (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  dVdW U * dWdU U

theorem hessEntropyU_def (U : Fin 10 → ℝ) : hessEntropyU U = dVdW U * dWdU U := by rfl

@[simp] theorem hessEntropyU_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    hessEntropyU U i j = (dVdW U * dWdU U) i j := by rfl

/-- Inverse entropy Hessian `dU/dV = (dU/dw) M (dU/dw)^T`. -/
noncomputable def dUdV (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  dUdW U * primSymmMetric U * (dUdW U)ᵀ

theorem dUdV_def (U : Fin 10 → ℝ) :
    dUdV U = dUdW U * primSymmMetric U * (dUdW U)ᵀ := by rfl

@[simp] theorem dUdV_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    dUdV U i j = (dUdW U * primSymmMetric U * (dUdW U)ᵀ) i j := by rfl

/-- The Fréchet derivative of `entropyVar` at `U` is given by `hessEntropyU U`. -/
theorem hessEntropyU_eq_fderiv {U : Fin 10 → ℝ} (hU : IsPositiveState U) (v : Fin 10 → ℝ) :
    fderiv ℝ entropyVar U v = hessEntropyU U *ᵥ v := by
  rw [hessEntropyU_def]
  exact fderiv_entropyVar_matrix hU v

/-- Right-inverse identity `(dV/dU)(dU/dV) = I` on `IsPositiveState`. -/
theorem hessEntropyU_mul_dUdV {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    hessEntropyU U * dUdV U = 1 := by
  have hρ : U 0 ≠ 0 := (isPositiveState_iff.mp hU).1.ne'
  calc
    hessEntropyU U * dUdV U
        = dVdW U * (dWdU U * dUdW U) * primSymmMetric U * (dUdW U)ᵀ := by
          rw [hessEntropyU_def, dUdV_def]
          simp only [Matrix.mul_assoc]
    _ = dVdW U * primSymmMetric U * (dUdW U)ᵀ := by
          rw [dWdU_mul_dUdW hρ, Matrix.mul_one]
    _ = 1 := dVdW_mul_primSymmMetric_mul_dUdW_transpose hU

/-- Left-inverse identity `(dU/dV)(dV/dU) = I` on `IsPositiveState`. -/
theorem dUdV_mul_hessEntropyU {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    dUdV U * hessEntropyU U = 1 := by
  have hρ : U 0 ≠ 0 := (isPositiveState_iff.mp hU).1.ne'
  calc
    dUdV U * hessEntropyU U
        = dUdW U * (primSymmMetric U * (dUdW U)ᵀ * dVdW U) * dWdU U := by
          rw [dUdV_def, hessEntropyU_def]
          simp only [Matrix.mul_assoc]
    _ = dUdW U * dWdU U := by
          rw [primSymmMetric_mul_dUdW_transpose_mul_dVdW hU, Matrix.mul_one]
    _ = 1 := dUdW_mul_dWdU hρ

/-- Symmetry of `dU/dV`. -/
theorem dUdV_isSymm (U : Fin 10 → ℝ) : (dUdV U).IsSymm := by
  rw [Matrix.IsSymm, dUdV_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (primSymmMetric_isSymm U).eq, Matrix.mul_assoc]

/-- Positive definiteness of `dU/dV` on `IsPositiveState`. -/
theorem dUdV_posDef {U : Fin 10 → ℝ} (hU : IsPositiveState U) : (dUdV U).PosDef := by
  have hρ : U 0 ≠ 0 := (isPositiveState_iff.mp hU).1.ne'
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (dUdV_isSymm U) fun x hx ↦ ?_
  set y : Fin 10 → ℝ := (dUdW U)ᵀ *ᵥ x
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    have hy' : (dUdW U)ᵀ *ᵥ x = 0 := hy0
    calc
      x = ((dUdW U * dWdU U)ᵀ) *ᵥ x := by
            rw [dUdW_mul_dWdU hρ, Matrix.transpose_one, Matrix.one_mulVec]
      _ = (dWdU U)ᵀ *ᵥ ((dUdW U)ᵀ *ᵥ x) := by
            rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy', Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ (dUdV U *ᵥ x) = star y ⬝ᵥ (primSymmMetric U *ᵥ y) := by
    rw [dUdV_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, star_trivial, star_trivial,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hquad]
  exact (primSymmMetric_posDef hU).dotProduct_mulVec_pos hy

/-- Symmetry of `hessEntropyU` on `IsPositiveState`. -/
theorem hessEntropyU_isSymm {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    (hessEntropyU U).IsSymm := by
  have htr : (hessEntropyU U)ᵀ * dUdV U = 1 := by
    calc
      (hessEntropyU U)ᵀ * dUdV U
          = (hessEntropyU U)ᵀ * (dUdV U)ᵀ := by rw [(dUdV_isSymm U).eq]
      _ = (dUdV U * hessEntropyU U)ᵀ := by rw [← Matrix.transpose_mul]
      _ = 1 := by rw [dUdV_mul_hessEntropyU hU, Matrix.transpose_one]
  rw [Matrix.IsSymm]
  calc
    (hessEntropyU U)ᵀ
        = (hessEntropyU U)ᵀ * (dUdV U * hessEntropyU U) := by
          rw [dUdV_mul_hessEntropyU hU, Matrix.mul_one]
    _ = ((hessEntropyU U)ᵀ * dUdV U) * hessEntropyU U := by
          rw [Matrix.mul_assoc]
    _ = hessEntropyU U := by rw [htr, Matrix.one_mul]

/-- Positive definiteness of `hessEntropyU` on `IsPositiveState`. -/
theorem hessEntropyU_posDef {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    (hessEntropyU U).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hessEntropyU_isSymm hU) fun x hx ↦ ?_
  set y : Fin 10 → ℝ := hessEntropyU U *ᵥ x
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    calc
      x = (dUdV U * hessEntropyU U) *ᵥ x := by
            rw [dUdV_mul_hessEntropyU hU, Matrix.one_mulVec]
      _ = dUdV U *ᵥ y := by rw [← Matrix.mulVec_mulVec]
      _ = dUdV U *ᵥ 0 := by rw [hy0]
      _ = 0 := Matrix.mulVec_zero _
  have hquad : star x ⬝ᵥ (hessEntropyU U *ᵥ x) = star y ⬝ᵥ (dUdV U *ᵥ y) := by
    calc
      star x ⬝ᵥ (hessEntropyU U *ᵥ x)
          = x ⬝ᵥ y := by rw [star_trivial]
      _ = ((dUdV U * hessEntropyU U) *ᵥ x) ⬝ᵥ y := by
            rw [dUdV_mul_hessEntropyU hU, Matrix.one_mulVec]
      _ = (dUdV U *ᵥ y) ⬝ᵥ y := by rw [← Matrix.mulVec_mulVec]
      _ = star y ⬝ᵥ (dUdV U *ᵥ y) := by rw [star_trivial, dotProduct_comm]
  rw [hquad]
  exact (dUdV_posDef hU).dotProduct_mulVec_pos hy

end EntropyHessian

section FluxSymmetrization

/-- Conservative flux Jacobian matrix `∂f_x/∂U` matching `fluxXDerivCLM`. -/
noncomputable def consFluxJacX (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 1 => 1 | _ => 0
    | 1 => match j.1 with
      | 0 => velSq U / 2 - vx U ^ 2 | 1 => vx U | 2 => -vy U | 3 => -vz U
      | 4 => -(1 / 2) | 5 => 1 | 6 => -2 * U 6 | 9 => -U 9 | _ => 0
    | 2 => match j.1 with
      | 0 => -(vx U * vy U) | 1 => vy U | 2 => vx U | 6 => -U 7 | 7 => -U 6 | _ => 0
    | 3 => match j.1 with
      | 0 => -(vx U * vz U) | 1 => vz U | 3 => vx U | 6 => -U 8 | 8 => -U 6 | _ => 0
    | 4 => match j.1 with
      | 0 => -(U 4 * vx U / U 0) | 1 => U 4 / U 0 | 4 => vx U | _ => 0
    | 5 =>
      let H := cglEnergy U + pPerp U + magSq U / 2
      match j.1 with
      | 0 => vx U * (velSq U / 2 - H / U 0) + U 6 * vDotB U / U 0
      | 1 => H / U 0 - vx U ^ 2 - U 6 ^ 2 / U 0
      | 2 => -(vx U * vy U) - U 6 * U 7 / U 0
      | 3 => -(vx U * vz U) - U 6 * U 8 / U 0
      | 4 => -(vx U / 2) | 5 => 2 * vx U
      | 6 => -vDotB U - U 6 * vx U + ch * U 9
      | 7 => -(U 6 * vy U) | 8 => -(U 6 * vz U)
      | 9 => -2 * vx U * U 9 + ch * U 6 | _ => 0
    | 6 => match j.1 with | 9 => ch | _ => 0
    | 7 => match j.1 with
      | 0 => -(vx U * U 7 - vy U * U 6) / U 0 | 1 => U 7 / U 0 | 2 => -(U 6 / U 0)
      | 6 => -vy U | 7 => vx U | _ => 0
    | 8 => match j.1 with
      | 0 => -(vx U * U 8 - vz U * U 6) / U 0 | 1 => U 8 / U 0 | 3 => -(U 6 / U 0)
      | 6 => -vz U | 8 => vx U | _ => 0
    | _ => match j.1 with | 6 => ch | _ => 0

theorem consFluxJacX_def (ch : ℝ) (U : Fin 10 → ℝ) :
    consFluxJacX ch U = Matrix.of fun i j ↦
      match i.1 with
      | 0 => match j.1 with | 1 => 1 | _ => 0
      | 1 => match j.1 with
        | 0 => velSq U / 2 - vx U ^ 2 | 1 => vx U | 2 => -vy U | 3 => -vz U
        | 4 => -(1 / 2) | 5 => 1 | 6 => -2 * U 6 | 9 => -U 9 | _ => 0
      | 2 => match j.1 with
        | 0 => -(vx U * vy U) | 1 => vy U | 2 => vx U | 6 => -U 7 | 7 => -U 6 | _ => 0
      | 3 => match j.1 with
        | 0 => -(vx U * vz U) | 1 => vz U | 3 => vx U | 6 => -U 8 | 8 => -U 6 | _ => 0
      | 4 => match j.1 with
        | 0 => -(U 4 * vx U / U 0) | 1 => U 4 / U 0 | 4 => vx U | _ => 0
      | 5 =>
        let H := cglEnergy U + pPerp U + magSq U / 2
        match j.1 with
        | 0 => vx U * (velSq U / 2 - H / U 0) + U 6 * vDotB U / U 0
        | 1 => H / U 0 - vx U ^ 2 - U 6 ^ 2 / U 0
        | 2 => -(vx U * vy U) - U 6 * U 7 / U 0
        | 3 => -(vx U * vz U) - U 6 * U 8 / U 0
        | 4 => -(vx U / 2) | 5 => 2 * vx U
        | 6 => -vDotB U - U 6 * vx U + ch * U 9
        | 7 => -(U 6 * vy U) | 8 => -(U 6 * vz U)
        | 9 => -2 * vx U * U 9 + ch * U 6 | _ => 0
      | 6 => match j.1 with | 9 => ch | _ => 0
      | 7 => match j.1 with
        | 0 => -(vx U * U 7 - vy U * U 6) / U 0 | 1 => U 7 / U 0 | 2 => -(U 6 / U 0)
        | 6 => -vy U | 7 => vx U | _ => 0
      | 8 => match j.1 with
        | 0 => -(vx U * U 8 - vz U * U 6) / U 0 | 1 => U 8 / U 0 | 3 => -(U 6 / U 0)
        | 6 => -vz U | 8 => vx U | _ => 0
      | _ => match j.1 with | 6 => ch | _ => 0 := by rfl

@[simp] theorem consFluxJacX_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    consFluxJacX ch U i j =
      match i.1 with
      | 0 => match j.1 with | 1 => 1 | _ => 0
      | 1 => match j.1 with
        | 0 => velSq U / 2 - vx U ^ 2 | 1 => vx U | 2 => -vy U | 3 => -vz U
        | 4 => -(1 / 2) | 5 => 1 | 6 => -2 * U 6 | 9 => -U 9 | _ => 0
      | 2 => match j.1 with
        | 0 => -(vx U * vy U) | 1 => vy U | 2 => vx U | 6 => -U 7 | 7 => -U 6 | _ => 0
      | 3 => match j.1 with
        | 0 => -(vx U * vz U) | 1 => vz U | 3 => vx U | 6 => -U 8 | 8 => -U 6 | _ => 0
      | 4 => match j.1 with
        | 0 => -(U 4 * vx U / U 0) | 1 => U 4 / U 0 | 4 => vx U | _ => 0
      | 5 =>
        let H := cglEnergy U + pPerp U + magSq U / 2
        match j.1 with
        | 0 => vx U * (velSq U / 2 - H / U 0) + U 6 * vDotB U / U 0
        | 1 => H / U 0 - vx U ^ 2 - U 6 ^ 2 / U 0
        | 2 => -(vx U * vy U) - U 6 * U 7 / U 0
        | 3 => -(vx U * vz U) - U 6 * U 8 / U 0
        | 4 => -(vx U / 2) | 5 => 2 * vx U
        | 6 => -vDotB U - U 6 * vx U + ch * U 9
        | 7 => -(U 6 * vy U) | 8 => -(U 6 * vz U)
        | 9 => -2 * vx U * U 9 + ch * U 6 | _ => 0
      | 6 => match j.1 with | 9 => ch | _ => 0
      | 7 => match j.1 with
        | 0 => -(vx U * U 7 - vy U * U 6) / U 0 | 1 => U 7 / U 0 | 2 => -(U 6 / U 0)
        | 6 => -vy U | 7 => vx U | _ => 0
      | 8 => match j.1 with
        | 0 => -(vx U * U 8 - vz U * U 6) / U 0 | 1 => U 8 / U 0 | 3 => -(U 6 / U 0)
        | 6 => -vz U | 8 => vx U | _ => 0
      | _ => match j.1 with | 6 => ch | _ => 0 := by rfl

/-- Conservative flux Jacobian matrix `∂f_y/∂U` matching `fluxYDerivCLM`. -/
noncomputable def consFluxJacY (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 2 => 1 | _ => 0
    | 1 => match j.1 with
      | 0 => -(vy U * vx U) | 1 => vy U | 2 => vx U | 6 => -U 7 | 7 => -U 6 | _ => 0
    | 2 => match j.1 with
      | 0 => velSq U / 2 - vy U ^ 2 | 1 => -vx U | 2 => vy U | 3 => -vz U
      | 4 => -(1 / 2) | 5 => 1 | 7 => -2 * U 7 | 9 => -U 9 | _ => 0
    | 3 => match j.1 with
      | 0 => -(vy U * vz U) | 2 => vz U | 3 => vy U | 7 => -U 8 | 8 => -U 7 | _ => 0
    | 4 => match j.1 with
      | 0 => -(U 4 * vy U / U 0) | 2 => U 4 / U 0 | 4 => vy U | _ => 0
    | 5 =>
      let H := cglEnergy U + pPerp U + magSq U / 2
      match j.1 with
      | 0 => vy U * (velSq U / 2 - H / U 0) + U 7 * vDotB U / U 0
      | 1 => -(vy U * vx U) - U 7 * U 6 / U 0
      | 2 => H / U 0 - vy U ^ 2 - U 7 ^ 2 / U 0
      | 3 => -(vy U * vz U) - U 7 * U 8 / U 0
      | 4 => -(vy U / 2) | 5 => 2 * vy U
      | 6 => -(U 7 * vx U)
      | 7 => -vDotB U - U 7 * vy U + ch * U 9
      | 8 => -(U 7 * vz U)
      | 9 => -2 * vy U * U 9 + ch * U 7 | _ => 0
    | 6 => match j.1 with
      | 0 => -(vy U * U 6 - vx U * U 7) / U 0 | 1 => -(U 7 / U 0) | 2 => U 6 / U 0
      | 6 => vy U | 7 => -vx U | _ => 0
    | 7 => match j.1 with | 9 => ch | _ => 0
    | 8 => match j.1 with
      | 0 => -(vy U * U 8 - vz U * U 7) / U 0 | 2 => U 8 / U 0 | 3 => -(U 7 / U 0)
      | 7 => -vz U | 8 => vy U | _ => 0
    | _ => match j.1 with | 7 => ch | _ => 0

theorem consFluxJacY_def (ch : ℝ) (U : Fin 10 → ℝ) :
    consFluxJacY ch U = Matrix.of fun i j ↦
      match i.1 with
      | 0 => match j.1 with | 2 => 1 | _ => 0
      | 1 => match j.1 with
        | 0 => -(vy U * vx U) | 1 => vy U | 2 => vx U | 6 => -U 7 | 7 => -U 6 | _ => 0
      | 2 => match j.1 with
        | 0 => velSq U / 2 - vy U ^ 2 | 1 => -vx U | 2 => vy U | 3 => -vz U
        | 4 => -(1 / 2) | 5 => 1 | 7 => -2 * U 7 | 9 => -U 9 | _ => 0
      | 3 => match j.1 with
        | 0 => -(vy U * vz U) | 2 => vz U | 3 => vy U | 7 => -U 8 | 8 => -U 7 | _ => 0
      | 4 => match j.1 with
        | 0 => -(U 4 * vy U / U 0) | 2 => U 4 / U 0 | 4 => vy U | _ => 0
      | 5 =>
        let H := cglEnergy U + pPerp U + magSq U / 2
        match j.1 with
        | 0 => vy U * (velSq U / 2 - H / U 0) + U 7 * vDotB U / U 0
        | 1 => -(vy U * vx U) - U 7 * U 6 / U 0
        | 2 => H / U 0 - vy U ^ 2 - U 7 ^ 2 / U 0
        | 3 => -(vy U * vz U) - U 7 * U 8 / U 0
        | 4 => -(vy U / 2) | 5 => 2 * vy U
        | 6 => -(U 7 * vx U)
        | 7 => -vDotB U - U 7 * vy U + ch * U 9
        | 8 => -(U 7 * vz U)
        | 9 => -2 * vy U * U 9 + ch * U 7 | _ => 0
      | 6 => match j.1 with
        | 0 => -(vy U * U 6 - vx U * U 7) / U 0 | 1 => -(U 7 / U 0) | 2 => U 6 / U 0
        | 6 => vy U | 7 => -vx U | _ => 0
      | 7 => match j.1 with | 9 => ch | _ => 0
      | 8 => match j.1 with
        | 0 => -(vy U * U 8 - vz U * U 7) / U 0 | 2 => U 8 / U 0 | 3 => -(U 7 / U 0)
        | 7 => -vz U | 8 => vy U | _ => 0
      | _ => match j.1 with | 7 => ch | _ => 0 := by rfl

@[simp] theorem consFluxJacY_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    consFluxJacY ch U i j =
      match i.1 with
      | 0 => match j.1 with | 2 => 1 | _ => 0
      | 1 => match j.1 with
        | 0 => -(vy U * vx U) | 1 => vy U | 2 => vx U | 6 => -U 7 | 7 => -U 6 | _ => 0
      | 2 => match j.1 with
        | 0 => velSq U / 2 - vy U ^ 2 | 1 => -vx U | 2 => vy U | 3 => -vz U
        | 4 => -(1 / 2) | 5 => 1 | 7 => -2 * U 7 | 9 => -U 9 | _ => 0
      | 3 => match j.1 with
        | 0 => -(vy U * vz U) | 2 => vz U | 3 => vy U | 7 => -U 8 | 8 => -U 7 | _ => 0
      | 4 => match j.1 with
        | 0 => -(U 4 * vy U / U 0) | 2 => U 4 / U 0 | 4 => vy U | _ => 0
      | 5 =>
        let H := cglEnergy U + pPerp U + magSq U / 2
        match j.1 with
        | 0 => vy U * (velSq U / 2 - H / U 0) + U 7 * vDotB U / U 0
        | 1 => -(vy U * vx U) - U 7 * U 6 / U 0
        | 2 => H / U 0 - vy U ^ 2 - U 7 ^ 2 / U 0
        | 3 => -(vy U * vz U) - U 7 * U 8 / U 0
        | 4 => -(vy U / 2) | 5 => 2 * vy U
        | 6 => -(U 7 * vx U)
        | 7 => -vDotB U - U 7 * vy U + ch * U 9
        | 8 => -(U 7 * vz U)
        | 9 => -2 * vy U * U 9 + ch * U 7 | _ => 0
      | 6 => match j.1 with
        | 0 => -(vy U * U 6 - vx U * U 7) / U 0 | 1 => -(U 7 / U 0) | 2 => U 6 / U 0
        | 6 => vy U | 7 => -vx U | _ => 0
      | 7 => match j.1 with | 9 => ch | _ => 0
      | 8 => match j.1 with
        | 0 => -(vy U * U 8 - vz U * U 7) / U 0 | 2 => U 8 / U 0 | 3 => -(U 7 / U 0)
        | 7 => -vz U | 8 => vy U | _ => 0
      | _ => match j.1 with | 7 => ch | _ => 0 := by rfl

private lemma consFluxJacX_mulVec_zero_rho (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 = 0)
    (v : Fin 10 → ℝ) : consFluxJacX ch U *ᵥ v = fluxXDerivCLM ch U v := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, consFluxJacX_apply,
      fluxXDerivCLM_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9,
      pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
      pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
      vx_apply, vy_apply, vz_apply, velSq_apply, vDotB_apply, hρ, div_zero] <;>
    norm_num <;> ring

private lemma consFluxJacX_mulVec_nonzero_rho (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0)
    (v : Fin 10 → ℝ) : consFluxJacX ch U *ᵥ v = fluxXDerivCLM ch U v := by
  set H := cglEnergy U + pPerp U + magSq U / 2
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, consFluxJacX_apply,
      fluxXDerivCLM_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9,
      pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
      pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
      vx_apply, vy_apply, vz_apply, velSq_apply, vDotB_apply] <;>
    norm_num <;> field_simp [hρ] <;> ring

/-- Action of `consFluxJacX` matches `fluxXDerivCLM`. -/
theorem consFluxJacX_mulVec_eq (ch : ℝ) (U v : Fin 10 → ℝ) :
    consFluxJacX ch U *ᵥ v = fluxXDerivCLM ch U v := by
  by_cases hρ : U 0 = 0
  · exact consFluxJacX_mulVec_zero_rho ch hρ v
  · exact consFluxJacX_mulVec_nonzero_rho ch hρ v

private lemma consFluxJacY_mulVec_zero_rho (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 = 0)
    (v : Fin 10 → ℝ) : consFluxJacY ch U *ᵥ v = fluxYDerivCLM ch U v := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, consFluxJacY_apply,
      fluxYDerivCLM_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9,
      pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
      pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
      vx_apply, vy_apply, vz_apply, velSq_apply, vDotB_apply, hρ, div_zero] <;>
    norm_num <;> ring

private lemma consFluxJacY_mulVec_nonzero_rho (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0)
    (v : Fin 10 → ℝ) : consFluxJacY ch U *ᵥ v = fluxYDerivCLM ch U v := by
  set H := cglEnergy U + pPerp U + magSq U / 2
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, consFluxJacY_apply,
      fluxYDerivCLM_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9,
      pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
      pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
      vx_apply, vy_apply, vz_apply, velSq_apply, vDotB_apply] <;>
    norm_num <;> field_simp [hρ] <;> ring

/-- Action of `consFluxJacY` matches `fluxYDerivCLM`. -/
theorem consFluxJacY_mulVec_eq (ch : ℝ) (U v : Fin 10 → ℝ) :
    consFluxJacY ch U *ᵥ v = fluxYDerivCLM ch U v := by
  by_cases hρ : U 0 = 0
  · exact consFluxJacY_mulVec_zero_rho ch hρ v
  · exact consFluxJacY_mulVec_nonzero_rho ch hρ v

/-- Conservative `x`-flux Jacobian with respect to entropy variables `∂f_x/∂V`. -/
noncomputable def dFluxXdV (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  consFluxJacX ch U * dUdV U

theorem dFluxXdV_def (ch : ℝ) (U : Fin 10 → ℝ) :
    dFluxXdV ch U = consFluxJacX ch U * dUdV U := by rfl

@[simp] theorem dFluxXdV_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    dFluxXdV ch U i j = (consFluxJacX ch U * dUdV U) i j := by rfl

/-- Conservative `y`-flux Jacobian with respect to entropy variables `∂f_y/∂V`. -/
noncomputable def dFluxYdV (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  consFluxJacY ch U * dUdV U

theorem dFluxYdV_def (ch : ℝ) (U : Fin 10 → ℝ) :
    dFluxYdV ch U = consFluxJacY ch U * dUdV U := by rfl

@[simp] theorem dFluxYdV_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    dFluxYdV ch U i j = (consFluxJacY ch U * dUdV U) i j := by rfl

/-- Godunov-GLM symmetrized `x`-direction Jacobian `dU/dw · A_x^w · dw/dU`. -/
noncomputable def symJacX (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  dUdW U * primJacX ch U * dWdU U

theorem symJacX_def (ch : ℝ) (U : Fin 10 → ℝ) :
    symJacX ch U = dUdW U * primJacX ch U * dWdU U := by rfl

@[simp] theorem symJacX_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    symJacX ch U i j = (dUdW U * primJacX ch U * dWdU U) i j := by rfl

/-- Godunov-GLM symmetrized `y`-direction Jacobian `dU/dw · A_y^w · dw/dU`. -/
noncomputable def symJacY (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  dUdW U * primJacY ch U * dWdU U

theorem symJacY_def (ch : ℝ) (U : Fin 10 → ℝ) :
    symJacY ch U = dUdW U * primJacY ch U * dWdU U := by rfl

@[simp] theorem symJacY_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    symJacY ch U i j = (dUdW U * primJacY ch U * dWdU U) i j := by rfl

/-- Symmetry of `(symJacX ch U) * dUdV U` whenever `U 0 ≠ 0`. -/
theorem symJacX_mul_dUdV_isSymm (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    (symJacX ch U * dUdV U).IsSymm := by
  have hmid :
      dWdU U * (dUdW U * primSymmMetric U * (dUdW U)ᵀ) = primSymmMetric U * (dUdW U)ᵀ := by
    rw [Matrix.mul_assoc (dUdW U), ← Matrix.mul_assoc (dWdU U) (dUdW U),
      dWdU_mul_dUdW hρ, Matrix.one_mul]
  have hfac :
      symJacX ch U * dUdV U =
        dUdW U * (primJacX ch U * primSymmMetric U) * (dUdW U)ᵀ := by
    rw [symJacX_def, dUdV_def, Matrix.mul_assoc, Matrix.mul_assoc, hmid]
    simp only [Matrix.mul_assoc]
  rw [Matrix.IsSymm, hfac, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (primJacX_mul_primSymmMetric_isSymm ch hρ).eq, ← Matrix.mul_assoc]

/-- Symmetry of `(symJacY ch U) * dUdV U` whenever `U 0 ≠ 0`. -/
theorem symJacY_mul_dUdV_isSymm (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    (symJacY ch U * dUdV U).IsSymm := by
  have hmid :
      dWdU U * (dUdW U * primSymmMetric U * (dUdW U)ᵀ) = primSymmMetric U * (dUdW U)ᵀ := by
    rw [Matrix.mul_assoc (dUdW U), ← Matrix.mul_assoc (dWdU U) (dUdW U),
      dWdU_mul_dUdW hρ, Matrix.one_mul]
  have hfac :
      symJacY ch U * dUdV U =
        dUdW U * (primJacY ch U * primSymmMetric U) * (dUdW U)ᵀ := by
    rw [symJacY_def, dUdV_def, Matrix.mul_assoc, Matrix.mul_assoc, hmid]
    simp only [Matrix.mul_assoc]
  rw [Matrix.IsSymm, hfac, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (primJacY_mul_primSymmMetric_isSymm ch hρ).eq, ← Matrix.mul_assoc]

private lemma mulVec_col6 (a v : Fin 10 → ℝ) :
    Matrix.of (fun i j : Fin 10 ↦ if j.1 = 6 then a i else 0) *ᵥ v = fun i ↦ a i * v 6 := by
  ext i
  simp [Matrix.mulVec, dotProduct, sum_fin10]

private lemma mulVec_col7 (a v : Fin 10 → ℝ) :
    Matrix.of (fun i j : Fin 10 ↦ if j.1 = 7 then a i else 0) *ᵥ v = fun i ↦ a i * v 7 := by
  ext i
  simp [Matrix.mulVec, dotProduct, sum_fin10]

private lemma mulVec_col9 (a v : Fin 10 → ℝ) :
    Matrix.of (fun i j : Fin 10 ↦ if j.1 = 9 then a i else 0) *ᵥ v = fun i ↦ a i * v 9 := by
  ext i
  simp [Matrix.mulVec, dotProduct, sum_fin10]

/-- Godunov-GLM decomposition in `x`:
`symJacX = ∂f_x/∂U + Φ'(V) ⊗ e_6 + Υ_x ⊗ e_9`. -/
theorem symJacX_eq_consFluxJacX_add {ch : ℝ} {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    symJacX ch U =
      consFluxJacX ch U +
        Matrix.of (fun i j ↦ if j.1 = 6 then phiDerivAt U i else 0) +
        Matrix.of (fun i j ↦ if j.1 = 9 then upsilonX U i else 0) := by
  refine matrix_eq_of_mulVec fun v ↦ ?_
  rw [symJacX_def, Matrix.add_mulVec, Matrix.add_mulVec, consFluxJacX_mulVec_eq,
    mulVec_col6, mulVec_col9, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dWdU_mulVec, primJacX_mulVec, dUdW_mulVec]
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Pi.add_apply, fluxXDerivCLM_apply, phiDerivAt_apply, upsilonX_apply,
      dotProduct, sum_fin10, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4,
      fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9,
      pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
      pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
      cglEnergy_eq, totalEnergy_sub_half_psi_sq, velSq_apply, magSq_apply, vDotB_apply,
      vx_apply, vy_apply, vz_apply] <;>
    norm_num <;> field_simp [hρ] <;> ring

/-- Godunov-GLM decomposition in `y`:
`symJacY = ∂f_y/∂U + Φ'(V) ⊗ e_7 + Υ_y ⊗ e_9`. -/
theorem symJacY_eq_consFluxJacY_add {ch : ℝ} {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    symJacY ch U =
      consFluxJacY ch U +
        Matrix.of (fun i j ↦ if j.1 = 7 then phiDerivAt U i else 0) +
        Matrix.of (fun i j ↦ if j.1 = 9 then upsilonY U i else 0) := by
  refine matrix_eq_of_mulVec fun v ↦ ?_
  rw [symJacY_def, Matrix.add_mulVec, Matrix.add_mulVec, consFluxJacY_mulVec_eq,
    mulVec_col7, mulVec_col9, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dWdU_mulVec, primJacY_mulVec, dUdW_mulVec]
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Pi.add_apply, fluxYDerivCLM_apply, phiDerivAt_apply, upsilonY_apply,
      dotProduct, sum_fin10, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4,
      fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9,
      pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
      pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
      cglEnergy_eq, totalEnergy_sub_half_psi_sq, velSq_apply, magSq_apply, vDotB_apply,
      vx_apply, vy_apply, vz_apply] <;>
    norm_num <;> field_simp [hρ] <;> ring

private def nonSymmWitness : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 4
  | 5 => 8 | 6 => 2 | 7 => 2 | 8 => 0 | _ => 0

private lemma nonSymmWitness_isKatoRegime3 : IsKatoRegime3 nonSymmWitness := by
  rw [isKatoRegime3_iff, isAdmissibleDomain_iff, isPositiveState_iff]
  have hpp : pPerp nonSymmWitness = 1 := by
    rw [pPerp_apply]
    simp only [nonSymmWitness]
    norm_num
  have hmag : magSq nonSymmWitness = 8 := by
    rw [magSq_apply]
    simp only [nonSymmWitness]
    norm_num
  have hpmin : pMin nonSymmWitness = 1 / 30 := by
    rw [pMin_apply, hpp, hmag]
    norm_num
  have hpmax : pMax nonSymmWitness = 9 := by
    rw [pMax_apply, hpp, hmag]
    norm_num
  simp only [nonSymmWitness, hpp, hpmin, hpmax]
  norm_num

private lemma matrix_entry_eq_mulVec_single (A : Matrix (Fin 10) (Fin 10) ℝ) (a b : Fin 10) :
    A a b = (A *ᵥ Pi.single b 1) a := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma rankOne_col_mul_apply (c : Fin 10 → ℝ) (m : ℕ) (k : Fin 10) (hk : k.1 = m)
    (A : Matrix (Fin 10) (Fin 10) ℝ) (a b : Fin 10) :
    (Matrix.of (fun i j : Fin 10 ↦ if j.1 = m then c i else 0) * A) a b = c a * A k b := by
  subst hk
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp
  · intro x _ hx
    have hx' : x.1 ≠ k.1 := fun h ↦ hx (Fin.ext h)
    simp [hx']
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma nonSymmWitness_dUdV_entry (a b : Fin 10) :
    dUdV nonSymmWitness a b =
      (dUdW nonSymmWitness *ᵥ
        (primSymmMetric nonSymmWitness *ᵥ
          ((dUdW nonSymmWitness)ᵀ *ᵥ Pi.single b 1))) a := by
  rw [matrix_entry_eq_mulVec_single (dUdV nonSymmWitness) a b, dUdV_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

private lemma nonSymmWitness_dUdV_entries :
    dUdV nonSymmWitness 6 1 = 0 ∧ dUdV nonSymmWitness 6 6 = 1 / 2 ∧
      dUdV nonSymmWitness 7 2 = 0 ∧ dUdV nonSymmWitness 7 7 = 1 / 2 ∧
      dUdV nonSymmWitness 9 1 = 0 ∧ dUdV nonSymmWitness 9 2 = 0 ∧
      dUdV nonSymmWitness 9 6 = 0 ∧ dUdV nonSymmWitness 9 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [nonSymmWitness_dUdV_entry, dUdW_transpose_mulVec, primSymmMetric_mulVec, dUdW_mulVec]
    simp [nonSymmWitness]
  all_goals norm_num

/-- Non-symmetry of the conservative `x`-flux Jacobian `∂f_x/∂V` on `IsKatoRegime3`. -/
theorem dFluxXdV_not_isSymm (ch : ℝ) :
    ∃ U : Fin 10 → ℝ, IsKatoRegime3 U ∧ ¬ (dFluxXdV ch U).IsSymm := by
  refine ⟨nonSymmWitness, nonSymmWitness_isKatoRegime3, fun hsym ↦ ?_⟩
  have hρ : nonSymmWitness 0 ≠ 0 := by simp [nonSymmWitness]
  have h16_cons : dFluxXdV ch nonSymmWitness 6 1 = dFluxXdV ch nonSymmWitness 1 6 :=
    congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 1 6) hsym.eq
  have h16_sym :
      (symJacX ch nonSymmWitness * dUdV nonSymmWitness) 6 1 =
        (symJacX ch nonSymmWitness * dUdV nonSymmWitness) 1 6 :=
    congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 1 6)
      (symJacX_mul_dUdV_isSymm ch hρ).eq
  have hdecomp :
      symJacX ch nonSymmWitness * dUdV nonSymmWitness =
        dFluxXdV ch nonSymmWitness +
          Matrix.of (fun i j : Fin 10 ↦ if j.1 = 6 then phiDerivAt nonSymmWitness i else 0) *
            dUdV nonSymmWitness +
          Matrix.of (fun i j : Fin 10 ↦ if j.1 = 9 then upsilonX nonSymmWitness i else 0) *
            dUdV nonSymmWitness := by
    rw [symJacX_eq_consFluxJacX_add hρ, Matrix.add_mul, Matrix.add_mul, dFluxXdV_def]
  obtain ⟨hd61, hd66, _, _, hd91, _, hd96, _⟩ := nonSymmWitness_dUdV_entries
  have hphi1 : phiDerivAt nonSymmWitness 1 = 2 := by simp [phiDerivAt_apply, nonSymmWitness]
  have hphi6 : phiDerivAt nonSymmWitness 6 = 1 := by
    simp [phiDerivAt_apply, vx_apply, nonSymmWitness]
  have hups1 : upsilonX nonSymmWitness 1 = 0 := by simp [upsilonX_apply]
  have hups6 : upsilonX nonSymmWitness 6 = 0 := by simp [upsilonX_apply]
  have hL := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 1 6) hdecomp
  have hR := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 6 1) hdecomp
  simp only [Matrix.add_apply] at hL hR
  rw [rankOne_col_mul_apply (phiDerivAt nonSymmWitness) 6 6 rfl,
    rankOne_col_mul_apply (upsilonX nonSymmWitness) 9 9 rfl] at hL hR
  rw [hphi1, hups1, hd66, hd96] at hL
  rw [hphi6, hups6, hd61, hd91] at hR
  linarith

/-- Non-symmetry of the conservative `y`-flux Jacobian `∂f_y/∂V` on `IsKatoRegime3`. -/
theorem dFluxYdV_not_isSymm (ch : ℝ) :
    ∃ U : Fin 10 → ℝ, IsKatoRegime3 U ∧ ¬ (dFluxYdV ch U).IsSymm := by
  refine ⟨nonSymmWitness, nonSymmWitness_isKatoRegime3, fun hsym ↦ ?_⟩
  have hρ : nonSymmWitness 0 ≠ 0 := by simp [nonSymmWitness]
  have h27_cons : dFluxYdV ch nonSymmWitness 7 2 = dFluxYdV ch nonSymmWitness 2 7 :=
    congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 2 7) hsym.eq
  have h27_sym :
      (symJacY ch nonSymmWitness * dUdV nonSymmWitness) 7 2 =
        (symJacY ch nonSymmWitness * dUdV nonSymmWitness) 2 7 :=
    congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 2 7)
      (symJacY_mul_dUdV_isSymm ch hρ).eq
  have hdecomp :
      symJacY ch nonSymmWitness * dUdV nonSymmWitness =
        dFluxYdV ch nonSymmWitness +
          Matrix.of (fun i j : Fin 10 ↦ if j.1 = 7 then phiDerivAt nonSymmWitness i else 0) *
            dUdV nonSymmWitness +
          Matrix.of (fun i j : Fin 10 ↦ if j.1 = 9 then upsilonY nonSymmWitness i else 0) *
            dUdV nonSymmWitness := by
    rw [symJacY_eq_consFluxJacY_add hρ, Matrix.add_mul, Matrix.add_mul, dFluxYdV_def]
  obtain ⟨_, _, hd72, hd77, _, hd92, _, hd97⟩ := nonSymmWitness_dUdV_entries
  have hphi2 : phiDerivAt nonSymmWitness 2 = 2 := by simp [phiDerivAt_apply, nonSymmWitness]
  have hphi7 : phiDerivAt nonSymmWitness 7 = 1 := by
    simp [phiDerivAt_apply, vy_apply, nonSymmWitness]
  have hups2 : upsilonY nonSymmWitness 2 = 0 := by simp [upsilonY_apply]
  have hups7 : upsilonY nonSymmWitness 7 = 0 := by simp [upsilonY_apply]
  have hL := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 2 7) hdecomp
  have hR := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 7 2) hdecomp
  simp only [Matrix.add_apply] at hL hR
  rw [rankOne_col_mul_apply (phiDerivAt nonSymmWitness) 7 7 rfl,
    rankOne_col_mul_apply (upsilonY nonSymmWitness) 9 9 rfl] at hL hR
  rw [hphi2, hups2, hd77, hd97] at hL
  rw [hphi7, hups7, hd72, hd92] at hR
  linarith

end FluxSymmetrization

end Papers.arxiv_2602_20757
