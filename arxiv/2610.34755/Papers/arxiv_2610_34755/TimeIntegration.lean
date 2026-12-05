module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.Quadrature.GaussLobatto
public import Papers.arxiv_2610_34755.GlobalMesh

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor

/-!
# SSP–RK3 Time Integration and Fully Discrete Mass Drift

This module formalizes Section 6 and Remark 6.1 of Yang (`arXiv:2610.34755`) in Lean under
standard Lean axioms:
* the canonical 3-stage third-order strong-stability-preserving Shu–Osher Runge–Kutta integrator
  (`ssprk3Stage1`, `ssprk3Stage2`, `ssprk3Step`), its Butcher readout and strong-stability
  inheritance, stagewise boundary flux accumulation (`ssprk3BoundaryFluxIncrement`,
  `ssprk3AccumBoundaryFlux`), Simpson / 3-point Gauss–Lobatto link, and general order-`p`
  accumulated mass-drift telescoping (`normalizedMassDrift`, `order_p_accumulated_mass_drift`);
* genuine fourth-order Banach-space local truncation error (`ssprk3Step_fourth_order_local_error`,
  `ssprk3Step_uniform_local_error_on_Icc`) and Remark 6.1 fully discrete `O(Δt^4)` one-step and
  `O(Δt^3)` global accumulated mass-drift bounds (`rem_ssprk3_local_and_global_mass_drift`,
  `rem_ssprk3_periodic_global_mass_drift`).

## Main declarations

* `Papers.arxiv_2610_34755.ssprk3Stage1`, `Papers.arxiv_2610_34755.ssprk3Stage2`,
  `Papers.arxiv_2610_34755.ssprk3Step`, `Papers.arxiv_2610_34755.ssprk3BoundaryFluxIncrement`,
  `Papers.arxiv_2610_34755.ssprk3AccumBoundaryFlux`,
  `Papers.arxiv_2610_34755.normalizedMassDrift`,
  `Papers.arxiv_2610_34755.order_p_accumulated_mass_drift`.
* `Papers.arxiv_2610_34755.ssprk3Step_fourth_order_local_error`,
  `Papers.arxiv_2610_34755.hasLipschitzIncrement_ssprk3Step`,
  `Papers.arxiv_2610_34755.rem_ssprk3_local_and_global_mass_drift`,
  `Papers.arxiv_2610_34755.rem_ssprk3_periodic_global_mass_drift`.

## Source correspondence

* Section 6 (`\label{sec:time}`, `\eqref{eq:ssprk3}`): `ssprk3Stage1`, `ssprk3Stage2`, `ssprk3Step`,
  `ssprk3Stage1_eq`, `ssprk3Stage2_eq`, `ssprk3Step_eq`, `ssprk3Step_butcher_eq`,
  `ssprk3Step_strong_stability`.
* Remark 6.1 (`\label{rem:fully-discrete-mass-drift}`,
  `\eqref{eq:ssprk3-stage-boundary-fluxes}`–`\eqref{eq:fully-discrete-mass-drift}`):
  `ssprk3BoundaryFluxIncrement`, `ssprk3AccumBoundaryFlux`, `normalizedMassDrift`,
  `ssprk3Step_augmented`, `ssprk3_weights_eq_gaussLobatto3Unit`,
  `order_p_accumulated_mass_drift`, `ssprk3Step_fourth_order_local_error`,
  `rem_ssprk3_local_and_global_mass_drift`, `rem_ssprk3_periodic_global_mass_drift`.

## Formalization Notes

None in the scope of this module (`arXiv:2610.34755`, Section 6).
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Set

/-! ### 1. SSP–RK3 Time Integration, Boundary Flux Accumulation, and Order-`p` Mass Drift -/

section SSPRK3Algebra

private theorem rk3Alpha_10 : shuOsherRK3Alpha 1 0 = 1 := rfl
private theorem rk3Alpha_20 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
private theorem rk3Alpha_21 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
private theorem rk3Alpha_30 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
private theorem rk3Alpha_31 : shuOsherRK3Alpha 3 1 = 0 := rfl
private theorem rk3Alpha_32 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
private theorem rk3Beta_10 : shuOsherRK3Beta 1 0 = 1 := rfl
private theorem rk3Beta_20 : shuOsherRK3Beta 2 0 = 0 := rfl
private theorem rk3Beta_21 : shuOsherRK3Beta 2 1 = 1 / 4 := rfl
private theorem rk3Beta_30 : shuOsherRK3Beta 3 0 = 0 := rfl
private theorem rk3Beta_31 : shuOsherRK3Beta 3 1 = 0 := rfl
private theorem rk3Beta_32 : shuOsherRK3Beta 3 2 = 2 / 3 := rfl

section ModuleSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- First Shu–Osher SSP–RK3 stage `U^{(1)} = U^n + \Delta t \, L(U^n)`. -/
noncomputable def ssprk3Stage1 (L : V → V) (Δt : ℝ) (u : V) : V :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 1

theorem ssprk3Stage1_def (L : V → V) (Δt : ℝ) (u : V) :
    ssprk3Stage1 L Δt u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 1 := rfl

/-- Second Shu–Osher SSP–RK3 stage
`U^{(2)} = \frac{3}{4} U^n + \frac{1}{4}(U^{(1)} + \Delta t \, L(U^{(1)}))`. -/
noncomputable def ssprk3Stage2 (L : V → V) (Δt : ℝ) (u : V) : V :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 2

theorem ssprk3Stage2_def (L : V → V) (Δt : ℝ) (u : V) :
    ssprk3Stage2 L Δt u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 2 := rfl

/-- Full third-order Shu–Osher SSP–RK3 step
`U^{n+1} = \frac{1}{3} U^n + \frac{2}{3}(U^{(2)} + \Delta t \, L(U^{(2)}))`. -/
noncomputable def ssprk3Step (L : V → V) (Δt : ℝ) (u : V) : V :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 3

theorem ssprk3Step_def (L : V → V) (Δt : ℝ) (u : V) :
    ssprk3Step L Δt u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 3 := rfl

/-- Exact first-stage Shu–Osher update `U^{(1)} = U^n + \Delta t \, L(U^n)`. -/
theorem ssprk3Stage1_eq (L : V → V) (Δt : ℝ) (u : V) :
    ssprk3Stage1 L Δt u = u + Δt • L u := by
  rw [ssprk3Stage1_def, shuOsherStages_succ (i := 0), Fin.sum_univ_one, Fin.val_zero,
    shuOsherStages_zero, rk3Alpha_10, rk3Beta_10, one_smul, mul_one]

/-- Exact second-stage convex-combination Shu–Osher update. -/
theorem ssprk3Stage2_eq (L : V → V) (Δt : ℝ) (u : V) :
    ssprk3Stage2 L Δt u =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • (ssprk3Stage1 L Δt u + Δt • L (ssprk3Stage1 L Δt u)) := by
  rw [ssprk3Stage2_def, shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    shuOsherStages_zero, ← ssprk3Stage1_def, rk3Alpha_20, rk3Alpha_21, rk3Beta_20, rk3Beta_21]
  module

/-- Expanded increment form `U^{(2)} = U^n + \frac{\Delta t}{4} (L(U^n) + L(U^{(1)}))`. -/
theorem ssprk3Stage2_expanded (L : V → V) (Δt : ℝ) (u : V) :
    ssprk3Stage2 L Δt u = u + (Δt / 4 : ℝ) • L u + (Δt / 4 : ℝ) • L (ssprk3Stage1 L Δt u) := by
  rw [ssprk3Stage2_eq]; nth_rw 1 [ssprk3Stage1_eq]; module

/-- Exact third-stage convex-combination Shu–Osher update. -/
theorem ssprk3Step_eq (L : V → V) (Δt : ℝ) (u : V) :
    ssprk3Step L Δt u =
      (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • (ssprk3Stage2 L Δt u + Δt • L (ssprk3Stage2 L Δt u)) := by
  rw [ssprk3Step_def, shuOsherStages_succ (i := 2), Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, shuOsherStages_zero, ← ssprk3Stage1_def, ← ssprk3Stage2_def, rk3Alpha_30,
    rk3Alpha_31, rk3Alpha_32, rk3Beta_30, rk3Beta_31, rk3Beta_32]
  module

/-- Expanded Butcher readout identity derived from `shuOsherStages_three_eq_stageOut`. -/
theorem ssprk3Step_butcher_eq (L : V → V) (Δt : ℝ) (u : V) :
    ssprk3Step L Δt u = u + Δt • ((1 / 6 : ℝ) • L u + (1 / 6 : ℝ) • L (ssprk3Stage1 L Δt u) +
      (2 / 3 : ℝ) • L (ssprk3Stage2 L Δt u)) := by
  rw [ssprk3Step_def, shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
    ← ssprk3Stage1_def, ← ssprk3Stage2_def, shuOsherRK3Tableau_weights_zero,
    shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two, add_assoc]

@[simp, grind =] theorem ssprk3Stage1_zero_step (L : V → V) (u : V) : ssprk3Stage1 L 0 u = u := by
  rw [ssprk3Stage1_eq, zero_smul, add_zero]

@[simp, grind =] theorem ssprk3Stage2_zero_step (L : V → V) (u : V) : ssprk3Stage2 L 0 u = u := by
  simp [ssprk3Stage2_expanded]

@[simp, grind =] theorem ssprk3Step_zero_step (L : V → V) (u : V) : ssprk3Step L 0 u = u := by
  rw [ssprk3Step_butcher_eq, zero_smul, add_zero]

/-- Strong stability preservation for `ssprk3Stage1`, `ssprk3Stage2`, and `ssprk3Step`. -/
theorem ssprk3Step_strong_stability {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Icc 0 τ_FE, ∀ v : V, J (forwardEulerStep L τ v) ≤ J v)
    (hΔt_nn : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    J (ssprk3Stage1 L Δt u) ≤ J u ∧ J (ssprk3Stage2 L Δt u) ≤ J u ∧
      J (ssprk3Step L Δt u) ≤ J u := by
  have hssp := (shuOsherRK3_strong_stability u hJ hFE hΔt_nn hΔt_le).1
  rw [ssprk3Stage1_def, ssprk3Stage2_def, ssprk3Step_def]
  exact ⟨hssp 1 (by norm_num), hssp 2 (by norm_num), hssp 3 le_rfl⟩

/-- One-step SSP–RK3 boundary mass-flux increment. -/
noncomputable def ssprk3BoundaryFluxIncrement (L : V → V) (F : V → ℝ) (Δt : ℝ) (u : V) : ℝ :=
  Δt * ((1 / 6 : ℝ) * F u + (1 / 6 : ℝ) * F (ssprk3Stage1 L Δt u) +
    (2 / 3 : ℝ) * F (ssprk3Stage2 L Δt u))

theorem ssprk3BoundaryFluxIncrement_def (L : V → V) (F : V → ℝ) (Δt : ℝ) (u : V) :
    ssprk3BoundaryFluxIncrement L F Δt u = Δt * ((1 / 6 : ℝ) * F u +
      (1 / 6 : ℝ) * F (ssprk3Stage1 L Δt u) + (2 / 3 : ℝ) * F (ssprk3Stage2 L Δt u)) := rfl

@[simp, grind =]
theorem ssprk3BoundaryFluxIncrement_zero_flux (L : V → V) (Δt : ℝ) (u : V) :
    ssprk3BoundaryFluxIncrement L (fun _ ↦ 0) Δt u = 0 := by
  simp [ssprk3BoundaryFluxIncrement_def]

@[simp, grind =]
theorem ssprk3BoundaryFluxIncrement_zero_step (L : V → V) (F : V → ℝ) (u : V) :
    ssprk3BoundaryFluxIncrement L F 0 u = 0 := by
  simp [ssprk3BoundaryFluxIncrement_def]

/-- Accumulated discrete outward boundary mass flux `\mathcal{B}_{\partial\Omega}^n`. -/
noncomputable def ssprk3AccumBoundaryFlux (L : V → V) (F : V → ℝ) (Δt : ℕ → ℝ) (Useq : ℕ → V) :
    ℕ → ℝ
  | 0 => 0
  | n + 1 => ssprk3AccumBoundaryFlux L F Δt Useq n +
      ssprk3BoundaryFluxIncrement L F (Δt n) (Useq n)

theorem ssprk3AccumBoundaryFlux_def (L : V → V) (F : V → ℝ) (Δt : ℕ → ℝ) (Useq : ℕ → V) :
    ssprk3AccumBoundaryFlux L F Δt Useq 0 = 0 ∧
      ∀ n : ℕ, ssprk3AccumBoundaryFlux L F Δt Useq (n + 1) =
        ssprk3AccumBoundaryFlux L F Δt Useq n +
          ssprk3BoundaryFluxIncrement L F (Δt n) (Useq n) := ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem ssprk3AccumBoundaryFlux_zero (L : V → V) (F : V → ℝ) (Δt : ℕ → ℝ) (Useq : ℕ → V) :
    ssprk3AccumBoundaryFlux L F Δt Useq 0 = 0 := rfl

@[simp, grind =]
theorem ssprk3AccumBoundaryFlux_succ (L : V → V) (F : V → ℝ) (Δt : ℕ → ℝ) (Useq : ℕ → V) (n : ℕ) :
    ssprk3AccumBoundaryFlux L F Δt Useq (n + 1) =
      ssprk3AccumBoundaryFlux L F Δt Useq n + ssprk3BoundaryFluxIncrement L F (Δt n) (Useq n) := rfl

/-- Summation representation of `ssprk3AccumBoundaryFlux` over `0 ≤ k < n`. -/
theorem ssprk3AccumBoundaryFlux_eq_sum (L : V → V) (F : V → ℝ) (Δt : ℕ → ℝ) (Useq : ℕ → V)
    (n : ℕ) :
    ssprk3AccumBoundaryFlux L F Δt Useq n =
      ∑ k ∈ Finset.range n, ssprk3BoundaryFluxIncrement L F (Δt k) (Useq k) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ssprk3AccumBoundaryFlux_succ, ih, Finset.sum_range_succ]

@[simp, grind =]
theorem ssprk3AccumBoundaryFlux_zero_flux (L : V → V) (Δt : ℕ → ℝ) (Useq : ℕ → V) (n : ℕ) :
    ssprk3AccumBoundaryFlux L (fun _ ↦ 0) Δt Useq n = 0 := by
  rw [ssprk3AccumBoundaryFlux_eq_sum]; simp

/-- **Augmented-system identity**: evolving `(u, b) ∈ V × ℝ` under `(L p.1, F p.1)` advances
`u` by `ssprk3Step L Δt u` and `b` by `b + ssprk3BoundaryFluxIncrement L F Δt u`. -/
theorem ssprk3Step_augmented (L : V → V) (F : V → ℝ) (Δt : ℝ) (u : V) (b : ℝ) :
    let L_aug : V × ℝ → V × ℝ := fun p ↦ (L p.1, F p.1)
    ssprk3Step L_aug Δt (u, b) = (ssprk3Step L Δt u, b + ssprk3BoundaryFluxIncrement L F Δt u) := by
  intro L_aug
  have h1 : (ssprk3Stage1 L_aug Δt (u, b)).1 = ssprk3Stage1 L Δt u := by
    rw [ssprk3Stage1_eq, ssprk3Stage1_eq]; rfl
  have h2 : (ssprk3Stage2 L_aug Δt (u, b)).1 = ssprk3Stage2 L Δt u := by
    rw [ssprk3Stage2_expanded, ssprk3Stage2_expanded]; dsimp [L_aug]; rw [h1]
  rw [ssprk3Step_butcher_eq]; ext
  · rw [ssprk3Step_butcher_eq]; dsimp [L_aug]; rw [h1, h2]
  · rw [ssprk3BoundaryFluxIncrement_def]; dsimp [L_aug]; rw [h1, h2]

/-- Iterating `ssprk3Step` on `(L p.1, F p.1)` from `(u₀, 0)` yields `(U_h^n, B_h^n)`. -/
theorem ssprk3Step_augmented_iterate (L : V → V) (F : V → ℝ) (Δt : ℝ) (u₀ : V) (n : ℕ) :
    ((ssprk3Step (fun p : V × ℝ ↦ (L p.1, F p.1)) Δt)^[n] (u₀, 0)) =
      ((ssprk3Step L Δt)^[n] u₀,
        ssprk3AccumBoundaryFlux L F (fun _ ↦ Δt) (fun k ↦ (ssprk3Step L Δt)^[k] u₀) n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ssprk3Step_augmented,
      ssprk3AccumBoundaryFlux_succ]

end ModuleSpace

/-- Exact link between SSP–RK3 boundary-flux weights `(1/6, 1/6, 2/3)` and `gaussLobatto3Unit`. -/
theorem ssprk3_weights_eq_gaussLobatto3Unit {V : Type*} (F : V → ℝ) (u : ℝ → V) (Δt : ℝ) :
    (1 / 6 : ℝ) * F (u 0) + (1 / 6 : ℝ) * F (u Δt) + (2 / 3 : ℝ) * F (u (Δt / 2)) =
      Quadrature.gaussLobatto3Unit (fun s ↦ F (u (s * Δt))) := by
  rw [Quadrature.gaussLobatto3Unit_eq]
  have h0 : (0 : ℝ) * Δt = 0 := zero_mul Δt
  have h1 : (1 : ℝ) * Δt = Δt := one_mul Δt
  have h2 : (1 / 2 : ℝ) * Δt = Δt / 2 := by ring
  rw [h0, h1, h2]; simp only [smul_eq_mul]; ring

/-- Sharp `M_4 / 2880 * Δt^5` 3-point Gauss–Lobatto quadrature error bound along any `C^4` curve. -/
theorem abs_integral_sub_ssprk3_gaussLobatto3_le {V : Type*} (F : V → ℝ) (u : ℝ → V)
    {g₁ g₂ g₃ g₄ : ℝ → ℝ} {Δt M₄ : ℝ} (hΔt : 0 < Δt)
    (hg0 : ∀ t ∈ Icc 0 Δt, HasDerivAt (fun τ ↦ F (u τ)) (g₁ t) t)
    (hg1 : ∀ t ∈ Icc 0 Δt, HasDerivAt g₁ (g₂ t) t)
    (hg2 : ∀ t ∈ Icc 0 Δt, HasDerivAt g₂ (g₃ t) t)
    (hg3 : ∀ t ∈ Icc 0 Δt, HasDerivAt g₃ (g₄ t) t)
    (hcont4 : ContinuousOn g₄ (Icc 0 Δt)) (hM4 : ∀ t ∈ Icc 0 Δt, |g₄ t| ≤ M₄) :
    |(∫ t in (0 : ℝ)..Δt, F (u t)) - Δt * ((1 / 6 : ℝ) * F (u 0) + (1 / 6 : ℝ) * F (u Δt) +
        (2 / 3 : ℝ) * F (u (Δt / 2)))| ≤ M₄ / 2880 * Δt ^ 5 := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, s * Δt ∈ Icc 0 Δt := fun s hs ↦
    ⟨mul_nonneg hs.1 hΔt.le, by nlinarith [hs.2]⟩
  have hlin : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ τ * Δt) Δt s := fun s ↦ by
    simpa using (hasDerivAt_id' s).mul_const Δt
  have hcomp : ∀ {φ φ' : ℝ → ℝ}, (∀ t ∈ Icc 0 Δt, HasDerivAt φ (φ' t) t) → ∀ (c s : ℝ),
      s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun τ ↦ c * φ (τ * Δt)) ((c * Δt) * φ' (s * Δt)) s :=
    fun {φ φ'} hφ c s hs ↦ by
      have hd : HasDerivAt (fun τ ↦ c * (φ ∘ fun τ ↦ τ * Δt) τ) (c * (φ' (s * Δt) * Δt)) s :=
        ((hφ (s * Δt) (hm s hs)).comp s (hlin s)).const_mul c
      exact hd.congr_deriv (by ring)
  have hf0 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ F (u (τ * Δt))) (Δt * g₁ (s * Δt)) s := fun s hs ↦ by
    simpa using hcomp hg0 1 s hs
  have hf1 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ Δt * g₁ (τ * Δt)) (Δt ^ 2 * g₂ (s * Δt)) s := fun s hs ↦
    (hcomp hg1 Δt s hs).congr_deriv (by ring)
  have hf2 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ Δt ^ 2 * g₂ (τ * Δt)) (Δt ^ 3 * g₃ (s * Δt)) s := fun s hs ↦
    (hcomp hg2 (Δt ^ 2) s hs).congr_deriv (by ring)
  have hf3 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ Δt ^ 3 * g₃ (τ * Δt)) (Δt ^ 4 * g₄ (s * Δt)) s := fun s hs ↦
    (hcomp hg3 (Δt ^ 3) s hs).congr_deriv (by ring)
  have hc4 : ContinuousOn (fun τ ↦ Δt ^ 4 * g₄ (τ * Δt)) (Icc 0 1) :=
    continuousOn_const.mul (hcont4.comp ((continuous_id.mul continuous_const).continuousOn) hm)
  have hb4 : ∀ s ∈ Icc (0 : ℝ) 1, |Δt ^ 4 * g₄ (s * Δt)| ≤ M₄ * Δt ^ 4 := fun s hs ↦ by
    rw [abs_mul, abs_of_pos (pow_pos hΔt 4), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM4 (s * Δt) (hm s hs)) (by positivity)
  have hunit := Quadrature.abs_integral_sub_gaussLobatto3Unit_le hf0 hf1 hf2 hf3 hc4 hb4
  have hchg : ∫ t in (0 : ℝ)..Δt, F (u t) = Δt * ∫ s in (0 : ℝ)..1, F (u (s * Δt)) := by
    have hi := intervalIntegral.integral_comp_mul_right (f := fun t ↦ F (u t)) (a := (0 : ℝ))
      (b := 1) hΔt.ne'
    rw [zero_mul, one_mul, smul_eq_mul] at hi
    have hmul := congrArg (fun z : ℝ ↦ Δt * z) hi
    rw [← mul_assoc, mul_inv_cancel₀ hΔt.ne', one_mul] at hmul; exact hmul.symm
  rw [ssprk3_weights_eq_gaussLobatto3Unit, hchg, ← mul_sub, abs_mul, abs_of_pos hΔt]
  exact (mul_le_mul_of_nonneg_left hunit hΔt.le).trans_eq (by ring)

/-- Normalized fully discrete mass drift
`\varepsilon_M^n = |\mathcal{M}_h^n - \mathcal{M}_h^0 + \mathcal{B}_{\partial\Omega}^n| /
\mathcal{M}_h^0`. -/
noncomputable def normalizedMassDrift (M0 Mn Bn : ℝ) : ℝ := |Mn - M0 + Bn| / M0

theorem normalizedMassDrift_def (M0 Mn Bn : ℝ) :
    normalizedMassDrift M0 Mn Bn = |Mn - M0 + Bn| / M0 := rfl

theorem normalizedMassDrift_nonneg {M0 : ℝ} (hM0 : 0 < M0) (Mn Bn : ℝ) :
    0 ≤ normalizedMassDrift M0 Mn Bn := by
  rw [normalizedMassDrift_def]; exact div_nonneg (abs_nonneg _) hM0.le

theorem normalizedMassDrift_eq_zero_iff {M0 : ℝ} (hM0 : 0 < M0) (Mn Bn : ℝ) :
    normalizedMassDrift M0 Mn Bn = 0 ↔ Mn - M0 + Bn = 0 := by
  rw [normalizedMassDrift_def, div_eq_zero_iff, abs_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hM0.ne', fun h ↦ Or.inl h⟩

@[simp, grind =] theorem normalizedMassDrift_zero_step (M0 : ℝ) :
    normalizedMassDrift M0 M0 0 = 0 := by simp [normalizedMassDrift_def]

theorem normalizedMassDrift_periodic (M0 Mn : ℝ) :
    normalizedMassDrift M0 Mn 0 = |Mn - M0| / M0 := by rw [normalizedMassDrift_def, add_zero]

/-- On a periodic `CartesianDGMesh` (`M.bdryFaces = ∅`), `dgBoundaryMassFlux` and
`ssprk3AccumBoundaryFlux` vanish identically. -/
theorem dg_periodic_accumBoundaryFlux_eq_zero {κ : Type*} [DecidableEq κ] (ρ₀ : ℝ)
    (M : CartesianDGMesh κ) (hper : M.bdryFaces = ∅) (N : ℕ) (tr : κ → ElementFaceTraces N)
    (L : (κ → Fin (N + 1) → Fin (N + 1) → ReducedGPRState) →
      (κ → Fin (N + 1) → Fin (N + 1) → ReducedGPRState))
    (Δt : ℕ → ℝ) (Useq : ℕ → κ → Fin (N + 1) → Fin (N + 1) → ReducedGPRState) (n : ℕ) :
    ssprk3AccumBoundaryFlux L (dgBoundaryMassFlux ρ₀ M N tr) Δt Useq n = 0 ∧
      normalizedMassDrift (dgGlobalMass ρ₀ M N (Useq 0)) (dgGlobalMass ρ₀ M N (Useq n))
          (ssprk3AccumBoundaryFlux L (dgBoundaryMassFlux ρ₀ M N tr) Δt Useq n) =
        |dgGlobalMass ρ₀ M N (Useq n) - dgGlobalMass ρ₀ M N (Useq 0)| /
          dgGlobalMass ρ₀ M N (Useq 0) := by
  have hF0 : dgBoundaryMassFlux ρ₀ M N tr = fun _ ↦ 0 := by
    funext U; simp [dgBoundaryMassFlux_def, hper]
  rw [hF0, ssprk3AccumBoundaryFlux_zero_flux, normalizedMassDrift_periodic]
  exact ⟨rfl, rfl⟩

/-- **General order-`p` accumulated mass-drift bound**. -/
theorem order_p_accumulated_mass_drift {Mseq Bseq : ℕ → ℝ} {Δt C_loc : ℝ} {p n : ℕ}
    (hB0 : Bseq 0 = 0) (hM0 : 0 < Mseq 0)
    (hloc : ∀ k < n, |(Mseq (k + 1) - Mseq k) + (Bseq (k + 1) - Bseq k)| ≤ C_loc * Δt ^ (p + 1)) :
    |Mseq n - Mseq 0 + Bseq n| ≤ C_loc * ((n : ℝ) * Δt) * Δt ^ p ∧
      normalizedMassDrift (Mseq 0) (Mseq n) (Bseq n) ≤
        (C_loc * ((n : ℝ) * Δt) / Mseq 0) * Δt ^ p ∧
      (Bseq n = 0 → |Mseq n - Mseq 0| / Mseq 0 ≤ (C_loc * ((n : ℝ) * Δt) / Mseq 0) * Δt ^ p) := by
  have htel : ∀ m : ℕ, Mseq m - Mseq 0 + (Bseq m - Bseq 0) =
      ∑ k ∈ Finset.range m, ((Mseq (k + 1) - Mseq k) + (Bseq (k + 1) - Bseq k)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
  have htel_n := htel n; rw [hB0, sub_zero] at htel_n
  have hnum : |Mseq n - Mseq 0 + Bseq n| ≤ C_loc * ((n : ℝ) * Δt) * Δt ^ p := by
    rw [htel_n]
    calc |∑ k ∈ Finset.range n, ((Mseq (k + 1) - Mseq k) + (Bseq (k + 1) - Bseq k))|
        ≤ ∑ k ∈ Finset.range n, |(Mseq (k + 1) - Mseq k) + (Bseq (k + 1) - Bseq k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, C_loc * Δt ^ (p + 1) :=
        Finset.sum_le_sum fun k hk ↦ hloc k (Finset.mem_range.mp hk)
      _ = C_loc * ((n : ℝ) * Δt) * Δt ^ p := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]; ring
  have hnorm : normalizedMassDrift (Mseq 0) (Mseq n) (Bseq n) ≤
      (C_loc * ((n : ℝ) * Δt) / Mseq 0) * Δt ^ p := by
    rw [normalizedMassDrift_def]; exact (div_le_div_of_nonneg_right hnum hM0.le).trans_eq (by ring)
  exact ⟨hnum, hnorm, fun hBn ↦ by simpa [normalizedMassDrift_def, hBn] using hnorm⟩

end SSPRK3Algebra

/-! ### 2. Fourth-Order Banach-Space SSP–RK3 Consistency & Fully Discrete `O(Δt^3)` Mass Drift -/

section SSPRK3TaylorAndMassDrift

private theorem norm_le_of_derivWithin_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R R' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hR0 : R 0 = 0) (hB0 : B 0 = 0)
    (hR : ∀ s ∈ Icc 0 b, HasDerivWithinAt R (R' s) (Icc 0 b) s)
    (hB : ∀ s, HasDerivAt B (B' s) s) (hbound : ∀ s ∈ Ico 0 b, ‖R' s‖ ≤ B' s) : ‖R b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hR s hs).continuousWithinAt)
    (fun s hs ↦ (hR s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (by simp [hR0, hB0]) hB hbound ⟨hb, le_rfl⟩

private theorem hasDerivWithinAt_comp_snd_derivs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 3 G Ω)
    {γ γ' : ℝ → E} {s₀ : Set ℝ} {t₀ : ℝ} {v₂ : E}
    (hs₀ : UniqueDiffOn ℝ s₀) (ht₀ : t₀ ∈ s₀) (hγ_mem : ∀ s ∈ s₀, γ s ∈ Ω)
    (hγ : ∀ s ∈ s₀, HasDerivWithinAt γ (γ' s) s₀ s) (hγ'0 : HasDerivWithinAt γ' v₂ s₀ t₀) :
    let x₀ := γ t₀; let v₁ := γ' t₀; let D₁ := fderiv ℝ G x₀; let D₂ := fderiv ℝ (fderiv ℝ G) x₀
    (∀ s ∈ s₀, HasDerivWithinAt (fun τ ↦ G (γ τ)) (fderiv ℝ G (γ s) (γ' s)) s₀ s) ∧
      derivWithin (fun τ ↦ G (γ τ)) s₀ t₀ = D₁ v₁ ∧
      iteratedDerivWithin 2 (fun τ ↦ G (γ τ)) s₀ t₀ = D₂ v₁ v₁ + D₁ v₂ := by
  intro x₀ v₁ D₁ D₂
  have hG_at : ∀ x ∈ Ω, ContDiffAt ℝ 3 G x := fun x hx ↦ hG.contDiffAt (hΩ.mem_nhds hx)
  have h1 : ∀ s ∈ s₀, HasDerivWithinAt (fun τ ↦ G (γ τ)) (fderiv ℝ G (γ s) (γ' s)) s₀ s :=
    fun s hs ↦ ((hG_at (γ s) (hγ_mem s hs)).differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivWithinAt s (hγ s hs)
  have hdeq : EqOn (derivWithin (fun τ ↦ G (γ τ)) s₀) (fun s ↦ fderiv ℝ G (γ s) (γ' s)) s₀ :=
    fun s hs ↦ (h1 s hs).derivWithin (hs₀ s hs)
  have hG_fd : DifferentiableAt ℝ (fderiv ℝ G) x₀ :=
    ((hG_at x₀ (hγ_mem t₀ ht₀)).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivWithinAt (fun s ↦ fderiv ℝ G (γ s) (γ' s)) (D₂ v₁ v₁ + D₁ v₂) s₀ t₀ :=
    (hG_fd.hasFDerivAt.comp_hasDerivWithinAt t₀ (hγ t₀ ht₀)).clm_apply hγ'0
  refine ⟨h1, hdeq ht₀, ?_⟩
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact (h2.congr hdeq (hdeq ht₀)).derivWithin (hs₀ t₀ ht₀)

/-- The 1D SSP–RK3 increment map
`\Psi(x_0, s) = \frac{1}{6} G(x_0) + \frac{1}{6} G(u_1(s)) + \frac{2}{3} G(u_2(s))`. -/
noncomputable def ssprk3IncrementCurve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → E) (x₀ : E) (s : ℝ) : E :=
  (1 / 6 : ℝ) • G x₀ + (1 / 6 : ℝ) • G (ssprk3Stage1 G s x₀) +
    (2 / 3 : ℝ) • G (ssprk3Stage2 G s x₀)

theorem ssprk3IncrementCurve_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → E) (x₀ : E) (s : ℝ) :
    ssprk3IncrementCurve G x₀ s = (1 / 6 : ℝ) • G x₀ +
      (1 / 6 : ℝ) • G (ssprk3Stage1 G s x₀) + (2 / 3 : ℝ) • G (ssprk3Stage2 G s x₀) := rfl

theorem ssprk3Step_eq_add_smul_incrementCurve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → E) (s : ℝ) (x₀ : E) :
    ssprk3Step G s x₀ = x₀ + s • ssprk3IncrementCurve G x₀ s := by
  rw [ssprk3Step_butcher_eq, ssprk3IncrementCurve_def]

private theorem contDiffOn_ssprk3IncrementCurve_on {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E → E} {Ω : Set E} (hG : ContDiffOn ℝ 3 G Ω) {S : Set (E × ℝ)}
    (hS0 : ∀ p ∈ S, p.1 ∈ Ω) (hS1 : ∀ p ∈ S, ssprk3Stage1 G p.2 p.1 ∈ Ω)
    (hS2 : ∀ p ∈ S, ssprk3Stage2 G p.2 p.1 ∈ Ω) :
    ContDiffOn ℝ 3 (fun p : E × ℝ ↦ ssprk3IncrementCurve G p.1 p.2) S := by
  have hG0 : ContDiffOn ℝ 3 (fun p : E × ℝ ↦ G p.1) S := hG.comp contDiffOn_fst hS0
  have hu1 : ContDiffOn ℝ 3 (fun p : E × ℝ ↦ ssprk3Stage1 G p.2 p.1) S := by
    simp_rw [ssprk3Stage1_eq]; exact contDiffOn_fst.add (contDiffOn_snd.smul hG0)
  have hG1 : ContDiffOn ℝ 3 (fun p : E × ℝ ↦ G (ssprk3Stage1 G p.2 p.1)) S := hG.comp hu1 hS1
  have hu2 : ContDiffOn ℝ 3 (fun p : E × ℝ ↦ ssprk3Stage2 G p.2 p.1) S := by
    simp_rw [ssprk3Stage2_expanded]
    exact (contDiffOn_fst.add ((contDiffOn_snd.div_const 4).smul hG0)).add
      ((contDiffOn_snd.div_const 4).smul hG1)
  have hG2 : ContDiffOn ℝ 3 (fun p : E × ℝ ↦ G (ssprk3Stage2 G p.2 p.1)) S := hG.comp hu2 hS2
  simp_rw [ssprk3IncrementCurve_def]
  exact ((contDiffOn_const.smul hG0).add (contDiffOn_const.smul hG1)).add
    (contDiffOn_const.smul hG2)

private theorem ssprk3IncrementCurve_jet_at_zero_on {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 3 G Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {h : ℝ} (hh : 0 < h)
    (h_stages : ∀ s ∈ Icc 0 h, ssprk3Stage1 G s x₀ ∈ Ω ∧ ssprk3Stage2 G s x₀ ∈ Ω) :
    let Ψ := ssprk3IncrementCurve G x₀; let s := Icc (0 : ℝ) h
    let g₀ := G x₀; let D₁ := fderiv ℝ G x₀; let D₂ := fderiv ℝ (fderiv ℝ G) x₀
    ContDiffOn ℝ 3 Ψ s ∧ Ψ 0 = g₀ ∧ derivWithin Ψ s 0 = (1 / 2 : ℝ) • D₁ g₀ ∧
      iteratedDerivWithin 2 Ψ s 0 = (1 / 3 : ℝ) • (D₂ g₀ g₀ + D₁ (D₁ g₀)) := by
  intro Ψ s g₀ D₁ D₂
  have hs_uniq := uniqueDiffOn_Icc hh
  have h0_mem : (0 : ℝ) ∈ s := ⟨le_rfl, hh.le⟩
  have hΨ_c3 : ContDiffOn ℝ 3 Ψ s := by
    refine (contDiffOn_ssprk3IncrementCurve_on hG (S := {x₀} ×ˢ s) (fun _ hp ↦ ?_)
      (fun _ hp ↦ ?_) (fun _ hp ↦ ?_)).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun τ hτ ↦ ⟨rfl, hτ⟩)
    · rw [Set.mem_prod, Set.mem_singleton_iff] at hp; rw [hp.1]; exact hx₀
    · rw [Set.mem_prod, Set.mem_singleton_iff] at hp; rw [hp.1]; exact (h_stages _ hp.2).1
    · rw [Set.mem_prod, Set.mem_singleton_iff] at hp; rw [hp.1]; exact (h_stages _ hp.2).2
  let u₁ : ℝ → E := fun τ ↦ ssprk3Stage1 G τ x₀; let u₂ : ℝ → E := fun τ ↦ ssprk3Stage2 G τ x₀
  have hu1_d : ∀ τ ∈ s, HasDerivWithinAt u₁ g₀ s τ := fun τ _ ↦ by
    simp_rw [u₁, ssprk3Stage1_eq]
    simpa using ((hasDerivWithinAt_id τ s).smul_const g₀).const_add x₀
  have hc1 := hasDerivWithinAt_comp_snd_derivs hΩ hG hs_uniq h0_mem
    (fun τ hτ ↦ (h_stages τ hτ).1) hu1_d (hasDerivWithinAt_const (0 : ℝ) s g₀)
  have hu1_0 : u₁ 0 = x₀ := ssprk3Stage1_zero_step G x₀
  let u₂' : ℝ → E := fun τ ↦
    (1 / 4 : ℝ) • g₀ + ((1 / 4 : ℝ) • G (u₁ τ) + (τ / 4 : ℝ) • fderiv ℝ G (u₁ τ) g₀)
  have hu2_d : ∀ τ ∈ s, HasDerivWithinAt u₂ (u₂' τ) s τ := fun τ hτ ↦ by
    simp_rw [u₂, ssprk3Stage2_expanded]
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ r / 4) (1 / 4 : ℝ) s τ := by
      simpa using (hasDerivWithinAt_id τ s).div_const 4
    have ht1 : HasDerivWithinAt (fun r ↦ x₀ + (r / 4 : ℝ) • g₀) ((1 / 4 : ℝ) • g₀) s τ := by
      simpa using (hlin.smul_const g₀).const_add x₀
    exact (ht1.add (hlin.fun_smul (hc1.1 τ hτ))).congr_deriv (by dsimp [u₂']; module)
  have hu2'_0 : u₂' 0 = (1 / 2 : ℝ) • g₀ := by
    dsimp [u₂']; rw [hu1_0, zero_div, zero_smul, add_zero]; module
  have hG_fd_at : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ G) x := fun x hx ↦
    (((hG.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num))
  have hclm1 : HasDerivWithinAt (fun τ ↦ fderiv ℝ G (u₁ τ) g₀) (D₂ g₀ g₀) s 0 := by
    have hf := ((hG_fd_at (u₁ 0) (hu1_0.symm ▸ hx₀)).hasFDerivAt).comp_hasDerivWithinAt 0
      (hu1_d 0 h0_mem)
    rw [hu1_0] at hf; simpa using hf.clm_apply (hasDerivWithinAt_const (0 : ℝ) s g₀)
  have hu2'_d0 : HasDerivWithinAt u₂' ((1 / 2 : ℝ) • D₁ g₀) s 0 := by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ r / 4) (1 / 4 : ℝ) s 0 := by
      simpa using (hasDerivWithinAt_id (0 : ℝ) s).div_const 4
    have ht1 : HasDerivWithinAt (fun τ ↦ (1 / 4 : ℝ) • G (u₁ τ)) ((1 / 4 : ℝ) • D₁ g₀) s 0 := by
      have h0 := (hc1.1 0 h0_mem).const_smul (1 / 4 : ℝ)
      change HasDerivWithinAt (fun τ ↦ (1 / 4 : ℝ) • G (u₁ τ))
        ((1 / 4 : ℝ) • fderiv ℝ G (u₁ 0) g₀) s 0 at h0
      rwa [hu1_0] at h0
    have ht2 : HasDerivWithinAt (fun τ ↦ (τ / 4 : ℝ) • fderiv ℝ G (u₁ τ) g₀)
        ((1 / 4 : ℝ) • D₁ g₀) s 0 := by
      have h0 := hlin.fun_smul hclm1
      change HasDerivWithinAt (fun τ ↦ (τ / 4 : ℝ) • fderiv ℝ G (u₁ τ) g₀)
        ((0 / 4 : ℝ) • D₂ g₀ g₀ + (1 / 4 : ℝ) • fderiv ℝ G (u₁ 0) g₀) s 0 at h0
      rwa [hu1_0, zero_div, zero_smul, zero_add] at h0
    exact ((hasDerivWithinAt_const (0 : ℝ) s ((1 / 4 : ℝ) • g₀)).add (ht1.add ht2)).congr_deriv
      (by module)
  have hc2 := hasDerivWithinAt_comp_snd_derivs hΩ hG hs_uniq h0_mem
    (fun τ hτ ↦ (h_stages τ hτ).2) hu2_d hu2'_d0
  have hu2_0 : u₂ 0 = x₀ := ssprk3Stage2_zero_step G x₀
  have hΨ0 : Ψ 0 = g₀ := by
    dsimp [Ψ]; rw [ssprk3IncrementCurve_def, ssprk3Stage1_zero_step, ssprk3Stage2_zero_step]; module
  have hΨ_d1 : ∀ τ ∈ s, HasDerivWithinAt Ψ
      ((1 / 6 : ℝ) • fderiv ℝ G (u₁ τ) g₀ + (2 / 3 : ℝ) • fderiv ℝ G (u₂ τ) (u₂' τ)) s τ :=
    fun τ hτ ↦ (((hasDerivWithinAt_const τ s ((1 / 6 : ℝ) • g₀)).add
      ((hc1.1 τ hτ).const_smul (1 / 6 : ℝ))).add
        ((hc2.1 τ hτ).const_smul (2 / 3 : ℝ))).congr_deriv (by module)
  have hΨ_deq : EqOn (derivWithin Ψ s) (fun τ ↦
      (1 / 6 : ℝ) • fderiv ℝ G (u₁ τ) g₀ + (2 / 3 : ℝ) • fderiv ℝ G (u₂ τ) (u₂' τ)) s :=
    fun τ hτ ↦ (hΨ_d1 τ hτ).derivWithin (hs_uniq τ hτ)
  have hΨ1 : derivWithin Ψ s 0 = (1 / 2 : ℝ) • D₁ g₀ := by
    rw [hΨ_deq h0_mem]; dsimp only; rw [hu1_0, hu2_0, hu2'_0, map_smul]; dsimp [D₁]; module
  have hΨ2 : iteratedDerivWithin 2 Ψ s 0 = (1 / 3 : ℝ) • (D₂ g₀ g₀ + D₁ (D₁ g₀)) := by
    have hd2 : HasDerivWithinAt (fun τ ↦ fderiv ℝ G (u₂ τ) (u₂' τ))
        (D₂ ((1 / 2 : ℝ) • g₀) ((1 / 2 : ℝ) • g₀) + D₁ ((1 / 2 : ℝ) • D₁ g₀)) s 0 := by
      have hf := ((hG_fd_at (u₂ 0) (hu2_0.symm ▸ hx₀)).hasFDerivAt).comp_hasDerivWithinAt 0
        (hu2_d 0 h0_mem)
      simpa [hu2_0, hu2'_0, D₁, D₂] using hf.clm_apply hu2'_d0
    have hsum : HasDerivWithinAt (fun τ ↦
        (1 / 6 : ℝ) • fderiv ℝ G (u₁ τ) g₀ + (2 / 3 : ℝ) • fderiv ℝ G (u₂ τ) (u₂' τ))
        ((1 / 6 : ℝ) • (D₂ g₀ g₀) +
          (2 / 3 : ℝ) • (D₂ ((1 / 2 : ℝ) • g₀) ((1 / 2 : ℝ) • g₀) +
            D₁ ((1 / 2 : ℝ) • D₁ g₀))) s 0 :=
      (hclm1.const_smul (1 / 6 : ℝ)).add (hd2.const_smul (2 / 3 : ℝ))
    have hcomb := hsum.congr hΨ_deq (hΨ_deq h0_mem)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, hcomb.derivWithin (hs_uniq 0 h0_mem)]
    simp only [map_smul, smul_apply]; module
  exact ⟨hΨ_c3, hΨ0, hΨ1, hΨ2⟩

private theorem ode_jet_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 3 G Ω)
    {z : ℝ → E} {a b : ℝ} (hab : a < b) (hz_mem : ∀ t ∈ Icc a b, z t ∈ Ω)
    (hz_ode : ∀ t ∈ Icc a b, HasDerivWithinAt z (G (z t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let s := Icc a b; let g₀ := G (z t); let D₁ := fderiv ℝ G (z t)
    let D₂ := fderiv ℝ (fderiv ℝ G) (z t)
    iteratedDerivWithin 1 z s t = g₀ ∧ iteratedDerivWithin 2 z s t = D₁ g₀ ∧
      iteratedDerivWithin 3 z s t = D₂ g₀ g₀ + D₁ (D₁ g₀) := by
  intro s g₀ D₁ D₂
  have hs_uniq := uniqueDiffOn_Icc hab
  have hG_at : ∀ x ∈ Ω, ContDiffAt ℝ 3 G x := fun x hx ↦ hG.contDiffAt (hΩ.mem_nhds hx)
  have hz1 : ∀ τ ∈ s, iteratedDerivWithin 1 z s τ = G (z τ) := fun τ hτ ↦ by
    rw [iteratedDerivWithin_one]; exact (hz_ode τ hτ).derivWithin (hs_uniq τ hτ)
  have hz2_h : ∀ τ ∈ s,
      HasDerivWithinAt (iteratedDerivWithin 1 z s) (fderiv ℝ G (z τ) (G (z τ))) s τ :=
    fun τ hτ ↦ (((hG_at (z τ) (hz_mem τ hτ)).differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivWithinAt τ (hz_ode τ hτ)).congr (fun u hu ↦ hz1 u hu) (hz1 τ hτ)
  have hz2 : ∀ τ ∈ s, iteratedDerivWithin 2 z s τ = fderiv ℝ G (z τ) (G (z τ)) := fun τ hτ ↦ by
    rw [iteratedDerivWithin_succ]; exact (hz2_h τ hτ).derivWithin (hs_uniq τ hτ)
  have hz3_h : HasDerivWithinAt (iteratedDerivWithin 2 z s) (D₂ g₀ g₀ + D₁ (D₁ g₀)) s t := by
    have hG_fd := ((hG_at (z t) (hz_mem t ht)).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)
    have hG_d := (hG_at (z t) (hz_mem t ht)).differentiableAt (by norm_num)
    have hc := hG_fd.hasFDerivAt.comp_hasDerivWithinAt t (hz_ode t ht)
    have hu := hG_d.hasFDerivAt.comp_hasDerivWithinAt t (hz_ode t ht)
    exact (hc.clm_apply hu).congr (fun u hu' ↦ hz2 u hu') (hz2 t ht)
  refine ⟨hz1 t ht, hz2 t ht, ?_⟩
  rw [iteratedDerivWithin_succ]; exact hz3_h.derivWithin (hs_uniq t ht)

private theorem norm_quadratic_taylor_remainder_on_Icc_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ψ : ℝ → E} {h M₃ : ℝ} (hh : 0 < h) (hΨ : ContDiffOn ℝ 3 Ψ (Icc 0 h))
    (hM₃ : ∀ s ∈ Icc 0 h, ‖iteratedDerivWithin 3 Ψ (Icc 0 h) s‖ ≤ M₃) :
    let s₀ := Icc (0 : ℝ) h
    ‖Ψ h - Ψ 0 - h • derivWithin Ψ s₀ 0 - (h ^ 2 / 2 : ℝ) • iteratedDerivWithin 2 Ψ s₀ 0‖ ≤
      M₃ / 6 * h ^ 3 := by
  intro s₀
  have hs_uniq := uniqueDiffOn_Icc hh
  have hiter : ∀ (k : ℕ), (k : WithTop ℕ∞) < 3 → ∀ τ ∈ s₀,
      HasDerivWithinAt (iteratedDerivWithin k Ψ s₀)
        (iteratedDerivWithin (k + 1) Ψ s₀ τ) s₀ τ := fun k hk τ hτ ↦ by
    rw [iteratedDerivWithin_succ]
    exact (hΨ.differentiableOn_iteratedDerivWithin hk hs_uniq τ hτ).hasDerivWithinAt
  let Ψ₁ := iteratedDerivWithin 1 Ψ s₀; let Ψ₂ := iteratedDerivWithin 2 Ψ s₀
  let Ψ₃ := iteratedDerivWithin 3 Ψ s₀
  have hm : MapsTo (fun s : ℝ ↦ h - s) s₀ s₀ :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let R : ℝ → E := fun s ↦ Ψ h - (Ψ (h - s) + s • Ψ₁ (h - s) + (s ^ 2 / 2 : ℝ) • Ψ₂ (h - s))
  have hres := norm_le_of_derivWithin_le (R := R) (R' := fun s ↦ (s ^ 2 / 2 : ℝ) • Ψ₃ (h - s))
    (B := fun s ↦ M₃ * s ^ 3 / 6) (B' := fun s ↦ M₃ * (s ^ 2 / 2)) (b := h) hh.le
    (by simp [R]) (by simp)
    (fun s hs ↦ by
      have hsub : HasDerivWithinAt (fun u : ℝ ↦ h - u) (-1 : ℝ) s₀ s := by
        simpa using (hasDerivWithinAt_id s s₀).const_sub h
      have hp0 := (hiter 0 (by norm_num) (h - s) (hm hs)).scomp s hsub hm
      have hp1 := (hasDerivWithinAt_id s s₀).fun_smul
        ((hiter 1 (by norm_num) (h - s) (hm hs)).scomp s hsub hm)
      have hquad : HasDerivWithinAt (fun u : ℝ ↦ u ^ 2 / 2) s s₀ s :=
        (((hasDerivAt_pow 2 s).div_const 2).hasDerivWithinAt).congr_deriv (by ring)
      have hp2 := hquad.fun_smul ((hiter 2 (by norm_num) (h - s) (hm hs)).scomp s hsub hm)
      exact (((hp0.add hp1).add hp2).const_sub (Ψ h)).congr_deriv (by
        dsimp only [Function.comp_def, id, Ψ₁, Ψ₂, Ψ₃]; module))
    (fun s ↦ (((hasDerivAt_pow 3 s).const_mul M₃).div_const 6).congr_deriv (by ring))
    (fun s hs ↦ by
      have hs2 : 0 ≤ s ^ 2 / 2 := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs2, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM₃ _ (hm (Ico_subset_Icc_self hs))) hs2)
  have heq : Ψ h - Ψ 0 - h • derivWithin Ψ s₀ 0 -
      (h ^ 2 / 2 : ℝ) • iteratedDerivWithin 2 Ψ s₀ 0 = R h := by
    simp only [R, sub_self, Ψ₁, Ψ₂, iteratedDerivWithin_one]; abel
  rw [heq]; exact hres.trans_eq (by ring)

private theorem norm_cubic_taylor_remainder_on_Icc_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : ℝ → E} {T t h M₄ : ℝ} (hT : 0 < T) (hh : 0 < h) (ht0 : 0 ≤ t)
    (htT : t + h ≤ T) (hU : ContDiffOn ℝ 4 U (Icc 0 T))
    (hM₄ : ∀ τ ∈ Icc 0 T, ‖iteratedDerivWithin 4 U (Icc 0 T) τ‖ ≤ M₄) :
    let s₀ := Icc 0 T
    ‖U (t + h) - U t - h • iteratedDerivWithin 1 U s₀ t -
        (h ^ 2 / 2 : ℝ) • iteratedDerivWithin 2 U s₀ t -
        (h ^ 3 / 6 : ℝ) • iteratedDerivWithin 3 U s₀ t‖ ≤ M₄ / 24 * h ^ 4 := by
  intro s₀
  have hs_uniq := uniqueDiffOn_Icc hT
  have hiter : ∀ (k : ℕ), (k : WithTop ℕ∞) < 4 → ∀ τ ∈ s₀,
      HasDerivWithinAt (iteratedDerivWithin k U s₀)
        (iteratedDerivWithin (k + 1) U s₀ τ) s₀ τ := fun k hk τ hτ ↦ by
    rw [iteratedDerivWithin_succ]
    exact (hU.differentiableOn_iteratedDerivWithin hk hs_uniq τ hτ).hasDerivWithinAt
  let U₁ := iteratedDerivWithin 1 U s₀; let U₂ := iteratedDerivWithin 2 U s₀
  let U₃ := iteratedDerivWithin 3 U s₀; let U₄ := iteratedDerivWithin 4 U s₀
  have hm : MapsTo (fun s : ℝ ↦ t + h - s) (Icc 0 h) s₀ :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let R : ℝ → E := fun s ↦ U (t + h) - (U (t + h - s) + s • U₁ (t + h - s) +
    (s ^ 2 / 2 : ℝ) • U₂ (t + h - s) + (s ^ 3 / 6 : ℝ) • U₃ (t + h - s))
  have hres := norm_le_of_derivWithin_le (R := R)
    (R' := fun s ↦ (s ^ 3 / 6 : ℝ) • U₄ (t + h - s))
    (B := fun s ↦ M₄ * s ^ 4 / 24) (B' := fun s ↦ M₄ * (s ^ 3 / 6)) (b := h) hh.le
    (by simp [R]) (by simp)
    (fun s hs ↦ by
      have hsub : HasDerivWithinAt (fun u : ℝ ↦ t + h - u) (-1 : ℝ) (Icc 0 h) s := by
        simpa using (hasDerivWithinAt_id s (Icc 0 h)).const_sub (t + h)
      have hp0 := (hiter 0 (by norm_num) (t + h - s) (hm hs)).scomp s hsub hm
      have hp1 := (hasDerivWithinAt_id s (Icc 0 h)).fun_smul
        ((hiter 1 (by norm_num) (t + h - s) (hm hs)).scomp s hsub hm)
      have hq2 : HasDerivWithinAt (fun u : ℝ ↦ u ^ 2 / 2) s (Icc 0 h) s :=
        (((hasDerivAt_pow 2 s).div_const 2).hasDerivWithinAt).congr_deriv (by ring)
      have hp2 := hq2.fun_smul ((hiter 2 (by norm_num) (t + h - s) (hm hs)).scomp s hsub hm)
      have hq3 : HasDerivWithinAt (fun u : ℝ ↦ u ^ 3 / 6) (s ^ 2 / 2 : ℝ) (Icc 0 h) s :=
        (((hasDerivAt_pow 3 s).div_const 6).hasDerivWithinAt).congr_deriv (by ring)
      have hp3 := hq3.fun_smul ((hiter 3 (by norm_num) (t + h - s) (hm hs)).scomp s hsub hm)
      exact ((((hp0.add hp1).add hp2).add hp3).const_sub (U (t + h))).congr_deriv (by
        dsimp only [Function.comp_def, id, U₁, U₂, U₃, U₄]; module))
    (fun s ↦ (((hasDerivAt_pow 4 s).const_mul M₄).div_const 24).congr_deriv (by ring))
    (fun s hs ↦ by
      have hs3 : 0 ≤ s ^ 3 / 6 := div_nonneg (pow_nonneg hs.1 3) (by norm_num)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs3, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM₄ _ (hm (Ico_subset_Icc_self hs))) hs3)
  have hth : t + h - h = t := by ring
  have heq : U (t + h) - U t - h • U₁ t - (h ^ 2 / 2 : ℝ) • U₂ t - (h ^ 3 / 6 : ℝ) • U₃ t =
      R h := by simp only [R, hth]; abel
  rw [heq]; exact hres.trans_eq (by ring)

/-- **Genuine fourth-order Banach-space local truncation bound for `ssprk3Step`** on an open
admissible domain `Ω`. -/
theorem ssprk3Step_fourth_order_local_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {G : E → E} {z : ℝ → E} {h M_Ψ3 M_z4 : ℝ} (hh : 0 < h) (hΩ : IsOpen Ω)
    (hG : ContDiffOn ℝ 3 G Ω) (hz : ContDiffOn ℝ 4 z (Icc 0 h)) (hz_mem : ∀ t ∈ Icc 0 h, z t ∈ Ω)
    (h_stages : ∀ s ∈ Icc 0 h, ssprk3Stage1 G s (z 0) ∈ Ω ∧ ssprk3Stage2 G s (z 0) ∈ Ω)
    (hz_ode : ∀ t ∈ Icc 0 h, HasDerivWithinAt z (G (z t)) (Icc 0 h) t)
    (hM_Ψ3 : ∀ s ∈ Icc 0 h,
      ‖iteratedDerivWithin 3 (ssprk3IncrementCurve G (z 0)) (Icc 0 h) s‖ ≤ M_Ψ3)
    (hM_z4 : ∀ t ∈ Icc 0 h, ‖iteratedDerivWithin 4 z (Icc 0 h) t‖ ≤ M_z4) :
    ‖ssprk3Step G h (z 0) - z h‖ ≤ (M_Ψ3 / 6 + M_z4 / 24) * h ^ 4 := by
  let Ψ := ssprk3IncrementCurve G (z 0); let s₀ := Icc (0 : ℝ) h
  obtain ⟨hΨ_c3, hΨ0, hΨ1, hΨ2⟩ :=
    ssprk3IncrementCurve_jet_at_zero_on hΩ hG (hz_mem 0 ⟨le_rfl, hh.le⟩) hh h_stages
  obtain ⟨hz1, hz2, hz3⟩ := ode_jet_on_Icc hΩ hG hh hz_mem hz_ode ⟨le_rfl, hh.le⟩
  have hrem_Ψ := norm_quadratic_taylor_remainder_on_Icc_le hh hΨ_c3 hM_Ψ3
  have hrem_z := norm_cubic_taylor_remainder_on_Icc_le hh hh le_rfl (by linarith) hz hM_z4
  rw [zero_add] at hrem_z
  let R_Ψ := Ψ h - Ψ 0 - h • derivWithin Ψ s₀ 0 - (h ^ 2 / 2 : ℝ) • iteratedDerivWithin 2 Ψ s₀ 0
  let R_z := z h - z 0 - h • iteratedDerivWithin 1 z s₀ 0 -
    (h ^ 2 / 2 : ℝ) • iteratedDerivWithin 2 z s₀ 0 -
    (h ^ 3 / 6 : ℝ) • iteratedDerivWithin 3 z s₀ 0
  have hsplit : ssprk3Step G h (z 0) - z h = h • R_Ψ - R_z := by
    rw [ssprk3Step_eq_add_smul_incrementCurve]
    dsimp [R_Ψ, R_z, Ψ, s₀]; rw [hΨ0, hΨ1, hΨ2, hz1, hz2, hz3]; module
  rw [hsplit]
  calc ‖h • R_Ψ - R_z‖ ≤ ‖h • R_Ψ‖ + ‖R_z‖ := norm_sub_le _ _
    _ = h * ‖R_Ψ‖ + ‖R_z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    _ ≤ h * (M_Ψ3 / 6 * h ^ 3) + M_z4 / 24 * h ^ 4 :=
      add_le_add (mul_le_mul_of_nonneg_left hrem_Ψ hh.le) hrem_z
    _ = (M_Ψ3 / 6 + M_z4 / 24) * h ^ 4 := by ring

private theorem contDiffOn_sndPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {S : Set (E × ℝ)} {H : E × ℝ → E} (hS : IsOpen S)
    (hH : ContDiffOn ℝ (n + 1 : ℕ) H S) :
    ContDiffOn ℝ n (fun p : E × ℝ ↦ fderiv ℝ H p (0, 1)) S ∧
      ∀ p ∈ S, deriv (fun τ ↦ H (p.1, τ)) p.2 = fderiv ℝ H p (0, 1) := by
  have hH_fd : ContDiffOn ℝ n (fderiv ℝ H) S := hH.fderiv_of_isOpen hS le_rfl
  refine ⟨hH_fd.clm_apply contDiffOn_const, fun p hp ↦ ?_⟩
  have hH_at := (hH.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)
  have hpair : HasDerivAt (fun τ : ℝ ↦ (p.1, τ)) (0, (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hH_at.hasFDerivAt.comp_hasDerivAt p.2 hpair).deriv

private theorem exists_compact_tube_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {G : E → F} {U : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 1 G Ω) (hU : ContinuousOn U (Icc 0 T))
    (hU_mem : ∀ t ∈ Icc 0 T, U t ∈ Ω) :
    ∃ r M_G K_G : ℝ, 0 < r ∧ 0 ≤ M_G ∧ 0 ≤ K_G ∧
      (∀ t ∈ Icc 0 T, Metric.closedBall (U t) r ⊆ Ω) ∧
      (∀ x, (∃ t ∈ Icc 0 T, x ∈ Metric.closedBall (U t) r) →
        ‖G x‖ ≤ M_G ∧ ‖fderiv ℝ G x‖ ≤ K_G) := by
  classical
  have hK : IsCompact (U '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hU
  have hKU : U '' Icc 0 T ⊆ Ω := by rintro _ ⟨t, ht, rfl⟩; exact hU_mem t ht
  have hG_c : ContinuousOn G Ω := hG.continuousOn
  have hDG_c : ContinuousOn (fderiv ℝ G) Ω := hG.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hcover : ∀ x ∈ U '' Icc 0 T, ∃ rx Cx Lx : ℝ, 0 < rx ∧ 0 ≤ Cx ∧ 0 ≤ Lx ∧
      Metric.ball x rx ⊆ Ω ∧ ∀ y ∈ Metric.ball x rx, ‖G y‖ ≤ Cx ∧ ‖fderiv ℝ G y‖ ≤ Lx := by
    intro x hx; have hxΩ := hKU hx
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
    obtain ⟨r₁, hr₁, hG₁⟩ :=
      Metric.tendsto_nhds_nhds.mp (hG_c.continuousAt (hΩ.mem_nhds hxΩ)).norm 1 zero_lt_one
    obtain ⟨r₂, hr₂, hG₂⟩ := Metric.tendsto_nhds_nhds.mp (hDG_c.continuousAt (hΩ.mem_nhds hxΩ)).norm
      1 zero_lt_one
    refine ⟨min r₀ (min r₁ r₂), ‖G x‖ + 1, ‖fderiv ℝ G x‖ + 1,
      lt_min hr₀ (lt_min hr₁ hr₂), by positivity, by positivity,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hy
    have h1 := hG₁ (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := hG₂ (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at h1 h2
    exact ⟨by linarith [(abs_lt.mp h1).2], by linarith [(abs_lt.mp h2).2]⟩
  choose rx Cx Lx hrx hCx hLx hsub_ball hbd using hcover
  let halfBall : E → Set E := fun x ↦
    if hx : x ∈ U '' Icc 0 T then Metric.ball x (rx x hx / 2) else ∅
  obtain ⟨t, ht_sub, ht_cov⟩ := hK.elim_nhds_subcover halfBall fun x hx ↦ by
    simp only [halfBall, hx, ↓reduceDIte]; exact Metric.ball_mem_nhds x (half_pos (hrx x hx))
  have ht_ne : t.Nonempty := by
    have hmem : U 0 ∈ ⋃ i ∈ t, halfBall i :=
      ht_cov ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨x, hx⟩
  let r_min : ℝ := (t.attach.image fun x ↦ rx x.1 (ht_sub x.1 x.2) / 4).min'
    ((Finset.attach_nonempty_iff.mpr ht_ne).image _)
  let M_max : ℝ := (t.attach.image fun x ↦ Cx x.1 (ht_sub x.1 x.2)).max'
    ((Finset.attach_nonempty_iff.mpr ht_ne).image _)
  let K_max : ℝ := (t.attach.image fun x ↦ Lx x.1 (ht_sub x.1 x.2)).max'
    ((Finset.attach_nonempty_iff.mpr ht_ne).image _)
  have hball_cover : ∀ tau ∈ Icc 0 T, ∀ y ∈ Metric.closedBall (U tau) r_min,
      ∃ x, ∃ hx : x ∈ t, y ∈ Metric.ball x (rx x (ht_sub x hx)) := by
    intro tau htau y hy
    have hmem : U tau ∈ ⋃ i ∈ t, halfBall i := ht_cov ⟨tau, htau, rfl⟩
    obtain ⟨x, hx, hbx⟩ := Set.mem_iUnion₂.mp hmem
    simp only [halfBall, ht_sub x hx, ↓reduceDIte, Metric.mem_ball] at hbx
    rw [Metric.mem_closedBall] at hy
    have hr_le : r_min ≤ rx x (ht_sub x hx) / 4 := Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)
    refine ⟨x, hx, Metric.mem_ball.mpr ?_⟩
    calc dist y x ≤ dist y (U tau) + dist (U tau) x := dist_triangle _ _ _
      _ < r_min + rx x (ht_sub x hx) / 2 := add_lt_add_of_le_of_lt hy hbx
      _ ≤ rx x (ht_sub x hx) / 4 + rx x (ht_sub x hx) / 2 := by linarith
      _ < rx x (ht_sub x hx) := by linarith [hrx x (ht_sub x hx)]
  obtain ⟨x₀, hx₀⟩ := ht_ne
  refine ⟨r_min, M_max, K_max, ?_, ?_, ?_, fun tau htau y hy ↦ ?_, ?_⟩
  · rw [Finset.lt_min'_iff]; intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact div_pos (hrx x.1 (ht_sub x.1 x.2)) (by norm_num)
  · exact (hCx x₀ (ht_sub x₀ hx₀)).trans (Finset.le_max'
      (t.attach.image fun x ↦ Cx x.1 (ht_sub x.1 x.2)) _
      (Finset.mem_image.mpr ⟨⟨x₀, hx₀⟩, Finset.mem_attach _ _, rfl⟩))
  · exact (hLx x₀ (ht_sub x₀ hx₀)).trans (Finset.le_max'
      (t.attach.image fun x ↦ Lx x.1 (ht_sub x.1 x.2)) _
      (Finset.mem_image.mpr ⟨⟨x₀, hx₀⟩, Finset.mem_attach _ _, rfl⟩))
  · obtain ⟨x, hx, hyx⟩ := hball_cover tau htau y hy; exact hsub_ball x (ht_sub x hx) hyx
  · rintro y ⟨tau, htau, hy⟩; obtain ⟨x, hx, hyx⟩ := hball_cover tau htau y hy
    have hxy := hbd x (ht_sub x hx) y hyx
    exact ⟨hxy.1.trans (Finset.le_max' (t.attach.image fun x ↦ Cx x.1 (ht_sub x.1 x.2)) _
        (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)),
      hxy.2.trans (Finset.le_max' (t.attach.image fun x ↦ Lx x.1 (ht_sub x.1 x.2)) _
        (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))⟩

private theorem ssprk3_stages_in_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {x₀ y : E} {r M_G Δt : ℝ} (hMG : 0 ≤ M_G) (hΔt : 0 ≤ Δt)
    (hy : y ∈ Metric.closedBall x₀ (r / 2))
    (hG_bd : ∀ z ∈ Metric.closedBall x₀ r, ‖G z‖ ≤ M_G) (hstep : Δt * M_G ≤ r / 2) :
    y ∈ Metric.closedBall x₀ r ∧ ssprk3Stage1 G Δt y ∈ Metric.closedBall x₀ r ∧
      ssprk3Stage2 G Δt y ∈ Metric.closedBall x₀ r := by
  have hr_nn : 0 ≤ r := by
    have := dist_nonneg (x := y) (y := x₀); have := Metric.mem_closedBall.mp hy; linarith
  have hyr : y ∈ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (by linarith) hy
  have hGy : ‖G y‖ ≤ M_G := hG_bd y hyr
  have hs1 : ssprk3Stage1 G Δt y ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, ssprk3Stage1_eq, add_sub_right_comm]
    calc ‖y - x₀ + Δt • G y‖ ≤ ‖y - x₀‖ + ‖Δt • G y‖ := norm_add_le _ _
      _ = dist y x₀ + Δt * ‖G y‖ := by
        rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt]
      _ ≤ r / 2 + Δt * M_G :=
        add_le_add (Metric.mem_closedBall.mp hy) (mul_le_mul_of_nonneg_left hGy hΔt)
      _ ≤ r := by linarith
  have hGs1 : ‖G (ssprk3Stage1 G Δt y)‖ ≤ M_G := hG_bd _ hs1
  have hs2 : ssprk3Stage2 G Δt y ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, ssprk3Stage2_expanded]
    have hsplit : y + (Δt / 4 : ℝ) • G y + (Δt / 4 : ℝ) • G (ssprk3Stage1 G Δt y) - x₀ =
        (y - x₀) + (Δt / 4 : ℝ) • G y + (Δt / 4 : ℝ) • G (ssprk3Stage1 G Δt y) := by abel
    rw [hsplit]; have hq : 0 ≤ Δt / 4 := by linarith
    calc ‖(y - x₀) + (Δt / 4 : ℝ) • G y + (Δt / 4 : ℝ) • G (ssprk3Stage1 G Δt y)‖
        ≤ ‖y - x₀‖ + ‖(Δt / 4 : ℝ) • G y‖ + ‖(Δt / 4 : ℝ) • G (ssprk3Stage1 G Δt y)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = dist y x₀ + (Δt / 4) * ‖G y‖ + (Δt / 4) * ‖G (ssprk3Stage1 G Δt y)‖ := by
        rw [dist_eq_norm, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
      _ ≤ r / 2 + (Δt / 4) * M_G + (Δt / 4) * M_G :=
        add_le_add (add_le_add (Metric.mem_closedBall.mp hy)
          (mul_le_mul_of_nonneg_left hGy hq)) (mul_le_mul_of_nonneg_left hGs1 hq)
      _ ≤ r / 2 + Δt * M_G := by linarith [mul_nonneg hΔt hMG]
      _ ≤ r := by linarith
  exact ⟨hyr, hs1, hs2⟩

/-- **Uniform fourth-order local truncation bound on `[0, T]`** inside an open admissible domain
`Ω`. -/
theorem ssprk3Step_uniform_local_error_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {G : E → E} {U : ℝ → E} {T : ℝ} (hT : 0 < T) (hΩ : IsOpen Ω)
    (hG : ContDiffOn ℝ 3 G Ω) (hU : ContDiffOn ℝ 4 U (Icc 0 T))
    (hU_mem : ∀ t ∈ Icc 0 T, U t ∈ Ω)
    (hU_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (G (U t)) (Icc 0 T) t) :
    ∃ h₁ > 0, ∃ C_lte ≥ 0, ∀ {t Δt : ℝ}, 0 ≤ t → 0 < Δt → Δt ≤ h₁ → t + Δt ≤ T →
      U t ∈ Ω ∧ ssprk3Stage1 G Δt (U t) ∈ Ω ∧ ssprk3Stage2 G Δt (U t) ∈ Ω ∧
        ‖ssprk3Step G Δt (U t) - U (t + Δt)‖ ≤ C_lte * Δt ^ 4 := by
  obtain ⟨r, M_G, _, hr_pos, hMG_nn, _, hball_Ω, hbd⟩ :=
    exists_compact_tube_bounds hT hΩ (hG.of_le (by norm_num)) hU.continuousOn hU_mem
  let h₁ : ℝ := min T (r / (2 * (M_G + 1)))
  have hh₁_pos : 0 < h₁ := lt_min hT (div_pos hr_pos (by positivity))
  have hh₁_step : h₁ * M_G ≤ r / 2 := by
    have h2 : r / (2 * (M_G + 1)) * M_G ≤ r / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hr_pos]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hMG_nn).trans h2
  let S1 : Set (E × ℝ) := {p | p.1 ∈ Ω ∧ ssprk3Stage1 G p.2 p.1 ∈ Ω}
  let S : Set (E × ℝ) :=
    {p | p.1 ∈ Ω ∧ ssprk3Stage1 G p.2 p.1 ∈ Ω ∧ ssprk3Stage2 G p.2 p.1 ∈ Ω}
  have hu1_c : ContinuousOn (fun p : E × ℝ ↦ ssprk3Stage1 G p.2 p.1) (Ω ×ˢ univ) := by
    simp_rw [ssprk3Stage1_eq]
    exact (continuousOn_fst (s := Ω ×ˢ univ)).add ((continuousOn_snd (s := Ω ×ˢ univ)).smul
      (hG.continuousOn.comp (continuousOn_fst (s := Ω ×ˢ univ)) (fun _ hp ↦ hp.1)))
  have hS1_open : IsOpen S1 := by
    have hS1_eq : S1 = (Ω ×ˢ univ) ∩ (fun p : E × ℝ ↦ ssprk3Stage1 G p.2 p.1) ⁻¹' Ω := by
      ext p; simp [S1]
    rw [hS1_eq]; exact hu1_c.isOpen_inter_preimage (hΩ.prod isOpen_univ) hΩ
  have hu2_c : ContinuousOn (fun p : E × ℝ ↦ ssprk3Stage2 G p.2 p.1) S1 := by
    simp_rw [ssprk3Stage2_expanded]
    exact ((continuousOn_fst (s := S1)).add (((continuousOn_snd (s := S1)).div_const 4).smul
        (hG.continuousOn.comp (continuousOn_fst (s := S1)) (fun _ hp ↦ hp.1)))).add
      (((continuousOn_snd (s := S1)).div_const 4).smul (hG.continuousOn.comp
        (hu1_c.mono fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩) (fun _ hp ↦ hp.2)))
  have hS_open : IsOpen S := by
    have hS_eq : S = S1 ∩ (fun p : E × ℝ ↦ ssprk3Stage2 G p.2 p.1) ⁻¹' Ω := by
      ext p; simp [S, S1, and_assoc]
    rw [hS_eq]; exact hu2_c.isOpen_inter_preimage hS1_open hΩ
  have hΦ0 : ContDiffOn ℝ (2 + 1 : ℕ) (fun p : E × ℝ ↦ ssprk3IncrementCurve G p.1 p.2) S :=
    contDiffOn_ssprk3IncrementCurve_on hG (fun _ hp ↦ hp.1) (fun _ hp ↦ hp.2.1)
      (fun _ hp ↦ hp.2.2)
  obtain ⟨hΦ1, hd1⟩ := contDiffOn_sndPartial hS_open hΦ0
  obtain ⟨hΦ2, hd2⟩ := contDiffOn_sndPartial (n := 1) hS_open hΦ1
  obtain ⟨hΦ3, hd3⟩ := contDiffOn_sndPartial (n := 0) hS_open hΦ2
  let Φ₃ : E × ℝ → E := fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦
    fderiv ℝ (fun w : E × ℝ ↦ ssprk3IncrementCurve G w.1 w.2) r (0, 1)) q (0, 1)) p (0, 1)
  have hstages : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 h₁,
      (U t, s) ∈ S ∧ ssprk3Stage1 G s (U t) ∈ Ω ∧ ssprk3Stage2 G s (U t) ∈ Ω := by
    intro t ht s hs
    have hst := ssprk3_stages_in_ball (G := G) (x₀ := U t) (y := U t) (r := r) (M_G := M_G)
      (Δt := s) hMG_nn hs.1 (Metric.mem_closedBall_self (by positivity))
      (fun z hz ↦ (hbd z ⟨t, ht, hz⟩).1)
      ((mul_le_mul_of_nonneg_right hs.2 hMG_nn).trans hh₁_step)
    have h1 := hball_Ω t ht hst.2.1; have h2 := hball_Ω t ht hst.2.2
    exact ⟨⟨hU_mem t ht, h1, h2⟩, h1, h2⟩
  have hiter3 : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 h₁,
      iteratedDerivWithin 3 (ssprk3IncrementCurve G (U t)) (Icc 0 h₁) s = Φ₃ (U t, s) := by
    intro t ht s hs
    have hU_sub : Icc 0 h₁ ⊆ {τ | (U t, τ) ∈ S} := fun τ hτ ↦ (hstages t ht τ hτ).1
    have huniq := uniqueDiffOn_Icc hh₁_pos
    have hd1_w : ∀ τ ∈ Icc 0 h₁, derivWithin (ssprk3IncrementCurve G (U t)) (Icc 0 h₁) τ =
        fderiv ℝ (fun w : E × ℝ ↦ ssprk3IncrementCurve G w.1 w.2) (U t, τ) (0, 1) :=
      fun τ hτ ↦ by
        have hpair : HasDerivAt (fun τ' : ℝ ↦ (U t, τ')) (0, (1 : ℝ)) τ :=
          (hasDerivAt_const τ (U t)).prodMk (hasDerivAt_id τ)
        have hF := ((hΦ0.contDiffAt (hS_open.mem_nhds (hU_sub hτ))).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt τ hpair
        exact hF.hasDerivWithinAt.derivWithin (huniq τ hτ)
    have hd2_w : ∀ τ ∈ Icc 0 h₁,
        iteratedDerivWithin 2 (ssprk3IncrementCurve G (U t)) (Icc 0 h₁) τ =
        fderiv ℝ (fun r ↦ fderiv ℝ (fun w : E × ℝ ↦ ssprk3IncrementCurve G w.1 w.2) r (0, 1))
          (U t, τ) (0, 1) := fun τ hτ ↦ by
      have hpair : HasDerivAt (fun τ' : ℝ ↦ (U t, τ')) (0, (1 : ℝ)) τ :=
        (hasDerivAt_const τ (U t)).prodMk (hasDerivAt_id τ)
      have hF := ((hΦ1.contDiffAt (hS_open.mem_nhds (hU_sub hτ))).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt τ hpair
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (hF.hasDerivWithinAt.congr (fun r hr ↦ hd1_w r hr)
        (hd1_w τ hτ)).derivWithin (huniq τ hτ)
    have hpair : HasDerivAt (fun τ' : ℝ ↦ (U t, τ')) (0, (1 : ℝ)) s :=
      (hasDerivAt_const s (U t)).prodMk (hasDerivAt_id s)
    have hF := ((hΦ2.contDiffAt (hS_open.mem_nhds (hU_sub hs))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt s hpair
    rw [iteratedDerivWithin_succ]
    exact (hF.hasDerivWithinAt.congr (fun r hr ↦ hd2_w r hr)
      (hd2_w s hs)).derivWithin (huniq s hs)
  have hmap_c : ContinuousOn (fun p : ℝ × ℝ ↦ Φ₃ (U p.1, p.2)) (Icc 0 T ×ˢ Icc 0 h₁) :=
    hΦ3.continuousOn.comp
      ((hU.continuousOn.comp continuousOn_fst mapsTo_fst_prod).prodMk continuousOn_snd)
      (fun p hp ↦ (hstages p.1 hp.1 p.2 hp.2).1)
  obtain ⟨M_Ψ0, hM_Ψ0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hmap_c
  let M_Ψ3 : ℝ := max M_Ψ0 0
  obtain ⟨M_U0, hM_U0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hU.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT))
  let M_U4 : ℝ := max M_U0 0
  refine ⟨h₁, hh₁_pos, M_Ψ3 / 6 + M_U4 / 24, by positivity,
    fun {t Δt} ht0 hΔt hΔt_le htT ↦ ?_⟩
  have ht_mem : t ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have hst := hstages t ht_mem Δt ⟨hΔt.le, hΔt_le⟩
  refine ⟨hU_mem t ht_mem, hst.2.1, hst.2.2, ?_⟩
  let Ψ := ssprk3IncrementCurve G (U t); let s_loc := Icc (0 : ℝ) Δt
  have h_loc_stages : ∀ s ∈ s_loc, ssprk3Stage1 G s (U t) ∈ Ω ∧ ssprk3Stage2 G s (U t) ∈ Ω :=
    fun s hs ↦ ⟨(hstages t ht_mem s ⟨hs.1, hs.2.trans hΔt_le⟩).2.1,
      (hstages t ht_mem s ⟨hs.1, hs.2.trans hΔt_le⟩).2.2⟩
  obtain ⟨hΨ_c3, hΨ0, hΨ1, hΨ2⟩ :=
    ssprk3IncrementCurve_jet_at_zero_on hΩ hG (hU_mem t ht_mem) hΔt h_loc_stages
  obtain ⟨hU1, hU2, hU3⟩ := ode_jet_on_Icc hΩ hG hT hU_mem hU_ode ht_mem
  have hiter_eq : EqOn (iteratedDerivWithin 3 Ψ s_loc) (iteratedDerivWithin 3 Ψ (Icc 0 h₁)) s_loc :=
    fun s hs ↦ by
      have hsub : s_loc ⊆ Icc 0 h₁ := Icc_subset_Icc_right hΔt_le
      have hΨ_nhds : ContDiffAt ℝ 3 Ψ s :=
        (hΦ0.contDiffAt (hS_open.mem_nhds (hstages t ht_mem s ⟨hs.1, hs.2.trans hΔt_le⟩).1)).comp s
          ((contDiffAt_const (c := U t)).prodMk contDiffAt_id)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hΔt) hΨ_nhds hs,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh₁_pos) hΨ_nhds (hsub hs)]
  have hrem_Ψ := norm_quadratic_taylor_remainder_on_Icc_le hΔt hΨ_c3 (M₃ := M_Ψ3) fun s hs ↦ by
    rw [hiter_eq hs, hiter3 t ht_mem s ⟨hs.1, hs.2.trans hΔt_le⟩]
    exact (hM_Ψ0 (t, s) ⟨ht_mem, ⟨hs.1, hs.2.trans hΔt_le⟩⟩).trans (le_max_left _ _)
  have hrem_U := norm_cubic_taylor_remainder_on_Icc_le hT hΔt ht0 htT hU (M₄ := M_U4) fun τ hτ ↦
    (hM_U0 τ hτ).trans (le_max_left _ _)
  let R_Ψ := Ψ Δt - Ψ 0 - Δt • derivWithin Ψ s_loc 0 -
    (Δt ^ 2 / 2 : ℝ) • iteratedDerivWithin 2 Ψ s_loc 0
  let R_U := U (t + Δt) - U t - Δt • iteratedDerivWithin 1 U (Icc 0 T) t -
    (Δt ^ 2 / 2 : ℝ) • iteratedDerivWithin 2 U (Icc 0 T) t -
    (Δt ^ 3 / 6 : ℝ) • iteratedDerivWithin 3 U (Icc 0 T) t
  have hsplit : ssprk3Step G Δt (U t) - U (t + Δt) = Δt • R_Ψ - R_U := by
    rw [ssprk3Step_eq_add_smul_incrementCurve]
    dsimp [R_Ψ, R_U, Ψ, s_loc]; rw [hΨ0, hΨ1, hΨ2, hU1, hU2, hU3]; module
  rw [hsplit]
  calc ‖Δt • R_Ψ - R_U‖ ≤ ‖Δt • R_Ψ‖ + ‖R_U‖ := norm_sub_le _ _
    _ = Δt * ‖R_Ψ‖ + ‖R_U‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΔt]
    _ ≤ Δt * (M_Ψ3 / 6 * Δt ^ 3) + M_U4 / 24 * Δt ^ 4 :=
      add_le_add (mul_le_mul_of_nonneg_left hrem_Ψ hΔt.le) hrem_U
    _ = (M_Ψ3 / 6 + M_U4 / 24) * Δt ^ 4 := by ring

private theorem ssprk3_stages_diff_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → E} {S : Set E} {u v : E} {K_L h : ℝ} (hKL : 0 ≤ K_L) (hh : 0 ≤ h)
    (hu : u ∈ S) (hv : v ∈ S) (hu1 : ssprk3Stage1 L h u ∈ S) (hv1 : ssprk3Stage1 L h v ∈ S)
    (hL : ∀ a ∈ S, ∀ b ∈ S, ‖L a - L b‖ ≤ K_L * ‖a - b‖) :
    ‖ssprk3Stage1 L h u - ssprk3Stage1 L h v‖ ≤ (1 + h * K_L) * ‖u - v‖ ∧
      ‖ssprk3Stage2 L h u - ssprk3Stage2 L h v‖ ≤
        (1 + h / 2 * K_L + h ^ 2 / 4 * K_L ^ 2) * ‖u - v‖ := by
  have hs1 : ‖ssprk3Stage1 L h u - ssprk3Stage1 L h v‖ ≤ (1 + h * K_L) * ‖u - v‖ := by
    have heq : ssprk3Stage1 L h u - ssprk3Stage1 L h v = (u - v) + h • (L u - L v) := by
      rw [ssprk3Stage1_eq, ssprk3Stage1_eq, smul_sub]; abel
    rw [heq]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    linarith [mul_le_mul_of_nonneg_left (hL u hu v hv) hh]
  have hs2 : ‖ssprk3Stage2 L h u - ssprk3Stage2 L h v‖ ≤
      (1 + h / 2 * K_L + h ^ 2 / 4 * K_L ^ 2) * ‖u - v‖ := by
    have heq : ssprk3Stage2 L h u - ssprk3Stage2 L h v = (u - v) + (h / 4 : ℝ) • (L u - L v) +
        (h / 4 : ℝ) • (L (ssprk3Stage1 L h u) - L (ssprk3Stage1 L h v)) := by
      rw [ssprk3Stage2_expanded, ssprk3Stage2_expanded, smul_sub, smul_sub]; abel
    rw [heq]; have hq : 0 ≤ h / 4 := by linarith
    have htri := (norm_add_le ((u - v) + (h / 4 : ℝ) • (L u - L v))
      ((h / 4 : ℝ) • (L (ssprk3Stage1 L h u) - L (ssprk3Stage1 L h v)))).trans
      (add_le_add (norm_add_le (u - v) ((h / 4 : ℝ) • (L u - L v))) le_rfl)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq] at htri
    have hb1 := mul_le_mul_of_nonneg_left (hL u hu v hv) hq
    have hb2 := mul_le_mul_of_nonneg_left ((hL _ hu1 _ hv1).trans
      (mul_le_mul_of_nonneg_left hs1 hKL)) hq
    linarith [show ‖u - v‖ + h / 4 * (K_L * ‖u - v‖) +
      h / 4 * (K_L * ((1 + h * K_L) * ‖u - v‖)) =
      (1 + h / 2 * K_L + h ^ 2 / 4 * K_L ^ 2) * ‖u - v‖ by ring]
  exact ⟨hs1, hs2⟩

private theorem ssprk3IncrementCurve_diff_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → E} {S : Set E} {u v : E} {K_L h : ℝ} (hKL : 0 ≤ K_L) (hh : 0 ≤ h)
    (hu : u ∈ S) (hv : v ∈ S) (hu1 : ssprk3Stage1 L h u ∈ S) (hv1 : ssprk3Stage1 L h v ∈ S)
    (hu2 : ssprk3Stage2 L h u ∈ S) (hv2 : ssprk3Stage2 L h v ∈ S)
    (hL : ∀ a ∈ S, ∀ b ∈ S, ‖L a - L b‖ ≤ K_L * ‖a - b‖) :
    ‖ssprk3IncrementCurve L u h - ssprk3IncrementCurve L v h‖ ≤
      (K_L + (1 / 2 : ℝ) * h * K_L ^ 2 + (1 / 6 : ℝ) * h ^ 2 * K_L ^ 3) * ‖u - v‖ := by
  obtain ⟨hs1, hs2⟩ := ssprk3_stages_diff_on hKL hh hu hv hu1 hv1 hL
  have hinc : ssprk3IncrementCurve L u h - ssprk3IncrementCurve L v h =
      (1 / 6 : ℝ) • (L u - L v) + (1 / 6 : ℝ) • (L (ssprk3Stage1 L h u) - L (ssprk3Stage1 L h v)) +
        (2 / 3 : ℝ) • (L (ssprk3Stage2 L h u) - L (ssprk3Stage2 L h v)) := by
    rw [ssprk3IncrementCurve_def, ssprk3IncrementCurve_def, smul_sub, smul_sub, smul_sub]; abel
  rw [hinc]
  have htri := (norm_add_le ((1 / 6 : ℝ) • (L u - L v) +
      (1 / 6 : ℝ) • (L (ssprk3Stage1 L h u) - L (ssprk3Stage1 L h v)))
      ((2 / 3 : ℝ) • (L (ssprk3Stage2 L h u) - L (ssprk3Stage2 L h v)))).trans
    (add_le_add (norm_add_le ((1 / 6 : ℝ) • (L u - L v))
      ((1 / 6 : ℝ) • (L (ssprk3Stage1 L h u) - L (ssprk3Stage1 L h v)))) le_rfl)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
    abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at htri
  have hb0 := mul_le_mul_of_nonneg_left (hL u hu v hv) (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hb1 := mul_le_mul_of_nonneg_left ((hL _ hu1 _ hv1).trans
    (mul_le_mul_of_nonneg_left hs1 hKL)) (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hb2 := mul_le_mul_of_nonneg_left ((hL _ hu2 _ hv2).trans
    (mul_le_mul_of_nonneg_left hs2 hKL)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  linarith [show 1 / 6 * (K_L * ‖u - v‖) + 1 / 6 * (K_L * ((1 + h * K_L) * ‖u - v‖)) +
    2 / 3 * (K_L * ((1 + h / 2 * K_L + h ^ 2 / 4 * K_L ^ 2) * ‖u - v‖)) =
    (K_L + (1 / 2 : ℝ) * h * K_L ^ 2 + (1 / 6 : ℝ) * h ^ 2 * K_L ^ 3) * ‖u - v‖ by ring]

private theorem lip_on_closedBall_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {G : E → F}
    {x₀ : E} {r K : ℝ} (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 1 G Ω) (hK : 0 ≤ K)
    (hsub : Metric.closedBall x₀ r ⊆ Ω)
    (hbd : ∀ x ∈ Metric.closedBall x₀ r, ‖fderiv ℝ G x‖ ≤ K) :
    ∀ a ∈ Metric.closedBall x₀ r, ∀ b ∈ Metric.closedBall x₀ r, ‖G a - G b‖ ≤ K * ‖a - b‖ := by
  intro a ha b hb
  have hlip : LipschitzOnWith K.toNNReal G (Metric.closedBall x₀ r) :=
    (convex_closedBall x₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hG.contDiffAt (hΩ.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K hK]; exact hbd x hx)
  simpa [dist_eq_norm, Real.coe_toNNReal K hK] using hlip.dist_le_mul a ha b hb

/-- Global `K_L`-Lipschitz `L` implies `HasLipschitzIncrement` for `ssprk3Step L`. -/
theorem hasLipschitzIncrement_ssprk3Step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → E} {K_L h₀ : ℝ} (hKL : 0 ≤ K_L) (hL : ∀ u v : E, ‖L u - L v‖ ≤ K_L * ‖u - v‖) :
    HasLipschitzIncrement (fun h u ↦ ssprk3Step L h u) h₀
      (K_L + (1 / 2 : ℝ) * h₀ * K_L ^ 2 + (1 / 6 : ℝ) * h₀ ^ 2 * K_L ^ 3) := by
  rw [hasLipschitzIncrement_iff]; intro h hh u v
  rw [oneStepIncrement_of_ne_zero _ hh.1.ne', oneStepIncrement_of_ne_zero _ hh.1.ne',
    ssprk3Step_eq_add_smul_incrementCurve, ssprk3Step_eq_add_smul_incrementCurve,
    add_sub_cancel_left, add_sub_cancel_left, smul_smul, smul_smul, inv_mul_cancel₀ hh.1.ne',
    one_smul, one_smul]
  have hinc := ssprk3IncrementCurve_diff_on (S := univ) hKL hh.1.le (mem_univ u) (mem_univ v)
    (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) (fun a _ b _ ↦ hL a b)
  have hmono : K_L + (1 / 2 : ℝ) * h * K_L ^ 2 + (1 / 6 : ℝ) * h ^ 2 * K_L ^ 3 ≤
      K_L + (1 / 2 : ℝ) * h₀ * K_L ^ 2 + (1 / 6 : ℝ) * h₀ ^ 2 * K_L ^ 3 := by
    have hsq := pow_le_pow_left₀ hh.1.le hh.2 2
    nlinarith [hh.2, sq_nonneg K_L, pow_nonneg hKL 3]
  exact hinc.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))

private theorem discrete_gronwall_on_tube {E : Type*} [NormedAddCommGroup E] {Φ : ℝ → E → E}
    {z : ℝ → E} {h Λ C_loc rho : ℝ} {p n : ℕ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (h_small : C_loc * h ^ p * gronwallEnvelope Λ (n * h) ≤ rho)
    (hstab : ∀ m < n, ∀ u : E, ‖u - z (m * h)‖ ≤ rho →
      ‖Φ h u - Φ h (z (m * h))‖ ≤ (1 + h * Λ) * ‖u - z (m * h)‖)
    (hloc : ∀ m < n, ‖Φ h (z (m * h)) - z (((m : ℝ) + 1) * h)‖ ≤ C_loc * h ^ (p + 1)) :
    ∀ k ≤ n, ‖(Φ h)^[k] (z 0) - z (k * h)‖ ≤
      C_loc * h ^ p * gronwallEnvelope Λ (k * h) ∧ ‖(Φ h)^[k] (z 0) - z (k * h)‖ ≤ rho := by
  have hmul_le : ∀ m : ℕ, h * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j ≤
      gronwallEnvelope Λ (m * h) := fun m ↦ by
    rcases hΛ.eq_or_lt with hΛ0 | hΛ_pos
    · rw [← hΛ0]; simp [mul_comm]
    · rcases hh.eq_or_lt with hh0 | hh_pos
      · rw [← hh0]; simp
      · have hhΛ_pos : 0 < h * Λ := mul_pos hh_pos hΛ_pos
        rw [geom_sum_eq (by linarith), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
        have hpow : (1 + h * Λ) ^ m ≤ Real.exp (Λ * (m * h)) := calc
          (1 + h * Λ) ^ m ≤ (Real.exp (h * Λ)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) m
          _ = Real.exp (Λ * (m * h)) := by rw [← Real.exp_nat_mul]; ring_nf
        have hident : h * (((1 + h * Λ) ^ m - 1) / (1 + h * Λ - 1)) =
            ((1 + h * Λ) ^ m - 1) / Λ := by
          have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
        rw [hident]; exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le
  have henv_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → gronwallEnvelope Λ a ≤ gronwallEnvelope Λ b := by
    intro a b ha hab
    rcases hΛ.eq_or_lt with hΛ0 | hΛ_pos
    · rw [← hΛ0]; simpa using hab
    · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hΛ_pos.le)) 1)
        hΛ_pos.le
  have hstep : ∀ k ≤ n, ‖(Φ h)^[k] (z 0) - z (k * h)‖ ≤
      C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j := by
    intro k hk; induction k with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := hk; have hm_ih := ih hm_lt.le
      have hm_rho : ‖(Φ h)^[m] (z 0) - z (m * h)‖ ≤ rho := hm_ih.trans (by
        rw [show C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j =
          C_loc * h ^ p * (h * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) by rw [pow_succ]; ring]
        exact (mul_le_mul_of_nonneg_left (hmul_le m) (mul_nonneg hC (pow_nonneg hh p))).trans
          ((mul_le_mul_of_nonneg_left (henv_mono (mul_nonneg (Nat.cast_nonneg m) hh)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_lt.le) hh))
            (mul_nonneg hC (pow_nonneg hh p))).trans h_small))
      rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      have hsplit : Φ h ((Φ h)^[m] (z 0)) - z (((m : ℝ) + 1) * h) =
          (Φ h ((Φ h)^[m] (z 0)) - Φ h (z (m * h))) +
            (Φ h (z (m * h)) - z (((m : ℝ) + 1) * h)) := by abel
      calc ‖Φ h ((Φ h)^[m] (z 0)) - z (((m : ℝ) + 1) * h)‖
          ≤ ‖Φ h ((Φ h)^[m] (z 0)) - Φ h (z (m * h))‖ +
              ‖Φ h (z (m * h)) - z (((m : ℝ) + 1) * h)‖ := hsplit ▸ norm_add_le _ _
        _ ≤ (1 + h * Λ) * ‖(Φ h)^[m] (z 0) - z (m * h)‖ + C_loc * h ^ (p + 1) :=
          add_le_add (hstab m hm_lt ((Φ h)^[m] (z 0)) hm_rho) (hloc m hm_lt)
        _ ≤ (1 + h * Λ) * (C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) +
              C_loc * h ^ (p + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hm_ih (by positivity)) le_rfl
        _ = C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range (m + 1), (1 + h * Λ) ^ j := by
          rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring
  intro k hk
  have h1 : ‖(Φ h)^[k] (z 0) - z (k * h)‖ ≤ C_loc * h ^ p * gronwallEnvelope Λ (k * h) :=
    (hstep k hk).trans (by
      rw [show C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j =
        C_loc * h ^ p * (h * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j) by rw [pow_succ]; ring]
      exact mul_le_mul_of_nonneg_left (hmul_le k) (mul_nonneg hC (pow_nonneg hh p)))
  have h2 : ‖(Φ h)^[k] (z 0) - z (k * h)‖ ≤ rho := h1.trans ((mul_le_mul_of_nonneg_left
    (henv_mono (mul_nonneg (Nat.cast_nonneg k) hh)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh))
    (mul_nonneg hC (pow_nonneg hh p))).trans h_small)
  exact ⟨h1, h2⟩

/-- **Fully discrete `O(Δt^4)` local and `O(Δt^3)` global SSP–RK3 mass drift** on an open
admissible domain `Ω`. -/
theorem rem_ssprk3_local_and_global_mass_drift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {L : E → E} {F M : E → ℝ} {U : ℝ → E} {T : ℝ} (hT : 0 < T) (hΩ : IsOpen Ω)
    (hL_c3 : ContDiffOn ℝ 3 L Ω) (hF_c3 : ContDiffOn ℝ 3 F Ω) (hM_c1 : ContDiffOn ℝ 1 M Ω)
    (hU : ContDiffOn ℝ 4 U (Icc 0 T)) (hU_mem : ∀ t ∈ Icc 0 T, U t ∈ Ω)
    (hU_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (L (U t)) (Icc 0 T) t)
    (hMU_bal : ∀ t ∈ Icc 0 T, HasDerivWithinAt (M ∘ U) (-F (U t)) (Icc 0 T) t) :
    (∃ h₁ > 0, ∃ C_step ≥ 0, ∀ {t Δt : ℝ}, 0 ≤ t → 0 < Δt → Δt ≤ h₁ → t + Δt ≤ T →
      U t ∈ Ω ∧ ssprk3Stage1 L Δt (U t) ∈ Ω ∧ ssprk3Stage2 L Δt (U t) ∈ Ω ∧
        ssprk3Step L Δt (U t) ∈ Ω ∧
        |(M (ssprk3Step L Δt (U t)) - M (U t)) + ssprk3BoundaryFluxIncrement L F Δt (U t)| ≤
          C_step * Δt ^ 4) ∧
    (∃ h₂ > 0, ∃ C_traj ≥ 0, ∃ C_glob ≥ 0, ∀ {Δt : ℝ} {n : ℕ}, Δt ∈ Ioc 0 h₂ → (n : ℝ) * Δt ≤ T →
      let U_h : ℕ → E := fun k ↦ (ssprk3Step L Δt)^[k] (U 0)
      let B_h : ℝ := ssprk3AccumBoundaryFlux L F (fun _ ↦ Δt) U_h n
      (∀ k ≤ n, U_h k ∈ Ω ∧
          (k < n → ssprk3Stage1 L Δt (U_h k) ∈ Ω ∧ ssprk3Stage2 L Δt (U_h k) ∈ Ω)) ∧
        ‖U_h n - U (n * Δt)‖ ≤ C_traj * Δt ^ 3 ∧
        |B_h - ∫ t in (0 : ℝ)..(n * Δt), F (U t)| ≤ C_traj * Δt ^ 3 ∧
        |M (U_h n) - M (U 0) + B_h| ≤ C_glob * Δt ^ 3 ∧
        (0 < M (U 0) →
          normalizedMassDrift (M (U 0)) (M (U_h n)) B_h ≤ (C_glob / M (U 0)) * Δt ^ 3)) := by
  let G_aug : E × ℝ → E × ℝ := fun p ↦ (L p.1, F p.1)
  let Ω_aug : Set (E × ℝ) := Ω ×ˢ univ
  have hG_c3 : ContDiffOn ℝ 3 G_aug Ω_aug :=
    (hL_c3.comp (contDiffOn_fst (s := Ω_aug)) (fun _ hp ↦ hp.1)).prodMk
      (hF_c3.comp (contDiffOn_fst (s := Ω_aug)) (fun _ hp ↦ hp.1))
  let b : ℝ → ℝ := fun t ↦ M (U 0) - M (U t)
  have hb_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (F (U t)) (Icc 0 T) t := fun t ht ↦ by
    simpa [b] using (hMU_bal t ht).const_sub (M (U 0))
  have hb_c4 : ContDiffOn ℝ 4 b (Icc 0 T) := by
    have hs_uniq := uniqueDiffOn_Icc hT
    refine (contDiffOn_succ_iff_derivWithin (n := 3) hs_uniq).mpr
      ⟨fun t ht ↦ (hb_deriv t ht).differentiableWithinAt, by simp,
        (hF_c3.comp (hU.of_le (by norm_num)) hU_mem).congr
          fun t ht ↦ (hb_deriv t ht).derivWithin (hs_uniq t ht)⟩
  let z : ℝ → E × ℝ := fun t ↦ (U t, b t)
  obtain ⟨h₁_lte, hh₁_lte, C_aug, hC_aug_nn, hC_aug⟩ := ssprk3Step_uniform_local_error_on_Icc hT
    (hΩ.prod isOpen_univ) hG_c3 (hU.prodMk hb_c4) (fun t ht ↦ ⟨hU_mem t ht, mem_univ _⟩)
    (fun t ht ↦ (hU_ode t ht).prodMk (hb_deriv t ht))
  obtain ⟨r_L, M_L, K_L, hr_L, hML_nn, hKL_nn, hL_ball, hL_bd⟩ :=
    exists_compact_tube_bounds hT hΩ (hL_c3.of_le (by norm_num)) hU.continuousOn hU_mem
  obtain ⟨r_F, _, K_F, hr_F, _, hKF_nn, _, hF_bd⟩ :=
    exists_compact_tube_bounds hT hΩ (hF_c3.of_le (by norm_num)) hU.continuousOn hU_mem
  obtain ⟨r_M, _, K_M, hr_M, _, hKM_nn, _, hM_bd⟩ :=
    exists_compact_tube_bounds hT hΩ hM_c1 hU.continuousOn hU_mem
  let r : ℝ := min r_L (min r_F r_M)
  have hr_pos : 0 < r := lt_min hr_L (lt_min hr_F hr_M)
  have hr_L_le : r ≤ r_L := min_le_left _ _
  have hr_F_le : r ≤ r_F := (min_le_right _ _).trans (min_le_left _ _)
  have hr_M_le : r ≤ r_M := (min_le_right _ _).trans (min_le_right _ _)
  have hball_Ω : ∀ t ∈ Icc 0 T, Metric.closedBall (U t) r ⊆ Ω := fun t ht ↦
    (Metric.closedBall_subset_closedBall hr_L_le).trans (hL_ball t ht)
  have hM_lip_ball : ∀ t ∈ Icc 0 T, ∀ a ∈ Metric.closedBall (U t) r,
      ∀ b' ∈ Metric.closedBall (U t) r, |M a - M b'| ≤ K_M * ‖a - b'‖ := fun t ht a ha b' hb' ↦
    lip_on_closedBall_of_contDiffOn hΩ hM_c1 hKM_nn (hball_Ω t ht)
      (fun x hx ↦ (hM_bd x ⟨t, ht, Metric.closedBall_subset_closedBall hr_M_le hx⟩).2) a ha b' hb'
  have hL_lip_ball : ∀ t ∈ Icc 0 T, ∀ a ∈ Metric.closedBall (U t) r,
      ∀ b' ∈ Metric.closedBall (U t) r, ‖L a - L b'‖ ≤ K_L * ‖a - b'‖ := fun t ht a ha b' hb' ↦
    lip_on_closedBall_of_contDiffOn hΩ (hL_c3.of_le (by norm_num)) hKL_nn (hball_Ω t ht)
      (fun x hx ↦ (hL_bd x ⟨t, ht, Metric.closedBall_subset_closedBall hr_L_le hx⟩).2) a ha b' hb'
  have hF_lip_ball : ∀ t ∈ Icc 0 T, ∀ a ∈ Metric.closedBall (U t) r,
      ∀ b' ∈ Metric.closedBall (U t) r, |F a - F b'| ≤ K_F * ‖a - b'‖ := fun t ht a ha b' hb' ↦
    lip_on_closedBall_of_contDiffOn hΩ (hF_c3.of_le (by norm_num)) hKF_nn (hball_Ω t ht)
      (fun x hx ↦ (hF_bd x ⟨t, ht, Metric.closedBall_subset_closedBall hr_F_le hx⟩).2) a ha b' hb'
  let h₁ : ℝ := min h₁_lte (Real.sqrt (Real.sqrt (r / (C_aug + 1))))
  have hh₁_pos : 0 < h₁ := lt_min hh₁_lte (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr
    (div_pos hr_pos (by positivity))))
  refine ⟨⟨h₁, hh₁_pos, (K_M + 1) * C_aug, by positivity, fun {t Δt} ht0 hΔt hΔt_le htT ↦ ?_⟩, ?_⟩
  · have ht_mem : t ∈ Icc 0 T := ⟨ht0, by linarith⟩
    have htΔt_mem : t + Δt ∈ Icc 0 T := ⟨by linarith, htT⟩
    have hstep := hC_aug ht0 hΔt (hΔt_le.trans (min_le_left _ _)) htT
    have haug_eq : ssprk3Step G_aug Δt (z t) - z (t + Δt) = (ssprk3Step L Δt (U t) - U (t + Δt),
        (M (U (t + Δt)) - M (U t)) + ssprk3BoundaryFluxIncrement L F Δt (U t)) := by
      dsimp [z, b, G_aug]; rw [ssprk3Step_augmented]; ext <;> [rfl; (dsimp; ring)]
    have hstep_n := hstep.2.2.2
    change ‖ssprk3Step G_aug Δt (z t) - z (t + Δt)‖ ≤ C_aug * Δt ^ 4 at hstep_n
    rw [haug_eq] at hstep_n
    have h1 : ‖ssprk3Step L Δt (U t) - U (t + Δt)‖ ≤ C_aug * Δt ^ 4 :=
      (norm_fst_le _).trans hstep_n
    have h2 : |(M (U (t + Δt)) - M (U t)) + ssprk3BoundaryFluxIncrement L F Δt (U t)| ≤
        C_aug * Δt ^ 4 := by simpa [Real.norm_eq_abs] using (norm_snd_le _).trans hstep_n
    have hΔt4 : Δt ^ 4 ≤ r / (C_aug + 1) := by
      have hsq : Δt ^ 2 ≤ Real.sqrt (r / (C_aug + 1)) :=
        (pow_le_pow_left₀ hΔt.le (hΔt_le.trans (min_le_right _ _)) 2).trans_eq
          (Real.sq_sqrt (Real.sqrt_nonneg _))
      calc Δt ^ 4 = (Δt ^ 2) ^ 2 := by ring
        _ ≤ (Real.sqrt (r / (C_aug + 1))) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ = r / (C_aug + 1) := Real.sq_sqrt (div_nonneg hr_pos.le (by positivity))
    have h_in_ball : ssprk3Step L Δt (U t) ∈ Metric.closedBall (U (t + Δt)) r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖ssprk3Step L Δt (U t) - U (t + Δt)‖ ≤ C_aug * Δt ^ 4 := h1
        _ ≤ C_aug * (r / (C_aug + 1)) := mul_le_mul_of_nonneg_left hΔt4 hC_aug_nn
        _ ≤ r := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hr_pos]
    have hs1_eq : (ssprk3Stage1 G_aug Δt (z t)).1 = ssprk3Stage1 L Δt (U t) := by
      rw [ssprk3Stage1_eq, ssprk3Stage1_eq]; rfl
    have hs2_eq : (ssprk3Stage2 G_aug Δt (z t)).1 = ssprk3Stage2 L Δt (U t) := by
      rw [ssprk3Stage2_expanded, ssprk3Stage2_expanded]; dsimp [G_aug]; rw [hs1_eq]
    have hsplit : (M (ssprk3Step L Δt (U t)) - M (U t)) + ssprk3BoundaryFluxIncrement L F Δt (U t) =
        (M (ssprk3Step L Δt (U t)) - M (U (t + Δt))) +
          ((M (U (t + Δt)) - M (U t)) + ssprk3BoundaryFluxIncrement L F Δt (U t)) := by ring
    refine ⟨hU_mem t ht_mem, by have hs := hstep.2.1.1; rwa [hs1_eq] at hs,
      by have hs := hstep.2.2.1.1; rwa [hs2_eq] at hs, hball_Ω (t + Δt) htΔt_mem h_in_ball,
      ?_⟩
    rw [hsplit]
    calc |(M (ssprk3Step L Δt (U t)) - M (U (t + Δt))) +
          ((M (U (t + Δt)) - M (U t)) + ssprk3BoundaryFluxIncrement L F Δt (U t))|
        ≤ |M (ssprk3Step L Δt (U t)) - M (U (t + Δt))| +
            |(M (U (t + Δt)) - M (U t)) + ssprk3BoundaryFluxIncrement L F Δt (U t)| :=
          abs_add_le _ _
      _ ≤ K_M * (C_aug * Δt ^ 4) + C_aug * Δt ^ 4 :=
        add_le_add ((hM_lip_ball (t + Δt) htΔt_mem _ h_in_ball _
          (Metric.mem_closedBall_self hr_pos.le)).trans
          (mul_le_mul_of_nonneg_left h1 hKM_nn)) h2
      _ = (K_M + 1) * C_aug * Δt ^ 4 := by ring
  · let K_G : ℝ := max K_L K_F
    have hKG_nn : 0 ≤ K_G := le_trans hKL_nn (le_max_left _ _)
    let h_step_lim : ℝ := min h₁_lte (r / (2 * (M_L + 1)))
    have hh_step_pos : 0 < h_step_lim := lt_min hh₁_lte (div_pos hr_pos (by positivity))
    let Λ_G : ℝ := K_G + (1 / 2 : ℝ) * h_step_lim * K_G ^ 2 +
      (1 / 6 : ℝ) * h_step_lim ^ 2 * K_G ^ 3
    have hΛ_nn : 0 ≤ Λ_G := by dsimp [Λ_G]; positivity
    let C_traj : ℝ := C_aug * gronwallEnvelope Λ_G T
    have hC_traj_nn : 0 ≤ C_traj := mul_nonneg hC_aug_nn (gronwallEnvelope_nonneg hΛ_nn hT.le)
    let h₂ : ℝ := min h_step_lim ((r / 2 / (C_traj + 1)) ^ (1 / 3 : ℝ))
    have hh₂_pos : 0 < h₂ := lt_min hh_step_pos (Real.rpow_pos_of_pos
      (div_pos (half_pos hr_pos) (by positivity)) _)
    refine ⟨h₂, hh₂_pos, C_traj, hC_traj_nn, (K_M + 1) * C_traj, by positivity,
      fun {Δt n} hΔt hnT ↦ ?_⟩
    intro U_h B_h
    have hz0 : z 0 = (U 0, 0) := by simp [z, b]
    have haug_it : ∀ k : ℕ, (ssprk3Step G_aug Δt)^[k] (z 0) =
        (U_h k, ssprk3AccumBoundaryFlux L F (fun _ ↦ Δt) U_h k) := fun k ↦ by
      rw [hz0]; exact ssprk3Step_augmented_iterate L F Δt (U 0) k
    have hΔt_h1 : Δt ≤ h₁_lte := hΔt.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hΔt_step : Δt * M_L ≤ r / 2 := by
      have h2 : r / (2 * (M_L + 1)) * M_L ≤ r / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith [hr_pos]
      exact (mul_le_mul_of_nonneg_right (hΔt.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
        hML_nn).trans h2
    have hΔt3_rho : C_traj * Δt ^ 3 ≤ r / 2 := by
      have h3 : Δt ^ 3 ≤ r / 2 / (C_traj + 1) := calc
        Δt ^ 3 ≤ ((r / 2 / (C_traj + 1)) ^ (1 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hΔt.1.le (hΔt.2.trans (min_le_right _ _)) 3
        _ = ((r / 2 / (C_traj + 1)) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by norm_cast
        _ = r / 2 / (C_traj + 1) := by
          rw [← Real.rpow_mul (div_nonneg (half_pos hr_pos).le (by positivity))]; norm_num
      calc C_traj * Δt ^ 3 ≤ C_traj * (r / 2 / (C_traj + 1)) :=
          mul_le_mul_of_nonneg_left h3 hC_traj_nn
        _ ≤ r / 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hr_pos]
    have henv_mono : gronwallEnvelope Λ_G (n * Δt) ≤ gronwallEnvelope Λ_G T := by
      rcases hΛ_nn.eq_or_lt with hΛ0 | hΛ_pos
      · rw [← hΛ0]; simpa using hnT
      · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT hΛ_pos.le)) 1)
          hΛ_pos.le
    have h_small : C_aug * Δt ^ 3 * gronwallEnvelope Λ_G (n * Δt) ≤ r / 2 := by
      calc C_aug * Δt ^ 3 * gronwallEnvelope Λ_G (n * Δt)
          ≤ C_aug * Δt ^ 3 * gronwallEnvelope Λ_G T :=
            mul_le_mul_of_nonneg_left henv_mono (mul_nonneg hC_aug_nn (pow_nonneg hΔt.1.le 3))
        _ = C_traj * Δt ^ 3 := by dsimp [C_traj]; ring
        _ ≤ r / 2 := hΔt3_rho
    have hloc_m : ∀ m < n,
        ‖ssprk3Step G_aug Δt (z (m * Δt)) - z (((m : ℝ) + 1) * Δt)‖ ≤ C_aug * Δt ^ (3 + 1) := by
      intro m hm
      have hm_le : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hm
      have hmT : (m : ℝ) * Δt + Δt ≤ T := by linarith [mul_le_mul_of_nonneg_right hm_le hΔt.1.le]
      simpa [show ((m : ℝ) + 1) * Δt = m * Δt + Δt by ring] using
        (hC_aug (mul_nonneg (Nat.cast_nonneg m) hΔt.1.le) hΔt.1 hΔt_h1 hmT).2.2.2
    have hstab_m : ∀ m < n, ∀ p : E × ℝ, ‖p - z (m * Δt)‖ ≤ r / 2 →
        ‖ssprk3Step G_aug Δt p - ssprk3Step G_aug Δt (z (m * Δt))‖ ≤
          (1 + Δt * Λ_G) * ‖p - z (m * Δt)‖ := by
      intro m hm p hp
      have hm_le : (m : ℝ) ≤ n := by exact_mod_cast hm.le
      have hmT : (m : ℝ) * Δt ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg m) hΔt.1.le,
        (mul_le_mul_of_nonneg_right hm_le hΔt.1.le).trans hnT⟩
      have hp1 : p.1 ∈ Metric.closedBall (U (m * Δt)) (r / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_fst_le (p - z (m * Δt))).trans hp
      have hL_bd_ball : ∀ y ∈ Metric.closedBall (U (m * Δt)) r, ‖L y‖ ≤ M_L := fun y hy ↦
        (hL_bd y ⟨m * Δt, hmT, Metric.closedBall_subset_closedBall hr_L_le hy⟩).1
      have hp_st := ssprk3_stages_in_ball hML_nn hΔt.1.le hp1 hL_bd_ball hΔt_step
      have hz_st := ssprk3_stages_in_ball hML_nn hΔt.1.le
        (Metric.mem_closedBall_self (by positivity)) hL_bd_ball hΔt_step
      have hL_lip_m := hL_lip_ball (m * Δt) hmT
      have hF_lip_m := hF_lip_ball (m * Δt) hmT
      have hΔt_le : Δt ≤ h_step_lim := hΔt.2.trans (min_le_left _ _)
      have hinc_L := ssprk3IncrementCurve_diff_on hKL_nn hΔt.1.le hp_st.1 hz_st.1 hp_st.2.1
        hz_st.2.1 hp_st.2.2 hz_st.2.2 hL_lip_m
      have hKL_G : K_L ≤ K_G := le_max_left _ _
      have hKF_G : K_F ≤ K_G := le_max_right _ _
      have h_fst : ‖ssprk3Step L Δt p.1 - ssprk3Step L Δt (U (m * Δt))‖ ≤
          (1 + Δt * Λ_G) * ‖p - z (m * Δt)‖ := by
        have h1 : (1 / 2 : ℝ) * Δt * K_L ^ 2 ≤ (1 / 2 : ℝ) * h_step_lim * K_G ^ 2 := by
          gcongr
        have h2 : (1 / 6 : ℝ) * Δt ^ 2 * K_L ^ 3 ≤ (1 / 6 : ℝ) * h_step_lim ^ 2 * K_G ^ 3 := by
          gcongr; exact hΔt.1.le
        have hmono : K_L + (1 / 2 : ℝ) * Δt * K_L ^ 2 + (1 / 6 : ℝ) * Δt ^ 2 * K_L ^ 3 ≤ Λ_G :=
          add_le_add (add_le_add hKL_G h1) h2
        rw [ssprk3Step_eq_add_smul_incrementCurve, ssprk3Step_eq_add_smul_incrementCurve]
        have hsp : (p.1 + Δt • ssprk3IncrementCurve L p.1 Δt) -
            (U (m * Δt) + Δt • ssprk3IncrementCurve L (U (m * Δt)) Δt) =
            (p.1 - U (m * Δt)) + Δt • (ssprk3IncrementCurve L p.1 Δt -
              ssprk3IncrementCurve L (U (m * Δt)) Δt) := by rw [smul_sub]; abel
        rw [hsp]
        have hinc_bd : ‖ssprk3IncrementCurve L p.1 Δt - ssprk3IncrementCurve L (U (m * Δt)) Δt‖ ≤
            Λ_G * ‖p - z (m * Δt)‖ :=
          (hinc_L.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (norm_fst_le (p - z (m * Δt))) hΛ_nn)
        calc ‖(p.1 - U (m * Δt)) + Δt • (ssprk3IncrementCurve L p.1 Δt -
              ssprk3IncrementCurve L (U (m * Δt)) Δt)‖
            ≤ ‖p.1 - U (m * Δt)‖ + Δt * ‖ssprk3IncrementCurve L p.1 Δt -
                ssprk3IncrementCurve L (U (m * Δt)) Δt‖ := by
              have hna := norm_add_le (p.1 - U (m * Δt))
                (Δt • (ssprk3IncrementCurve L p.1 Δt - ssprk3IncrementCurve L (U (m * Δt)) Δt))
              rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hΔt.1] at hna
          _ ≤ ‖p - z (m * Δt)‖ + Δt * (Λ_G * ‖p - z (m * Δt)‖) :=
            add_le_add (norm_fst_le (p - z (m * Δt))) (mul_le_mul_of_nonneg_left hinc_bd hΔt.1.le)
          _ = (1 + Δt * Λ_G) * ‖p - z (m * Δt)‖ := by ring
      obtain ⟨hs1_d, hs2_d⟩ := ssprk3_stages_diff_on hKL_nn hΔt.1.le hp_st.1 hz_st.1 hp_st.2.1
        hz_st.2.1 hL_lip_m
      have hB_diff : |ssprk3BoundaryFluxIncrement L F Δt p.1 -
          ssprk3BoundaryFluxIncrement L F Δt (U (m * Δt))| ≤ Δt * Λ_G * ‖p - z (m * Δt)‖ := by
        have heq : ssprk3BoundaryFluxIncrement L F Δt p.1 -
            ssprk3BoundaryFluxIncrement L F Δt (U (m * Δt)) =
            Δt * ((1 / 6 : ℝ) * (F p.1 - F (U (m * Δt))) +
              (1 / 6 : ℝ) * (F (ssprk3Stage1 L Δt p.1) - F (ssprk3Stage1 L Δt (U (m * Δt)))) +
              (2 / 3 : ℝ) * (F (ssprk3Stage2 L Δt p.1) - F (ssprk3Stage2 L Δt (U (m * Δt))))) := by
          rw [ssprk3BoundaryFluxIncrement_def, ssprk3BoundaryFluxIncrement_def]; ring
        rw [heq, abs_mul, abs_of_pos hΔt.1]
        have htri := (abs_add_le ((1 / 6 : ℝ) * (F p.1 - F (U (m * Δt))) +
            (1 / 6 : ℝ) * (F (ssprk3Stage1 L Δt p.1) - F (ssprk3Stage1 L Δt (U (m * Δt)))))
            ((2 / 3 : ℝ) * (F (ssprk3Stage2 L Δt p.1) - F (ssprk3Stage2 L Δt (U (m * Δt)))))).trans
          (add_le_add (abs_add_le ((1 / 6 : ℝ) * (F p.1 - F (U (m * Δt))))
            ((1 / 6 : ℝ) * (F (ssprk3Stage1 L Δt p.1) - F (ssprk3Stage1 L Δt (U (m * Δt))))))
            le_rfl)
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
          abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at htri
        have hb0 := mul_le_mul_of_nonneg_left (hF_lip_m _ hp_st.1 _ hz_st.1)
          (by norm_num : (0 : ℝ) ≤ 1 / 6)
        have hb1 := mul_le_mul_of_nonneg_left ((hF_lip_m _ hp_st.2.1 _ hz_st.2.1).trans
          (mul_le_mul_of_nonneg_left hs1_d hKF_nn)) (by norm_num : (0 : ℝ) ≤ 1 / 6)
        have hb2 := mul_le_mul_of_nonneg_left ((hF_lip_m _ hp_st.2.2 _ hz_st.2.2).trans
          (mul_le_mul_of_nonneg_left hs2_d hKF_nn)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
        have h1 : (1 / 2 : ℝ) * Δt * K_F * K_L ≤ (1 / 2 : ℝ) * h_step_lim * K_G ^ 2 := by
          calc (1 / 2 : ℝ) * Δt * K_F * K_L
              ≤ (1 / 2 : ℝ) * h_step_lim * K_G * K_G := by gcongr
            _ = (1 / 2 : ℝ) * h_step_lim * K_G ^ 2 := by ring
        have h2 : (1 / 6 : ℝ) * Δt ^ 2 * K_F * K_L ^ 2 ≤
            (1 / 6 : ℝ) * h_step_lim ^ 2 * K_G ^ 3 := by
          calc (1 / 6 : ℝ) * Δt ^ 2 * K_F * K_L ^ 2
              ≤ (1 / 6 : ℝ) * h_step_lim ^ 2 * K_G * K_G ^ 2 := by gcongr; exact hΔt.1.le
            _ = (1 / 6 : ℝ) * h_step_lim ^ 2 * K_G ^ 3 := by ring
        have hmono : K_F + (1 / 2 : ℝ) * Δt * K_F * K_L +
            (1 / 6 : ℝ) * Δt ^ 2 * K_F * K_L ^ 2 ≤ Λ_G :=
          add_le_add (add_le_add hKF_G h1) h2
        have hsum_le : |(1 / 6 : ℝ) * (F p.1 - F (U (m * Δt))) +
            (1 / 6 : ℝ) * (F (ssprk3Stage1 L Δt p.1) - F (ssprk3Stage1 L Δt (U (m * Δt)))) +
            (2 / 3 : ℝ) * (F (ssprk3Stage2 L Δt p.1) - F (ssprk3Stage2 L Δt (U (m * Δt))))| ≤
            Λ_G * ‖p.1 - U (m * Δt)‖ := by
          have hlin : |(1 / 6 : ℝ) * (F p.1 - F (U (m * Δt))) +
              (1 / 6 : ℝ) * (F (ssprk3Stage1 L Δt p.1) - F (ssprk3Stage1 L Δt (U (m * Δt)))) +
              (2 / 3 : ℝ) * (F (ssprk3Stage2 L Δt p.1) - F (ssprk3Stage2 L Δt (U (m * Δt))))| ≤
              (K_F + (1 / 2 : ℝ) * Δt * K_F * K_L + (1 / 6 : ℝ) * Δt ^ 2 * K_F * K_L ^ 2) *
                ‖p.1 - U (m * Δt)‖ := by
            linarith [show 1 / 6 * (K_F * ‖p.1 - U (m * Δt)‖) +
              1 / 6 * (K_F * ((1 + Δt * K_L) * ‖p.1 - U (m * Δt)‖)) +
              2 / 3 * (K_F * ((1 + Δt / 2 * K_L + Δt ^ 2 / 4 * K_L ^ 2) * ‖p.1 - U (m * Δt)‖)) =
              (K_F + (1 / 2 : ℝ) * Δt * K_F * K_L + (1 / 6 : ℝ) * Δt ^ 2 * K_F * K_L ^ 2) *
                ‖p.1 - U (m * Δt)‖ by ring]
          exact hlin.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))
        calc Δt * |(1 / 6 : ℝ) * (F p.1 - F (U (m * Δt))) +
              (1 / 6 : ℝ) * (F (ssprk3Stage1 L Δt p.1) - F (ssprk3Stage1 L Δt (U (m * Δt)))) +
              (2 / 3 : ℝ) * (F (ssprk3Stage2 L Δt p.1) - F (ssprk3Stage2 L Δt (U (m * Δt))))|
            ≤ Δt * (Λ_G * ‖p.1 - U (m * Δt)‖) := mul_le_mul_of_nonneg_left hsum_le hΔt.1.le
          _ ≤ Δt * Λ_G * ‖p - z (m * Δt)‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_fst_le (p - z (m * Δt))) hΛ_nn) hΔt.1.le
      have h_snd : ‖(p.2 + ssprk3BoundaryFluxIncrement L F Δt p.1) -
          ((z (m * Δt)).2 + ssprk3BoundaryFluxIncrement L F Δt (U (m * Δt)))‖ ≤
          (1 + Δt * Λ_G) * ‖p - z (m * Δt)‖ := by
        rw [Real.norm_eq_abs, show (p.2 + ssprk3BoundaryFluxIncrement L F Δt p.1) -
            ((z (m * Δt)).2 + ssprk3BoundaryFluxIncrement L F Δt (U (m * Δt))) =
            (p.2 - (z (m * Δt)).2) + (ssprk3BoundaryFluxIncrement L F Δt p.1 -
              ssprk3BoundaryFluxIncrement L F Δt (U (m * Δt))) by ring]
        have hp2 : |p.2 - (z (m * Δt)).2| ≤ ‖p - z (m * Δt)‖ := by
          simpa [Real.norm_eq_abs] using norm_snd_le (p - z (m * Δt))
        exact (abs_add_le _ _).trans ((add_le_add hp2 hB_diff).trans_eq (by ring))
      dsimp [G_aug]; rw [ssprk3Step_augmented, ssprk3Step_augmented, Prod.norm_def]
      exact max_le h_fst h_snd
    have hgron := discrete_gronwall_on_tube hΔt.1.le hΛ_nn hC_aug_nn h_small hstab_m hloc_m
    have hU_adm : ∀ k ≤ n, U_h k ∈ Ω ∧
        (k < n → ssprk3Stage1 L Δt (U_h k) ∈ Ω ∧ ssprk3Stage2 L Δt (U_h k) ∈ Ω) := by
      intro k hk
      have hkT : (k : ℝ) * Δt ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg k) hΔt.1.le,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔt.1.le).trans hnT⟩
      have hball_k : U_h k ∈ Metric.closedBall (U (k * Δt)) (r / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hk_bd := (hgron k hk).2; rw [haug_it k] at hk_bd; exact (norm_fst_le _).trans hk_bd
      have hst_k := ssprk3_stages_in_ball hML_nn hΔt.1.le hball_k (fun y hy ↦
        (hL_bd y ⟨k * Δt, hkT, Metric.closedBall_subset_closedBall hr_L_le hy⟩).1) hΔt_step
      exact ⟨hball_Ω _ hkT hst_k.1, fun _ ↦ ⟨hball_Ω _ hkT hst_k.2.1, hball_Ω _ hkT hst_k.2.2⟩⟩
    have hbound_n : ‖(ssprk3Step G_aug Δt)^[n] (z 0) - z (n * Δt)‖ ≤ C_traj * Δt ^ 3 :=
      (hgron n le_rfl).1.trans (by
        rw [mul_assoc, mul_comm (Δt ^ 3), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv_mono hC_aug_nn)
          (pow_nonneg hΔt.1.le 3))
    rw [haug_it n] at hbound_n
    have hU_err : ‖U_h n - U (n * Δt)‖ ≤ C_traj * Δt ^ 3 := (norm_fst_le _).trans hbound_n
    have hb_eq : b (n * Δt) = ∫ t in (0 : ℝ)..(n * Δt), F (U t) := by
      have hnt_nn : 0 ≤ (n : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg n) hΔt.1.le
      have hsub_icc : Icc (0 : ℝ) (n * Δt) ⊆ Icc 0 T := Icc_subset_Icc_right hnT
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hnt_nn
        (fun t ht ↦ (hb_deriv t (hsub_icc ht)).continuousWithinAt.mono hsub_icc)
        (fun t ht ↦ (hb_deriv t (hsub_icc (Ioo_subset_Icc_self ht))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2.trans_le hnT⟩))
        (by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hnt_nn]
          exact ((hF_c3.continuousOn.comp hU.continuousOn hU_mem).mono hsub_icc).integrableOn_Icc)
      have hb0 : b 0 = 0 := by simp [b]
      linarith
    have hB_err : |B_h - ∫ t in (0 : ℝ)..(n * Δt), F (U t)| ≤ C_traj * Δt ^ 3 := by
      rw [← hb_eq]; simpa [z, Real.norm_eq_abs] using (norm_snd_le _).trans hbound_n
    have hM_err : |M (U_h n) - M (U 0) + B_h| ≤ (K_M + 1) * C_traj * Δt ^ 3 := by
      have hnT_mem : (n : ℝ) * Δt ∈ Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg n) hΔt.1.le, hnT⟩
      have hU_ball : U_h n ∈ Metric.closedBall (U (n * Δt)) r := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact hU_err.trans (hΔt3_rho.trans (by linarith))
      rw [show M (U_h n) - M (U 0) + B_h =
          (M (U_h n) - M (U (n * Δt))) + (B_h - b (n * Δt)) by dsimp [b]; ring]
      calc |(M (U_h n) - M (U (n * Δt))) + (B_h - b (n * Δt))|
          ≤ |M (U_h n) - M (U (n * Δt))| + |B_h - b (n * Δt)| := abs_add_le _ _
        _ ≤ K_M * (C_traj * Δt ^ 3) + C_traj * Δt ^ 3 :=
          add_le_add ((hM_lip_ball (n * Δt) hnT_mem _ hU_ball _
            (Metric.mem_closedBall_self hr_pos.le)).trans
            (mul_le_mul_of_nonneg_left hU_err hKM_nn)) (by rwa [hb_eq])
        _ = (K_M + 1) * C_traj * Δt ^ 3 := by ring
    refine ⟨hU_adm, hU_err, hB_err, hM_err, fun hM0 ↦ ?_⟩
    rw [normalizedMassDrift_def]
    exact (div_le_div_of_nonneg_right hM_err hM0.le).trans_eq (by ring)

/-- Periodic specialization (`F = 0`) of `rem_ssprk3_local_and_global_mass_drift` on an open
admissible domain `Ω`. -/
theorem rem_ssprk3_periodic_global_mass_drift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {L : E → E} {M : E → ℝ} {U : ℝ → E} {T : ℝ} (hT : 0 < T) (hΩ : IsOpen Ω)
    (hL_c3 : ContDiffOn ℝ 3 L Ω) (hM_c1 : ContDiffOn ℝ 1 M Ω)
    (hU : ContDiffOn ℝ 4 U (Icc 0 T)) (hU_mem : ∀ t ∈ Icc 0 T, U t ∈ Ω)
    (hU_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (L (U t)) (Icc 0 T) t)
    (hM_const : ∀ t ∈ Icc 0 T, HasDerivWithinAt (M ∘ U) 0 (Icc 0 T) t) :
    ∃ h₀ > 0, ∃ C_glob ≥ 0, ∀ {Δt : ℝ} {n : ℕ}, Δt ∈ Ioc 0 h₀ → (n : ℝ) * Δt ≤ T →
      let U_h : ℕ → E := fun k ↦ (ssprk3Step L Δt)^[k] (U 0)
      (∀ k ≤ n, U_h k ∈ Ω ∧
          (k < n → ssprk3Stage1 L Δt (U_h k) ∈ Ω ∧ ssprk3Stage2 L Δt (U_h k) ∈ Ω)) ∧
        |M (U_h n) - M (U 0)| ≤ C_glob * Δt ^ 3 ∧
        (0 < M (U 0) → |M (U_h n) - M (U 0)| / M (U 0) ≤ (C_glob / M (U 0)) * Δt ^ 3) := by
  have hmain := (rem_ssprk3_local_and_global_mass_drift (F := fun _ ↦ 0) hT hΩ hL_c3
    contDiffOn_const hM_c1 hU hU_mem hU_ode (fun t ht ↦ by simpa using hM_const t ht)).2
  rcases hmain with ⟨h₀, hh₀, _, _, C_glob, hC_glob_nn, hbound⟩
  refine ⟨h₀, hh₀, C_glob, hC_glob_nn, fun {Δt n} hΔt hnT ↦ ?_⟩
  have hb := hbound hΔt hnT
  simp only [ssprk3AccumBoundaryFlux_zero_flux, add_zero, normalizedMassDrift_periodic] at hb
  exact ⟨hb.1, hb.2.2.2.1, hb.2.2.2.2⟩

end SSPRK3TaylorAndMassDrift

end Papers.arxiv_2610_34755
