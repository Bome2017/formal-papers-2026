module

/- Source paper attribution (adapted work):
   Authors: Ram Massas, Michael Margaliot.
   Title: "Gain of Entrainment in Nonlinear Cascades", arXiv:2608.15214 (v1),
   https://arxiv.org/abs/2608.15214.
   Copyright (c) 2026 Ram Massas, Michael Margaliot, retained under Creative Commons Attribution
   4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties per Section 5
   / disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_15214.CascadeEntrainment

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Amplitude Second-Order Expansion of Gain of Entrainment

This module formalizes Section II-C (Proposition 9) of Ram Massas and
Michael Margaliot, *Gain of Entrainment in Nonlinear Cascades* (`arXiv:2608.15214v1`):

For a small-amplitude periodic perturbation `v_ε(t) = a₀ + ε * w(t)` (`w` continuous, `T`-periodic,
with zero mean `⟨w⟩_T = 0`, requiring no time-differentiability of `w`) and nonlinearities `φᵢ`
locally $C^3$ at the constant-input equilibrium coordinates `eᵢ₋₁^{a₀}`:

1. **First- and second-order periodic orbit sensitivities (`rᵢ` and `sᵢ`)**:
   - Defined directly as partial derivatives with respect to `ε` at `ε = 0`
     (`cascadeFirstSensitivity`, `cascadeSecondSensitivity`).
   - Proved continuous, `T`-periodic, solutions of the first- and second-order variational cascades
     `\eqref{eq:first-general}` and `\eqref{eq:second-general}`, with `⟨rᵢ⟩_T = 0`
     (`\eqref{eq:avg_ri}`) and uniform cubic Taylor remainder
     `|γᵢ^ε(t) - (eᵢ^{a₀} + ε rᵢ(t) + ε² sᵢ(t))| ≤ C |ε|³` (`\eqref{eq:orbit-expansion}`).
2. **Second-order asymptotic formula for GOE (Proposition 9)**:
   - `GOE(v_ε) = (ε² / 2) * ∑ k, ρₖ * φₖ''(eₖ₋₁^{a₀}) * cₖ₋₁ + O(ε³)` as `ε → 0`
     (`cascadeGOE_secondOrder_isBigO_of_contDiffAt` and `cascadeGOE_secondOrder_isBigO`),
     separating downstream differential gain `ρₖ` (`cascadeDiffGain`), local curvature
     `φₖ''(eₖ₋₁^{a₀})`, and incident fluctuation energy `cₖ₋₁` (`cascadeFluctuationEnergy`).

## Main declarations

- `cascadePerturbedInput`, `cascadeFirstSensitivity`, `cascadeSecondSensitivity`,
  `cascadeDiffGain`, `cascadeFluctuationEnergy`
- `periodic_cascadeFirstSensitivity`, `periodic_cascadeSecondSensitivity`,
  `hasDerivAt_cascadeFirstSensitivity_zero`, `hasDerivAt_cascadeFirstSensitivity_succ`,
  `periodicAverage_cascadeFirstSensitivity_eq_zero`,
  `hasDerivAt_cascadeSecondSensitivity_zero`, `hasDerivAt_cascadeSecondSensitivity_succ`
- `exists_abs_cascadePeriodicOrbit_sub_quadratic_le`
- `cascadeGOE_secondOrder_isBigO_of_contDiffAt`, `cascadeGOE_secondOrder_isBigO`

## Source correspondence

- `main.tex` (`arXiv:2608.15214v1`), Section II-C
  (`\label{sec:small-amplitude}`, lines 1235–1465):
  - `\eqref{eq:small-input}`, `\eqref{eq:orbit-expansion}`, `\eqref{eq:defrisi}`:
    `cascadePerturbedInput`, `cascadeFirstSensitivity`, `cascadeSecondSensitivity`,
    `exists_abs_cascadePeriodicOrbit_sub_quadratic_le`.
  - `\eqref{eq:first-general}`, `\eqref{eq:avg_ri}`, `\eqref{eq:second-general}`:
    `hasDerivAt_cascadeFirstSensitivity_zero`, `hasDerivAt_cascadeFirstSensitivity_succ`,
    `periodicAverage_cascadeFirstSensitivity_eq_zero`,
    `hasDerivAt_cascadeSecondSensitivity_zero`, `hasDerivAt_cascadeSecondSensitivity_succ`.
  - Proposition 9 (`\label{prop:second-order}`, lines 1317–1341):
    `cascadeGOE_secondOrder_isBigO_of_contDiffAt`, `cascadeGOE_secondOrder_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15214

open Asymptotics Filter Function MeasureTheory ODE PaperLib.Calculus PaperLib.ODE Set
open scoped Topology BigOperators

/-! ### 1. Perturbed periodic control, orbit sensitivities, and differential gains -/

/-- Small-amplitude `T`-periodic perturbation `v_ε(t) = a₀ + ε * w(t)` of a constant input `a₀`. -/
def cascadePerturbedInput (a₀ : ℝ) (w : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  a₀ + ε * w t

@[simp]
theorem cascadePerturbedInput_apply (a₀ : ℝ) (w : ℝ → ℝ) (ε t : ℝ) :
    cascadePerturbedInput a₀ w ε t = a₀ + ε * w t := rfl

@[simp]
theorem cascadePerturbedInput_zero (a₀ : ℝ) (w : ℝ → ℝ) :
    cascadePerturbedInput a₀ w 0 = fun _ ↦ a₀ := by
  ext t; simp [cascadePerturbedInput]

/-- `T`-periodicity of `cascadePerturbedInput a₀ w ε` for `T`-periodic `w`. -/
theorem periodic_cascadePerturbedInput (a₀ : ℝ) {w : ℝ → ℝ} {T : ℝ}
    (hw : Function.Periodic w T) (ε : ℝ) :
    Function.Periodic (cascadePerturbedInput a₀ w ε) T := fun t ↦ by
  simp [cascadePerturbedInput, hw t]

/-- When `⟨w⟩_T = 0` (`T ≠ 0`, `w` integrable on `[0, T]`), `⟨a₀ + ε * w⟩_T = a₀`. -/
theorem periodicAverage_cascadePerturbedInput {T : ℝ} (hT : T ≠ 0) (a₀ : ℝ) {w : ℝ → ℝ}
    (hw_int : IntervalIntegrable w volume 0 T) (hw_avg : periodicAverage T w = 0) (ε : ℝ) :
    periodicAverage T (cascadePerturbedInput a₀ w ε) = a₀ := by
  rw [show cascadePerturbedInput a₀ w ε = fun t ↦ a₀ + ε * w t from rfl,
    periodicAverage_add intervalIntegrable_const (hw_int.const_mul ε),
    periodicAverage_const hT, periodicAverage_const_mul, hw_avg, mul_zero, add_zero]

/-- First-order periodic-orbit sensitivity `rᵢ(t) = ∂_ε γᵢ^ε(t)|_{ε = 0}`. -/
noncomputable def cascadeFirstSensitivity {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  deriv (fun ε ↦ cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ε) i t) 0

/-- Second-order periodic-orbit sensitivity `sᵢ(t) = (1 / 2) * ∂²_ε γᵢ^ε(t)|_{ε = 0}`. -/
noncomputable def cascadeSecondSensitivity {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv (fun ε ↦
    deriv (fun ξ ↦ cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ξ) i t) ε) 0

/-- Downstream differential propagation gain
`ρₖ = aₖ⁻¹ * ∏_{j > k} aⱼ⁻¹ * φⱼ'(eⱼ₋₁^{a₀})`. -/
noncomputable def cascadeDiffGain {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (k : Fin n) : ℝ :=
  (a k)⁻¹ * ∏ j ∈ Finset.Ioi k, (a j)⁻¹ * deriv (φ j) (cascadeEquilibriumExt a φ a₀ j.castSucc)

/-- Incident first-order fluctuation energy `cₖ` (`c₀ = ⟨w²⟩_T` and `c_{i+1} = ⟨rᵢ²⟩_T`). -/
noncomputable def cascadeFluctuationEnergy {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases (periodicAverage T (fun t ↦ w t ^ 2))
    fun i ↦ periodicAverage T (fun t ↦ cascadeFirstSensitivity T a φ a₀ w i t ^ 2)

@[simp]
theorem cascadeFluctuationEnergy_zero {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) :
    cascadeFluctuationEnergy T a φ a₀ w 0 = periodicAverage T (fun t ↦ w t ^ 2) :=
  Fin.cases_zero

@[simp]
theorem cascadeFluctuationEnergy_succ {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) (i : Fin n) :
    cascadeFluctuationEnergy T a φ a₀ w i.succ =
      periodicAverage T (fun t ↦ cascadeFirstSensitivity T a φ a₀ w i t ^ 2) :=
  Fin.cases_succ i

theorem cascadeDiffGain_def {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (a₀ : ℝ) (k : Fin n) :
    cascadeDiffGain a φ a₀ k =
      (a k)⁻¹ * ∏ j ∈ Finset.Ioi k,
        (a j)⁻¹ * deriv (φ j) (cascadeEquilibriumExt a φ a₀ j.castSucc) := rfl

/-! ### 2. Inductive parametric $C^2$ + cubic-remainder package along the cascade -/

section ParametricExpansion

variable {n : ℕ} {T : ℝ} {a : Fin n → ℝ} {φ : Fin n → ℝ → ℝ} {a₀ : ℝ} {w : ℝ → ℝ}

/-- Recursive linear variational solution `rExt` on `Fin (n + 1)` (`r₀ = w` and
`r_{i+1} = scalarPeriodicFilter T aᵢ (φᵢ'(eᵢ) * rᵢ)`), identifying `cascadeFirstSensitivity`. -/
private noncomputable def rModelExt (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) : Fin (n + 1) → ℝ → ℝ :=
  Fin.induction w fun i prev ↦ scalarPeriodicFilter T (a i)
    (fun t ↦ deriv (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc) * prev t)

@[simp]
private lemma rModelExt_zero (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) :
    rModelExt T a φ a₀ w 0 = w :=
  Fin.induction_zero _ _

@[simp]
private lemma rModelExt_succ (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) (i : Fin n) :
    rModelExt T a φ a₀ w i.succ = scalarPeriodicFilter T (a i)
      (fun t ↦ deriv (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc) *
        rModelExt T a φ a₀ w i.castSucc t) :=
  Fin.induction_succ _ _ i

/-- Recursive second-order variational solution `sExt` on `Fin (n + 1)` (`s₀ = 0` and
`s_{i+1} = scalarPeriodicFilter T aᵢ (φᵢ'(eᵢ) * sᵢ + (φᵢ''(eᵢ) / 2) * rᵢ²)`). -/
private noncomputable def sModelExt (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) : Fin (n + 1) → ℝ → ℝ :=
  Fin.induction (fun _ ↦ 0) fun i prev ↦ scalarPeriodicFilter T (a i)
    (fun t ↦ deriv (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc) * prev t +
      (deriv (deriv (φ i)) (cascadeEquilibriumExt a φ a₀ i.castSucc) / 2) *
        rModelExt T a φ a₀ w i.castSucc t ^ 2)

@[simp]
private lemma sModelExt_zero (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) :
    sModelExt T a φ a₀ w 0 = fun _ ↦ 0 :=
  Fin.induction_zero _ _

@[simp]
private lemma sModelExt_succ (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (a₀ : ℝ) (w : ℝ → ℝ) (i : Fin n) :
    sModelExt T a φ a₀ w i.succ = scalarPeriodicFilter T (a i)
      (fun t ↦ deriv (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc) *
        sModelExt T a φ a₀ w i.castSucc t +
        (deriv (deriv (φ i)) (cascadeEquilibriumExt a φ a₀ i.castSucc) / 2) *
          rModelExt T a φ a₀ w i.castSucc t ^ 2) :=
  Fin.induction_succ _ _ i

private lemma rModelExt_cont_per (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (k : Fin (n + 1)) :
    Continuous (rModelExt T a φ a₀ w k) ∧ Function.Periodic (rModelExt T a φ a₀ w k) T := by
  induction k using Fin.induction with
  | zero =>
    rw [rModelExt_zero]
    exact ⟨hw_cont, hw_per⟩
  | succ i ih =>
    rw [rModelExt_succ]
    have hp_c : Continuous
        (fun t ↦ deriv (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc) *
          rModelExt T a φ a₀ w i.castSucc t) := continuous_const.mul ih.1
    have hp_p : Function.Periodic
        (fun t ↦ deriv (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc) *
          rModelExt T a φ a₀ w i.castSucc t) T := fun t ↦ by simp [ih.2 t]
    exact ⟨continuous_scalarPeriodicFilter hT (ha i) hp_c hp_p,
      periodic_scalarPeriodicFilter (a i) hp_p⟩

private lemma sModelExt_cont_per (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (k : Fin (n + 1)) :
    Continuous (sModelExt T a φ a₀ w k) ∧ Function.Periodic (sModelExt T a φ a₀ w k) T := by
  induction k using Fin.induction with
  | zero =>
    rw [sModelExt_zero]
    exact ⟨continuous_const, fun _ ↦ rfl⟩
  | succ i ih =>
    have hr := rModelExt_cont_per (φ := φ) (a₀ := a₀) hT ha hw_cont hw_per i.castSucc
    rw [sModelExt_succ]
    have hp_c : Continuous
        (fun t ↦ deriv (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc) *
          sModelExt T a φ a₀ w i.castSucc t +
          (deriv (deriv (φ i)) (cascadeEquilibriumExt a φ a₀ i.castSucc) / 2) *
            rModelExt T a φ a₀ w i.castSucc t ^ 2) :=
      (continuous_const.mul ih.1).add (continuous_const.mul (hr.1.pow 2))
    have hp_p : Function.Periodic
        (fun t ↦ deriv (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc) *
          sModelExt T a φ a₀ w i.castSucc t +
          (deriv (deriv (φ i)) (cascadeEquilibriumExt a φ a₀ i.castSucc) / 2) *
            rModelExt T a φ a₀ w i.castSucc t ^ 2) T := fun t ↦ by simp [ih.2 t, hr.2 t]
    exact ⟨continuous_scalarPeriodicFilter hT (ha i) hp_c hp_p,
      periodic_scalarPeriodicFilter (a i) hp_p⟩

private lemma exists_bound_periodic (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) :
    ∃ M ≥ 0, ∀ t : ℝ, |f t| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) T) hf_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
  let r : ℝ := Int.fract (t / T) * T
  have hr : r ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT)
  have heq : f t = f r := by
    conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T t hT.ne']
    exact hf_per.zsmul ⌊t / T⌋ r
  rw [heq, ← Real.norm_eq_abs]
  exact (hC r hr).trans (le_max_left _ _)

/-- Core inductive lemma establishing joint continuity, parametric $C^2$ derivatives at `ε = 0`
matching `rModelExt` and `2 * sModelExt`, and a uniform `O(|ε|³)` remainder across `t : ℝ`. -/
private lemma stage_expansion_package (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (k : Fin (n + 1)) :
    ∃ δ > 0, ∃ (D₁ D₂ : ℝ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      ContinuousOn (fun q : ℝ × ℝ ↦
        cascadePeriodicOrbitExt T a φ (cascadePerturbedInput a₀ w q.1) k q.2)
        (Ioo (-δ) δ ×ˢ univ) ∧
      ContinuousOn D₁.uncurry (Ioo (-δ) δ ×ˢ univ) ∧
      ContinuousOn D₂.uncurry (Ioo (-δ) δ ×ˢ univ) ∧
      (∀ ε ∈ Ioo (-δ) δ, ∀ t : ℝ,
        HasDerivAt (fun ξ ↦ cascadePeriodicOrbitExt T a φ (cascadePerturbedInput a₀ w ξ) k t)
          (D₁ ε t) ε) ∧
      (∀ ε ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun ξ ↦ D₁ ξ t) (D₂ ε t) ε) ∧
      (∀ t : ℝ, D₁ 0 t = rModelExt T a φ a₀ w k t) ∧
      (∀ t : ℝ, D₂ 0 t = 2 * sModelExt T a φ a₀ w k t) ∧
      (∀ ε ∈ Ioo (-δ) δ, ∀ t : ℝ,
        |cascadePeriodicOrbitExt T a φ (cascadePerturbedInput a₀ w ε) k t -
          (cascadeEquilibriumExt a φ a₀ k + ε * rModelExt T a φ a₀ w k t +
            ε ^ 2 * sModelExt T a φ a₀ w k t)| ≤ C * |ε| ^ 3) := by
  induction k using Fin.induction with
  | zero =>
    refine ⟨1, zero_lt_one, fun _ t ↦ w t, fun _ _ ↦ 0, 0, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cascadePeriodicOrbitExt_zero, cascadePerturbedInput_apply]
      exact (continuous_const.add
        (continuous_fst.mul (hw_cont.comp continuous_snd))).continuousOn
    · exact (hw_cont.comp continuous_snd).continuousOn
    · exact continuous_const.continuousOn
    · intro ε _ t
      simp only [cascadePeriodicOrbitExt_zero, cascadePerturbedInput_apply]
      have hd : HasDerivAt (fun ξ : ℝ ↦ a₀ + ξ * w t) (0 + 1 * w t) ε :=
        (hasDerivAt_const ε a₀).fun_add ((hasDerivAt_id ε).mul_const (w t))
      exact hd.congr_deriv (by ring)
    · intro ε _ _
      exact hasDerivAt_const ε (w _)
    · intro t; rfl
    · intro t; simp [sModelExt]
    · intro ε _ t
      simp [rModelExt, sModelExt, cascadePerturbedInput_apply]
  | succ i ih =>
    obtain ⟨δ₀, hδ₀, D₁, D₂, C₀, hC₀, hγ_c, hD₁_c, hD₂_c, hγ_d, hD₁_d, hD₁_0, hD₂_0, hrem₀⟩ := ih
    set x₀ : ℝ := cascadeEquilibriumExt a φ a₀ i.castSucc
    obtain ⟨η, hη, M₃, hM₃, hφ_open, htaylor⟩ := exists_abs_sub_quadratic_le_cube (hφ_cd i)
    have hr_cp := rModelExt_cont_per (φ := φ) (a₀ := a₀) hT ha hw_cont hw_per i.castSucc
    have hs_cp := sModelExt_cont_per (φ := φ) (a₀ := a₀) hT ha hw_cont hw_per i.castSucc
    obtain ⟨R₁, hR₁, hbR₁⟩ := exists_bound_periodic hT hr_cp.1 hr_cp.2
    obtain ⟨R₂, hR₂, hbR₂⟩ := exists_bound_periodic hT hs_cp.1 hs_cp.2
    set B_rad : ℝ := R₁ + R₂ + C₀ + 1
    have hB_pos : 0 < B_rad := by positivity
    set δ : ℝ := min (min (δ₀ / 2) 1) (η / (2 * B_rad))
    have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₀) zero_lt_one) (by positivity)
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
      (half_lt_self hδ₀)
    have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hU_sub : Ioo (-δ) δ ⊆ Ioo (-δ₀) δ₀ :=
      Ioo_subset_Ioo (by linarith) hδ_lt_δ₀.le
    have hprod_sub : Ioo (-δ) δ ×ˢ (univ : Set ℝ) ⊆ Ioo (-δ₀) δ₀ ×ˢ univ :=
      prod_mono hU_sub Subset.rfl
    set γPrev : ℝ → ℝ → ℝ := fun ε t ↦
      cascadePeriodicOrbitExt T a φ (cascadePerturbedInput a₀ w ε) i.castSucc t
    have hdist_x₀ : ∀ ε ∈ Ioo (-δ) δ, ∀ t : ℝ,
        |γPrev ε t - x₀| ≤ B_rad * |ε| := by
      intro ε hε t
      have hε_abs : |ε| < δ := abs_lt.mpr hε
      have hε_le1 : |ε| ≤ 1 := hε_abs.le.trans hδ_le_one
      have hr0 := hrem₀ ε (hU_sub hε) t
      have htri : |γPrev ε t - x₀| ≤
          |ε * rModelExt T a φ a₀ w i.castSucc t +
            ε ^ 2 * sModelExt T a φ a₀ w i.castSucc t| +
          |γPrev ε t - (x₀ + ε * rModelExt T a φ a₀ w i.castSucc t +
            ε ^ 2 * sModelExt T a φ a₀ w i.castSucc t)| := by
        have hid : γPrev ε t - x₀ =
            (ε * rModelExt T a φ a₀ w i.castSucc t +
              ε ^ 2 * sModelExt T a φ a₀ w i.castSucc t) +
            (γPrev ε t - (x₀ + ε * rModelExt T a φ a₀ w i.castSucc t +
              ε ^ 2 * sModelExt T a φ a₀ w i.castSucc t)) := by ring
        rw [hid]; exact abs_add_le _ _
      have hlin_quad : |ε * rModelExt T a φ a₀ w i.castSucc t +
          ε ^ 2 * sModelExt T a φ a₀ w i.castSucc t| ≤ |ε| * R₁ + |ε| ^ 2 * R₂ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbR₁ t) (abs_nonneg ε)
        · rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (hbR₂ t) (pow_nonneg (abs_nonneg ε) 2)
      have hpow2 : |ε| ^ 2 ≤ |ε| := by nlinarith [abs_nonneg ε]
      have hpow3 : |ε| ^ 3 ≤ |ε| := by nlinarith [abs_nonneg ε, sq_nonneg |ε|]
      have hsum : |ε| * R₁ + |ε| ^ 2 * R₂ + C₀ * |ε| ^ 3 ≤ B_rad * |ε| := by
        dsimp [B_rad]; nlinarith [abs_nonneg ε]
      linarith
    have hmem_V : ∀ ε ∈ Ioo (-δ) δ, ∀ t : ℝ, γPrev ε t ∈ Ioo (x₀ - η) (x₀ + η) := by
      intro ε hε t
      have hε_abs : |ε| < δ := abs_lt.mpr hε
      have hδ_bound : δ ≤ η / (2 * B_rad) := min_le_right _ _
      have hlt : B_rad * |ε| < η := by
        calc B_rad * |ε| < B_rad * δ := mul_lt_mul_of_pos_left hε_abs hB_pos
          _ ≤ B_rad * (η / (2 * B_rad)) := mul_le_mul_of_nonneg_left hδ_bound hB_pos.le
          _ = η / 2 := by field_simp [hB_pos.ne']
          _ < η := half_lt_self hη
      have habs := abs_lt.mp (lt_of_le_of_lt (hdist_x₀ ε hε t) hlt)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hφ1_open : ContDiffOn ℝ 2 (deriv (φ i)) (Ioo (x₀ - η) (x₀ + η)) :=
      hφ_open.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hφ2_open : ContDiffOn ℝ 1 (deriv (deriv (φ i))) (Ioo (x₀ - η) (x₀ + η)) :=
      hφ1_open.deriv_of_isOpen isOpen_Ioo (by norm_num)
    let P₀ : ℝ → ℝ → ℝ := fun ε t ↦ φ i (γPrev ε t)
    let P₁ : ℝ → ℝ → ℝ := fun ε t ↦ deriv (φ i) (γPrev ε t) * D₁ ε t
    let P₂ : ℝ → ℝ → ℝ := fun ε t ↦
      deriv (deriv (φ i)) (γPrev ε t) * (D₁ ε t) ^ 2 + deriv (φ i) (γPrev ε t) * D₂ ε t
    have hγ_c' : ContinuousOn γPrev.uncurry (Ioo (-δ) δ ×ˢ univ) := hγ_c.mono hprod_sub
    have hmaps_V : MapsTo γPrev.uncurry (Ioo (-δ) δ ×ˢ univ) (Ioo (x₀ - η) (x₀ + η)) :=
      fun q hq ↦ hmem_V q.1 hq.1 q.2
    have hP₀_c : ContinuousOn P₀.uncurry (Ioo (-δ) δ ×ˢ univ) :=
      hφ_open.continuousOn.comp hγ_c' hmaps_V
    have hP₁_c : ContinuousOn P₁.uncurry (Ioo (-δ) δ ×ˢ univ) :=
      (hφ1_open.continuousOn.comp hγ_c' hmaps_V).mul (hD₁_c.mono hprod_sub)
    have hP₂_c : ContinuousOn P₂.uncurry (Ioo (-δ) δ ×ˢ univ) :=
      ((hφ2_open.continuousOn.comp hγ_c' hmaps_V).mul ((hD₁_c.mono hprod_sub).pow 2)).add
        ((hφ1_open.continuousOn.comp hγ_c' hmaps_V).mul (hD₂_c.mono hprod_sub))
    have hP₀_d : ∀ ε ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun ξ ↦ P₀ ξ t) (P₁ ε t) ε := by
      intro ε hε t
      have hnhds : Ioo (x₀ - η) (x₀ + η) ∈ 𝓝 (γPrev ε t) :=
        isOpen_Ioo.mem_nhds (hmem_V ε hε t)
      have hdφ : HasDerivAt (φ i) (deriv (φ i) (γPrev ε t)) (γPrev ε t) :=
        ((hφ_open.contDiffAt hnhds).differentiableAt (by norm_num)).hasDerivAt
      exact hdφ.comp ε (hγ_d ε (hU_sub hε) t)
    have hP₁_d : ∀ ε ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun ξ ↦ P₁ ξ t) (P₂ ε t) ε := by
      intro ε hε t
      have hnhds : Ioo (x₀ - η) (x₀ + η) ∈ 𝓝 (γPrev ε t) :=
        isOpen_Ioo.mem_nhds (hmem_V ε hε t)
      have hdφ1 : HasDerivAt (deriv (φ i)) (deriv (deriv (φ i)) (γPrev ε t)) (γPrev ε t) :=
        ((hφ1_open.contDiffAt hnhds).differentiableAt (by norm_num)).hasDerivAt
      have h1 : HasDerivAt (fun ξ ↦ deriv (φ i) (γPrev ξ t))
          (deriv (deriv (φ i)) (γPrev ε t) * D₁ ε t) ε := by
        simpa only [Function.comp_def, γPrev] using hdφ1.comp ε (hγ_d ε (hU_sub hε) t)
      refine (h1.mul (hD₁_d ε (hU_sub hε) t)).congr_deriv ?_
      dsimp [P₂]; ring
    let D₁' : ℝ → ℝ → ℝ := fun ε t ↦ scalarPeriodicFilter T (a i) (P₁ ε) t
    let D₂' : ℝ → ℝ → ℝ := fun ε t ↦ scalarPeriodicFilter T (a i) (P₂ ε) t
    have hγ0_eq : ∀ t : ℝ, γPrev 0 t = x₀ := fun t ↦ by
      dsimp only [γPrev, x₀]
      rw [cascadePerturbedInput_zero]
      exact cascadePeriodicOrbitExt_const hT ha φ a₀ i.castSucc t
    have hD₁'_0 : ∀ t : ℝ, D₁' 0 t = rModelExt T a φ a₀ w i.succ t := by
      intro t
      dsimp only [D₁', P₁]
      rw [rModelExt_succ]
      congr 1; ext s
      rw [hγ0_eq s, hD₁_0 s]
    have hD₂'_0 : ∀ t : ℝ, D₂' 0 t = 2 * sModelExt T a φ a₀ w i.succ t := by
      intro t
      dsimp only [D₂', P₂]
      rw [sModelExt_succ, ← scalarPeriodicFilter_const_mul]
      congr 1; ext s
      rw [hγ0_eq s, hD₁_0 s, hD₂_0 s]
      dsimp only [x₀]
      ring
    set b₁ : ℝ := |deriv (φ i) x₀|
    set b₂ : ℝ := |deriv (deriv (φ i)) x₀| / 2
    set C_poly : ℝ := M₃ * B_rad ^ 3 + b₁ * C₀ +
      b₂ * (2 * R₁ * R₂ + R₂ ^ 2 + 2 * (R₁ + R₂) * C₀ + C₀ ^ 2)
    have hC_poly_nn : 0 ≤ C_poly := by positivity
    have hai : 0 < a i := ha i
    refine ⟨δ, hδ, D₁', D₂', C_poly / a i, div_nonneg hC_poly_nn hai.le, ?_, ?_, ?_, ?_, ?_,
      hD₁'_0, hD₂'_0, ?_⟩
    · have hc := continuousOn_scalarPeriodicFilter_param T (a i) hP₀_c
      refine hc.congr fun q _ ↦ ?_
      dsimp only [P₀, γPrev]
      rw [cascadePeriodicOrbitExt_succ]
    · exact continuousOn_scalarPeriodicFilter_param T (a i) hP₁_c
    · exact continuousOn_scalarPeriodicFilter_param T (a i) hP₂_c
    · intro ε hε t
      simpa only [cascadePeriodicOrbitExt_succ] using
        hasDerivAt_scalarPeriodicFilter_param T (a i) isOpen_Ioo hP₀_c hP₁_c hP₀_d hε t
    · intro ε hε t
      exact hasDerivAt_scalarPeriodicFilter_param T (a i) isOpen_Ioo hP₁_c hP₂_c hP₁_d hε t
    · intro ε hε t
      have hε_abs : |ε| < δ := abs_lt.mpr hε
      have hε_le1 : |ε| ≤ 1 := hε_abs.le.trans hδ_le_one
      let targetP : ℝ → ℝ := fun s ↦
        φ i x₀ + ε * (deriv (φ i) x₀ * rModelExt T a φ a₀ w i.castSucc s) +
          ε ^ 2 * (deriv (φ i) x₀ * sModelExt T a φ a₀ w i.castSucc s +
            (deriv (deriv (φ i)) x₀ / 2) * rModelExt T a φ a₀ w i.castSucc s ^ 2)
      have hP_cont : Continuous (P₀ ε) :=
        hP₀_c.comp_continuous (continuous_const.prodMk continuous_id) fun s ↦ ⟨hε, mem_univ s⟩
      have htarget_cont : Continuous targetP := by
        dsimp [targetP]
        exact (continuous_const.add (continuous_const.mul (continuous_const.mul hr_cp.1))).add
          (continuous_const.mul ((continuous_const.mul hs_cp.1).add
            (continuous_const.mul (hr_cp.1.pow 2))))
      have hfilter_target : scalarPeriodicFilter T (a i) targetP t =
          cascadeEquilibriumExt a φ a₀ i.succ + ε * rModelExt T a φ a₀ w i.succ t +
            ε ^ 2 * sModelExt T a φ a₀ w i.succ t := by
        have hc1 : Continuous (fun s ↦
            deriv (φ i) x₀ * rModelExt T a φ a₀ w i.castSucc s) :=
          continuous_const.mul hr_cp.1
        have hc1_ε : Continuous (fun s ↦
            ε * (deriv (φ i) x₀ * rModelExt T a φ a₀ w i.castSucc s)) :=
          continuous_const.mul hc1
        have hc01 : Continuous (fun s ↦
            φ i x₀ + ε * (deriv (φ i) x₀ * rModelExt T a φ a₀ w i.castSucc s)) :=
          continuous_const.add hc1_ε
        have hc2 : Continuous (fun s ↦
            deriv (φ i) x₀ * sModelExt T a φ a₀ w i.castSucc s +
              (deriv (deriv (φ i)) x₀ / 2) * rModelExt T a φ a₀ w i.castSucc s ^ 2) :=
          (continuous_const.mul hs_cp.1).add (continuous_const.mul (hr_cp.1.pow 2))
        have hc2_ε : Continuous (fun s ↦ ε ^ 2 * (deriv (φ i) x₀ *
            sModelExt T a φ a₀ w i.castSucc s +
              (deriv (deriv (φ i)) x₀ / 2) * rModelExt T a φ a₀ w i.castSucc s ^ 2)) :=
          continuous_const.mul hc2
        dsimp only [targetP]
        rw [scalarPeriodicFilter_add T (a i) hc01 hc2_ε,
          scalarPeriodicFilter_add T (a i) continuous_const hc1_ε,
          scalarPeriodicFilter_const hT hai,
          scalarPeriodicFilter_const_mul T (a i) ε,
          scalarPeriodicFilter_const_mul T (a i) (ε ^ 2),
          cascadeEquilibriumExt_succ, rModelExt_succ, sModelExt_succ]
      rw [cascadePeriodicOrbitExt_succ, ← hfilter_target,
        ← scalarPeriodicFilter_sub T (a i) hP_cont htarget_cont]
      have hp_bound : ∀ s : ℝ, |P₀ ε s - targetP s| ≤ C_poly * |ε| ^ 3 := by
        intro s
        set Δ : ℝ := γPrev ε s - x₀
        set R : ℝ := γPrev ε s -
          (x₀ + ε * rModelExt T a φ a₀ w i.castSucc s +
            ε ^ 2 * sModelExt T a φ a₀ w i.castSucc s)
        set r_s : ℝ := rModelExt T a φ a₀ w i.castSucc s
        set s_s : ℝ := sModelExt T a φ a₀ w i.castSucc s
        have hΔ_eq : Δ = ε * r_s + ε ^ 2 * s_s + R := by dsimp [Δ, R]; ring
        have hR_le : |R| ≤ C₀ * |ε| ^ 3 := hrem₀ ε (hU_sub hε) s
        have hΔ_le : |Δ| ≤ B_rad * |ε| := hdist_x₀ ε hε s
        have htay_s := htaylor (γPrev ε s) (hmem_V ε hε s)
        have hsplit : P₀ ε s - targetP s =
            (φ i (γPrev ε s) - (φ i x₀ + deriv (φ i) x₀ * Δ +
              (deriv (deriv (φ i)) x₀ / 2) * Δ ^ 2)) +
            deriv (φ i) x₀ * R +
            (deriv (deriv (φ i)) x₀ / 2) *
              (2 * ε ^ 3 * r_s * s_s + ε ^ 4 * s_s ^ 2 +
                2 * (ε * r_s + ε ^ 2 * s_s) * R + R ^ 2) := by
          dsimp [P₀, targetP]
          rw [hΔ_eq]
          ring
        have h1 : |φ i (γPrev ε s) - (φ i x₀ + deriv (φ i) x₀ * Δ +
            (deriv (deriv (φ i)) x₀ / 2) * Δ ^ 2)| ≤ M₃ * B_rad ^ 3 * |ε| ^ 3 := by
          calc |φ i (γPrev ε s) - (φ i x₀ + deriv (φ i) x₀ * Δ +
                (deriv (deriv (φ i)) x₀ / 2) * Δ ^ 2)|
              ≤ M₃ * |Δ| ^ 3 := htay_s
            _ ≤ M₃ * (B_rad * |ε|) ^ 3 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hΔ_le 3) hM₃
            _ = M₃ * B_rad ^ 3 * |ε| ^ 3 := by ring
        have h2 : |deriv (φ i) x₀ * R| ≤ b₁ * C₀ * |ε| ^ 3 := by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left hR_le (abs_nonneg _)
        have h3_inner : |2 * ε ^ 3 * r_s * s_s + ε ^ 4 * s_s ^ 2 +
            2 * (ε * r_s + ε ^ 2 * s_s) * R + R ^ 2| ≤
            (2 * R₁ * R₂ + R₂ ^ 2 + 2 * (R₁ + R₂) * C₀ + C₀ ^ 2) * |ε| ^ 3 := by
          have hrs : |r_s| ≤ R₁ := hbR₁ s
          have hss : |s_s| ≤ R₂ := hbR₂ s
          have ha1 : |2 * ε ^ 3 * r_s * s_s| ≤ 2 * R₁ * R₂ * |ε| ^ 3 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
            calc 2 * |ε| ^ 3 * |r_s| * |s_s|
                ≤ 2 * |ε| ^ 3 * R₁ * R₂ := by gcongr
              _ = 2 * R₁ * R₂ * |ε| ^ 3 := by ring
          have ha2 : |ε ^ 4 * s_s ^ 2| ≤ R₂ ^ 2 * |ε| ^ 3 := by
            rw [abs_mul, abs_pow, abs_pow]
            have hp4 : |ε| ^ 4 ≤ |ε| ^ 3 := by
              calc |ε| ^ 4 = |ε| ^ 3 * |ε| := by ring
                _ ≤ |ε| ^ 3 * 1 := mul_le_mul_of_nonneg_left hε_le1 (pow_nonneg (abs_nonneg ε) 3)
                _ = |ε| ^ 3 := mul_one _
            have hs2 : |s_s| ^ 2 ≤ R₂ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hss 2
            calc |ε| ^ 4 * |s_s| ^ 2 ≤ |ε| ^ 3 * R₂ ^ 2 :=
                  mul_le_mul hp4 hs2 (sq_nonneg _) (pow_nonneg (abs_nonneg ε) 3)
              _ = R₂ ^ 2 * |ε| ^ 3 := by ring
          have ha3 : |2 * (ε * r_s + ε ^ 2 * s_s) * R| ≤ 2 * (R₁ + R₂) * C₀ * |ε| ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
            have hlin : |ε * r_s + ε ^ 2 * s_s| ≤ R₁ + R₂ := by
              have hl1 : |ε * r_s| ≤ R₁ := by
                rw [abs_mul]
                calc |ε| * |r_s| ≤ 1 * R₁ :=
                      mul_le_mul hε_le1 hrs (abs_nonneg _) zero_le_one
                  _ = R₁ := one_mul R₁
              have hp2 : |ε| ^ 2 ≤ 1 := by
                calc |ε| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hε_le1 2
                  _ = 1 := one_pow 2
              have hl2 : |ε ^ 2 * s_s| ≤ R₂ := by
                rw [abs_mul, abs_pow]
                calc |ε| ^ 2 * |s_s| ≤ 1 * R₂ :=
                      mul_le_mul hp2 hss (abs_nonneg _) zero_le_one
                  _ = R₂ := one_mul R₂
              exact (abs_add_le _ _).trans (add_le_add hl1 hl2)
            calc 2 * |ε * r_s + ε ^ 2 * s_s| * |R|
                ≤ 2 * (R₁ + R₂) * (C₀ * |ε| ^ 3) := by gcongr
              _ = 2 * (R₁ + R₂) * C₀ * |ε| ^ 3 := by ring
          have ha4 : |R ^ 2| ≤ C₀ ^ 2 * |ε| ^ 3 := by
            rw [abs_pow]
            have hR2 : |R| ^ 2 ≤ (C₀ * |ε| ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hR_le 2
            have hp6 : |ε| ^ 6 ≤ |ε| ^ 3 := by
              have hp3_le1 : |ε| ^ 3 ≤ 1 := by
                calc |ε| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hε_le1 3
                  _ = 1 := one_pow 3
              calc |ε| ^ 6 = |ε| ^ 3 * |ε| ^ 3 := by ring
                _ ≤ |ε| ^ 3 * 1 :=
                    mul_le_mul_of_nonneg_left hp3_le1 (pow_nonneg (abs_nonneg ε) 3)
                _ = |ε| ^ 3 := mul_one _
            have hR2' : (C₀ * |ε| ^ 3) ^ 2 = C₀ ^ 2 * |ε| ^ 6 := by ring
            calc |R| ^ 2 ≤ C₀ ^ 2 * |ε| ^ 6 := hR2' ▸ hR2
              _ ≤ C₀ ^ 2 * |ε| ^ 3 := mul_le_mul_of_nonneg_left hp6 (sq_nonneg C₀)
          have htri1 := abs_add_le (2 * ε ^ 3 * r_s * s_s + ε ^ 4 * s_s ^ 2 +
            2 * (ε * r_s + ε ^ 2 * s_s) * R) (R ^ 2)
          have htri2 := abs_add_le (2 * ε ^ 3 * r_s * s_s + ε ^ 4 * s_s ^ 2)
            (2 * (ε * r_s + ε ^ 2 * s_s) * R)
          have htri3 := abs_add_le (2 * ε ^ 3 * r_s * s_s) (ε ^ 4 * s_s ^ 2)
          have hsum_eq : 2 * R₁ * R₂ * |ε| ^ 3 + R₂ ^ 2 * |ε| ^ 3 +
              2 * (R₁ + R₂) * C₀ * |ε| ^ 3 + C₀ ^ 2 * |ε| ^ 3 =
              (2 * R₁ * R₂ + R₂ ^ 2 + 2 * (R₁ + R₂) * C₀ + C₀ ^ 2) * |ε| ^ 3 := by ring
          linarith only [htri1, htri2, htri3, ha1, ha2, ha3, ha4, hsum_eq]
        have h3 : |(deriv (deriv (φ i)) x₀ / 2) *
            (2 * ε ^ 3 * r_s * s_s + ε ^ 4 * s_s ^ 2 +
              2 * (ε * r_s + ε ^ 2 * s_s) * R + R ^ 2)| ≤
            b₂ * (2 * R₁ * R₂ + R₂ ^ 2 + 2 * (R₁ + R₂) * C₀ + C₀ ^ 2) * |ε| ^ 3 := by
          have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
          have hb₂_nn : 0 ≤ b₂ := div_nonneg (abs_nonneg _) (by norm_num)
          rw [abs_mul, abs_div, h2abs]
          change b₂ * _ ≤ _
          rw [mul_assoc (a := b₂)]
          exact mul_le_mul_of_nonneg_left h3_inner hb₂_nn
        rw [hsplit]
        have hC_eq : M₃ * B_rad ^ 3 * |ε| ^ 3 + b₁ * C₀ * |ε| ^ 3 +
            b₂ * (2 * R₁ * R₂ + R₂ ^ 2 + 2 * (R₁ + R₂) * C₀ + C₀ ^ 2) * |ε| ^ 3 =
            C_poly * |ε| ^ 3 := by dsimp [C_poly]; ring
        refine (abs_add_le _ _).trans ?_
        have h12 := add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3
        linarith only [h12, hC_eq]
      have hbound := abs_scalarPeriodicFilter_le_of_forall_abs_le hT hai
        (hP_cont.sub htarget_cont) hp_bound t
      calc |scalarPeriodicFilter T (a i) (fun s ↦ P₀ ε s - targetP s) t|
          ≤ C_poly * |ε| ^ 3 / a i := hbound
        _ = C_poly / a i * |ε| ^ 3 := by ring

private lemma cascadeFirstSensitivity_eq_rModelExt (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (i : Fin n) :
    cascadeFirstSensitivity T a φ a₀ w i = rModelExt T a φ a₀ w i.succ := by
  obtain ⟨δ, hδ, D₁, _, _, _, _, _, _, hγ_d, _, hD₁_0, _, _⟩ :=
    stage_expansion_package hT ha hφ_cd hw_cont hw_per i.succ
  ext t
  rw [cascadeFirstSensitivity]
  have hd : HasDerivAt
      (fun ε ↦ cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ε) i t) (D₁ 0 t) 0 :=
    hγ_d 0 ⟨by linarith, hδ⟩ t
  rw [hd.deriv, hD₁_0 t]

private lemma cascadeSecondSensitivity_eq_sModelExt (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (i : Fin n) :
    cascadeSecondSensitivity T a φ a₀ w i = sModelExt T a φ a₀ w i.succ := by
  obtain ⟨δ, hδ, D₁, D₂, _, _, _, _, _, hγ_d, hD₁_d, _, hD₂_0, _⟩ :=
    stage_expansion_package hT ha hφ_cd hw_cont hw_per i.succ
  ext t
  rw [cascadeSecondSensitivity]
  have heq_nhds : (fun ε ↦ deriv
      (fun ξ ↦ cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ξ) i t) ε) =ᶠ[𝓝 0]
      fun ε ↦ D₁ ε t := by
    filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ] with ε hε
    exact (hγ_d ε hε t).deriv
  have hd2 : HasDerivAt (fun ε ↦ deriv
      (fun ξ ↦ cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ξ) i t) ε) (D₂ 0 t) 0 :=
    (hD₁_d 0 ⟨by linarith, hδ⟩ t).congr_of_eventuallyEq heq_nhds
  rw [hd2.deriv, hD₂_0 t]
  ring

/-! ### 3. Public variational equations, mean properties, and Proposition 9 -/

/-- `T`-periodicity of `cascadeFirstSensitivity`. -/
theorem periodic_cascadeFirstSensitivity (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (i : Fin n) :
    Function.Periodic (cascadeFirstSensitivity T a φ a₀ w i) T := by
  rw [cascadeFirstSensitivity_eq_rModelExt hT ha hφ_cd hw_cont hw_per i]
  exact (rModelExt_cont_per hT ha hw_cont hw_per i.succ).2

/-- `T`-periodicity of `cascadeSecondSensitivity`. -/
theorem periodic_cascadeSecondSensitivity (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (i : Fin n) :
    Function.Periodic (cascadeSecondSensitivity T a φ a₀ w i) T := by
  rw [cascadeSecondSensitivity_eq_sModelExt hT ha hφ_cd hw_cont hw_per i]
  exact (sModelExt_cont_per hT ha hw_cont hw_per i.succ).2

/-- First-stage first-order variational ODE `r₁'(t) = -a₁ r₁(t) + φ₁'(a₀) w(t)`. -/
theorem hasDerivAt_cascadeFirstSensitivity_zero (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (h0 : 0 < n) (t : ℝ) :
    HasDerivAt (cascadeFirstSensitivity T a φ a₀ w ⟨0, h0⟩)
      (-a ⟨0, h0⟩ * cascadeFirstSensitivity T a φ a₀ w ⟨0, h0⟩ t +
        deriv (φ ⟨0, h0⟩) a₀ * w t) t := by
  have heq := cascadeFirstSensitivity_eq_rModelExt hT ha hφ_cd hw_cont hw_per ⟨0, h0⟩
  have hcast : (⟨0, h0⟩ : Fin n).castSucc = 0 := by ext; simp
  have hr_eq : rModelExt T a φ a₀ w (⟨0, h0⟩ : Fin n).succ =
      scalarPeriodicFilter T (a ⟨0, h0⟩) (fun s ↦ deriv (φ ⟨0, h0⟩) a₀ * w s) := by
    rw [rModelExt_succ, hcast, cascadeEquilibriumExt_zero, rModelExt_zero]
  rw [heq, hr_eq]
  have hp_c : Continuous (fun s ↦ deriv (φ ⟨0, h0⟩) a₀ * w s) := continuous_const.mul hw_cont
  exact hasDerivAt_scalarPeriodicFilter hT (ha ⟨0, h0⟩) hp_c
    (fun s ↦ congrArg (deriv (φ ⟨0, h0⟩) a₀ * ·) (hw_per s)) t

/-- Internal-stage first-order variational ODE `rᵢ'(t) = -aᵢ rᵢ(t) + φᵢ'(eᵢ₋₁^{a₀}) rᵢ₋₁(t)`. -/
theorem hasDerivAt_cascadeFirstSensitivity_succ (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) {k : ℕ} (hk : k + 1 < n) (t : ℝ) :
    HasDerivAt (cascadeFirstSensitivity T a φ a₀ w ⟨k + 1, hk⟩)
      (-a ⟨k + 1, hk⟩ * cascadeFirstSensitivity T a φ a₀ w ⟨k + 1, hk⟩ t +
        deriv (φ ⟨k + 1, hk⟩) (cascadeEquilibrium a φ a₀ ⟨k, Nat.lt_of_succ_lt hk⟩) *
          cascadeFirstSensitivity T a φ a₀ w ⟨k, Nat.lt_of_succ_lt hk⟩ t) t := by
  let ik : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let isucc : Fin n := ⟨k + 1, hk⟩
  have hcast : isucc.castSucc = ik.succ := by ext; simp [isucc, ik]
  have heq_succ := cascadeFirstSensitivity_eq_rModelExt hT ha hφ_cd hw_cont hw_per isucc
  have heq_k := cascadeFirstSensitivity_eq_rModelExt hT ha hφ_cd hw_cont hw_per ik
  have hr_cp := rModelExt_cont_per (φ := φ) (a₀ := a₀) hT ha hw_cont hw_per ik.succ
  have hr_eq : rModelExt T a φ a₀ w isucc.succ =
      scalarPeriodicFilter T (a isucc)
        (fun s ↦ deriv (φ isucc) (cascadeEquilibrium a φ a₀ ik) *
          rModelExt T a φ a₀ w ik.succ s) := by
    rw [rModelExt_succ, hcast]; rfl
  rw [heq_succ, heq_k, hr_eq]
  have hp_c : Continuous (fun s ↦ deriv (φ isucc) (cascadeEquilibrium a φ a₀ ik) *
      rModelExt T a φ a₀ w ik.succ s) := continuous_const.mul hr_cp.1
  exact hasDerivAt_scalarPeriodicFilter hT (ha isucc) hp_c
    (fun s ↦ congrArg (deriv (φ isucc) (cascadeEquilibrium a φ a₀ ik) * ·) (hr_cp.2 s)) t

/-- Every first-order sensitivity `rᵢ` has zero periodic mean (`⟨rᵢ⟩_T = 0`) when `⟨w⟩_T = 0`. -/
theorem periodicAverage_cascadeFirstSensitivity_eq_zero (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T)
    (hw_avg : periodicAverage T w = 0) (i : Fin n) :
    periodicAverage T (cascadeFirstSensitivity T a φ a₀ w i) = 0 := by
  have hall : ∀ k : Fin (n + 1), periodicAverage T (rModelExt T a φ a₀ w k) = 0 := by
    intro k
    induction k using Fin.induction with
    | zero => simpa only [rModelExt_zero] using hw_avg
    | succ j ih =>
      have hr := rModelExt_cont_per (φ := φ) (a₀ := a₀) hT ha hw_cont hw_per j.castSucc
      have hp_c : Continuous (fun s ↦ deriv (φ j) (cascadeEquilibriumExt a φ a₀ j.castSucc) *
          rModelExt T a φ a₀ w j.castSucc s) := continuous_const.mul hr.1
      rw [rModelExt_succ,
        periodicAverage_scalarPeriodicFilter hT (ha j) hp_c (fun s ↦ congrArg _ (hr.2 s)),
        periodicAverage_const_mul, ih, mul_zero, mul_zero]
  rw [cascadeFirstSensitivity_eq_rModelExt hT ha hφ_cd hw_cont hw_per i]
  exact hall i.succ

/-- First-stage second-order variational ODE `s₁'(t) = -a₁ s₁(t) + (φ₁''(a₀) / 2) w(t)²`. -/
theorem hasDerivAt_cascadeSecondSensitivity_zero (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (h0 : 0 < n) (t : ℝ) :
    HasDerivAt (cascadeSecondSensitivity T a φ a₀ w ⟨0, h0⟩)
      (-a ⟨0, h0⟩ * cascadeSecondSensitivity T a φ a₀ w ⟨0, h0⟩ t +
        (deriv (deriv (φ ⟨0, h0⟩)) a₀ / 2) * w t ^ 2) t := by
  have heq := cascadeSecondSensitivity_eq_sModelExt hT ha hφ_cd hw_cont hw_per ⟨0, h0⟩
  have hcast : (⟨0, h0⟩ : Fin n).castSucc = 0 := by ext; simp
  have hs_eq : sModelExt T a φ a₀ w (⟨0, h0⟩ : Fin n).succ =
      scalarPeriodicFilter T (a ⟨0, h0⟩)
        (fun s ↦ (deriv (deriv (φ ⟨0, h0⟩)) a₀ / 2) * w s ^ 2) := by
    rw [sModelExt_succ, hcast, cascadeEquilibriumExt_zero, sModelExt_zero, rModelExt_zero]
    congr 1; ext s; simp
  rw [heq, hs_eq]
  exact hasDerivAt_scalarPeriodicFilter hT (ha ⟨0, h0⟩)
    (continuous_const.mul (hw_cont.pow 2)) (fun s ↦ by simp [hw_per s]) t

/-- Internal-stage second-order variational ODE
`sᵢ'(t) = -aᵢ sᵢ(t) + φᵢ'(eᵢ₋₁^{a₀}) sᵢ₋₁(t) + (φᵢ''(eᵢ₋₁^{a₀}) / 2) rᵢ₋₁(t)²`. -/
theorem hasDerivAt_cascadeSecondSensitivity_succ (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) {k : ℕ} (hk : k + 1 < n) (t : ℝ) :
    HasDerivAt (cascadeSecondSensitivity T a φ a₀ w ⟨k + 1, hk⟩)
      (-a ⟨k + 1, hk⟩ * cascadeSecondSensitivity T a φ a₀ w ⟨k + 1, hk⟩ t +
        deriv (φ ⟨k + 1, hk⟩) (cascadeEquilibrium a φ a₀ ⟨k, Nat.lt_of_succ_lt hk⟩) *
          cascadeSecondSensitivity T a φ a₀ w ⟨k, Nat.lt_of_succ_lt hk⟩ t +
        (deriv (deriv (φ ⟨k + 1, hk⟩))
          (cascadeEquilibrium a φ a₀ ⟨k, Nat.lt_of_succ_lt hk⟩) / 2) *
          cascadeFirstSensitivity T a φ a₀ w ⟨k, Nat.lt_of_succ_lt hk⟩ t ^ 2) t := by
  let ik : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let isucc : Fin n := ⟨k + 1, hk⟩
  have hcast : isucc.castSucc = ik.succ := by ext; simp [isucc, ik]
  have heq_s_succ := cascadeSecondSensitivity_eq_sModelExt hT ha hφ_cd hw_cont hw_per isucc
  have heq_s_k := cascadeSecondSensitivity_eq_sModelExt hT ha hφ_cd hw_cont hw_per ik
  have heq_r_k := cascadeFirstSensitivity_eq_rModelExt hT ha hφ_cd hw_cont hw_per ik
  have hr_cp := rModelExt_cont_per (φ := φ) (a₀ := a₀) hT ha hw_cont hw_per ik.succ
  have hs_cp := sModelExt_cont_per (φ := φ) (a₀ := a₀) hT ha hw_cont hw_per ik.succ
  have hs_eq : sModelExt T a φ a₀ w isucc.succ =
      scalarPeriodicFilter T (a isucc)
        (fun s ↦ deriv (φ isucc) (cascadeEquilibrium a φ a₀ ik) *
          sModelExt T a φ a₀ w ik.succ s +
          (deriv (deriv (φ isucc)) (cascadeEquilibrium a φ a₀ ik) / 2) *
            rModelExt T a φ a₀ w ik.succ s ^ 2) := by
    rw [sModelExt_succ, hcast]; rfl
  rw [heq_s_succ, heq_s_k, heq_r_k, hs_eq]
  have hp_c : Continuous (fun s ↦ deriv (φ isucc) (cascadeEquilibrium a φ a₀ ik) *
      sModelExt T a φ a₀ w ik.succ s +
      (deriv (deriv (φ isucc)) (cascadeEquilibrium a φ a₀ ik) / 2) *
        rModelExt T a φ a₀ w ik.succ s ^ 2) :=
    (continuous_const.mul hs_cp.1).add (continuous_const.mul (hr_cp.1.pow 2))
  have hp_p : Function.Periodic (fun s ↦ deriv (φ isucc) (cascadeEquilibrium a φ a₀ ik) *
      sModelExt T a φ a₀ w ik.succ s +
      (deriv (deriv (φ isucc)) (cascadeEquilibrium a φ a₀ ik) / 2) *
        rModelExt T a φ a₀ w ik.succ s ^ 2) T := fun s ↦ by
    change _ * sModelExt T a φ a₀ w ik.succ (s + T) +
      _ * rModelExt T a φ a₀ w ik.succ (s + T) ^ 2 = _
    rw [hs_cp.2 s, hr_cp.2 s]
  exact (hasDerivAt_scalarPeriodicFilter hT (ha isucc) hp_c hp_p t).congr_deriv (by ring)

/-- **Uniform second-order expansion of the periodic limit cycle**: for `φᵢ` locally $C^3$ at
`eᵢ₋₁^{a₀}`, there exist `δ > 0` and `C ≥ 0` such that
`|γᵢ^ε(t) - (eᵢ^{a₀} + ε rᵢ(t) + ε² sᵢ(t))| ≤ C |ε|³` uniformly for all `|ε| < δ` and `t : ℝ`. -/
theorem exists_abs_cascadePeriodicOrbit_sub_quadratic_le (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (i : Fin n) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ε : ℝ, |ε| < δ → ∀ t : ℝ,
      |cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ε) i t -
        (cascadeEquilibrium a φ a₀ i + ε * cascadeFirstSensitivity T a φ a₀ w i t +
          ε ^ 2 * cascadeSecondSensitivity T a φ a₀ w i t)| ≤ C * |ε| ^ 3 := by
  obtain ⟨δ, hδ, _, _, C, hC, _, _, _, _, _, _, _, hrem⟩ :=
    stage_expansion_package hT ha hφ_cd hw_cont hw_per i.succ
  have heq_r := cascadeFirstSensitivity_eq_rModelExt hT ha hφ_cd hw_cont hw_per i
  have heq_s := cascadeSecondSensitivity_eq_sModelExt hT ha hφ_cd hw_cont hw_per i
  refine ⟨δ, hδ, C, hC, fun ε hε t ↦ ?_⟩
  rw [heq_r, heq_s]
  exact hrem ε (abs_lt.mp hε) t

private lemma periodicAverage_sModelExt_eq_sum (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T) (m : Fin n) :
    periodicAverage T (cascadeSecondSensitivity T a φ a₀ w m) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Iic m,
        ((a k)⁻¹ * ∏ j ∈ Finset.Ioc k m,
          (a j)⁻¹ * deriv (φ j) (cascadeEquilibriumExt a φ a₀ j.castSucc)) *
          deriv (deriv (φ k)) (cascadeEquilibriumExt a φ a₀ k.castSucc) *
          cascadeFluctuationEnergy T a φ a₀ w k.castSucc := by
  have hc_eq : ∀ i : Fin n, cascadeFluctuationEnergy T a φ a₀ w i.castSucc =
      periodicAverage T (fun t ↦ rModelExt T a φ a₀ w i.castSucc t ^ 2) := by
    intro ⟨k, hk⟩
    cases k with
    | zero =>
      have h0 : (⟨0, hk⟩ : Fin n).castSucc = 0 := by ext; simp
      rw [h0, cascadeFluctuationEnergy_zero, rModelExt_zero]
    | succ r =>
      have hcast : (⟨r + 1, hk⟩ : Fin n).castSucc = (⟨r, Nat.lt_of_succ_lt hk⟩ : Fin n).succ := by
        ext; simp
      rw [hcast, cascadeFluctuationEnergy_succ,
        cascadeFirstSensitivity_eq_rModelExt hT ha hφ_cd hw_cont hw_per]
  rw [cascadeSecondSensitivity_eq_sModelExt hT ha hφ_cd hw_cont hw_per m]
  rcases m with ⟨m, hm⟩
  induction m with
  | zero =>
    let i₀ : Fin n := ⟨0, hm⟩
    have hIic : Finset.Iic i₀ = {i₀} := by ext j; simp [i₀, Fin.le_iff_val_le_val, Fin.ext_iff]
    have h0_cast : i₀.castSucc = 0 := by ext; simp [i₀]
    rw [hIic, Finset.sum_singleton, Finset.Ioc_self, Finset.prod_empty, mul_one, hc_eq i₀]
    change periodicAverage T (sModelExt T a φ a₀ w i₀.succ) = _
    rw [sModelExt_succ, h0_cast, sModelExt_zero, rModelExt_zero]
    simp only [mul_zero, zero_add]
    have hp_c : Continuous (fun t ↦ (deriv (deriv (φ i₀))
        (cascadeEquilibriumExt a φ a₀ 0) / 2) * w t ^ 2) :=
      continuous_const.mul (hw_cont.pow 2)
    have hp_p : Function.Periodic (fun t ↦ (deriv (deriv (φ i₀))
        (cascadeEquilibriumExt a φ a₀ 0) / 2) * w t ^ 2) T := fun t ↦ by simp [hw_per t]
    rw [periodicAverage_scalarPeriodicFilter hT (ha i₀) hp_c hp_p, periodicAverage_const_mul]
    ring
  | succ r ih =>
    have hr : r < n := Nat.lt_of_succ_lt hm
    let ir : Fin n := ⟨r, hr⟩
    let isucc : Fin n := ⟨r + 1, hm⟩
    have hcast : isucc.castSucc = ir.succ := by ext; simp [isucc, ir]
    have hr_cp := rModelExt_cont_per (φ := φ) (a₀ := a₀) hT ha hw_cont hw_per isucc.castSucc
    have hs_cp := sModelExt_cont_per (φ := φ) (a₀ := a₀) hT ha hw_cont hw_per isucc.castSucc
    have hc1 : Continuous (fun t ↦ deriv (φ isucc)
        (cascadeEquilibriumExt a φ a₀ isucc.castSucc) *
        sModelExt T a φ a₀ w isucc.castSucc t) := continuous_const.mul hs_cp.1
    have hc2 : Continuous (fun t ↦ (deriv (deriv (φ isucc))
        (cascadeEquilibriumExt a φ a₀ isucc.castSucc) / 2) *
        rModelExt T a φ a₀ w isucc.castSucc t ^ 2) := continuous_const.mul (hr_cp.1.pow 2)
    have hp_c : Continuous (fun t ↦
        deriv (φ isucc) (cascadeEquilibriumExt a φ a₀ isucc.castSucc) *
          sModelExt T a φ a₀ w isucc.castSucc t +
        (deriv (deriv (φ isucc)) (cascadeEquilibriumExt a φ a₀ isucc.castSucc) / 2) *
          rModelExt T a φ a₀ w isucc.castSucc t ^ 2) := hc1.add hc2
    have hp_p : Function.Periodic (fun t ↦
        deriv (φ isucc) (cascadeEquilibriumExt a φ a₀ isucc.castSucc) *
          sModelExt T a φ a₀ w isucc.castSucc t +
        (deriv (deriv (φ isucc)) (cascadeEquilibriumExt a φ a₀ isucc.castSucc) / 2) *
          rModelExt T a φ a₀ w isucc.castSucc t ^ 2) T := fun t ↦ by
      change _ * sModelExt T a φ a₀ w isucc.castSucc (t + T) +
        _ * rModelExt T a φ a₀ w isucc.castSucc (t + T) ^ 2 = _
      rw [hs_cp.2 t, hr_cp.2 t]
    change periodicAverage T (sModelExt T a φ a₀ w isucc.succ) = _
    rw [sModelExt_succ, periodicAverage_scalarPeriodicFilter hT (ha isucc) hp_c hp_p,
      periodicAverage_add (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T),
      periodicAverage_const_mul, periodicAverage_const_mul, ← hc_eq isucc]
    have hprev_ih : periodicAverage T (sModelExt T a φ a₀ w isucc.castSucc) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Iic ir,
          ((a k)⁻¹ * ∏ j ∈ Finset.Ioc k ir,
            (a j)⁻¹ * deriv (φ j) (cascadeEquilibriumExt a φ a₀ j.castSucc)) *
            deriv (deriv (φ k)) (cascadeEquilibriumExt a φ a₀ k.castSucc) *
            cascadeFluctuationEnergy T a φ a₀ w k.castSucc := by
      rw [hcast]; exact ih hr
    rw [hprev_ih]
    have hsplit_Iic : Finset.Iic isucc = insert isucc (Finset.Iic ir) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, isucc, ir]
      omega
    have hnot_mem : isucc ∉ Finset.Iic ir := by
      simp [Finset.mem_Iic, Fin.le_iff_val_le_val, isucc, ir]
    rw [hsplit_Iic, Finset.sum_insert hnot_mem, Finset.Ioc_self, Finset.prod_empty, mul_one,
      mul_add, mul_add]
    have hlhs_swap : (a isucc)⁻¹ *
        (deriv (φ isucc) (cascadeEquilibriumExt a φ a₀ isucc.castSucc) *
          (1 / 2 * ∑ k ∈ Finset.Iic ir,
            ((a k)⁻¹ * ∏ j ∈ Finset.Ioc k ir,
              (a j)⁻¹ * deriv (φ j) (cascadeEquilibriumExt a φ a₀ j.castSucc)) *
              deriv (deriv (φ k)) (cascadeEquilibriumExt a φ a₀ k.castSucc) *
              cascadeFluctuationEnergy T a φ a₀ w k.castSucc)) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Iic ir,
          (((a isucc)⁻¹ * deriv (φ isucc) (cascadeEquilibriumExt a φ a₀ isucc.castSucc)) *
            (((a k)⁻¹ * ∏ j ∈ Finset.Ioc k ir,
              (a j)⁻¹ * deriv (φ j) (cascadeEquilibriumExt a φ a₀ j.castSucc)) *
              deriv (deriv (φ k)) (cascadeEquilibriumExt a φ a₀ k.castSucc) *
              cascadeFluctuationEnergy T a φ a₀ w k.castSucc)) := by
      rw [← Finset.mul_sum]; ring
    rw [hlhs_swap]
    have hhead : (a isucc)⁻¹ *
        (deriv (deriv (φ isucc)) (cascadeEquilibriumExt a φ a₀ isucc.castSucc) / 2 *
          cascadeFluctuationEnergy T a φ a₀ w isucc.castSucc) =
        1 / 2 * ((a isucc)⁻¹ *
          deriv (deriv (φ isucc)) (cascadeEquilibriumExt a φ a₀ isucc.castSucc) *
          cascadeFluctuationEnergy T a φ a₀ w isucc.castSucc) := by ring
    rw [add_comm _ ((a isucc)⁻¹ * (_ / 2 * _)), hhead]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ ir := Finset.mem_Iic.mp hk
    have hsplit_Ioc : Finset.Ioc k isucc = insert isucc (Finset.Ioc k ir) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert, Fin.lt_def, Fin.le_iff_val_le_val,
        Fin.ext_iff, isucc, ir]
      have hkr : (k : ℕ) ≤ r := Fin.le_iff_val_le_val.mp hk_le
      omega
    have hnot_ioc : isucc ∉ Finset.Ioc k ir := by
      simp [Finset.mem_Ioc, Fin.le_iff_val_le_val, isucc, ir]
    rw [hsplit_Ioc, Finset.prod_insert hnot_ioc]
    ring

/-- **Second-order asymptotic expansion of GOE (local $C^3$ version)**: for `v_ε(t) = a₀ + ε w(t)`
with `w` continuous, `T`-periodic (`0 < T`), and `⟨w⟩_T = 0`, and `φᵢ` $C^3$ on a neighborhood of
`eᵢ₋₁^{a₀}`,
`GOE(v_ε) - (ε² / 2) * ∑ k, ρₖ * φₖ''(eₖ₋₁^{a₀}) * cₖ₋₁ = O(ε³)` as `ε → 0`. -/
theorem cascadeGOE_secondOrder_isBigO_of_contDiffAt [NeZero n] (hT : 0 < T)
    (ha : ∀ i, 0 < a i)
    (hφ_cd : ∀ i, ContDiffAt ℝ 3 (φ i) (cascadeEquilibriumExt a φ a₀ i.castSucc))
    (hw_cont : Continuous w) (hw_per : Function.Periodic w T)
    (hw_avg : periodicAverage T w = 0) :
    (fun ε ↦ cascadeGOE T a φ (cascadePerturbedInput a₀ w ε) -
      (ε ^ 2 / 2) * ∑ k : Fin n,
        cascadeDiffGain a φ a₀ k *
          deriv (deriv (φ k)) (cascadeEquilibriumExt a φ a₀ k.castSucc) *
          cascadeFluctuationEnergy T a φ a₀ w k.castSucc) =O[𝓝 0]
      fun ε ↦ ε ^ 3 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  obtain ⟨δ, hδ, C, hC, hrem⟩ :=
    exists_abs_cascadePeriodicOrbit_sub_quadratic_le hT ha hφ_cd hw_cont hw_per last
  obtain ⟨δ_s, hδ_s, _, _, _, _, hγ_c_s, _, _, _, _, _, _, _⟩ :=
    stage_expansion_package hT ha hφ_cd hw_cont hw_per last.succ
  set δ' : ℝ := min δ δ_s
  have hδ' : 0 < δ' := lt_min hδ hδ_s
  have hr_avg := periodicAverage_cascadeFirstSensitivity_eq_zero hT ha hφ_cd
    hw_cont hw_per hw_avg last
  have hs_avg := periodicAverage_sModelExt_eq_sum hT ha hφ_cd hw_cont hw_per last
  have hIic : Finset.Iic last = Finset.univ := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val, last]
    omega
  have hs_avg' : periodicAverage T (cascadeSecondSensitivity T a φ a₀ w last) =
      (1 / 2 : ℝ) * ∑ k : Fin n,
        cascadeDiffGain a φ a₀ k *
          deriv (deriv (φ k)) (cascadeEquilibriumExt a φ a₀ k.castSucc) *
          cascadeFluctuationEnergy T a φ a₀ w k.castSucc := by
    rw [hs_avg, hIic]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hIoc : Finset.Ioc k last = Finset.Ioi k := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_Ioi, Fin.le_iff_val_le_val, last]
      omega
    rw [hIoc, cascadeDiffGain_def]
  have hr_cont : Continuous (cascadeFirstSensitivity T a φ a₀ w last) := by
    rw [cascadeFirstSensitivity_eq_rModelExt hT ha hφ_cd hw_cont hw_per last]
    exact (rModelExt_cont_per hT ha hw_cont hw_per last.succ).1
  have hs_cont : Continuous (cascadeSecondSensitivity T a φ a₀ w last) := by
    rw [cascadeSecondSensitivity_eq_sModelExt hT ha hφ_cd hw_cont hw_per last]
    exact (sModelExt_cont_per hT ha hw_cont hw_per last.succ).1
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhds (by linarith : -δ' < 0) hδ'] with ε hε
  have hε_abs : |ε| < δ' := abs_lt.mpr hε
  have hε_δ : |ε| < δ := lt_of_lt_of_le hε_abs (min_le_left _ _)
  have hε_δs : ε ∈ Ioo (-δ_s) δ_s :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hε.1,
      lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  have hγ_cont : Continuous (cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ε) last) :=
    hγ_c_s.comp_continuous (continuous_const.prodMk continuous_id) fun t ↦ ⟨hε_δs, mem_univ t⟩
  let q_quad : ℝ → ℝ := fun t ↦
    cascadeEquilibrium a φ a₀ last +
      ε * cascadeFirstSensitivity T a φ a₀ w last t +
      ε ^ 2 * cascadeSecondSensitivity T a φ a₀ w last t
  have hq_cont : Continuous q_quad :=
    (continuous_const.add (continuous_const.mul hr_cont)).add (continuous_const.mul hs_cont)
  have hq_avg : periodicAverage T q_quad =
      cascadeEquilibrium a φ a₀ last +
        (ε ^ 2 / 2) * ∑ k : Fin n,
          cascadeDiffGain a φ a₀ k *
            deriv (deriv (φ k)) (cascadeEquilibriumExt a φ a₀ k.castSucc) *
            cascadeFluctuationEnergy T a φ a₀ w k.castSucc := by
    have hq1_c : Continuous (fun t ↦
        cascadeEquilibrium a φ a₀ last + ε * cascadeFirstSensitivity T a φ a₀ w last t) :=
      continuous_const.add (continuous_const.mul hr_cont)
    have hq2_c : Continuous (fun t ↦
        ε ^ 2 * cascadeSecondSensitivity T a φ a₀ w last t) :=
      continuous_const.mul hs_cont
    have hqr_c : Continuous (fun t ↦ ε * cascadeFirstSensitivity T a φ a₀ w last t) :=
      continuous_const.mul hr_cont
    dsimp [q_quad]
    rw [periodicAverage_add (hq1_c.intervalIntegrable 0 T) (hq2_c.intervalIntegrable 0 T),
      periodicAverage_add intervalIntegrable_const (hqr_c.intervalIntegrable 0 T),
      periodicAverage_const hT.ne', periodicAverage_const_mul, periodicAverage_const_mul,
      hr_avg, hs_avg']
    ring
  have hv_avg : periodicAverage T (cascadePerturbedInput a₀ w ε) = a₀ :=
    periodicAverage_cascadePerturbedInput hT.ne' a₀ (hw_cont.intervalIntegrable 0 T) hw_avg ε
  have hgoe_diff : cascadeGOE T a φ (cascadePerturbedInput a₀ w ε) -
      (ε ^ 2 / 2) * ∑ k : Fin n,
        cascadeDiffGain a φ a₀ k *
          deriv (deriv (φ k)) (cascadeEquilibriumExt a φ a₀ k.castSucc) *
          cascadeFluctuationEnergy T a φ a₀ w k.castSucc =
      periodicAverage T (fun t ↦
        cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ε) last t - q_quad t) := by
    rw [cascadeGOE_def, hv_avg]
    change periodicAverage T (cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ε) last) -
        cascadeEquilibrium a φ a₀ last - _ = _
    rw [periodicAverage_sub (hγ_cont.intervalIntegrable 0 T) (hq_cont.intervalIntegrable 0 T),
      hq_avg]
    ring
  rw [hgoe_diff, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hdiff_int : IntervalIntegrable
      (fun t ↦ cascadePeriodicOrbit T a φ (cascadePerturbedInput a₀ w ε) last t - q_quad t)
      volume 0 T := (hγ_cont.sub hq_cont).intervalIntegrable 0 T
  have hupper := periodicAverage_mono hT.le hdiff_int intervalIntegrable_const
    fun t _ ↦ (abs_le.mp (hrem ε hε_δ t)).2
  have hlower := periodicAverage_mono hT.le intervalIntegrable_const hdiff_int
    fun t _ ↦ (abs_le.mp (hrem ε hε_δ t)).1
  rw [periodicAverage_const hT.ne'] at hupper hlower
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Second-order asymptotic expansion of GOE (global $C^3$ version)**: for globally $C^3$
nonlinearities `φᵢ : ℝ → ℝ` and `v_ε(t) = a₀ + ε w(t)` (`w` continuous, `T`-periodic, `⟨w⟩_T = 0`),
`GOE(v_ε) - (ε² / 2) * ∑ k, ρₖ * φₖ''(eₖ₋₁^{a₀}) * cₖ₋₁ = O(ε³)` as `ε → 0`. -/
theorem cascadeGOE_secondOrder_isBigO [NeZero n] (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ : ∀ i, ContDiff ℝ 3 (φ i)) (hw_cont : Continuous w) (hw_per : Function.Periodic w T)
    (hw_avg : periodicAverage T w = 0) :
    (fun ε ↦ cascadeGOE T a φ (cascadePerturbedInput a₀ w ε) -
      (ε ^ 2 / 2) * ∑ k : Fin n,
        cascadeDiffGain a φ a₀ k *
          deriv (deriv (φ k)) (cascadeEquilibriumExt a φ a₀ k.castSucc) *
          cascadeFluctuationEnergy T a φ a₀ w k.castSucc) =O[𝓝 0]
      fun ε ↦ ε ^ 3 :=
  cascadeGOE_secondOrder_isBigO_of_contDiffAt hT ha (fun i ↦ (hφ i).contDiffAt)
    hw_cont hw_per hw_avg

end ParametricExpansion

end Papers.arxiv_2608_15214
