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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2608_15214.SmallAmplitude

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Examples of Positive and Sign-Reversed Gain of Entrainment

This module formalizes the concrete analytical cascade examples in Sections I and II of Ram Massas
and Michael Margaliot, *Gain of Entrainment in Nonlinear Cascades* (`arXiv:2608.15214v1`):

1. **Planar Pavlov–van de Wouw–Nijmeijer cascade (Examples 1 & 3)**:
   - Explicit planar ODE `x₁' = -x₁ + x₂²`, `x₂' = -x₂ + u`, `y = x₁` (`IsPavlovCascadeSolOn`,
     `IsPavlovCascadeSol`) and its coordinate equivalence `(ξ₁, ξ₂) = (x₂, x₁)` with the
     two-stage feedforward cascade `a = ![1, 1]`, `φ = ![id, (· ^ 2)]`
     (`quadraticCascadeRates`, `quadraticCascadePhi`).
   - Exact reduction `J₁(u) = 0` and `GOE(u) = J₂(u) = ⟨(γ₁^u)²⟩_T - ⟨γ₁^u⟩_T²` for every
     continuous `T`-periodic input `u`.
   - Zero-input convergence `x(t) → 0` and exact harmonic response for `u₁(t) = A * sin (ω * t)`
     (`A, ω > 0`, `T = 2 * π / ω`), including the closed-form stage-1 wave
     `γ₁^{u₁}(t) = (A / (1 + ω²)) sin (ω t) - (A ω / (1 + ω²)) cos (ω t)`, the closed-form terminal
     periodic output `s(ω) γ_out(t) = 4 A² ω² + A² - 2 A² ω sin (2 t ω - p(ω)) -
     A² cos (2 t ω - p(ω))` with `s(ω) = 2 (4 ω⁴ + 5 ω² + 1)` and `p(ω) = 2 arctan ω`,
     `GOE(u₁) = A² / (2 (1 + ω²)) > 0`, high-frequency attenuation `ω → ∞`, and small/large
     amplitude scaling of `GOE(u₁) / A`.
2. **Convex stages with negative GOE via downstream sign reversal (Example 6)**:
   - Two-stage cascade `a = ![1, 1]`, `φ = ![(· ^ 2), Neg.neg]` (`signReversalCascadeRates`,
     `signReversalCascadePhi`) where both `φᵢ` are convex on `ℝ`, yet `J₂(u) = 0`,
     `L₂(u) = -1`, `GOE(u) = -J₁(u)`, and for `v(t) = A * sin (ω * t)`, `J₁(v) = A² / 2` and
     `GOE(v) = -A² / 2 < 0`.
3. **Intended-domain joint non-vacuity verification**:
   - Concrete two-stage smooth strictly convex/monotone cascade (`φ₀(s) = s²`, `φ₁(s) = exp s`)
     simultaneously inhabiting every hypothesis of the exact decomposition, convex sign criterion,
     strict positivity criterion (with nonempty downstream `Ioi k`), Bregman decomposition, and
     second-order asymptotic expansion.

## Main declarations

- `IsPavlovCascadeSolOn`, `IsPavlovCascadeSol`, `quadraticCascadeRates`,
  `quadraticCascadePhi`, `pavlovScale`, `pavlovPhase`
- `isPavlovCascadeSolOn_iff_isCascadeSolOn`, `isPavlovCascadeSol_iff_isCascadeSol`,
  `pavlovCascade_tendsto_zero`, `pavlovCascade_tendsto_periodicOrbit`
- `quadraticCascade_jensenGap_zero`, `quadraticCascade_goe_eq_variance`,
  `quadraticCascade_periodicOrbit_zero_sin`, `pavlovCascade_output_periodicOrbit`,
  `quadraticCascade_goe_sin`, `quadraticCascade_goe_sin_pos`,
  `quadraticCascade_goe_sin_tendsto_zero_atTop`,
  `quadraticCascade_goe_div_amp_tendsto_zero`,
  `quadraticCascade_goe_div_amp_tendsto_atTop`
- `signReversalCascadeRates`, `signReversalCascadePhi`,
  `signReversalCascade_convex`, `signReversalCascade_jensenGap_one`,
  `signReversalCascade_secantGain_one`, `signReversalCascade_goe`,
  `signReversalCascade_jensenGap_zero_sin`, `signReversalCascade_goe_sin`
- `expQuadraticCascade_joint_nonvacuity`

## Source correspondence

- `main.tex` (`arXiv:2608.15214v1`):
  - Example 1 (`\label{exa:nonlin_with_goe}`, `\eqref{eq:nolonpav}`, `\eqref{eq:GOE_ISQUAD}`,
    lines 136–182): `IsPavlovCascadeSolOn`, `pavlovCascade_tendsto_zero`,
    `pavlovCascade_tendsto_periodicOrbit`, `pavlovCascade_output_periodicOrbit`,
    `quadraticCascade_goe_sin`, `quadraticCascade_goe_sin_tendsto_zero_atTop`,
    `quadraticCascade_goe_div_amp_tendsto_zero`,
    `quadraticCascade_goe_div_amp_tendsto_atTop`.
  - Example 3 (`\eqref{eq:samae}`, lines 995–1059):
    `isPavlovCascadeSolOn_iff_isCascadeSolOn`, `quadraticCascade_jensenGap_zero`,
    `quadraticCascade_goe_eq_variance`, `quadraticCascade_periodicOrbit_zero_sin`,
    `quadraticCascade_goe_sin`.
  - Example 6 (`\label{exa:negative}`, lines 1090–1135):
    `signReversalCascade_convex`, `signReversalCascade_jensenGap_one`,
    `signReversalCascade_secantGain_one`, `signReversalCascade_goe`,
    `signReversalCascade_jensenGap_zero_sin`, `signReversalCascade_goe_sin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15214

open Asymptotics Filter Function MeasureTheory ODE PaperLib.Calculus PaperLib.ODE Set
open scoped Topology BigOperators

/-! ### 1. Examples 1 and 3: Planar quadratic cascade and closed-form harmonic response -/

/-- Decay rates `a = ![1, 1]` of the two-stage quadratic cascade in Examples 1 and 3. -/
def quadraticCascadeRates : Fin 2 → ℝ := ![1, 1]

/-- Stage nonlinearities `φ₁(s) = s`, `φ₂(s) = s ^ 2` of the two-stage cascade in Example 3. -/
def quadraticCascadePhi : Fin 2 → ℝ → ℝ := ![fun s ↦ s, fun s ↦ s ^ 2]

/-- Frequency scale factor `s(ω) = 2 * (4 * ω ^ 4 + 5 * ω ^ 2 + 1)` in Example 1. -/
def pavlovScale (ω : ℝ) : ℝ := 2 * (4 * ω ^ 4 + 5 * ω ^ 2 + 1)

/-- Phase lag `p(ω) = 2 * arctan ω` of the second-harmonic output response in Example 1. -/
noncomputable def pavlovPhase (ω : ℝ) : ℝ := 2 * Real.arctan ω

/-- Classical solution on `S ⊆ ℝ` of the planar ODE `x₁' = -x₁ + x₂²`, `x₂' = -x₂ + u`
(`\eqref{eq:nolonpav}` in Example 1, where output is `y = x₁ = x · 0`). -/
def IsPavlovCascadeSolOn (u : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt (fun s ↦ x s 0) (-x t 0 + (x t 1) ^ 2) S t ∧
    HasDerivWithinAt (fun s ↦ x s 1) (-x t 1 + u t) S t

/-- Global classical solution on `ℝ` of `x₁' = -x₁ + x₂²`, `x₂' = -x₂ + u`. -/
def IsPavlovCascadeSol (u : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ x s 0) (-x t 0 + (x t 1) ^ 2) t ∧
    HasDerivAt (fun s ↦ x s 1) (-x t 1 + u t) t

@[simp]
theorem quadraticCascadeRates_zero : quadraticCascadeRates 0 = 1 := rfl

@[simp]
theorem quadraticCascadeRates_one : quadraticCascadeRates 1 = 1 := rfl

@[simp]
theorem quadraticCascadePhi_zero (s : ℝ) : quadraticCascadePhi 0 s = s := rfl

@[simp]
theorem quadraticCascadePhi_one (s : ℝ) : quadraticCascadePhi 1 s = s ^ 2 := rfl

private lemma quadraticCascadeRates_pos : ∀ i : Fin 2, 0 < quadraticCascadeRates i := by
  intro i; fin_cases i <;> simp

private lemma continuous_quadraticCascadePhi : ∀ i : Fin 2, Continuous (quadraticCascadePhi i) := by
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_pow 2

private lemma cascadePredecessorSignal_fin2_zero (u : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (t : ℝ) :
    cascadePredecessorSignal u x 0 t = u t :=
  cascadePredecessorSignal_zero u x (by decide) t

private lemma cascadePredecessorSignal_fin2_one (u : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (t : ℝ) :
    cascadePredecessorSignal u x 1 t = x t 0 :=
  cascadePredecessorSignal_succ u x (k := 0) (by decide) t

/-- Coordinate swap `(ξ₁, ξ₂) = (x₂, x₁)` identifies the planar system `x₁' = -x₁ + x₂²`,
`x₂' = -x₂ + u` of Example 1 with the feedforward cascade `ξ₁' = -ξ₁ + u`, `ξ₂' = -ξ₂ + ξ₁²` of
Example 3 on any domain `S ⊆ ℝ`. -/
theorem isPavlovCascadeSolOn_iff_isCascadeSolOn (u : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (S : Set ℝ) :
    IsPavlovCascadeSolOn u x S ↔
      IsCascadeSolOn quadraticCascadeRates quadraticCascadePhi u
        (fun t ↦ ![x t 1, x t 0]) S := by
  constructor
  · intro hx i t ht
    fin_cases i
    · simpa [cascadePredecessorSignal_fin2_zero] using (hx t ht).2
    · simpa [cascadePredecessorSignal_fin2_one] using (hx t ht).1
  · intro hx t ht
    have h0 := hx 0 t ht
    have h1 := hx 1 t ht
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      quadraticCascadeRates_zero, quadraticCascadeRates_one, neg_one_mul,
      quadraticCascadePhi_zero, quadraticCascadePhi_one,
      cascadePredecessorSignal_fin2_zero, cascadePredecessorSignal_fin2_one] at h0 h1
    exact ⟨h1, h0⟩

/-- Global coordinate equivalence between `IsPavlovCascadeSol` and `IsCascadeSol`. -/
theorem isPavlovCascadeSol_iff_isCascadeSol (u : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) :
    IsPavlovCascadeSol u x ↔
      IsCascadeSol quadraticCascadeRates quadraticCascadePhi u (fun t ↦ ![x t 1, x t 0]) := by
  constructor
  · intro hx i t
    fin_cases i
    · simpa [cascadePredecessorSignal_fin2_zero] using (hx t).2
    · simpa [cascadePredecessorSignal_fin2_one] using (hx t).1
  · intro hx t
    have h0 := hx 0 t
    have h1 := hx 1 t
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      quadraticCascadeRates_zero, quadraticCascadeRates_one, neg_one_mul,
      quadraticCascadePhi_zero, quadraticCascadePhi_one,
      cascadePredecessorSignal_fin2_zero, cascadePredecessorSignal_fin2_one] at h0 h1
    exact ⟨h1, h0⟩

/-- Under zero control `u₂ ≡ 0`, the constant-input equilibrium of the quadratic cascade is `0`. -/
@[simp]
theorem quadraticCascade_equilibrium_zero :
    cascadeEquilibrium quadraticCascadeRates quadraticCascadePhi 0 = 0 := by
  ext i
  fin_cases i
  · simp [cascadeEquilibrium_def]
  · change (quadraticCascadeRates 1)⁻¹ *
      quadraticCascadePhi 1 (cascadeEquilibrium quadraticCascadeRates quadraticCascadePhi 0 0) = 0
    have h0 : cascadeEquilibrium quadraticCascadeRates quadraticCascadePhi 0 0 = 0 := by
      simp [cascadeEquilibrium_def]
    simp [h0]

/-- Under zero control `u₂ ≡ 0`, every forward trajectory `(x₁, x₂)` of Example 1 converges to `0`
as `t → ∞` (so in particular the output `y(t) = x₁(t)` converges to `0`). -/
theorem pavlovCascade_tendsto_zero {t₀ : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsPavlovCascadeSolOn (fun _ ↦ 0) x (Ici t₀)) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto (fun t ↦ x t 0) atTop (𝓝 0) := by
  have hcas := (isPavlovCascadeSolOn_iff_isCascadeSolOn (fun _ ↦ 0) x (Ici t₀)).mp hx
  have hlim := tendsto_cascadeSolOn_cascadeEquilibrium quadraticCascadeRates_pos
    continuous_quadraticCascadePhi 0 hcas
  rw [quadraticCascade_equilibrium_zero, tendsto_pi_nhds] at hlim
  have hx0 : Tendsto (fun t ↦ x t 0) atTop (𝓝 0) := by simpa using hlim 1
  have hx1 : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by simpa using hlim 0
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ ?_, hx0⟩
  fin_cases i
  · exact hx0
  · exact hx1

/-- Global entrainment of the planar system of Example 1 to its unique `T`-periodic limit cycle
`(γ₂^u, γ₁^u)` for any continuous `T`-periodic control `u` (`0 < T`). -/
theorem pavlovCascade_tendsto_periodicOrbit {T t₀ : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u T) {x : ℝ → Fin 2 → ℝ}
    (hx : IsPavlovCascadeSolOn u x (Ici t₀)) :
    Tendsto (fun t ↦ x t -
      ![cascadePeriodicOrbit T quadraticCascadeRates quadraticCascadePhi u 1 t,
        cascadePeriodicOrbit T quadraticCascadeRates quadraticCascadePhi u 0 t])
      atTop (𝓝 0) := by
  have hcas := (isPavlovCascadeSolOn_iff_isCascadeSolOn u x (Ici t₀)).mp hx
  have hlim := tendsto_sub_cascadePeriodicOrbit_nhds_zero hT quadraticCascadeRates_pos
    continuous_quadraticCascadePhi hu_cont hu_per hcas
  rw [tendsto_pi_nhds] at hlim ⊢
  intro i
  fin_cases i
  · simpa using hlim 1
  · simpa using hlim 0

/-- Stage-1 Jensen gap `J₁(u) = 0` in Example 3 for every continuous `T`-periodic control `u`. -/
theorem quadraticCascade_jensenGap_zero {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : Continuous u) :
    cascadeJensenGap T quadraticCascadeRates quadraticCascadePhi u 0 = 0 :=
  cascadeJensenGap_eq_zero_of_affine hT quadraticCascadeRates quadraticCascadePhi u 0
    (α := 1) (β := 0) (fun x ↦ by simp) (by simpa using hu_cont.continuousOn)

/-- Exact variance formula `GOE(u) = J₂(u) = ⟨(γ₁^u)²⟩_T - ⟨γ₁^u⟩_T²` in Example 3 for every
continuous `T`-periodic control `u` (`0 < T`). -/
theorem quadraticCascade_goe_eq_variance {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u T) :
    cascadeGOE T quadraticCascadeRates quadraticCascadePhi u =
      cascadeJensenGap T quadraticCascadeRates quadraticCascadePhi u 1 ∧
    cascadeGOE T quadraticCascadeRates quadraticCascadePhi u =
      periodicAverage T
        (fun t ↦ (cascadePeriodicOrbit T quadraticCascadeRates quadraticCascadePhi u 0 t) ^ 2) -
      (periodicAverage T
        (cascadePeriodicOrbit T quadraticCascadeRates quadraticCascadePhi u 0)) ^ 2 := by
  have hgoe := cascadeGOE_eq_sum_weight_mul_jensenGap hT quadraticCascadeRates_pos
    continuous_quadraticCascadePhi hu_cont hu_per
  have hj0 := quadraticCascade_jensenGap_zero hT hu_cont
  have hw1 : cascadeWeight T quadraticCascadeRates quadraticCascadePhi u 1 = 1 := by
    rw [cascadeWeight_def]
    have hIoi : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
    rw [hIoi, Finset.prod_empty, quadraticCascadeRates_one, inv_one, mul_one]
  have h1 : cascadeGOE T quadraticCascadeRates quadraticCascadePhi u =
      cascadeJensenGap T quadraticCascadeRates quadraticCascadePhi u 1 := by
    rw [hgoe, Fin.sum_univ_two, hj0, hw1, mul_zero, zero_add, one_mul]
  refine ⟨h1, ?_⟩
  rw [h1, cascadeJensenGap_def]
  rfl

private lemma periodic_sin_two_pi_div {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (fun t ↦ Real.sin (ω * t)) (2 * Real.pi / ω) := fun t ↦ by
  dsimp only
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp [hω]
  rw [harg, Real.sin_add_two_pi]

private lemma periodic_cos_two_pi_div {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (fun t ↦ Real.cos (ω * t)) (2 * Real.pi / ω) := fun t ↦ by
  dsimp only
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp [hω]
  rw [harg, Real.cos_add_two_pi]

/-- Closed-form stage-1 periodic response `γ₁^{u₁}` (`\label{eq:gamma2-positive}` in Example 3)
under harmonic forcing `u₁(t) = A * sin (ω * t)` (`ω > 0`, `T = 2 * π / ω`). -/
theorem quadraticCascade_periodicOrbit_zero_sin (A : ℝ) {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    cascadePeriodicOrbit (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
        (fun s ↦ A * Real.sin (ω * s)) 0 t =
      (A / (1 + ω ^ 2)) * Real.sin (ω * t) - (A * ω / (1 + ω ^ 2)) * Real.cos (ω * t) := by
  have hT : 0 < 2 * Real.pi / ω := div_pos Real.two_pi_pos hω
  rw [cascadePeriodicOrbit_def]
  have hcast : (0 : Fin 2).castSucc = 0 := rfl
  rw [hcast, cascadePeriodicOrbitExt_zero, quadraticCascadeRates_zero]
  have hfun : (fun s ↦ quadraticCascadePhi 0 (A * Real.sin (ω * s))) =
      fun s ↦ A * Real.sin (ω * s) + 0 * Real.cos (ω * s) := by
    ext s; simp
  rw [hfun, scalarPeriodicFilter_sin_cos hT zero_lt_one (periodic_sin_two_pi_div hω.ne')
    (periodic_cos_two_pi_div hω.ne') t]
  ring

/-- Closed-form output periodic orbit of Example 1: for `u₁(t) = A * sin (ω * t)` (`ω > 0`,
`T = 2 * π / ω`), `s(ω) * γ_out(t) = 4 A² ω² + A² - 2 A² ω sin (2 t ω - p(ω)) -
A² cos (2 t ω - p(ω))` where `s(ω) = 2 (4 ω⁴ + 5 ω² + 1)` and `p(ω) = 2 arctan ω`. -/
theorem pavlovCascade_output_periodicOrbit (A : ℝ) {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    pavlovScale ω *
        cascadePeriodicOrbit (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
          (fun s ↦ A * Real.sin (ω * s)) 1 t =
      4 * A ^ 2 * ω ^ 2 + A ^ 2 -
        2 * A ^ 2 * ω * Real.sin (2 * t * ω - pavlovPhase ω) -
        A ^ 2 * Real.cos (2 * t * ω - pavlovPhase ω) := by
  have hT : 0 < 2 * Real.pi / ω := div_pos Real.two_pi_pos hω
  have h1ω_pos : 0 < 1 + ω ^ 2 := by positivity
  have hs_pos : 0 < pavlovScale ω := by dsimp [pavlovScale]; positivity
  set p := pavlovPhase ω
  have hcos_p : Real.cos p = (1 - ω ^ 2) / (1 + ω ^ 2) := by
    dsimp [p, pavlovPhase]
    have hc := Real.cos_arctan ω
    have hs := Real.sin_arctan ω
    have hsq : Real.sqrt (1 + ω ^ 2) ^ 2 = 1 + ω ^ 2 := Real.sq_sqrt h1ω_pos.le
    rw [Real.cos_two_mul', hc, hs, div_pow, div_pow, one_pow, hsq]
    ring
  have hsin_p : Real.sin p = 2 * ω / (1 + ω ^ 2) := by
    dsimp [p, pavlovPhase]
    have hc := Real.cos_arctan ω
    have hs := Real.sin_arctan ω
    have hsq : Real.sqrt (1 + ω ^ 2) * Real.sqrt (1 + ω ^ 2) = 1 + ω ^ 2 :=
      Real.mul_self_sqrt h1ω_pos.le
    rw [Real.sin_two_mul, hs, hc]
    calc 2 * (ω / Real.sqrt (1 + ω ^ 2)) * (1 / Real.sqrt (1 + ω ^ 2))
        = 2 * ω / (Real.sqrt (1 + ω ^ 2) * Real.sqrt (1 + ω ^ 2)) := by ring
      _ = 2 * ω / (1 + ω ^ 2) := by rw [hsq]
  let g₁ : ℝ → ℝ :=
    cascadePeriodicOrbit (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun s ↦ A * Real.sin (ω * s)) 0
  have hg₁_sq : ∀ r : ℝ, (g₁ r) ^ 2 =
      (A ^ 2 / (2 * (1 + ω ^ 2))) * (1 - Real.cos (2 * r * ω - p)) := by
    intro r
    dsimp [g₁]
    rw [quadraticCascade_periodicOrbit_zero_sin A hω r, Real.cos_sub, hcos_p, hsin_p]
    have harg : 2 * r * ω = 2 * (ω * r) := by ring
    rw [harg, Real.cos_two_mul', Real.sin_two_mul]
    have hcos2 : Real.cos (ω * r) ^ 2 = 1 - Real.sin (ω * r) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (ω * r)]
    field_simp [h1ω_pos.ne']
    rw [sub_sq, mul_pow, hcos2]
    ring
  let z : ℝ → ℝ := fun r ↦
    (4 * A ^ 2 * ω ^ 2 + A ^ 2 -
      2 * A ^ 2 * ω * Real.sin (2 * r * ω - p) -
      A ^ 2 * Real.cos (2 * r * ω - p)) / pavlovScale ω
  have hz_per : Function.Periodic z (2 * Real.pi / ω) := fun r ↦ by
    dsimp [z]
    have harg : 2 * (r + 2 * Real.pi / ω) * ω - p =
        (2 * r * ω - p) + (2 : ℕ) * (2 * Real.pi) := by
      push_cast; field_simp [hω.ne']; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  have hz_deriv : ∀ r : ℝ, HasDerivAt z (-1 * z r + (g₁ r) ^ 2) r := by
    intro r
    have hlin : HasDerivAt (fun s ↦ 2 * s * ω - p) (2 * ω) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * (2 * ω) - p) (1 * (2 * ω) - 0) r :=
        ((hasDerivAt_id r).mul_const (2 * ω)).fun_sub (hasDerivAt_const r p)
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      exact Filter.Eventually.of_forall fun s ↦ by dsimp; ring
    have hds : HasDerivAt (fun s ↦ Real.sin (2 * s * ω - p))
        (Real.cos (2 * r * ω - p) * (2 * ω)) r := hlin.sin
    have hdc : HasDerivAt (fun s ↦ Real.cos (2 * s * ω - p))
        (-Real.sin (2 * r * ω - p) * (2 * ω)) r := hlin.cos
    have hnum : HasDerivAt (fun s ↦ 4 * A ^ 2 * ω ^ 2 + A ^ 2 -
        2 * A ^ 2 * ω * Real.sin (2 * s * ω - p) - A ^ 2 * Real.cos (2 * s * ω - p))
        (0 - 2 * A ^ 2 * ω * (Real.cos (2 * r * ω - p) * (2 * ω)) -
          A ^ 2 * (-Real.sin (2 * r * ω - p) * (2 * ω))) r :=
      ((hasDerivAt_const r (4 * A ^ 2 * ω ^ 2 + A ^ 2)).fun_sub
        (hds.const_mul (2 * A ^ 2 * ω))).fun_sub (hdc.const_mul (A ^ 2))
    refine (hnum.div_const (pavlovScale ω)).congr_deriv ?_
    rw [hg₁_sq r]
    dsimp [z, pavlovScale]
    field_simp [h1ω_pos.ne', hs_pos.ne']
    ring
  have hu_cont : Continuous (fun s ↦ A * Real.sin (ω * s)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hu_per : Function.Periodic (fun s ↦ A * Real.sin (ω * s)) (2 * Real.pi / ω) :=
    fun s ↦ congrArg (A * ·) (periodic_sin_two_pi_div hω.ne' s)
  have hg₁_cont : Continuous g₁ := continuous_cascadePeriodicOrbit hT quadraticCascadeRates_pos
    continuous_quadraticCascadePhi hu_cont hu_per 0
  have hg₁_per : Function.Periodic g₁ (2 * Real.pi / ω) :=
    periodic_cascadePeriodicOrbit quadraticCascadeRates quadraticCascadePhi hu_per 0
  have hg₁_sq_c : Continuous (fun s ↦ (g₁ s) ^ 2) := hg₁_cont.pow 2
  have hz_eq := eq_scalarPeriodicFilter_of_periodic_hasDerivAt hT zero_lt_one
    hg₁_sq_c (fun s ↦ congrArg (· ^ 2) (hg₁_per s)) hz_per hz_deriv
  have horb1 : cascadePeriodicOrbit (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun s ↦ A * Real.sin (ω * s)) 1 = scalarPeriodicFilter (2 * Real.pi / ω) 1
      (fun s ↦ (g₁ s) ^ 2) := by
    ext s
    rw [cascadePeriodicOrbit_def, quadraticCascadeRates_one]
    rfl
  rw [horb1, ← hz_eq]
  dsimp [z]
  field_simp [hs_pos.ne']

/-- Exact formula `GOE(u₁) = A² / (2 * (1 + ω²))` (`\eqref{eq:GOE_ISQUAD}`) for harmonic forcing
`u₁(t) = A * sin (ω * t)` (`ω > 0`, `T = 2 * π / ω`), together with vanishing stage-1 mean
`⟨u₁⟩_T = ⟨γ₁^{u₁}⟩_T = 0`. -/
theorem quadraticCascade_goe_sin (A : ℝ) {ω : ℝ} (hω : 0 < ω) :
    periodicAverage (2 * Real.pi / ω) (fun t ↦ A * Real.sin (ω * t)) = 0 ∧
    periodicAverage (2 * Real.pi / ω)
      (cascadePeriodicOrbit (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
        (fun t ↦ A * Real.sin (ω * t)) 0) = 0 ∧
    cascadeGOE (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) = A ^ 2 / (2 * (1 + ω ^ 2)) := by
  set T : ℝ := 2 * Real.pi / ω
  have hT : 0 < T := div_pos Real.two_pi_pos hω
  have h1ω_pos : 0 < 1 + ω ^ 2 := by positivity
  have hu_avg : periodicAverage T (fun t ↦ A * Real.sin (ω * t)) = 0 := by
    rw [periodicAverage_const_mul, periodicAverage_sin_two_pi_div hω.ne', mul_zero]
  have hs_c : Continuous (fun t ↦ Real.sin (ω * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hc_c : Continuous (fun t ↦ Real.cos (ω * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hg₁_eq : cascadePeriodicOrbit T quadraticCascadeRates quadraticCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) 0 =
      fun t ↦ (A / (1 + ω ^ 2)) * Real.sin (ω * t) - (A * ω / (1 + ω ^ 2)) * Real.cos (ω * t) :=
    funext (quadraticCascade_periodicOrbit_zero_sin A hω)
  have hg₁_avg : periodicAverage T
      (cascadePeriodicOrbit T quadraticCascadeRates quadraticCascadePhi
        (fun t ↦ A * Real.sin (ω * t)) 0) = 0 := by
    have h1_c : Continuous (fun t ↦ (A / (1 + ω ^ 2)) * Real.sin (ω * t)) :=
      continuous_const.mul hs_c
    have h2_c : Continuous (fun t ↦ (A * ω / (1 + ω ^ 2)) * Real.cos (ω * t)) :=
      continuous_const.mul hc_c
    rw [hg₁_eq, periodicAverage_sub (h1_c.intervalIntegrable 0 T) (h2_c.intervalIntegrable 0 T),
      periodicAverage_const_mul, periodicAverage_const_mul,
      periodicAverage_sin_two_pi_div hω.ne', periodicAverage_cos_two_pi_div hω.ne']
    ring
  have hu_cont : Continuous (fun t ↦ A * Real.sin (ω * t)) := continuous_const.mul hs_c
  have hu_per : Function.Periodic (fun t ↦ A * Real.sin (ω * t)) T :=
    fun t ↦ congrArg (A * ·) (periodic_sin_two_pi_div hω.ne' t)
  have hvar := (quadraticCascade_goe_eq_variance hT hu_cont hu_per).2
  refine ⟨hu_avg, hg₁_avg, ?_⟩
  rw [hvar, hg₁_avg, sq, mul_zero, sub_zero]
  set c₁ : ℝ := A / (1 + ω ^ 2)
  set c₂ : ℝ := A * ω / (1 + ω ^ 2)
  have hsq_fun : (fun t ↦ (cascadePeriodicOrbit T quadraticCascadeRates quadraticCascadePhi
      (fun s ↦ A * Real.sin (ω * s)) 0 t) ^ 2) =
      fun t ↦ (c₁ ^ 2 * Real.sin (ω * t) ^ 2 -
        2 * c₁ * c₂ * (Real.sin (ω * t) * Real.cos (ω * t))) +
        c₂ ^ 2 * Real.cos (ω * t) ^ 2 := by
    ext t; rw [congrFun hg₁_eq t]; ring
  have hs2_c : Continuous (fun t ↦ c₁ ^ 2 * Real.sin (ω * t) ^ 2) :=
    continuous_const.mul (hs_c.pow 2)
  have hsc_c : Continuous (fun t ↦ 2 * c₁ * c₂ * (Real.sin (ω * t) * Real.cos (ω * t))) :=
    continuous_const.mul (hs_c.mul hc_c)
  have hc2_c : Continuous (fun t ↦ c₂ ^ 2 * Real.cos (ω * t) ^ 2) :=
    continuous_const.mul (hc_c.pow 2)
  have hsub_c : Continuous (fun t ↦ c₁ ^ 2 * Real.sin (ω * t) ^ 2 -
      2 * c₁ * c₂ * (Real.sin (ω * t) * Real.cos (ω * t))) := hs2_c.sub hsc_c
  rw [hsq_fun,
    periodicAverage_add (hsub_c.intervalIntegrable 0 T) (hc2_c.intervalIntegrable 0 T),
    periodicAverage_sub (hs2_c.intervalIntegrable 0 T) (hsc_c.intervalIntegrable 0 T),
    periodicAverage_const_mul, periodicAverage_const_mul, periodicAverage_const_mul,
    periodicAverage_sin_sq_two_pi_div hω.ne', periodicAverage_cos_sq_two_pi_div hω.ne',
    periodicAverage_sin_mul_cos_two_pi_div hω.ne']
  dsimp [c₁, c₂]
  field_simp [h1ω_pos.ne']
  ring

/-- Strict positivity `GOE(u₁) > 0` for `A > 0` and `ω > 0` in Examples 1 and 3. -/
theorem quadraticCascade_goe_sin_pos {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    0 < cascadeGOE (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) := by
  rw [(quadraticCascade_goe_sin A hω).2.2]
  positivity

/-- High-frequency attenuation (`ω → ∞`) in Example 1: `GOE(u₁) → 0` as `ω → ∞`. -/
theorem quadraticCascade_goe_sin_tendsto_zero_atTop (A : ℝ) :
    Tendsto (fun ω ↦ cascadeGOE (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun t ↦ A * Real.sin (ω * t))) atTop (𝓝 0) := by
  have hev : (fun ω ↦ cascadeGOE (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun t ↦ A * Real.sin (ω * t))) =ᶠ[atTop] fun ω ↦ A ^ 2 / (2 * (1 + ω ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    exact (quadraticCascade_goe_sin A hω).2.2
  have hden : Tendsto (fun ω : ℝ ↦ 2 * (1 + ω ^ 2)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos
      (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  exact (tendsto_const_nhds.div_atTop hden).congr' hev.symm

/-- Small-amplitude scaling (`a ≪ 1` implies `GOE(u₁) ≪ a`) in Example 1: for fixed `ω > 0`,
`GOE(u₁) / A → 0` as `A → 0⁺`. -/
theorem quadraticCascade_goe_div_amp_tendsto_zero {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun A ↦ cascadeGOE (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) / A) (𝓝[>] 0) (𝓝 0) := by
  have h1ω_pos : 0 < 2 * (1 + ω ^ 2) := by positivity
  have hev : (fun A ↦ cascadeGOE (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) / A) =ᶠ[𝓝[>] 0]
      fun A : ℝ ↦ A / (2 * (1 + ω ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
    rw [(quadraticCascade_goe_sin A hω).2.2]
    field_simp [hA.ne', h1ω_pos.ne']
  have hlim : Tendsto (fun A : ℝ ↦ A / (2 * (1 + ω ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun A : ℝ ↦ A / (2 * (1 + ω ^ 2))) (𝓝[>] (0 : ℝ))
        (𝓝 ((0 : ℝ) / (2 * (1 + ω ^ 2)))) :=
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).div_const
        (2 * (1 + ω ^ 2))
    rwa [zero_div] at h0
  exact hlim.congr' hev.symm

/-- Large-amplitude scaling (`a ≫ 1` implies `GOE(u₁) ≫ a`) in Example 1: for fixed `ω > 0`,
`GOE(u₁) / A → ∞` as `A → ∞`. -/
theorem quadraticCascade_goe_div_amp_tendsto_atTop {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun A ↦ cascadeGOE (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) / A) atTop atTop := by
  have hc_pos : 0 < (2 * (1 + ω ^ 2))⁻¹ := by positivity
  have hev : (fun A ↦ cascadeGOE (2 * Real.pi / ω) quadraticCascadeRates quadraticCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) / A) =ᶠ[atTop]
      fun A : ℝ ↦ (2 * (1 + ω ^ 2))⁻¹ * A := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    rw [(quadraticCascade_goe_sin A hω).2.2]
    field_simp [hA.ne']
  exact (Filter.Tendsto.const_mul_atTop hc_pos tendsto_id).congr' hev.symm

/-! ### 2. Example 6: Convex stage nonlinearities with negative GOE -/

/-- Decay rates `a = ![1, 1]` of the two-stage sign-reversing cascade in Example 6. -/
def signReversalCascadeRates : Fin 2 → ℝ := ![1, 1]

/-- Stage nonlinearities `φ₁(s) = s ^ 2`, `φ₂(s) = -s` of the two-stage cascade in Example 6. -/
def signReversalCascadePhi : Fin 2 → ℝ → ℝ := ![fun s ↦ s ^ 2, fun s ↦ -s]

@[simp]
theorem signReversalCascadeRates_zero : signReversalCascadeRates 0 = 1 := rfl

@[simp]
theorem signReversalCascadeRates_one : signReversalCascadeRates 1 = 1 := rfl

@[simp]
theorem signReversalCascadePhi_zero (s : ℝ) : signReversalCascadePhi 0 s = s ^ 2 := rfl

@[simp]
theorem signReversalCascadePhi_one (s : ℝ) : signReversalCascadePhi 1 s = -s := rfl

private lemma signReversalCascadeRates_pos : ∀ i : Fin 2, 0 < signReversalCascadeRates i := by
  intro i; fin_cases i <;> simp

private lemma continuous_signReversalCascadePhi :
    ∀ i : Fin 2, Continuous (signReversalCascadePhi i) := by
  intro i
  fin_cases i
  · exact continuous_pow 2
  · exact continuous_neg

private lemma strictConvexOn_sq_univ : StrictConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  linarith

/-- Both stage maps `φ₁(s) = s ^ 2` and `φ₂(s) = -s` in Example 6 are convex on `ℝ`. -/
theorem signReversalCascade_convex :
    ∀ i : Fin 2, ConvexOn ℝ univ (signReversalCascadePhi i) := by
  intro i
  fin_cases i
  · exact strictConvexOn_sq_univ.convexOn
  · change ConvexOn ℝ univ (fun s : ℝ ↦ -s)
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith

/-- Stage-2 Jensen gap `J₂(u) = 0` in Example 6 for every continuous `T`-periodic control `u`. -/
theorem signReversalCascade_jensenGap_one {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u T) :
    cascadeJensenGap T signReversalCascadeRates signReversalCascadePhi u 1 = 0 := by
  have hcont := continuous_cascadePeriodicOrbitExt hT signReversalCascadeRates_pos
    continuous_signReversalCascadePhi hu_cont hu_per (1 : Fin 2).castSucc
  exact cascadeJensenGap_eq_zero_of_affine hT signReversalCascadeRates signReversalCascadePhi u 1
    (α := -1) (β := 0) (fun x ↦ by simp) hcont.continuousOn

/-- Downstream secant gain `L₂(u) = -1` in Example 6 for every control `u`. -/
@[simp]
theorem signReversalCascade_secantGain_one (T : ℝ) (u : ℝ → ℝ) :
    cascadeSecantGain T signReversalCascadeRates signReversalCascadePhi u 1 = -1 := by
  rw [cascadeSecantGain_def]
  set a₀ := cascadeEquilibriumExt signReversalCascadeRates signReversalCascadePhi
    (periodicAverage T u) (1 : Fin 2).castSucc
  set b₀ := periodicAverage T
    (cascadePeriodicOrbitExt T signReversalCascadeRates signReversalCascadePhi u
      (1 : Fin 2).castSucc)
  change dslope (fun s : ℝ ↦ -s) a₀ b₀ = -1
  rcases eq_or_ne b₀ a₀ with h | hne
  · rw [h, dslope_same]
    exact (hasDerivAt_neg a₀).deriv
  · rw [dslope_of_ne _ hne, slope_def_field]
    have hsub : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hsub]
    ring

/-- Exact sign-reversal identity `GOE(u) = -J₁(u)` in Example 6 for every continuous `T`-periodic
control `u` (`0 < T`). -/
theorem signReversalCascade_goe {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u T) :
    cascadeGOE T signReversalCascadeRates signReversalCascadePhi u =
      -cascadeJensenGap T signReversalCascadeRates signReversalCascadePhi u 0 := by
  rw [cascadeGOE_eq_sum_weight_mul_jensenGap hT signReversalCascadeRates_pos
      continuous_signReversalCascadePhi hu_cont hu_per,
    Fin.sum_univ_two, signReversalCascade_jensenGap_one hT hu_cont hu_per, mul_zero, add_zero,
    cascadeWeight_def, signReversalCascadeRates_zero, inv_one, one_mul]
  have hIoi : Finset.Ioi (0 : Fin 2) = {1} := by
    ext j; fin_cases j <;> simp
  rw [hIoi, Finset.prod_singleton, signReversalCascadeRates_one, inv_one, one_mul,
    signReversalCascade_secantGain_one, neg_one_mul]

/-- Upstream Jensen gap `J₁(v) = A² / 2` in Example 6 for `v(t) = A * sin (ω * t)` (`ω > 0`). -/
theorem signReversalCascade_jensenGap_zero_sin (A : ℝ) {ω : ℝ} (hω : 0 < ω) :
    cascadeJensenGap (2 * Real.pi / ω) signReversalCascadeRates signReversalCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) 0 = A ^ 2 / 2 := by
  rw [cascadeJensenGap_def]
  have hcast : (0 : Fin 2).castSucc = 0 := rfl
  rw [hcast, cascadePeriodicOrbitExt_zero]
  have hsq : (fun t ↦ signReversalCascadePhi 0 (A * Real.sin (ω * t))) =
      fun t ↦ A ^ 2 * Real.sin (ω * t) ^ 2 := funext fun t ↦ by simp [mul_pow]
  rw [hsq, periodicAverage_const_mul, periodicAverage_sin_sq_two_pi_div hω.ne',
    periodicAverage_const_mul, periodicAverage_sin_two_pi_div hω.ne', mul_zero,
    signReversalCascadePhi_zero]
  ring

/-- Strictly negative GOE (`GOE(v) = -A² / 2 < 0` for `A, ω > 0`) despite convex stage maps in
Example 6. -/
theorem signReversalCascade_goe_sin {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    cascadeGOE (2 * Real.pi / ω) signReversalCascadeRates signReversalCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) = -(A ^ 2 / 2) ∧
    cascadeGOE (2 * Real.pi / ω) signReversalCascadeRates signReversalCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) < 0 := by
  have hT : 0 < 2 * Real.pi / ω := div_pos Real.two_pi_pos hω
  have hu_cont : Continuous (fun t ↦ A * Real.sin (ω * t)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hu_per : Function.Periodic (fun t ↦ A * Real.sin (ω * t)) (2 * Real.pi / ω) :=
    fun t ↦ congrArg (A * ·) (periodic_sin_two_pi_div hω.ne' t)
  have hgoe : cascadeGOE (2 * Real.pi / ω) signReversalCascadeRates signReversalCascadePhi
      (fun t ↦ A * Real.sin (ω * t)) = -(A ^ 2 / 2) := by
    rw [signReversalCascade_goe hT hu_cont hu_per, signReversalCascade_jensenGap_zero_sin A hω]
  exact ⟨hgoe, hgoe ▸ neg_lt_zero.mpr (by positivity)⟩

/-! ### 3. Joint intended-domain non-vacuity of the main Section II theorems -/

/-- Joint intended-domain non-vacuity check on the genuinely nonlinear 2-stage smooth cascade
`a = ![1, 1]`, `φ₀(s) = s ^ 2`, `φ₁(s) = exp s` under `v(t) = sin t` (`T = 2 * π`), simultaneously
exercising the exact Jensen and Bregman decompositions, strict GOE positivity with nonempty
downstream propagation `Ioi (0 : Fin 2) = {1}`, and the second-order small-amplitude expansion. -/
theorem expQuadraticCascade_joint_nonvacuity :
    let a : Fin 2 → ℝ := ![1, 1]
    let φ : Fin 2 → ℝ → ℝ := ![fun s ↦ s ^ 2, Real.exp]
    let T : ℝ := 2 * Real.pi
    (∀ i, ContDiff ℝ 3 (φ i)) ∧
    (∀ i, ConvexOn ℝ univ (φ i)) ∧
    (∀ j : Fin 2, (0 : ℕ) < j → Monotone (φ j)) ∧
    0 < cascadeJensenGap T a φ Real.sin 0 ∧
    (∀ j ∈ Finset.Ioi (0 : Fin 2), 0 < cascadeSecantGain T a φ Real.sin j) ∧
    0 < cascadeGOE T a φ Real.sin ∧
    cascadeGOE T a φ Real.sin = ∑ k : Fin 2, cascadeWeight T a φ Real.sin k *
      cascadeBregmanTerm T a φ Real.sin k ∧
    ((fun ε ↦ cascadeGOE T a φ (cascadePerturbedInput 0 Real.sin ε) -
      (ε ^ 2 / 2) * ∑ k : Fin 2,
        cascadeDiffGain a φ 0 k * deriv (deriv (φ k)) (cascadeEquilibriumExt a φ 0 k.castSucc) *
          cascadeFluctuationEnergy T a φ 0 Real.sin k.castSucc) =O[𝓝 0] fun ε ↦ ε ^ 3) := by
  intro a φ T
  have hT : 0 < T := Real.two_pi_pos
  have ha : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> simp [a]
  have hφ_cd : ∀ i : Fin 2, ContDiff ℝ 3 (φ i) := fun i ↦ by
    fin_cases i
    · exact contDiff_id.pow 2
    · exact Real.contDiff_exp
  have hφ_cont : ∀ i : Fin 2, Continuous (φ i) := fun i ↦ (hφ_cd i).continuous
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (φ i) := fun i ↦ by
    fin_cases i
    · exact strictConvexOn_sq_univ.convexOn
    · exact convexOn_exp
  have hmono : ∀ j : Fin 2, (0 : ℕ) < j → Monotone (φ j) := by
    intro j hj
    fin_cases j
    · simp at hj
    · exact Real.exp_monotone
  have hsin_per : Function.Periodic Real.sin T := Real.sin_periodic
  have hJ0 : 0 < cascadeJensenGap T a φ Real.sin 0 := by
    refine cascadeJensenGap_pos_of_strictConvexOn hT a hsin_per
      (I := univ) strictConvexOn_sq_univ
      Real.continuous_sin ((continuous_pow 2).comp Real.continuous_sin) (fun _ ↦ mem_univ _) ?_
    refine ⟨0, Real.pi / 2, ?_⟩
    simp [cascadePeriodicOrbitExt_zero]
  have hL1 : ∀ j ∈ Finset.Ioi (0 : Fin 2), 0 < cascadeSecantGain T a φ Real.sin j := by
    intro j hj
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    have hφ1 : φ 1 = Real.exp := rfl
    rw [cascadeSecantGain_def, hφ1]
    exact dslope_pos_of_strictMonoOn (Real.exp_strictMono.strictMonoOn univ)
      (mem_univ _) (mem_univ _) fun _ ↦ by rw [Real.deriv_exp]; exact Real.exp_pos _
  have hgoe_pos : 0 < cascadeGOE T a φ Real.sin :=
    cascadeGOE_pos_of_convex hT ha hφ_cont hconv hmono Real.continuous_sin hsin_per hJ0 hL1
  have hbreg := cascadeGOE_eq_sum_weight_mul_bregmanTerm hT ha
    (fun i ↦ (hφ_cd i).of_le (by norm_num)) Real.continuous_sin hsin_per
  have hsin_avg : periodicAverage T Real.sin = 0 := by
    have h := periodicAverage_sin_two_pi_div (ω := 1) one_ne_zero
    simpa [T] using h
  have hbigO := cascadeGOE_secondOrder_isBigO (a₀ := 0) hT ha hφ_cd
    Real.continuous_sin hsin_per hsin_avg
  exact ⟨hφ_cd, hconv, hmono, hJ0, hL1, hgoe_pos, hbreg, hbigO⟩

end Papers.arxiv_2608_15214
