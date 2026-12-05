module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Gargyants, Anna Konovalova, Olga
   Rozanova, "Internal free boundary problem for cold plasma equations", arXiv:2602.03463 (v1),
   https://arxiv.org/abs/2602.03463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConservationLaw.DeltaLimit
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# One-Dimensional Cold Plasma Systems, Riemann Data, and Lagrangian Characteristics

This module formalizes Sections 1 and 2 of Lidia Gargyants, Anna Konovalova, and Olga Rozanova,
*Internal free boundary problem for cold plasma equations* (`arXiv:2602.03463v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2602_03463.IsClassicalColdPlasmaSol`: classical smooth solutions `(ρ, V, E)` on
  a spacetime domain `U ⊆ ℝ × ℝ` to the one-dimensional pressureless cold plasma system
  `ρ_t + (ρ V)_x = 0`, `V_t + V V_x = -E`, `E_t = ρ V`.
* `Papers.arxiv_2602_03463.IsReducedColdPlasmaSol`: classical solutions `(V, E)` on `U` to the
  reduced system `E_t + V E_x = N(x) V`, `V_t + V V_x = -E` obtained by eliminating the electron
  density `ρ = N(x) - E_x`.
* `Papers.arxiv_2602_03463.isClassicalColdPlasmaSol_timeDeriv_add_spaceDeriv`,
  `Papers.arxiv_2602_03463.isReducedColdPlasmaSol_of_isClassicalColdPlasmaSol`,
  `Papers.arxiv_2602_03463.isClassicalColdPlasmaSol_of_isReducedColdPlasmaSol`: equivalence
  between the full and reduced systems via equality of mixed second partial derivatives, and
  conservation of `ρ + E_x` in time.
* `Papers.arxiv_2602_03463.isClassicalColdPlasmaSol_conservative_energy`: local conservation of
  total energy `(ρ V^2 / 2 + E^2 / 2)_t + (ρ V^3 / 2)_x = 0` for classical solutions.
* `Papers.arxiv_2602_03463.jump`, `Papers.arxiv_2602_03463.riemannStep`,
  `Papers.arxiv_2602_03463.IsGeometricEntropyAdmissible`: jump operator `[f] = fᵣ - fₗ`, piecewise
  constant Riemann initial profile built on `ConservationLaw.heavisideStep`, and the geometric
  entropy admissibility condition `min Vₗ Vᵣ ≤ dΦ ≤ max Vₗ Vᵣ`.
* `Papers.arxiv_2602_03463.IsCharacteristicCurve`, `Papers.arxiv_2602_03463.charVelocity`,
  `Papers.arxiv_2602_03463.charField`, `Papers.arxiv_2602_03463.charPosition`,
  `Papers.arxiv_2602_03463.charJacobian`: Lagrangian characteristic ODE system `dV/dt = -E`,
  `dE/dt = n V`, `dx/dt = V` for constant positive background density `n`, explicit harmonic
  formulas, uniqueness, invariants, non-breaking Jacobian criterion `(V₀')^2 + 2 E₀' - c < 0`,
  half-period intersection criterion, and small-time crossing/divergence estimates.

## Source correspondence

* `Riemann_Lida31_12.tex` (`arXiv:2602.03463v1`):
  * Section 1, `\eqref{Cold}`, `\eqref{n}`, `\eqref{EV}`, `\eqref{K1}`, and smooth oscillation
    criterion on line 154: `IsClassicalColdPlasmaSol`, `IsReducedColdPlasmaSol`,
    `isClassicalColdPlasmaSol_timeDeriv_add_spaceDeriv`,
    `isReducedColdPlasmaSol_of_isClassicalColdPlasmaSol`,
    `isClassicalColdPlasmaSol_of_isReducedColdPlasmaSol`,
    `charJacobian`, `hasDerivAt_charPosition_init`, `forall_charJacobian_pos_iff`.
  * Section 1, `\eqref{Data}`, `\eqref{accept}`: `jump`, `riemannStep`,
    `IsGeometricEntropyAdmissible`.
  * Section 2, `\eqref{Kchar}`, `\eqref{KV}`, `\eqref{KE}`, `\eqref{Kx}`, and the half-period
    intersection criterion on line 254: `IsCharacteristicCurve`, `charVelocity`, `charField`,
    `charPosition`, `isCharacteristicCurve_char`, `isCharacteristicCurve_unique`,
    `char_energy_invariant`, `charField_sub_mul_charPosition`,
    `charPosition_eq_iff_of_sin_eq_zero`, `exists_pos_forall_lt_charPosition_gt`,
    `exists_pos_forall_lt_charPosition_lt`.
  * Section 3, `\eqref{K4}`: `isClassicalColdPlasmaSol_conservative_energy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_03463

open Filter Set Topology

/-! ### 1. One-Dimensional Cold Plasma Systems -/

section ColdPlasmaSystems

/-- A classical solution `(ρ, V, E)` on a spacetime subset `U ⊆ ℝ × ℝ` to the one-dimensional
dimensionless pressureless cold plasma equations `ρ_t + (ρ V)_x = 0`, `V_t + V V_x = -E`, and
`E_t = ρ V`. -/
def IsClassicalColdPlasmaSol (ρ V E : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ t x, (t, x) ∈ U →
    DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ t y * V t y) x ∧
    DifferentiableAt ℝ (fun s ↦ V s x) t ∧
    DifferentiableAt ℝ (fun y ↦ V t y) x ∧
    DifferentiableAt ℝ (fun s ↦ E s x) t ∧
    DifferentiableAt ℝ (fun y ↦ E t y) x ∧
    deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * V t y) x = 0 ∧
    deriv (fun s ↦ V s x) t + V t x * deriv (fun y ↦ V t y) x = -E t x ∧
    deriv (fun s ↦ E s x) t = ρ t x * V t x

theorem isClassicalColdPlasmaSol_def (ρ V E : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsClassicalColdPlasmaSol ρ V E U ↔
      ∀ t x, (t, x) ∈ U →
        DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ t y * V t y) x ∧
        DifferentiableAt ℝ (fun s ↦ V s x) t ∧
        DifferentiableAt ℝ (fun y ↦ V t y) x ∧
        DifferentiableAt ℝ (fun s ↦ E s x) t ∧
        DifferentiableAt ℝ (fun y ↦ E t y) x ∧
        deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * V t y) x = 0 ∧
        deriv (fun s ↦ V s x) t + V t x * deriv (fun y ↦ V t y) x = -E t x ∧
        deriv (fun s ↦ E s x) t = ρ t x * V t x := Iff.rfl

/-- A classical solution `(V, E)` on `U ⊆ ℝ × ℝ` to the reduced one-dimensional cold plasma
system `E_t + V E_x = N(x) V`, `V_t + V V_x = -E` with stationary ion background density `N`. -/
def IsReducedColdPlasmaSol (N : ℝ → ℝ) (V E : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ t x, (t, x) ∈ U →
    DifferentiableAt ℝ (fun s ↦ E s x) t ∧
    DifferentiableAt ℝ (fun y ↦ E t y) x ∧
    DifferentiableAt ℝ (fun s ↦ V s x) t ∧
    DifferentiableAt ℝ (fun y ↦ V t y) x ∧
    deriv (fun s ↦ E s x) t + V t x * deriv (fun y ↦ E t y) x = N x * V t x ∧
    deriv (fun s ↦ V s x) t + V t x * deriv (fun y ↦ V t y) x = -E t x

theorem isReducedColdPlasmaSol_def (N : ℝ → ℝ) (V E : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsReducedColdPlasmaSol N V E U ↔
      ∀ t x, (t, x) ∈ U →
        DifferentiableAt ℝ (fun s ↦ E s x) t ∧
        DifferentiableAt ℝ (fun y ↦ E t y) x ∧
        DifferentiableAt ℝ (fun s ↦ V s x) t ∧
        DifferentiableAt ℝ (fun y ↦ V t y) x ∧
        deriv (fun s ↦ E s x) t + V t x * deriv (fun y ↦ E t y) x = N x * V t x ∧
        deriv (fun s ↦ V s x) t + V t x * deriv (fun y ↦ V t y) x = -E t x := Iff.rfl

private theorem spaceDeriv_eq_fderiv_of_contDiffAt {E : ℝ → ℝ → ℝ} {s x : ℝ}
    (hE : ContDiffAt ℝ 2 (Function.uncurry E) (s, x)) :
    deriv (fun y ↦ E s y) x = fderiv ℝ (Function.uncurry E) (s, x) (0, 1) := by
  have hf : DifferentiableAt ℝ (Function.uncurry E) (s, x) := hE.differentiableAt two_ne_zero
  have hg : HasDerivAt (fun y : ℝ ↦ (s, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x s).prodMk (hasDerivAt_id x)
  exact (hf.hasFDerivAt.comp_hasDerivAt x hg).deriv

private theorem timeDeriv_eq_fderiv_of_contDiffAt {E : ℝ → ℝ → ℝ} {t y : ℝ}
    (hE : ContDiffAt ℝ 2 (Function.uncurry E) (t, y)) :
    deriv (fun s ↦ E s y) t = fderiv ℝ (Function.uncurry E) (t, y) (1, 0) := by
  have hf : DifferentiableAt ℝ (Function.uncurry E) (t, y) := hE.differentiableAt two_ne_zero
  have hg : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact (hf.hasFDerivAt.comp_hasDerivAt t hg).deriv

private theorem hasDerivAt_spaceDeriv_time {E : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hE : ContDiffOn ℝ 2 (Function.uncurry E) U) {t x : ℝ} (htx : (t, x) ∈ U) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ E s y) x)
      (fderiv ℝ (fderiv ℝ (Function.uncurry E)) (t, x) (1, 0) (0, 1)) t := by
  have hEtx : ContDiffAt ℝ 2 (Function.uncurry E) (t, x) := hE.contDiffAt (hU.mem_nhds htx)
  have hDf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry E)) (t, x) :=
    (hEtx.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hg : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  have hcomp : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry E) (s, x) (0, 1))
      (ev (fderiv ℝ (fderiv ℝ (Function.uncurry E)) (t, x) (1, 0))) t :=
    ev.hasFDerivAt.comp_hasDerivAt t (hDf.hasFDerivAt.comp_hasDerivAt t hg)
  have hev : (fun s ↦ deriv (fun y ↦ E s y) x) =ᶠ[𝓝 t]
      (fun s ↦ fderiv ℝ (Function.uncurry E) (s, x) (0, 1)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, x)) t :=
      continuous_id.continuousAt.prodMk continuousAt_const
    filter_upwards [hcont.eventually_mem (hU.mem_nhds htx)] with s hsx
    exact spaceDeriv_eq_fderiv_of_contDiffAt (hE.contDiffAt (hU.mem_nhds hsx))
  exact hcomp.congr_of_eventuallyEq hev

private theorem hasDerivAt_spaceDeriv_space {E : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hE : ContDiffOn ℝ 2 (Function.uncurry E) U) {t x : ℝ} (htx : (t, x) ∈ U) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ E t z) y)
      (fderiv ℝ (fderiv ℝ (Function.uncurry E)) (t, x) (0, 1) (0, 1)) x := by
  have hEtx : ContDiffAt ℝ 2 (Function.uncurry E) (t, x) := hE.contDiffAt (hU.mem_nhds htx)
  have hDf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry E)) (t, x) :=
    (hEtx.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hg : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  have hcomp : HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry E) (t, y) (0, 1))
      (ev (fderiv ℝ (fderiv ℝ (Function.uncurry E)) (t, x) (0, 1))) x :=
    ev.hasFDerivAt.comp_hasDerivAt x (hDf.hasFDerivAt.comp_hasDerivAt x hg)
  have hev : (fun y ↦ deriv (fun z ↦ E t z) y) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (Function.uncurry E) (t, y) (0, 1)) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (t, y)) x :=
      continuousAt_const.prodMk continuous_id.continuousAt
    filter_upwards [hcont.eventually_mem (hU.mem_nhds htx)] with y hty
    exact spaceDeriv_eq_fderiv_of_contDiffAt (hE.contDiffAt (hU.mem_nhds hty))
  exact hcomp.congr_of_eventuallyEq hev

private theorem hasDerivAt_timeDeriv_space {E : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hE : ContDiffOn ℝ 2 (Function.uncurry E) U) {t x : ℝ} (htx : (t, x) ∈ U) :
    HasDerivAt (fun y ↦ deriv (fun s ↦ E s y) t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry E)) (t, x) (0, 1) (1, 0)) x := by
  have hEtx : ContDiffAt ℝ 2 (Function.uncurry E) (t, x) := hE.contDiffAt (hU.mem_nhds htx)
  have hDf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry E)) (t, x) :=
    (hEtx.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hg : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hcomp : HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry E) (t, y) (1, 0))
      (ev (fderiv ℝ (fderiv ℝ (Function.uncurry E)) (t, x) (0, 1))) x :=
    ev.hasFDerivAt.comp_hasDerivAt x (hDf.hasFDerivAt.comp_hasDerivAt x hg)
  have hev : (fun y ↦ deriv (fun s ↦ E s y) t) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (Function.uncurry E) (t, y) (1, 0)) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (t, y)) x :=
      continuousAt_const.prodMk continuous_id.continuousAt
    filter_upwards [hcont.eventually_mem (hU.mem_nhds htx)] with y hty
    exact timeDeriv_eq_fderiv_of_contDiffAt (hE.contDiffAt (hU.mem_nhds hty))
  exact hcomp.congr_of_eventuallyEq hev

private theorem mixed_deriv_eq_of_contDiffOn {E : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hE : ContDiffOn ℝ 2 (Function.uncurry E) U) {t x : ℝ} (htx : (t, x) ∈ U) :
    deriv (fun s ↦ deriv (fun y ↦ E s y) x) t = deriv (fun y ↦ deriv (fun s ↦ E s y) t) x := by
  have h1 := (hasDerivAt_spaceDeriv_time hU hE htx).deriv
  have h2 := (hasDerivAt_timeDeriv_space hU hE htx).deriv
  have hEtx : ContDiffAt ℝ 2 (Function.uncurry E) (t, x) := hE.contDiffAt (hU.mem_nhds htx)
  have hDf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry E)) (t, x) :=
    (hEtx.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hev : ∀ᶠ p in 𝓝 (t, x),
      HasFDerivAt (Function.uncurry E) (fderiv ℝ (Function.uncurry E) p) p := by
    filter_upwards [hU.mem_nhds htx] with p hp
    exact ((hE.contDiffAt (hU.mem_nhds hp)).differentiableAt two_ne_zero).hasFDerivAt
  have hsymm := second_derivative_symmetric_of_eventually hev hDf.hasFDerivAt (1, 0) (0, 1)
  rw [h1, h2, hsymm]

/-- For a `C^2` electric field `E` solving the classical cold plasma system on an open spacetime
domain `U`, the quantity `ρ + E_x` has zero time derivative everywhere on `U`. -/
theorem isClassicalColdPlasmaSol_timeDeriv_add_spaceDeriv {ρ V E : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hE : ContDiffOn ℝ 2 (Function.uncurry E) U)
    (hsol : IsClassicalColdPlasmaSol ρ V E U) {t x : ℝ} (htx : (t, x) ∈ U) :
    deriv (fun s ↦ ρ s x + deriv (fun y ↦ E s y) x) t = 0 := by
  obtain ⟨hρt, _, _, _, _, _, hmass, _, _⟩ := hsol t x htx
  have hEx_t : DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ E s y) x) t :=
    (hasDerivAt_spaceDeriv_time hU hE htx).differentiableAt
  have hev : (fun y ↦ deriv (fun s ↦ E s y) t) =ᶠ[𝓝 x] (fun y ↦ ρ t y * V t y) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (t, y)) x :=
      continuousAt_const.prodMk continuous_id.continuousAt
    filter_upwards [hcont.eventually_mem (hU.mem_nhds htx)] with y hty
    exact (hsol t y hty).2.2.2.2.2.2.2.2
  have hadd : deriv (fun s ↦ ρ s x + deriv (fun y ↦ E s y) x) t =
      deriv (fun s ↦ ρ s x) t + deriv (fun s ↦ deriv (fun y ↦ E s y) x) t :=
    (hρt.hasDerivAt.add hEx_t.hasDerivAt).deriv
  rw [hadd, mixed_deriv_eq_of_contDiffOn hU hE htx, hev.deriv_eq]
  exact hmass

/-- Eliminating `ρ = N(x) - E_x` from a classical cold plasma solution yields a solution of the
reduced `(V, E)` system. -/
theorem isReducedColdPlasmaSol_of_isClassicalColdPlasmaSol {N : ℝ → ℝ} {ρ V E : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hsol : IsClassicalColdPlasmaSol ρ V E U)
    (hρ : ∀ t x, (t, x) ∈ U → ρ t x = N x - deriv (fun y ↦ E t y) x) :
    IsReducedColdPlasmaSol N V E U := by
  intro t x htx
  obtain ⟨_, _, hVt, hVx, hEt, hEx, _, hmom, hfield⟩ := hsol t x htx
  refine ⟨hEt, hEx, hVt, hVx, ?_, hmom⟩
  rw [hfield, hρ t x htx]
  ring

/-- Conversely, given a solution `(V, E)` with `C^2` electric field `E` to the reduced cold plasma
system on an open domain `U` and differentiable background density `N`, defining
`ρ(t, x) := N(x) - E_x(t, x)` recovers a classical solution `(ρ, V, E)` to the full cold plasma
system. -/
theorem isClassicalColdPlasmaSol_of_isReducedColdPlasmaSol {N : ℝ → ℝ} {V E : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hE : ContDiffOn ℝ 2 (Function.uncurry E) U) (hN : Differentiable ℝ N)
    (hred : IsReducedColdPlasmaSol N V E U) :
    IsClassicalColdPlasmaSol (fun t x ↦ N x - deriv (fun y ↦ E t y) x) V E U := by
  intro t x htx
  obtain ⟨hEt, hEx, hVt, hVx, hredE, hmom⟩ := hred t x htx
  have hEx_t : DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ E s y) x) t :=
    (hasDerivAt_spaceDeriv_time hU hE htx).differentiableAt
  have hEx_x : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ E t z) y) x :=
    (hasDerivAt_spaceDeriv_space hU hE htx).differentiableAt
  have hρt : DifferentiableAt ℝ (fun s ↦ N x - deriv (fun y ↦ E s y) x) t :=
    (differentiableAt_const (N x)).sub hEx_t
  have hρx : DifferentiableAt ℝ (fun y ↦ N y - deriv (fun z ↦ E t z) y) x :=
    (hN x).sub hEx_x
  refine ⟨hρt, hρx.mul hVx, hVt, hVx, hEt, hEx, ?_, hmom, ?_⟩
  · have hρt_val : deriv (fun s ↦ N x - deriv (fun y ↦ E s y) x) t =
        -deriv (fun s ↦ deriv (fun y ↦ E s y) x) t := by
      simp
    have hev : (fun y ↦ deriv (fun s ↦ E s y) t) =ᶠ[𝓝 x]
        (fun y ↦ (N y - deriv (fun z ↦ E t z) y) * V t y) := by
      have hcont : ContinuousAt (fun y : ℝ ↦ (t, y)) x :=
        continuousAt_const.prodMk continuous_id.continuousAt
      filter_upwards [hcont.eventually_mem (hU.mem_nhds htx)] with y hty
      have hy := (hred t y hty).2.2.2.2.1
      linear_combination hy
    rw [hρt_val, mixed_deriv_eq_of_contDiffOn hU hE htx, hev.deriv_eq]
    ring
  · linear_combination hredE

/-- Every classical solution `(ρ, V, E)` of the one-dimensional cold plasma system satisfies the
conservative energy balance `(ρ V^2 / 2 + E^2 / 2)_t + (ρ V^3 / 2)_x = 0`. -/
theorem isClassicalColdPlasmaSol_conservative_energy {ρ V E : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hsol : IsClassicalColdPlasmaSol ρ V E U) {t x : ℝ} (htx : (t, x) ∈ U) :
    deriv (fun s ↦ ρ s x * V s x ^ 2 / 2 + E s x ^ 2 / 2) t +
      deriv (fun y ↦ ρ t y * V t y ^ 3 / 2) x = 0 := by
  obtain ⟨hρt, hρVx, hVt, hVx, hEt, _, hmass, hmom, hfield⟩ := hsol t x htx
  have hVt2 : HasDerivAt (fun s ↦ V s x ^ 2 / 2) (V t x * deriv (fun s ↦ V s x) t) t := by
    have h := (hVt.hasDerivAt.pow 2).div_const 2
    convert h using 1
    ring
  have hEt2 : HasDerivAt (fun s ↦ E s x ^ 2 / 2) (E t x * deriv (fun s ↦ E s x) t) t := by
    have h := (hEt.hasDerivAt.pow 2).div_const 2
    convert h using 1
    ring
  have hρV2 : HasDerivAt (fun s ↦ ρ s x * V s x ^ 2 / 2)
      (deriv (fun s ↦ ρ s x) t * (V t x ^ 2 / 2) +
        ρ t x * (V t x * deriv (fun s ↦ V s x) t)) t := by
    have h := hρt.hasDerivAt.mul hVt2
    convert h using 1
    ext s
    simp only [Pi.mul_apply]
    ring
  have htime : deriv (fun s ↦ ρ s x * V s x ^ 2 / 2 + E s x ^ 2 / 2) t =
      deriv (fun s ↦ ρ s x) t * (V t x ^ 2 / 2) +
        ρ t x * (V t x * deriv (fun s ↦ V s x) t) + E t x * deriv (fun s ↦ E s x) t :=
    (hρV2.add hEt2).deriv
  have hVx2 : HasDerivAt (fun y ↦ V t y ^ 2 / 2) (V t x * deriv (fun y ↦ V t y) x) x := by
    have h := (hVx.hasDerivAt.pow 2).div_const 2
    convert h using 1
    ring
  have hspace_prod : HasDerivAt (fun y ↦ (ρ t y * V t y) * (V t y ^ 2 / 2))
      (deriv (fun y ↦ ρ t y * V t y) x * (V t x ^ 2 / 2) +
        (ρ t x * V t x) * (V t x * deriv (fun y ↦ V t y) x)) x :=
    hρVx.hasDerivAt.mul hVx2
  have hspace : deriv (fun y ↦ ρ t y * V t y ^ 3 / 2) x =
      deriv (fun y ↦ ρ t y * V t y) x * (V t x ^ 2 / 2) +
        (ρ t x * V t x) * (V t x * deriv (fun y ↦ V t y) x) := by
    have hfun : (fun y ↦ ρ t y * V t y ^ 3 / 2) = (fun y ↦ (ρ t y * V t y) * (V t y ^ 2 / 2)) := by
      ext y
      ring
    rw [hfun]
    exact hspace_prod.deriv
  rw [htime, hspace]
  linear_combination (V t x ^ 2 / 2) * hmass + (ρ t x * V t x) * hmom + E t x * hfield

end ColdPlasmaSystems

/-! ### 2. Jump Operator, Riemann Initial Data, and Geometric Entropy Condition -/

section RiemannData

/-- Jump `[f] = fᵣ - fₗ` across a discontinuity from left state `fₗ` to right state `fᵣ`. -/
def jump (fₗ fᵣ : ℝ) : ℝ := fᵣ - fₗ

@[simp, grind =]
theorem jump_def (fₗ fᵣ : ℝ) : jump fₗ fᵣ = fᵣ - fₗ := rfl

theorem jump_self (f : ℝ) : jump f f = 0 := sub_self f

theorem jump_neg (fₗ fᵣ : ℝ) : jump fᵣ fₗ = -jump fₗ fᵣ := (neg_sub fᵣ fₗ).symm

/-- Piecewise constant Riemann initial profile `fₗ + [f] Θ(x)` taking value `fₗ` for `x < 0` and
`fᵣ` for `0 ≤ x`, expressed via `ConservationLaw.heavisideStep`. -/
def riemannStep (fₗ fᵣ x : ℝ) : ℝ :=
  fₗ + jump fₗ fᵣ * ConservationLaw.heavisideStep 0 1 x

theorem riemannStep_def (fₗ fᵣ x : ℝ) :
    riemannStep fₗ fᵣ x = fₗ + jump fₗ fᵣ * ConservationLaw.heavisideStep 0 1 x := rfl

@[simp, grind =]
theorem riemannStep_of_lt {fₗ fᵣ x : ℝ} (hx : x < 0) : riemannStep fₗ fᵣ x = fₗ := by
  simp [riemannStep_def, ConservationLaw.heavisideStep_of_lt hx]

@[simp, grind =]
theorem riemannStep_of_ge {fₗ fᵣ x : ℝ} (hx : 0 ≤ x) : riemannStep fₗ fᵣ x = fᵣ := by
  simp [riemannStep_def, ConservationLaw.heavisideStep_of_ge hx]

/-- Geometric entropy admissibility condition `min{Vₗ, Vᵣ} ≤ Φ'(t) ≤ max{Vₗ, Vᵣ}` for a
singular shock wave separating states with velocities `Vₗ` and `Vᵣ`. -/
def IsGeometricEntropyAdmissible (Vₗ Vᵣ dΦ : ℝ) : Prop :=
  min Vₗ Vᵣ ≤ dΦ ∧ dΦ ≤ max Vₗ Vᵣ

theorem isGeometricEntropyAdmissible_def (Vₗ Vᵣ dΦ : ℝ) :
    IsGeometricEntropyAdmissible Vₗ Vᵣ dΦ ↔ min Vₗ Vᵣ ≤ dΦ ∧ dΦ ≤ max Vₗ Vᵣ := Iff.rfl

@[simp, grind =]
theorem isGeometricEntropyAdmissible_iff (Vₗ Vᵣ dΦ : ℝ) :
    IsGeometricEntropyAdmissible Vₗ Vᵣ dΦ ↔ min Vₗ Vᵣ ≤ dΦ ∧ dΦ ≤ max Vₗ Vᵣ := Iff.rfl

theorem isGeometricEntropyAdmissible_of_gt {Vₗ Vᵣ dΦ : ℝ} (hV : Vᵣ < Vₗ) :
    IsGeometricEntropyAdmissible Vₗ Vᵣ dΦ ↔ Vᵣ ≤ dΦ ∧ dΦ ≤ Vₗ := by
  simp [IsGeometricEntropyAdmissible, min_eq_right hV.le, max_eq_left hV.le]

end RiemannData

/-! ### 3. Lagrangian Trajectories (Characteristics) -/

section Characteristics

/-- A triple `(V, E, x)` solves the characteristic ODE system `dV/dt = -E`, `dE/dt = n V`,
`dx/dt = V` for constant background density `n`. -/
def IsCharacteristicCurve (n : ℝ) (V E x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt V (-E t) t ∧ HasDerivAt E (n * V t) t ∧ HasDerivAt x (V t) t

theorem isCharacteristicCurve_def (n : ℝ) (V E x : ℝ → ℝ) :
    IsCharacteristicCurve n V E x ↔
      ∀ t : ℝ, HasDerivAt V (-E t) t ∧ HasDerivAt E (n * V t) t ∧ HasDerivAt x (V t) t := Iff.rfl

/-- Explicit velocity along a Lagrangian characteristic starting with `(V₀, E₀)` at `t = 0`:
`V(t) = -(E₀ / √n) sin(√n t) + V₀ cos(√n t)`. -/
def charVelocity (n V₀ E₀ t : ℝ) : ℝ :=
  -(E₀ / Real.sqrt n) * Real.sin (Real.sqrt n * t) + V₀ * Real.cos (Real.sqrt n * t)

theorem charVelocity_def (n V₀ E₀ t : ℝ) :
    charVelocity n V₀ E₀ t =
      -(E₀ / Real.sqrt n) * Real.sin (Real.sqrt n * t) + V₀ * Real.cos (Real.sqrt n * t) := rfl

/-- Explicit electric field along a Lagrangian characteristic starting with `(V₀, E₀)` at `t = 0`:
`E(t) = V₀ √n sin(√n t) + E₀ cos(√n t)`. -/
def charField (n V₀ E₀ t : ℝ) : ℝ :=
  V₀ * Real.sqrt n * Real.sin (Real.sqrt n * t) + E₀ * Real.cos (Real.sqrt n * t)

theorem charField_def (n V₀ E₀ t : ℝ) :
    charField n V₀ E₀ t =
      V₀ * Real.sqrt n * Real.sin (Real.sqrt n * t) + E₀ * Real.cos (Real.sqrt n * t) := rfl

/-- Explicit trajectory position along a Lagrangian characteristic starting at `x₀` with
`(V₀, E₀)` at `t = 0`: `x(t) = (V₀ / √n) sin(√n t) + (E₀ / n)(cos(√n t) - 1) + x₀`. -/
def charPosition (n V₀ E₀ x₀ t : ℝ) : ℝ :=
  (V₀ / Real.sqrt n) * Real.sin (Real.sqrt n * t) +
    (E₀ / n) * (Real.cos (Real.sqrt n * t) - 1) + x₀

theorem charPosition_def (n V₀ E₀ x₀ t : ℝ) :
    charPosition n V₀ E₀ x₀ t =
      (V₀ / Real.sqrt n) * Real.sin (Real.sqrt n * t) +
        (E₀ / n) * (Real.cos (Real.sqrt n * t) - 1) + x₀ := rfl

@[simp, grind =]
theorem charVelocity_zero (n V₀ E₀ : ℝ) : charVelocity n V₀ E₀ 0 = V₀ := by
  simp [charVelocity_def]

@[simp, grind =]
theorem charField_zero (n V₀ E₀ : ℝ) : charField n V₀ E₀ 0 = E₀ := by
  simp [charField_def]

@[simp, grind =]
theorem charPosition_zero (n V₀ E₀ x₀ : ℝ) : charPosition n V₀ E₀ x₀ 0 = x₀ := by
  simp [charPosition_def]

private theorem hasDerivAt_sin_sqrt_mul (n t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (Real.sqrt n * s))
      (Real.cos (Real.sqrt n * t) * Real.sqrt n) t := by
  have h := (Real.hasDerivAt_sin (Real.sqrt n * t)).comp t
    ((hasDerivAt_id t).const_mul (Real.sqrt n))
  simpa only [Function.comp_def, id_eq, mul_one] using h

private theorem hasDerivAt_cos_sqrt_mul (n t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (Real.sqrt n * s))
      (-Real.sin (Real.sqrt n * t) * Real.sqrt n) t := by
  have h := (Real.hasDerivAt_cos (Real.sqrt n * t)).comp t
    ((hasDerivAt_id t).const_mul (Real.sqrt n))
  simpa only [Function.comp_def, id_eq, mul_one] using h

/-- For any positive background density `n > 0` and initial state `(V₀, E₀, x₀)`, the explicit
harmonic functions `(charVelocity, charField, charPosition)` satisfy the characteristic ODEs. -/
theorem isCharacteristicCurve_char {n : ℝ} (hn : 0 < n) (V₀ E₀ x₀ : ℝ) :
    IsCharacteristicCurve n
      (charVelocity n V₀ E₀) (charField n V₀ E₀) (charPosition n V₀ E₀ x₀) := by
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  intro t
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hasDerivAt_sin_sqrt_mul n t).const_mul (-(E₀ / Real.sqrt n))
    have h2 := (hasDerivAt_cos_sqrt_mul n t).const_mul V₀
    convert h1.add h2 using 1
    · ext s
      simp [charVelocity_def]
    · rw [charField_def]
      field_simp [hω]
      ring
  · have h1 := (hasDerivAt_sin_sqrt_mul n t).const_mul (V₀ * Real.sqrt n)
    have h2 := (hasDerivAt_cos_sqrt_mul n t).const_mul E₀
    convert h1.add h2 using 1
    · ext s
      simp [charField_def]
    · rw [charVelocity_def]
      field_simp [hω]
      rw [hsq]
      ring
  · have h1 := (hasDerivAt_sin_sqrt_mul n t).const_mul (V₀ / Real.sqrt n)
    have h2 := ((hasDerivAt_cos_sqrt_mul n t).sub_const 1).const_mul (E₀ / n)
    have h3 := (h1.add h2).add_const x₀
    convert h3 using 1
    · ext s
      simp [charPosition_def]
    · rw [charVelocity_def]
      field_simp [hn.ne', hω]
      ring_nf
      rw [hsq]
      ring

/-- Uniqueness of solutions to the characteristic ODE system for `n > 0` with prescribed initial
data `(V(0), E(0), x(0))`, proved via conservation of the quadratic energy `n V^2 + E^2`. -/
theorem isCharacteristicCurve_unique {n : ℝ} (hn : 0 < n) {V₁ E₁ x₁ V₂ E₂ x₂ : ℝ → ℝ}
    (h₁ : IsCharacteristicCurve n V₁ E₁ x₁) (h₂ : IsCharacteristicCurve n V₂ E₂ x₂)
    (hV₀ : V₁ 0 = V₂ 0) (hE₀ : E₁ 0 = E₂ 0) (hx₀ : x₁ 0 = x₂ 0) :
    V₁ = V₂ ∧ E₁ = E₂ ∧ x₁ = x₂ := by
  let W : ℝ → ℝ := fun t ↦ n * (V₁ t - V₂ t) ^ 2 + (E₁ t - E₂ t) ^ 2
  have hW_deriv : ∀ t : ℝ, HasDerivAt W 0 t := by
    intro t
    obtain ⟨hV₁, hE₁, _⟩ := h₁ t
    obtain ⟨hV₂, hE₂, _⟩ := h₂ t
    have hdV : HasDerivAt (fun s ↦ V₁ s - V₂ s) (-(E₁ t - E₂ t)) t := by
      convert hV₁.sub hV₂ using 1
      ring
    have hdE : HasDerivAt (fun s ↦ E₁ s - E₂ s) (n * (V₁ t - V₂ t)) t := by
      convert hE₁.sub hE₂ using 1
      ring
    have hterm1 : HasDerivAt (fun s ↦ n * (V₁ s - V₂ s) ^ 2)
        (n * (2 * (V₁ t - V₂ t) ^ 1 * -(E₁ t - E₂ t))) t :=
      (hdV.pow 2).const_mul n
    have hterm2 : HasDerivAt (fun s ↦ (E₁ s - E₂ s) ^ 2)
        (2 * (E₁ t - E₂ t) ^ 1 * (n * (V₁ t - V₂ t))) t :=
      hdE.pow 2
    convert hterm1.add hterm2 using 1
    ring
  have hW_const : ∀ t : ℝ, W t = W 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hW_deriv s).differentiableAt)
      (fun s ↦ (hW_deriv s).deriv) t 0
  have hW₀ : W 0 = 0 := by simp [W, hV₀, hE₀]
  have hVE : ∀ t : ℝ, V₁ t = V₂ t ∧ E₁ t = E₂ t := by
    intro t
    have ht : n * (V₁ t - V₂ t) ^ 2 + (E₁ t - E₂ t) ^ 2 = 0 := by
      simpa [W, hW₀] using hW_const t
    have hnonneg1 : 0 ≤ n * (V₁ t - V₂ t) ^ 2 := mul_nonneg hn.le (sq_nonneg _)
    have hnonneg2 : 0 ≤ (E₁ t - E₂ t) ^ 2 := sq_nonneg _
    have h1z : n * (V₁ t - V₂ t) ^ 2 = 0 := by linarith
    have h2z : (E₁ t - E₂ t) ^ 2 = 0 := by linarith
    have hVsq : (V₁ t - V₂ t) ^ 2 = 0 := (mul_eq_zero.mp h1z).resolve_left hn.ne'
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hVsq), sub_eq_zero.mp (sq_eq_zero_iff.mp h2z)⟩
  have hx_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ x₁ s - x₂ s) 0 t := by
    intro t
    obtain ⟨_, _, hx₁⟩ := h₁ t
    obtain ⟨_, _, hx₂⟩ := h₂ t
    convert hx₁.sub hx₂ using 1
    rw [(hVE t).1, sub_self]
  have hx_const : ∀ t : ℝ, x₁ t - x₂ t = x₁ 0 - x₂ 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hx_deriv s).differentiableAt)
      (fun s ↦ (hx_deriv s).deriv) t 0
  refine ⟨funext fun t ↦ (hVE t).1, funext fun t ↦ (hVE t).2, funext fun t ↦ ?_⟩
  have hxt := hx_const t
  linarith

/-- Conservation of the characteristic energy `n V(t)^2 + E(t)^2 = n V₀^2 + E₀^2` for `n > 0`. -/
theorem char_energy_invariant {n : ℝ} (hn : 0 < n) (V₀ E₀ t : ℝ) :
    n * charVelocity n V₀ E₀ t ^ 2 + charField n V₀ E₀ t ^ 2 = n * V₀ ^ 2 + E₀ ^ 2 := by
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have htrig : Real.sin (Real.sqrt n * t) ^ 2 + Real.cos (Real.sqrt n * t) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (Real.sqrt n * t)
  rw [charVelocity_def, charField_def]
  calc
    n * (-(E₀ / Real.sqrt n) * Real.sin (Real.sqrt n * t) +
          V₀ * Real.cos (Real.sqrt n * t)) ^ 2 +
        (V₀ * Real.sqrt n * Real.sin (Real.sqrt n * t) + E₀ * Real.cos (Real.sqrt n * t)) ^ 2
      = Real.sqrt n ^ 2 *
          (-(E₀ / Real.sqrt n) * Real.sin (Real.sqrt n * t) +
            V₀ * Real.cos (Real.sqrt n * t)) ^ 2 +
          (V₀ * Real.sqrt n * Real.sin (Real.sqrt n * t) +
            E₀ * Real.cos (Real.sqrt n * t)) ^ 2 := by
        rw [hsq]
    _ = (Real.sqrt n ^ 2 * V₀ ^ 2 + E₀ ^ 2) *
          (Real.sin (Real.sqrt n * t) ^ 2 + Real.cos (Real.sqrt n * t) ^ 2) := by
        field_simp [hω]
        ring
    _ = n * V₀ ^ 2 + E₀ ^ 2 := by rw [htrig, hsq, mul_one]

/-- Exact linear conservation law `E(t) - n (x(t) - x₀) = E₀` along every characteristic for
`n > 0`. -/
theorem charField_sub_mul_charPosition {n : ℝ} (hn : 0 < n) (V₀ E₀ x₀ t : ℝ) :
    charField n V₀ E₀ t - n * (charPosition n V₀ E₀ x₀ t - x₀) = E₀ := by
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  rw [charField_def, charPosition_def]
  calc
    V₀ * Real.sqrt n * Real.sin (Real.sqrt n * t) + E₀ * Real.cos (Real.sqrt n * t) -
        n * ((V₀ / Real.sqrt n) * Real.sin (Real.sqrt n * t) +
          (E₀ / n) * (Real.cos (Real.sqrt n * t) - 1) + x₀ - x₀)
      = V₀ * Real.sqrt n * Real.sin (Real.sqrt n * t) + E₀ * Real.cos (Real.sqrt n * t) -
          (Real.sqrt n ^ 2 * (V₀ / Real.sqrt n) * Real.sin (Real.sqrt n * t) +
            (n / n) * E₀ * (Real.cos (Real.sqrt n * t) - 1)) := by
        rw [hsq]
        ring
    _ = E₀ := by
        rw [div_self hn.ne']
        field_simp [hω]
        ring

/-- Half-period intersection criterion: when `sin(√nₗ T) = sin(√nᵣ T) = 0` and
`cos(√nₗ T) ≠ 1`, `cos(√nᵣ T) ≠ 1`, the characteristics issued from `x₀ = 0` intersect at time `T`
if and only if `Eᵣ₀ / nᵣ = Eₗ₀ / nₗ`. -/
theorem charPosition_eq_iff_of_sin_eq_zero {nₗ nᵣ Vₗ₀ Eₗ₀ Vᵣ₀ Eᵣ₀ T : ℝ}
    (hnₗ : 0 < nₗ) (hnᵣ : 0 < nᵣ)
    (hsinₗ : Real.sin (Real.sqrt nₗ * T) = 0) (hsinᵣ : Real.sin (Real.sqrt nᵣ * T) = 0)
    (hcosₗ : Real.cos (Real.sqrt nₗ * T) ≠ 1) (hcosᵣ : Real.cos (Real.sqrt nᵣ * T) ≠ 1) :
    charPosition nₗ Vₗ₀ Eₗ₀ 0 T = charPosition nᵣ Vᵣ₀ Eᵣ₀ 0 T ↔ Eᵣ₀ / nᵣ = Eₗ₀ / nₗ := by
  have hcosₗ_eq : Real.cos (Real.sqrt nₗ * T) = -1 := by
    have hsq : Real.cos (Real.sqrt nₗ * T) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (Real.sqrt nₗ * T)
      rw [hsinₗ] at this
      linarith
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact False.elim (hcosₗ h)
    · exact h
  have hcosᵣ_eq : Real.cos (Real.sqrt nᵣ * T) = -1 := by
    have hsq : Real.cos (Real.sqrt nᵣ * T) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (Real.sqrt nᵣ * T)
      rw [hsinᵣ] at this
      linarith
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact False.elim (hcosᵣ h)
    · exact h
  simp only [charPosition_def, hsinₗ, hsinᵣ, hcosₗ_eq, hcosᵣ_eq]
  rw [div_eq_div_iff hnᵣ.ne' hnₗ.ne']
  constructor
  · intro h
    have hdiv : Eₗ₀ / nₗ = Eᵣ₀ / nᵣ := by linarith
    exact ((div_eq_div_iff hnₗ.ne' hnᵣ.ne').mp hdiv).symm
  · intro h
    have hdiv : Eᵣ₀ / nᵣ = Eₗ₀ / nₗ := (div_eq_div_iff hnᵣ.ne' hnₗ.ne').mpr h
    linarith

/-- Small-time shock crossing: if `Vᵣ₀ < Vₗ₀`, then on some nonempty open interval `(0, δ)` the
left characteristic outruns the right characteristic (`xᵣ(t) < xₗ(t)`). -/
theorem exists_pos_forall_lt_charPosition_gt {nₗ nᵣ Vₗ₀ Eₗ₀ Vᵣ₀ Eᵣ₀ : ℝ}
    (hnₗ : 0 < nₗ) (hnᵣ : 0 < nᵣ) (hV : Vᵣ₀ < Vₗ₀) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      charPosition nᵣ Vᵣ₀ Eᵣ₀ 0 t < charPosition nₗ Vₗ₀ Eₗ₀ 0 t := by
  let f : ℝ → ℝ := fun t ↦ charPosition nₗ Vₗ₀ Eₗ₀ 0 t - charPosition nᵣ Vᵣ₀ Eᵣ₀ 0 t
  have hf₀ : f 0 = 0 := by simp [f]
  have hdf : HasDerivAt f (Vₗ₀ - Vᵣ₀) 0 := by
    have h₁ := (isCharacteristicCurve_char hnₗ Vₗ₀ Eₗ₀ 0 0).2.2
    have h₂ := (isCharacteristicCurve_char hnᵣ Vᵣ₀ Eᵣ₀ 0 0).2.2
    simp only [charVelocity_zero] at h₁ h₂
    exact h₁.sub h₂
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hdf.tendsto_slope_zero (Vₗ₀ - Vᵣ₀) (sub_pos.mpr hV)
  refine ⟨δ, hδpos, fun t ht ↦ ?_⟩
  have htne : t ≠ 0 := ht.1.ne'
  have htdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hbound : |t⁻¹ * (f t - f 0) + Vᵣ₀ - Vₗ₀| < Vₗ₀ - Vᵣ₀ := by
    simpa [Real.dist_eq] using hδ htne htdist
  have hquot_pos : 0 < t⁻¹ * (f t - f 0) := by linarith [(abs_lt.mp hbound).1]
  have hft_pos : 0 < f t := by
    rw [hf₀, sub_zero] at hquot_pos
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht.1)).mp hquot_pos
  exact sub_pos.mp hft_pos

/-- Small-time rarefaction divergence: if `Vₗ₀ < Vᵣ₀`, then on some nonempty open interval `(0, δ)`
the left and right characteristics separate (`xₗ(t) < xᵣ(t)`). -/
theorem exists_pos_forall_lt_charPosition_lt {nₗ nᵣ Vₗ₀ Eₗ₀ Vᵣ₀ Eᵣ₀ : ℝ}
    (hnₗ : 0 < nₗ) (hnᵣ : 0 < nᵣ) (hV : Vₗ₀ < Vᵣ₀) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      charPosition nₗ Vₗ₀ Eₗ₀ 0 t < charPosition nᵣ Vᵣ₀ Eᵣ₀ 0 t :=
  exists_pos_forall_lt_charPosition_gt hnᵣ hnₗ hV

/-- Spatially uniform plasma oscillations `(ρ(t, x) = n, V(t, x) = charVelocity n V₀ E₀ t,
E(t, x) = charField n V₀ E₀ t)` form a classical solution to the one-dimensional cold plasma
system on the whole plane `ℝ × ℝ` for every `n > 0`. -/
theorem isClassicalColdPlasmaSol_uniformOscillation {n : ℝ} (hn : 0 < n) (V₀ E₀ : ℝ) :
    IsClassicalColdPlasmaSol
      (fun _ _ ↦ n) (fun t _ ↦ charVelocity n V₀ E₀ t) (fun t _ ↦ charField n V₀ E₀ t) univ := by
  intro t x _
  obtain ⟨hV, hE, _⟩ := isCharacteristicCurve_char hn V₀ E₀ 0 t
  refine ⟨differentiableAt_const n, differentiableAt_const (n * charVelocity n V₀ E₀ t),
    hV.differentiableAt, differentiableAt_const (charVelocity n V₀ E₀ t),
    hE.differentiableAt, differentiableAt_const (charField n V₀ E₀ t), ?_, ?_, ?_⟩
  · simp
  · rw [hV.deriv, deriv_const]
    ring
  · rw [hE.deriv]

/-- Smoothness of `charVelocity n V₀ E₀` as a function of time. -/
theorem contDiff_charVelocity (n V₀ E₀ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (charVelocity n V₀ E₀) := by
  unfold charVelocity
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- Continuity of `charVelocity n V₀ E₀` as a function of time. -/
@[fun_prop]
theorem continuous_charVelocity (n V₀ E₀ : ℝ) : Continuous (charVelocity n V₀ E₀) :=
  (contDiff_charVelocity n V₀ E₀ (k := 0)).continuous

/-- Smoothness of `charField n V₀ E₀` as a function of time. -/
theorem contDiff_charField (n V₀ E₀ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (charField n V₀ E₀) := by
  unfold charField
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- Continuity of `charField n V₀ E₀` as a function of time. -/
@[fun_prop]
theorem continuous_charField (n V₀ E₀ : ℝ) : Continuous (charField n V₀ E₀) :=
  (contDiff_charField n V₀ E₀ (k := 0)).continuous

/-- Smoothness of `charPosition n V₀ E₀ x₀` as a function of time. -/
theorem contDiff_charPosition (n V₀ E₀ x₀ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (charPosition n V₀ E₀ x₀) := by
  unfold charPosition
  exact ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
      contDiff_const))).add contDiff_const

/-- Continuity of `charPosition n V₀ E₀ x₀` as a function of time. -/
@[fun_prop]
theorem continuous_charPosition (n V₀ E₀ x₀ : ℝ) : Continuous (charPosition n V₀ E₀ x₀) :=
  (contDiff_charPosition n V₀ E₀ x₀ (k := 0)).continuous

/-- Lagrangian Jacobian `∂x/∂x₀ = 1 + (V₀'(x₀) / √c) sin(√c t) + (E₀'(x₀) / c)(cos(√c t) - 1)`
along characteristics for constant positive background density `c`. -/
def charJacobian (c dV₀ dE₀ t : ℝ) : ℝ :=
  1 + (dV₀ / Real.sqrt c) * Real.sin (Real.sqrt c * t) +
    (dE₀ / c) * (Real.cos (Real.sqrt c * t) - 1)

theorem charJacobian_def (c dV₀ dE₀ t : ℝ) :
    charJacobian c dV₀ dE₀ t =
      1 + (dV₀ / Real.sqrt c) * Real.sin (Real.sqrt c * t) +
        (dE₀ / c) * (Real.cos (Real.sqrt c * t) - 1) := rfl

/-- Derivative of the Lagrangian flow map `x₀ ↦ charPosition c (V₀ x₀) (E₀ x₀) x₀ t` with respect
to the initial particle label `x₀`. -/
theorem hasDerivAt_charPosition_init {V₀ E₀ : ℝ → ℝ} {c x₀ dV₀ dE₀ t : ℝ}
    (hV₀ : HasDerivAt V₀ dV₀ x₀) (hE₀ : HasDerivAt E₀ dE₀ x₀) :
    HasDerivAt (fun y ↦ charPosition c (V₀ y) (E₀ y) y t) (charJacobian c dV₀ dE₀ t) x₀ := by
  have h1 := (hV₀.div_const (Real.sqrt c)).mul_const (Real.sin (Real.sqrt c * t))
  have h2 := (hE₀.div_const c).mul_const (Real.cos (Real.sqrt c * t) - 1)
  have h3 := (h1.add h2).add (hasDerivAt_id x₀)
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · simp [charPosition_def]
  · rw [charJacobian_def]
    ring

/-- Non-breaking criterion for smooth plasma oscillations over constant background density `c > 0`:
the Lagrangian Jacobian `charJacobian c dV₀ dE₀ t` stays strictly positive for all `t ∈ ℝ` if and
only if `dV₀ ^ 2 + 2 * dE₀ - c < 0`. -/
theorem forall_charJacobian_pos_iff {c dV₀ dE₀ : ℝ} (hc : 0 < c) :
    (∀ t : ℝ, 0 < charJacobian c dV₀ dE₀ t) ↔ dV₀ ^ 2 + 2 * dE₀ - c < 0 := by
  have hω : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hscale : ∀ t : ℝ,
      c * charJacobian c dV₀ dE₀ t =
        (c - dE₀) + Real.sqrt c * dV₀ * Real.sin (Real.sqrt c * t) +
          dE₀ * Real.cos (Real.sqrt c * t) := by
    intro t
    rw [charJacobian_def]
    calc
      c * (1 + dV₀ / Real.sqrt c * Real.sin (Real.sqrt c * t) +
          dE₀ / c * (Real.cos (Real.sqrt c * t) - 1))
        = c + (Real.sqrt c ^ 2 / Real.sqrt c) * dV₀ * Real.sin (Real.sqrt c * t) +
            (c / c) * dE₀ * (Real.cos (Real.sqrt c * t) - 1) := by
          rw [hsq]
          ring
      _ = (c - dE₀) + Real.sqrt c * dV₀ * Real.sin (Real.sqrt c * t) +
            dE₀ * Real.cos (Real.sqrt c * t) := by
          rw [div_self hc.ne']
          field_simp [hω.ne']
          ring
  constructor
  · intro hall
    have hpi : 0 < c * charJacobian c dV₀ dE₀ (Real.pi / Real.sqrt c) :=
      mul_pos hc (hall (Real.pi / Real.sqrt c))
    rw [hscale, mul_div_cancel₀ _ hω.ne', Real.sin_pi, Real.cos_pi] at hpi
    have hce : 0 < c - dE₀ := by linarith
    set R := Real.sqrt (c * dV₀ ^ 2 + dE₀ ^ 2)
    have hR_nonneg : 0 ≤ c * dV₀ ^ 2 + dE₀ ^ 2 :=
      add_nonneg (mul_nonneg hc.le (sq_nonneg _)) (sq_nonneg _)
    have hR_sq : R ^ 2 = c * dV₀ ^ 2 + dE₀ ^ 2 := Real.sq_sqrt hR_nonneg
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (c * dV₀ ^ 2 + dE₀ ^ 2)) with hR0 | hRpos
    · have hR0' : R = 0 := hR0.symm
      have hzero : c * dV₀ ^ 2 + dE₀ ^ 2 = 0 := by nlinarith [hR_sq, hR0']
      have hdV0 : dV₀ ^ 2 = 0 := by
        have h1 : c * dV₀ ^ 2 = 0 := by nlinarith [sq_nonneg dE₀, mul_nonneg hc.le (sq_nonneg dV₀)]
        exact (mul_eq_zero.mp h1).resolve_left hc.ne'
      have hdE0 : dE₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [mul_nonneg hc.le (sq_nonneg dV₀)])
      nlinarith
    · change 0 < R at hRpos
      set x := -dE₀ / R
      set y := -(Real.sqrt c * dV₀) / R
      have hxy : x ^ 2 + y ^ 2 = 1 := by
        dsimp [x, y]
        field_simp [hRpos.ne']
        nlinarith [hsq, hR_sq]
      have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
      have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
      set θ₀ := Real.arccos x
      have hcos0 : Real.cos θ₀ = x := Real.cos_arccos hx1 hx2
      have hsin0 : Real.sin θ₀ = |y| := by
        rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      set θ := if 0 ≤ y then θ₀ else -θ₀
      have hcosθ : Real.cos θ = x := by
        dsimp [θ]
        split_ifs <;> simp [hcos0]
      have hsinθ : Real.sin θ = y := by
        dsimp [θ]
        split_ifs with hy
        · rw [hsin0, abs_of_nonneg hy]
        · push Not at hy
          rw [Real.sin_neg, hsin0, abs_of_neg hy, neg_neg]
      have ht := mul_pos hc (hall (θ / Real.sqrt c))
      rw [hscale, mul_div_cancel₀ _ hω.ne', hsinθ, hcosθ] at ht
      have hval : Real.sqrt c * dV₀ * y + dE₀ * x = -R := by
        dsimp [x, y]
        field_simp [hRpos.ne']
        nlinarith [hsq, hR_sq]
      have hR_lt : R < c - dE₀ := by linarith
      have hsq_lt : R ^ 2 < (c - dE₀) ^ 2 := by nlinarith
      nlinarith [hR_sq]
  · intro hcond t
    set s := Real.sin (Real.sqrt c * t)
    set u := Real.cos (Real.sqrt c * t)
    have hsu : s ^ 2 + u ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.sqrt c * t)
    have hce : 0 < c - dE₀ := by nlinarith [sq_nonneg dV₀]
    have hdiff :
        (c - dE₀) ^ 2 - (Real.sqrt c * dV₀ * s + dE₀ * u) ^ 2 =
          c * (c - 2 * dE₀ - dV₀ ^ 2) + (Real.sqrt c * dV₀ * u - dE₀ * s) ^ 2 := by
      linear_combination -(c * dV₀ ^ 2 + dE₀ ^ 2) * hsu - (dV₀ ^ 2 * (s ^ 2 + u ^ 2)) * hsq
    have hpos_sq : 0 < (c - dE₀) ^ 2 - (Real.sqrt c * dV₀ * s + dE₀ * u) ^ 2 := by
      rw [hdiff]
      have h1 : 0 < c * (c - 2 * dE₀ - dV₀ ^ 2) := mul_pos hc (by linarith)
      linarith [sq_nonneg (Real.sqrt c * dV₀ * u - dE₀ * s)]
    have hcJ : 0 < c * charJacobian c dV₀ dE₀ t := by
      rw [hscale]
      nlinarith
    exact (mul_pos_iff_of_pos_left hc).mp hcJ

end Characteristics

end Papers.arxiv_2602_03463
