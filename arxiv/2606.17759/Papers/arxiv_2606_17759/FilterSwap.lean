module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, "Time integration as
filtering: a space–time discretization-aware LES formulation", arXiv:2606.17759 (v1),
https://arxiv.org/abs/2606.17759v1. Original paper copyright (c) 2026 Syver Døving Agdestein,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2606_17759/README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.Analysis.PDE.ViscousBurgers
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial, Temporal, and Space–Time Filter-Swap Calculus for Conservation Laws

Formalization of Sections 1–2 of Syver Døving Agdestein, *"Time integration as filtering: a
space–time discretization-aware LES formulation"* (`arXiv:2606.17759v1`).

A central finite difference $\partial_x^h w(x) = (w(x + h/2) - w(x - h/2)) / h$ equals the spatial
top-hat filter $\overline{(\cdot)}^h$ composed with $\partial_x$, while the forward-Euler time
difference $\partial_t^\tau g(t) = (g(t + \tau) - g(t)) / \tau$ equals the one-sided temporal
top-hat filter $\overline{(\cdot)}^\tau$ composed with $\partial_t$. Applying both filters to a
classical flux-balance law $\partial_t u + \partial_x q = 0$ yields an exact discrete conservation
law whose forward-Euler finite-volume rollout driven by $\overline{q}^\tau$ reproduces $\bar{u}^h$
at all discrete time nodes with zero residual.

## Main declarations

* `spatialTopHatFilter`, `centralDiffOp`, `temporalTopHatFilter`, `forwardTimeDiffOp`,
  `spaceTimeTopHatFilter`: top-hat filters and difference operators on Banach spaces.
* `spatialTopHatFilter_deriv_eq_centralDiffOp_of_hasDerivAt`,
  `spatialTopHatFilter_deriv_eq_centralDiffOp`, `spatialTopHatFilter_comp_deriv`,
  `hasDerivAt_spatialTopHatFilter`, `deriv_spatialTopHatFilter`,
  `temporalTopHatFilter_deriv_eq_forwardTimeDiffOp_of_hasDerivAt`,
  `temporalTopHatFilter_deriv_eq_forwardTimeDiffOp`, `temporalTopHatFilter_comp_deriv`,
  `hasDerivAt_temporalTopHatFilter`, `deriv_temporalTopHatFilter`: spatial and temporal filter-swap.
* `spaceTimeTopHatFilter_eq_spatial_temporal`, `hasDerivAt_spatialTopHatFilter_time`,
  `deriv_spatialTopHatFilter_time`, `centralDiffOp_temporalTopHatFilter_comm`: Fubini, Leibniz, and
  difference–filter commutations.
* `IsClassicalFluxBalanceOn`, `viscousBurgersFluxOp`, `spatialFiltered_fluxBalance_eq_zero`,
  `spatialFiltered_conservationLaw_eq_zero`, `spatialFiltered_viscousBurgers_eq_zero`,
  `spaceTimeFiltered_fluxBalance_eq_zero`, `spaceTimeFiltered_conservationLaw_eq_zero`,
  `spaceTimeFiltered_viscousBurgers_eq_zero`: exact spatially and space–time filtered PDEs.
* `stepAwareNumFlux`, `forwardEulerFVStep`, `forwardEulerFVRollout`,
  `forwardEulerFVStep_exact_target_flux`, `forwardEulerFVRollout_exact_target_flux`: forward-Euler
  finite-volume rollout, zero-residual target reproduction, and Wood viscous Burgers witness.

## Source correspondence

- `agdestein.tex` (`arXiv:2606.17759v1`):
- `\label{ag:sec:intro}`, `\label{ag:eq:space-swap}` (`63-72`): `spatialTopHatFilter`,
  `centralDiffOp`, `spatialTopHatFilter_cellCenter_eq_cellAverageInt`,
  `spatialTopHatFilter_deriv_eq_centralDiffOp_of_hasDerivAt`,
  `spatialTopHatFilter_deriv_eq_centralDiffOp_of_contDiffOn`,
  `spatialTopHatFilter_deriv_eq_centralDiffOp`, `spatialTopHatFilter_comp_deriv`,
  `hasDerivAt_spatialTopHatFilter`, `deriv_spatialTopHatFilter`.
- `\label{ag:sec:theory}`, `\label{ag:eq:cl}` (`91-96`): `IsClassicalFluxBalanceOn`,
  `viscousBurgersFluxOp`, `isClassicalFluxBalanceOn_of_conservationSolution`,
  `isClassicalFluxBalanceOn_of_viscousBurgers`.
- `\label{ag:eq:space-rst}` (`98-109`): `hasDerivAt_spatialTopHatFilter_time_of_contDiffOn`,
  `hasDerivAt_spatialTopHatFilter_time`, `deriv_spatialTopHatFilter_time_of_contDiffOn`,
  `deriv_spatialTopHatFilter_time`, `spatialFiltered_fluxBalance_eq_zero_of_contDiffOn`,
  `spatialFiltered_fluxBalance_eq_zero`, `spatialFiltered_conservationLaw_eq_zero`,
  `spatialFiltered_viscousBurgers_eq_zero`.
- `\label{ag:eq:time-swap}` (`111-123`): `temporalTopHatFilter`, `forwardTimeDiffOp`,
  `temporalTopHatFilter_deriv_eq_forwardTimeDiffOp_of_hasDerivAt`,
  `temporalTopHatFilter_deriv_eq_forwardTimeDiffOp_of_contDiffOn`,
  `temporalTopHatFilter_deriv_eq_forwardTimeDiffOp`, `temporalTopHatFilter_comp_deriv`,
  `hasDerivAt_temporalTopHatFilter`, `deriv_temporalTopHatFilter`.
- `\label{ag:eq:st-filtered}` (`125-147`): `spaceTimeTopHatFilter`,
  `spaceTimeTopHatFilter_eq_spatial_temporal_of_continuousOn`,
  `spaceTimeTopHatFilter_eq_spatial_temporal`, `centralDiffOp_temporalTopHatFilter_comm`,
  `spaceTimeFiltered_fluxBalance_eq_zero_of_contDiffOn`, `spaceTimeFiltered_fluxBalance_eq_zero`,
  `spaceTimeFiltered_conservationLaw_eq_zero`, `spaceTimeFiltered_viscousBurgers_eq_zero`,
  `stepAwareNumFlux`, `forwardEulerFVStep`, `forwardEulerFVStep_eq_conservativeUpdate`,
  `forwardEulerFVRollout`, `forwardEulerFVStep_exact_target_flux`,
  `forwardEulerFVRollout_exact_target_flux`.
- `\label{ag:sec:experiment}` (`220-221`): `contDiffOn_uncurry_woodBurgersSol`,
  `woodBurgersSol_experiment_nonconst`, `spatialFiltered_viscousBurgers_woodBurgersSol_eq_zero`,
  `spaceTimeFiltered_viscousBurgers_woodBurgersSol_eq_zero`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2606_17759
open Filter MeasureTheory Set Topology NumericalAnalysis

/-! ### Spatial, temporal, and space–time top-hat filters and difference operators -/

section FilterAndDiffOps
section NormedSpaceOps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centered spatial top-hat filter $\overline{w}^h(x) = h^{-1} \int_{-h/2}^{h/2} w(x + y)\,dy$. -/
def spatialTopHatFilter (h : ℝ) (w : ℝ → E) (x : ℝ) : E := h⁻¹ • ∫ y in (-h / 2)..(h / 2), w (x + y)
theorem spatialTopHatFilter_def (h : ℝ) (w : ℝ → E) :
    spatialTopHatFilter h w = fun x ↦ h⁻¹ • ∫ y in (-h / 2)..(h / 2), w (x + y) := rfl
@[simp, grind =] theorem spatialTopHatFilter_apply (h : ℝ) (w : ℝ → E) (x : ℝ) :
    spatialTopHatFilter h w x = h⁻¹ • ∫ y in (-h / 2)..(h / 2), w (x + y) := rfl
/-- Centered-interval representation $h^{-1} \int_{x - h/2}^{x + h/2} w(y)\,dy$. -/
theorem spatialTopHatFilter_eq_centered_interval (h : ℝ) (w : ℝ → E) (x : ℝ) :
    spatialTopHatFilter h w x = h⁻¹ • ∫ y in (x - h / 2)..(x + h / 2), w y := by
  rw [spatialTopHatFilter_apply, intervalIntegral.integral_comp_add_left,
    show x + (-h / 2) = x - h / 2 by ring]
/-- Additivity of `spatialTopHatFilter` on profiles integrable over $(x - h/2, x + h/2)$. -/
theorem spatialTopHatFilter_add (h : ℝ) {w₁ w₂ : ℝ → E} {x : ℝ}
    (hw₁ : IntervalIntegrable w₁ volume (x - h / 2) (x + h / 2))
    (hw₂ : IntervalIntegrable w₂ volume (x - h / 2) (x + h / 2)) :
    spatialTopHatFilter h (fun y ↦ w₁ y + w₂ y) x =
      spatialTopHatFilter h w₁ x + spatialTopHatFilter h w₂ x := by
  simp_rw [spatialTopHatFilter_eq_centered_interval, intervalIntegral.integral_add hw₁ hw₂,
    smul_add]
/-- Subtractivity of `spatialTopHatFilter` on profiles integrable over $(x - h/2, x + h/2)$. -/
theorem spatialTopHatFilter_sub (h : ℝ) {w₁ w₂ : ℝ → E} {x : ℝ}
    (hw₁ : IntervalIntegrable w₁ volume (x - h / 2) (x + h / 2))
    (hw₂ : IntervalIntegrable w₂ volume (x - h / 2) (x + h / 2)) :
    spatialTopHatFilter h (fun y ↦ w₁ y - w₂ y) x =
      spatialTopHatFilter h w₁ x - spatialTopHatFilter h w₂ x := by
  simp_rw [spatialTopHatFilter_eq_centered_interval, intervalIntegral.integral_sub hw₁ hw₂,
    smul_sub]
/-- Real scalar homogeneity of `spatialTopHatFilter`. -/
theorem spatialTopHatFilter_smul (h c : ℝ) (w : ℝ → E) (x : ℝ) :
    spatialTopHatFilter h (fun y ↦ c • w y) x = c • spatialTopHatFilter h w x := by
  rw [spatialTopHatFilter_apply, spatialTopHatFilter_apply, intervalIntegral.integral_smul,
    smul_comm]
/-- For $h \neq 0$ in a complete normed space, `spatialTopHatFilter` preserves constants. -/
theorem spatialTopHatFilter_const [CompleteSpace E] {h : ℝ} (hh : h ≠ 0) (c : E) (x : ℝ) :
    spatialTopHatFilter h (fun _ ↦ c) x = c := by
  rw [spatialTopHatFilter_apply, intervalIntegral.integral_const,
    show h / 2 - -h / 2 = h by ring, smul_smul, inv_mul_cancel₀ hh, one_smul]
/-- Spatial translation commutation for `spatialTopHatFilter`. -/
theorem spatialTopHatFilter_translate (h a : ℝ) (w : ℝ → E) (x : ℝ) :
    spatialTopHatFilter h (fun y ↦ w (y + a)) x = spatialTopHatFilter h w (x + a) := by
  rw [spatialTopHatFilter_apply, spatialTopHatFilter_apply,
    show (fun y ↦ w (x + y + a)) = fun y ↦ w (x + a + y) from funext fun y ↦ congrArg w (by ring)]
/-- Bridge at `FiniteVolume.cellCenter h i` to `FiniteVolume.cellAverageInt h w i`. -/
theorem spatialTopHatFilter_cellCenter_eq_cellAverageInt (h : ℝ) (w : ℝ → E) (i : ℤ) :
    spatialTopHatFilter h w (FiniteVolume.cellCenter h i) = FiniteVolume.cellAverageInt h w i := by
  rw [spatialTopHatFilter_eq_centered_interval, FiniteVolume.cellAverageInt_def,
    FiniteVolume.cellCenter_def, FiniteVolume.cellLeftEdge_def, FiniteVolume.cellRightEdge_def,
    show (i : ℝ) * h - h / 2 = ((i : ℝ) - 1 / 2) * h by ring,
    show (i : ℝ) * h + h / 2 = ((i : ℝ) + 1 / 2) * h by ring]

/-- Coarse central finite difference $\partial_x^h w(x) = h^{-1}(w(x + h/2) - w(x - h/2))$. -/
def centralDiffOp (h : ℝ) (w : ℝ → E) (x : ℝ) : E := h⁻¹ • (w (x + h / 2) - w (x - h / 2))
theorem centralDiffOp_def (h : ℝ) (w : ℝ → E) :
    centralDiffOp h w = fun x ↦ h⁻¹ • (w (x + h / 2) - w (x - h / 2)) := rfl
@[simp, grind =] theorem centralDiffOp_apply (h : ℝ) (w : ℝ → E) (x : ℝ) :
    centralDiffOp h w x = h⁻¹ • (w (x + h / 2) - w (x - h / 2)) := rfl
/-- Additivity of `centralDiffOp`. -/
theorem centralDiffOp_add (h : ℝ) (w₁ w₂ : ℝ → E) (x : ℝ) :
    centralDiffOp h (fun y ↦ w₁ y + w₂ y) x = centralDiffOp h w₁ x + centralDiffOp h w₂ x := by
  rw [centralDiffOp_apply, centralDiffOp_apply, centralDiffOp_apply, ← smul_add, add_sub_add_comm]
/-- Subtractivity of `centralDiffOp`. -/
theorem centralDiffOp_sub (h : ℝ) (w₁ w₂ : ℝ → E) (x : ℝ) :
    centralDiffOp h (fun y ↦ w₁ y - w₂ y) x = centralDiffOp h w₁ x - centralDiffOp h w₂ x := by
  rw [centralDiffOp_apply, centralDiffOp_apply, centralDiffOp_apply, ← smul_sub, sub_sub_sub_comm]
/-- Real scalar homogeneity of `centralDiffOp`. -/
theorem centralDiffOp_smul (h c : ℝ) (w : ℝ → E) (x : ℝ) :
    centralDiffOp h (fun y ↦ c • w y) x = c • centralDiffOp h w x := by
  rw [centralDiffOp_apply, centralDiffOp_apply, ← smul_sub, smul_comm]
/-- Constant functions lie in the kernel of `centralDiffOp`. -/
theorem centralDiffOp_const (h : ℝ) (c : E) (x : ℝ) : centralDiffOp h (fun _ ↦ c) x = 0 := by
  rw [centralDiffOp_apply, sub_self, smul_zero]
/-- Spatial translation commutation for `centralDiffOp`. -/
theorem centralDiffOp_translate (h a : ℝ) (w : ℝ → E) (x : ℝ) :
    centralDiffOp h (fun y ↦ w (y + a)) x = centralDiffOp h w (x + a) := by
  rw [centralDiffOp_apply, centralDiffOp_apply,
    show x + h / 2 + a = x + a + h / 2 by ring, show x - h / 2 + a = x + a - h / 2 by ring]
/-- Affine exactness of `centralDiffOp` for nonzero width $h \neq 0$. -/
theorem centralDiffOp_affine {h : ℝ} (hh : h ≠ 0) (m c : E) (x : ℝ) :
    centralDiffOp h (fun y ↦ y • m + c) x = m := by
  rw [centralDiffOp_apply, add_sub_add_right_eq_sub, ← sub_smul,
    show x + h / 2 - (x - h / 2) = h by ring, smul_smul, inv_mul_cancel₀ hh, one_smul]
/-- Interface jump representation of `centralDiffOp` at `FiniteVolume.cellCenter h i`. -/
theorem centralDiffOp_cellCenter_eq_cellRightEdge (h : ℝ) (w : ℝ → E) (i : ℤ) :
    centralDiffOp h w (FiniteVolume.cellCenter h i) =
      h⁻¹ • (w (FiniteVolume.cellRightEdge h i) - w (FiniteVolume.cellRightEdge h (i - 1))) := by
  rw [centralDiffOp_apply, FiniteVolume.cellCenter_def, FiniteVolume.cellRightEdge_def,
    FiniteVolume.cellRightEdge_def, Int.cast_sub, Int.cast_one,
    show (i : ℝ) * h + h / 2 = ((i : ℝ) + 1 / 2) * h by ring,
    show (i : ℝ) * h - h / 2 = ((i : ℝ) - 1 + 1 / 2) * h by ring]

/-- Forward temporal top-hat filter $\overline{g}^\tau(t) = \tau^{-1} \int_0^\tau g(t + s)\,ds$. -/
def temporalTopHatFilter (τ : ℝ) (g : ℝ → E) (t : ℝ) : E := τ⁻¹ • ∫ s in (0 : ℝ)..τ, g (t + s)
theorem temporalTopHatFilter_def (τ : ℝ) (g : ℝ → E) :
    temporalTopHatFilter τ g = fun t ↦ τ⁻¹ • ∫ s in (0 : ℝ)..τ, g (t + s) := rfl
@[simp, grind =] theorem temporalTopHatFilter_apply (τ : ℝ) (g : ℝ → E) (t : ℝ) :
    temporalTopHatFilter τ g t = τ⁻¹ • ∫ s in (0 : ℝ)..τ, g (t + s) := rfl
/-- Shifted-interval representation $\tau^{-1} \int_t^{t + \tau} g(s)\,ds$. -/
theorem temporalTopHatFilter_eq_shifted_interval (τ : ℝ) (g : ℝ → E) (t : ℝ) :
    temporalTopHatFilter τ g t = τ⁻¹ • ∫ s in t..(t + τ), g s := by
  rw [temporalTopHatFilter_apply, intervalIntegral.integral_comp_add_left, add_zero]
/-- Additivity of `temporalTopHatFilter` on functions integrable over $(t, t + \tau)$. -/
theorem temporalTopHatFilter_add (τ : ℝ) {g₁ g₂ : ℝ → E} {t : ℝ}
    (hg₁ : IntervalIntegrable g₁ volume t (t + τ)) (hg₂ : IntervalIntegrable g₂ volume t (t + τ)) :
    temporalTopHatFilter τ (fun s ↦ g₁ s + g₂ s) t =
      temporalTopHatFilter τ g₁ t + temporalTopHatFilter τ g₂ t := by
  simp_rw [temporalTopHatFilter_eq_shifted_interval, intervalIntegral.integral_add hg₁ hg₂,
    smul_add]
/-- Subtractivity of `temporalTopHatFilter` on functions integrable over $(t, t + \tau)$. -/
theorem temporalTopHatFilter_sub (τ : ℝ) {g₁ g₂ : ℝ → E} {t : ℝ}
    (hg₁ : IntervalIntegrable g₁ volume t (t + τ)) (hg₂ : IntervalIntegrable g₂ volume t (t + τ)) :
    temporalTopHatFilter τ (fun s ↦ g₁ s - g₂ s) t =
      temporalTopHatFilter τ g₁ t - temporalTopHatFilter τ g₂ t := by
  simp_rw [temporalTopHatFilter_eq_shifted_interval, intervalIntegral.integral_sub hg₁ hg₂,
    smul_sub]
/-- Real scalar homogeneity of `temporalTopHatFilter`. -/
theorem temporalTopHatFilter_smul (τ c : ℝ) (g : ℝ → E) (t : ℝ) :
    temporalTopHatFilter τ (fun s ↦ c • g s) t = c • temporalTopHatFilter τ g t := by
  rw [temporalTopHatFilter_apply, temporalTopHatFilter_apply, intervalIntegral.integral_smul,
    smul_comm]
private lemma temporalTopHatFilter_neg (τ : ℝ) (g : ℝ → E) (t : ℝ) :
    temporalTopHatFilter τ (fun s ↦ -g s) t = -temporalTopHatFilter τ g t := by
  rw [temporalTopHatFilter_apply, temporalTopHatFilter_apply, intervalIntegral.integral_neg,
    smul_neg]
/-- For $\tau \neq 0$ in a complete normed space, `temporalTopHatFilter` preserves constants. -/
theorem temporalTopHatFilter_const [CompleteSpace E] {τ : ℝ} (hτ : τ ≠ 0) (c : E) (t : ℝ) :
    temporalTopHatFilter τ (fun _ ↦ c) t = c := by
  rw [temporalTopHatFilter_apply, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ hτ, one_smul]
/-- Temporal shift commutation for `temporalTopHatFilter`. -/
theorem temporalTopHatFilter_translate (τ a : ℝ) (g : ℝ → E) (t : ℝ) :
    temporalTopHatFilter τ (fun s ↦ g (s + a)) t = temporalTopHatFilter τ g (t + a) := by
  rw [temporalTopHatFilter_apply, temporalTopHatFilter_apply,
    show (fun s ↦ g (t + s + a)) = fun s ↦ g (t + a + s) from funext fun s ↦ congrArg g (by ring)]

/-- Forward-Euler temporal difference $\partial_t^\tau g(t) = \tau^{-1}(g(t + \tau) - g(t))$. -/
def forwardTimeDiffOp (τ : ℝ) (g : ℝ → E) (t : ℝ) : E := τ⁻¹ • (g (t + τ) - g t)
theorem forwardTimeDiffOp_def (τ : ℝ) (g : ℝ → E) :
    forwardTimeDiffOp τ g = fun t ↦ τ⁻¹ • (g (t + τ) - g t) := rfl
@[simp, grind =] theorem forwardTimeDiffOp_apply (τ : ℝ) (g : ℝ → E) (t : ℝ) :
    forwardTimeDiffOp τ g t = τ⁻¹ • (g (t + τ) - g t) := rfl
/-- Additivity of `forwardTimeDiffOp`. -/
theorem forwardTimeDiffOp_add (τ : ℝ) (g₁ g₂ : ℝ → E) (t : ℝ) :
    forwardTimeDiffOp τ (fun s ↦ g₁ s + g₂ s) t =
      forwardTimeDiffOp τ g₁ t + forwardTimeDiffOp τ g₂ t := by
  rw [forwardTimeDiffOp_apply, forwardTimeDiffOp_apply, forwardTimeDiffOp_apply, ← smul_add,
    add_sub_add_comm]
/-- Subtractivity of `forwardTimeDiffOp`. -/
theorem forwardTimeDiffOp_sub (τ : ℝ) (g₁ g₂ : ℝ → E) (t : ℝ) :
    forwardTimeDiffOp τ (fun s ↦ g₁ s - g₂ s) t =
      forwardTimeDiffOp τ g₁ t - forwardTimeDiffOp τ g₂ t := by
  rw [forwardTimeDiffOp_apply, forwardTimeDiffOp_apply, forwardTimeDiffOp_apply, ← smul_sub,
    sub_sub_sub_comm]
/-- Real scalar homogeneity of `forwardTimeDiffOp`. -/
theorem forwardTimeDiffOp_smul (τ c : ℝ) (g : ℝ → E) (t : ℝ) :
    forwardTimeDiffOp τ (fun s ↦ c • g s) t = c • forwardTimeDiffOp τ g t := by
  rw [forwardTimeDiffOp_apply, forwardTimeDiffOp_apply, ← smul_sub, smul_comm]
/-- Constant functions lie in the kernel of `forwardTimeDiffOp`. -/
theorem forwardTimeDiffOp_const (τ : ℝ) (c : E) (t : ℝ) :
    forwardTimeDiffOp τ (fun _ ↦ c) t = 0 := by rw [forwardTimeDiffOp_apply, sub_self, smul_zero]
/-- Temporal shift commutation for `forwardTimeDiffOp`. -/
theorem forwardTimeDiffOp_translate (τ a : ℝ) (g : ℝ → E) (t : ℝ) :
    forwardTimeDiffOp τ (fun s ↦ g (s + a)) t = forwardTimeDiffOp τ g (t + a) := by
  rw [forwardTimeDiffOp_apply, forwardTimeDiffOp_apply, show t + τ + a = t + a + τ by ring]
/-- Affine exactness of `forwardTimeDiffOp` for nonzero step $\tau \neq 0$. -/
theorem forwardTimeDiffOp_affine {τ : ℝ} (hτ : τ ≠ 0) (m c : E) (t : ℝ) :
    forwardTimeDiffOp τ (fun s ↦ s • m + c) t = m := by
  rw [forwardTimeDiffOp_apply, add_sub_add_right_eq_sub, ← sub_smul, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ hτ, one_smul]

/-- Space–time top-hat filter $\overline{u}^{h, \tau}(x, t) = (\overline{(\cdot)}^\tau \circ
\overline{(\cdot)}^h) u (x, t)$. -/
def spaceTimeTopHatFilter (h τ : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) : E :=
  temporalTopHatFilter τ (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t
theorem spaceTimeTopHatFilter_def (h τ : ℝ) (u : ℝ → ℝ → E) : spaceTimeTopHatFilter h τ u =
    fun x t ↦ temporalTopHatFilter τ (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t := rfl
@[simp, grind =] theorem spaceTimeTopHatFilter_apply (h τ : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    spaceTimeTopHatFilter h τ u x t =
      temporalTopHatFilter τ (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t := rfl
/-- Real scalar homogeneity of `spaceTimeTopHatFilter`. -/
theorem spaceTimeTopHatFilter_smul (h τ c : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    spaceTimeTopHatFilter h τ (fun y s ↦ c • u y s) x t = c • spaceTimeTopHatFilter h τ u x t := by
  simp_rw [spaceTimeTopHatFilter_apply, spatialTopHatFilter_smul, temporalTopHatFilter_smul]
/-- For $h \neq 0$ and $\tau \neq 0$ in a complete normed space, `spaceTimeTopHatFilter` preserves
constants. -/
theorem spaceTimeTopHatFilter_const [CompleteSpace E] {h τ : ℝ} (hh : h ≠ 0) (hτ : τ ≠ 0)
    (c : E) (x t : ℝ) : spaceTimeTopHatFilter h τ (fun _ _ ↦ c) x t = c := by
  simp_rw [spaceTimeTopHatFilter_apply, spatialTopHatFilter_const hh, temporalTopHatFilter_const hτ]

end NormedSpaceOps

/-- Second-order midpoint exactness of `centralDiffOp` on quadratic polynomials for $h \neq 0$. -/
theorem centralDiffOp_quadratic {h : ℝ} (hh : h ≠ 0) (a b c x : ℝ) :
    centralDiffOp h (fun y ↦ a * y ^ 2 + b * y + c) x = 2 * a * x + b := by
  rw [centralDiffOp_apply, smul_eq_mul]; field_simp [hh]; ring

end FilterAndDiffOps

/-! ### Exact spatial, temporal, and space–time filter-swap and commutation identities -/

section FilterSwapAndCommutation
section CompleteSpaceIdentities
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Spatial filter-swap (pointwise FTC-2 form)**: if $w : \mathbb{R} \to E$ has derivative $w'$
on $\mathrm{uIcc}(x - h/2, x + h/2)$ and $w'$ is interval integrable, then
$\overline{w'}^h(x) = \partial_x^h w(x)$. -/
theorem spatialTopHatFilter_deriv_eq_centralDiffOp_of_hasDerivAt {h x : ℝ} {w w' : ℝ → E}
    (hderiv : ∀ y ∈ Set.uIcc (x - h / 2) (x + h / 2), HasDerivAt w (w' y) y)
    (hint : IntervalIntegrable w' volume (x - h / 2) (x + h / 2)) :
    spatialTopHatFilter h w' x = centralDiffOp h w x := by
  rw [spatialTopHatFilter_eq_centered_interval, centralDiffOp_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
/-- **Spatial filter-swap on $C^1$ intervals**: for $w$ that is $C^1$ on $\mathrm{uIcc}(x - h/2,
x + h/2)$, $\overline{\partial_x w}^h(x) = \partial_x^h w(x)$. -/
theorem spatialTopHatFilter_deriv_eq_centralDiffOp_of_contDiffOn {h x : ℝ} {w : ℝ → E}
    (hw : ContDiffOn ℝ 1 w (Set.uIcc (x - h / 2) (x + h / 2))) :
    spatialTopHatFilter h (deriv w) x = centralDiffOp h w x := by
  rw [spatialTopHatFilter_eq_centered_interval, centralDiffOp_apply,
    intervalIntegral.integral_deriv_of_contDiffOn_uIcc hw]
/-- **Spatial filter-swap for global $C^1$ functions**: for $w \in C^1(\mathbb{R}, E)$,
$\overline{\partial_x w}^h(x) = \partial_x^h w(x)$. -/
theorem spatialTopHatFilter_deriv_eq_centralDiffOp (h : ℝ) {w : ℝ → E} (hw : ContDiff ℝ 1 w)
    (x : ℝ) : spatialTopHatFilter h (deriv w) x = centralDiffOp h w x :=
  spatialTopHatFilter_deriv_eq_centralDiffOp_of_contDiffOn hw.contDiffOn
/-- **Operator-level spatial filter-swap**: on $C^1(\mathbb{R}, E)$,
$\overline{(\cdot)}^h \circ \partial_x = \partial_x^h$. -/
theorem spatialTopHatFilter_comp_deriv (h : ℝ) {w : ℝ → E} (hw : ContDiff ℝ 1 w) :
    spatialTopHatFilter h (deriv w) = centralDiffOp h w :=
  funext (spatialTopHatFilter_deriv_eq_centralDiffOp h hw)

/-- **Dual spatial filter-swap (FTC-1 form)**: for continuous $w : \mathbb{R} \to E$,
$\overline{w}^h$ has derivative $\partial_x^h w(x)$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_spatialTopHatFilter (h : ℝ) {w : ℝ → E} (hw : Continuous w) (x : ℝ) :
    HasDerivAt (spatialTopHatFilter h w) (centralDiffOp h w x) x := by
  let prim : ℝ → E := fun r ↦ ∫ y in (0 : ℝ)..r, w y
  have hprim : ∀ u : ℝ, HasDerivAt prim (w u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 u)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hcomp_r : HasDerivAt (prim ∘ fun z ↦ z + h / 2) (w (x + h / 2)) x :=
    ((hprim (x + h / 2)).scomp_of_eq x ((hasDerivAt_id' x).add_const (h / 2)) rfl).congr_deriv
      (one_smul ℝ _)
  have hcomp_l : HasDerivAt (prim ∘ fun z ↦ z - h / 2) (w (x - h / 2)) x :=
    ((hprim (x - h / 2)).scomp_of_eq x ((hasDerivAt_id' x).sub_const (h / 2)) rfl).congr_deriv
      (one_smul ℝ _)
  refine ((hcomp_r.sub hcomp_l).const_smul h⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, prim,
    spatialTopHatFilter_eq_centered_interval]
  rw [← intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable 0 (z + h / 2))
    (hw.intervalIntegrable 0 (z - h / 2))]
/-- Derivative of the spatial top-hat filter for continuous $w : \mathbb{R} \to E$:
$\partial_x(\overline{w}^h)(x) = \partial_x^h w(x)$. -/
theorem deriv_spatialTopHatFilter (h : ℝ) {w : ℝ → E} (hw : Continuous w) (x : ℝ) :
    deriv (spatialTopHatFilter h w) x = centralDiffOp h w x :=
  (hasDerivAt_spatialTopHatFilter h hw x).deriv

/-- **Temporal filter-swap (pointwise FTC-2 form)**: if $g : \mathbb{R} \to E$ has derivative $g'$
on $\mathrm{uIcc}(t, t + \tau)$ and $g'$ is interval integrable, then
$\overline{g'}^\tau(t) = \partial_t^\tau g(t)$. -/
theorem temporalTopHatFilter_deriv_eq_forwardTimeDiffOp_of_hasDerivAt {τ t : ℝ} {g g' : ℝ → E}
    (hderiv : ∀ s ∈ Set.uIcc t (t + τ), HasDerivAt g (g' s) s)
    (hint : IntervalIntegrable g' volume t (t + τ)) :
    temporalTopHatFilter τ g' t = forwardTimeDiffOp τ g t := by
  rw [temporalTopHatFilter_eq_shifted_interval, forwardTimeDiffOp_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
/-- **Temporal filter-swap on $C^1$ intervals**: for $g$ that is $C^1$ on $\mathrm{uIcc}(t,
t + \tau)$, $\overline{\partial_t g}^\tau(t) = \partial_t^\tau g(t)$. -/
theorem temporalTopHatFilter_deriv_eq_forwardTimeDiffOp_of_contDiffOn {τ t : ℝ} {g : ℝ → E}
    (hg : ContDiffOn ℝ 1 g (Set.uIcc t (t + τ))) :
    temporalTopHatFilter τ (deriv g) t = forwardTimeDiffOp τ g t := by
  rw [temporalTopHatFilter_eq_shifted_interval, forwardTimeDiffOp_apply,
    intervalIntegral.integral_deriv_of_contDiffOn_uIcc hg]
/-- **Temporal filter-swap for global $C^1$ functions**: for $g \in C^1(\mathbb{R}, E)$,
$\overline{\partial_t g}^\tau(t) = \partial_t^\tau g(t)$. -/
theorem temporalTopHatFilter_deriv_eq_forwardTimeDiffOp (τ : ℝ) {g : ℝ → E} (hg : ContDiff ℝ 1 g)
    (t : ℝ) : temporalTopHatFilter τ (deriv g) t = forwardTimeDiffOp τ g t :=
  temporalTopHatFilter_deriv_eq_forwardTimeDiffOp_of_contDiffOn hg.contDiffOn
/-- **Operator-level temporal filter-swap**: on $C^1(\mathbb{R}, E)$,
$\overline{(\cdot)}^\tau \circ \partial_t = \partial_t^\tau$. -/
theorem temporalTopHatFilter_comp_deriv (τ : ℝ) {g : ℝ → E} (hg : ContDiff ℝ 1 g) :
    temporalTopHatFilter τ (deriv g) = forwardTimeDiffOp τ g :=
  funext (temporalTopHatFilter_deriv_eq_forwardTimeDiffOp τ hg)

/-- **Dual temporal filter-swap (FTC-1 form)**: for continuous $g : \mathbb{R} \to E$,
$\overline{g}^\tau$ has derivative $\partial_t^\tau g(t)$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_temporalTopHatFilter (τ : ℝ) {g : ℝ → E} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (temporalTopHatFilter τ g) (forwardTimeDiffOp τ g t) t := by
  let prim : ℝ → E := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  have hprim : ∀ u : ℝ, HasDerivAt prim (g u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hcomp_r : HasDerivAt (prim ∘ fun r ↦ r + τ) (g (t + τ)) t :=
    ((hprim (t + τ)).scomp_of_eq t ((hasDerivAt_id' t).add_const τ) rfl).congr_deriv (one_smul ℝ _)
  refine ((hcomp_r.sub (hprim t)).const_smul τ⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, prim,
    temporalTopHatFilter_eq_shifted_interval]
  rw [← intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 (r + τ))
    (hg.intervalIntegrable 0 r)]
/-- Derivative of the temporal top-hat filter for continuous $g : \mathbb{R} \to E$:
$\partial_t(\overline{g}^\tau)(t) = \partial_t^\tau g(t)$. -/
theorem deriv_temporalTopHatFilter (τ : ℝ) {g : ℝ → E} (hg : Continuous g) (t : ℝ) :
    deriv (temporalTopHatFilter τ g) t = forwardTimeDiffOp τ g t :=
  (hasDerivAt_temporalTopHatFilter τ hg t).deriv

/-- **Leibniz differentiation under the spatial top-hat filter (local open-domain form)**: if
`Function.uncurry u` is $C^1$ on an open set $S \supseteq \mathrm{uIcc}(x - h/2, x + h/2) \times
\{t\}$, then $s \mapsto \overline{u(\cdot, s)}^h(x)$ has derivative
$\overline{\partial_t u(\cdot, t)}^h(x)$ at $t$. -/
theorem hasDerivAt_spatialTopHatFilter_time_of_contDiffOn {h x t : ℝ} {u : ℝ → ℝ → E}
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hsub : Set.uIcc (x - h / 2) (x + h / 2) ×ˢ {t} ⊆ S)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) S) :
    HasDerivAt (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x)
      (spatialTopHatFilter h (fun y ↦ deriv (u y) t) x) t := by
  obtain ⟨U, V, _, hV, hKU, htV, hUV⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton hS hsub
  let F : ℝ → ℝ → E := fun s y ↦ u y s
  have hF_c1 : ContDiffOn ℝ 1 F.uncurry (V ×ˢ Set.uIcc (x - h / 2) (x + h / 2)) := by
    have hcomp : F.uncurry = Function.uncurry u ∘ fun p : ℝ × ℝ ↦ (p.2, p.1) := funext fun _ ↦ rfl
    rw [hcomp]
    exact hu.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ hUV ⟨hKU hp.2, hp.1⟩
  have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hV.mem_nhds (htV rfl)) hF_c1).hasDerivAt
  have heval : (∫ y in (x - h / 2)..(x + h / 2), fderiv ℝ (fun s ↦ u y s) t) 1 =
      ∫ y in (x - h / 2)..(x + h / 2), deriv (u y) t :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ E).symm.toLinearIsometry.intervalIntegral_comp_comm
      (a := x - h / 2) (b := x + h / 2) (μ := volume) (fun y ↦ fderiv ℝ (fun s ↦ u y s) t)).symm
  rw [heval] at hfd
  refine ((hfd.const_smul h⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv
    (spatialTopHatFilter_eq_centered_interval h (fun y ↦ deriv (u y) t) x).symm
  exact spatialTopHatFilter_eq_centered_interval h (fun y ↦ u y s) x
/-- **Leibniz differentiation under the spatial top-hat filter (global $C^1$ form)**: for globally
$C^1$ `Function.uncurry u`, $s \mapsto \overline{u(\cdot, s)}^h(x)$ has derivative
$\overline{\partial_t u(\cdot, t)}^h(x)$ at $t$. -/
theorem hasDerivAt_spatialTopHatFilter_time (h : ℝ) {u : ℝ → ℝ → E}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x)
      (spatialTopHatFilter h (fun y ↦ deriv (u y) t) x) t :=
  hasDerivAt_spatialTopHatFilter_time_of_contDiffOn isOpen_univ (Set.subset_univ _) hu.contDiffOn
/-- Time derivative of the spatially filtered field on an open $C^1$ neighborhood of
$\mathrm{uIcc}(x - h/2, x + h/2) \times \{t\}$. -/
theorem deriv_spatialTopHatFilter_time_of_contDiffOn {h x t : ℝ} {u : ℝ → ℝ → E}
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hsub : Set.uIcc (x - h / 2) (x + h / 2) ×ˢ {t} ⊆ S)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) S) :
    deriv (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t =
      spatialTopHatFilter h (fun y ↦ deriv (u y) t) x :=
  (hasDerivAt_spatialTopHatFilter_time_of_contDiffOn hS hsub hu).deriv
/-- Time derivative of the spatially filtered field for globally $C^1$ space–time fields. -/
theorem deriv_spatialTopHatFilter_time (h : ℝ) {u : ℝ → ℝ → E}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x t : ℝ) :
    deriv (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t =
      spatialTopHatFilter h (fun y ↦ deriv (u y) t) x :=
  (hasDerivAt_spatialTopHatFilter_time h hu x t).deriv

end CompleteSpaceIdentities

section FubiniAndDifferenceCommutations
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Space–time Fubini commutation (local continuous form)**: if `Function.uncurry u` is
continuous on $\mathrm{uIcc}(x - h/2, x + h/2) \times \mathrm{uIcc}(t, t + \tau)$, then
$\overline{u}^{h, \tau}(x, t) = \overline{(\overline{u}^\tau)}^h(x, t)$. -/
theorem spaceTimeTopHatFilter_eq_spatial_temporal_of_continuousOn {h τ x t : ℝ} {u : ℝ → ℝ → E}
    (hu : ContinuousOn (Function.uncurry u)
      (Set.uIcc (x - h / 2) (x + h / 2) ×ˢ Set.uIcc t (t + τ))) :
    spaceTimeTopHatFilter h τ u x t =
      spatialTopHatFilter h (fun y ↦ temporalTopHatFilter τ (u y) t) x := by
  simp_rw [spaceTimeTopHatFilter_apply, temporalTopHatFilter_eq_shifted_interval,
    spatialTopHatFilter_eq_centered_interval, intervalIntegral.integral_smul]
  have hint : IntegrableOn (Function.uncurry u)
      (Set.uIoc (x - h / 2) (x + h / 2) ×ˢ Set.uIoc t (t + τ)) :=
    (hu.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [← MeasureTheory.intervalIntegral_intervalIntegral_swap hint, smul_comm]
/-- **Space–time Fubini commutation**: for jointly continuous `Function.uncurry u`,
$\overline{(\cdot)}^\tau \circ \overline{(\cdot)}^h = \overline{(\cdot)}^h \circ
\overline{(\cdot)}^\tau$. -/
theorem spaceTimeTopHatFilter_eq_spatial_temporal (h τ : ℝ) {u : ℝ → ℝ → E}
    (hu : Continuous (Function.uncurry u)) (x t : ℝ) :
    spaceTimeTopHatFilter h τ u x t =
      spatialTopHatFilter h (fun y ↦ temporalTopHatFilter τ (u y) t) x :=
  spaceTimeTopHatFilter_eq_spatial_temporal_of_continuousOn hu.continuousOn
/-- Commutation of `centralDiffOp` with `temporalTopHatFilter` when the two interface traces
$q(x \pm h/2, \cdot)$ are interval integrable over $(t, t + \tau)$. -/
theorem centralDiffOp_temporalTopHatFilter_comm (h τ : ℝ) {q : ℝ → ℝ → E} {x t : ℝ}
    (hq_pos : IntervalIntegrable (q (x + h / 2)) volume t (t + τ))
    (hq_neg : IntervalIntegrable (q (x - h / 2)) volume t (t + τ)) :
    centralDiffOp h (fun y ↦ temporalTopHatFilter τ (q y) t) x =
      temporalTopHatFilter τ (fun s ↦ centralDiffOp h (fun y ↦ q y s) x) t := by
  simp_rw [centralDiffOp_apply]
  rw [← temporalTopHatFilter_sub τ hq_pos hq_neg, ← temporalTopHatFilter_smul]

end FubiniAndDifferenceCommutations
end FilterSwapAndCommutation

/-! ### Classical flux-balance laws and filtered conservation equations -/

section FilteredConservationLaws

/-- Pointwise classical flux-balance law $\partial_t u(x, t) + \partial_x q(x, t) = 0$ on
$\Omega \times I \subseteq \mathbb{R} \times \mathbb{R}$. -/
def IsClassicalFluxBalanceOn (u q : ℝ → ℝ → ℝ) (Ω I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (u x) t ∧ DifferentiableAt ℝ (fun y ↦ q y t) x ∧
    deriv (u x) t + deriv (fun y ↦ q y t) x = 0
@[grind =] theorem isClassicalFluxBalanceOn_iff {u q : ℝ → ℝ → ℝ} {Ω I : Set ℝ} :
    IsClassicalFluxBalanceOn u q Ω I ↔ ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (u x) t ∧ DifferentiableAt ℝ (fun y ↦ q y t) x ∧
        deriv (u x) t + deriv (fun y ↦ q y t) x = 0 := Iff.rfl

/-- Viscous Burgers total flux operator $f_{\mathrm{VB}}(w)(x) = w(x)^2 / 2 - \nu\,w'(x)$. -/
def viscousBurgersFluxOp (ν : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := (w x) ^ 2 / 2 - ν * deriv w x
theorem viscousBurgersFluxOp_def (ν : ℝ) (w : ℝ → ℝ) :
    viscousBurgersFluxOp ν w = fun x ↦ (w x) ^ 2 / 2 - ν * deriv w x := rfl
@[simp, grind =] theorem viscousBurgersFluxOp_apply (ν : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    viscousBurgersFluxOp ν w x = (w x) ^ 2 / 2 - ν * deriv w x := rfl

private lemma hasDerivAt_viscousBurgersFluxOp (ν : ℝ) {w : ℝ → ℝ} {x : ℝ}
    (hw : DifferentiableAt ℝ w x) (hdw : DifferentiableAt ℝ (deriv w) x) :
    HasDerivAt (viscousBurgersFluxOp ν w) (w x * deriv w x - ν * deriv (deriv w) x) x := by
  have heq : (fun y ↦ (w y) ^ 2 / 2) = fun y ↦ (w y * w y) / 2 := funext fun y ↦ by rw [sq]
  have hsq : HasDerivAt (fun y ↦ (w y) ^ 2 / 2) (w x * deriv w x) x := by
    rw [heq]; exact ((hw.hasDerivAt.mul hw.hasDerivAt).div_const 2).congr_deriv (by ring)
  exact hsq.sub (hdw.hasDerivAt.const_mul ν)

/-- Every `TauCeti.PDE.IsClassicalConservationSolution` satisfies `IsClassicalFluxBalanceOn` with
flux $q(x, t) = f(u(x, t))$. -/
theorem isClassicalFluxBalanceOn_of_conservationSolution {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : TauCeti.PDE.IsClassicalConservationSolution f I Ω (fun p ↦ u p.2 p.1)) :
    IsClassicalFluxBalanceOn u (fun x t ↦ f (u x t)) Ω I := by
  rw [TauCeti.PDE.isClassicalConservationSolution_iff] at hsol
  exact fun x hx t ht ↦ hsol t ht x hx
/-- Every `TauCeti.PDE.IsClassicalViscousBurgersOn` solution satisfies `IsClassicalFluxBalanceOn`
with flux $q(x, t) = \mathrm{viscousBurgersFluxOp}\;\nu\;(u(\cdot, t))\;x$. -/
theorem isClassicalFluxBalanceOn_of_viscousBurgers {ν : ℝ} {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hsol : TauCeti.PDE.IsClassicalViscousBurgersOn ν u Ω I) :
    IsClassicalFluxBalanceOn u (fun x t ↦ viscousBurgersFluxOp ν (fun y ↦ u y t) x) Ω I := by
  rw [TauCeti.PDE.isClassicalViscousBurgersOn_iff] at hsol
  intro x hx t ht
  obtain ⟨hux, huxx, hut, hres⟩ := hsol.2 x hx t ht
  have hflux := hasDerivAt_viscousBurgersFluxOp ν hux huxx
  refine ⟨hut, hflux.differentiableAt, ?_⟩
  change deriv (fun s ↦ u x s) t + deriv (viscousBurgersFluxOp ν (fun y ↦ u y t)) x = 0
  rw [hflux.deriv]; rw [TauCeti.PDE.viscousBurgersResidual_apply] at hres; linarith

private lemma contDiffOn_uncurry_viscousBurgersFluxOp (ν : ℝ) {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hu : ContDiffOn ℝ 2 (Function.uncurry u) S) :
    ContDiffOn ℝ 1 (Function.uncurry fun x t ↦ viscousBurgersFluxOp ν (fun y ↦ u y t) x) S := by
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) S := hu.of_le (by norm_num)
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hux_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ev10 (fderiv ℝ (Function.uncurry u) p)) S :=
    ev10.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen hS (by norm_num))
  have hux_eq : Set.EqOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1)
      (fun p : ℝ × ℝ ↦ ev10 (fderiv ℝ (Function.uncurry u) p)) S := fun ⟨x, t⟩ hp ↦ by
    have hdiff : DifferentiableAt ℝ (Function.uncurry u) (x, t) :=
      ((hu1 (x, t) hp).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hemb : HasFDerivAt (fun y : ℝ ↦ (y, t)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact (hdiff.hasFDerivAt.comp x hemb).hasDerivAt.deriv
  exact ((hu1.pow 2).div_const 2).sub (contDiffOn_const.mul (hux_c1.congr hux_eq))

/-- **Spatially filtered flux-balance law (local open-domain form)**: if $(u, q)$ satisfies
$\partial_t u + \partial_x q = 0$ on $\Omega \times I$ with $\mathrm{uIcc}(x - h/2, x + h/2)
\subseteq \Omega$ and $t \in I$, `Function.uncurry u` is $C^1$ on an open set $S \supseteq
\mathrm{uIcc}(x - h/2, x + h/2) \times \{t\}$, and $q(\cdot, t)$ is $C^1$ on $\mathrm{uIcc}(x -
h/2, x + h/2)$, then $\partial_t \bar{u}^h(x, t) + \partial_x^h q(\cdot, t)(x) = 0$. -/
theorem spatialFiltered_fluxBalance_eq_zero_of_contDiffOn {u q : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    {S : Set (ℝ × ℝ)} {h x t : ℝ} (hbal : IsClassicalFluxBalanceOn u q Ω I)
    (hΩ : Set.uIcc (x - h / 2) (x + h / 2) ⊆ Ω) (ht : t ∈ I)
    (hS : IsOpen S) (hsub : Set.uIcc (x - h / 2) (x + h / 2) ×ˢ {t} ⊆ S)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) S)
    (hq : ContDiffOn ℝ 1 (fun y ↦ q y t) (Set.uIcc (x - h / 2) (x + h / 2))) :
    deriv (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t +
      centralDiffOp h (fun y ↦ q y t) x = 0 := by
  rw [deriv_spatialTopHatFilter_time_of_contDiffOn hS hsub hu,
    ← spatialTopHatFilter_deriv_eq_centralDiffOp_of_contDiffOn hq,
    spatialTopHatFilter_eq_centered_interval, spatialTopHatFilter_eq_centered_interval]
  have hcongr : ∫ y in (x - h / 2)..(x + h / 2), deriv (fun z ↦ q z t) y =
      ∫ y in (x - h / 2)..(x + h / 2), -deriv (u y) t :=
    intervalIntegral.integral_congr fun y hy ↦ by linarith [(hbal y (hΩ hy) t ht).2.2]
  rw [hcongr, intervalIntegral.integral_neg, smul_neg, add_neg_cancel]
/-- **Spatially filtered flux-balance law (global $C^1$ form)**: for globally $C^1$
`Function.uncurry u` and spatially $C^1$ $q(\cdot, t)$ solving $\partial_t u + \partial_x q = 0$
on $\Omega \times I$ with $\mathrm{uIcc}(x - h/2, x + h/2) \subseteq \Omega$ and $t \in I$,
$\partial_t \bar{u}^h(x, t) + \partial_x^h q(\cdot, t)(x) = 0$. -/
theorem spatialFiltered_fluxBalance_eq_zero {u q : ℝ → ℝ → ℝ} {Ω I : Set ℝ} {h x t : ℝ}
    (hbal : IsClassicalFluxBalanceOn u q Ω I) (hΩ : Set.uIcc (x - h / 2) (x + h / 2) ⊆ Ω)
    (ht : t ∈ I) (hu : ContDiff ℝ 1 (Function.uncurry u)) (hq : ContDiff ℝ 1 (fun y ↦ q y t)) :
    deriv (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t +
      centralDiffOp h (fun y ↦ q y t) x = 0 :=
  spatialFiltered_fluxBalance_eq_zero_of_contDiffOn hbal hΩ ht isOpen_univ (Set.subset_univ _)
    hu.contDiffOn hq.contDiffOn
/-- **Spatially filtered scalar conservation law**: for a $C^1$ flux $f$ and a classical
conservation solution $u$ on $I \times \Omega$ ($\mathrm{uIcc}(x - h/2, x + h/2) \subseteq \Omega$,
$t \in I$) that is $C^1$ on an open set $S \supseteq \mathrm{uIcc}(x - h/2, x + h/2) \times \{t\}$,
$\partial_t \bar{u}^h(x, t) + \partial_x^h(f(u(\cdot, t)))(x) = 0$. -/
theorem spatialFiltered_conservationLaw_eq_zero {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {I Ω : Set ℝ}
    {S : Set (ℝ × ℝ)} {h x t : ℝ}
    (hsol : TauCeti.PDE.IsClassicalConservationSolution f I Ω (fun p ↦ u p.2 p.1))
    (hΩ : Set.uIcc (x - h / 2) (x + h / 2) ⊆ Ω) (ht : t ∈ I)
    (hS : IsOpen S) (hsub : Set.uIcc (x - h / 2) (x + h / 2) ×ˢ {t} ⊆ S)
    (hf : ContDiff ℝ 1 f) (hu : ContDiffOn ℝ 1 (Function.uncurry u) S) :
    deriv (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t +
      centralDiffOp h (fun y ↦ f (u y t)) x = 0 :=
  spatialFiltered_fluxBalance_eq_zero_of_contDiffOn
    (isClassicalFluxBalanceOn_of_conservationSolution hsol) hΩ ht hS hsub hu
    (hf.comp_contDiffOn
      (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy ↦ hsub ⟨hy, rfl⟩))
/-- **Spatially filtered viscous Burgers law**: for a classical viscous Burgers solution $u$ on
$\Omega \times I$ ($\mathrm{uIcc}(x - h/2, x + h/2) \subseteq \Omega$, $t \in I$) that is $C^2$ on
an open set $S \supseteq \mathrm{uIcc}(x - h/2, x + h/2) \times \{t\}$,
$\partial_t \bar{u}^h(x, t) + \partial_x^h(u(\cdot, t)^2 / 2 - \nu\,\partial_x u(\cdot, t))(x) =
0$. -/
theorem spatialFiltered_viscousBurgers_eq_zero {ν : ℝ} {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    {S : Set (ℝ × ℝ)} {h x t : ℝ} (hsol : TauCeti.PDE.IsClassicalViscousBurgersOn ν u Ω I)
    (hΩ : Set.uIcc (x - h / 2) (x + h / 2) ⊆ Ω) (ht : t ∈ I)
    (hS : IsOpen S) (hsub : Set.uIcc (x - h / 2) (x + h / 2) ×ˢ {t} ⊆ S)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) S) :
    deriv (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t +
      centralDiffOp h (viscousBurgersFluxOp ν (fun y ↦ u y t)) x = 0 :=
  spatialFiltered_fluxBalance_eq_zero_of_contDiffOn
    (isClassicalFluxBalanceOn_of_viscousBurgers hsol) hΩ ht hS hsub (hu.of_le (by norm_num))
    ((contDiffOn_uncurry_viscousBurgersFluxOp ν hS hu).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy ↦ hsub ⟨hy, rfl⟩)

/-- **Space–time filtered flux-balance law (local open-domain form)**: if $(u, q)$ satisfies
$\partial_t u + \partial_x q = 0$ on $\Omega \times I$ containing $\mathrm{uIcc}(x - h/2, x + h/2)
\times \mathrm{uIcc}(t, t + \tau)$ and $(u, q)$ are $C^1$ on an open set $S$ containing that cell,
then $\partial_t^\tau \bar{u}^h(x, t) + \partial_x^h \overline{q}^\tau(x, t) = 0$. -/
theorem spaceTimeFiltered_fluxBalance_eq_zero_of_contDiffOn {u q : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    {S : Set (ℝ × ℝ)} {h τ x t : ℝ} (hbal : IsClassicalFluxBalanceOn u q Ω I)
    (hΩ : Set.uIcc (x - h / 2) (x + h / 2) ⊆ Ω) (hI : Set.uIcc t (t + τ) ⊆ I)
    (hS : IsOpen S) (hsub : Set.uIcc (x - h / 2) (x + h / 2) ×ˢ Set.uIcc t (t + τ) ⊆ S)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) S) (hq : ContDiffOn ℝ 1 (Function.uncurry q) S) :
    forwardTimeDiffOp τ (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t +
      centralDiffOp h (fun y ↦ temporalTopHatFilter τ (q y) t) x = 0 := by
  let G : ℝ → ℝ := fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x
  let D : ℝ → ℝ := fun s ↦ -centralDiffOp h (fun y ↦ q y s) x
  have hGD : ∀ s ∈ Set.uIcc t (t + τ), HasDerivAt G (D s) s := fun s hs ↦ by
    have hsub_s : Set.uIcc (x - h / 2) (x + h / 2) ×ˢ {s} ⊆ S :=
      fun p hp ↦ hsub ⟨hp.1, hp.2 ▸ hs⟩
    have hqs : ContDiffOn ℝ 1 (fun y ↦ q y s) (Set.uIcc (x - h / 2) (x + h / 2)) :=
      hq.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy ↦ hsub ⟨hy, hs⟩
    have hd := hasDerivAt_spatialTopHatFilter_time_of_contDiffOn hS hsub_s hu
    have hsp := spatialFiltered_fluxBalance_eq_zero_of_contDiffOn hbal hΩ (hI hs) hS hsub_s hu hqs
    rw [hd.deriv] at hsp
    exact hd.congr_deriv (eq_neg_of_add_eq_zero_left hsp)
  have hq_pos_cont : ContinuousOn (q (x + h / 2)) (Set.uIcc t (t + τ)) :=
    hq.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ hsub ⟨Set.right_mem_uIcc, hs⟩
  have hq_neg_cont : ContinuousOn (q (x - h / 2)) (Set.uIcc t (t + τ)) :=
    hq.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ hsub ⟨Set.left_mem_uIcc, hs⟩
  have hD_cont : ContinuousOn D (Set.uIcc t (t + τ)) :=
    ((hq_pos_cont.sub hq_neg_cont).const_smul h⁻¹).neg
  have htime := temporalTopHatFilter_deriv_eq_forwardTimeDiffOp_of_hasDerivAt hGD
    hD_cont.intervalIntegrable
  have hcomm := centralDiffOp_temporalTopHatFilter_comm h τ
    hq_pos_cont.intervalIntegrable hq_neg_cont.intervalIntegrable
  change forwardTimeDiffOp τ G t + centralDiffOp h (fun y ↦ temporalTopHatFilter τ (q y) t) x = 0
  rw [← htime, hcomm, temporalTopHatFilter_neg, neg_add_cancel]
/-- **Space–time filtered flux-balance law (global $C^1$ form)**: for globally $C^1$ space–time
fields $(u, q)$ solving $\partial_t u + \partial_x q = 0$ on $\Omega \times I$ containing
$\mathrm{uIcc}(x - h/2, x + h/2) \times \mathrm{uIcc}(t, t + \tau)$,
$\partial_t^\tau \bar{u}^h(x, t) + \partial_x^h \overline{q}^\tau(x, t) = 0$. -/
theorem spaceTimeFiltered_fluxBalance_eq_zero {u q : ℝ → ℝ → ℝ} {Ω I : Set ℝ} {h τ x t : ℝ}
    (hbal : IsClassicalFluxBalanceOn u q Ω I)
    (hΩ : Set.uIcc (x - h / 2) (x + h / 2) ⊆ Ω) (hI : Set.uIcc t (t + τ) ⊆ I)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hq : ContDiff ℝ 1 (Function.uncurry q)) :
    forwardTimeDiffOp τ (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t +
      centralDiffOp h (fun y ↦ temporalTopHatFilter τ (q y) t) x = 0 :=
  spaceTimeFiltered_fluxBalance_eq_zero_of_contDiffOn hbal hΩ hI isOpen_univ (Set.subset_univ _)
    hu.contDiffOn hq.contDiffOn
/-- **Space–time filtered scalar conservation law**: for a $C^1$ flux $f$ and classical
conservation solution $u$ on $I \times \Omega$ ($\mathrm{uIcc}(x - h/2, x + h/2) \subseteq \Omega$,
$\mathrm{uIcc}(t, t + \tau) \subseteq I$) that is $C^1$ on an open set $S$ containing that cell,
$\partial_t^\tau \bar{u}^h(x, t) + \partial_x^h \overline{f(u)}^\tau(x, t) = 0$. -/
theorem spaceTimeFiltered_conservationLaw_eq_zero {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {I Ω : Set ℝ}
    {S : Set (ℝ × ℝ)} {h τ x t : ℝ}
    (hsol : TauCeti.PDE.IsClassicalConservationSolution f I Ω (fun p ↦ u p.2 p.1))
    (hΩ : Set.uIcc (x - h / 2) (x + h / 2) ⊆ Ω) (hI : Set.uIcc t (t + τ) ⊆ I)
    (hS : IsOpen S) (hsub : Set.uIcc (x - h / 2) (x + h / 2) ×ˢ Set.uIcc t (t + τ) ⊆ S)
    (hf : ContDiff ℝ 1 f) (hu : ContDiffOn ℝ 1 (Function.uncurry u) S) :
    forwardTimeDiffOp τ (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t +
      centralDiffOp h (fun y ↦ temporalTopHatFilter τ (fun s ↦ f (u y s)) t) x = 0 :=
  spaceTimeFiltered_fluxBalance_eq_zero_of_contDiffOn
    (isClassicalFluxBalanceOn_of_conservationSolution hsol) hΩ hI hS hsub hu (hf.comp_contDiffOn hu)
/-- **Space–time filtered viscous Burgers law**: for a classical viscous Burgers solution $u$ on
$\Omega \times I$ ($\mathrm{uIcc}(x - h/2, x + h/2) \subseteq \Omega$, $\mathrm{uIcc}(t, t + \tau)
\subseteq I$) that is $C^2$ on an open set $S$ containing that cell,
$\partial_t^\tau \bar{u}^h(x, t) + \partial_x^h \overline{(u^2 / 2 - \nu\,\partial_x u)}^\tau(x, t)
= 0$. -/
theorem spaceTimeFiltered_viscousBurgers_eq_zero {ν : ℝ} {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    {S : Set (ℝ × ℝ)} {h τ x t : ℝ} (hsol : TauCeti.PDE.IsClassicalViscousBurgersOn ν u Ω I)
    (hΩ : Set.uIcc (x - h / 2) (x + h / 2) ⊆ Ω) (hI : Set.uIcc t (t + τ) ⊆ I)
    (hS : IsOpen S) (hsub : Set.uIcc (x - h / 2) (x + h / 2) ×ˢ Set.uIcc t (t + τ) ⊆ S)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) S) :
    forwardTimeDiffOp τ (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t +
      centralDiffOp h (fun y ↦ temporalTopHatFilter τ
        (fun s ↦ viscousBurgersFluxOp ν (fun z ↦ u z s) y) t) x = 0 :=
  spaceTimeFiltered_fluxBalance_eq_zero_of_contDiffOn
    (isClassicalFluxBalanceOn_of_viscousBurgers hsol) hΩ hI hS hsub (hu.of_le (by norm_num))
    (contDiffOn_uncurry_viscousBurgersFluxOp ν hS hu)

end FilteredConservationLaws

/-! ### Fully discrete forward-Euler finite-volume scheme and zero-residual target reproduction -/

section DiscreteForwardEulerScheme

/-- Step-aware closed numerical flux $f^{h, \tau}(v)(x) = f^h(v)(x) + m^{h, \tau}(v)(x)$ augmenting
a grid-compatible flux $f^h$ with a space–time closure $m^{h, \tau}$. -/
def stepAwareNumFlux (fNum mClosure : (ℝ → ℝ) → (ℝ → ℝ)) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  fNum v x + mClosure v x
theorem stepAwareNumFlux_def (fNum mClosure : (ℝ → ℝ) → (ℝ → ℝ)) :
    stepAwareNumFlux fNum mClosure = fun v x ↦ fNum v x + mClosure v x := rfl
@[simp, grind =] theorem stepAwareNumFlux_apply (fNum mClosure : (ℝ → ℝ) → (ℝ → ℝ)) (v : ℝ → ℝ)
    (x : ℝ) : stepAwareNumFlux fNum mClosure v x = fNum v x + mClosure v x := rfl

/-- Single forward-Euler conservative finite-volume step
$v_i^{n+1} = v_i^n - (\tau / h)(F_i - F_{i - 1})$. -/
def forwardEulerFVStep (h τ : ℝ) (faceFlux : ℤ → ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  v i - (τ / h) * (faceFlux i - faceFlux (i - 1))
theorem forwardEulerFVStep_def (h τ : ℝ) (faceFlux v : ℤ → ℝ) :
    forwardEulerFVStep h τ faceFlux v =
      fun i ↦ v i - (τ / h) * (faceFlux i - faceFlux (i - 1)) := rfl
@[simp, grind =] theorem forwardEulerFVStep_apply (h τ : ℝ) (faceFlux v : ℤ → ℝ) (i : ℤ) :
    forwardEulerFVStep h τ faceFlux v i = v i - (τ / h) * (faceFlux i - faceFlux (i - 1)) := rfl
/-- Bridge connecting `forwardEulerFVStep` to `FiniteVolume.conservativeUpdate`. -/
theorem forwardEulerFVStep_eq_conservativeUpdate (h τ : ℝ) (faceFlux v : ℤ → ℝ) (i : ℤ) :
    forwardEulerFVStep h τ faceFlux v i = FiniteVolume.conservativeUpdate τ h v faceFlux i := by
  rw [forwardEulerFVStep_apply, FiniteVolume.conservativeUpdate_def, smul_eq_mul]

/-- Multi-step rollout of `forwardEulerFVStep` driven by interface fluxes `faceFluxSeq : ℕ → ℤ → ℝ`
from initial cell averages `v₀ : ℤ → ℝ`. -/
def forwardEulerFVRollout (h τ : ℝ) (faceFluxSeq : ℕ → ℤ → ℝ) (v₀ : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => v₀
  | n + 1 => forwardEulerFVStep h τ (faceFluxSeq n) (forwardEulerFVRollout h τ faceFluxSeq v₀ n)
@[simp, grind =] theorem forwardEulerFVRollout_zero (h τ : ℝ) (faceFluxSeq : ℕ → ℤ → ℝ)
    (v₀ : ℤ → ℝ) : forwardEulerFVRollout h τ faceFluxSeq v₀ 0 = v₀ := rfl
@[simp, grind =] theorem forwardEulerFVRollout_succ (h τ : ℝ) (faceFluxSeq : ℕ → ℤ → ℝ)
    (v₀ : ℤ → ℝ) (n : ℕ) : forwardEulerFVRollout h τ faceFluxSeq v₀ (n + 1) =
      forwardEulerFVStep h τ (faceFluxSeq n) (forwardEulerFVRollout h τ faceFluxSeq v₀ n) := rfl

/-- **Single-step exact target-flux reproduction**: on an open product domain $\Omega \times I$
containing cell $i$ and step $[t, t + \tau]$ ($\tau \neq 0$) where $(u, q)$ are $C^1$ and solve
$\partial_t u + \partial_x q = 0$, one forward-Euler step from $v_i = \bar{u}^h(x_i, t)$ driven by
$F_j = \overline{q(x_{j + 1/2}, \cdot)}^\tau(t)$ equals $\bar{u}^h(x_i, t + \tau)$. -/
theorem forwardEulerFVStep_exact_target_flux {u q : ℝ → ℝ → ℝ} {Ω I : Set ℝ} {h τ t : ℝ}
    {faceFlux v : ℤ → ℝ} {i : ℤ} (hbal : IsClassicalFluxBalanceOn u q Ω I)
    (hΩ_open : IsOpen Ω) (hI_open : IsOpen I)
    (hcell : Set.uIcc (FiniteVolume.cellLeftEdge h i) (FiniteVolume.cellRightEdge h i) ⊆ Ω)
    (hstep : Set.uIcc t (t + τ) ⊆ I)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 1 (Function.uncurry q) (Ω ×ˢ I)) (hτ : τ ≠ 0)
    (hv : v i = spatialTopHatFilter h (fun y ↦ u y t) (FiniteVolume.cellCenter h i))
    (hflux_r : faceFlux i = temporalTopHatFilter τ (q (FiniteVolume.cellRightEdge h i)) t)
    (hflux_l : faceFlux (i - 1) =
      temporalTopHatFilter τ (q (FiniteVolume.cellRightEdge h (i - 1))) t) :
    forwardEulerFVStep h τ faceFlux v i =
      spatialTopHatFilter h (fun y ↦ u y (t + τ)) (FiniteVolume.cellCenter h i) := by
  have hleft_eq : FiniteVolume.cellCenter h i - h / 2 = FiniteVolume.cellLeftEdge h i := by
    rw [FiniteVolume.cellCenter_def, FiniteVolume.cellLeftEdge_def]; ring
  have hright_eq : FiniteVolume.cellCenter h i + h / 2 = FiniteVolume.cellRightEdge h i := by
    rw [FiniteVolume.cellCenter_def, FiniteVolume.cellRightEdge_def]; ring
  have hΩ_sub : Set.uIcc (FiniteVolume.cellCenter h i - h / 2)
      (FiniteVolume.cellCenter h i + h / 2) ⊆ Ω := by rwa [hleft_eq, hright_eq]
  have hst := spaceTimeFiltered_fluxBalance_eq_zero_of_contDiffOn hbal hΩ_sub hstep
    (hΩ_open.prod hI_open) (Set.prod_mono hΩ_sub hstep) hu hq
  rw [forwardTimeDiffOp_apply,
    centralDiffOp_cellCenter_eq_cellRightEdge h (fun y ↦ temporalTopHatFilter τ (q y) t) i,
    smul_eq_mul, smul_eq_mul] at hst
  rw [forwardEulerFVStep_apply, hv, hflux_r, hflux_l, div_eq_mul_inv]
  have hmul : τ * (τ⁻¹ * (spatialTopHatFilter h (fun y ↦ u y (t + τ)) (FiniteVolume.cellCenter h i)
      - spatialTopHatFilter h (fun y ↦ u y t) (FiniteVolume.cellCenter h i)) +
      h⁻¹ * (temporalTopHatFilter τ (q (FiniteVolume.cellRightEdge h i)) t -
        temporalTopHatFilter τ (q (FiniteVolume.cellRightEdge h (i - 1))) t)) = 0 := by
    rw [hst, mul_zero]
  have htau_inv : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ
  linear_combination -hmul +
    (spatialTopHatFilter h (fun y ↦ u y (t + τ)) (FiniteVolume.cellCenter h i) -
      spatialTopHatFilter h (fun y ↦ u y t) (FiniteVolume.cellCenter h i)) * htau_inv

/-- **Multi-step exact target-flux rollout reproduction**: on an open product domain $\Omega \times
I$ containing cell $i$ and $\mathrm{uIcc}(t_0, t_0 + N\tau)$ ($\tau \neq 0$) where $(u, q)$ are
$C^1$ and solve $\partial_t u + \partial_x q = 0$, the forward-Euler rollout initialized with
$v_i^0 = \bar{u}^h(x_i, t_0)$ and driven at each step $m < N$ by
$F_j^m = \overline{q(x_{j + 1/2}, \cdot)}^\tau(t_0 + m \tau)$ equals $\bar{u}^h(x_i, t_0 + n \tau)$
for all $n \le N$. -/
theorem forwardEulerFVRollout_exact_target_flux {u q : ℝ → ℝ → ℝ} {Ω I : Set ℝ} {h τ t₀ : ℝ}
    {faceFluxSeq : ℕ → ℤ → ℝ} {v₀ : ℤ → ℝ} {N : ℕ} {i : ℤ}
    (hbal : IsClassicalFluxBalanceOn u q Ω I) (hΩ_open : IsOpen Ω) (hI_open : IsOpen I)
    (hcell : Set.uIcc (FiniteVolume.cellLeftEdge h i) (FiniteVolume.cellRightEdge h i) ⊆ Ω)
    (hI_sub : Set.uIcc t₀ (t₀ + (N : ℝ) * τ) ⊆ I)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 1 (Function.uncurry q) (Ω ×ˢ I)) (hτ : τ ≠ 0)
    (hv₀ : v₀ i = spatialTopHatFilter h (fun y ↦ u y t₀) (FiniteVolume.cellCenter h i))
    (hflux : ∀ m < N, ∀ j : ℤ, faceFluxSeq m j =
      temporalTopHatFilter τ (q (FiniteVolume.cellRightEdge h j)) (t₀ + (m : ℝ) * τ))
    {n : ℕ} (hn : n ≤ N) :
    forwardEulerFVRollout h τ faceFluxSeq v₀ n i =
      spatialTopHatFilter h (fun y ↦ u y (t₀ + (n : ℝ) * τ)) (FiniteVolume.cellCenter h i) := by
  induction n with
  | zero => simp [hv₀]
  | succ m ihm =>
    have hm_lt : m < N := Nat.lt_of_succ_le hn
    have hstep_sub : Set.uIcc (t₀ + (m : ℝ) * τ) (t₀ + (m : ℝ) * τ + τ) ⊆ I := by
      refine Subset.trans ?_ hI_sub
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm1N : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
      rcases le_total 0 τ with hτ0 | hτ0
      · rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by nlinarith)]
        exact Set.Icc_subset_Icc (by nlinarith) (by nlinarith)
      · rw [Set.uIcc_of_ge (by linarith), Set.uIcc_of_ge (by nlinarith)]
        exact Set.Icc_subset_Icc (by nlinarith) (by nlinarith)
    rw [forwardEulerFVRollout_succ,
      forwardEulerFVStep_exact_target_flux hbal hΩ_open hI_open hcell hstep_sub hu hq hτ
        (ihm hm_lt.le) (hflux m hm_lt i) (hflux m hm_lt (i - 1)),
      Nat.cast_add, Nat.cast_one]
    ring_nf

end DiscreteForwardEulerScheme

/-! ### Non-degenerate Wood viscous Burgers witness (`α = 2`, `ν = 5 × 10⁻⁴`) -/

section WoodViscousBurgersWitness

/-- Joint $C^\infty$ smoothness of `TauCeti.PDE.woodBurgersSol α ν` on $\mathbb{R} \times (0,
\infty)$ for $\alpha > 1$ and $\nu \ge 0$. -/
theorem contDiffOn_uncurry_woodBurgersSol {α ν : ℝ} (hα : 1 < α) (hν : 0 ≤ ν) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (TauCeti.PDE.woodBurgersSol α ν))
      (Set.univ ×ˢ Set.Ioi 0) := by
  have heq : Function.uncurry (TauCeti.PDE.woodBurgersSol α ν) = fun p : ℝ × ℝ ↦
      (2 * ν * Real.pi * Real.exp (-ν * Real.pi ^ 2 * p.2) * Real.sin (Real.pi * p.1)) /
        TauCeti.PDE.woodHeatPotential α ν p.1 p.2 :=
    funext fun ⟨x, t⟩ ↦ TauCeti.PDE.woodBurgersSol_eq α ν x t
  rw [heq]
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
      2 * ν * Real.pi * Real.exp (-ν * Real.pi ^ 2 * p.2) * Real.sin (Real.pi * p.1)) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  exact hnum.contDiffOn.div (TauCeti.PDE.contDiff_woodHeatPotential α ν).contDiffOn
    fun ⟨_, t⟩ hp ↦ TauCeti.PDE.woodHeatPotential_ne_zero hα hν (le_of_lt hp.2)

/-- Non-constancy of Wood's exact viscous Burgers solution `TauCeti.PDE.woodBurgersSol 2
(5 / 10000)` on every positive-time spatial slice $t > 0$. -/
theorem woodBurgersSol_experiment_nonconst {t : ℝ} (ht : 0 < t) :
    ¬ ∃ c : ℝ, ∀ x : ℝ, TauCeti.PDE.woodBurgersSol 2 (5 / 10000) x t = c := by
  rintro ⟨c, hc⟩
  have h0 : c = 0 := by rw [← hc 0, TauCeti.PDE.woodBurgersSol_zero_left]
  have hhalf : 0 < TauCeti.PDE.woodBurgersSol 2 (5 / 10000) (1 / 2) t := by
    rw [TauCeti.PDE.woodBurgersSol_eq, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one]
    have hden : 0 < TauCeti.PDE.woodHeatPotential 2 (5 / 10000) (1 / 2) t :=
      TauCeti.PDE.woodHeatPotential_pos one_lt_two (by norm_num) ht.le
    have hexp : 0 < Real.exp (-(5 / 10000 : ℝ) * Real.pi ^ 2 * t) := Real.exp_pos _
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  linarith [hc (1 / 2)]

/-- Wood's non-constant viscous Burgers solution (`α = 2`, `ν = 5 / 10000`) satisfies the exact
spatially filtered viscous Burgers equation on $\mathbb{R} \times (0, \infty)$. -/
theorem spatialFiltered_viscousBurgers_woodBurgersSol_eq_zero (h x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ spatialTopHatFilter h
        (fun y ↦ TauCeti.PDE.woodBurgersSol 2 (5 / 10000) y s) x) t +
      centralDiffOp h (viscousBurgersFluxOp (5 / 10000)
        (fun y ↦ TauCeti.PDE.woodBurgersSol 2 (5 / 10000) y t)) x = 0 := by
  have hsol := TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol (α := 2) (ν := 5 / 10000)
    one_lt_two (by norm_num) (I := Set.Ioi 0) Set.Ioi_subset_Ici_self
  have hc2 : ContDiffOn ℝ 2 (Function.uncurry (TauCeti.PDE.woodBurgersSol 2 (5 / 10000)))
      (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiffOn_uncurry_woodBurgersSol one_lt_two (by norm_num)).of_le (by simp)
  exact spatialFiltered_viscousBurgers_eq_zero hsol (Set.subset_univ _) ht
    (isOpen_univ.prod isOpen_Ioi) (fun _ hp ↦ ⟨trivial, hp.2 ▸ ht⟩) hc2

/-- Wood's non-constant viscous Burgers solution (`α = 2`, `ν = 5 / 10000`) satisfies the exact
space–time filtered viscous Burgers equation on $\mathbb{R} \times (0, \infty)$ whenever $t > 0$
and $t + \tau > 0$. -/
theorem spaceTimeFiltered_viscousBurgers_woodBurgersSol_eq_zero (h x : ℝ) {t τ : ℝ}
    (ht : 0 < t) (htτ : 0 < t + τ) :
    forwardTimeDiffOp τ (fun s ↦ spatialTopHatFilter h
        (fun y ↦ TauCeti.PDE.woodBurgersSol 2 (5 / 10000) y s) x) t +
      centralDiffOp h (fun y ↦ temporalTopHatFilter τ
        (fun s ↦ viscousBurgersFluxOp (5 / 10000)
          (fun z ↦ TauCeti.PDE.woodBurgersSol 2 (5 / 10000) z s) y) t) x = 0 := by
  have hsol := TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol (α := 2) (ν := 5 / 10000)
    one_lt_two (by norm_num) (I := Set.Ioi 0) Set.Ioi_subset_Ici_self
  have hI_sub : Set.uIcc t (t + τ) ⊆ Set.Ioi 0 :=
    fun _ hs ↦ lt_of_lt_of_le (lt_min ht htτ) hs.1
  have hc2 : ContDiffOn ℝ 2 (Function.uncurry (TauCeti.PDE.woodBurgersSol 2 (5 / 10000)))
      (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiffOn_uncurry_woodBurgersSol one_lt_two (by norm_num)).of_le (by simp)
  exact spaceTimeFiltered_viscousBurgers_eq_zero hsol (Set.subset_univ _) hI_sub
    (isOpen_univ.prod isOpen_Ioi) (fun _ hp ↦ ⟨trivial, hI_sub hp.2⟩) hc2

end WoodViscousBurgersWitness

end Papers.arxiv_2606_17759
