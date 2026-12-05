module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Carles Falcó, Ruth E.
   Baker, "An Optimal Control Approach to Nonlinear Wave Speed Selection in Reaction-Diffusion
   Equations", arXiv:2603.17601 (v1), https://arxiv.org/abs/2603.17601v1, DOI:
   https://doi.org/10.1137/26m186345x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Moving-Boundary Variational Principle for the Fisher–Stefan Model

This module formalizes Subsection 3.4 ("Fisher–Stefan model", lines 586–654) of
`arXiv:2603.17601v1` (`main.tex`) under standard Lean axioms: the
Fisher–Stefan free-boundary problem on `x ≤ s(t)`, co-moving travelling waves and phase-plane
reduction, the moving-boundary variational wave-speed bound and compatibility criteria, the
closed-form exponential bound with small-`κ` (`c ~ κ / √3`) and large-`κ` (`c ≥ 1`) asymptotics,
refutation of the denominator sign typo in `\label{eq: bound fisher stefan simple}`
(**README.md#formalization-notes Item 6**), and existence under standard Lean axioms of a classical
Fisher–Stefan
travelling wave at `c = 1 / 20` via Banach contraction.

## Main declarations

- `IsFisherStefanSolution`, `IsFisherStefanTravellingWave`,
  `IsFisherStefanTravellingWave.isFisherStefanSolution`,
  `isFisherStefanSolution_travellingWave_iff`: spatial-temporal Fisher–Stefan PDE, co-moving
  travelling-wave ODE on `(-∞, 0]`, and their equivalence (`κ ≠ 0`).
- `IsFisherStefanPhasePlane`, `IsFisherStefanPhasePlane.le_one_sub`,
  `IsFisherStefanPhasePlane.isFisherStefanTravellingWave`,
  `isFisherStefanTravellingWave_iff_phasePlane`,
  `IsFisherStefanPhasePlane.exists_travellingWave`: phase-plane formulation
  `v(u) v'(u) = c v(u) - u(1 - u)` on `(0, 1)`, upper bound `v(u) ≤ 1 - u` (`c ≥ 0`), and lifting
  via `Z(u) = -∫ q in 0..u, (v q)⁻¹`.
- `IsFisherStefanPhasePlane.variational_identity`, `fisherStefanBoundQuotient`,
  `fisherStefan_quadratic_le`, `fisherStefan_quadratic_eq_iff`,
  `fisherStefanBoundQuotient_le_half_sq_speed`, `fisherStefanBoundQuotient_eq_half_sq_speed`,
  `fisherStefan_test_eq_exp_integral`, `fisherStefan_speed_ratio_of_exp_integral`,
  `fisherStefan_boundary_compatibility_iff`, `fisherStefan_factored_compatibility_iff`:
  moving-boundary variational identity, speed lower bound, exponential integral attainment, and
  `u = 0` compatibility criteria.
- `integral_fisherStefan_exp_numerator`, `integral_fisherStefan_exp_denominator`,
  `fisherStefan_exp_denominator_sum`, `fisherStefanExpBound`, `fisherStefanPrintedRHS`,
  `fisherStefanBoundQuotient_exp`, `fisherStefanExpBound_pos`,
  `fisherStefanExpBound_le_half_sq_speed`, `sqrt_two_mul_fisherStefanExpBound_le_speed`:
  closed-form exponential integrals and repaired bound `fisherStefanExpBound κ ≤ 1 / 2 * c ^ 2` for
  `κ > 0`.
- `fisherStefanPrintedRHS_lt_fisherStefanExpBound`,
  `fisherStefanBoundQuotient_exp_ne_printedRHS`,
  `not_forall_fisherStefanBoundQuotient_exp_eq_printedRHS`,
  `tendsto_fisherStefanExpBound_div_sq_nhdsGT_zero`,
  `tendsto_sqrt_two_mul_fisherStefanExpBound_div_nhdsGT_zero`,
  `tendsto_fisherStefanPrintedRHS_div_sq_nhdsGT_zero`,
  `tendsto_sqrt_two_mul_fisherStefanPrintedRHS_div_nhdsGT_zero`,
  `tendsto_fisherStefanExpBound_atTop`, `tendsto_sqrt_two_mul_fisherStefanExpBound_atTop`:
  **README.md#formalization-notes Item 6** disproofs, small-`κ` scaling (`1 / √3` vs
  `1 / 3 ≠ 1 / √3`), and large-`κ`
  saturation (`1 < 2`).
- `exists_fisherStefanPhasePlane_oneTwentieth`, `exists_fisherStefanTravellingWave_oneTwentieth`:
  existence under standard Lean axioms of a classical Fisher–Stefan travelling wave at `c = 1 / 20`
  via `ContractingWith.fixedPoint`.

## Source correspondence

- `\label{eq:fisher_stefan}`, `\label{eq:fs-tw}` (lines 586–601):
  `IsFisherStefanSolution`, `IsFisherStefanTravellingWave`,
  `isFisherStefanSolution_travellingWave_iff`, `IsFisherStefanPhasePlane`,
  `isFisherStefanTravellingWave_iff_phasePlane`, `IsFisherStefanPhasePlane.exists_travellingWave`.
- Variational identity, speed bound, attainment, and compatibility (lines 601–620):
  `IsFisherStefanPhasePlane.variational_identity`, `fisherStefanBoundQuotient`,
  `fisherStefanBoundQuotient_le_half_sq_speed`, `fisherStefanBoundQuotient_eq_half_sq_speed`,
  `fisherStefan_test_eq_exp_integral`, `fisherStefan_boundary_compatibility_iff`,
  `fisherStefan_factored_compatibility_iff`.
- `\label{eq: bound fisher stefan simple}` and `κ → 0⁺` / `κ → +∞` limits (lines 621–654):
  `fisherStefanExpBound`, `fisherStefanBoundQuotient_exp`, `fisherStefanExpBound_le_half_sq_speed`,
  `tendsto_sqrt_two_mul_fisherStefanExpBound_div_nhdsGT_zero`,
  `tendsto_sqrt_two_mul_fisherStefanExpBound_atTop`.

## Formalization Notes

- **README.md#formalization-notes Item 6 (`\label{eq: bound fisher stefan simple}`, line 624 of
  `arXiv:2603.17601v1`)**:
  Equation `(25)` (`\label{eq: bound fisher stefan simple}`, line 624) prints denominator
  `κ (2 + e^{-κ})` instead of `κ (2 - e^{-κ})`. Since
  `1 / κ^2 + ∫_0^1 (e^{-κ u} / κ) du = (2 - e^{-κ}) / κ^2` (`fisherStefan_exp_denominator_sum`),
  the exact quotient for `φ(u) = e^{-κ u}` equals `fisherStefanExpBound κ`
  (`fisherStefanBoundQuotient_exp`), strictly exceeding `fisherStefanPrintedRHS κ` for every `κ > 0`
  (`fisherStefanPrintedRHS_lt_fisherStefanExpBound`,
  `fisherStefanBoundQuotient_exp_ne_printedRHS`,
  `not_forall_fisherStefanBoundQuotient_exp_eq_printedRHS`). Moreover, as `κ → 0⁺`,
  `√(2 * fisherStefanPrintedRHS κ) / κ → 1 / 3 ≠ 1 / √3`
  (`tendsto_sqrt_two_mul_fisherStefanPrintedRHS_div_nhdsGT_zero`), contradicting line 628
  (`c ~ κ / √3`), whereas `√(2 * fisherStefanExpBound κ) / κ → 1 / √3`
  (`tendsto_sqrt_two_mul_fisherStefanExpBound_div_nhdsGT_zero`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2603_17601

/-! ### 1. Moving-boundary Fisher–Stefan PDE, travelling waves, and phase-plane reduction -/

section MovingBoundaryPDE

/-- Classical moving-boundary Fisher–Stefan solution predicate on `t ≥ 0`: bulk reaction–diffusion
`∂_t ρ = ∂_x² ρ + ρ(1 - ρ)` on `x < s(t)` and Stefan interface condition `ρ(s(t), t) = 0`,
`s'(t) = -κ ∂_x⁻ ρ(s(t), t)` along `(-∞, s(t)]`. -/
def IsFisherStefanSolution (κ : ℝ) (ρ : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (∀ x < s t, DifferentiableAt ℝ (fun τ ↦ ρ x τ) t ∧ DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
      DifferentiableAt ℝ (deriv fun y ↦ ρ y t) x ∧
      deriv (fun τ ↦ ρ x τ) t = deriv (deriv fun y ↦ ρ y t) x + ρ x t * (1 - ρ x t)) ∧
    ρ (s t) t = 0 ∧ DifferentiableAt ℝ s t ∧
    DifferentiableWithinAt ℝ (fun y ↦ ρ y t) (Iic (s t)) (s t) ∧
    deriv s t = -κ * derivWithin (fun y ↦ ρ y t) (Iic (s t)) (s t)

/-- Definitional unfolding of `IsFisherStefanSolution`. -/
theorem isFisherStefanSolution_def (κ : ℝ) (ρ : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    IsFisherStefanSolution κ ρ s =
      ∀ t : ℝ, 0 ≤ t →
        (∀ x < s t, DifferentiableAt ℝ (fun τ ↦ ρ x τ) t ∧ DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
          DifferentiableAt ℝ (deriv fun y ↦ ρ y t) x ∧
          deriv (fun τ ↦ ρ x τ) t = deriv (deriv fun y ↦ ρ y t) x + ρ x t * (1 - ρ x t)) ∧
        ρ (s t) t = 0 ∧ DifferentiableAt ℝ s t ∧
        DifferentiableWithinAt ℝ (fun y ↦ ρ y t) (Iic (s t)) (s t) ∧
        deriv s t = -κ * derivWithin (fun y ↦ ρ y t) (Iic (s t)) (s t) := rfl

@[simp, grind =]
theorem isFisherStefanSolution_iff {κ : ℝ} {ρ : ℝ → ℝ → ℝ} {s : ℝ → ℝ} :
    IsFisherStefanSolution κ ρ s ↔
      ∀ t : ℝ, 0 ≤ t →
        (∀ x < s t, DifferentiableAt ℝ (fun τ ↦ ρ x τ) t ∧ DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
          DifferentiableAt ℝ (deriv fun y ↦ ρ y t) x ∧
          deriv (fun τ ↦ ρ x τ) t = deriv (deriv fun y ↦ ρ y t) x + ρ x t * (1 - ρ x t)) ∧
        ρ (s t) t = 0 ∧ DifferentiableAt ℝ s t ∧
        DifferentiableWithinAt ℝ (fun y ↦ ρ y t) (Iic (s t)) (s t) ∧
        deriv s t = -κ * derivWithin (fun y ↦ ρ y t) (Iic (s t)) (s t) := Iff.rfl

/-- Travelling-wave ODE boundary-value problem in `z = x - c * t ≤ 0`: `u'' + c u' + u(1 - u) = 0`
for `z < 0`, `ContinuousOn u (Iic 0)`, `u 0 = 0`, `HasDerivWithinAt u (-c / κ) (Iic 0) 0`, and
`Tendsto u atBot (𝓝 1)`. -/
def IsFisherStefanTravellingWave (c κ : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ z < (0 : ℝ), DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ (deriv u) z ∧
    deriv (deriv u) z + c * deriv u z + u z * (1 - u z) = 0) ∧
  ContinuousOn u (Iic 0) ∧ u 0 = 0 ∧
  HasDerivWithinAt u (-c / κ) (Iic 0) 0 ∧ Tendsto u atBot (𝓝 1)

/-- Definitional unfolding of `IsFisherStefanTravellingWave`. -/
theorem isFisherStefanTravellingWave_def (c κ : ℝ) (u : ℝ → ℝ) :
    IsFisherStefanTravellingWave c κ u =
      ((∀ z < (0 : ℝ), DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ (deriv u) z ∧
        deriv (deriv u) z + c * deriv u z + u z * (1 - u z) = 0) ∧
      ContinuousOn u (Iic 0) ∧ u 0 = 0 ∧
      HasDerivWithinAt u (-c / κ) (Iic 0) 0 ∧ Tendsto u atBot (𝓝 1)) := rfl

@[simp, grind =]
theorem isFisherStefanTravellingWave_iff {c κ : ℝ} {u : ℝ → ℝ} :
    IsFisherStefanTravellingWave c κ u ↔
      (∀ z < (0 : ℝ), DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ (deriv u) z ∧
        deriv (deriv u) z + c * deriv u z + u z * (1 - u z) = 0) ∧
      ContinuousOn u (Iic 0) ∧ u 0 = 0 ∧
      HasDerivWithinAt u (-c / κ) (Iic 0) 0 ∧ Tendsto u atBot (𝓝 1) := Iff.rfl

/-- Every solution `u` of `IsFisherStefanTravellingWave c κ u` with `κ ≠ 0` generates a classical
moving-boundary solution `ρ(x, t) = u(x - c * t)`, `s(t) = c * t` of `IsFisherStefanSolution`. -/
theorem IsFisherStefanTravellingWave.isFisherStefanSolution
    {c κ : ℝ} {u : ℝ → ℝ} (htw : IsFisherStefanTravellingWave c κ u) (hκ : κ ≠ 0) :
    IsFisherStefanSolution κ (fun x t ↦ u (x - c * t)) (fun t ↦ c * t) := by
  obtain ⟨hode, _, hu0, hbc, _⟩ := htw
  rintro t -
  have hs_deriv : HasDerivAt (fun τ ↦ c * τ) c t :=
    ((hasDerivAt_id' t).const_mul c).congr_deriv (mul_one c)
  have h_shift : HasDerivWithinAt (fun y ↦ y - c * t) 1 (Iic (c * t)) (c * t) :=
    (hasDerivWithinAt_id (c * t) (Iic (c * t))).sub_const (c * t)
  have hmaps : MapsTo (fun y ↦ y - c * t) (Iic (c * t)) (Iic 0) := fun y hy ↦ sub_nonpos.mpr hy
  have hbc_shift : HasDerivWithinAt u (-c / κ) (Iic 0) (c * t - c * t) := by
    rw [sub_self]; exact hbc
  have hbc_comp : HasDerivWithinAt (fun y ↦ u (y - c * t)) (-c / κ) (Iic (c * t)) (c * t) :=
    ((HasDerivWithinAt.comp (h := fun y ↦ y - c * t) (c * t) hbc_shift h_shift
      hmaps).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl).congr_deriv (mul_one _)
  refine ⟨fun x hx ↦ ?_, by simp [hu0], hs_deriv.differentiableAt,
    hbc_comp.differentiableWithinAt, ?_⟩
  · obtain ⟨hu_z, hdu_z, heq_z⟩ := hode (x - c * t) (sub_neg.mpr hx)
    have h_time : HasDerivAt (fun τ ↦ x - c * τ) (-c) t :=
      (((hasDerivAt_id' t).const_mul c).const_sub x).congr_deriv (by ring)
    have hu_t : HasDerivAt (fun τ ↦ u (x - c * τ)) (deriv u (x - c * t) * (-c)) t :=
      (hu_z.hasDerivAt.comp t h_time).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hu_y_all : ∀ y < c * t,
        HasDerivAt (fun y' ↦ u (y' - c * t)) (deriv u (y - c * t)) y := fun y hy ↦
      (((hode (y - c * t) (sub_neg.mpr hy)).1.hasDerivAt.comp y
        ((hasDerivAt_id' y).sub_const (c * t))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
    have hderiv_ev : (deriv fun y' ↦ u (y' - c * t)) =ᶠ[𝓝 x] deriv u ∘ fun y ↦ y - c * t :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ (hu_y_all y hy).deriv
    have hdu_x : HasDerivAt (deriv fun y' ↦ u (y' - c * t)) (deriv (deriv u) (x - c * t)) x :=
      ((hdu_z.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (c * t))).congr_of_eventuallyEq
        hderiv_ev).congr_deriv (mul_one _)
    refine ⟨hu_t.differentiableAt, (hu_y_all x hx).differentiableAt, hdu_x.differentiableAt, ?_⟩
    rw [hu_t.deriv, hdu_x.deriv]; linarith
  · rw [hs_deriv.deriv, hbc_comp.derivWithin (uniqueDiffWithinAt_Iic (c * t))]; field_simp [hκ]

/-- Bidirectional travelling-wave characterization: for `κ ≠ 0`, `ContinuousOn u (Iic 0)`, and
`Tendsto u atBot (𝓝 1)`, `ρ(x, t) = u(x - c * t)`, `s(t) = c * t` solves `IsFisherStefanSolution`
if and only if `u` solves `IsFisherStefanTravellingWave c κ u`. -/
theorem isFisherStefanSolution_travellingWave_iff
    {c κ : ℝ} {u : ℝ → ℝ} (hκ : κ ≠ 0) (hcont : ContinuousOn u (Iic 0))
    (hbot : Tendsto u atBot (𝓝 1)) :
    IsFisherStefanSolution κ (fun x t ↦ u (x - c * t)) (fun t ↦ c * t) ↔
      IsFisherStefanTravellingWave c κ u := by
  refine ⟨fun hpde ↦ ?_, fun htw ↦ htw.isFisherStefanSolution hκ⟩
  obtain ⟨hbulk0, hu0, _, hbc_diff0, hbc_eq0⟩ := hpde 0 le_rfl
  simp only [mul_zero, sub_zero] at hbulk0 hu0 hbc_diff0 hbc_eq0
  have hs0 : deriv (fun t ↦ c * t) 0 = c :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul c).congr_deriv (mul_one c)).deriv
  rw [hs0] at hbc_eq0
  have hdw : derivWithin u (Iic 0) 0 = -c / κ := by field_simp [hκ]; linarith
  refine ⟨fun z hz ↦ ?_, hcont, hu0, hdw ▸ hbc_diff0.hasDerivWithinAt, hbot⟩
  obtain ⟨_, hu_z, hdu_z, hpde_z⟩ := hbulk0 z hz
  have h_time0 : HasDerivAt (fun τ ↦ z - c * τ) (-c) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul c).const_sub z).congr_deriv (by ring)
  have hu_z0 : HasDerivAt u (deriv u z) (z - c * 0) := by
    simpa only [mul_zero, sub_zero] using hu_z.hasDerivAt
  have hu_t0 : HasDerivAt (fun τ ↦ u (z - c * τ)) (deriv u z * (-c)) 0 :=
    (hu_z0.comp 0 h_time0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hu_t0.deriv] at hpde_z
  exact ⟨hu_z, hdu_z, by linarith⟩

end MovingBoundaryPDE

section PhasePlane

/-- Phase-plane formulation of the Fisher–Stefan travelling-wave equation for `v(u) = -du/dz` on
`u ∈ [0, 1]`: `v` is continuous on `[0, 1]` with `v(0) = c / κ`, `v(1) = 0`, and on `(0, 1)`
satisfies `0 < v(u)`, `DifferentiableAt ℝ v u`, and `v(u) v'(u) = c v(u) - u(1 - u)`. -/
def IsFisherStefanPhasePlane (c κ : ℝ) (v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Icc (0 : ℝ) 1) ∧ v 0 = c / κ ∧ v 1 = 0 ∧
  ∀ u ∈ Ioo (0 : ℝ) 1,
    0 < v u ∧ DifferentiableAt ℝ v u ∧ v u * deriv v u = c * v u - u * (1 - u)

/-- Definitional unfolding of `IsFisherStefanPhasePlane`. -/
theorem isFisherStefanPhasePlane_def (c κ : ℝ) (v : ℝ → ℝ) :
    IsFisherStefanPhasePlane c κ v =
      (ContinuousOn v (Icc (0 : ℝ) 1) ∧ v 0 = c / κ ∧ v 1 = 0 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1,
        0 < v u ∧ DifferentiableAt ℝ v u ∧ v u * deriv v u = c * v u - u * (1 - u)) := rfl

@[simp, grind =]
theorem isFisherStefanPhasePlane_iff {c κ : ℝ} {v : ℝ → ℝ} :
    IsFisherStefanPhasePlane c κ v ↔
      ContinuousOn v (Icc (0 : ℝ) 1) ∧ v 0 = c / κ ∧ v 1 = 0 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1,
        0 < v u ∧ DifferentiableAt ℝ v u ∧ v u * deriv v u = c * v u - u * (1 - u) := Iff.rfl

/-- Every Fisher–Stefan phase-plane trajectory at nonnegative speed `0 ≤ c` satisfies `v u ≤ 1 - u`
across `[0, 1]`. -/
theorem IsFisherStefanPhasePlane.le_one_sub
    {c κ : ℝ} {v : ℝ → ℝ} (hpp : IsFisherStefanPhasePlane c κ v) (hc : 0 ≤ c)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    v u ≤ 1 - u := by
  have ⟨hv_cont, _, hv1, hode⟩ := hpp
  let F : ℝ → ℝ := fun r ↦ (v r) ^ 2 - (1 - r) ^ 2
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (hv_cont.pow 2).sub ((continuousOn_const.sub continuousOn_id).pow 2)
  have hF_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F (2 * c * v r + 2 * (1 - r) ^ 2) r := by
    intro r hr
    obtain ⟨_, hvr_diff, hvr_ode⟩ := hode r hr
    have h1 : HasDerivAt (fun x ↦ (v x) ^ 2) (2 * (v r * deriv v r)) r :=
      ((hvr_diff.hasDerivAt.mul hvr_diff.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [sq])).congr_deriv (by ring)
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r :=
      ((hasDerivAt_id' r).const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x ↦ (1 - x) ^ 2) (-2 * (1 - r)) r :=
      ((hsub.mul hsub).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [sq])).congr_deriv (by ring)
    refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hvr_ode]; ring
  have hmono : MonotoneOn F (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hF_cont ?_ ?_
    · rw [interior_Icc]; exact fun r hr ↦ (hF_deriv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro r hr; rw [(hF_deriv r hr).deriv]
      have hv_pos : 0 < v r := (hode r hr).1
      nlinarith [sq_nonneg (1 - r)]
  have hle : F u ≤ F 1 := hmono hu (right_mem_Icc.mpr zero_le_one) hu.2
  rw [show F 1 = 0 by simp [F, hv1]] at hle
  have hnonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  exact le_of_abs_le ((sq_le_sq.mp (sub_nonpos.mp hle)).trans_eq (abs_of_nonneg hnonneg))

private lemma hasDerivAt_integral_of_continuousOn_Ico
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ico (0 : ℝ) 1)) :
    ContinuousOn (fun u ↦ ∫ q in (0 : ℝ)..u, g q) (Ico (0 : ℝ) 1) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x ↦ ∫ q in (0 : ℝ)..x, g q) (g u) u := by
  have key : ∀ u ∈ Ico (0 : ℝ) 1, ∃ b ∈ Ioo u 1, ∃ G : ℝ → ℝ,
      Continuous G ∧ (∀ x ∈ Icc (0 : ℝ) b, G x = ∫ q in (0 : ℝ)..x, g q) ∧
        ∀ x ∈ Icc (0 : ℝ) b, HasDerivAt G (g x) x := fun u hu ↦ by
    let b : ℝ := (u + 1) / 2
    have hbu : u < b := by dsimp [b]; linarith [hu.2]
    have hb1 : b < 1 := by dsimp [b]; linarith [hu.2]
    have hb0 : 0 ≤ b := by dsimp [b]; linarith [hu.1]
    let g_ext : ℝ → ℝ := fun q ↦ g (Set.projIcc 0 b hb0 q)
    have hg_ext : Continuous g_ext :=
      hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun q ↦
        ⟨(Set.projIcc 0 b hb0 q).2.1, (Set.projIcc 0 b hb0 q).2.2.trans_lt hb1⟩
    let G : ℝ → ℝ := fun x ↦ ∫ q in (0 : ℝ)..x, g_ext q
    have hG_deriv : ∀ x : ℝ, HasDerivAt G (g_ext x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hg_ext.intervalIntegrable 0 x)
        (hg_ext.stronglyMeasurableAtFilter volume (𝓝 x)) hg_ext.continuousAt
    have hG_eq : ∀ x ∈ Icc (0 : ℝ) b, G x = ∫ q in (0 : ℝ)..x, g q := fun x hx ↦ by
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le hx.1] at hq
      simp [g_ext, Set.projIcc_of_mem hb0 ⟨hq.1, hq.2.trans hx.2⟩]
    refine ⟨b, ⟨hbu, hb1⟩, G, continuous_iff_continuousAt.mpr fun x ↦ (hG_deriv x).continuousAt,
      hG_eq, fun x hx ↦ ?_⟩
    have hgx : g_ext x = g x := by simp [g_ext, Set.projIcc_of_mem hb0 hx]
    exact hgx ▸ hG_deriv x
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨b, ⟨hbu, _⟩, G, hG_cont, hG_eq, _⟩ := key u hu
    have hnhds : Icc (0 : ℝ) b ∈ 𝓝[Ico (0 : ℝ) 1] u :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio b, Iio_mem_nhds hbu, fun x hx ↦ ⟨hx.2.1, hx.1.le⟩⟩
    exact hG_cont.continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun x hx ↦ (hG_eq x hx).symm)
      (hG_eq u ⟨hu.1, hbu.le⟩).symm
  · obtain ⟨b, ⟨hbu, _⟩, G, _, hG_eq, hG_deriv⟩ := key u ⟨hu.1.le, hu.2⟩
    refine (hG_deriv u ⟨hu.1.le, hbu.le⟩).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hbu) fun x hx ↦
      (hG_eq x ⟨hx.1.le, hx.2.le⟩).symm

private lemma continuousAt_of_strictAntiOn_leftInv
    {f g : ℝ → ℝ} {s t : Set ℝ} {y₀ : ℝ}
    (hs : IsOpen s) (ht : t ∈ 𝓝 y₀) (hy₀ : y₀ ∈ t)
    (hanti : StrictAntiOn f s) (hspec : ∀ y ∈ t, g y ∈ s ∧ f (g y) = y) :
    ContinuousAt g y₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨hx₀_s, hfx₀⟩ := hspec y₀ hy₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hs (g y₀) hx₀_s
  let δx : ℝ := min (ε / 2) (r / 2)
  have hδx_pos : 0 < δx := lt_min (half_pos hε) (half_pos hr_pos)
  have h_hi_s : g y₀ + δx ∈ s := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδx_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos))
  have h_lo_s : g y₀ - δx ∈ s := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδx_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos))
  have hlt₁ : f (g y₀ + δx) < y₀ :=
    calc f (g y₀ + δx) < f (g y₀) := hanti hx₀_s h_hi_s (by linarith)
      _ = y₀ := hfx₀
  have hlt₂ : y₀ < f (g y₀ - δx) :=
    calc y₀ = f (g y₀) := hfx₀.symm
      _ < f (g y₀ - δx) := hanti h_lo_s hx₀_s (by linarith)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Ioo_mem_nhds hlt₁ hlt₂) ht)
  refine ⟨δ, hδ_pos, fun {y} hy_dist ↦ ?_⟩
  obtain ⟨⟨hy_lo, hy_hi⟩, hy_t⟩ := hδ_sub hy_dist
  obtain ⟨hgy_s, hfgy⟩ := hspec y hy_t
  rw [← hfgy] at hy_lo hy_hi
  have hz₁ : g y < g y₀ + δx := by
    by_contra hge
    exact not_le_of_gt hy_lo (hanti.antitoneOn h_hi_s hgy_s (not_lt.mp hge))
  have hz₂ : g y₀ - δx < g y := by
    by_contra hle
    exact not_le_of_gt hy_hi (hanti.antitoneOn hgy_s h_lo_s (not_lt.mp hle))
  have hδx_le : δx ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivWithinAt_zero_of_front_ode
    {u v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc (0 : ℝ) 1))
    (hu_cont : ContinuousOn u (Iic 0)) (hu0 : u 0 = 0)
    (hu_mem : ∀ z < (0 : ℝ), u z ∈ Ioo (0 : ℝ) 1)
    (hu_deriv : ∀ z < (0 : ℝ), HasDerivAt u (-v (u z)) z) :
    HasDerivWithinAt u (-v 0) (Iic 0) 0 := by
  have hu_diff_on : DifferentiableOn ℝ u (Iio 0) :=
    fun z hz ↦ (hu_deriv z hz).differentiableAt.differentiableWithinAt
  have hu_lim0 : ContinuousWithinAt u (Iio 0) 0 :=
    (hu_cont 0 self_mem_Iic).mono Iio_subset_Iic_self
  have hu_nhds : Tendsto u (𝓝[<] 0) (𝓝[Icc (0 : ℝ) 1] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ Ioo_subset_Icc_self (hu_mem z hz)⟩
    have ht : Tendsto u (𝓝[<] 0) (𝓝 (u 0)) := hu_lim0
    rwa [hu0] at ht
  have hcomp : Tendsto (fun z ↦ deriv u z) (𝓝[<] 0) (𝓝 (-v 0)) :=
    ((hv_cont 0 (left_mem_Icc.mpr zero_le_one)).neg.tendsto.comp hu_nhds).congr'
      (eventually_nhdsWithin_of_forall fun z hz ↦ (hu_deriv z hz).deriv.symm)
  exact hasDerivWithinAt_Iic_of_tendsto_deriv hu_diff_on hu_lim0 self_mem_nhdsWithin hcomp

/-- If `v` solves `IsFisherStefanPhasePlane c κ v` and `u : ℝ → ℝ` is continuous on `(-∞, 0]` with
`u 0 = 0`, `u(z) → 1` as `z → -∞`, `u(z) ∈ (0, 1)`, and `u'(z) = -v(u(z))` for `z < 0`, then `u`
solves `IsFisherStefanTravellingWave c κ u`. -/
theorem IsFisherStefanPhasePlane.isFisherStefanTravellingWave
    {c κ : ℝ} {v u : ℝ → ℝ} (hpp : IsFisherStefanPhasePlane c κ v)
    (hu_cont : ContinuousOn u (Iic 0)) (hu0 : u 0 = 0) (hbot : Tendsto u atBot (𝓝 1))
    (hu_mem : ∀ z < (0 : ℝ), u z ∈ Ioo (0 : ℝ) 1)
    (hu_deriv : ∀ z < (0 : ℝ), HasDerivAt u (-v (u z)) z) :
    IsFisherStefanTravellingWave c κ u := by
  have ⟨hv_cont, hv0, _, hode⟩ := hpp
  refine ⟨fun z hz ↦ ?_, hu_cont, hu0, ?_, hbot⟩
  · obtain ⟨_, hv_diff, hv_ode⟩ := hode (u z) (hu_mem z hz)
    have hderiv_ev : deriv u =ᶠ[𝓝 z] -v ∘ u :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) fun ξ hξ ↦ (hu_deriv ξ hξ).deriv
    have hdu : HasDerivAt (deriv u) (v (u z) * deriv v (u z)) z :=
      (((hv_diff.hasDerivAt.comp z (hu_deriv z hz)).neg).congr_of_eventuallyEq
        hderiv_ev).congr_deriv (by ring)
    refine ⟨(hu_deriv z hz).differentiableAt, hdu.differentiableAt, ?_⟩
    rw [hdu.deriv, (hu_deriv z hz).deriv, hv_ode]; ring
  · exact (hasDerivWithinAt_zero_of_front_ode hv_cont hu_cont hu0 hu_mem hu_deriv).congr_deriv
      (by rw [hv0]; ring)

/-- Along a front `u : ℝ → ℝ` on `(-∞, 0]` with `u 0 = 0`, `u(z) → 1` as `z → -∞`, `u(z) ∈ (0, 1)`,
and `u'(z) = -v(u(z))` for `z < 0`, where `v` is continuous on `[0, 1]` and positive on `(0, 1)`,
`IsFisherStefanTravellingWave c κ u` is equivalent to `IsFisherStefanPhasePlane c κ v`. -/
theorem isFisherStefanTravellingWave_iff_phasePlane
    {c κ : ℝ} {u v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc (0 : ℝ) 1)) (hv_pos : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < v q)
    (hu_cont : ContinuousOn u (Iic 0)) (hu0 : u 0 = 0) (hbot : Tendsto u atBot (𝓝 1))
    (hu_mem : ∀ z < (0 : ℝ), u z ∈ Ioo (0 : ℝ) 1)
    (hu_deriv : ∀ z < (0 : ℝ), HasDerivAt u (-v (u z)) z) :
    IsFisherStefanTravellingWave c κ u ↔ IsFisherStefanPhasePlane c κ v := by
  refine ⟨fun htw ↦ ?_, fun hpp ↦
    hpp.isFisherStefanTravellingWave hu_cont hu0 hbot hu_mem hu_deriv⟩
  obtain ⟨hode, _, _, hbc, _⟩ := htw
  have hu_diff_on : DifferentiableOn ℝ u (Iio 0) :=
    fun z hz ↦ (hu_deriv z hz).differentiableAt.differentiableWithinAt
  have hv0_eq : v 0 = c / κ := by
    have hbc' := hasDerivWithinAt_zero_of_front_ode hv_cont hu_cont hu0 hu_mem hu_deriv
    have heq : -v 0 = -c / κ :=
      (hbc'.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
        (hbc.derivWithin (uniqueDiffWithinAt_Iic 0))
    rw [neg_div] at heq; linarith
  have hv1_eq : v 1 = 0 := by
    have hu_atBot_Icc : Tendsto u atBot (𝓝[Icc (0 : ℝ) 1] 1) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hbot, (eventually_lt_atBot (0 : ℝ)).mono fun z hz ↦ Ioo_subset_Icc_self (hu_mem z hz)⟩
    have hdu_atBot : Tendsto (deriv u) atBot (𝓝 (-v 1)) :=
      ((hv_cont 1 (right_mem_Icc.mpr zero_le_one)).neg.tendsto.comp hu_atBot_Icc).congr'
        ((eventually_lt_atBot (0 : ℝ)).mono fun z hz ↦ (hu_deriv z hz).deriv.symm)
    have hmvt : ∀ n : ℕ, ∃ ξ < -(n : ℝ) - 1,
        deriv u ξ = u (-(n : ℝ) - 1) - u (-(n : ℝ) - 2) := fun n ↦ by
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u
        (show -(n : ℝ) - 2 < -(n : ℝ) - 1 by linarith)
        (hu_cont.mono fun x hx ↦ hx.2.trans (by linarith))
        (hu_diff_on.mono fun x hx ↦ hx.2.trans_le (by linarith))
      rw [show (-(n : ℝ) - 1) - (-(n : ℝ) - 2) = 1 by ring, div_one] at hslope
      exact ⟨ξ, hξ.2, hslope⟩
    choose ξ hξ_lt hξ_eq using hmvt
    have hξ_bot : Tendsto ξ atTop atBot :=
      tendsto_atBot_mono (fun n ↦ show ξ n ≤ -(n : ℝ) by linarith [hξ_lt n])
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hb1 : Tendsto (fun n : ℕ ↦ -(n : ℝ) - 1) atTop atBot :=
      tendsto_atBot_add_const_right atTop (-1)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hb2 : Tendsto (fun n : ℕ ↦ -(n : ℝ) - 2) atTop atBot :=
      tendsto_atBot_add_const_right atTop (-2)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have h_rhs : Tendsto (fun n : ℕ ↦ deriv u (ξ n)) atTop (𝓝 0) := by
      have hd : Tendsto (fun n : ℕ ↦ u (-(n : ℝ) - 1) - u (-(n : ℝ) - 2)) atTop (𝓝 (1 - 1)) :=
        (hbot.comp hb1).sub (hbot.comp hb2)
      rw [sub_self] at hd
      exact hd.congr fun n ↦ (hξ_eq n).symm
    linarith [tendsto_nhds_unique (hdu_atBot.comp hξ_bot) h_rhs]
  have hanti : StrictAntiOn u (Iic 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic 0) hu_cont ?_
    rw [interior_Iic]; intro z hz; rw [(hu_deriv z hz).deriv]
    linarith [hv_pos (u z) (hu_mem z hz)]
  refine ⟨hv_cont, hv0_eq, hv1_eq, fun q hq ↦ ⟨hv_pos q hq, ?_⟩⟩
  classical
  have himg : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ z ∈ Iio (0 : ℝ), u z = y := fun y hy ↦ by
    obtain ⟨a, ha_gt, ha_lt0⟩ :=
      ((hbot.eventually (Ioi_mem_nhds hy.2)).and (eventually_lt_atBot (0 : ℝ))).exists
    obtain ⟨z, hz_mem, hzy⟩ := intermediate_value_Icc' ha_lt0.le
      (hu_cont.mono fun x hx ↦ hx.2) ⟨hu0.symm ▸ hy.1.le, ha_gt.le⟩
    exact ⟨z, lt_of_le_of_ne hz_mem.2 (by rintro rfl; linarith [hu0, hy.1]), hzy⟩
  let inv := Function.invFunOn u (Iio 0)
  have hinv_spec : ∀ y ∈ Ioo (0 : ℝ) 1, inv y ∈ Iio (0 : ℝ) ∧ u (inv y) = y :=
    fun y hy ↦ ⟨Function.invFunOn_mem (himg y hy), Function.invFunOn_eq (himg y hy)⟩
  have hcont_inv : ContinuousAt inv q :=
    continuousAt_of_strictAntiOn_leftInv isOpen_Iio (Ioo_mem_nhds hq.1 hq.2) hq
      (hanti.mono Iio_subset_Iic_self) hinv_spec
  obtain ⟨hinvq_lt0, hu_invq⟩ := hinv_spec q hq
  have hvq_ne : v q ≠ 0 := (hv_pos q hq).ne'
  have hfg_ev : ∀ᶠ y in 𝓝 q, u (inv y) = y :=
    Filter.eventually_of_mem (Ioo_mem_nhds hq.1 hq.2) fun y hy ↦ (hinv_spec y hy).2
  have hinv_deriv : HasDerivAt inv (-v q)⁻¹ q :=
    ((hu_deriv (inv q) hinvq_lt0).congr_deriv (by rw [hu_invq])).of_local_left_inverse
      hcont_inv (neg_ne_zero.mpr hvq_ne) hfg_ev
  obtain ⟨_, hdu_diff, hdu_ode⟩ := hode (inv q) hinvq_lt0
  have hv_ev : v =ᶠ[𝓝 q] -deriv u ∘ inv := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with y hy
    obtain ⟨hinvy_lt0, hu_invy⟩ := hinv_spec y hy
    dsimp only [Pi.neg_apply, Function.comp_apply]
    rw [(hu_deriv (inv y) hinvy_lt0).deriv, hu_invy, neg_neg]
  have hv_hasDeriv : HasDerivAt v (-(deriv (deriv u) (inv q) * (-v q)⁻¹)) q :=
    ((hdu_diff.hasDerivAt.comp q hinv_deriv).neg).congr_of_eventuallyEq hv_ev
  refine ⟨hv_hasDeriv.differentiableAt, ?_⟩
  rw [(hu_deriv (inv q) hinvq_lt0).deriv, hu_invq] at hdu_ode
  rw [hv_hasDeriv.deriv]; field_simp [hvq_ne]; linarith

/-- Every Fisher–Stefan phase-plane solution `v` with `0 < c` and `0 < κ` lifts via
`Z(u) = -∫ q in 0..u, (v q)⁻¹` on `[0, 1)` to a classical travelling-wave profile `u : ℝ → ℝ`
satisfying `IsFisherStefanTravellingWave c κ u` and `u'(z) = -v(u(z))` on `(-∞, 0)`. -/
theorem IsFisherStefanPhasePlane.exists_travellingWave
    {c κ : ℝ} {v : ℝ → ℝ} (hc : 0 < c) (hκ : 0 < κ) (hpp : IsFisherStefanPhasePlane c κ v) :
    ∃ u : ℝ → ℝ, IsFisherStefanTravellingWave c κ u ∧
      ∀ z < (0 : ℝ), u z ∈ Ioo (0 : ℝ) 1 ∧ HasDerivAt u (-v (u z)) z := by
  classical
  have ⟨hv_cont, hv0, _, hode⟩ := hpp
  have hv_pos_Ico : ∀ q ∈ Ico (0 : ℝ) 1, 0 < v q := fun q hq ↦ by
    rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
    · rw [hv0]; exact div_pos hc hκ
    · exact (hode q ⟨hq_pos, hq.2⟩).1
  have hinv_cont : ContinuousOn (fun q ↦ (v q)⁻¹) (Ico (0 : ℝ) 1) :=
    (hv_cont.mono Ico_subset_Icc_self).inv₀ fun q hq ↦ (hv_pos_Ico q hq).ne'
  obtain ⟨hI_cont, hI_deriv⟩ := hasDerivAt_integral_of_continuousOn_Ico hinv_cont
  let Z : ℝ → ℝ := fun q ↦ -∫ r in (0 : ℝ)..q, (v r)⁻¹
  have hZ0 : Z 0 = 0 := by simp [Z]
  have hZ_cont : ContinuousOn Z (Ico (0 : ℝ) 1) := hI_cont.neg
  have hZ_deriv : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt Z (-(v q)⁻¹) q := fun q hq ↦ (hI_deriv q hq).neg
  have hZ_anti : StrictAntiOn Z (Ico (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) hZ_cont ?_
    rw [interior_Ico]; intro q hq; rw [(hZ_deriv q hq).deriv]
    exact neg_lt_zero.mpr (inv_pos.mpr (hv_pos_Ico q ⟨hq.1.le, hq.2⟩))
  have hZ_le_log : ∀ q ∈ Ioo (0 : ℝ) 1, Z q ≤ Real.log (1 - q) := fun q hq ↦ by
    have hlog_deriv : ∀ r ∈ uIcc (0 : ℝ) q,
        HasDerivAt (fun x ↦ -Real.log (1 - x)) (1 - r)⁻¹ r := fun r hr ↦ by
      rw [uIcc_of_le hq.1.le] at hr
      have hr1 : 0 < 1 - r := by linarith [hr.2, hq.2]
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r :=
        ((hasDerivAt_id' r).const_sub 1).congr_deriv (by ring)
      exact (((Real.hasDerivAt_log hr1.ne').comp r hsub).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hcont_sub : ContinuousOn (fun r ↦ (1 - r)⁻¹) (uIcc (0 : ℝ) q) := by
      rw [uIcc_of_le hq.1.le]
      exact (continuousOn_const.sub continuousOn_id).inv₀ fun r hr ↦ by
        dsimp; linarith [hr.2, hq.2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv
      (ContinuousOn.intervalIntegrable hcont_sub)
    simp only [sub_zero, Real.log_one, neg_zero] at hftc
    have hmono_int : ∫ r in (0 : ℝ)..q, (1 - r)⁻¹ ≤ ∫ r in (0 : ℝ)..q, (v r)⁻¹ := by
      refine intervalIntegral.integral_mono_on hq.1.le
        (ContinuousOn.intervalIntegrable hcont_sub) ?_ fun r hr ↦ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hq.1.le]
        exact hinv_cont.mono fun r hr ↦ ⟨hr.1, hr.2.trans_lt hq.2⟩
      · have hr_Ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt hq.2⟩
        exact inv_anti₀ (hv_pos_Ico r hr_Ico) (hpp.le_one_sub hc.le ⟨hr.1, hr_Ico.2.le⟩)
    dsimp only [Z]; linarith
  have hZ_bot : Tendsto Z (𝓝[<] 1) atBot := by
    have hsub : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have h0 : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).continuousWithinAt
      rw [sub_self] at h0
      exact ⟨h0, eventually_nhdsWithin_of_forall fun q hq ↦ sub_pos.mpr hq⟩
    exact tendsto_atBot_mono' (𝓝[<] 1)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun q hq ↦ hZ_le_log q hq)
      (Real.tendsto_log_nhdsGT_zero.comp hsub)
  have hZ_surj : ∀ z ≤ (0 : ℝ), ∃ q ∈ Ico (0 : ℝ) 1, Z q = z := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hz_neg
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, hZ0⟩
    · obtain ⟨b, hZb, hb_Ioo⟩ :=
        ((hZ_bot.eventually (eventually_lt_atBot z)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
      obtain ⟨q, hq_Icc, hZq⟩ := intermediate_value_Icc' hb_Ioo.1.le
        (hZ_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb_Ioo.2⟩)
        ⟨hZb.le, hZ0.symm ▸ hz_neg.le⟩
      exact ⟨q, ⟨hq_Icc.1, hq_Icc.2.trans_lt hb_Ioo.2⟩, hZq⟩
  let u : ℝ → ℝ := fun z ↦ if z ≤ 0 then Function.invFunOn Z (Ico (0 : ℝ) 1) z else 0
  have hu_spec : ∀ z ≤ (0 : ℝ), u z ∈ Ico (0 : ℝ) 1 ∧ Z (u z) = z := fun z hz ↦ by
    simp only [u, hz, ↓reduceIte]
    exact ⟨Function.invFunOn_mem (hZ_surj z hz), Function.invFunOn_eq (hZ_surj z hz)⟩
  have hu0 : u 0 = 0 :=
    hZ_anti.injOn (hu_spec 0 le_rfl).1 ⟨le_rfl, zero_lt_one⟩ ((hu_spec 0 le_rfl).2.trans hZ0.symm)
  have hu_mem : ∀ z < (0 : ℝ), u z ∈ Ioo (0 : ℝ) 1 := fun z hz ↦ by
    obtain ⟨hu_Ico, hZu⟩ := hu_spec z hz.le
    exact ⟨lt_of_le_of_ne hu_Ico.1 (by intro h0; rw [← h0, hZ0] at hZu; linarith), hu_Ico.2⟩
  have hu_bot : Tendsto u atBot (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let q₀ : ℝ := max (1 / 2) (1 - ε / 2)
    have hq₀_mem : q₀ ∈ Ico (0 : ℝ) 1 := ⟨by positivity, max_lt (by norm_num) (by linarith)⟩
    refine eventually_atBot.mpr ⟨Z q₀, fun z hz ↦ ?_⟩
    have hz_le0 : z ≤ 0 :=
      hz.trans (hZ0 ▸ hZ_anti.antitoneOn ⟨le_rfl, zero_lt_one⟩ hq₀_mem hq₀_mem.1)
    obtain ⟨hu_Ico, hZu⟩ := hu_spec z hz_le0
    have hge_q₀ : q₀ ≤ u z := by
      by_contra hlt; linarith [hZ_anti hu_Ico hq₀_mem (not_le.mp hlt)]
    have hge_eps : 1 - ε / 2 ≤ q₀ := le_max_right _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu_Ico.2], by linarith [hu_Ico.2]⟩
  have hu_cont_neg : ∀ z < (0 : ℝ), ContinuousAt u z := fun z hz ↦
    continuousAt_of_strictAntiOn_leftInv isOpen_Ioo (Iio_mem_nhds hz) hz
      (hZ_anti.mono Ioo_subset_Ico_self) fun y hy ↦ ⟨hu_mem y hy, (hu_spec y hy.le).2⟩
  have hu_cont : ContinuousOn u (Iic 0) := by
    intro z hz
    rcases lt_or_eq_of_le hz with hz_neg | rfl
    · exact (hu_cont_neg z hz_neg).continuousWithinAt
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let q_hi : ℝ := min (1 / 2) (ε / 2)
      have hq_hi_pos : 0 < q_hi := lt_min (by norm_num) (half_pos hε)
      have hq_hi_mem : q_hi ∈ Ico (0 : ℝ) 1 :=
        ⟨hq_hi_pos.le, (min_le_left _ _).trans_lt (by norm_num)⟩
      have hZ_hi_lt : Z q_hi < 0 := hZ0 ▸ hZ_anti ⟨le_rfl, zero_lt_one⟩ hq_hi_mem hq_hi_pos
      refine ⟨-Z q_hi, by linarith, fun {w} hw_Iic hw_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_lt] at hw_dist
      obtain ⟨hw_Ico, hZw⟩ := hu_spec w hw_Iic
      have hlt_hi : u w < q_hi := by
        by_contra hge; linarith [hZ_anti.antitoneOn hq_hi_mem hw_Ico (not_lt.mp hge)]
      have hq_hi_le : q_hi ≤ ε / 2 := min_le_right _ _
      rw [Real.dist_eq, hu0, sub_zero, abs_of_nonneg hw_Ico.1]; linarith
  have hu_deriv : ∀ z < (0 : ℝ), HasDerivAt u (-v (u z)) z := fun z hz ↦ by
    have hqz : u z ∈ Ioo (0 : ℝ) 1 := hu_mem z hz
    have hv_ne : -(v (u z))⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (hv_pos_Ico (u z) ⟨hqz.1.le, hqz.2⟩).ne')
    have hleft_inv : ∀ᶠ y in 𝓝 z, Z (u y) = y :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) fun y hy ↦ (hu_spec y hy.le).2
    exact ((hZ_deriv (u z) hqz).of_local_left_inverse (hu_cont_neg z hz) hv_ne
      hleft_inv).congr_deriv (by rw [inv_neg, inv_inv])
  exact ⟨u, hpp.isFisherStefanTravellingWave hu_cont hu0 hu_bot hu_mem hu_deriv,
    fun z hz ↦ ⟨hu_mem z hz, hu_deriv z hz⟩⟩

end PhasePlane

/-! ### 2. Moving-boundary variational identity, speed lower bound, and compatibility -/

section VariationalBound

/-- Moving-boundary integration-by-parts identity for any Fisher–Stefan phase-plane solution `v`
against a continuous test function `φ` on `[0, 1]` satisfying `φ' = -ϕ` on `(0, 1)`. -/
theorem IsFisherStefanPhasePlane.variational_identity
    {c κ : ℝ} {v φ ϕ : ℝ → ℝ} (hpp : IsFisherStefanPhasePlane c κ v)
    (hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1))
    (hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u) u)
    (hint : IntegrableOn
      (fun u ↦ -1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u) (Ioo (0 : ℝ) 1)) :
    (∫ u in Ioo (0 : ℝ) 1, (-1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u)) +
        c ^ 2 * φ 0 / (2 * κ ^ 2) =
      ∫ u in Ioo (0 : ℝ) 1, u * (1 - u) * φ u := by
  obtain ⟨hv_cont, hv0, hv1, hode⟩ := hpp
  let F : ℝ → ℝ := fun u ↦ 1 / 2 * φ u * (v u) ^ 2
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hφ_cont).mul (hv_cont.pow 2)
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 (c ^ 2 * φ 0 / (2 * κ ^ 2))) := by
    have htend : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
      (hF_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT zero_lt_one)
    exact (show F 0 = c ^ 2 * φ 0 / (2 * κ ^ 2) by simp only [F, hv0, div_pow]; ring) ▸ htend
  have hF1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have htend : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) :=
      (hF_cont 1 (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT zero_lt_one)
    exact (show F 1 = 0 by simp [F, hv1]) ▸ htend
  have hint_rhs : IntegrableOn (fun u ↦ u * (1 - u) * φ u) (Ioo (0 : ℝ) 1) :=
    (((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
      hφ_cont).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((-1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u) - u * (1 - u) * φ u) u := by
    intro u hu
    obtain ⟨_, hvu_diff, hvu_ode⟩ := hode u hu
    have hsq : HasDerivAt (fun r ↦ (v r) ^ 2) (2 * (v u * deriv v u)) u :=
      ((hvu_diff.hasDerivAt.mul hvu_diff.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [sq])).congr_deriv (by ring)
    refine ((((hφ_deriv u hu).mul hsq).const_mul (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp [F]; ring)).congr_deriv ?_
    rw [hvu_ode]; ring
  have hint_diff : IntervalIntegrable
      (fun u ↦ (-1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u) - u * (1 - u) * φ u) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hint.sub hint_rhs)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv hint_diff hF0 hF1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub hint hint_rhs] at hftc
  linarith

/-- Moving-boundary variational quotient
`(∫_0^1 u(1 - u) φ(u) du) / (φ(0) / κ^2 + ∫_0^1 φ(u)^2 / ϕ(u) du)`. -/
noncomputable def fisherStefanBoundQuotient (κ : ℝ) (φ ϕ : ℝ → ℝ) : ℝ :=
  (∫ u in Ioo (0 : ℝ) 1, u * (1 - u) * φ u) /
    (φ 0 / κ ^ 2 + ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u)

/-- Definitional unfolding of `fisherStefanBoundQuotient`. -/
theorem fisherStefanBoundQuotient_def (κ : ℝ) (φ ϕ : ℝ → ℝ) :
    fisherStefanBoundQuotient κ φ ϕ =
      (∫ u in Ioo (0 : ℝ) 1, u * (1 - u) * φ u) /
        (φ 0 / κ ^ 2 + ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u) := rfl

@[simp, grind =]
theorem fisherStefanBoundQuotient_apply (κ : ℝ) (φ ϕ : ℝ → ℝ) :
    fisherStefanBoundQuotient κ φ ϕ =
      (∫ u in Ioo (0 : ℝ) 1, u * (1 - u) * φ u) /
        (φ 0 / κ ^ 2 + ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u) := rfl

/-- Pointwise quadratic upper bound `-1/2 * ϕ_u * v_u^2 + c * v_u * φ_u ≤ c^2 * φ_u^2 / (2 * ϕ_u)`
for `0 < ϕ_u`. -/
theorem fisherStefan_quadratic_le {c φ_u ϕ_u v_u : ℝ} (hϕ : 0 < ϕ_u) :
    -1 / 2 * ϕ_u * v_u ^ 2 + c * v_u * φ_u ≤ c ^ 2 * φ_u ^ 2 / (2 * ϕ_u) := by
  have hdiff : c ^ 2 * φ_u ^ 2 / (2 * ϕ_u) - (-1 / 2 * ϕ_u * v_u ^ 2 + c * v_u * φ_u) =
      (ϕ_u * v_u - c * φ_u) ^ 2 / (2 * ϕ_u) := by field_simp [hϕ.ne']; ring
  linarith [div_nonneg (sq_nonneg (ϕ_u * v_u - c * φ_u)) (by positivity : (0 : ℝ) ≤ 2 * ϕ_u)]

/-- Pointwise quadratic equality `-1/2 * ϕ_u * v_u^2 + c * v_u * φ_u = c^2 * φ_u^2 / (2 * ϕ_u)` for
`0 < ϕ_u` holds if and only if `v_u = c * φ_u / ϕ_u`. -/
theorem fisherStefan_quadratic_eq_iff {c φ_u ϕ_u v_u : ℝ} (hϕ : 0 < ϕ_u) :
    -1 / 2 * ϕ_u * v_u ^ 2 + c * v_u * φ_u = c ^ 2 * φ_u ^ 2 / (2 * ϕ_u) ↔
      v_u = c * φ_u / ϕ_u := by
  have hdiff : c ^ 2 * φ_u ^ 2 / (2 * ϕ_u) - (-1 / 2 * ϕ_u * v_u ^ 2 + c * v_u * φ_u) =
      (ϕ_u * v_u - c * φ_u) ^ 2 / (2 * ϕ_u) := by field_simp [hϕ.ne']; ring
  refine ⟨fun heq ↦ ?_, fun hv ↦ by rw [hv]; field_simp [hϕ.ne']; ring⟩
  have hzero : (ϕ_u * v_u - c * φ_u) ^ 2 / (2 * ϕ_u) = 0 := by linarith
  have hlin : ϕ_u * v_u - c * φ_u = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hzero).resolve_right (by positivity))
  rw [eq_div_iff hϕ.ne']; linarith

/-- General Fisher–Stefan variational lower bound `fisherStefanBoundQuotient κ φ ϕ ≤ 1 / 2 * c ^ 2`
for any admissible test pair `(φ, ϕ)`. -/
theorem fisherStefanBoundQuotient_le_half_sq_speed
    {c κ : ℝ} {v φ ϕ : ℝ → ℝ} (hκ : κ ≠ 0) (hpp : IsFisherStefanPhasePlane c κ v)
    (hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1))
    (hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u) u)
    (hϕ_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ϕ u) (hφ0 : 0 < φ 0)
    (hint_lhs : IntegrableOn
      (fun u ↦ -1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u) (Ioo (0 : ℝ) 1))
    (hint_rhs : IntegrableOn (fun u ↦ (φ u) ^ 2 / ϕ u) (Ioo (0 : ℝ) 1)) :
    fisherStefanBoundQuotient κ φ ϕ ≤ 1 / 2 * c ^ 2 := by
  have hid := hpp.variational_identity hφ_cont hφ_deriv hint_lhs
  have hmono : ∫ u in Ioo (0 : ℝ) 1, (-1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u) ≤
      1 / 2 * c ^ 2 * ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_lhs (hint_rhs.const_mul (1 / 2 * c ^ 2))
      measurableSet_Ioo fun u hu ↦ ?_
    calc -1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u
        ≤ c ^ 2 * (φ u) ^ 2 / (2 * ϕ u) := fisherStefan_quadratic_le (hϕ_pos u hu)
      _ = 1 / 2 * c ^ 2 * ((φ u) ^ 2 / ϕ u) := by ring
  have hint_nonneg : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u :=
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦ div_nonneg (sq_nonneg _) (hϕ_pos u hu).le
  have hden_pos : 0 < φ 0 / κ ^ 2 + ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u :=
    add_pos_of_pos_of_nonneg (div_pos hφ0 (sq_pos_of_ne_zero hκ)) hint_nonneg
  rw [fisherStefanBoundQuotient_apply, div_le_iff₀ hden_pos, ← hid]
  have hbd : c ^ 2 * φ 0 / (2 * κ ^ 2) = 1 / 2 * c ^ 2 * (φ 0 / κ ^ 2) := by ring
  linarith

/-- Exact attainment `fisherStefanBoundQuotient κ φ ϕ = 1 / 2 * c ^ 2` when `v u = c * φ u / ϕ u`
on `(0, 1)`. -/
theorem fisherStefanBoundQuotient_eq_half_sq_speed
    {c κ : ℝ} {v φ ϕ : ℝ → ℝ} (hκ : κ ≠ 0) (hpp : IsFisherStefanPhasePlane c κ v)
    (hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1))
    (hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u) u)
    (hϕ_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ϕ u) (hφ0 : 0 < φ 0)
    (hint_rhs : IntegrableOn (fun u ↦ (φ u) ^ 2 / ϕ u) (Ioo (0 : ℝ) 1))
    (hv_eq : ∀ u ∈ Ioo (0 : ℝ) 1, v u = c * φ u / ϕ u) :
    fisherStefanBoundQuotient κ φ ϕ = 1 / 2 * c ^ 2 := by
  have heq_on : EqOn (fun u ↦ -1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u)
      (fun u ↦ 1 / 2 * c ^ 2 * ((φ u) ^ 2 / ϕ u)) (Ioo (0 : ℝ) 1) := fun u hu ↦ by
    dsimp only; rw [(fisherStefan_quadratic_eq_iff (hϕ_pos u hu)).mpr (hv_eq u hu)]; ring
  have hint_lhs : IntegrableOn
      (fun u ↦ -1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u) (Ioo (0 : ℝ) 1) :=
    (integrableOn_congr_fun heq_on measurableSet_Ioo).mpr (hint_rhs.const_mul (1 / 2 * c ^ 2))
  have hid := hpp.variational_identity hφ_cont hφ_deriv hint_lhs
  have hint_eq : ∫ u in Ioo (0 : ℝ) 1, (-1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u) =
      1 / 2 * c ^ 2 * ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u := by
    rw [setIntegral_congr_fun measurableSet_Ioo heq_on, integral_const_mul]
  have hint_nonneg : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u :=
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦ div_nonneg (sq_nonneg _) (hϕ_pos u hu).le
  have hden_pos : 0 < φ 0 / κ ^ 2 + ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u :=
    add_pos_of_pos_of_nonneg (div_pos hφ0 (sq_pos_of_ne_zero hκ)) hint_nonneg
  rw [fisherStefanBoundQuotient_apply, div_eq_iff hden_pos.ne', ← hid, hint_eq]; ring

/-- Exponential integral representation of any optimal test function: if `v > 0` is continuous on
`[0, 1)`, `φ` is continuous on `[0, 1)` with `φ' = -ϕ` on `(0, 1)`, and `v q = c * φ q / ϕ q` with
`ϕ q ≠ 0` on `(0, 1)`, then `φ u = φ 0 * Real.exp (-∫ q in 0..u, c / v q)` on `[0, 1)`. -/
theorem fisherStefan_test_eq_exp_integral
    {c : ℝ} {v φ ϕ : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ico (0 : ℝ) 1)) (hv_pos : ∀ q ∈ Ico (0 : ℝ) 1, 0 < v q)
    (hφ_cont : ContinuousOn φ (Ico (0 : ℝ) 1))
    (hφ_deriv : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ q) q)
    (hϕ_ne : ∀ q ∈ Ioo (0 : ℝ) 1, ϕ q ≠ 0)
    (hv_eq : ∀ q ∈ Ioo (0 : ℝ) 1, v q = c * φ q / ϕ q) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    φ u = φ 0 * Real.exp (-∫ q in (0 : ℝ)..u, c / v q) := by
  have hcv_cont : ContinuousOn (fun q ↦ c / v q) (Ico (0 : ℝ) 1) :=
    continuousOn_const.div hv_cont fun q hq ↦ (hv_pos q hq).ne'
  obtain ⟨hI_cont, hI_deriv⟩ := hasDerivAt_integral_of_continuousOn_Ico hcv_cont
  let G : ℝ → ℝ := fun q ↦ φ q * Real.exp (∫ r in (0 : ℝ)..q, c / v r)
  have hG_cont : ContinuousOn G (Ico (0 : ℝ) 1) :=
    hφ_cont.mul (Real.continuous_exp.comp_continuousOn hI_cont)
  have hG_deriv : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt G 0 q := fun q hq ↦ by
    have hvq_ne : v q ≠ 0 := (hv_pos q ⟨hq.1.le, hq.2⟩).ne'
    have hrel : v q * ϕ q = c * φ q := (eq_div_iff (hϕ_ne q hq)).mp (hv_eq q hq)
    have hϕ_val : ϕ q = c * φ q / v q := by rw [eq_div_iff hvq_ne]; linarith
    refine (((hφ_deriv q hq).mul (hI_deriv q hq).exp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hϕ_val]; ring
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope G hu_pos
      (hG_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hu.2⟩)
      (fun x hx ↦ (hG_deriv x ⟨hx.1, hx.2.trans hu.2⟩).differentiableAt.differentiableWithinAt)
    rw [(hG_deriv ξ ⟨hξ.1, hξ.2.trans hu.2⟩).deriv, sub_zero, eq_div_iff hu_pos.ne'] at hslope
    have hG0 : G 0 = φ 0 := by simp [G]
    have hconst : G u = φ 0 := by linarith
    calc φ u = G u * Real.exp (-∫ q in (0 : ℝ)..u, c / v q) := by
          simp [G, mul_assoc, ← Real.exp_add]
      _ = φ 0 * Real.exp (-∫ q in (0 : ℝ)..u, c / v q) := by rw [hconst]

/-- Converse of `fisherStefan_test_eq_exp_integral`: if
`φ(u) = φ₀ * Real.exp (-∫ q in 0..u, c / v q)` on `[0, 1)` with `c ≠ 0` and `φ₀ ≠ 0`, then
`HasDerivAt φ (-ϕ u) u`, `ϕ u ≠ 0`, and `v u = c * φ u / ϕ u` on `(0, 1)` for
`ϕ u = c * φ u / v u`. -/
theorem fisherStefan_speed_ratio_of_exp_integral
    {c φ₀ : ℝ} {v : ℝ → ℝ} (hc : c ≠ 0) (hφ₀ : φ₀ ≠ 0)
    (hv_cont : ContinuousOn v (Ico (0 : ℝ) 1)) (hv_pos : ∀ q ∈ Ico (0 : ℝ) 1, 0 < v q) :
    let φ : ℝ → ℝ := fun u ↦ φ₀ * Real.exp (-∫ q in (0 : ℝ)..u, c / v q)
    let ϕ : ℝ → ℝ := fun u ↦ c * φ u / v u
    ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u) u ∧ ϕ u ≠ 0 ∧ v u = c * φ u / ϕ u := by
  intro φ ϕ u hu
  have hcv_cont : ContinuousOn (fun q ↦ c / v q) (Ico (0 : ℝ) 1) :=
    continuousOn_const.div hv_cont fun q hq ↦ (hv_pos q hq).ne'
  obtain ⟨_, hI_deriv⟩ := hasDerivAt_integral_of_continuousOn_Ico hcv_cont
  have hd : HasDerivAt φ (-ϕ u) u :=
    ((((hI_deriv u hu).neg).exp.const_mul φ₀).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [φ, ϕ, Pi.neg_apply]; ring)
  have hφu_ne : φ u ≠ 0 := mul_ne_zero hφ₀ (Real.exp_ne_zero _)
  have hvu_ne : v u ≠ 0 := (hv_pos u ⟨hu.1.le, hu.2⟩).ne'
  refine ⟨hd, div_ne_zero (mul_ne_zero hc hφu_ne) hvu_ne, ?_⟩
  simp only [ϕ]; field_simp [hc, hφu_ne, hvu_ne]

/-- Boundary compatibility at `u = 0`: when `c ≠ 0`, `κ ≠ 0`, `ϕ 0 ≠ 0`, and `v 0 = c / κ`,
`v 0 = c * φ 0 / ϕ 0 ↔ φ 0 = ϕ 0 / κ`. -/
theorem fisherStefan_boundary_compatibility_iff
    {c κ : ℝ} {v φ ϕ : ℝ → ℝ} (hc : c ≠ 0) (hκ : κ ≠ 0) (hϕ0 : ϕ 0 ≠ 0) (hv0 : v 0 = c / κ) :
    v 0 = c * φ 0 / ϕ 0 ↔ φ 0 = ϕ 0 / κ := by
  rw [hv0, div_eq_div_iff hκ hϕ0, eq_div_iff hκ]
  exact ⟨fun h ↦ mul_left_cancel₀ hc (by linarith), fun h ↦ by rw [← h]; ring⟩

/-- Factored test-function compatibility at `u = 0`: for `φ(u) = e^{-κ u} φ_tilde(u)` with
`HasDerivAt φ_tilde d₀ 0` and `ϕ 0 = -deriv φ 0`, `ϕ 0 = κ * φ 0 ↔ d₀ = 0`. -/
theorem fisherStefan_factored_compatibility_iff
    {κ d₀ : ℝ} {φ_tilde ϕ : ℝ → ℝ} (hd : HasDerivAt φ_tilde d₀ 0)
    (hϕ0 : ϕ 0 = -deriv (fun u ↦ Real.exp (-κ * u) * φ_tilde u) 0) :
    ϕ 0 = κ * (Real.exp (-κ * 0) * φ_tilde 0) ↔ d₀ = 0 := by
  have hexp0 : HasDerivAt (fun u : ℝ ↦ Real.exp (-κ * u)) (-κ) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul (-κ)).congr_deriv (mul_one _)).exp).congr_deriv (by simp)
  have hprod : HasDerivAt (fun u ↦ Real.exp (-κ * u) * φ_tilde u) (-κ * φ_tilde 0 + d₀) 0 :=
    ((hexp0.mul hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  rw [hϕ0, hprod.deriv]; simp only [mul_zero, Real.exp_zero, one_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end VariationalBound

/-! ### 3. Exponential test function `φ(u) = e^{-κ u}`, Item 6 disproofs, and `κ`-asymptotics -/

section ExponentialBound

/-- Exact closed-form numerator integral for `φ(u) = e^{-κ u}` (`κ ≠ 0`):
`∫ u in (0, 1), u * (1 - u) * e^{-κ u} = (κ - 2 + e^{-κ} * (2 + κ)) / κ^3`. -/
theorem integral_fisherStefan_exp_numerator {κ : ℝ} (hκ : κ ≠ 0) :
    ∫ u in Ioo (0 : ℝ) 1, u * (1 - u) * Real.exp (-κ * u) =
      (κ - 2 + Real.exp (-κ) * (2 + κ)) / κ ^ 3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let P : ℝ → ℝ := fun u ↦
    Real.exp (-κ * u) * (κ ^ 2 * u ^ 2 + (2 * κ - κ ^ 2) * u + (2 - κ)) / κ ^ 3
  have hP : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt P (u * (1 - u) * Real.exp (-κ * u)) u := by
    intro u _
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-κ * x)) (Real.exp (-κ * u) * (-κ)) u :=
      (((hasDerivAt_id' u).const_mul (-κ)).congr_deriv (mul_one _)).exp
    have hsq : HasDerivAt (fun x : ℝ ↦ κ ^ 2 * x ^ 2) (2 * κ ^ 2 * u) u :=
      (((hasDerivAt_pow 2 u).const_mul (κ ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun x : ℝ ↦ (2 * κ - κ ^ 2) * x) (2 * κ - κ ^ 2) u :=
      ((hasDerivAt_id' u).const_mul (2 * κ - κ ^ 2)).congr_deriv (mul_one _)
    have hpoly : HasDerivAt (fun x : ℝ ↦ κ ^ 2 * x ^ 2 + (2 * κ - κ ^ 2) * x + (2 - κ))
        (2 * κ ^ 2 * u + (2 * κ - κ ^ 2)) u :=
      (((hsq.add hlin).add (hasDerivAt_const u (2 - κ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine (((hexp.mul hpoly).div_const (κ ^ 3)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    field_simp [hκ]; ring
  have hint : IntervalIntegrable (fun u ↦ u * (1 - u) * Real.exp (-κ * u)) volume 0 1 :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint]
  simp only [P, mul_zero, mul_one, Real.exp_zero]; field_simp [hκ]; ring

/-- Exact closed-form denominator integral for `φ(u) = e^{-κ u}` (`κ ≠ 0`):
`∫ u in (0, 1), e^{-κ u} / κ = (1 - e^{-κ}) / κ^2`. -/
theorem integral_fisherStefan_exp_denominator {κ : ℝ} (hκ : κ ≠ 0) :
    ∫ u in Ioo (0 : ℝ) 1, Real.exp (-κ * u) / κ = (1 - Real.exp (-κ)) / κ ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let R : ℝ → ℝ := fun u ↦ -Real.exp (-κ * u) / κ ^ 2
  have hR : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt R (Real.exp (-κ * u) / κ) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -κ * x) (-κ) u :=
      ((hasDerivAt_id' u).const_mul (-κ)).congr_deriv (mul_one _)
    refine ((hlin.exp.neg.div_const (κ ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    field_simp [hκ]
  have hint : IntervalIntegrable (fun u ↦ Real.exp (-κ * u) / κ) volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const
      κ).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hR hint]
  simp only [R, mul_zero, mul_one, Real.exp_zero]; field_simp [hκ]; ring

/-- Combined boundary-plus-bulk denominator identity for `φ(u) = e^{-κ u}` (`κ ≠ 0`):
`1 / κ^2 + ∫ u in (0, 1), e^{-κ u} / κ = (2 - e^{-κ}) / κ^2`. -/
theorem fisherStefan_exp_denominator_sum {κ : ℝ} (hκ : κ ≠ 0) :
    1 / κ ^ 2 + ∫ u in Ioo (0 : ℝ) 1, Real.exp (-κ * u) / κ = (2 - Real.exp (-κ)) / κ ^ 2 := by
  rw [integral_fisherStefan_exp_denominator hκ]; ring

/-- Repaired closed-form variational bound `(κ - 2 + e^{-κ} (2 + κ)) / (κ (2 - e^{-κ}))` on
`1 / 2 * c ^ 2` for `φ(u) = e^{-κ u}`. -/
noncomputable def fisherStefanExpBound (κ : ℝ) : ℝ :=
  (κ - 2 + Real.exp (-κ) * (2 + κ)) / (κ * (2 - Real.exp (-κ)))

/-- Definitional unfolding of `fisherStefanExpBound`. -/
theorem fisherStefanExpBound_def (κ : ℝ) :
    fisherStefanExpBound κ =
      (κ - 2 + Real.exp (-κ) * (2 + κ)) / (κ * (2 - Real.exp (-κ))) := rfl

@[simp, grind =]
theorem fisherStefanExpBound_apply (κ : ℝ) :
    fisherStefanExpBound κ =
      (κ - 2 + Real.exp (-κ) * (2 + κ)) / (κ * (2 - Real.exp (-κ))) := rfl

/-- Printed right-hand side `(κ - 2 + e^{-κ} (2 + κ)) / (κ (2 + e^{-κ}))` in
`\label{eq: bound fisher stefan simple}` (line 624 of `main.tex`),
carrying the denominator typo `2 + e^{-κ}` instead of `2 - e^{-κ}`. -/
noncomputable def fisherStefanPrintedRHS (κ : ℝ) : ℝ :=
  (κ - 2 + Real.exp (-κ) * (2 + κ)) / (κ * (2 + Real.exp (-κ)))

/-- Definitional unfolding of `fisherStefanPrintedRHS`. -/
theorem fisherStefanPrintedRHS_def (κ : ℝ) :
    fisherStefanPrintedRHS κ =
      (κ - 2 + Real.exp (-κ) * (2 + κ)) / (κ * (2 + Real.exp (-κ))) := rfl

@[simp, grind =]
theorem fisherStefanPrintedRHS_apply (κ : ℝ) :
    fisherStefanPrintedRHS κ =
      (κ - 2 + Real.exp (-κ) * (2 + κ)) / (κ * (2 + Real.exp (-κ))) := rfl

private lemma nonneg_of_deriv2_nonneg_Icc {f df ddf : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hf0 : f 0 = 0) (hdf0 : df 0 = 0)
    (hf : ∀ x : ℝ, HasDerivAt f (df x) x) (hdf : ∀ x : ℝ, HasDerivAt df (ddf x) x)
    (hddf : ∀ x ∈ Ioo 0 κ, 0 ≤ ddf x) : 0 ≤ f κ := by
  have hdf_mono : MonotoneOn df (Icc 0 κ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 κ)
      (fun x _ ↦ (hdf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdf x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro x hx; rw [(hdf x).deriv]; exact hddf x hx
  have hf_mono : MonotoneOn f (Icc 0 κ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 κ)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro x hx; rw [(hf x).deriv]
    exact hdf0 ▸ hdf_mono ⟨le_rfl, hκ⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
  exact hf0 ▸ hf_mono ⟨le_rfl, hκ⟩ ⟨hκ, le_rfl⟩ hκ

private lemma exp_numerator_sandwich {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.exp (-κ) * (κ ^ 3 / 6) ≤ κ - 2 + Real.exp (-κ) * (2 + κ) ∧
      κ - 2 + Real.exp (-κ) * (2 + κ) ≤ κ ^ 3 / 6 := by
  let g : ℝ → ℝ := fun x ↦ x - 2 + Real.exp (-x) * (2 + x)
  let dg : ℝ → ℝ := fun x ↦ 1 - Real.exp (-x) * (1 + x)
  have hexp : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := fun x ↦
    (((hasDerivAt_id' x).neg.exp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp; ring)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (dg x) x := fun x ↦
    ((((hasDerivAt_id' x).sub_const 2).add
      ((hexp x).mul ((hasDerivAt_id' x).const_add 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [dg]; ring)
  have hdg_deriv : ∀ x : ℝ, HasDerivAt dg (x * Real.exp (-x)) x := fun x ↦
    (((hasDerivAt_const x (1 : ℝ)).sub
      ((hexp x).mul ((hasDerivAt_id' x).const_add 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  let c₀ : ℝ := Real.exp (-κ)
  have hlo : 0 ≤ g κ - c₀ * (κ ^ 3 / 6) :=
    nonneg_of_deriv2_nonneg_Icc (f := fun x ↦ g x - c₀ * (x ^ 3 / 6))
      (df := fun x ↦ dg x - c₀ * (x ^ 2 / 2)) (ddf := fun x ↦ x * (Real.exp (-x) - c₀))
      hκ (by simp [g]) (by simp [dg])
      (fun x ↦ by
        have hp := ((hasDerivAt_pow 3 x).div_const 6).const_mul c₀
        exact (((hg_deriv x).sub hp).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring))
      (fun x ↦ by
        have hp := ((hasDerivAt_pow 2 x).div_const 2).const_mul c₀
        exact (((hdg_deriv x).sub hp).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring))
      fun x hx ↦ mul_nonneg hx.1.le (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hx.2])))
  have hhi : 0 ≤ κ ^ 3 / 6 - g κ :=
    nonneg_of_deriv2_nonneg_Icc (f := fun x ↦ x ^ 3 / 6 - g x)
      (df := fun x ↦ x ^ 2 / 2 - dg x) (ddf := fun x ↦ x * (1 - Real.exp (-x)))
      hκ (by simp [g]) (by simp [dg])
      (fun x ↦ ((((hasDerivAt_pow 3 x).div_const 6).sub (hg_deriv x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring))
      (fun x ↦ ((((hasDerivAt_pow 2 x).div_const 2).sub (hdg_deriv x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring))
      fun x hx ↦ mul_nonneg hx.1.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hx.1])))
  exact ⟨by linarith, by linarith⟩

/-- Exact evaluation of `fisherStefanBoundQuotient` at `φ(u) = e^{-κ u}`, `ϕ(u) = κ e^{-κ u}` for
`0 < κ`: the quotient equals `fisherStefanExpBound κ`. -/
theorem fisherStefanBoundQuotient_exp {κ : ℝ} (hκ : 0 < κ) :
    fisherStefanBoundQuotient κ (fun u ↦ Real.exp (-κ * u))
      (fun u ↦ κ * Real.exp (-κ * u)) = fisherStefanExpBound κ := by
  rw [fisherStefanBoundQuotient_apply, fisherStefanExpBound_apply]
  have hcongr : ∫ u in Ioo (0 : ℝ) 1, (Real.exp (-κ * u)) ^ 2 / (κ * Real.exp (-κ * u)) =
      ∫ u in Ioo (0 : ℝ) 1, Real.exp (-κ * u) / κ :=
    setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
      have hexp_ne : Real.exp (-κ * u) ≠ 0 := Real.exp_ne_zero _
      field_simp [hκ.ne', hexp_ne]
  simp only [mul_zero, Real.exp_zero]
  rw [hcongr, integral_fisherStefan_exp_numerator hκ.ne', fisherStefan_exp_denominator_sum hκ.ne']
  have h2exp : 2 - Real.exp (-κ) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (show -κ < 0 by linarith)]
  field_simp [hκ.ne', h2exp]

/-- Strict positivity `0 < fisherStefanExpBound κ` for every `0 < κ`. -/
theorem fisherStefanExpBound_pos {κ : ℝ} (hκ : 0 < κ) : 0 < fisherStefanExpBound κ := by
  rw [fisherStefanExpBound_apply]
  have hnum_pos : 0 < κ - 2 + Real.exp (-κ) * (2 + κ) :=
    lt_of_lt_of_le (by positivity) (exp_numerator_sandwich hκ.le).1
  have hexp_lt : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos hnum_pos (mul_pos hκ (by linarith))

/-- Repaired closed-form Fisher–Stefan wave-speed bound:
for `0 < κ`, `IsFisherStefanPhasePlane c κ v → fisherStefanExpBound κ ≤ 1 / 2 * c ^ 2`. -/
theorem fisherStefanExpBound_le_half_sq_speed
    {c κ : ℝ} {v : ℝ → ℝ} (hκ : 0 < κ) (hpp : IsFisherStefanPhasePlane c κ v) :
    fisherStefanExpBound κ ≤ 1 / 2 * c ^ 2 := by
  rw [← fisherStefanBoundQuotient_exp hκ]
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-κ * u)
  let ϕ : ℝ → ℝ := fun u ↦ κ * Real.exp (-κ * u)
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hϕ_cont : ContinuousOn ϕ (Icc (0 : ℝ) 1) := continuousOn_const.mul hφ_cont
  have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u) u := fun u _ ↦
    ((((hasDerivAt_id' u).const_mul (-κ)).congr_deriv (mul_one _)).exp).congr_deriv
      (by dsimp [ϕ]; ring)
  have hint_lhs : IntegrableOn
      (fun u ↦ -1 / 2 * ϕ u * (v u) ^ 2 + c * v u * φ u) (Ioo (0 : ℝ) 1) :=
    ((((continuousOn_const.mul hϕ_cont).mul (hpp.1.pow 2)).add
      ((continuousOn_const.mul hpp.1).mul hφ_cont)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_rhs : IntegrableOn (fun u ↦ (φ u) ^ 2 / ϕ u) (Ioo (0 : ℝ) 1) :=
    (((hφ_cont.pow 2).div hϕ_cont fun _ _ ↦
      (mul_pos hκ (Real.exp_pos _)).ne').integrableOn_Icc).mono_set Ioo_subset_Icc_self
  exact fisherStefanBoundQuotient_le_half_sq_speed hκ.ne' hpp hφ_cont hφ_deriv
    (fun _ _ ↦ mul_pos hκ (Real.exp_pos _)) (by positivity) hint_lhs hint_rhs

/-- Explicit lower bound `√(2 * fisherStefanExpBound κ) ≤ c` for `0 < κ` and `0 ≤ c`. -/
theorem sqrt_two_mul_fisherStefanExpBound_le_speed
    {c κ : ℝ} {v : ℝ → ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) (hpp : IsFisherStefanPhasePlane c κ v) :
    Real.sqrt (2 * fisherStefanExpBound κ) ≤ c :=
  (Real.sqrt_le_sqrt (by linarith [fisherStefanExpBound_le_half_sq_speed hκ hpp])).trans_eq
    (Real.sqrt_sq hc)

/-- Strict inequality (`README.md#formalization-notes` Item 6): for `0 < κ`,
`fisherStefanPrintedRHS κ < fisherStefanExpBound κ`. -/
theorem fisherStefanPrintedRHS_lt_fisherStefanExpBound {κ : ℝ} (hκ : 0 < κ) :
    fisherStefanPrintedRHS κ < fisherStefanExpBound κ := by
  rw [fisherStefanPrintedRHS_apply, fisherStefanExpBound_apply]
  have hnum_pos : 0 < κ - 2 + Real.exp (-κ) * (2 + κ) :=
    lt_of_lt_of_le (by positivity) (exp_numerator_sandwich hκ.le).1
  have hexp_lt : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-κ) := Real.exp_pos _
  exact div_lt_div_of_pos_left hnum_pos (mul_pos hκ (by linarith))
    (mul_lt_mul_of_pos_left (by linarith) hκ)

/-- Pointwise disproof (`README.md#formalization-notes` Item 6): for every `0 < κ`, the exponential
variational quotient
is strictly unequal to `fisherStefanPrintedRHS κ`. -/
theorem fisherStefanBoundQuotient_exp_ne_printedRHS {κ : ℝ} (hκ : 0 < κ) :
    fisherStefanBoundQuotient κ (fun u ↦ Real.exp (-κ * u))
      (fun u ↦ κ * Real.exp (-κ * u)) ≠ fisherStefanPrintedRHS κ := by
  rw [fisherStefanBoundQuotient_exp hκ]
  exact (fisherStefanPrintedRHS_lt_fisherStefanExpBound hκ).ne'

/-- Universal disproof (`README.md#formalization-notes` Item 6): refutation of
`\label{eq: bound fisher stefan simple}`
as printed with denominator `κ (2 + e^{-κ})`. -/
theorem not_forall_fisherStefanBoundQuotient_exp_eq_printedRHS :
    ¬ ∀ κ : ℝ, 0 < κ →
      fisherStefanBoundQuotient κ (fun u ↦ Real.exp (-κ * u))
        (fun u ↦ κ * Real.exp (-κ * u)) = fisherStefanPrintedRHS κ :=
  fun hall ↦ fisherStefanBoundQuotient_exp_ne_printedRHS zero_lt_one (hall 1 zero_lt_one)

private lemma tendsto_exp_numerator_div_cube_nhdsGT_zero :
    Tendsto (fun κ ↦ (κ - 2 + Real.exp (-κ) * (2 + κ)) / κ ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have ht : Tendsto (fun κ : ℝ ↦ Real.exp (-κ) / 6) (𝓝[>] 0) (𝓝 (Real.exp (-0) / 6)) :=
    ((Real.continuous_exp.comp continuous_neg).div_const 6).continuousWithinAt
  have hlo_lim : Tendsto (fun κ : ℝ ↦ Real.exp (-κ) / 6) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    simpa only [neg_zero, Real.exp_zero] using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with κ (hκ_pos : 0 < κ)
    rw [le_div_iff₀ (pow_pos hκ_pos 3)]; linarith [(exp_numerator_sandwich hκ_pos.le).1]
  · filter_upwards [self_mem_nhdsWithin] with κ (hκ_pos : 0 < κ)
    rw [div_le_iff₀ (pow_pos hκ_pos 3)]; linarith [(exp_numerator_sandwich hκ_pos.le).2]

/-- Small-`κ` quadratic scaling: `fisherStefanExpBound κ / κ^2 → 1 / 6` as `κ → 0⁺`. -/
theorem tendsto_fisherStefanExpBound_div_sq_nhdsGT_zero :
    Tendsto (fun κ ↦ fisherStefanExpBound κ / κ ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have ht : Tendsto (fun κ : ℝ ↦ 2 - Real.exp (-κ)) (𝓝[>] 0) (𝓝 (2 - Real.exp (-0))) :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousWithinAt
  have hden : Tendsto (fun κ : ℝ ↦ 2 - Real.exp (-κ)) (𝓝[>] 0) (𝓝 1) :=
    (show (2 : ℝ) - Real.exp (-0) = 1 by norm_num) ▸ ht
  have hd := tendsto_exp_numerator_div_cube_nhdsGT_zero.div hden one_ne_zero
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ_pos : 0 < κ)
  rw [Pi.div_apply, fisherStefanExpBound_apply]
  have h2exp : 2 - Real.exp (-κ) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (show -κ < 0 by linarith)]
  field_simp [hκ_pos.ne', h2exp]

/-- Small-`κ` wave-speed scaling (`c ~ κ / √3`, line 628):
`√(2 * fisherStefanExpBound κ) / κ → 1 / √3` as `κ → 0⁺`. -/
theorem tendsto_sqrt_two_mul_fisherStefanExpBound_div_nhdsGT_zero :
    Tendsto (fun κ ↦ Real.sqrt (2 * fisherStefanExpBound κ) / κ)
      (𝓝[>] 0) (𝓝 (1 / Real.sqrt 3)) := by
  have hinner : Tendsto (fun κ ↦ 2 * (fisherStefanExpBound κ / κ ^ 2)) (𝓝[>] 0) (𝓝 (1 / 3)) :=
    (show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num) ▸
      (tendsto_fisherStefanExpBound_div_sq_nhdsGT_zero.const_mul 2)
  have hsqrt : Tendsto (fun κ ↦ Real.sqrt (2 * (fisherStefanExpBound κ / κ ^ 2)))
      (𝓝[>] 0) (𝓝 (1 / Real.sqrt 3)) :=
    (show Real.sqrt (1 / 3) = 1 / Real.sqrt 3 by simp) ▸
      (Real.continuous_sqrt.continuousAt.tendsto.comp hinner)
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ_pos : 0 < κ)
  have hnonneg : 0 ≤ 2 * fisherStefanExpBound κ :=
    mul_nonneg zero_le_two (fisherStefanExpBound_pos hκ_pos).le
  rw [← mul_div_assoc, Real.sqrt_div hnonneg, Real.sqrt_sq hκ_pos.le]

/-- Small-`κ` quadratic scaling of the printed expression:
`fisherStefanPrintedRHS κ / κ^2 → 1 / 18` as `κ → 0⁺`. -/
theorem tendsto_fisherStefanPrintedRHS_div_sq_nhdsGT_zero :
    Tendsto (fun κ ↦ fisherStefanPrintedRHS κ / κ ^ 2) (𝓝[>] 0) (𝓝 (1 / 18)) := by
  have ht : Tendsto (fun κ : ℝ ↦ 2 + Real.exp (-κ)) (𝓝[>] 0) (𝓝 (2 + Real.exp (-0))) :=
    (continuous_const.add (Real.continuous_exp.comp continuous_neg)).continuousWithinAt
  have hden : Tendsto (fun κ : ℝ ↦ 2 + Real.exp (-κ)) (𝓝[>] 0) (𝓝 3) :=
    (show (2 : ℝ) + Real.exp (-0) = 3 by norm_num) ▸ ht
  have hd : Tendsto
      (fun κ ↦ ((κ - 2 + Real.exp (-κ) * (2 + κ)) / κ ^ 3) / (2 + Real.exp (-κ)))
      (𝓝[>] 0) (𝓝 (1 / 18)) :=
    (show (1 : ℝ) / 6 / 3 = 1 / 18 by norm_num) ▸
      (tendsto_exp_numerator_div_cube_nhdsGT_zero.div hden (by norm_num))
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ_pos : 0 < κ)
  rw [fisherStefanPrintedRHS_apply]
  have h2exp : 2 + Real.exp (-κ) ≠ 0 := by positivity
  field_simp [hκ_pos.ne', h2exp]

/-- Small-`κ` asymptotic mismatch (`README.md#formalization-notes` Item 6):
`√(2 * fisherStefanPrintedRHS κ) / κ → 1 / 3` as `κ → 0⁺` with `(1 : ℝ) / 3 ≠ 1 / √3`,
contradicting `c ~ κ / √3` on line 628. -/
theorem tendsto_sqrt_two_mul_fisherStefanPrintedRHS_div_nhdsGT_zero :
    Tendsto (fun κ ↦ Real.sqrt (2 * fisherStefanPrintedRHS κ) / κ) (𝓝[>] 0) (𝓝 (1 / 3)) ∧
      (1 : ℝ) / 3 ≠ 1 / Real.sqrt 3 := by
  refine ⟨?_, ?_⟩
  · have hinner : Tendsto (fun κ ↦ 2 * (fisherStefanPrintedRHS κ / κ ^ 2))
        (𝓝[>] 0) (𝓝 (1 / 9)) :=
      (show (2 : ℝ) * (1 / 18) = 1 / 9 by norm_num) ▸
        (tendsto_fisherStefanPrintedRHS_div_sq_nhdsGT_zero.const_mul 2)
    have hval : Real.sqrt (1 / 9) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have hsqrt : Tendsto (fun κ ↦ Real.sqrt (2 * (fisherStefanPrintedRHS κ / κ ^ 2)))
        (𝓝[>] 0) (𝓝 (1 / 3)) := hval ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp hinner)
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ_pos : 0 < κ)
    have hnum_pos : 0 < κ - 2 + Real.exp (-κ) * (2 + κ) :=
      lt_of_lt_of_le (by positivity) (exp_numerator_sandwich hκ_pos.le).1
    have hrhs_nonneg : 0 ≤ 2 * fisherStefanPrintedRHS κ := by
      rw [fisherStefanPrintedRHS_apply]
      exact mul_nonneg zero_le_two (div_pos hnum_pos (mul_pos hκ_pos (by positivity))).le
    rw [← mul_div_assoc, Real.sqrt_div hrhs_nonneg, Real.sqrt_sq hκ_pos.le]
  · intro heq
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : Real.sqrt 3 = 3 := by field_simp [hsqrt3_pos.ne'] at heq; linarith
    have hsq : (Real.sqrt 3) ^ 2 = 3 ^ 2 := congrArg (· ^ 2) h3
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Large-`κ` saturation limit: `fisherStefanExpBound κ → 1 / 2` as `κ → +∞`. -/
theorem tendsto_fisherStefanExpBound_atTop :
    Tendsto fisherStefanExpBound atTop (𝓝 (1 / 2)) := by
  have h2div : Tendsto (fun κ : ℝ ↦ 2 / κ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hexp : Tendsto (fun κ : ℝ ↦ Real.exp (-κ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hnum_raw : Tendsto (fun κ : ℝ ↦ (1 : ℝ) - 2 / κ + Real.exp (-κ) * (2 / κ + 1))
      atTop (𝓝 ((1 : ℝ) - 0 + 0 * (0 + 1))) :=
    (tendsto_const_nhds.sub h2div).add (hexp.mul (h2div.add tendsto_const_nhds))
  have hnum : Tendsto (fun κ : ℝ ↦ 1 - 2 / κ + Real.exp (-κ) * (2 / κ + 1)) atTop (𝓝 1) := by
    rwa [show (1 : ℝ) - 0 + 0 * (0 + 1) = 1 by norm_num] at hnum_raw
  have hden_raw : Tendsto (fun κ : ℝ ↦ (2 : ℝ) - Real.exp (-κ)) atTop (𝓝 ((2 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hexp
  have hden : Tendsto (fun κ : ℝ ↦ 2 - Real.exp (-κ)) atTop (𝓝 2) := by
    rwa [show (2 : ℝ) - 0 = 2 by norm_num] at hden_raw
  refine (hnum.div hden two_ne_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  rw [Pi.div_apply, fisherStefanExpBound_apply]
  have h2exp : 2 - Real.exp (-κ) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (show -κ < 0 by linarith)]
  field_simp [hκ.ne', h2exp]

/-- Large-`κ` saturation of the exponential wave-speed bound (lines 630 and 650):
`√(2 * fisherStefanExpBound κ) → 1` as `κ → +∞`, strictly below the Fisher–KPP speed `2`. -/
theorem tendsto_sqrt_two_mul_fisherStefanExpBound_atTop :
    Tendsto (fun κ ↦ Real.sqrt (2 * fisherStefanExpBound κ)) atTop (𝓝 1) ∧ (1 : ℝ) < 2 := by
  refine ⟨?_, one_lt_two⟩
  have h2 : Tendsto (fun κ ↦ 2 * fisherStefanExpBound κ) atTop (𝓝 1) :=
    (show (2 : ℝ) * (1 / 2) = 1 by norm_num) ▸ (tendsto_fisherStefanExpBound_atTop.const_mul 2)
  exact Real.sqrt_one ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp h2)

end ExponentialBound

/-! ### 4. Existence under standard Lean axioms of a Fisher–Stefan travelling wave (`c = 1 / 20`) -/

section StandardAxiomWitness

private lemma fs_half_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num

private noncomputable abbrev fsUnitProj (x : ℝ) : Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one x

private noncomputable abbrev fsClampProj (x : ℝ) : ℝ :=
  (Set.projIcc (1 / 2 : ℝ) 1 fs_half_le_one x : ℝ)

private lemma continuous_fsClampProj : Continuous fsClampProj :=
  continuous_subtype_val.comp continuous_projIcc

private lemma fs_integral_id_zero_one : ∫ σ in (0 : ℝ)..1, σ = 1 / 2 := by
  have hd : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) σ σ := fun σ _ ↦
    (((hasDerivAt_pow 2 σ).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
  norm_num

private noncomputable def fsRadicand (q : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ)
    (s : Icc (0 : ℝ) 1) : ℝ :=
  1 - 2 / 3 * (s : ℝ) -
    2 * (1 / 20 : ℝ) * ∫ σ in (0 : ℝ)..1, σ * fsClampProj (q (fsUnitProj ((s : ℝ) * σ)))

private lemma continuous_fsRadicand (q : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ) :
    Continuous (fsRadicand q) := by
  have hint_cont : Continuous fun p : Icc (0 : ℝ) 1 × ℝ ↦
      p.2 * fsClampProj (q (fsUnitProj ((p.1 : ℝ) * p.2))) :=
    continuous_snd.mul (continuous_fsClampProj.comp (q.continuous.comp
      (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))))
  exact (continuous_const.sub (continuous_const.mul continuous_subtype_val)).sub
    (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hint_cont 0 1))

private lemma fsRadicand_bounds (q : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ)
    (s : Icc (0 : ℝ) 1) : 1 / 4 ≤ fsRadicand q s ∧ fsRadicand q s ≤ 1 := by
  have hf_cont : Continuous fun σ : ℝ ↦ σ * fsClampProj (q (fsUnitProj ((s : ℝ) * σ))) :=
    continuous_id.mul (continuous_fsClampProj.comp
      (q.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))))
  have hI_lo : 1 / 4 ≤ ∫ σ in (0 : ℝ)..1, σ * fsClampProj (q (fsUnitProj ((s : ℝ) * σ))) := by
    have hlo : (1 / 4 : ℝ) = ∫ σ in (0 : ℝ)..1, (1 / 2 : ℝ) * σ := by
      rw [intervalIntegral.integral_const_mul, fs_integral_id_zero_one]; norm_num
    refine hlo.trans_le (intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      (hf_cont.intervalIntegrable 0 1) fun σ hσ ↦ ?_)
    have hc := (Set.projIcc (1 / 2 : ℝ) 1 fs_half_le_one (q (fsUnitProj ((s : ℝ) * σ)))).2.1
    nlinarith [hσ.1]
  have hI_hi : ∫ σ in (0 : ℝ)..1, σ * fsClampProj (q (fsUnitProj ((s : ℝ) * σ))) ≤ 1 / 2 := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hf_cont.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1) fun σ hσ ↦ by
        have hc := (Set.projIcc (1 / 2 : ℝ) 1 fs_half_le_one (q (fsUnitProj ((s : ℝ) * σ)))).2.2
        dsimp only [id, fsClampProj]; nlinarith [hσ.1]
    exact hmono.trans_eq fs_integral_id_zero_one
  simp only [fsRadicand]; exact ⟨by linarith [s.2.2], by linarith [s.2.1]⟩

private noncomputable def fsContractionMap
    (q : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ) :
    BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun s ↦ Real.sqrt (fsRadicand q s), Real.continuous_sqrt.comp (continuous_fsRadicand q)⟩

private lemma fsContractionMap_bounds
    (q : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ) (s : Icc (0 : ℝ) 1) :
    1 / 2 ≤ fsContractionMap q s ∧ fsContractionMap q s ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := fsRadicand_bounds q s
  simp only [fsContractionMap, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
  have hsqrt4 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  exact ⟨hsqrt4.trans_le (Real.sqrt_le_sqrt hlo), (Real.sqrt_le_sqrt hhi).trans_eq Real.sqrt_one⟩

private lemma contractingWith_fsContractionMap :
    ContractingWith (1 / 20 : ℝ≥0) fsContractionMap := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_⟩
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro s
  let g₁ : ℝ → ℝ := fun σ ↦ σ * fsClampProj (q₁ (fsUnitProj ((s : ℝ) * σ)))
  let g₂ : ℝ → ℝ := fun σ ↦ σ * fsClampProj (q₂ (fsUnitProj ((s : ℝ) * σ)))
  have hg₁ : Continuous g₁ := continuous_id.mul (continuous_fsClampProj.comp
    (q₁.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))))
  have hg₂ : Continuous g₂ := continuous_id.mul (continuous_fsClampProj.comp
    (q₂.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))))
  have hpt : ∀ σ ∈ Icc (0 : ℝ) 1, |g₁ σ - g₂ σ| ≤ σ * dist q₁ q₂ := fun σ hσ ↦ by
    dsimp only [g₁, g₂, fsClampProj]
    rw [← mul_sub, abs_mul, abs_of_nonneg hσ.1, Set.coe_projIcc, Set.coe_projIcc]
    refine mul_le_mul_of_nonneg_left ?_ hσ.1
    refine ((abs_max_sub_max_le_max _ _ _ _).trans <| max_le (by simp [abs_nonneg]) <|
      (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp [abs_nonneg]) le_rfl)).trans ?_
    rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist _
  have h_int_diff : |(∫ σ in (0 : ℝ)..1, g₁ σ) - ∫ σ in (0 : ℝ)..1, g₂ σ| ≤
      1 / 2 * dist q₁ q₂ := by
    rw [← intervalIntegral.integral_sub (hg₁.intervalIntegrable 0 1) (hg₂.intervalIntegrable 0 1),
      abs_le]
    have hmaj : ∫ σ in (0 : ℝ)..1, σ * dist q₁ q₂ = 1 / 2 * dist q₁ q₂ := by
      rw [intervalIntegral.integral_mul_const, fs_integral_id_zero_one]
    have hmin : ∫ σ in (0 : ℝ)..1, -(σ * dist q₁ q₂) = -(1 / 2 * dist q₁ q₂) := by
      rw [intervalIntegral.integral_neg, hmaj]
    exact ⟨hmin ▸ intervalIntegral.integral_mono_on zero_le_one
      ((continuous_id.mul continuous_const).neg.intervalIntegrable 0 1)
      ((hg₁.sub hg₂).intervalIntegrable 0 1) fun σ hσ ↦ (abs_le.mp (hpt σ hσ)).1,
      hmaj ▸ intervalIntegral.integral_mono_on zero_le_one
      ((hg₁.sub hg₂).intervalIntegrable 0 1)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
      fun σ hσ ↦ (abs_le.mp (hpt σ hσ)).2⟩
  have hrad_diff : |fsRadicand q₁ s - fsRadicand q₂ s| ≤ (1 / 20 : ℝ) * dist q₁ q₂ := by
    have heq : fsRadicand q₁ s - fsRadicand q₂ s =
        -(1 / 10 : ℝ) * ((∫ σ in (0 : ℝ)..1, g₁ σ) - ∫ σ in (0 : ℝ)..1, g₂ σ) := by
      simp only [fsRadicand, g₁, g₂]; ring
    rw [heq, abs_mul, show |-(1 / 10 : ℝ)| = 1 / 10 by norm_num]; linarith
  have hsum_ge : 1 ≤ fsContractionMap q₁ s + fsContractionMap q₂ s := by
    linarith [(fsContractionMap_bounds q₁ s).1, (fsContractionMap_bounds q₂ s).1]
  have hprod_eq : |fsContractionMap q₁ s - fsContractionMap q₂ s| *
      (fsContractionMap q₁ s + fsContractionMap q₂ s) = |fsRadicand q₁ s - fsRadicand q₂ s| := by
    rw [← abs_of_nonneg (show 0 ≤ fsContractionMap q₁ s + fsContractionMap q₂ s by linarith),
      ← abs_mul]
    congr 1
    simp only [fsContractionMap, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    have h1 := Real.sq_sqrt (by linarith [(fsRadicand_bounds q₁ s).1] : 0 ≤ fsRadicand q₁ s)
    have h2 := Real.sq_sqrt (by linarith [(fsRadicand_bounds q₂ s).1] : 0 ≤ fsRadicand q₂ s)
    linarith [sq (Real.sqrt (fsRadicand q₁ s)), sq (Real.sqrt (fsRadicand q₂ s))]
  rw [Real.dist_eq]
  calc |fsContractionMap q₁ s - fsContractionMap q₂ s|
      ≤ |fsContractionMap q₁ s - fsContractionMap q₂ s| *
          (fsContractionMap q₁ s + fsContractionMap q₂ s) :=
        le_mul_of_one_le_right (abs_nonneg _) hsum_ge
    _ = |fsRadicand q₁ s - fsRadicand q₂ s| := hprod_eq
    _ ≤ (1 / 20 : ℝ) * dist q₁ q₂ := hrad_diff
    _ = ↑(1 / 20 : ℝ≥0) * dist q₁ q₂ := by norm_num

/-- Existence under standard Lean axioms of a genuine Fisher–Stefan phase-plane solution `v` at
speed `c = 1 / 20` for some `κ > 0`, constructed via `ContractingWith.fixedPoint` on
`BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ` and jointly satisfying
`0 < fisherStefanExpBound κ ∧ fisherStefanExpBound κ ≤ 1 / 2 * (1 / 20) ^ 2`. -/
theorem exists_fisherStefanPhasePlane_oneTwentieth :
    ∃ κ > 0, ∃ v : ℝ → ℝ,
      IsFisherStefanPhasePlane (1 / 20) κ v ∧
      0 < fisherStefanExpBound κ ∧ fisherStefanExpBound κ ≤ 1 / 2 * (1 / 20 : ℝ) ^ 2 := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  let q_star : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ :=
    ContractingWith.fixedPoint fsContractionMap contractingWith_fsContractionMap
  have hfix : fsContractionMap q_star = q_star :=
    ContractingWith.fixedPoint_isFixedPt contractingWith_fsContractionMap
  have hq_bounds : ∀ p : Icc (0 : ℝ) 1, 1 / 2 ≤ q_star p ∧ q_star p ≤ 1 := fun p ↦ by
    rw [← hfix]; exact fsContractionMap_bounds q_star p
  let y : ℝ → ℝ := fun s ↦ s * q_star (fsUnitProj s)
  have hy_cont : Continuous y := continuous_id.mul (q_star.continuous.comp continuous_projIcc)
  have hy_sq : ∀ s ∈ Icc (0 : ℝ) 1,
      (y s) ^ 2 = s ^ 2 - 2 / 3 * s ^ 3 - 2 * (1 / 20 : ℝ) * ∫ r in (0 : ℝ)..s, y r := by
    intro s hs
    let s_pt : Icc (0 : ℝ) 1 := ⟨s, hs⟩
    have hproj_s : fsUnitProj s = s_pt := Set.projIcc_of_mem zero_le_one hs
    have hq_sq : (q_star s_pt) ^ 2 = fsRadicand q_star s_pt := by
      have hval : q_star s_pt = Real.sqrt (fsRadicand q_star s_pt) := by
        simpa [fsContractionMap] using (congrArg (fun f ↦ f s_pt) hfix).symm
      rw [hval, Real.sq_sqrt (by linarith [(fsRadicand_bounds q_star s_pt).1])]
    have hcongr : ∫ σ in (0 : ℝ)..1, s * (σ * fsClampProj (q_star (fsUnitProj (s * σ)))) =
        ∫ σ in (0 : ℝ)..1, y (s * σ) :=
      intervalIntegral.integral_congr fun σ _ ↦ by
        have hb := hq_bounds (fsUnitProj (s * σ))
        have hclamp : fsClampProj (q_star (fsUnitProj (s * σ))) = q_star (fsUnitProj (s * σ)) := by
          dsimp [fsClampProj]; rw [Set.projIcc_of_mem fs_half_le_one hb]
        simp only [y, hclamp]; ring
    have hmul := intervalIntegral.smul_integral_comp_mul_left (f := y) (a := 0) (b := 1) s
    simp only [smul_eq_mul, mul_zero, mul_one] at hmul
    have hscale : s ^ 2 * (∫ σ in (0 : ℝ)..1, σ * fsClampProj (q_star (fsUnitProj (s * σ)))) =
        ∫ r in (0 : ℝ)..s, y r := by
      calc s ^ 2 * ∫ σ in (0 : ℝ)..1, σ * fsClampProj (q_star (fsUnitProj (s * σ)))
          = s * ∫ σ in (0 : ℝ)..1, s * (σ * fsClampProj (q_star (fsUnitProj (s * σ)))) := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ = ∫ r in (0 : ℝ)..s, y r := by rw [hcongr, hmul]
    calc (y s) ^ 2 = s ^ 2 * (q_star s_pt) ^ 2 := by simp [y, hproj_s, mul_pow]
      _ = s ^ 2 - 2 / 3 * s ^ 3 - 2 * (1 / 20 : ℝ) *
            (s ^ 2 * ∫ σ in (0 : ℝ)..1, σ * fsClampProj (q_star (fsUnitProj (s * σ)))) := by
          rw [hq_sq]; simp only [fsRadicand, s_pt]; ring
      _ = s ^ 2 - 2 / 3 * s ^ 3 - 2 * (1 / 20 : ℝ) * ∫ r in (0 : ℝ)..s, y r := by rw [hscale]
  have hy_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < y s :=
    fun s hs ↦ mul_pos hs.1 (lt_of_lt_of_le (by norm_num) (hq_bounds _).1)
  have hy_ode : ∀ s ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ y s ∧ y s * deriv y s = s * (1 - s) - (1 / 20 : ℝ) * y s := fun s hs ↦ by
    let G : ℝ → ℝ := fun r ↦ r ^ 2 - 2 / 3 * r ^ 3 - 2 * (1 / 20 : ℝ) * ∫ τ in (0 : ℝ)..r, y τ
    have hp1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s :=
      (hasDerivAt_pow 2 s).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun r : ℝ ↦ 2 / 3 * r ^ 3) (2 * s ^ 2) s :=
      (((hasDerivAt_pow 3 s).const_mul (2 / 3)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun r ↦ 2 * (1 / 20 : ℝ) * ∫ τ in (0 : ℝ)..r, y τ)
        (2 * (1 / 20 : ℝ) * y s) s :=
      ((intervalIntegral.integral_hasDerivAt_right (hy_cont.intervalIntegrable 0 s)
        (hy_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hy_cont.continuousAt).const_mul
        (2 * (1 / 20 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hG_deriv : HasDerivAt G (2 * s - 2 * s ^ 2 - 2 * (1 / 20 : ℝ) * y s) s :=
      ((hp1.sub hp2).sub hp3).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hGs_eq : G s = (y s) ^ 2 := (hy_sq s ⟨hs.1.le, hs.2.le⟩).symm
    have hys_pos : 0 < y s := hy_pos s hs
    have hy_ev : y =ᶠ[𝓝 s] fun r ↦ Real.sqrt (G r) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      dsimp only [G]; rw [← hy_sq r ⟨hr.1.le, hr.2.le⟩, Real.sqrt_sq (hy_pos r hr).le]
    have hGs_ne : G s ≠ 0 := by rw [hGs_eq]; exact pow_ne_zero 2 hys_pos.ne'
    have hsqrt_G : HasDerivAt (fun r ↦ Real.sqrt (G r))
        ((2 * s - 2 * s ^ 2 - 2 * (1 / 20 : ℝ) * y s) / (2 * Real.sqrt (G s))) s :=
      (hG_deriv.sqrt hGs_ne).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hy_hasDeriv : HasDerivAt y
        ((2 * s - 2 * s ^ 2 - 2 * (1 / 20 : ℝ) * y s) / (2 * y s)) s :=
      (hsqrt_G.congr_of_eventuallyEq hy_ev).congr_deriv (by rw [hGs_eq, Real.sqrt_sq hys_pos.le])
    refine ⟨hy_hasDeriv.differentiableAt, ?_⟩
    rw [hy_hasDeriv.deriv]; field_simp [hys_pos.ne']
  let v : ℝ → ℝ := fun u ↦ y (1 - u)
  have hv0_pos : 0 < v 0 := by
    simp only [v, sub_zero, y, one_mul]; exact lt_of_lt_of_le (by norm_num) (hq_bounds _).1
  let κ₀ : ℝ := (1 / 20 : ℝ) / v 0
  have hκ₀_pos : 0 < κ₀ := div_pos (by positivity) hv0_pos
  have hpp : IsFisherStefanPhasePlane (1 / 20) κ₀ v := by
    refine ⟨(hy_cont.comp (continuous_const.sub continuous_id)).continuousOn, ?_, ?_, ?_⟩
    · simp only [κ₀]; field_simp [hv0_pos.ne']
    · simp [v, y]
    · intro u hu
      have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      obtain ⟨hy_diff, hy_eq⟩ := hy_ode (1 - u) h1u
      have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) u :=
        ((hasDerivAt_id' u).const_sub 1).congr_deriv (by ring)
      have hv_deriv : HasDerivAt v (-deriv y (1 - u)) u :=
        ((hy_diff.hasDerivAt.comp u hsub).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      refine ⟨hy_pos (1 - u) h1u, hv_deriv.differentiableAt, ?_⟩
      rw [hv_deriv.deriv]; simp only [v]; linarith
  exact ⟨κ₀, hκ₀_pos, v, hpp, fisherStefanExpBound_pos hκ₀_pos,
    fisherStefanExpBound_le_half_sq_speed hκ₀_pos hpp⟩

/-- Existence under standard Lean axioms of a genuine classical Fisher–Stefan travelling wave `u`
and moving-boundary PDE solution `ρ(x, t) = u(x - (1 / 20) * t)`, `s(t) = (1 / 20) * t` at speed
`c = 1 / 20`. -/
theorem exists_fisherStefanTravellingWave_oneTwentieth :
    ∃ κ > 0, ∃ u : ℝ → ℝ,
      IsFisherStefanTravellingWave (1 / 20) κ u ∧
      IsFisherStefanSolution κ (fun x t ↦ u (x - (1 / 20) * t)) (fun t ↦ (1 / 20) * t) := by
  obtain ⟨κ, hκ, v, hpp, _, _⟩ := exists_fisherStefanPhasePlane_oneTwentieth
  obtain ⟨u, htw, _⟩ := hpp.exists_travellingWave (by positivity) hκ
  exact ⟨κ, hκ, u, htw, htw.isFisherStefanSolution hκ.ne'⟩

end StandardAxiomWitness

end Papers.arxiv_2603_17601
