module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. I. Jafarov, S. M. Nagiyev, J. Van der
   Jeugt, "Impact of the non-canonical approach to the exact solution of the ideal
   one-dimensional electron gas confined with an anisotropic quantum wire of oscillator-shaped
   profile", arXiv:2605.08986 (v1), https://arxiv.org/abs/2605.08986v1, DOI:
   https://doi.org/10.1140/epjp/s13360-026-07764-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08986.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Cylindrical Polar Calculus and von Roos Kinetic Reduction

Formalization of the cylindrical polar chain rules and symmetric von Roos kinetic energy
operator reduction (`\label{scheq-04}` of `arXiv:2605.08986v1`), together with a reusable
multivariate polar calculus API on `ℝ × ℝ → ℂ` for first- and second-order differential
operators.

## Main declarations

* Polar 1st and 2nd derivative chain rules: `partialX2D_polar`, `partialY2D_polar`,
  `laplacian2D_polar_of_eq`, `laplacian2D_polar`, `laplacian2D_polar_product`,
  `partialX2D_radial`, `partialY2D_radial`, `laplacian2D_radial`, `grad_radial_dot_grad`.
* Cylindrical von Roos reduction (`scheq-04`): `vonRoosCanKinetic2D_polar_of_eq`,
  `vonRoosCanKinetic2D_polar`, `vonRoosCanKinetic2D_polar_product`,
  `vonRoosCanKinetic2D_cartesian_product`.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Complex Set Filter MeasureTheory
open scoped Nat Topology Interval ContDiff

section PolarCalculus

private noncomputable def polarMap (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * Real.cos q.2, q.1 * Real.sin q.2)

private lemma contDiff_polarMap (n : ℕ∞ω) : ContDiff ℝ n polarMap :=
  (contDiff_fst.mul (contDiff_snd.cos)).prodMk (contDiff_fst.mul (contDiff_snd.sin))

private lemma hasFDerivAt_polarMap (r θ : ℝ) :
    HasFDerivAt polarMap
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.cos θ, Real.sin θ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-r * Real.sin θ, r * Real.cos θ))
      (r, θ) := by
  have hfst : HasFDerivAt (𝕜 := ℝ) (fun q : ℝ × ℝ ↦ q.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) :=
    hasFDerivAt_fst (𝕜 := ℝ) (p := (r, θ))
  have hsnd : HasFDerivAt (𝕜 := ℝ) (fun q : ℝ × ℝ ↦ q.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) :=
    hasFDerivAt_snd (𝕜 := ℝ) (p := (r, θ))
  have hc := (Real.hasDerivAt_cos θ).comp_hasFDerivAt (r, θ) hsnd
  have hs := (Real.hasDerivAt_sin θ).comp_hasFDerivAt (r, θ) hsnd
  refine ((hfst.mul hc).prodMk (hfst.mul hs)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · simp [smul_eq_mul]; ring
  · simp [smul_eq_mul]; ring

private lemma fderiv_polarMap_one_zero (r θ : ℝ) :
    fderiv ℝ polarMap (r, θ) (1, 0) = (Real.cos θ, Real.sin θ) := by
  rw [(hasFDerivAt_polarMap r θ).fderiv]
  simp

private lemma fderiv_polarMap_zero_one (r θ : ℝ) :
    fderiv ℝ polarMap (r, θ) (0, 1) = (-r * Real.sin θ, r * Real.cos θ) := by
  rw [(hasFDerivAt_polarMap r θ).fderiv]
  simp

private lemma fderiv_fderiv_polarMap_one_zero (r θ : ℝ) :
    fderiv ℝ (fderiv ℝ polarMap) (r, θ) (1, 0) (1, 0) = (0, 0) := by
  have hf : HasDerivAt (fun s : ℝ ↦ fderiv ℝ polarMap (s, θ) (1, 0)) (0, 0) r := by
    simp_rw [fderiv_polarMap_one_zero]
    exact hasDerivAt_const r (Real.cos θ, Real.sin θ)
  have hd : DifferentiableAt ℝ (fderiv ℝ polarMap) (r, θ) :=
    ((contDiff_polarMap 2).contDiffAt (x := (r, θ))).fderiv_right (m :=
      1) le_rfl |>.differentiableAt
      one_ne_zero
  exact (TauCeti.hasDerivAt_fderiv_apply_fst (s := r) (b := θ) hd (1, 0)).unique hf

private lemma fderiv_fderiv_polarMap_zero_one (r θ : ℝ) :
    fderiv ℝ (fderiv ℝ polarMap) (r, θ) (0, 1) (0, 1) = (-r * Real.cos θ, -r * Real.sin θ) := by
  have hf : HasDerivAt (fun η : ℝ ↦ fderiv ℝ polarMap (r, η) (0, 1))
      (-r * Real.cos θ, -r * Real.sin θ) θ := by
    simp_rw [fderiv_polarMap_zero_one]
    have h1 : HasDerivAt (fun η : ℝ ↦ -r * Real.sin η) (-r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul (-r)
    have h2 : HasDerivAt (fun η : ℝ ↦ r * Real.cos η) (-r * Real.sin θ) θ := by
      simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
    exact h1.prodMk h2
  have hd : DifferentiableAt ℝ (fderiv ℝ polarMap) (r, θ) :=
    ((contDiff_polarMap 2).contDiffAt (x := (r, θ))).fderiv_right (m :=
      1) le_rfl |>.differentiableAt
      one_ne_zero
  exact (TauCeti.hasDerivAt_fderiv_apply_snd (a := r) (t := θ) hd (0, 1)).unique hf

private lemma contDiffAt_deriv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h2 : deriv f = fun t ↦ fderiv ℝ f t 1 := by
    ext t
    rw [← fderiv_apply_one_eq_deriv]
  rw [h2]
  exact (ContinuousLinearMap.apply ℝ E 1).differentiableAt.comp x h1

private lemma hasDerivAt_deriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  (contDiffAt_deriv_slice hf).hasDerivAt

/-- At a differentiable point `(x, y)`, `partialX2D u x y` equals `fderiv ℝ u (x, y) (1, 0)`. -/
theorem partialX2D_eq_fderiv {u : ℝ × ℝ → ℂ} {x y : ℝ} (hu : DifferentiableAt ℝ u (x, y)) :
    partialX2D u x y = fderiv ℝ u (x, y) (1, 0) := by
  rw [partialX2D_def, (TauCeti.hasDerivAt_slice_left hu).deriv]

/-- At a differentiable point `(x, y)`, `partialY2D u x y` equals `fderiv ℝ u (x, y) (0, 1)`. -/
theorem partialY2D_eq_fderiv {u : ℝ × ℝ → ℂ} {x y : ℝ} (hu : DifferentiableAt ℝ u (x, y)) :
    partialY2D u x y = fderiv ℝ u (x, y) (0, 1) := by
  rw [partialY2D_def, (TauCeti.hasDerivAt_slice_right hu).deriv]

/-- At a `C^2` point `(x, y)`, `∂_x^2 u` equals the second Fréchet derivative on `(1, 0), (1, 0)`.
-/
theorem partialX2D_partialX2D_eq_fderiv {u : ℝ × ℝ → ℂ} {x y : ℝ} (hu : ContDiffAt ℝ 2 u (x, y)) :
    partialX2D (fun q ↦ partialX2D u q.1 q.2) x y =
      fderiv ℝ (fderiv ℝ u) (x, y) (1, 0) (1, 0) := by
  have hev : (fun t : ℝ ↦ partialX2D u t y) =ᶠ[𝓝 x] (fun t : ℝ ↦ fderiv ℝ u (t, y) (1, 0)) := by
    have hu_ev : ∀ᶠ q in 𝓝 (x, y), ContDiffAt ℝ 2 u q := hu.eventually (by norm_num)
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hu_ev] with t ht
    exact partialX2D_eq_fderiv (ht.differentiableAt (by norm_num))
  rw [partialX2D_def, hev.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ u) (x, y) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (TauCeti.hasDerivAt_fderiv_apply_fst hd (1, 0)).deriv

/-- At a `C^2` point `(x, y)`, `∂_y^2 u` equals the second Fréchet derivative on `(0, 1), (0, 1)`.
-/
theorem partialY2D_partialY2D_eq_fderiv {u : ℝ × ℝ → ℂ} {x y : ℝ} (hu : ContDiffAt ℝ 2 u (x, y)) :
    partialY2D (fun q ↦ partialY2D u q.1 q.2) x y =
      fderiv ℝ (fderiv ℝ u) (x, y) (0, 1) (0, 1) := by
  have hev : (fun t : ℝ ↦ partialY2D u x t) =ᶠ[𝓝 y] (fun t : ℝ ↦ fderiv ℝ u (x, t) (0, 1)) := by
    have hu_ev : ∀ᶠ q in 𝓝 (x, y), ContDiffAt ℝ 2 u q := hu.eventually (by norm_num)
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hu_ev] with t ht
    exact partialY2D_eq_fderiv (ht.differentiableAt (by norm_num))
  rw [partialY2D_def, hev.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ u) (x, y) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (TauCeti.hasDerivAt_fderiv_apply_snd hd (0, 1)).deriv

private lemma fderiv_comp_polarMap_apply (u : ℝ × ℝ → ℂ) {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (polarMap (r, θ))) (v : ℝ × ℝ) :
    fderiv ℝ (u ∘ polarMap) (r, θ) v =
      fderiv ℝ u (polarMap (r, θ)) (fderiv ℝ polarMap (r, θ) v) := by
  have hp : DifferentiableAt ℝ polarMap (r, θ) :=
    (contDiff_polarMap 1).contDiffAt.differentiableAt one_ne_zero
  rw [fderiv_comp (r, θ) hu hp]
  rfl

/-- Radial first derivative of `u` in polar coordinates at `(ρ * cos θ, ρ * sin θ)`. -/
theorem deriv_polar_radial {u : ℝ × ℝ → ℂ} {ρ θ : ℝ}
    (hu : DifferentiableAt ℝ u (ρ * Real.cos θ, ρ * Real.sin θ)) :
    deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ =
      (Real.cos θ : ℂ) * partialX2D u (ρ * Real.cos θ) (ρ * Real.sin θ) +
        (Real.sin θ : ℂ) * partialY2D u (ρ * Real.cos θ) (ρ * Real.sin θ) := by
  have hp : DifferentiableAt ℝ (u ∘ polarMap) (ρ, θ) :=
    hu.comp (ρ, θ) ((contDiff_polarMap 1).contDiffAt.differentiableAt one_ne_zero)
  have hd : deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ =
      fderiv ℝ (u ∘ polarMap) (ρ, θ) (1, 0) :=
    (TauCeti.hasDerivAt_slice_left hp).deriv
  rw [hd, fderiv_comp_polarMap_apply u hu (1, 0), fderiv_polarMap_one_zero]
  have hvec : (Real.cos θ, Real.sin θ) = Real.cos θ • (1, 0) + Real.sin θ • (0, 1) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, partialX2D_eq_fderiv hu, partialY2D_eq_fderiv hu,
    Complex.real_smul, Complex.real_smul]
  dsimp only [polarMap]

/-- Angular first derivative of `u` in polar coordinates at `(ρ * cos θ, ρ * sin θ)`. -/
theorem deriv_polar_angular {u : ℝ × ℝ → ℂ} {ρ θ : ℝ}
    (hu : DifferentiableAt ℝ u (ρ * Real.cos θ, ρ * Real.sin θ)) :
    deriv (fun η ↦ u (ρ * Real.cos η, ρ * Real.sin η)) θ =
      (-ρ * Real.sin θ : ℂ) * partialX2D u (ρ * Real.cos θ) (ρ * Real.sin θ) +
        (ρ * Real.cos θ : ℂ) * partialY2D u (ρ * Real.cos θ) (ρ * Real.sin θ) := by
  have hp : DifferentiableAt ℝ (u ∘ polarMap) (ρ, θ) :=
    hu.comp (ρ, θ) ((contDiff_polarMap 1).contDiffAt.differentiableAt one_ne_zero)
  have hd : deriv (fun η ↦ u (ρ * Real.cos η, ρ * Real.sin η)) θ =
      fderiv ℝ (u ∘ polarMap) (ρ, θ) (0, 1) :=
    (TauCeti.hasDerivAt_slice_right hp).deriv
  rw [hd, fderiv_comp_polarMap_apply u hu (0, 1), fderiv_polarMap_zero_one]
  have hvec : (-ρ * Real.sin θ, ρ * Real.cos θ) =
      (-ρ * Real.sin θ) • (1, 0) + (ρ * Real.cos θ) • (0, 1) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, partialX2D_eq_fderiv hu, partialY2D_eq_fderiv hu,
    Complex.real_smul, Complex.real_smul]
  dsimp only [polarMap]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]

/-- Polar formula for `partialX2D u (ρ * cos θ) (ρ * sin θ)` when `ρ ≠ 0`. -/
theorem partialX2D_polar {u : ℝ × ℝ → ℂ} {ρ θ : ℝ} (hρ : ρ ≠ 0)
    (hu : DifferentiableAt ℝ u (ρ * Real.cos θ, ρ * Real.sin θ)) :
    partialX2D u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      (Real.cos θ : ℂ) * deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ -
        ((Real.sin θ / ρ : ℝ) : ℂ) * deriv (fun η ↦ u (ρ * Real.cos η, ρ * Real.sin η)) θ := by
  rw [deriv_polar_radial hu, deriv_polar_angular hu]
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq θ
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  simp only [Complex.ofReal_div]
  field_simp [hρc]
  linear_combination -(partialX2D u (ρ * Real.cos θ) (ρ * Real.sin θ)) * hsc

/-- Polar formula for `partialY2D u (ρ * cos θ) (ρ * sin θ)` when `ρ ≠ 0`. -/
theorem partialY2D_polar {u : ℝ × ℝ → ℂ} {ρ θ : ℝ} (hρ : ρ ≠ 0)
    (hu : DifferentiableAt ℝ u (ρ * Real.cos θ, ρ * Real.sin θ)) :
    partialY2D u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      (Real.sin θ : ℂ) * deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ +
        ((Real.cos θ / ρ : ℝ) : ℂ) * deriv (fun η ↦ u (ρ * Real.cos η, ρ * Real.sin η)) θ := by
  rw [deriv_polar_radial hu, deriv_polar_angular hu]
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq θ
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  simp only [Complex.ofReal_div]
  field_simp [hρc]
  linear_combination -(partialY2D u (ρ * Real.cos θ) (ρ * Real.sin θ)) * hsc

private lemma deriv_deriv_polar_radial {u : ℝ × ℝ → ℂ} {ρ θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ)) :
    deriv (fun r ↦ deriv (fun s ↦ u (s * Real.cos θ, s * Real.sin θ)) r) ρ =
      fderiv ℝ (fderiv ℝ u) (ρ * Real.cos θ, ρ * Real.sin θ)
        (Real.cos θ, Real.sin θ) (Real.cos θ, Real.sin θ) := by
  have hcU : ContDiffAt ℝ 2 (u ∘ polarMap) (ρ, θ) :=
    hu.comp (ρ, θ) (contDiff_polarMap 2).contDiffAt
  have hev : (fun r : ℝ ↦ deriv (fun s ↦ u (s * Real.cos θ, s * Real.sin θ)) r) =ᶠ[𝓝 ρ]
      (fun r : ℝ ↦ fderiv ℝ (u ∘ polarMap) (r, θ) (1, 0)) := by
    have hc_ev : ∀ᶠ q in 𝓝 (ρ, θ), ContDiffAt ℝ 2 (u ∘ polarMap) q := hcU.eventually (by norm_num)
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hc_ev] with r hr
    exact (TauCeti.hasDerivAt_slice_left (hr.differentiableAt (by norm_num))).deriv
  rw [hev.deriv_eq]
  have hdU : DifferentiableAt ℝ (fderiv ℝ (u ∘ polarMap)) (ρ, θ) :=
    (hcU.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [(TauCeti.hasDerivAt_fderiv_apply_fst hdU (1, 0)).deriv]
  have h2 := TauCeti.fderiv_fderiv_comp_apply (b := (ρ, θ))
    hu (contDiff_polarMap 2).contDiffAt (1, 0) (1, 0)
  rw [h2, fderiv_polarMap_one_zero, fderiv_fderiv_polarMap_one_zero,
    show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, add_zero]
  dsimp only [polarMap]

private lemma deriv_deriv_polar_angular {u : ℝ × ℝ → ℂ} {ρ θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ)) :
    deriv (fun η ↦ deriv (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) η) θ =
      fderiv ℝ (fderiv ℝ u) (ρ * Real.cos θ, ρ * Real.sin θ)
        (-ρ * Real.sin θ, ρ * Real.cos θ) (-ρ * Real.sin θ, ρ * Real.cos θ) -
        (ρ : ℂ) * deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ := by
  have hcU : ContDiffAt ℝ 2 (u ∘ polarMap) (ρ, θ) :=
    hu.comp (ρ, θ) (contDiff_polarMap 2).contDiffAt
  have hev : (fun η : ℝ ↦ deriv (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) η) =ᶠ[𝓝 θ]
      (fun η : ℝ ↦ fderiv ℝ (u ∘ polarMap) (ρ, η) (0, 1)) := by
    have hc_ev : ∀ᶠ q in 𝓝 (ρ, θ), ContDiffAt ℝ 2 (u ∘ polarMap) q := hcU.eventually (by norm_num)
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hc_ev] with η hη
    exact (TauCeti.hasDerivAt_slice_right (hη.differentiableAt (by norm_num))).deriv
  rw [hev.deriv_eq]
  have hdU : DifferentiableAt ℝ (fderiv ℝ (u ∘ polarMap)) (ρ, θ) :=
    (hcU.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [(TauCeti.hasDerivAt_fderiv_apply_snd hdU (0, 1)).deriv]
  have h2 := TauCeti.fderiv_fderiv_comp_apply (b := (ρ, θ))
    hu (contDiff_polarMap 2).contDiffAt (0, 1) (0, 1)
  rw [h2, fderiv_polarMap_zero_one, fderiv_fderiv_polarMap_zero_one]
  have hvec : (-ρ * Real.cos θ, -ρ * Real.sin θ) = (-ρ) • (Real.cos θ, Real.sin θ) := by
    ext <;> simp
  have hu1 : DifferentiableAt ℝ u (ρ * Real.cos θ, ρ * Real.sin θ) :=
    hu.differentiableAt (by norm_num)
  rw [hvec, map_smul, Complex.real_smul, ← fderiv_polarMap_one_zero ρ θ,
    ← fderiv_comp_polarMap_apply u hu1 (1, 0)]
  have hp1 : DifferentiableAt ℝ (u ∘ polarMap) (ρ, θ) :=
    hu1.comp (ρ, θ) ((contDiff_polarMap 1).contDiffAt.differentiableAt one_ne_zero)
  rw [← (TauCeti.hasDerivAt_slice_left hp1).deriv]
  have hcomp : deriv (fun s ↦ (u ∘ polarMap) (s, θ)) ρ =
      deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ := rfl
  rw [hcomp]
  dsimp only [polarMap]
  simp only [Complex.ofReal_neg]
  ring

private lemma laplacian2D_polar_alg (bxx bxy byx byy b_r c s ρ : ℂ)
    (hρ : ρ ≠ 0) (hsc : c ^ 2 + s ^ 2 = 1) :
    bxx + byy =
      (c ^ 2 * bxx + c * s * (bxy + byx) + s ^ 2 * byy) +
        (1 / ρ) * b_r +
        (1 / ρ ^ 2) *
          (ρ ^ 2 * (s ^ 2 * bxx - c * s * (bxy + byx) + c ^ 2 * byy) - ρ * b_r) := by
  have h_cancel : (1 / ρ) * b_r + (1 / ρ ^ 2) * (-ρ * b_r) = 0 := by
    field_simp [hρ]; ring
  calc bxx + byy
      = (c ^ 2 + s ^ 2) * (bxx + byy) := by rw [hsc, one_mul]
    _ = (c ^ 2 * bxx + c * s * (bxy + byx) + s ^ 2 * byy) +
          (s ^ 2 * bxx - c * s * (bxy + byx) + c ^ 2 * byy) := by ring
    _ = (c ^ 2 * bxx + c * s * (bxy + byx) + s ^ 2 * byy) +
          ((1 / ρ) * b_r + (1 / ρ ^ 2) * (-ρ * b_r)) +
          (1 / ρ ^ 2) * (ρ ^ 2 * (s ^ 2 * bxx - c * s * (bxy + byx) + c ^ 2 * byy)) := by
        rw [h_cancel, add_zero]
        field_simp [hρ]
    _ = (c ^ 2 * bxx + c * s * (bxy + byx) + s ^ 2 * byy) +
          (1 / ρ) * b_r +
          (1 / ρ ^ 2) *
            (ρ ^ 2 * (s ^ 2 * bxx - c * s * (bxy + byx) + c ^ 2 * byy) - ρ * b_r) := by
        ring

/-- Polar Laplacian identity for any `U : ℝ × ℝ → ℂ` locally agreeing with `u` in polar
coordinates near `(ρ, θ)` (`ρ ≠ 0`). -/
theorem laplacian2D_polar_of_eq {u U : ℝ × ℝ → ℂ} {ρ θ : ℝ} (hρ : ρ ≠ 0)
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ))
    (hU : ∀ᶠ q in 𝓝 (ρ, θ), U q = u (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) :
    partialX2D (fun q ↦ partialX2D u q.1 q.2) (ρ * Real.cos θ) (ρ * Real.sin θ) +
      partialY2D (fun q ↦ partialY2D u q.1 q.2) (ρ * Real.cos θ) (ρ * Real.sin θ) =
      deriv (fun r ↦ deriv (fun s ↦ U (s, θ)) r) ρ +
        ((1 / ρ : ℝ) : ℂ) * deriv (fun r ↦ U (r, θ)) ρ +
        ((1 / ρ ^ 2 : ℝ) : ℂ) * deriv (fun η ↦ deriv (fun ξ ↦ U (ρ, ξ)) η) θ := by
  have hev_r : (fun r ↦ U (r, θ)) =ᶠ[𝓝 ρ] (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hU
  have hev_dr : (fun r ↦ deriv (fun s ↦ U (s, θ)) r) =ᶠ[𝓝 ρ]
      (fun r ↦ deriv (fun s ↦ u (s * Real.cos θ, s * Real.sin θ)) r) := by
    have h_open : ∀ᶠ r in 𝓝 ρ,
        (fun s ↦ U (s, θ)) =ᶠ[𝓝 r] (fun s ↦ u (s * Real.cos θ, s * Real.sin θ)) := by
      rcases eventually_nhds_iff.mp hU with ⟨O, hOU, hOopen, hOmem⟩
      have hO_r : O ∈ 𝓝 (ρ, θ) := hOopen.mem_nhds hOmem
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hO_r] with r hr
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hOopen.mem_nhds hr)] with s hs
      exact hOU (s, θ) hs
    filter_upwards [h_open] with r hr
    exact hr.deriv_eq
  have hev_dθ : (fun η ↦ deriv (fun ξ ↦ U (ρ, ξ)) η) =ᶠ[𝓝 θ]
      (fun η ↦ deriv (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) η) := by
    rcases eventually_nhds_iff.mp hU with ⟨O, hOU, hOopen, hOmem⟩
    have hO_θ : O ∈ 𝓝 (ρ, θ) := hOopen.mem_nhds hOmem
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hO_θ] with η hη
    have h_ξ : (fun ξ ↦ U (ρ, ξ)) =ᶠ[𝓝 η] (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hOopen.mem_nhds hη)] with ξ hξ
      exact hOU (ρ, ξ) hξ
    exact h_ξ.deriv_eq
  rw [hev_r.deriv_eq, hev_dr.deriv_eq, hev_dθ.deriv_eq]
  rw [partialX2D_partialX2D_eq_fderiv hu, partialY2D_partialY2D_eq_fderiv hu,
    deriv_deriv_polar_radial hu, deriv_deriv_polar_angular hu]
  set B := fderiv ℝ (fderiv ℝ u) (ρ * Real.cos θ, ρ * Real.sin θ)
  have hv1 : (Real.cos θ, Real.sin θ) = Real.cos θ • (1, 0) + Real.sin θ • (0, 1) := by
    ext <;> simp
  have hv2 : (-ρ * Real.sin θ, ρ * Real.cos θ) =
      (-ρ * Real.sin θ) • (1, 0) + (ρ * Real.cos θ) • (0, 1) := by
    ext <;> simp
  have hB1 : B (Real.cos θ, Real.sin θ) (Real.cos θ, Real.sin θ) =
      (Real.cos θ : ℂ) ^ 2 * B (1, 0) (1, 0) +
      ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) * (B (1, 0) (0, 1) + B (0, 1) (1, 0)) +
      (Real.sin θ : ℂ) ^ 2 * B (0, 1) (0, 1) := by
    rw [hv1, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, map_add, map_smul, Complex.real_smul]
    ring
  have hB2 : B (-ρ * Real.sin θ, ρ * Real.cos θ) (-ρ * Real.sin θ, ρ * Real.cos θ) =
      (ρ : ℂ) ^ 2 * ((Real.sin θ : ℂ) ^ 2 * B (1, 0) (1, 0) -
        ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) * (B (1, 0) (0, 1) + B (0, 1) (1, 0)) +
        (Real.cos θ : ℂ) ^ 2 * B (0, 1) (0, 1)) := by
    rw [hv2, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, map_add, map_smul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_neg]
    ring
  rw [hB1, hB2]
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq θ
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
  exact laplacian2D_polar_alg (B (1, 0) (1, 0)) (B (1, 0) (0, 1)) (B (0, 1) (1, 0))
    (B (0, 1) (0, 1)) (deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ)
    (Real.cos θ : ℂ) (Real.sin θ : ℂ) (ρ : ℂ) hρc hsc

/-- Polar Laplacian identity for `U (r, θ) := u (r * cos θ, r * sin θ)` (`ρ ≠ 0`). -/
theorem laplacian2D_polar {u : ℝ × ℝ → ℂ} {ρ θ : ℝ} (hρ : ρ ≠ 0)
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ)) :
    partialX2D (fun q ↦ partialX2D u q.1 q.2) (ρ * Real.cos θ) (ρ * Real.sin θ) +
      partialY2D (fun q ↦ partialY2D u q.1 q.2) (ρ * Real.cos θ) (ρ * Real.sin θ) =
      deriv (fun r ↦ deriv (fun s ↦ u (s * Real.cos θ, s * Real.sin θ)) r) ρ +
        ((1 / ρ : ℝ) : ℂ) * deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ +
        ((1 / ρ ^ 2 : ℝ) : ℂ) *
          deriv (fun η ↦ deriv (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) η) θ :=
  laplacian2D_polar_of_eq hρ hu (Eventually.of_forall fun _ ↦ rfl)

/-- Polar Laplacian identity for a locally separated product `(P r : ℂ) * Φ θ`. -/
theorem laplacian2D_polar_product {u : ℝ × ℝ → ℂ} {P : ℝ → ℝ} {Φ : ℝ → ℂ} {ρ θ : ℝ}
    (hρ : ρ ≠ 0) (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ))
    (hP : ContDiffAt ℝ 2 P ρ)
    (hprod : ∀ᶠ q in 𝓝 (ρ, θ), u (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
      (P q.1 : ℂ) * Φ q.2) :
    partialX2D (fun q ↦ partialX2D u q.1 q.2) (ρ * Real.cos θ) (ρ * Real.sin θ) +
      partialY2D (fun q ↦ partialY2D u q.1 q.2) (ρ * Real.cos θ) (ρ * Real.sin θ) =
      ((deriv (deriv P) ρ : ℝ) : ℂ) * Φ θ +
        ((1 / ρ : ℝ) : ℂ) * (((deriv P ρ : ℝ) : ℂ) * Φ θ) +
        ((1 / ρ ^ 2 : ℝ) : ℂ) * ((P ρ : ℂ) * deriv (deriv Φ) θ) := by
  have hL := laplacian2D_polar_of_eq hρ hu (U := fun q ↦ (P q.1 : ℂ) * Φ q.2)
    (hprod.mono fun _ h ↦ h.symm)
  have hP1 : deriv (fun r ↦ (P r : ℂ) * Φ θ) ρ = ((deriv P ρ : ℝ) : ℂ) * Φ θ := by
    have hd : HasDerivAt (fun r ↦ (P r : ℂ) * Φ θ) (((deriv P ρ : ℝ) : ℂ) * Φ θ) ρ :=
      ((hP.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).mul_const (Φ θ)
    exact hd.deriv
  have hP2 : deriv (fun r ↦ deriv (fun s ↦ (P s : ℂ) * Φ θ) r) ρ =
      ((deriv (deriv P) ρ : ℝ) : ℂ) * Φ θ := by
    have hev : (fun r ↦ deriv (fun s ↦ (P s : ℂ) * Φ θ) r) =ᶠ[𝓝 ρ]
        (fun r ↦ ((deriv P r : ℝ) : ℂ) * Φ θ) := by
      filter_upwards [hP.eventually (by norm_num)] with r hr
      exact (((hr.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).mul_const (Φ θ)).deriv
    rw [hev.deriv_eq]
    exact (((hasDerivAt_deriv_of_contDiffAt hP).ofReal_comp).mul_const (Φ θ)).deriv
  have hΦ2 : deriv (fun η ↦ deriv (fun ξ ↦ (P ρ : ℂ) * Φ ξ) η) θ =
      (P ρ : ℂ) * deriv (deriv Φ) θ := by
    simp_rw [deriv_const_mul_field]
  rw [hL, hP1, hP2, hΦ2]

/-- Smoothness of `p ↦ √(p.1^2 + p.2^2)` away from `(0, 0)`. -/
theorem contDiffAt_sqrt_sq_add_sq {p : ℝ × ℝ} (hp : p ≠ (0, 0)) (n : ℕ∞ω) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) p := by
  have hne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro h
    apply hp
    have hx : p.1 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
    have hy : p.2 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext (sq_eq_zero_iff.mp hx) (sq_eq_zero_iff.mp hy)
  exact ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hne

/-- Smoothness of a radial composition `p ↦ M (√(p.1^2 + p.2^2))` at `(ρ * cos θ, ρ * sin θ)`. -/
theorem contDiffAt_radial {M : ℝ → ℝ} {ρ θ : ℝ} (hρ : 0 < ρ) {n : ℕ∞ω}
    (hM : ContDiffAt ℝ n M ρ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)))
      (ρ * Real.cos θ, ρ * Real.sin θ) := by
  have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  have hp : (ρ * Real.cos θ, ρ * Real.sin θ) ≠ (0, 0) := by
    intro heq
    have h0 : ρ ^ 2 = 0 := by
      have hx : ρ * Real.cos θ = 0 := congrArg Prod.fst heq
      have hy : ρ * Real.sin θ = 0 := congrArg Prod.snd heq
      rw [← hsq, hx, hy]; norm_num
    exact hρ.ne' (sq_eq_zero_iff.mp h0)
  have hr : Real.sqrt ((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2) = ρ := by
    rw [hsq, Real.sqrt_sq hρ.le]
  rw [← hr] at hM
  exact ContDiffAt.comp (x := (ρ * Real.cos θ, ρ * Real.sin θ)) hM (contDiffAt_sqrt_sq_add_sq hp n)

private lemma polar_radial_eq_fst {M : ℝ → ℝ} {ρ θ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (ρ, θ),
      (M (Real.sqrt ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2)) : ℂ) =
        (M q.1 : ℂ) := by
  filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hρ)] with q hq
  have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
    linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2
  rw [hsq, Real.sqrt_sq hq.le]

/-- Radial `x`-partial derivative `∂_x M(r) = cos θ * M'(ρ)` (`0 < ρ`). -/
theorem partialX2D_radial {M : ℝ → ℝ} {ρ θ : ℝ} (hρ : 0 < ρ) (hM : ContDiffAt ℝ 1 M ρ) :
    deriv (fun t ↦ M (Real.sqrt (t ^ 2 + (ρ * Real.sin θ) ^ 2))) (ρ * Real.cos θ) =
      Real.cos θ * deriv M ρ := by
  let uM : ℝ × ℝ → ℂ := fun q ↦ (M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) : ℂ)
  have hm_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)))
      (ρ * Real.cos θ, ρ * Real.sin θ) := contDiffAt_radial hρ hM
  have huM : DifferentiableAt ℝ uM (ρ * Real.cos θ, ρ * Real.sin θ) :=
    (hm_cd.continuousLinearMap_comp Complex.ofRealCLM).differentiableAt one_ne_zero
  have hX := partialX2D_polar hρ.ne' huM
  have hev_r : (fun r ↦ uM (r * Real.cos θ, r * Real.sin θ)) =ᶠ[𝓝 ρ] (fun r ↦ (M r : ℂ)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (polar_radial_eq_fst hρ)
  have hev_θ : (fun η ↦ uM (ρ * Real.cos η, ρ * Real.sin η)) =ᶠ[𝓝 θ] (fun _ ↦ (M ρ : ℂ)) := by
    have hsq (η : ℝ) : (ρ * Real.cos η) ^ 2 + (ρ * Real.sin η) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq η
    filter_upwards with η
    simp [uM, hsq η, Real.sqrt_sq hρ.le]
  rw [hev_r.deriv_eq, hev_θ.deriv_eq, deriv_const'] at hX
  have hMr : deriv (fun r ↦ (M r : ℂ)) ρ = ((deriv M ρ : ℝ) : ℂ) :=
    ((hM.differentiableAt one_ne_zero).hasDerivAt.ofReal_comp).deriv
  have hXc : partialX2D uM (ρ * Real.cos θ) (ρ * Real.sin θ) =
      ((Real.cos θ * deriv M ρ : ℝ) : ℂ) := by
    rw [hX, hMr]; simp only [Complex.ofReal_mul]; ring
  have h_ofReal : partialX2D uM (ρ * Real.cos θ) (ρ * Real.sin θ) =
      ((deriv (fun t ↦ M (Real.sqrt (t ^ 2 + (ρ * Real.sin θ) ^ 2)))
        (ρ * Real.cos θ) : ℝ) : ℂ) := by
    rw [partialX2D_def]
    have hdiff : DifferentiableAt ℝ
        (fun t ↦ M (Real.sqrt (t ^ 2 + (ρ * Real.sin θ) ^ 2))) (ρ * Real.cos θ) :=
      (TauCeti.hasDerivAt_slice_left (hm_cd.differentiableAt one_ne_zero)).differentiableAt
    exact (hdiff.hasDerivAt.ofReal_comp).deriv
  exact Complex.ofReal_inj.mp (h_ofReal.symm.trans hXc)

/-- Radial `y`-partial derivative `∂_y M(r) = sin θ * M'(ρ)` (`0 < ρ`). -/
theorem partialY2D_radial {M : ℝ → ℝ} {ρ θ : ℝ} (hρ : 0 < ρ) (hM : ContDiffAt ℝ 1 M ρ) :
    deriv (fun t ↦ M (Real.sqrt ((ρ * Real.cos θ) ^ 2 + t ^ 2))) (ρ * Real.sin θ) =
      Real.sin θ * deriv M ρ := by
  let uM : ℝ × ℝ → ℂ := fun q ↦ (M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) : ℂ)
  have hm_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)))
      (ρ * Real.cos θ, ρ * Real.sin θ) := contDiffAt_radial hρ hM
  have huM : DifferentiableAt ℝ uM (ρ * Real.cos θ, ρ * Real.sin θ) :=
    (hm_cd.continuousLinearMap_comp Complex.ofRealCLM).differentiableAt one_ne_zero
  have hY := partialY2D_polar hρ.ne' huM
  have hev_r : (fun r ↦ uM (r * Real.cos θ, r * Real.sin θ)) =ᶠ[𝓝 ρ] (fun r ↦ (M r : ℂ)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (polar_radial_eq_fst hρ)
  have hev_θ : (fun η ↦ uM (ρ * Real.cos η, ρ * Real.sin η)) =ᶠ[𝓝 θ] (fun _ ↦ (M ρ : ℂ)) := by
    have hsq (η : ℝ) : (ρ * Real.cos η) ^ 2 + (ρ * Real.sin η) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq η
    filter_upwards with η
    simp [uM, hsq η, Real.sqrt_sq hρ.le]
  rw [hev_r.deriv_eq, hev_θ.deriv_eq, deriv_const'] at hY
  have hMr : deriv (fun r ↦ (M r : ℂ)) ρ = ((deriv M ρ : ℝ) : ℂ) :=
    ((hM.differentiableAt one_ne_zero).hasDerivAt.ofReal_comp).deriv
  have hYc : partialY2D uM (ρ * Real.cos θ) (ρ * Real.sin θ) =
      ((Real.sin θ * deriv M ρ : ℝ) : ℂ) := by
    rw [hY, hMr]; simp only [Complex.ofReal_mul]; ring
  have h_ofReal : partialY2D uM (ρ * Real.cos θ) (ρ * Real.sin θ) =
      ((deriv (fun t ↦ M (Real.sqrt ((ρ * Real.cos θ) ^ 2 + t ^ 2)))
        (ρ * Real.sin θ) : ℝ) : ℂ) := by
    rw [partialY2D_def]
    have hdiff : DifferentiableAt ℝ
        (fun t ↦ M (Real.sqrt ((ρ * Real.cos θ) ^ 2 + t ^ 2))) (ρ * Real.sin θ) :=
      (TauCeti.hasDerivAt_slice_right (hm_cd.differentiableAt one_ne_zero)).differentiableAt
    exact (hdiff.hasDerivAt.ofReal_comp).deriv
  exact Complex.ofReal_inj.mp (h_ofReal.symm.trans hYc)

/-- Gradient squared norm of a radial function: `(∂_x M(r))^2 + (∂_y M(r))^2 = (M'(ρ))^2`. -/
theorem sq_grad_radial {M : ℝ → ℝ} {ρ θ : ℝ} (hρ : 0 < ρ) (hM : ContDiffAt ℝ 1 M ρ) :
    deriv (fun t ↦ M (Real.sqrt (t ^ 2 + (ρ * Real.sin θ) ^ 2))) (ρ * Real.cos θ) ^ 2 +
      deriv (fun t ↦ M (Real.sqrt ((ρ * Real.cos θ) ^ 2 + t ^ 2))) (ρ * Real.sin θ) ^ 2 =
      deriv M ρ ^ 2 := by
  rw [partialX2D_radial hρ hM, partialY2D_radial hρ hM]
  linear_combination (deriv M ρ ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Directional inner product `∇M(r) · ∇u = M'(ρ) ∂_ρ U` for radial `M` (`0 < ρ`). -/
theorem grad_radial_dot_grad {M : ℝ → ℝ} {u : ℝ × ℝ → ℂ} {ρ θ : ℝ} (hρ : 0 < ρ)
    (hM : ContDiffAt ℝ 1 M ρ) (hu : DifferentiableAt ℝ u (ρ * Real.cos θ, ρ * Real.sin θ)) :
    ((deriv (fun t ↦ M (Real.sqrt (t ^ 2 + (ρ * Real.sin θ) ^ 2)))
        (ρ * Real.cos θ) : ℝ) : ℂ) *
        partialX2D u (ρ * Real.cos θ) (ρ * Real.sin θ) +
      ((deriv (fun t ↦ M (Real.sqrt ((ρ * Real.cos θ) ^ 2 + t ^ 2)))
        (ρ * Real.sin θ) : ℝ) : ℂ) *
        partialY2D u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      ((deriv M ρ : ℝ) : ℂ) * deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ := by
  rw [partialX2D_radial hρ hM, partialY2D_radial hρ hM, deriv_polar_radial hu]
  simp only [Complex.ofReal_mul]
  ring

/-- Radial Laplacian `Δ(M(r)) = M''(ρ) + M'(ρ) / ρ` for `0 < ρ`. -/
theorem laplacian2D_radial {M : ℝ → ℝ} {ρ θ : ℝ} (hρ : 0 < ρ) (hM : ContDiffAt ℝ 2 M ρ) :
    deriv (fun t ↦ deriv (fun s ↦ M (Real.sqrt (s ^ 2 + (ρ * Real.sin θ) ^ 2))) t)
        (ρ * Real.cos θ) +
      deriv (fun t ↦ deriv (fun s ↦ M (Real.sqrt ((ρ * Real.cos θ) ^ 2 + s ^ 2))) t)
        (ρ * Real.sin θ) =
      deriv (deriv M) ρ + deriv M ρ / ρ := by
  let mCart : ℝ × ℝ → ℝ := fun q ↦ M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))
  let uM : ℝ × ℝ → ℂ := fun q ↦ (mCart q : ℂ)
  have hmCart : ContDiffAt ℝ 2 mCart (ρ * Real.cos θ, ρ * Real.sin θ) := contDiffAt_radial hρ hM
  have huM : ContDiffAt ℝ 2 uM (ρ * Real.cos θ, ρ * Real.sin θ) :=
    hmCart.continuousLinearMap_comp Complex.ofRealCLM
  have hL := laplacian2D_polar_of_eq hρ.ne' huM (U := fun q ↦ (M q.1 : ℂ))
    ((polar_radial_eq_fst hρ).mono fun _ h ↦ h.symm)
  have h_x : partialX2D (fun q ↦ partialX2D uM q.1 q.2) (ρ * Real.cos θ) (ρ * Real.sin θ) =
      ((deriv (fun t ↦ deriv (fun s ↦ mCart (s, ρ * Real.sin θ)) t)
        (ρ * Real.cos θ) : ℝ) : ℂ) := by
    have hev1 : (fun t ↦ partialX2D uM t (ρ * Real.sin θ)) =ᶠ[𝓝 (ρ * Real.cos θ)]
        (fun t ↦ ((deriv (fun s ↦ mCart (s, ρ * Real.sin θ)) t : ℝ) : ℂ)) := by
      have hm_ev : ∀ᶠ q in 𝓝 (ρ * Real.cos θ, ρ * Real.sin θ), ContDiffAt ℝ 2 mCart q :=
        hmCart.eventually (by norm_num)
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hm_ev] with t ht
      rw [partialX2D_def]
      exact ((TauCeti.hasDerivAt_slice_left
        (ht.differentiableAt (by norm_num))).differentiableAt.hasDerivAt.ofReal_comp).deriv
    rw [partialX2D_def, hev1.deriv_eq]
    have hm1 : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ mCart (s, ρ * Real.sin θ)) t)
        (ρ * Real.cos θ) := by
      have hev_f : (fun t ↦ deriv (fun s ↦ mCart (s, ρ * Real.sin θ)) t) =ᶠ[𝓝 (ρ * Real.cos θ)]
          (fun t ↦ fderiv ℝ mCart (t, ρ * Real.sin θ) (1, 0)) := by
        filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
          (hmCart.eventually (by norm_num))] with t ht
        exact (TauCeti.hasDerivAt_slice_left (ht.differentiableAt (by norm_num))).deriv
      rw [hev_f.differentiableAt_iff]
      exact (TauCeti.hasDerivAt_fderiv_apply_fst
        ((hmCart.fderiv_right (m :=
          1) le_rfl).differentiableAt one_ne_zero) (1, 0)).differentiableAt
    exact (hm1.hasDerivAt.ofReal_comp).deriv
  have h_y : partialY2D (fun q ↦ partialY2D uM q.1 q.2) (ρ * Real.cos θ) (ρ * Real.sin θ) =
      ((deriv (fun t ↦ deriv (fun s ↦ mCart (ρ * Real.cos θ, s)) t)
        (ρ * Real.sin θ) : ℝ) : ℂ) := by
    have hev1 : (fun t ↦ partialY2D uM (ρ * Real.cos θ) t) =ᶠ[𝓝 (ρ * Real.sin θ)]
        (fun t ↦ ((deriv (fun s ↦ mCart (ρ * Real.cos θ, s)) t : ℝ) : ℂ)) := by
      have hm_ev : ∀ᶠ q in 𝓝 (ρ * Real.cos θ, ρ * Real.sin θ), ContDiffAt ℝ 2 mCart q :=
        hmCart.eventually (by norm_num)
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hm_ev] with t ht
      rw [partialY2D_def]
      exact ((TauCeti.hasDerivAt_slice_right
        (ht.differentiableAt (by norm_num))).differentiableAt.hasDerivAt.ofReal_comp).deriv
    rw [partialY2D_def, hev1.deriv_eq]
    have hm1 : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ mCart (ρ * Real.cos θ, s)) t)
        (ρ * Real.sin θ) := by
      have hev_f : (fun t ↦ deriv (fun s ↦ mCart (ρ * Real.cos θ, s)) t) =ᶠ[𝓝 (ρ * Real.sin θ)]
          (fun t ↦ fderiv ℝ mCart (ρ * Real.cos θ, t) (0, 1)) := by
        filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
          (hmCart.eventually (by norm_num))] with t ht
        exact (TauCeti.hasDerivAt_slice_right (ht.differentiableAt (by norm_num))).deriv
      rw [hev_f.differentiableAt_iff]
      exact (TauCeti.hasDerivAt_fderiv_apply_snd
        ((hmCart.fderiv_right (m :=
          1) le_rfl).differentiableAt one_ne_zero) (0, 1)).differentiableAt
    exact (hm1.hasDerivAt.ofReal_comp).deriv
  have hM1 : deriv (fun r ↦ (M r : ℂ)) ρ = ((deriv M ρ : ℝ) : ℂ) :=
    ((hM.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).deriv
  have hM2 : deriv (fun r ↦ deriv (fun s ↦ (M s : ℂ)) r) ρ = ((deriv (deriv M) ρ : ℝ) : ℂ) := by
    have hev : (fun r ↦ deriv (fun s ↦ (M s : ℂ)) r) =ᶠ[𝓝 ρ]
        (fun r ↦ ((deriv M r : ℝ) : ℂ)) := by
      filter_upwards [hM.eventually (by norm_num)] with r hr
      exact ((hr.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).deriv
    rw [hev.deriv_eq]
    exact ((hasDerivAt_deriv_of_contDiffAt hM).ofReal_comp).deriv
  have hMθ : deriv (fun η ↦ deriv (fun ξ ↦ (M ρ : ℂ)) η) θ = 0 := by simp
  rw [h_x, h_y, hM1, hM2, hMθ, mul_zero, add_zero] at hL
  norm_cast at hL
  simpa [mCart, div_eq_inv_mul] using hL

end PolarCalculus

section VonRoosPolarReduction

private lemma vonRoos_1d_alg (q h34 g g' g'' v v' v'' : ℂ) (hg : g ≠ 0) (hq : q * h34 = g⁻¹) :
    q * (-(3 / 4) * (h34 / g) * g' * (v' - 1 / 4 * (g' / g) * v) +
        h34 * (v'' - (1 / 4 * ((g'' * g - g' * g') / g ^ 2) * v + 1 / 4 * (g' / g) * v'))) =
      g⁻¹ * (v'' - (g' / g) * v' + (-(1 / 4) * (g'' / g) + (7 / 16) * (g' / g) ^ 2) * v) := by
  calc q * (-(3 / 4) * (h34 / g) * g' * (v' - 1 / 4 * (g' / g) * v) +
          h34 * (v'' - (1 / 4 * ((g'' * g - g' * g') / g ^ 2) * v + 1 / 4 * (g' / g) * v')))
      = (q * h34) * (-(3 / 4) * (g' / g) * (v' - 1 / 4 * (g' / g) * v) +
          (v'' - (1 / 4 * ((g'' * g - g' * g') / g ^ 2) * v + 1 / 4 * (g' / g) * v'))) := by
        ring
    _ = g⁻¹ * (v'' - (g' / g) * v' + (-(1 / 4) * (g'' / g) + (7 / 16) * (g' / g) ^ 2) * v) := by
        rw [hq]
        field_simp [hg]
        ring

private lemma vonRoos_1d_expand {g : ℝ → ℝ} {v : ℝ → ℂ} {x : ℝ} (hg : ContDiffAt ℝ 2 g x)
    (hg_pos : 0 < g x) (hv : ContDiffAt ℝ 2 v x) :
    ((g x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      deriv (fun t ↦ ((g t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        deriv (fun s ↦ ((g s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * v s) t) x =
      (g x : ℂ)⁻¹ * (deriv (deriv v) x - ((deriv g x / g x : ℝ) : ℂ) * deriv v x +
        ((-(1 / 4 : ℝ) * (deriv (deriv g) x / g x) +
          (7 / 16 : ℝ) * (deriv g x / g x) ^ 2 : ℝ) : ℂ) * v x) := by
  have hg_ev : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ 2 g s := hg.eventually (by norm_num)
  have hv_ev : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ 2 v s := hv.eventually (by norm_num)
  have hpos_ev : ∀ᶠ s in 𝓝 x, 0 < g s := hg.continuousAt.eventually (Ioi_mem_nhds hg_pos)
  have hd_inner : (fun t ↦ ((g t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      deriv (fun s ↦ ((g s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * v s) t) =ᶠ[𝓝 x]
      (fun t ↦ ((g t ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        (deriv v t - (1 / 4 : ℂ) * ((deriv g t / g t : ℝ) : ℂ) * v t)) := by
    filter_upwards [hg_ev, hv_ev, hpos_ev] with t hgt hvt htpos
    have hgdt : HasDerivAt g (deriv g t) t := (hgt.differentiableAt (by norm_num)).hasDerivAt
    have hvdt : HasDerivAt v (deriv v t) t := (hvt.differentiableAt (by norm_num)).hasDerivAt
    have hq_real : HasDerivAt (fun s ↦ g s ^ (-(1 / 4 : ℝ)))
        (-(1 / 4 : ℝ) * g t ^ (-(1 / 4 : ℝ) - 1) * deriv g t) t :=
      (Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).comp t hgdt
    have hq_c : HasDerivAt (fun s ↦ ((g s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ))
        ((-(1 / 4 : ℝ) * (g t ^ (-(1 / 4 : ℝ)) / g t) * deriv g t : ℝ) : ℂ) t := by
      have hpow : g t ^ (-(1 / 4 : ℝ) - 1) = g t ^ (-(1 / 4 : ℝ)) / g t := by
        rw [Real.rpow_sub htpos, Real.rpow_one]
      exact hq_real.ofReal_comp.congr_deriv (by rw [hpow])
    have hprod : deriv (fun s ↦ ((g s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * v s) t =
        ((-(1 / 4 : ℝ) * (g t ^ (-(1 / 4 : ℝ)) / g t) * deriv g t : ℝ) : ℂ) * v t +
          ((g t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * deriv v t :=
      (hq_c.mul hvdt).deriv
    rw [hprod]
    have hcomb : g t ^ (-(1 / 2 : ℝ)) * g t ^ (-(1 / 4 : ℝ)) = g t ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add htpos]; norm_num
    have hgt_ne : (g t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    calc ((g t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((-(1 / 4 : ℝ) * (g t ^ (-(1 / 4 : ℝ)) / g t) * deriv g t : ℝ) : ℂ) * v t +
            ((g t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * deriv v t)
        = (((g t ^ (-(1 / 2 : ℝ)) * g t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) *
            (deriv v t - (1 / 4 : ℂ) * ((deriv g t / g t : ℝ) : ℂ) * v t) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
            Complex.ofReal_one, Complex.ofReal_ofNat]
          field_simp [hgt_ne]; ring
      _ = ((g t ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
            (deriv v t - (1 / 4 : ℂ) * ((deriv g t / g t : ℝ) : ℂ) * v t) := by rw [hcomb]
  rw [hd_inner.deriv_eq]
  have hgx_ne : g x ≠ 0 := hg_pos.ne'
  have hgxc_ne : (g x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgx_ne
  have hgdx : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hgddx : HasDerivAt (deriv g) (deriv (deriv g) x) x := hasDerivAt_deriv_of_contDiffAt hg
  have hvdx : HasDerivAt v (deriv v x) x := (hv.differentiableAt (by norm_num)).hasDerivAt
  have hvddx : HasDerivAt (deriv v) (deriv (deriv v) x) x := hasDerivAt_deriv_of_contDiffAt hv
  have hrpow34 : HasDerivAt (fun t ↦ ((g t ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ))
      ((-(3 / 4 : ℝ) * (g x ^ (-(3 / 4 : ℝ)) / g x) * deriv g x : ℝ) : ℂ) x := by
    have hpow : g x ^ (-(3 / 4 : ℝ) - 1) = g x ^ (-(3 / 4 : ℝ)) / g x := by
      rw [Real.rpow_sub hg_pos, Real.rpow_one]
    exact ((Real.hasDerivAt_rpow_const (p := -(3 / 4 : ℝ))
      (Or.inl hgx_ne)).comp x hgdx).ofReal_comp.congr_deriv (by rw [hpow])
  have hdiv_g : HasDerivAt (fun t ↦ ((deriv g t / g t : ℝ) : ℂ))
      (((deriv (deriv g) x * g x - deriv g x * deriv g x) / g x ^ 2 : ℝ) : ℂ) x :=
    (hgddx.div hgdx hgx_ne).ofReal_comp
  have hbracket : HasDerivAt (fun t ↦ deriv v t - (1 / 4 : ℂ) * ((deriv g t / g t : ℝ) : ℂ) * v t)
      (deriv (deriv v) x -
        ((1 / 4 : ℂ) * (((deriv (deriv g) x * g x - deriv g x * deriv g x) / g x ^ 2 : ℝ) : ℂ) *
            v x +
          (1 / 4 : ℂ) * ((deriv g x / g x : ℝ) : ℂ) * deriv v x)) x :=
    hvddx.sub ((hdiv_g.const_mul (1 / 4 : ℂ)).mul hvdx)
  have hmul : deriv (fun t ↦ ((g t ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
      (deriv v t - (1 / 4 : ℂ) * ((deriv g t / g t : ℝ) : ℂ) * v t)) x =
      ((-(3 / 4 : ℝ) * (g x ^ (-(3 / 4 : ℝ)) / g x) * deriv g x : ℝ) : ℂ) *
        (deriv v x - (1 / 4 : ℂ) * ((deriv g x / g x : ℝ) : ℂ) * v x) +
        ((g x ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
          (deriv (deriv v) x -
            ((1 / 4 : ℂ) * (((deriv (deriv g) x * g x - deriv g x * deriv g x) / g x ^ 2 : ℝ) : ℂ) *
                v x +
              (1 / 4 : ℂ) * ((deriv g x / g x : ℝ) : ℂ) * deriv v x)) :=
    (hrpow34.mul hbracket).deriv
  rw [hmul]
  have hcomb_x : g x ^ (-(1 / 4 : ℝ)) * g x ^ (-(3 / 4 : ℝ)) = (g x)⁻¹ := by
    rw [← Real.rpow_add hg_pos, show -(1 / 4 : ℝ) + -(3 / 4 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hcomb_c : ((g x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((g x ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) =
      (g x : ℂ)⁻¹ := by
    exact_mod_cast hcomb_x
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  exact vonRoos_1d_alg ((g x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ((g x ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ)
    (Complex.ofReal (g x)) (Complex.ofReal (deriv g x)) (Complex.ofReal (deriv (deriv g) x))
    (v x) (deriv v x) (deriv (deriv v) x)
    hgxc_ne hcomb_c

private lemma vonRoos_polar_alg (ℏ M M' M'' ρ gx' gy' gx'' gy'' vx' vy' vxx vyy u u_r u_rr u_θθ : ℂ)
    (hM : M ≠ 0) (hρ : ρ ≠ 0)
    (hdot : gx' * vx' + gy' * vy' = M' * u_r)
    (hlapM : gx'' + gy'' = M'' + M' / ρ)
    (hgradM : gx' ^ 2 + gy' ^ 2 = M' ^ 2)
    (hlapu : vxx + vyy = u_rr + (1 / ρ) * u_r + (1 / ρ ^ 2) * u_θθ) :
    -(ℏ ^ 2 / 2) *
        (M⁻¹ * (vxx - (gx' / M) * vx' + (-(1 / 4) * (gx'' / M) + (7 / 16) * (gx' / M) ^ 2) * u) +
         M⁻¹ * (vyy - (gy' / M) * vy' + (-(1 / 4) * (gy'' / M) + (7 / 16) * (gy' / M) ^ 2) * u)) =
      -(ℏ ^ 2 / (2 * M)) *
        (u_rr + (1 / ρ - M' / M) * u_r +
          (-(1 / 4) * (M'' / M) + (7 / 16) * (M' / M) ^ 2 - (1 / 4) * (1 / ρ) * (M' / M)) * u +
          (1 / ρ ^ 2) * u_θθ) := by
  calc -(ℏ ^ 2 / 2) *
        (M⁻¹ * (vxx - (gx' / M) * vx' + (-(1 / 4) * (gx'' / M) + (7 / 16) * (gx' / M) ^ 2) * u) +
         M⁻¹ * (vyy - (gy' / M) * vy' + (-(1 / 4) * (gy'' / M) + (7 / 16) * (gy' / M) ^ 2) * u))
      = -(ℏ ^ 2 / (2 * M)) *
          ((vxx + vyy) - (gx' * vx' + gy' * vy') / M +
            (-(1 / 4) * (gx'' + gy'') / M + (7 / 16) * (gx' ^ 2 + gy' ^ 2) / M ^ 2) * u) := by
        field_simp [hM]; ring
    _ = -(ℏ ^ 2 / (2 * M)) *
          (u_rr + (1 / ρ - M' / M) * u_r +
            (-(1 / 4) * (M'' / M) + (7 / 16) * (M' / M) ^ 2 - (1 / 4) * (1 / ρ) * (M' / M)) * u +
            (1 / ρ ^ 2) * u_θθ) := by
        rw [hlapu, hdot, hlapM, hgradM]
        field_simp [hM, hρ]
        ring

private lemma vonRoosCanKinetic2D_eq_sum_1d (M : ℝ → ℝ) (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    vonRoosCanKinetic2D M ℏ u x y =
      -((ℏ : ℂ) ^ 2 / 2) *
        (((M (Real.sqrt (x ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
            deriv (fun t ↦ ((M (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              deriv (fun s ↦ ((M (Real.sqrt (s ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
                u (s, y)) t) x +
          ((M (Real.sqrt (x ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
            deriv (fun t ↦ ((M (Real.sqrt (x ^ 2 + t ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              deriv (fun s ↦ ((M (Real.sqrt (x ^ 2 + s ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
                u (x, s)) t) y) := by
  rw [vonRoosCanKinetic2D_def]
  simp only [momCanX2D_def, momCanY2D_def, partialX2D_def, partialY2D_def]
  have hx_pull :
      deriv (fun t ↦ ((M (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (-(Complex.I * (ℏ : ℂ)) *
          deriv (fun s ↦ ((M (Real.sqrt (s ^ 2 +
            y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u (s, y)) t)) x =
      -(Complex.I * (ℏ : ℂ)) *
        deriv (fun t ↦ ((M (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          deriv (fun s ↦ ((M (Real.sqrt (s ^ 2 +
            y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u (s, y)) t) x := by
    have hfun :
        (fun t ↦ ((M (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (-(Complex.I * (ℏ : ℂ)) *
            deriv (fun s ↦ ((M (Real.sqrt (s ^ 2 +
              y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u (s, y)) t)) =
        (fun t ↦ -(Complex.I * (ℏ : ℂ)) *
          (((M (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            deriv (fun s ↦ ((M (Real.sqrt (s ^ 2 +
              y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u (s, y)) t)) := by
      ext t; ring
    rw [hfun, deriv_const_mul_field]
  have hy_pull :
      deriv (fun t ↦ ((M (Real.sqrt (x ^ 2 + t ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (-(Complex.I * (ℏ : ℂ)) *
          deriv (fun s ↦ ((M (Real.sqrt (x ^ 2 +
            s ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u (x, s)) t)) y =
      -(Complex.I * (ℏ : ℂ)) *
        deriv (fun t ↦ ((M (Real.sqrt (x ^ 2 + t ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          deriv (fun s ↦ ((M (Real.sqrt (x ^ 2 +
            s ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u (x, s)) t) y := by
    have hfun :
        (fun t ↦ ((M (Real.sqrt (x ^ 2 + t ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (-(Complex.I * (ℏ : ℂ)) *
            deriv (fun s ↦ ((M (Real.sqrt (x ^ 2 +
              s ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u (x, s)) t)) =
        (fun t ↦ -(Complex.I * (ℏ : ℂ)) *
          (((M (Real.sqrt (x ^ 2 + t ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            deriv (fun s ↦ ((M (Real.sqrt (x ^ 2 +
              s ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u (x, s)) t)) := by
      ext t; ring
    rw [hfun, deriv_const_mul_field]
  rw [hx_pull, hy_pull]
  have hi2 : -(Complex.I * (ℏ : ℂ)) * -(Complex.I * (ℏ : ℂ)) = -((ℏ : ℂ) ^ 2) := by
    calc -(Complex.I * (ℏ : ℂ)) * -(Complex.I * (ℏ : ℂ))
        = (Complex.I ^ 2) * (ℏ : ℂ) ^ 2 := by ring
      _ = -((ℏ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  set T : ℂ := deriv (fun t ↦ ((M (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      deriv (fun s ↦ ((M (Real.sqrt (s ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        u (s, y)) t) x +
    deriv (fun t ↦ ((M (Real.sqrt (x ^ 2 + t ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      deriv (fun s ↦ ((M (Real.sqrt (x ^ 2 + s ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        u (x, s)) t) y
  set q : ℂ := ((M (Real.sqrt (x ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)
  linear_combination (1 / 2 : ℂ) * q * T * hi2

/-- Cylindrical von Roos kinetic operator reduction (`scheq-04`, L145-146) for any `U` matching
`u` in polar coordinates near `(ρ, θ)`. -/
theorem vonRoosCanKinetic2D_polar_of_eq {M : ℝ → ℝ} {u U : ℝ × ℝ → ℂ} {ℏ ρ θ : ℝ}
    (hρ : 0 < ρ) (hM : ContDiffAt ℝ 2 M ρ) (hM_pos : 0 < M ρ)
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ))
    (hU : ∀ᶠ q in 𝓝 (ρ, θ), U q = u (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) :
    vonRoosCanKinetic2D M ℏ u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (deriv (fun r ↦ deriv (fun s ↦ U (s, θ)) r) ρ +
          ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) * deriv (fun r ↦ U (r, θ)) ρ +
          ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
            (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
            (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) : ℝ) : ℂ) * U (ρ, θ) +
          ((1 / ρ ^ 2 : ℝ) : ℂ) * deriv (fun η ↦ deriv (fun ξ ↦ U (ρ, ξ)) η) θ) := by
  let x := ρ * Real.cos θ
  let y := ρ * Real.sin θ
  let gx : ℝ → ℝ := fun t ↦ M (Real.sqrt (t ^ 2 + y ^ 2))
  let gy : ℝ → ℝ := fun t ↦ M (Real.sqrt (x ^ 2 + t ^ 2))
  let vx : ℝ → ℂ := fun t ↦ u (t, y)
  let vy : ℝ → ℂ := fun t ↦ u (x, t)
  have hmCart : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) (x, y) :=
    contDiffAt_radial hρ hM
  have hgx : ContDiffAt ℝ 2 gx x :=
    ContDiffAt.comp (g := fun q : ℝ × ℝ ↦ M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)))
      x hmCart (contDiffAt_id.prodMk contDiffAt_const)
  have hgy : ContDiffAt ℝ 2 gy y :=
    ContDiffAt.comp (g := fun q : ℝ × ℝ ↦ M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)))
      y hmCart (contDiffAt_const.prodMk contDiffAt_id)
  have hvx : ContDiffAt ℝ 2 vx x := hu.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hvy : ContDiffAt ℝ 2 vy y := hu.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hsq : x ^ 2 + y ^ 2 = ρ ^ 2 := by
    dsimp [x, y]; linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  have hgx_val : gx x = M ρ := by simp [gx, hsq, Real.sqrt_sq hρ.le]
  have hgy_val : gy y = M ρ := by simp [gy, hsq, Real.sqrt_sq hρ.le]
  have hgx_pos : 0 < gx x := hgx_val.symm ▸ hM_pos
  have hgy_pos : 0 < gy y := hgy_val.symm ▸ hM_pos
  have h1x := vonRoos_1d_expand hgx hgx_pos hvx
  have h1y := vonRoos_1d_expand hgy hgy_pos hvy
  rw [vonRoosCanKinetic2D_eq_sum_1d M ℏ u x y]
  change -((ℏ : ℂ) ^ 2 / 2) *
      (((gx x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          deriv (fun t ↦ ((gx t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            deriv (fun s ↦ ((gx s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vx s) t) x +
        ((gy y ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          deriv (fun t ↦ ((gy t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            deriv (fun s ↦ ((gy s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vy s) t) y) = _
  rw [h1x, h1y, hgx_val, hgy_val]
  have h_lap_u := laplacian2D_polar_of_eq hρ.ne' hu hU
  have h_dot := grad_radial_dot_grad hρ (hM.of_le (by norm_num))
    (hu.differentiableAt (by norm_num))
  have h_lap_M := laplacian2D_radial (θ := θ) hρ hM
  have h_grad_M := sq_grad_radial (θ := θ) hρ (hM.of_le (by norm_num))
  have hev_r : (fun r ↦ U (r, θ)) =ᶠ[𝓝 ρ] (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hU
  have hU_at : U (ρ, θ) = u (x, y) := mem_of_mem_nhds hU
  have hdot_c : Complex.ofReal (deriv gx x) * deriv vx x +
    Complex.ofReal (deriv gy y) * deriv vy y =
      Complex.ofReal (deriv M ρ) * deriv (fun r ↦ U (r, θ)) ρ := by
    rw [hev_r.deriv_eq]
    simpa [gx, gy, vx, vy, x, y, partialX2D_def, partialY2D_def] using h_dot
  have hlap_M_c : Complex.ofReal (deriv (deriv gx) x) + Complex.ofReal (deriv (deriv gy) y) =
      Complex.ofReal (deriv (deriv M) ρ) + Complex.ofReal (deriv M ρ) / (ρ : ℂ) := by
    have h := congrArg (Complex.ofReal) h_lap_M
    simpa only [Complex.ofReal_add, Complex.ofReal_div] using h
  have hgrad_M_c : Complex.ofReal (deriv gx x) ^ 2 + Complex.ofReal (deriv gy y) ^ 2 =
      Complex.ofReal (deriv M ρ) ^ 2 := by
    have h := congrArg (Complex.ofReal) h_grad_M
    simpa only [Complex.ofReal_add, Complex.ofReal_pow] using h
  have hlap_u_c : deriv (deriv vx) x + deriv (deriv vy) y =
      deriv (fun r ↦ deriv (fun s ↦ U (s, θ)) r) ρ +
        (1 / (ρ : ℂ)) * deriv (fun r ↦ U (r, θ)) ρ +
        (1 / (ρ : ℂ) ^ 2) * deriv (fun η ↦ deriv (fun ξ ↦ U (ρ, ξ)) η) θ := by
    simpa [vx, vy, x, y, partialX2D_def, partialY2D_def, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow] using h_lap_u
  have hvx_eq : vx x = U (ρ, θ) := hU_at.symm
  have hvy_eq : vy y = U (ρ, θ) := hU_at.symm
  rw [hvx_eq, hvy_eq]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  exact vonRoos_polar_alg (ℏ : ℂ) (Complex.ofReal (M ρ)) (Complex.ofReal (deriv M ρ))
    (Complex.ofReal (deriv (deriv M) ρ)) (ρ : ℂ)
    (Complex.ofReal (deriv gx x)) (Complex.ofReal (deriv gy y))
    (Complex.ofReal (deriv (deriv gx) x)) (Complex.ofReal (deriv (deriv gy) y))
    (deriv vx x) (deriv vy y) (deriv (deriv vx) x) (deriv (deriv vy) y) (U (ρ, θ))
    (deriv (fun r ↦ U (r, θ)) ρ) (deriv (fun r ↦ deriv (fun s ↦ U (s, θ)) r) ρ)
    (deriv (fun η ↦ deriv (fun ξ ↦ U (ρ, ξ)) η) θ)
    (Complex.ofReal_ne_zero.mpr hM_pos.ne') (Complex.ofReal_ne_zero.mpr hρ.ne')
    hdot_c hlap_M_c hgrad_M_c hlap_u_c

/-- Cylindrical von Roos kinetic operator reduction (`scheq-04`, L145-146) for
`U (r, θ) = u (r * cos θ, r * sin θ)`. -/
theorem vonRoosCanKinetic2D_polar {M : ℝ → ℝ} {u : ℝ × ℝ → ℂ} {ℏ ρ θ : ℝ}
    (hρ : 0 < ρ) (hM : ContDiffAt ℝ 2 M ρ) (hM_pos : 0 < M ρ)
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ)) :
    vonRoosCanKinetic2D M ℏ u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (deriv (fun r ↦ deriv (fun s ↦ u (s * Real.cos θ, s * Real.sin θ)) r) ρ +
          ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) *
            deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ +
          ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
            (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
            (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) : ℝ) : ℂ) *
            u (ρ * Real.cos θ, ρ * Real.sin θ) +
          ((1 / ρ ^ 2 : ℝ) : ℂ) *
            deriv (fun η ↦ deriv (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) η) θ) :=
  vonRoosCanKinetic2D_polar_of_eq (U := fun q ↦ u (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
    hρ hM hM_pos hu (Eventually.of_forall fun _ ↦ rfl)

/-- Separated polar product specialization of `vonRoosCanKinetic2D_polar_of_eq` (`scheq-04`). -/
theorem vonRoosCanKinetic2D_polar_product {M : ℝ → ℝ} {u : ℝ × ℝ → ℂ} {P : ℝ → ℝ}
    {Φ : ℝ → ℂ} {ℏ ρ θ : ℝ} (hρ : 0 < ρ) (hM : ContDiffAt ℝ 2 M ρ) (hM_pos : 0 < M ρ)
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ))
    (hP : ContDiffAt ℝ 2 P ρ)
    (hprod : ∀ᶠ q in 𝓝 (ρ, θ), u (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
      (P q.1 : ℂ) * Φ q.2) :
    vonRoosCanKinetic2D M ℏ u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (((deriv (deriv P) ρ : ℝ) : ℂ) * Φ θ +
          ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) * (((deriv P ρ : ℝ) : ℂ) * Φ θ) +
          ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
            (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
            (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) : ℝ) : ℂ) * ((P ρ : ℂ) * Φ θ) +
          ((1 / ρ ^ 2 : ℝ) : ℂ) * ((P ρ : ℂ) * deriv (deriv Φ) θ)) := by
  have h_eq := vonRoosCanKinetic2D_polar_of_eq (ℏ := ℏ) hρ hM hM_pos hu
    (U := fun q ↦ (P q.1 : ℂ) * Φ q.2) (hprod.mono fun _ h ↦ h.symm)
  have hP1 : deriv (fun r ↦ (P r : ℂ) * Φ θ) ρ = ((deriv P ρ : ℝ) : ℂ) * Φ θ :=
    (((hP.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).mul_const (Φ θ)).deriv
  have hP2 : deriv (fun r ↦ deriv (fun s ↦ (P s : ℂ) * Φ θ) r) ρ =
      ((deriv (deriv P) ρ : ℝ) : ℂ) * Φ θ := by
    have hev : (fun r ↦ deriv (fun s ↦ (P s : ℂ) * Φ θ) r) =ᶠ[𝓝 ρ]
        (fun r ↦ ((deriv P r : ℝ) : ℂ) * Φ θ) := by
      filter_upwards [hP.eventually (by norm_num)] with r hr
      exact (((hr.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).mul_const (Φ θ)).deriv
    rw [hev.deriv_eq]
    exact (((hasDerivAt_deriv_of_contDiffAt hP).ofReal_comp).mul_const (Φ θ)).deriv
  have hΦ2 : deriv (fun η ↦ deriv (fun ξ ↦ (P ρ : ℂ) * Φ ξ) η) θ =
      (P ρ : ℂ) * deriv (deriv Φ) θ := by
    simp_rw [deriv_const_mul_field]
  rw [h_eq, hP1, hP2, hΦ2]

/-- Direct Cartesian-polar specialization of `vonRoosCanKinetic2D` for functions defined by
`u (x, y) = (P (√(x^2 + y^2)) : ℂ) * Φ_cart (x, y)` with `Φ_cart (r cos η, r sin η) = Φ η`
near `(ρ, θ)`. -/
theorem vonRoosCanKinetic2D_cartesian_product {M P : ℝ → ℝ} {Φ_cart : ℝ × ℝ → ℂ} {Φ : ℝ → ℂ}
    {ℏ ρ θ : ℝ} (hρ : 0 < ρ) (hM : ContDiffAt ℝ 2 M ρ) (hM_pos : 0 < M ρ)
    (hP : ContDiffAt ℝ 2 P ρ) (hΦ_cart : ContDiffAt ℝ 2 Φ_cart (ρ * Real.cos θ, ρ * Real.sin θ))
    (hΦ_eq : ∀ᶠ q in 𝓝 (ρ, θ), Φ_cart (q.1 * Real.cos q.2, q.1 * Real.sin q.2) = Φ q.2) :
    vonRoosCanKinetic2D M ℏ
        (fun q ↦ (P (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) : ℂ) * Φ_cart q)
        (ρ * Real.cos θ) (ρ * Real.sin θ) =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (((deriv (deriv P) ρ : ℝ) : ℂ) * Φ θ +
          ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) * (((deriv P ρ : ℝ) : ℂ) * Φ θ) +
          ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
            (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
            (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) : ℝ) : ℂ) * ((P ρ : ℂ) * Φ θ) +
          ((1 / ρ ^ 2 : ℝ) : ℂ) * ((P ρ : ℂ) * deriv (deriv Φ) θ)) := by
  have hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (P (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) : ℂ) * Φ_cart q)
      (ρ * Real.cos θ, ρ * Real.sin θ) :=
    ((contDiffAt_radial hρ hP).continuousLinearMap_comp Complex.ofRealCLM).mul hΦ_cart
  have hprod : ∀ᶠ q in 𝓝 (ρ, θ),
      (P (Real.sqrt ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2)) : ℂ) *
        Φ_cart (q.1 * Real.cos q.2, q.1 * Real.sin q.2) = (P q.1 : ℂ) * Φ q.2 := by
    filter_upwards [polar_radial_eq_fst (M := P) hρ, hΦ_eq] with q hPq hΦq
    rw [hPq, hΦq]
  exact vonRoosCanKinetic2D_polar_product hρ hM hM_pos hu hP hprod

end VonRoosPolarReduction
end Papers.arxiv_2605_08986
