module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia L. Celora, Marjorie Watts, Carles
   Falcó, Mohit P. Dalwadi, "A nonlinear theory for chemotactic fronts of mixed populations",
   arXiv:2606.17891 (v2), https://arxiv.org/abs/2606.17891. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_17891.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharp-Front Boundary-Layer Analysis and Exponential Matching

This module formalizes the inner boundary-layer analysis in the sharp-front regime (`D_ρ = ε² ≪ 1`)
from *A nonlinear theory for chemotactic fronts of mixed populations* (`arXiv:2606.17891v2`),
including the boundary-layer coordinate rescaling, the leading-order first integral and scalar ODE
reduction, global existence and uniqueness of the connecting orbit, its rear and front far-field
asymptotics, and the exact matching constant `K̄_ρ = 1 / (e * χ_ρ^(χ_ρ / ε²))`.

## Main declarations

- `innerWidthScale_sq_eq`, `innerSharpRescaling_iff`, `travellingWaveODE_to_innerSharpODE`,
  `innerSharp_atBot_limits`: inner boundary-layer rescaling from `TravellingWaveODE` to
  `InnerSharpODE`.
- `innerFirstIntegralRHS`, `innerFirstIntegralRHS_pos`, `innerLeading_firstIntegral_const`,
  `innerLeading_firstIntegral`, `innerScalar_iff_innerLeading`, `innerLeadingODE_to_innerScalarODE`:
  leading-order first integral `Y₀² / 2 = ρ₀ - 1 - ln ρ₀` and scalar ODE equivalence.
- `innerPhaseY`, `innerTimeMap`, `innerFrontProfile`: separation-of-variables phase profile and
  global connecting orbit on `ℝ` with values in `(0, 1)`, strict anti-monotonicity,
  differentiability, and uniqueness up to translation.
- `innerRearCoeff`, `innerFrontProfile_tendsto_rear_asymp`, `innerFrontShift`,
  `matchedInnerProfile`, `matchedInnerProfile_tendsto_front_gaussian`, `matchedInnerProfile_unique`,
  `matchedKBarRho`, `matchedInnerProfile_tendsto_front_asymp`: rear exponential asymptotic, front
  shift matching, Gaussian decay with prefactor `exp (-1)`, and exact `K̄_ρ` formula.

## Source correspondence

- Compiled source `apssamp.tex` (`arXiv:2606.17891v2`):
  - Appendix C.2.2 (`eq:scaling sharp inner`, `sys:blayer`, `sys:blayer leading-order`,
    `eq:first integral`, `sys:single ODE BL leading-order`, `eq:rhofarfield_boundary_layer`,
    `eq:far field rho BL`, and matched constant `K̄_ρ` at `apssamp.tex:679`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_17891

open Filter MeasureTheory Set Topology

/-! ### Boundary-layer coordinate rescaling -/

private lemma deriv_affine_comp_mul (f : ℝ → ℝ) {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (u : ℝ) :
    deriv (fun t ↦ a + b * f (c * t)) u = b * c * deriv f (c * u) := by
  by_cases hf : DifferentiableAt ℝ f (c * u)
  · have hd : HasDerivAt (fun t ↦ a + b * f (c * t)) (b * (deriv f (c * u) * c)) u :=
      (((hf.hasDerivAt.comp u ((hasDerivAt_id u).const_mul c)).const_mul b).const_add
        a).congr_deriv (by ring)
    rw [hd.deriv]
    ring
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ a + b * f (c * t)) u := by
      intro hd
      have h1 : DifferentiableAt ℝ (fun t ↦ b⁻¹ * (a + b * f (c * t) - a)) u :=
        ((hd.sub_const a).const_mul b⁻¹)
      have heq : (fun t ↦ b⁻¹ * (a + b * f (c * t) - a)) = fun t ↦ f (c * t) := by
        funext t; field_simp [hb]; ring
      rw [heq] at h1
      have h2 : DifferentiableAt ℝ (fun t ↦ f (c * t)) (c⁻¹ * (c * u)) := by
        rwa [inv_mul_cancel_left₀ hc]
      have h3 := h2.comp (c * u) (differentiableAt_id.const_mul c⁻¹)
      have heq2 : ((fun t ↦ f (c * t)) ∘ HMul.hMul c⁻¹) = f :=
        funext fun z ↦ by dsimp; rw [mul_inv_cancel_left₀ hc]
      rw [heq2] at h3
      exact hf h3
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnd, mul_zero]

/-- For `D_ρ = ε²` with `0 ≤ ε`, the inner boundary-layer width `ε̃` equals
`ε * √(χ_ρ / (χ_ρ + 1))`. -/
theorem innerWidthScale_sq_eq {chiRho eps : ℝ} (heps : 0 ≤ eps) :
    innerWidthScale chiRho (eps ^ 2) = eps * Real.sqrt (chiRho / (chiRho + 1)) := by
  rw [innerWidthScale_apply, Real.sqrt_mul' _ (sq_nonneg eps), Real.sqrt_sq heps, mul_comm]

/-- Equivalence between the `(ρ, S)` subsystem of the travelling-wave ODE with `D_ρ = ε²` on `ℝ`
and `InnerSharpODE` under the boundary-layer rescaling `z = ε √(χ_ρ / (χ_ρ + 1)) u` and
`S = 1 - ε √((χ_ρ + 1) / χ_ρ) Y`. -/
theorem innerSharpRescaling_iff {chiRho eps : ℝ} (hchi : 0 < chiRho) (heps : 0 < eps)
    (ρ_tw S_tw : ℝ → ℝ) :
    let scaleZ := eps * Real.sqrt (chiRho / (chiRho + 1))
    let scaleY := eps * Real.sqrt ((chiRho + 1) / chiRho)
    (∀ z : ℝ,
      eps ^ 2 * deriv ρ_tw z = ρ_tw z * (S_tw z - 1) ∧
        chiRho * deriv S_tw z = (1 + chiRho) * ρ_tw z - S_tw z * (S_tw z + chiRho)) ↔
      InnerSharpODE chiRho eps (fun u ↦ ρ_tw (scaleZ * u))
        (fun u ↦ (1 - S_tw (scaleZ * u)) / scaleY) := by
  intro scaleZ scaleY
  have hcp : 0 < chiRho + 1 := by linarith
  have hcZ_pos : 0 < scaleZ := mul_pos heps (Real.sqrt_pos.2 (div_pos hchi hcp))
  have hcY_pos : 0 < scaleY := mul_pos heps (Real.sqrt_pos.2 (div_pos hcp hchi))
  have hmul : scaleZ * scaleY = eps ^ 2 := by
    calc
      scaleZ * scaleY = eps ^ 2 * (Real.sqrt (chiRho / (chiRho + 1)) *
          Real.sqrt ((chiRho + 1) / chiRho)) := by dsimp [scaleZ, scaleY]; ring
      _ = eps ^ 2 * Real.sqrt (chiRho / (chiRho + 1) * ((chiRho + 1) / chiRho)) := by
            rw [← Real.sqrt_mul (div_pos hchi hcp).le]
      _ = eps ^ 2 := by
            rw [show chiRho / (chiRho + 1) * ((chiRho + 1) / chiRho) = 1 by
              field_simp [hchi.ne', hcp.ne'], Real.sqrt_one, mul_one]
  have hdiv : scaleZ / scaleY = chiRho / (chiRho + 1) := by
    dsimp [scaleZ, scaleY]
    rw [mul_div_mul_left _ _ heps.ne', show Real.sqrt ((chiRho + 1) / chiRho) =
        (Real.sqrt (chiRho / (chiRho + 1)))⁻¹ by rw [← Real.sqrt_inv, inv_div],
      div_inv_eq_mul, ← sq, Real.sq_sqrt (div_pos hchi hcp).le]
  have hpt : ∀ u : ℝ,
      (eps ^ 2 * deriv ρ_tw (scaleZ * u) = ρ_tw (scaleZ * u) * (S_tw (scaleZ * u) - 1) ∧
        chiRho * deriv S_tw (scaleZ * u) =
          (1 + chiRho) * ρ_tw (scaleZ * u) - S_tw (scaleZ * u) * (S_tw (scaleZ * u) + chiRho)) ↔
      (deriv (fun t ↦ ρ_tw (scaleZ * t)) u =
          -ρ_tw (scaleZ * u) * ((1 - S_tw (scaleZ * u)) / scaleY) ∧
        (chiRho + 1) * deriv (fun t ↦ (1 - S_tw (scaleZ * t)) / scaleY) u =
          -(1 + chiRho) * (ρ_tw (scaleZ * u) - 1 +
            eps * Real.sqrt ((chiRho + 1) / chiRho) * ((1 - S_tw (scaleZ * u)) / scaleY)) -
          eps * Real.sqrt ((chiRho + 1) / chiRho) * ((1 - S_tw (scaleZ * u)) / scaleY) *
            (1 - eps * Real.sqrt ((chiRho + 1) / chiRho) *
              ((1 - S_tw (scaleZ * u)) / scaleY))) := by
    intro u
    have hdρ : deriv (fun t ↦ ρ_tw (scaleZ * t)) u = scaleZ * deriv ρ_tw (scaleZ * u) := by
      simpa using deriv_affine_comp_mul ρ_tw (a := 0) (b := 1) one_ne_zero hcZ_pos.ne' u
    have hdY : deriv (fun t ↦ (1 - S_tw (scaleZ * t)) / scaleY) u =
        -(scaleZ / scaleY) * deriv S_tw (scaleZ * u) := by
      have h := deriv_affine_comp_mul S_tw (a := scaleY⁻¹) (b := -scaleY⁻¹)
        (neg_ne_zero.2 (inv_ne_zero hcY_pos.ne')) hcZ_pos.ne' u
      have hfun : (fun t ↦ scaleY⁻¹ + -scaleY⁻¹ * S_tw (scaleZ * t)) =
          fun t ↦ (1 - S_tw (scaleZ * t)) / scaleY := by funext t; ring
      rw [hfun] at h
      rw [h]; ring
    have hY_eq : eps * Real.sqrt ((chiRho + 1) / chiRho) *
        ((1 - S_tw (scaleZ * u)) / scaleY) = 1 - S_tw (scaleZ * u) := by
      change scaleY * ((1 - S_tw (scaleZ * u)) / scaleY) = 1 - S_tw (scaleZ * u)
      exact mul_div_cancel₀ _ hcY_pos.ne'
    have hlhs : (chiRho + 1) * deriv (fun t ↦ (1 - S_tw (scaleZ * t)) / scaleY) u =
        -(chiRho * deriv S_tw (scaleZ * u)) := by
      rw [hdY, hdiv]; field_simp [hcp.ne']
    have hρ_iff : eps ^ 2 * deriv ρ_tw (scaleZ * u) = ρ_tw (scaleZ * u) * (S_tw (scaleZ * u) - 1) ↔
        deriv (fun t ↦ ρ_tw (scaleZ * t)) u =
          -ρ_tw (scaleZ * u) * ((1 - S_tw (scaleZ * u)) / scaleY) := by
      rw [← hmul, show scaleZ * scaleY * deriv ρ_tw (scaleZ * u) =
          scaleY * deriv (fun t ↦ ρ_tw (scaleZ * t)) u by rw [hdρ]; ring]
      rw [show ρ_tw (scaleZ * u) * (S_tw (scaleZ * u) - 1) =
          scaleY * (-ρ_tw (scaleZ * u) * ((1 - S_tw (scaleZ * u)) / scaleY)) by
        field_simp [hcY_pos.ne']; ring]
      exact mul_left_cancel_iff_of_pos hcY_pos
    have hS_iff : chiRho * deriv S_tw (scaleZ * u) =
          (1 + chiRho) * ρ_tw (scaleZ * u) - S_tw (scaleZ * u) * (S_tw (scaleZ * u) + chiRho) ↔
        (chiRho + 1) * deriv (fun t ↦ (1 - S_tw (scaleZ * t)) / scaleY) u =
          -(1 + chiRho) * (ρ_tw (scaleZ * u) - 1 +
            eps * Real.sqrt ((chiRho + 1) / chiRho) * ((1 - S_tw (scaleZ * u)) / scaleY)) -
          eps * Real.sqrt ((chiRho + 1) / chiRho) * ((1 - S_tw (scaleZ * u)) / scaleY) *
            (1 - eps * Real.sqrt ((chiRho + 1) / chiRho) *
              ((1 - S_tw (scaleZ * u)) / scaleY)) := by
      rw [hlhs, hY_eq]
      constructor <;> intro h <;> linarith
    exact and_congr hρ_iff hS_iff
  rw [innerSharpODE_iff]
  constructor
  · intro hTW u; exact (hpt u).1 (hTW (scaleZ * u))
  · intro hIn z
    simpa [mul_inv_cancel_left₀ hcZ_pos.ne'] using (hpt (scaleZ⁻¹ * z)).2 (hIn (scaleZ⁻¹ * z))

/-- Any `TravellingWaveODE` solution with `D_ρ = ε²` induces an `InnerSharpODE` solution under
the boundary-layer rescaling. -/
theorem travellingWaveODE_to_innerSharpODE {chiRho eps dEta kappa : ℝ} (hchi : 0 < chiRho)
    (heps : 0 < eps) {ρ_tw η_tw S_tw : ℝ → ℝ}
    (hTW : TravellingWaveODE chiRho (eps ^ 2) dEta kappa ρ_tw η_tw S_tw) :
    let scaleZ := eps * Real.sqrt (chiRho / (chiRho + 1))
    let scaleY := eps * Real.sqrt ((chiRho + 1) / chiRho)
    InnerSharpODE chiRho eps (fun u ↦ ρ_tw (scaleZ * u))
      (fun u ↦ (1 - S_tw (scaleZ * u)) / scaleY) := by
  refine (innerSharpRescaling_iff hchi heps ρ_tw S_tw).1 fun z ↦ ?_
  rcases (travellingWaveODE_iff chiRho (eps ^ 2) dEta kappa ρ_tw η_tw S_tw).1 hTW z with
    ⟨hρ, _, hS⟩
  exact ⟨hρ, hS⟩

/-- Far-field rear limits `(ρ_tw, S_tw) → (1, 1)` as `z → -∞` transform into `(ρ, Y) → (1, 0)` as
`u → -∞` under the boundary-layer rescaling. -/
theorem innerSharp_atBot_limits {chiRho eps : ℝ} (hchi : 0 < chiRho) (heps : 0 < eps)
    {ρ_tw S_tw : ℝ → ℝ} (hρ : Tendsto ρ_tw atBot (𝓝 1)) (hS : Tendsto S_tw atBot (𝓝 1)) :
    let scaleZ := eps * Real.sqrt (chiRho / (chiRho + 1))
    let scaleY := eps * Real.sqrt ((chiRho + 1) / chiRho)
    Tendsto (fun u ↦ ρ_tw (scaleZ * u)) atBot (𝓝 1) ∧
      Tendsto (fun u ↦ (1 - S_tw (scaleZ * u)) / scaleY) atBot (𝓝 0) := by
  intro scaleZ scaleY
  have hcZ_pos : 0 < scaleZ := mul_pos heps (Real.sqrt_pos.2 (div_pos hchi (by linarith)))
  have hscale : Tendsto (fun u : ℝ ↦ scaleZ * u) atBot atBot := tendsto_id.const_mul_atBot hcZ_pos
  refine ⟨hρ.comp hscale, ?_⟩
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hS.comp hscale)).div_const scaleY

/-- At `ε = 0` (`0 < χ_ρ`), `InnerSharpODE` reduces equivalently to `InnerLeadingODE`. -/
theorem innerSharpODE_zero_iff {chiRho : ℝ} (hchi : 0 < chiRho) (ρ₀ Y₀ : ℝ → ℝ) :
    InnerSharpODE chiRho 0 ρ₀ Y₀ ↔ InnerLeadingODE ρ₀ Y₀ := by
  rw [innerSharpODE_iff, innerLeadingODE_iff]
  refine forall_congr' fun u ↦ and_congr (iff_of_eq (congrArg (Eq (deriv ρ₀ u)) (by ring))) ?_
  simp only [zero_mul, add_zero, sub_zero]
  rw [show -(1 + chiRho) * (ρ₀ u - 1) = (chiRho + 1) * -(ρ₀ u - 1) by ring,
    mul_left_cancel_iff_of_pos (by linarith : 0 < chiRho + 1)]

/-! ### Leading-order first integral and scalar ODE reduction -/

/-- First-integral potential `r - 1 - ln r` appearing in the leading-order boundary layer. -/
def innerFirstIntegralRHS (r : ℝ) : ℝ := r - 1 - Real.log r

theorem innerFirstIntegralRHS_def :
    innerFirstIntegralRHS = fun r ↦ r - 1 - Real.log r := by rfl

@[simp]
theorem innerFirstIntegralRHS_apply (r : ℝ) :
    innerFirstIntegralRHS r = r - 1 - Real.log r := by rfl

theorem innerFirstIntegralRHS_one : innerFirstIntegralRHS 1 = 0 := by
  simp [innerFirstIntegralRHS_apply]

/-- Strict positivity of `r - 1 - ln r` for `0 < r` with `r ≠ 1`. -/
theorem innerFirstIntegralRHS_pos_of_ne_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    0 < innerFirstIntegralRHS r := by
  rw [innerFirstIntegralRHS_apply]
  linarith [Real.log_lt_sub_one_of_pos hr0 hr1]

/-- Strict positivity of `r - 1 - ln r` on `(0, 1)`. -/
theorem innerFirstIntegralRHS_pos {r : ℝ} (hr : r ∈ Ioo 0 1) : 0 < innerFirstIntegralRHS r :=
  innerFirstIntegralRHS_pos_of_ne_one hr.1 hr.2.ne

/-- Nonnegativity of `r - 1 - ln r` for `0 < r`. -/
theorem innerFirstIntegralRHS_nonneg {r : ℝ} (hr0 : 0 < r) : 0 ≤ innerFirstIntegralRHS r := by
  by_cases hr1 : r = 1
  · subst hr1; simp
  · exact (innerFirstIntegralRHS_pos_of_ne_one hr0 hr1).le

/-- Conservation of `Y₀² / 2 - (ρ₀ - 1 - ln ρ₀)` along any positive differentiable solution of
`InnerLeadingODE`. -/
theorem innerLeading_firstIntegral_const {ρ₀ Y₀ : ℝ → ℝ} (hρ : Differentiable ℝ ρ₀)
    (hY : Differentiable ℝ Y₀) (hpos : ∀ u : ℝ, 0 < ρ₀ u) (hODE : InnerLeadingODE ρ₀ Y₀) :
    ∀ u v : ℝ,
      Y₀ u ^ 2 / 2 - (ρ₀ u - 1 - Real.log (ρ₀ u)) =
        Y₀ v ^ 2 / 2 - (ρ₀ v - 1 - Real.log (ρ₀ v)) := by
  let H : ℝ → ℝ := fun u ↦ Y₀ u ^ 2 / 2 - (ρ₀ u - 1 - Real.log (ρ₀ u))
  have hH_deriv : ∀ u : ℝ, HasDerivAt H
      (Y₀ u * deriv Y₀ u - (deriv ρ₀ u - deriv ρ₀ u / ρ₀ u)) u := by
    intro u
    have h1 : HasDerivAt (fun t ↦ Y₀ t ^ 2 / 2) (Y₀ u * deriv Y₀ u) u :=
      (((hY u).hasDerivAt.pow 2).div_const 2).congr_deriv (by simp; ring)
    have h2 := (((hρ u).hasDerivAt.sub_const 1).sub ((hρ u).hasDerivAt.log (hpos u).ne'))
    exact h1.sub h2
  have hH_zero : ∀ u : ℝ, deriv H u = 0 := by
    intro u
    rw [(hH_deriv u).deriv]
    rcases (innerLeadingODE_iff ρ₀ Y₀).1 hODE u with ⟨h1, h2⟩
    rw [h1, h2]
    field_simp [(hpos u).ne']
    ring
  exact fun u v ↦ is_const_of_deriv_eq_zero (fun u ↦ (hH_deriv u).differentiableAt) hH_zero u v

/-- Exact first integral `Y₀² / 2 = ρ₀ - 1 - ln ρ₀` obtained by imposing `(ρ₀, Y₀) → (1, 0)` as
`u → -∞`. -/
theorem innerLeading_firstIntegral {ρ₀ Y₀ : ℝ → ℝ} (hρ : Differentiable ℝ ρ₀)
    (hY : Differentiable ℝ Y₀) (hpos : ∀ u : ℝ, 0 < ρ₀ u) (hODE : InnerLeadingODE ρ₀ Y₀)
    (hρ_bot : Tendsto ρ₀ atBot (𝓝 1)) (hY_bot : Tendsto Y₀ atBot (𝓝 0)) :
    ∀ u : ℝ, Y₀ u ^ 2 / 2 = ρ₀ u - 1 - Real.log (ρ₀ u) := by
  intro u
  let H : ℝ → ℝ := fun t ↦ Y₀ t ^ 2 / 2 - (ρ₀ t - 1 - Real.log (ρ₀ t))
  have hlim : Tendsto H atBot (𝓝 0) := by
    have hl := ((hY_bot.pow 2).div_const 2).sub
      ((hρ_bot.sub (tendsto_const_nhds (x := (1 : ℝ)))).sub
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hρ_bot))
    simpa [Real.log_one] using hl
  have hconst_lim : Tendsto H atBot (𝓝 (H u)) :=
    tendsto_const_nhds.congr fun v ↦ (innerLeading_firstIntegral_const hρ hY hpos hODE v u).symm
  have hzero : H u = 0 := tendsto_nhds_unique hconst_lim hlim
  dsimp only [H] at hzero
  linarith

/-- Equivalence between `InnerScalarODE ρ₀` and
`InnerLeadingODE ρ₀ (fun u ↦ √(2 (ρ₀ u - 1 - ln ρ₀)))`
for differentiable solutions taking values in `(0, 1)`. -/
theorem innerScalar_iff_innerLeading {ρ₀ : ℝ → ℝ} (hρ : Differentiable ℝ ρ₀)
    (hmem : ∀ u : ℝ, ρ₀ u ∈ Ioo 0 1) :
    InnerScalarODE ρ₀ ↔
      InnerLeadingODE ρ₀ (fun u ↦ Real.sqrt (2 * (ρ₀ u - 1 - Real.log (ρ₀ u)))) := by
  let Y₀ : ℝ → ℝ := fun u ↦ Real.sqrt (2 * (ρ₀ u - 1 - Real.log (ρ₀ u)))
  have hpos_arg : ∀ u : ℝ, 0 < 2 * (ρ₀ u - 1 - Real.log (ρ₀ u)) :=
    fun u ↦ mul_pos two_pos (innerFirstIntegralRHS_pos (hmem u))
  have hfirst_eq : ∀ u : ℝ,
      -Y₀ u * ρ₀ u = -Real.sqrt 2 * ρ₀ u * Real.sqrt (ρ₀ u - 1 - Real.log (ρ₀ u)) := by
    intro u; dsimp [Y₀]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [innerScalarODE_iff, innerLeadingODE_iff]
  constructor
  · intro hODE u
    have h1 : deriv ρ₀ u = -Y₀ u * ρ₀ u := by rw [hfirst_eq u]; exact hODE u
    refine ⟨h1, ?_⟩
    have harg_deriv : HasDerivAt (fun t ↦ 2 * (ρ₀ t - 1 - Real.log (ρ₀ t)))
        (2 * (deriv ρ₀ u - deriv ρ₀ u / ρ₀ u)) u :=
      (((((hρ u).hasDerivAt.sub_const 1).sub
        ((hρ u).hasDerivAt.log (hmem u).1.ne'))).const_mul 2)
    have hY0 : Y₀ u ≠ 0 := (Real.sqrt_pos.2 (hpos_arg u)).ne'
    have hY_deriv : HasDerivAt Y₀ (2 * (deriv ρ₀ u - deriv ρ₀ u / ρ₀ u) / (2 * Y₀ u)) u :=
      harg_deriv.sqrt (hpos_arg u).ne'
    rw [hY_deriv.deriv, h1]
    field_simp [(hmem u).1.ne', hY0]
    ring
  · intro hODE u; rw [← hfirst_eq u]; exact (hODE u).1

/-- Any nonnegative-`Y₀` solution of `InnerLeadingODE` with far-field limit `(1, 0)` at `-∞`
satisfies `InnerScalarODE ρ₀`. -/
theorem innerLeadingODE_to_innerScalarODE {ρ₀ Y₀ : ℝ → ℝ} (hρ : Differentiable ℝ ρ₀)
    (hY : Differentiable ℝ Y₀) (hpos : ∀ u : ℝ, 0 < ρ₀ u) (hY_nonneg : ∀ u : ℝ, 0 ≤ Y₀ u)
    (hODE : InnerLeadingODE ρ₀ Y₀) (hρ_bot : Tendsto ρ₀ atBot (𝓝 1))
    (hY_bot : Tendsto Y₀ atBot (𝓝 0)) :
    InnerScalarODE ρ₀ := by
  rw [innerScalarODE_iff]
  intro u
  have hfi := innerLeading_firstIntegral hρ hY hpos hODE hρ_bot hY_bot u
  have hY_eq : Y₀ u = Real.sqrt 2 * Real.sqrt (ρ₀ u - 1 - Real.log (ρ₀ u)) := by
    rw [← Real.sqrt_sq (hY_nonneg u), show Y₀ u ^ 2 = 2 * (ρ₀ u - 1 - Real.log (ρ₀ u)) by linarith,
      Real.sqrt_mul (by norm_num)]
  calc
    deriv ρ₀ u = -Y₀ u * ρ₀ u := ((innerLeadingODE_iff ρ₀ Y₀).1 hODE u).1
    _ = -Real.sqrt 2 * ρ₀ u * Real.sqrt (ρ₀ u - 1 - Real.log (ρ₀ u)) := by rw [hY_eq]; ring

/-! ### Phase-plane profile and separated-variables coordinate -/

/-- Phase-plane relation `Y₀(r) = √(2 (r - 1 - ln r))` for the leading-order boundary layer. -/
def innerPhaseY (r : ℝ) : ℝ := Real.sqrt (2 * innerFirstIntegralRHS r)

theorem innerPhaseY_def :
    innerPhaseY = fun r ↦ Real.sqrt (2 * (r - 1 - Real.log r)) := by rfl

theorem innerPhaseY_apply (r : ℝ) : innerPhaseY r = Real.sqrt (2 * (r - 1 - Real.log r)) := by rfl

/-- Positivity of `innerPhaseY` on `(0, 1)`. -/
theorem innerPhaseY_pos {r : ℝ} (hr : r ∈ Ioo 0 1) : 0 < innerPhaseY r := by
  rw [innerPhaseY_apply]
  exact Real.sqrt_pos.2 (mul_pos two_pos (innerFirstIntegralRHS_pos hr))

/-- Square of `innerPhaseY` for `0 < r`. -/
theorem innerPhaseY_sq {r : ℝ} (hr : 0 < r) :
    innerPhaseY r ^ 2 = 2 * (r - 1 - Real.log r) := by
  rw [innerPhaseY_apply]
  exact Real.sq_sqrt (mul_nonneg (by norm_num) (innerFirstIntegralRHS_nonneg hr))

private lemma hasDerivAt_innerPhaseY {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt innerPhaseY ((r - 1) / (r * innerPhaseY r)) r := by
  have harg_pos : 0 < 2 * (r - 1 - Real.log r) := mul_pos two_pos (innerFirstIntegralRHS_pos hr)
  have harg : HasDerivAt (fun s ↦ 2 * (s - 1 - Real.log s)) (2 * (1 - 1 / r)) r :=
    ((((hasDerivAt_id r).sub_const 1).sub ((hasDerivAt_id r).log hr.1.ne'))).const_mul 2
  have hY0 : innerPhaseY r ≠ 0 := (innerPhaseY_pos hr).ne'
  refine (harg.sqrt harg_pos.ne').congr_deriv ?_
  rw [innerPhaseY_apply] at hY0 ⊢
  field_simp [hr.1.ne', hY0]

/-- Continuity of `innerPhaseY` on `(0, 1)`. -/
theorem innerPhaseY_continuousOn : ContinuousOn innerPhaseY (Ioo 0 1) :=
  fun _ hr ↦ (hasDerivAt_innerPhaseY hr).continuousAt.continuousWithinAt

/-- Strict anti-monotonicity of `innerPhaseY` on `(0, 1)`. -/
theorem innerPhaseY_strictAntiOn : StrictAntiOn innerPhaseY (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) innerPhaseY_continuousOn fun r hr ↦ ?_
  rw [interior_Ioo] at hr
  rw [(hasDerivAt_innerPhaseY hr).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.2 hr.2) (mul_pos hr.1 (innerPhaseY_pos hr))

/-- Limit `innerPhaseY r → 0` as `r → 1`. -/
theorem tendsto_innerPhaseY_one : Tendsto innerPhaseY (𝓝 1) (𝓝 0) := by
  have hcont : ContinuousAt innerPhaseY 1 :=
    (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log one_ne_zero))).sqrt
  simpa [innerPhaseY_apply, Real.log_one] using hcont.tendsto

private lemma tendsto_sqrt_atTop {f : ℝ → ℝ} {l : Filter ℝ} (hf : Tendsto f l atTop) :
    Tendsto (fun x ↦ Real.sqrt (f x)) l atTop := by
  rw [tendsto_atTop]
  intro b
  refine (hf.eventually (eventually_ge_atTop (max b 0 ^ 2))).mono fun x hx ↦ ?_
  exact (le_max_left b 0).trans
    (by rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt hx)

/-- Blow-up `innerPhaseY r → +∞` as `r → 0⁺`. -/
theorem tendsto_innerPhaseY_zero : Tendsto innerPhaseY (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun r : ℝ ↦ r - 1) (𝓝[>] 0) (𝓝 (-1)) :=
    ((continuousAt_id (x := (0 : ℝ))).sub continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds |>.trans (by norm_num)
  have hlog : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have harg : Tendsto (fun r : ℝ ↦ 2 * (r - 1 - Real.log r)) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using (h1.add_atTop hlog).const_mul_atTop two_pos
  exact (tendsto_sqrt_atTop harg).congr fun r ↦ (innerPhaseY_apply r).symm

private lemma innerFirstIntegralRHS_sub_half_sq_nonneg {r : ℝ} (hr : r ∈ Ioc 0 1) :
    (1 - r) ^ 2 / 2 ≤ innerFirstIntegralRHS r := by
  let h : ℝ → ℝ := fun s ↦ s - 1 - Real.log s - (1 - s) ^ 2 / 2
  have hh_cont : ContinuousOn h (Ioc 0 1) := fun s hs ↦
    (((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hs.1.ne')).sub
      (((continuousAt_const.sub continuousAt_id).pow 2).div_const 2)).continuousWithinAt
  have hh_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt h (-(1 - s) ^ 2 / s) s := by
    intro s hs
    have h1 := ((hasDerivAt_id s).sub_const 1).sub ((hasDerivAt_id s).log hs.1.ne')
    have h2 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2).div_const 2
    refine (h1.sub h2).congr_deriv ?_
    simp; field_simp [hs.1.ne']; ring
  have hanti : AntitoneOn h (Ioc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hh_cont
      (fun s hs ↦
        (hh_deriv s (by simpa [interior_Ioc] using hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ioc] at hs; rw [(hh_deriv s hs).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hs.1.le
  have hle := hanti hr ⟨zero_lt_one, le_rfl⟩ hr.2
  have h1 : h 1 = 0 := by simp [h]
  rw [h1] at hle; dsimp only [h] at hle
  rw [innerFirstIntegralRHS_apply]; linarith

private lemma one_sub_le_innerPhaseY {r : ℝ} (hr : r ∈ Ioo 0 1) : 1 - r ≤ innerPhaseY r := by
  have hsq : (1 - r) ^ 2 ≤ innerPhaseY r ^ 2 := by
    rw [innerPhaseY_sq hr.1]
    have h := innerFirstIntegralRHS_sub_half_sq_nonneg ⟨hr.1, hr.2.le⟩
    rw [innerFirstIntegralRHS_apply] at h; linarith
  rw [← Real.sqrt_sq (sub_pos.2 hr.2).le, ← Real.sqrt_sq (innerPhaseY_pos hr).le]
  exact Real.sqrt_le_sqrt hsq

private lemma innerFirstIntegralRHS_sub_half_sq_le {r : ℝ} (hr : r ∈ Icc (1 / 2) 1) :
    innerFirstIntegralRHS r - (1 - r) ^ 2 / 2 ≤ (1 - r) ^ 3 := by
  let k : ℝ → ℝ := fun s ↦ s - 1 - Real.log s - (1 - s) ^ 2 / 2 - (1 - s) ^ 3
  have hk_cont : ContinuousOn k (Icc (1 / 2) 1) := fun s hs ↦
    ((((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log (lt_of_lt_of_le (by norm_num) hs.1).ne')).sub
      (((continuousAt_const.sub continuousAt_id).pow 2).div_const 2)).sub
      ((continuousAt_const.sub continuousAt_id).pow 3)).continuousWithinAt
  have hk_deriv : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt k ((1 - s) ^ 2 * (3 - s⁻¹)) s := by
    intro s hs
    have hs0 : s ≠ 0 := (lt_trans (by norm_num) hs.1).ne'
    have h1 := ((hasDerivAt_id s).sub_const 1).sub ((hasDerivAt_id s).log hs0)
    have h2 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2).div_const 2
    have h3 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 3
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    simp; field_simp [hs0]; ring
  have hmono : MonotoneOn k (Icc (1 / 2) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1) hk_cont
      (fun s hs ↦
        (hk_deriv s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hk_deriv s hs).deriv]
        have hsinv : s⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (lt_trans (by norm_num) hs.1) two_pos]; linarith [hs.1]
        exact mul_nonneg (sq_nonneg _) (by linarith)
  have hle := hmono hr ⟨by norm_num, le_rfl⟩ hr.2
  have hk1 : k 1 = 0 := by simp [k]
  rw [hk1] at hle; dsimp only [k] at hle
  rw [innerFirstIntegralRHS_apply]; linarith

private lemma innerPhaseY_lt_sqrt_neg_two_log {r : ℝ} (hr : r ∈ Ioo 0 1) :
    innerPhaseY r < Real.sqrt (-2 * Real.log r) := by
  have hlog : 0 < -2 * Real.log r := by linarith [Real.log_neg hr.1 hr.2]
  rw [innerPhaseY_apply, Real.sqrt_lt' (Real.sqrt_pos.2 hlog), Real.sq_sqrt hlog.le]
  linarith [hr.2]

/-- Separated-variables coordinate `Ψ(r) = ∫_{r}^{1/2} 1 / (s * Y₀(s)) ds`. -/
def innerTimeMap (r : ℝ) : ℝ := ∫ s in r..(1 / 2 : ℝ), (s * innerPhaseY s)⁻¹

theorem innerTimeMap_def :
    innerTimeMap = fun r ↦ ∫ s in r..(1 / 2 : ℝ), (s * innerPhaseY s)⁻¹ := by rfl

theorem innerTimeMap_apply (r : ℝ) :
    innerTimeMap r = ∫ s in r..(1 / 2 : ℝ), (s * innerPhaseY s)⁻¹ := by rfl

theorem innerTimeMap_half : innerTimeMap (1 / 2) = 0 := by
  simp [innerTimeMap_apply]

private lemma continuousOn_inv_mul_innerPhaseY :
    ContinuousOn (fun s ↦ (s * innerPhaseY s)⁻¹) (Ioo 0 1) := fun s hs ↦
  ((continuousAt_id.continuousWithinAt).mul (innerPhaseY_continuousOn s hs)).inv₀
    (mul_pos hs.1 (innerPhaseY_pos hs)).ne'

private lemma intervalIntegrable_inv_mul_innerPhaseY (a b : ℝ) (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) :
    IntervalIntegrable (fun s ↦ (s * innerPhaseY s)⁻¹) volume a b := by
  have hsub : uIcc a b ⊆ Ioo 0 1 := fun _ hx ↦
    ⟨(lt_min ha.1 hb.1).trans_le hx.1, hx.2.trans_lt (max_lt ha.2 hb.2)⟩
  exact (continuousOn_inv_mul_innerPhaseY.mono hsub).intervalIntegrable

private lemma hasDerivAt_innerTimeMap {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt innerTimeMap (-(r * innerPhaseY r)⁻¹) r := by
  have hint := intervalIntegrable_inv_mul_innerPhaseY r (1 / 2) hr ⟨by norm_num, by norm_num⟩
  have hmeas := continuousOn_inv_mul_innerPhaseY.stronglyMeasurableAtFilter
    (μ := volume) isOpen_Ioo r hr
  have hcont := (continuousOn_inv_mul_innerPhaseY r hr).continuousAt (isOpen_Ioo.mem_nhds hr)
  simpa only [innerTimeMap_def] using intervalIntegral.integral_hasDerivAt_left hint hmeas hcont

/-- Continuity of `innerTimeMap` on `(0, 1)`. -/
theorem innerTimeMap_continuousOn : ContinuousOn innerTimeMap (Ioo 0 1) :=
  fun _ hr ↦ (hasDerivAt_innerTimeMap hr).continuousAt.continuousWithinAt

/-- Strict anti-monotonicity of `innerTimeMap` on `(0, 1)`. -/
theorem innerTimeMap_strictAntiOn : StrictAntiOn innerTimeMap (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) innerTimeMap_continuousOn fun r hr ↦ ?_
  rw [interior_Ioo] at hr; rw [(hasDerivAt_innerTimeMap hr).deriv]
  exact neg_neg_iff_pos.2 (inv_pos.2 (mul_pos hr.1 (innerPhaseY_pos hr)))

private def rearCorrection (s : ℝ) : ℝ := (s * innerPhaseY s)⁻¹ - (1 - s)⁻¹

private lemma rearCorrection_continuousOn : ContinuousOn rearCorrection (Ico (1 / 2) 1) := by
  have hsub : Ico (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := fun s hs ↦ ⟨lt_of_lt_of_le (by norm_num) hs.1, hs.2⟩
  refine (continuousOn_inv_mul_innerPhaseY.mono hsub).sub fun s hs ↦ ?_
  exact (continuousAt_const.sub continuousAt_id).continuousWithinAt.inv₀ (sub_pos.2 hs.2).ne'

private lemma abs_rearCorrection_le {s : ℝ} (hs : s ∈ Ico (1 / 2) 1) :
    |rearCorrection s| ≤ 4 := by
  have hs_mem : s ∈ Ioo 0 1 := ⟨lt_of_lt_of_le (by norm_num) hs.1, hs.2⟩
  have h1s : 0 < 1 - s := sub_pos.2 hs.2
  have hY_pos : 0 < innerPhaseY s := innerPhaseY_pos hs_mem
  have h1s_le : 1 - s ≤ innerPhaseY s := one_sub_le_innerPhaseY hs_mem
  have hsq_diff : innerPhaseY s ^ 2 - (1 - s) ^ 2 ≤ 2 * (1 - s) ^ 3 := by
    rw [innerPhaseY_sq hs_mem.1]
    have h := innerFirstIntegralRHS_sub_half_sq_le ⟨hs.1, hs.2.le⟩
    rw [innerFirstIntegralRHS_apply] at h; linarith
  have hY_sub : innerPhaseY s - (1 - s) ≤ (1 - s) ^ 2 := by
    have hprod : (innerPhaseY s - (1 - s)) * (2 * (1 - s)) ≤
        (innerPhaseY s - (1 - s)) * (innerPhaseY s + (1 - s)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h1s_le)
    have h2 : (innerPhaseY s - (1 - s)) * (2 * (1 - s)) ≤ (1 - s) ^ 2 * (2 * (1 - s)) := by
      have : (innerPhaseY s - (1 - s)) * (innerPhaseY s + (1 - s)) =
          innerPhaseY s ^ 2 - (1 - s) ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (mul_pos two_pos h1s)
  have hden_pos : 0 < s * innerPhaseY s * (1 - s) := mul_pos (mul_pos hs_mem.1 hY_pos) h1s
  have hden_ge : (1 / 2 : ℝ) * (1 - s) ^ 2 ≤ s * innerPhaseY s * (1 - s) :=
    calc (1 / 2 : ℝ) * (1 - s) ^ 2 = ((1 / 2 : ℝ) * (1 - s)) * (1 - s) := by ring
      _ ≤ (s * innerPhaseY s) * (1 - s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hs.1 h1s_le h1s.le (by linarith [hs.1])) h1s.le
  have hnum_le : |(1 - s) - s * innerPhaseY s| ≤ 2 * (1 - s) ^ 2 := by
    rw [show (1 - s) - s * innerPhaseY s = (1 - s) ^ 2 - s * (innerPhaseY s - (1 - s)) by ring]
    refine (abs_sub_le ((1 - s) ^ 2) 0 (s * (innerPhaseY s - (1 - s)))).trans ?_
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (mul_nonneg hs_mem.1.le (sub_nonneg.2 h1s_le))]
    have : s * (innerPhaseY s - (1 - s)) ≤ 1 * (1 - s) ^ 2 :=
      mul_le_mul hs.2.le hY_sub (sub_nonneg.2 h1s_le) zero_le_one
    linarith
  have hrc : rearCorrection s = ((1 - s) - s * innerPhaseY s) / (s * innerPhaseY s * (1 - s)) := by
    dsimp [rearCorrection]; field_simp [hs_mem.1.ne', hY_pos.ne', h1s.ne']
  rw [hrc, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  linarith

private lemma integrableOn_rearCorrection : IntegrableOn rearCorrection (Ioo (1 / 2) 1) := by
  have hmeas : AEStronglyMeasurable rearCorrection (volume.restrict (Ioo (1 / 2) 1)) :=
    (rearCorrection_continuousOn.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  refine (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self :
      IntegrableOn (fun _ : ℝ ↦ (4 : ℝ)) (Ioo (1 / 2) 1)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simpa [Real.norm_eq_abs] using abs_rearCorrection_le (Ioo_subset_Ico_self hs)

private def innerBotShift : ℝ :=
  Real.log 2 - ∫ s in Ioo (1 / 2 : ℝ) 1, rearCorrection s

private lemma tendsto_innerTimeMap_sub_log_one :
    Tendsto (fun r ↦ innerTimeMap r - Real.log (1 - r)) (𝓝[<] 1) (𝓝 innerBotShift) := by
  have hint_full : IntervalIntegrable rearCorrection volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 integrableOn_rearCorrection
  have heq_Ioo : ∫ s in (1 / 2 : ℝ)..1, rearCorrection s =
      ∫ s in Ioo (1 / 2 : ℝ) 1, rearCorrection s := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have hbound : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      |innerTimeMap r - Real.log (1 - r) - innerBotShift| ≤ 4 * (1 - r) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    have hr_mem : r ∈ Ioo 0 1 := ⟨lt_trans (by norm_num) hr.1, hr.2⟩
    have hcont2 : ContinuousOn (fun s : ℝ ↦ (1 - s)⁻¹) (uIcc (1 / 2) r) := by
      intro s hs; rw [uIcc_of_le hr.1.le] at hs
      exact (continuousAt_const.sub continuousAt_id).continuousWithinAt.inv₀
        (sub_pos.2 (lt_of_le_of_lt hs.2 hr.2)).ne'
    have hlog_int : ∫ s in (1 / 2 : ℝ)..r, (1 - s)⁻¹ = -Real.log (1 - r) - Real.log 2 := by
      have hderiv : ∀ s ∈ uIcc (1 / 2 : ℝ) r,
          HasDerivAt (fun t ↦ -Real.log (1 - t)) (1 - s)⁻¹ s := by
        intro s hs; rw [uIcc_of_le hr.1.le] at hs
        have h1s : 1 - s ≠ 0 := (sub_pos.2 (lt_of_le_of_lt hs.2 hr.2)).ne'
        refine (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).log h1s).neg.congr_deriv ?_
        simp; field_simp [h1s]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable,
        show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
      ring
    have hint1 := intervalIntegrable_inv_mul_innerPhaseY (1 / 2) r
      ⟨by norm_num, by norm_num⟩ hr_mem
    have hsub := intervalIntegral.integral_sub hint1 hcont2.intervalIntegrable
    have hint_diff : ∫ s in (1 / 2 : ℝ)..r, rearCorrection s =
        -(innerTimeMap r - Real.log (1 - r)) + Real.log 2 := by
      rw [show (fun s ↦ (s * innerPhaseY s)⁻¹ - (1 - s)⁻¹) = rearCorrection from rfl] at hsub
      rw [hsub, intervalIntegral.integral_symm r (1 / 2), ← innerTimeMap_apply, hlog_int]
      ring
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (uIcc_subset_uIcc_left (mem_uIcc.2 (Or.inl ⟨hr.1.le, hr.2.le⟩))))
      (hint_full.mono_set (uIcc_subset_uIcc_right (mem_uIcc.2 (Or.inl ⟨hr.1.le, hr.2.le⟩))))
    have hdiff_eq : innerTimeMap r - Real.log (1 - r) - innerBotShift =
        ∫ s in r..1, rearCorrection s := by
      dsimp [innerBotShift]; rw [← heq_Ioo]; linarith
    rw [hdiff_eq]
    have hne : ∀ᵐ (s : ℝ), s ≠ 1 := by simp [ae_iff]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := (4 : ℝ))
      (f := rearCorrection) (a := r) (b := 1) <| by
        filter_upwards [hne] with s hs1 hs
        rw [uIoc_of_le hr.2.le] at hs
        simpa [Real.norm_eq_abs] using
          abs_rearCorrection_le ⟨hr.1.le.trans hs.1.le, lt_of_le_of_ne hs.2 hs1⟩
    simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hr.2)] using hnorm
  have hzero : Tendsto (fun r : ℝ ↦ 4 * (1 - r)) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ 4 * (1 - r)) (𝓝 1) (𝓝 (4 * (1 - 1))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbound, hzero.eventually (Metric.ball_mem_nhds 0 hε)] with r hbr hzr
  rw [Real.dist_eq] at hzr ⊢
  rw [sub_zero] at hzr
  exact hbr.trans_lt ((le_abs_self _).trans_lt hzr)

/-- Divergence `innerTimeMap r → -∞` as `r → 1⁻`. -/
theorem tendsto_innerTimeMap_one : Tendsto innerTimeMap (𝓝[<] 1) atBot := by
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun r : ℝ ↦ 1 - r) := continuous_const.sub continuous_id
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.2 hr
  exact ((tendsto_innerTimeMap_sub_log_one).add_atBot
    (Real.tendsto_log_nhdsGT_zero.comp hsub)).congr fun r ↦ by dsimp [Function.comp_def]; ring

/-- Divergence `innerTimeMap r → +∞` as `r → 0⁺`. -/
theorem tendsto_innerTimeMap_zero : Tendsto innerTimeMap (𝓝[>] 0) atTop := by
  have hcomp : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Real.sqrt (-2 * Real.log r) - Real.sqrt (2 * Real.log 2) ≤ innerTimeMap r := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    have hr_mem : r ∈ Ioo 0 1 := ⟨hr.1, lt_trans hr.2 (by norm_num)⟩
    have hF_deriv : ∀ s ∈ uIcc r (1 / 2 : ℝ),
        HasDerivAt (fun t ↦ -Real.sqrt (-2 * Real.log t))
          (s * Real.sqrt (-2 * Real.log s))⁻¹ s := by
      intro s hs; rw [uIcc_of_le hr.2.le] at hs
      have hs0 : 0 < s := lt_of_lt_of_le hr.1 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 (by norm_num)
      have harg_pos : 0 < -2 * Real.log s := by linarith [Real.log_neg hs0 hs1]
      refine ((((hasDerivAt_id s).log hs0.ne').const_mul (-2)).sqrt harg_pos.ne').neg.congr_deriv ?_
      have hsq0 : Real.sqrt (-2 * Real.log s) ≠ 0 := (Real.sqrt_pos.2 harg_pos).ne'
      simp; field_simp [hs0.ne', hsq0]
    have hcont : ContinuousOn (fun s ↦ (s * Real.sqrt (-2 * Real.log s))⁻¹) (uIcc r (1 / 2)) := by
      intro s hs; rw [uIcc_of_le hr.2.le] at hs
      have hs0 : 0 < s := lt_of_lt_of_le hr.1 hs.1
      have harg_pos : 0 < -2 * Real.log s := by
        linarith [Real.log_neg hs0 (lt_of_le_of_lt hs.2 (by norm_num))]
      exact (continuousAt_id.continuousWithinAt.mul
        ((continuousAt_const.mul (Real.continuousAt_log hs0.ne')).sqrt).continuousWithinAt).inv₀
        (mul_pos hs0 (Real.sqrt_pos.2 harg_pos)).ne'
    have hint_lo : IntervalIntegrable (fun s ↦ (s * Real.sqrt (-2 * Real.log s))⁻¹) volume
        r (1 / 2) := hcont.intervalIntegrable
    have hint_hi := intervalIntegrable_inv_mul_innerPhaseY r (1 / 2) hr_mem
      ⟨by norm_num, by norm_num⟩
    have hmono := intervalIntegral.integral_mono_on hr.2.le hint_lo hint_hi fun s hs ↦ by
      have hs_mem : s ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hr.1 hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩
      exact inv_anti₀ (mul_pos hs_mem.1 (innerPhaseY_pos hs_mem))
        (mul_le_mul_of_nonneg_left (innerPhaseY_lt_sqrt_neg_two_log hs_mem).le hs_mem.1.le)
    have heval : ∫ s in r..(1 / 2 : ℝ), (s * Real.sqrt (-2 * Real.log s))⁻¹ =
        Real.sqrt (-2 * Real.log r) - Real.sqrt (2 * Real.log 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_lo,
        show -2 * Real.log (1 / 2 : ℝ) = 2 * Real.log 2 by rw [one_div, Real.log_inv]; ring]
      ring
    rw [← innerTimeMap_apply] at hmono; linarith
  have hlog : Tendsto (fun r : ℝ ↦ -2 * Real.log r) (𝓝[>] 0) atTop := by
    have h := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop two_pos
    simpa [mul_neg, neg_mul] using h
  exact tendsto_atTop_mono' (𝓝[>] 0) hcomp ((tendsto_sqrt_atTop hlog).atTop_add tendsto_const_nhds)

/-! ### Global connecting orbit: existence, ODE, and uniqueness up to shift -/

private lemma existsUnique_innerTimeMap_eq (u : ℝ) :
    ∃! r ∈ Ioo 0 1, innerTimeMap r = u := by
  have hlt_a : ∀ᶠ r in 𝓝[>] (0 : ℝ), u < innerTimeMap r ∧ r ∈ Ioo (0 : ℝ) (1 / 2) :=
    (tendsto_innerTimeMap_zero.eventually (eventually_gt_atTop u)).and
      (by filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr0 hr1
          exact ⟨hr0, hr1⟩)
  rcases hlt_a.exists with ⟨a, ha_gt, ha_mem⟩
  have hlt_b : ∀ᶠ r in 𝓝[<] (1 : ℝ), innerTimeMap r < u ∧ r ∈ Ioo (1 / 2 : ℝ) 1 :=
    (tendsto_innerTimeMap_one.eventually (eventually_lt_atBot u)).and
      (by filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with r hr1 hr0
          exact ⟨hr0, hr1⟩)
  rcases hlt_b.exists with ⟨b, hb_lt, hb_mem⟩
  have hsub : Icc a b ⊆ Ioo 0 1 := fun r hr ↦ ⟨ha_mem.1.trans_le hr.1, hr.2.trans_lt hb_mem.2⟩
  rcases intermediate_value_Icc' (ha_mem.2.trans hb_mem.1).le
      (innerTimeMap_continuousOn.mono hsub) ⟨hb_lt.le, ha_gt.le⟩ with ⟨r, hr_mem, hr_eq⟩
  refine ⟨r, ⟨hsub hr_mem, hr_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦ ?_⟩
  exact innerTimeMap_strictAntiOn.injOn hr'_mem (hsub hr_mem) (hr'_eq.trans hr_eq.symm)

/-- Canonical global connecting orbit `ρ₀ : ℝ → (0, 1)` pinned by `ρ₀(0) = 1 / 2`. -/
def innerFrontProfile (u : ℝ) : ℝ := (existsUnique_innerTimeMap_eq u).choose

theorem innerFrontProfile_mem (u : ℝ) : innerFrontProfile u ∈ Ioo 0 1 :=
  (existsUnique_innerTimeMap_eq u).choose_spec.1.1

theorem innerTimeMap_innerFrontProfile (u : ℝ) :
    innerTimeMap (innerFrontProfile u) = u :=
  (existsUnique_innerTimeMap_eq u).choose_spec.1.2

theorem innerFrontProfile_innerTimeMap {r : ℝ} (hr : r ∈ Ioo 0 1) :
    innerFrontProfile (innerTimeMap r) = r :=
  ((existsUnique_innerTimeMap_eq (innerTimeMap r)).choose_spec.2 r ⟨hr, rfl⟩).symm

@[simp]
theorem innerFrontProfile_zero : innerFrontProfile 0 = 1 / 2 := by
  rw [← innerTimeMap_half]
  exact innerFrontProfile_innerTimeMap ⟨by norm_num, by norm_num⟩

/-- Strict anti-monotonicity of `innerFrontProfile` on `ℝ`. -/
theorem innerFrontProfile_strictAnti : StrictAnti innerFrontProfile := by
  intro u₁ u₂ hu
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h := congrArg innerTimeMap heq
    rw [innerTimeMap_innerFrontProfile u₂, innerTimeMap_innerFrontProfile u₁] at h
    linarith
  · have h := innerTimeMap_strictAntiOn (innerFrontProfile_mem u₁) (innerFrontProfile_mem u₂) hlt
    rw [innerTimeMap_innerFrontProfile u₁, innerTimeMap_innerFrontProfile u₂] at h
    linarith

/-- Rear limit `innerFrontProfile u → 1` as `u → -∞`. -/
theorem innerFrontProfile_tendsto_atBot : Tendsto innerFrontProfile atBot (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_atBot]
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have h1δ_mem : 1 - δ ∈ Ioo 0 1 :=
    ⟨by linarith [(min_le_right (ε / 2) (1 / 2))], by linarith⟩
  refine ⟨innerTimeMap (1 - δ) - 1, fun u hu ↦ ?_⟩
  have hr_gt : 1 - δ < innerFrontProfile u := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, innerTimeMap_innerFrontProfile] at hu; linarith
    · have h := innerTimeMap_strictAntiOn (innerFrontProfile_mem u) h1δ_mem hlt
      rw [innerTimeMap_innerFrontProfile] at h; linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [(innerFrontProfile_mem u).2], by linarith [min_le_left (ε / 2) (1 / 2)]⟩

/-- Front limit `innerFrontProfile u → 0` as `u → +∞`. -/
theorem innerFrontProfile_tendsto_atTop : Tendsto innerFrontProfile atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_mem : δ ∈ Ioo 0 1 :=
    ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨innerTimeMap δ + 1, fun u hu ↦ ?_⟩
  have hr_lt : innerFrontProfile u < δ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, innerTimeMap_innerFrontProfile] at hu; linarith
    · have h := innerTimeMap_strictAntiOn hδ_mem (innerFrontProfile_mem u) hlt
      rw [innerTimeMap_innerFrontProfile] at h; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (innerFrontProfile_mem u).1]
  exact hr_lt.trans_le ((min_le_left _ _).trans (by linarith))

/-- Continuity of `innerFrontProfile` on `ℝ`. -/
theorem innerFrontProfile_continuous : Continuous innerFrontProfile := by
  rw [continuous_iff_continuousAt]
  intro u; rw [Metric.continuousAt_iff]; intro ε hε
  let r := innerFrontProfile u
  have hr : r ∈ Ioo 0 1 := innerFrontProfile_mem u
  let δ : ℝ := min (ε / 2) (min (r / 2) ((1 - r) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hr.1) (half_pos (sub_pos.2 hr.2)))
  have h1 : δ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ (1 - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrm : r - δ ∈ Ioo 0 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hrp : r + δ ∈ Ioo 0 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let η : ℝ := min (innerTimeMap r - innerTimeMap (r + δ)) (innerTimeMap (r - δ) - innerTimeMap r)
  have hη_pos : 0 < η := lt_min (sub_pos.2 (innerTimeMap_strictAntiOn hr hrp (by linarith)))
    (sub_pos.2 (innerTimeMap_strictAntiOn hrm hr (by linarith)))
  refine ⟨η, hη_pos, fun {v} hv ↦ ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv_eq : |innerTimeMap (innerFrontProfile v) - innerTimeMap r| < η := by
    rwa [innerTimeMap_innerFrontProfile v, innerTimeMap_innerFrontProfile u]
  have h_lo : innerTimeMap (r + δ) < innerTimeMap (innerFrontProfile v) := by
    linarith [(abs_lt.1 hv_eq).1,
      min_le_left (innerTimeMap r - innerTimeMap (r + δ)) (innerTimeMap (r - δ) - innerTimeMap r)]
  have h_hi : innerTimeMap (innerFrontProfile v) < innerTimeMap (r - δ) := by
    linarith [(abs_lt.1 hv_eq).2,
      min_le_right (innerTimeMap r - innerTimeMap (r + δ)) (innerTimeMap (r - δ) - innerTimeMap r)]
  have hr_lo : r - δ < innerFrontProfile v := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at h_hi; exact lt_irrefl _ h_hi
    · exact (innerTimeMap_strictAntiOn (innerFrontProfile_mem v) hrm hlt).not_gt h_hi
  have hr_hi : innerFrontProfile v < r + δ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at h_lo; exact lt_irrefl _ h_lo
    · exact (innerTimeMap_strictAntiOn hrp (innerFrontProfile_mem v) hlt).not_gt h_lo
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  have habs : |innerFrontProfile v - innerFrontProfile u| < δ :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-- Exact derivative `ρ₀'(u) = -ρ₀(u) Y₀(ρ₀(u))` of `innerFrontProfile`. -/
theorem innerFrontProfile_hasDerivAt (u : ℝ) :
    HasDerivAt innerFrontProfile (-innerFrontProfile u * innerPhaseY (innerFrontProfile u)) u := by
  have hr := innerFrontProfile_mem u
  have hf_ne : -(innerFrontProfile u * innerPhaseY (innerFrontProfile u))⁻¹ ≠ 0 :=
    neg_ne_zero.2 (inv_ne_zero (mul_pos hr.1 (innerPhaseY_pos hr)).ne')
  have hinv := HasDerivAt.of_local_left_inverse innerFrontProfile_continuous.continuousAt
    (hasDerivAt_innerTimeMap hr) hf_ne (Filter.Eventually.of_forall innerTimeMap_innerFrontProfile)
  refine hinv.congr_deriv ?_
  rw [inv_neg, inv_inv]; ring

/-- Global differentiability of `innerFrontProfile` on `ℝ`. -/
theorem innerFrontProfile_differentiable : Differentiable ℝ innerFrontProfile :=
  fun u ↦ (innerFrontProfile_hasDerivAt u).differentiableAt

/-- `innerFrontProfile` solves `InnerScalarODE` on all of `ℝ`. -/
theorem innerFrontProfile_innerScalarODE : InnerScalarODE innerFrontProfile := by
  rw [innerScalarODE_iff]
  intro u
  rw [(innerFrontProfile_hasDerivAt u).deriv, innerPhaseY_apply,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- `(innerFrontProfile, innerPhaseY ∘ innerFrontProfile)` solves `InnerLeadingODE` on `ℝ`. -/
theorem innerFrontProfile_innerLeadingODE :
    InnerLeadingODE innerFrontProfile (fun u ↦ innerPhaseY (innerFrontProfile u)) := by
  simpa only [innerPhaseY_apply] using
    (innerScalar_iff_innerLeading innerFrontProfile_differentiable
      innerFrontProfile_mem).1 innerFrontProfile_innerScalarODE

/-- Translation invariance: every differentiable solution `ρ₁ : ℝ → (0, 1)` of `InnerScalarODE`
is a translate of `innerFrontProfile`. -/
theorem innerScalar_eq_shift {ρ₁ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ₁)
    (hmem : ∀ u : ℝ, ρ₁ u ∈ Ioo 0 1) (hODE : InnerScalarODE ρ₁) :
    ∃ c : ℝ, ∀ u : ℝ, ρ₁ u = innerFrontProfile (u + c) := by
  let g : ℝ → ℝ := fun u ↦ innerTimeMap (ρ₁ u) - u
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (-(ρ₁ u * innerPhaseY (ρ₁ u))⁻¹ * deriv ρ₁ u - 1) u := fun u ↦
    ((hasDerivAt_innerTimeMap (hmem u)).comp u (hdiff u).hasDerivAt).sub (hasDerivAt_id u)
  have hg_zero : ∀ u : ℝ, deriv g u = 0 := by
    intro u
    rw [(hg_deriv u).deriv, (innerScalarODE_iff ρ₁).1 hODE u]
    have hY_eq : -ρ₁ u * innerPhaseY (ρ₁ u) =
        -Real.sqrt 2 * ρ₁ u * Real.sqrt (ρ₁ u - 1 - Real.log (ρ₁ u)) := by
      rw [innerPhaseY_apply, Real.sqrt_mul (by norm_num)]; ring
    rw [← hY_eq]
    field_simp [(hmem u).1.ne', (innerPhaseY_pos (hmem u)).ne']
    ring
  refine ⟨g 0, fun u ↦ ?_⟩
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hg_deriv u).differentiableAt) hg_zero u 0
  have htime : innerTimeMap (ρ₁ u) = u + g 0 := by dsimp [g] at hconst; linarith
  have := congrArg innerFrontProfile htime
  rwa [innerFrontProfile_innerTimeMap (hmem u)] at this

/-- Uniqueness of the shooting initial-value problem for `InnerScalarODE` with `ρ₁(u₀) = r₀`. -/
theorem innerFrontProfile_shooting_unique (u₀ : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 1) :
    ∃! ρ₁ : ℝ → ℝ,
      Differentiable ℝ ρ₁ ∧ (∀ u : ℝ, ρ₁ u ∈ Ioo 0 1) ∧ InnerScalarODE ρ₁ ∧ ρ₁ u₀ = r₀ := by
  let c : ℝ := innerTimeMap r₀ - u₀
  let ρ₁ : ℝ → ℝ := fun u ↦ innerFrontProfile (u + c)
  have hdiff : Differentiable ℝ ρ₁ :=
    innerFrontProfile_differentiable.comp (differentiable_id.add_const c)
  have hODE : InnerScalarODE ρ₁ := by
    rw [innerScalarODE_iff]; intro u
    have hd := (innerFrontProfile_differentiable (u + c)).hasDerivAt.comp u
      ((hasDerivAt_id u).add_const c)
    change HasDerivAt ρ₁ (deriv innerFrontProfile (u + c) * 1) u at hd
    rw [hd.deriv, mul_one]
    exact (innerScalarODE_iff innerFrontProfile).1 innerFrontProfile_innerScalarODE (u + c)
  refine ⟨ρ₁, ⟨hdiff, fun u ↦ innerFrontProfile_mem (u + c), hODE, ?_⟩, ?_⟩
  · dsimp [ρ₁, c]; rw [add_sub_cancel]; exact innerFrontProfile_innerTimeMap hr₀
  · rintro ρ₂ ⟨hdiff₂, hmem₂, hODE₂, hu₂⟩
    rcases innerScalar_eq_shift hdiff₂ hmem₂ hODE₂ with ⟨c₂, hc₂⟩
    have hc_eq : c₂ = c := by
      have h := congrArg innerTimeMap (hc₂ u₀)
      rw [innerTimeMap_innerFrontProfile, hu₂] at h
      dsimp [c]; linarith
    funext u; rw [hc₂ u, hc_eq]

/-! ### Rear exponential asymptotic, front shift, and exact `1 / e` matching -/

/-- Positive rear asymptotic coefficient `A > 0` in `1 - ρ₀(u) ~ A exp u` as `u → -∞`. -/
def innerRearCoeff : ℝ := Real.exp (-innerBotShift)

theorem innerRearCoeff_pos : 0 < innerRearCoeff := Real.exp_pos _

/-- Rear exponential decay `(1 - ρ₀ u) / exp u → A` as `u → -∞`. -/
theorem innerFrontProfile_tendsto_rear_asymp :
    Tendsto (fun u ↦ (1 - innerFrontProfile u) / Real.exp u) atBot (𝓝 innerRearCoeff) := by
  have hcomp : Tendsto (fun u ↦ innerTimeMap (innerFrontProfile u) -
      Real.log (1 - innerFrontProfile u)) atBot (𝓝 innerBotShift) :=
    tendsto_innerTimeMap_sub_log_one.comp (tendsto_nhdsWithin_iff.2
      ⟨innerFrontProfile_tendsto_atBot,
        Filter.Eventually.of_forall fun u ↦ (innerFrontProfile_mem u).2⟩)
  have hneg : Tendsto (fun u ↦ Real.log (1 - innerFrontProfile u) - u) atBot (𝓝 (-innerBotShift)) :=
    hcomp.neg.congr fun u ↦ by rw [innerTimeMap_innerFrontProfile u]; ring
  exact (Real.continuous_exp.continuousAt.tendsto.comp hneg).congr fun u ↦ by
    dsimp [Function.comp_def]
    rw [Real.exp_sub, Real.exp_log (sub_pos.2 (innerFrontProfile_mem u).2)]

/-- Front matching shift `α̃ = Y₀(1/2) - ∫₀^{1/2} 1 / Y₀(t) dt`. -/
def innerFrontShift : ℝ :=
  innerPhaseY (1 / 2) - ∫ t in Ioo (0 : ℝ) (1 / 2), (innerPhaseY t)⁻¹

private lemma integrableOn_inv_innerPhaseY :
    IntegrableOn (fun t ↦ (innerPhaseY t)⁻¹) (Ioo 0 (1 / 2)) := by
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := fun t ht ↦ ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hcont : ContinuousOn (fun t ↦ (innerPhaseY t)⁻¹) (Ioo 0 (1 / 2)) := fun t ht ↦
    ((innerPhaseY_continuousOn t (hsub ht)).mono hsub).inv₀ (innerPhaseY_pos (hsub ht)).ne'
  have hC : IntegrableOn (fun _ : ℝ ↦ (innerPhaseY (1 / 2))⁻¹) (Ioo 0 (1 / 2)) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine hC.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hY_gt := innerPhaseY_strictAntiOn (hsub ht) ⟨by norm_num, by norm_num⟩ ht.2
  have hinv_pos : 0 < (innerPhaseY t)⁻¹ := inv_pos.2 (innerPhaseY_pos (hsub ht))
  have hle : (innerPhaseY t)⁻¹ ≤ (innerPhaseY (1 / 2))⁻¹ :=
    inv_anti₀ (innerPhaseY_pos ⟨by norm_num, by norm_num⟩) hY_gt.le
  rwa [Real.norm_eq_abs, abs_of_pos hinv_pos]

private lemma hasDerivAt_innerPhaseY_sub_innerTimeMap {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ innerPhaseY s - innerTimeMap s) (innerPhaseY r)⁻¹ r := by
  refine ((hasDerivAt_innerPhaseY hr).sub (hasDerivAt_innerTimeMap hr)).congr_deriv ?_
  field_simp [hr.1.ne', (innerPhaseY_pos hr).ne']
  ring

private lemma innerPhaseY_sub_innerTimeMap_sub_shift {r : ℝ} (hr : r ∈ Ioo 0 (1 / 2)) :
    innerPhaseY r - innerTimeMap r - innerFrontShift =
      ∫ t in (0 : ℝ)..r, (innerPhaseY t)⁻¹ := by
  have hint_full : IntervalIntegrable (fun t ↦ (innerPhaseY t)⁻¹) volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 integrableOn_inv_innerPhaseY
  have hftc : ∫ t in r..(1 / 2 : ℝ), (innerPhaseY t)⁻¹ =
      innerPhaseY (1 / 2) - (innerPhaseY r - innerTimeMap r) := by
    have hderiv : ∀ t ∈ uIcc r (1 / 2 : ℝ),
        HasDerivAt (fun s ↦ innerPhaseY s - innerTimeMap s) (innerPhaseY t)⁻¹ t := by
      intro t ht; rw [uIcc_of_le hr.2.le] at ht
      exact hasDerivAt_innerPhaseY_sub_innerTimeMap
        ⟨lt_of_lt_of_le hr.1 ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_full.mono_set (uIcc_subset_uIcc_right (mem_uIcc.2 (Or.inl ⟨hr.1.le, hr.2.le⟩))))
    rwa [innerTimeMap_half, sub_zero] at this
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint_full.mono_set (uIcc_subset_uIcc_left (mem_uIcc.2 (Or.inl ⟨hr.1.le, hr.2.le⟩))))
    (hint_full.mono_set (uIcc_subset_uIcc_right (mem_uIcc.2 (Or.inl ⟨hr.1.le, hr.2.le⟩))))
  have hIoo : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (innerPhaseY t)⁻¹ =
      ∫ t in Ioo (0 : ℝ) (1 / 2), (innerPhaseY t)⁻¹ := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  dsimp [innerFrontShift]
  linarith [hftc, hadj, hIoo]

private lemma integral_inv_innerPhaseY_pos_and_le {r : ℝ} (hr : r ∈ Ioo 0 (1 / 2)) :
    0 < ∫ t in (0 : ℝ)..r, (innerPhaseY t)⁻¹ ∧
      ∫ t in (0 : ℝ)..r, (innerPhaseY t)⁻¹ ≤ r / innerPhaseY r := by
  have hr_mem : r ∈ Ioo 0 1 := ⟨hr.1, hr.2.trans (by norm_num)⟩
  have hint_full : IntervalIntegrable (fun t ↦ (innerPhaseY t)⁻¹) volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 integrableOn_inv_innerPhaseY
  have hint_0r := hint_full.mono_set
    (uIcc_subset_uIcc_left (mem_uIcc.2 (Or.inl ⟨hr.1.le, hr.2.le⟩)))
  have hmem_h : r / 2 ∈ uIcc 0 r := mem_uIcc.2 (Or.inl ⟨by linarith [hr.1], by linarith [hr.1]⟩)
  have hint_0h := hint_0r.mono_set (uIcc_subset_uIcc_left hmem_h)
  have hint_hr := hint_0r.mono_set (uIcc_subset_uIcc_right hmem_h)
  constructor
  · have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(r / 2), (innerPhaseY t)⁻¹ := by
      rw [intervalIntegral.integral_of_le (by linarith [hr.1]), integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        (inv_pos.2 (innerPhaseY_pos ⟨ht.1, lt_trans ht.2 (by linarith [hr.2])⟩)).le
    have hhalf_mem : r / 2 ∈ Ioo 0 1 := ⟨half_pos hr.1, by linarith [hr.2]⟩
    have hlow : (r - r / 2) * (innerPhaseY (r / 2))⁻¹ ≤
        ∫ t in (r / 2)..r, (innerPhaseY t)⁻¹ := by
      have hconst : ∫ _ in (r / 2)..r, (innerPhaseY (r / 2))⁻¹ =
          (r - r / 2) * (innerPhaseY (r / 2))⁻¹ := by simp [smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith [hr.1])
        intervalIntegrable_const hint_hr fun t ht ↦ ?_
      have ht_mem : t ∈ Ioo 0 1 :=
        ⟨lt_of_lt_of_le (half_pos hr.1) ht.1, lt_of_le_of_lt ht.2 hr_mem.2⟩
      exact inv_anti₀ (innerPhaseY_pos ht_mem)
        (innerPhaseY_strictAntiOn.antitoneOn hhalf_mem ht_mem ht.1)
    have hpos_low : 0 < (r - r / 2) * (innerPhaseY (r / 2))⁻¹ :=
      mul_pos (by linarith [hr.1]) (inv_pos.2 (innerPhaseY_pos hhalf_mem))
    linarith [hnonneg, hlow, hpos_low,
      intervalIntegral.integral_add_adjacent_intervals hint_0h hint_hr]
  · rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
    have hconst : ∫ _ in Ioo (0 : ℝ) r, (innerPhaseY r)⁻¹ = r / innerPhaseY r := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hr.1.le,
        sub_zero, div_eq_mul_inv]
    rw [← hconst]
    refine setIntegral_mono_on
      (integrableOn_inv_innerPhaseY.mono_set (Ioo_subset_Ioo_right hr.2.le))
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      fun t ht ↦ inv_anti₀ (innerPhaseY_pos hr_mem)
        (innerPhaseY_strictAntiOn ⟨ht.1, lt_trans ht.2 hr_mem.2⟩ hr_mem ht.2).le

/-- Linear drift asymptotic `Y₀(ρ₀ u) - u → α̃` as `u → +∞`. -/
theorem innerFrontProfile_tendsto_alphaTilde :
    Tendsto (fun u ↦ innerPhaseY (innerFrontProfile u) - u) atTop (𝓝 innerFrontShift) := by
  have hbound : ∀ᶠ u in atTop,
      0 ≤ innerPhaseY (innerFrontProfile u) - u - innerFrontShift ∧
        innerPhaseY (innerFrontProfile u) - u - innerFrontShift ≤
          innerFrontProfile u / innerPhaseY (innerFrontProfile u) := by
    filter_upwards [innerFrontProfile_tendsto_atTop.eventually
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
    have hr : innerFrontProfile u ∈ Ioo 0 (1 / 2) := ⟨(innerFrontProfile_mem u).1, hu⟩
    have heq := innerPhaseY_sub_innerTimeMap_sub_shift hr
    rw [innerTimeMap_innerFrontProfile u] at heq
    have h := integral_inv_innerPhaseY_pos_and_le hr
    rw [← heq] at h
    exact ⟨h.1.le, h.2⟩
  have hzero : Tendsto (fun u ↦ innerFrontProfile u / innerPhaseY (innerFrontProfile u))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun u ↦ innerFrontProfile u / innerPhaseY (1 / 2)) atTop (𝓝 0) := by
      simpa using innerFrontProfile_tendsto_atTop.div_const (innerPhaseY (1 / 2))
    refine squeeze_zero' (Filter.Eventually.of_forall fun u ↦
        (div_pos (innerFrontProfile_mem u).1 (innerPhaseY_pos (innerFrontProfile_mem u))).le)
      ?_ h0
    filter_upwards [innerFrontProfile_tendsto_atTop.eventually
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
    exact div_le_div_of_nonneg_left (innerFrontProfile_mem u).1.le
      (innerPhaseY_pos ⟨by norm_num, by norm_num⟩)
      (innerPhaseY_strictAntiOn (innerFrontProfile_mem u) ⟨by norm_num, by norm_num⟩ hu).le
  simpa using (squeeze_zero' (hbound.mono fun _ h ↦ h.1)
    (hbound.mono fun _ h ↦ h.2) hzero).add_const innerFrontShift

/-- Shifted global connecting orbit `ρ₀_matched(u) = ρ₀(u - α̃)` matching `Y₀ ~ u` as `u → +∞`. -/
def matchedInnerProfile (u : ℝ) : ℝ := innerFrontProfile (u - innerFrontShift)

theorem matchedInnerProfile_def :
    matchedInnerProfile = fun u ↦ innerFrontProfile (u - innerFrontShift) := by rfl

@[simp]
theorem matchedInnerProfile_apply (u : ℝ) :
    matchedInnerProfile u = innerFrontProfile (u - innerFrontShift) := by rfl

theorem matchedInnerProfile_mem (u : ℝ) : matchedInnerProfile u ∈ Ioo 0 1 :=
  innerFrontProfile_mem (u - innerFrontShift)

theorem matchedInnerProfile_strictAnti : StrictAnti matchedInnerProfile :=
  fun _ _ hu ↦ innerFrontProfile_strictAnti (sub_lt_sub_right hu innerFrontShift)

theorem matchedInnerProfile_differentiable : Differentiable ℝ matchedInnerProfile :=
  innerFrontProfile_differentiable.comp (differentiable_id.sub_const innerFrontShift)

/-- `matchedInnerProfile` solves `InnerScalarODE` on `ℝ`. -/
theorem matchedInnerProfile_innerScalarODE : InnerScalarODE matchedInnerProfile := by
  rw [innerScalarODE_iff]; intro u
  have hd := (innerFrontProfile_differentiable (u - innerFrontShift)).hasDerivAt.comp u
    ((hasDerivAt_id u).sub_const innerFrontShift)
  change HasDerivAt matchedInnerProfile (deriv innerFrontProfile (u - innerFrontShift) * 1) u at hd
  rw [matchedInnerProfile_apply, hd.deriv, mul_one]
  exact (innerScalarODE_iff innerFrontProfile).1 innerFrontProfile_innerScalarODE
    (u - innerFrontShift)

/-- `(matchedInnerProfile, innerPhaseY ∘ matchedInnerProfile)` solves `InnerLeadingODE`. -/
theorem matchedInnerProfile_innerLeadingODE :
    InnerLeadingODE matchedInnerProfile (fun u ↦ innerPhaseY (matchedInnerProfile u)) := by
  simpa only [innerPhaseY_apply] using
    (innerScalar_iff_innerLeading matchedInnerProfile_differentiable
      matchedInnerProfile_mem).1 matchedInnerProfile_innerScalarODE

private lemma tendsto_sub_const_atBot (c : ℝ) : Tendsto (fun u : ℝ ↦ u - c) atBot atBot :=
  tendsto_atBot_atBot.2 fun b ↦ ⟨b + c, fun _ hu ↦ by linarith⟩

private lemma tendsto_sub_const_atTop (c : ℝ) : Tendsto (fun u : ℝ ↦ u - c) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b + c, fun _ hu ↦ by linarith⟩

theorem matchedInnerProfile_tendsto_atBot : Tendsto matchedInnerProfile atBot (𝓝 1) :=
  innerFrontProfile_tendsto_atBot.comp (tendsto_sub_const_atBot innerFrontShift)

theorem matchedInnerProfile_tendsto_atTop : Tendsto matchedInnerProfile atTop (𝓝 0) :=
  innerFrontProfile_tendsto_atTop.comp (tendsto_sub_const_atTop innerFrontShift)

/-- Rear exponential decay `(1 - ρ₀_matched u) / exp u → A * exp (-α̃)` as `u → -∞`. -/
theorem matchedInnerProfile_tendsto_rear_asymp :
    Tendsto (fun u ↦ (1 - matchedInnerProfile u) / Real.exp u) atBot
      (𝓝 (innerRearCoeff * Real.exp (-innerFrontShift))) := by
  have hshift := innerFrontProfile_tendsto_rear_asymp.comp
    (tendsto_sub_const_atBot innerFrontShift)
  have hmul := hshift.const_mul (Real.exp (-innerFrontShift))
  rw [mul_comm] at hmul
  refine hmul.congr fun u ↦ ?_
  dsimp [Function.comp_def]
  rw [matchedInnerProfile_apply, Real.exp_sub, Real.exp_neg]
  field_simp [(Real.exp_pos innerFrontShift).ne', (Real.exp_pos u).ne']

/-- Exact vanishing drift `Y₀(ρ₀_matched u) - u → 0` as `u → +∞`. -/
theorem matchedInnerProfile_tendsto_sub_zero :
    Tendsto (fun u ↦ innerPhaseY (matchedInnerProfile u) - u) atTop (𝓝 0) := by
  have h := (innerFrontProfile_tendsto_alphaTilde.comp
    (tendsto_sub_const_atTop innerFrontShift)).sub_const innerFrontShift
  have h0 : Tendsto (fun u ↦ innerPhaseY (innerFrontProfile (u - innerFrontShift)) -
      (u - innerFrontShift) - innerFrontShift) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using h
  exact h0.congr fun u ↦ by rw [matchedInnerProfile_apply]; ring

/-- Front ratio `Y₀(ρ₀_matched u) / u → 1` as `u → +∞`. -/
theorem matchedInnerProfile_tendsto_Y_div_u :
    Tendsto (fun u ↦ innerPhaseY (matchedInnerProfile u) / u) atTop (𝓝 1) := by
  have h1 : Tendsto (fun u ↦ (innerPhaseY (matchedInnerProfile u) - u) / u + 1) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (matchedInnerProfile_tendsto_sub_zero.mul
      tendsto_inv_atTop_zero).add_const (1 : ℝ)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  field_simp [hu.ne']; ring

/-- Quadratic asymptotic `Y₀(ρ₀_matched u)² - u² → 0` as `u → +∞`. -/
theorem matchedInnerProfile_tendsto_sq_sub :
    Tendsto (fun u ↦ innerPhaseY (matchedInnerProfile u) ^ 2 - u ^ 2) atTop (𝓝 0) := by
  have hbound : ∀ᶠ u in atTop,
      0 ≤ innerPhaseY (matchedInnerProfile u) ^ 2 - u ^ 2 ∧
        innerPhaseY (matchedInnerProfile u) ^ 2 - u ^ 2 ≤ 2 * matchedInnerProfile u := by
    filter_upwards [matchedInnerProfile_tendsto_atTop.eventually
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_gt_atTop (0 : ℝ)] with u hu hupos
    have hr : matchedInnerProfile u ∈ Ioo 0 (1 / 2) := ⟨(matchedInnerProfile_mem u).1, hu⟩
    have heq := innerPhaseY_sub_innerTimeMap_sub_shift hr
    rw [matchedInnerProfile_apply, innerTimeMap_innerFrontProfile] at heq
    have hint := integral_inv_innerPhaseY_pos_and_le hr
    have hdiff_eq : innerPhaseY (matchedInnerProfile u) - u =
        ∫ t in (0 : ℝ)..(matchedInnerProfile u), (innerPhaseY t)⁻¹ := by
      rw [matchedInnerProfile_apply, ← heq]; ring
    have hdiff_pos : 0 < innerPhaseY (matchedInnerProfile u) - u := hdiff_eq ▸ hint.1
    have hdiff_le : innerPhaseY (matchedInnerProfile u) - u ≤
        matchedInnerProfile u / innerPhaseY (matchedInnerProfile u) := hdiff_eq ▸ hint.2
    rw [show innerPhaseY (matchedInnerProfile u) ^ 2 - u ^ 2 =
        (innerPhaseY (matchedInnerProfile u) - u) *
          (innerPhaseY (matchedInnerProfile u) + u) by ring]
    refine ⟨mul_nonneg hdiff_pos.le (by linarith), ?_⟩
    calc
      (innerPhaseY (matchedInnerProfile u) - u) * (innerPhaseY (matchedInnerProfile u) + u)
          ≤ (matchedInnerProfile u / innerPhaseY (matchedInnerProfile u)) *
              (2 * innerPhaseY (matchedInnerProfile u)) :=
            mul_le_mul hdiff_le (by linarith) (by linarith)
              (div_nonneg (matchedInnerProfile_mem u).1.le
                (innerPhaseY_pos (matchedInnerProfile_mem u)).le)
      _ = 2 * matchedInnerProfile u := by
            rw [div_mul_eq_mul_div, mul_left_comm (matchedInnerProfile u) 2, ← mul_assoc,
              mul_div_cancel_right₀ _ (innerPhaseY_pos (matchedInnerProfile_mem u)).ne']
  exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    (by simpa using matchedInnerProfile_tendsto_atTop.const_mul 2)

/-- Front Gaussian asymptotic `ρ₀_matched(u) / (exp (-1) * exp (-u² / 2)) → 1` as `u → +∞`. -/
theorem matchedInnerProfile_tendsto_front_gaussian :
    Tendsto (fun u ↦ matchedInnerProfile u / (Real.exp (-1) * Real.exp (-u ^ 2 / 2)))
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun u ↦ Real.log (matchedInnerProfile u) - (-1 - u ^ 2 / 2))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun u ↦ matchedInnerProfile u -
        (innerPhaseY (matchedInnerProfile u) ^ 2 - u ^ 2) / 2) atTop (𝓝 0) := by
      simpa using
        matchedInnerProfile_tendsto_atTop.sub (matchedInnerProfile_tendsto_sq_sub.div_const 2)
    refine hlim.congr fun u ↦ ?_
    linarith [innerPhaseY_sq (matchedInnerProfile_mem u).1]
  have hexp : Tendsto (fun u ↦ Real.exp (Real.log (matchedInnerProfile u) - (-1 - u ^ 2 / 2)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr fun u ↦ ?_
  rw [Real.exp_sub, Real.exp_log (matchedInnerProfile_mem u).1, sub_eq_add_neg, Real.exp_add,
    neg_div]

/-- Uniqueness of the matched connecting orbit: any differentiable solution `ρ₁ : ℝ → (0, 1)` of
`InnerScalarODE` satisfying `Y₀(ρ₁ u) - u → 0` as `u → +∞` equals `matchedInnerProfile`. -/
theorem matchedInnerProfile_unique {ρ₁ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ₁)
    (hmem : ∀ u : ℝ, ρ₁ u ∈ Ioo 0 1) (hODE : InnerScalarODE ρ₁)
    (hmatch : Tendsto (fun u ↦ innerPhaseY (ρ₁ u) - u) atTop (𝓝 0)) :
    ρ₁ = matchedInnerProfile := by
  rcases innerScalar_eq_shift hdiff hmem hODE with ⟨c, hc⟩
  have hlim_shift : Tendsto (fun u ↦ innerPhaseY (innerFrontProfile (u + c)) - (u + c) + c)
      atTop (𝓝 (innerFrontShift + c)) :=
    (innerFrontProfile_tendsto_alphaTilde.comp
      (tendsto_id.atTop_add tendsto_const_nhds : Tendsto (fun u ↦ u + c) atTop atTop)).add_const c
  have hlim_eq : Tendsto (fun u ↦ innerPhaseY (ρ₁ u) - u) atTop (𝓝 (innerFrontShift + c)) :=
    hlim_shift.congr fun u ↦ by rw [hc u]; ring
  have hc_val : c = -innerFrontShift := by
    linarith [tendsto_nhds_unique hlim_eq hmatch]
  funext u
  rw [hc u, hc_val, matchedInnerProfile_apply, sub_eq_add_neg]

/-- Matched outer-inner amplitude constant `K̄_ρ = 1 / (e * χ_ρ^(χ_ρ / ε²))`. -/
def matchedKBarRho (chiRho eps : ℝ) : ℝ :=
  (Real.exp 1 * chiRho ^ (chiRho / eps ^ 2))⁻¹

theorem matchedKBarRho_def :
    matchedKBarRho = fun chiRho eps ↦ (Real.exp 1 * chiRho ^ (chiRho / eps ^ 2))⁻¹ := by rfl

@[simp]
theorem matchedKBarRho_apply (chiRho eps : ℝ) :
    matchedKBarRho chiRho eps = (Real.exp 1 * chiRho ^ (chiRho / eps ^ 2))⁻¹ := by rfl

/-- Positivity of `matchedKBarRho` for `0 < χ_ρ`. -/
theorem matchedKBarRho_pos {chiRho : ℝ} (hchi : 0 < chiRho) (eps : ℝ) :
    0 < matchedKBarRho chiRho eps := by
  rw [matchedKBarRho_apply]
  exact inv_pos.2 (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hchi _))

/-- Cancellation identity `K̄_ρ * χ_ρ^(χ_ρ / ε²) = exp (-1)` for `0 < χ_ρ`. -/
theorem matchedKBarRho_mul_rpow {chiRho : ℝ} (hchi : 0 < chiRho) (eps : ℝ) :
    matchedKBarRho chiRho eps * chiRho ^ (chiRho / eps ^ 2) = Real.exp (-1) := by
  rw [matchedKBarRho_apply, Real.exp_neg]
  field_simp [(Real.rpow_pos_of_pos hchi _).ne']

/-- Exact asymptotic matching of `matchedInnerProfile` to `K̄_ρ χ_ρ^(χ_ρ / ε²) exp (-u² / 2)` as
`u → +∞`. -/
theorem matchedInnerProfile_tendsto_front_asymp {chiRho : ℝ} (hchi : 0 < chiRho) (eps : ℝ) :
    Tendsto (fun u ↦ matchedInnerProfile u /
      (matchedKBarRho chiRho eps * chiRho ^ (chiRho / eps ^ 2) * Real.exp (-u ^ 2 / 2)))
      atTop (𝓝 1) := by
  simpa only [matchedKBarRho_mul_rpow hchi eps] using matchedInnerProfile_tendsto_front_gaussian

end Papers.arxiv_2606_17891
