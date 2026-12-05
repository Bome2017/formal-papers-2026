module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minyoung Kim, "Linear stability of
   electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode
   selection", arXiv:2610.02474 (v1), https://arxiv.org/abs/2610.02474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02474.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Source Discrepancies and Counterexamples

This module formalizes the mathematical verification and counterexamples for the two localized
typographical discrepancies in `FLMguide.tex`
(`arXiv:2610.02474v1`):

1. **Omitted potential factor $V$ in the printed perturbation anion flux**
   (`FLMguide.tex:431-441`): the bulk anion Nernst--Planck equation (`eq:perturbc-`) has
   wall-normal flux derivative $\partial_y \hat{J}_-$ where
   $\hat{J}_- = D\hat{c}_- - V(\bar{c}_- D\hat{\phi} + \hat{c}_- D\bar{\phi})$, so imposing
   $\hat{J}_- = 0$ at $y = 0, 2$ yields exact global integral conservation over $[0, 2]$, whereas
   the printed display omits $V$ and disagrees for $V \neq 1$.
2. **Intermediate conjugation sign in the polymer work decomposition**
   (`FLMguide.tex:2162`, `eq:app_normal_shear_decomposition`): the intermediate expression
   $-(D\hat{u} - ik\hat{v})^* \hat{\tau}_{p,xy}$ differs in sign on the $ik\hat{v}^*$ term from
   both the preceding expression $-(D\hat{u})^* \hat{\tau}_{p,xy} + ik\hat{v}^* \hat{\tau}_{p,xy}$
   and the final expression $-\hat{\gamma}^* \hat{\tau}_{p,xy} = -(D\hat{u} + ik\hat{v})^*
   \hat{\tau}_{p,xy}$ whenever $k \neq 0$, $\hat{v}(y) \neq 0$, and $\hat{\tau}_{p,xy} \neq 0$.

## Main declarations

* `Papers.«arxiv-2610.02474».perturbationAnionFlux_sub_printed`,
  `Papers.«arxiv-2610.02474».deriv_perturbationAnionFlux`,
  `Papers.«arxiv-2610.02474».anion_transport_integral_balance`,
  `Papers.«arxiv-2610.02474».perturbationAnionFlux_ne_printed`,
  `Papers.«arxiv-2610.02474».perturbationAnionFlux_discrepancy_witness`: Anion flux discrepancy.
* `Papers.«arxiv-2610.02474».conjugate_shearRate_true_identity`,
  `Papers.«arxiv-2610.02474».conjugate_shearRate_sign_discrepancy`,
  `Papers.«arxiv-2610.02474».conjugate_shearRate_sign_witness`: Conjugated shear-rate sign error.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open MeasureTheory Set

/-! ### 1. Printed Anion Flux Discrepancy (`FLMguide.tex:431-441`) -/

/-- Exact difference between the Nernst--Planck perturbation anion flux $\hat{J}_-$ and the
printed expression omitting $V$ in `FLMguide.tex:431-441`. -/
theorem perturbationAnionFlux_sub_printed (V : ℝ) (cNegBar phiBar : ℝ → ℝ)
    (cNegHat phiHat : ℝ → ℂ) (y : ℝ) :
    perturbationAnionFlux V cNegBar phiBar cNegHat phiHat y -
      perturbationAnionFluxPrinted cNegBar phiBar cNegHat phiHat y =
      (1 - (V : ℂ)) *
        ((cNegBar y : ℂ) * deriv phiHat y + cNegHat y * ((deriv phiBar y : ℝ) : ℂ)) := by
  simp only [perturbationAnionFlux_apply, perturbationAnionFluxPrinted_apply]
  ring

/-- The wall-normal derivative of `perturbationAnionFlux` equals the diffusive--electromigration
flux derivative appearing in the perturbation anion transport equation `eq:perturbc-`. -/
theorem deriv_perturbationAnionFlux (V : ℝ) {cNegBar phiBar : ℝ → ℝ}
    {cNegHat phiHat : ℝ → ℂ} {y : ℝ}
    (hcNb : DifferentiableAt ℝ cNegBar y) (hpb' : DifferentiableAt ℝ (deriv phiBar) y)
    (hcNh' : DifferentiableAt ℝ (deriv cNegHat) y) (hph' : DifferentiableAt ℝ (deriv phiHat) y)
    (hcNh : DifferentiableAt ℝ cNegHat y) :
    deriv (perturbationAnionFlux V cNegBar phiBar cNegHat phiHat) y =
      deriv (deriv cNegHat) y -
        (V : ℂ) * deriv (fun s ↦ (cNegBar s : ℂ) * deriv phiHat s +
          cNegHat s * ((deriv phiBar s : ℝ) : ℂ)) y := by
  have hfn : perturbationAnionFlux V cNegBar phiBar cNegHat phiHat =
      fun s ↦ deriv cNegHat s -
        (V : ℂ) * ((cNegBar s : ℂ) * deriv phiHat s +
          cNegHat s * ((deriv phiBar s : ℝ) : ℂ)) := by
    ext s; simp [perturbationAnionFlux_apply]
  rw [hfn]
  have hd_flux : DifferentiableAt ℝ
      (fun s ↦ (cNegBar s : ℂ) * deriv phiHat s + cNegHat s * ((deriv phiBar s : ℝ) : ℂ)) y :=
    ((HasDerivAt.ofReal_comp hcNb.hasDerivAt).mul hph'.hasDerivAt).add
      (hcNh.hasDerivAt.mul (HasDerivAt.ofReal_comp hpb'.hasDerivAt)) |>.differentiableAt
  exact (hcNh'.hasDerivAt.sub (hd_flux.hasDerivAt.const_mul (V : ℂ))).deriv

/-- Integrating the anion Nernst--Planck perturbation equation `eq:perturbc-` over `[0, 2]` with
no-penetration velocity ($\hat{v}(0) = \hat{v}(2) = 0$) and zero corrected perturbation anion flux
($\hat{J}_-(0) = \hat{J}_-(2) = 0$) yields exact global anion integral balance. -/
theorem anion_transport_integral_balance {Pe V k : ℝ} (hPe : Pe ≠ 0) (σ : ℂ)
    {Ubar cNegBar phiBar : ℝ → ℝ} {vHat cNegHat phiHat : ℝ → ℂ}
    (hU : Continuous Ubar)
    (hcNb : Differentiable ℝ cNegBar) (hcNb' : Continuous (deriv cNegBar))
    (hpb' : Differentiable ℝ (deriv phiBar))
    (hv : Differentiable ℝ vHat) (hv' : Continuous (deriv vHat))
    (hcNh : Differentiable ℝ cNegHat) (hcNh' : Differentiable ℝ (deriv cNegHat))
    (hph : Differentiable ℝ phiHat) (hph' : Differentiable ℝ (deriv phiHat))
    (hv0 : vHat 0 = 0) (hv2 : vHat 2 = 0)
    (hJ0 : perturbationAnionFlux V cNegBar phiBar cNegHat phiHat 0 = 0)
    (hJ2 : perturbationAnionFlux V cNegBar phiBar cNegHat phiHat 2 = 0)
    (hEq : ∀ y ∈ Icc (0 : ℝ) 2,
      σ * cNegHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cNegHat y +
          vHat y * ((deriv cNegBar y : ℝ) : ℂ) =
        ((Pe⁻¹ : ℝ) : ℂ) * (deriv (deriv cNegHat) y - (k : ℂ) ^ 2 * cNegHat y +
          (k : ℂ) ^ 2 * (V : ℂ) * (cNegBar y : ℂ) * phiHat y -
          (V : ℂ) * deriv (fun s ↦ (cNegBar s : ℂ) * deriv phiHat s +
            cNegHat s * ((deriv phiBar s : ℝ) : ℂ)) y)) :
    ∫ y in (0 : ℝ)..2,
      ((Pe : ℂ) * (σ * cNegHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cNegHat y -
        deriv vHat y * (cNegBar y : ℂ)) +
        (k : ℂ) ^ 2 * cNegHat y -
        (k : ℂ) ^ 2 * (V : ℂ) * (cNegBar y : ℂ) * phiHat y) = 0 := by
  have hPeC : (Pe : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPe
  let J := perturbationAnionFlux V cNegBar phiBar cNegHat phiHat
  let rhsInt : ℝ → ℂ := fun y ↦
    (Pe : ℂ) * (σ * cNegHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cNegHat y +
      vHat y * ((deriv cNegBar y : ℝ) : ℂ)) +
      (k : ℂ) ^ 2 * cNegHat y - (k : ℂ) ^ 2 * (V : ℂ) * (cNegBar y : ℂ) * phiHat y
  have hJ_diff (y : ℝ) : DifferentiableAt ℝ J y := by
    have hfn : J = fun s ↦ deriv cNegHat s -
        (V : ℂ) * ((cNegBar s : ℂ) * deriv phiHat s +
          cNegHat s * ((deriv phiBar s : ℝ) : ℂ)) := by
      ext s; simp [J, perturbationAnionFlux_apply]
    rw [hfn]
    have hd1 := (HasDerivAt.ofReal_comp (hcNb y).hasDerivAt).mul (hph' y).hasDerivAt
    have hd2 := (hcNh y).hasDerivAt.mul (HasDerivAt.ofReal_comp (hpb' y).hasDerivAt)
    exact ((hcNh' y).hasDerivAt.sub ((hd1.add hd2).const_mul (V : ℂ))).differentiableAt
  have hJ_deriv : ∀ y ∈ uIcc (0 : ℝ) 2, HasDerivAt J (rhsInt y) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hy
    have hD : deriv J y = rhsInt y := by
      rw [deriv_perturbationAnionFlux V (hcNb y) (hpb' y) (hcNh' y) (hph' y) (hcNh y)]
      have he := congrArg (fun z : ℂ ↦ (Pe : ℂ) * z) (hEq y hy)
      have hPeMul : (Pe : ℂ) * ((Pe⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast; exact mul_inv_cancel₀ hPeC
      rw [← mul_assoc, hPeMul, one_mul] at he
      linear_combination -he
    rw [← hD]
    exact (hJ_diff y).hasDerivAt
  have hrhs_cont : Continuous rhsInt := by
    have hc1 := hcNh.continuous
    have hc2 := Complex.continuous_ofReal.comp hU
    have hc3 := hv.continuous
    have hc4 := Complex.continuous_ofReal.comp hcNb'
    have hc5 := Complex.continuous_ofReal.comp hcNb.continuous
    have hc6 := hph.continuous
    fun_prop
  have hFTC : ∫ y in (0 : ℝ)..2, rhsInt y = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hJ_deriv
      (hrhs_cont.intervalIntegrable 0 2)]
    dsimp only [J]
    rw [hJ0, hJ2, sub_zero]
  have hibp : ∫ y in (0 : ℝ)..2, vHat y * ((deriv cNegBar y : ℝ) : ℂ) =
      -∫ y in (0 : ℝ)..2, deriv vHat y * (cNegBar y : ℂ) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ (hv y).hasDerivAt)
      (fun y _ ↦ HasDerivAt.ofReal_comp (hcNb y).hasDerivAt)
      (hv'.intervalIntegrable 0 2)
      ((Complex.continuous_ofReal.comp hcNb').intervalIntegrable 0 2)
    rw [hv0, hv2] at h
    simpa using h
  let A : ℝ → ℂ := fun y ↦
    (Pe : ℂ) * (σ * cNegHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cNegHat y) +
      (k : ℂ) ^ 2 * cNegHat y - (k : ℂ) ^ 2 * (V : ℂ) * (cNegBar y : ℂ) * phiHat y
  have hA_cont : Continuous A := by
    have hc1 := hcNh.continuous
    have hc2 := Complex.continuous_ofReal.comp hU
    have hc3 := Complex.continuous_ofReal.comp hcNb.continuous
    have hc4 := hph.continuous
    fun_prop
  have hB1_cont : Continuous (fun y ↦ (Pe : ℂ) * (vHat y * ((deriv cNegBar y : ℝ) : ℂ))) := by
    have hc1 := hv.continuous
    have hc2 := Complex.continuous_ofReal.comp hcNb'
    fun_prop
  have hB2_cont : Continuous (fun y ↦ (Pe : ℂ) * (deriv vHat y * (cNegBar y : ℂ))) := by
    have hc1 := Complex.continuous_ofReal.comp hcNb.continuous
    fun_prop
  have hrhs_eq : rhsInt = fun y ↦ A y + (Pe : ℂ) * (vHat y * ((deriv cNegBar y : ℝ) : ℂ)) := by
    ext y; simp only [rhsInt, A]; ring
  have hlhs_eq : (fun y ↦
      (Pe : ℂ) * (σ * cNegHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cNegHat y -
        deriv vHat y * (cNegBar y : ℂ)) +
        (k : ℂ) ^ 2 * cNegHat y -
        (k : ℂ) ^ 2 * (V : ℂ) * (cNegBar y : ℂ) * phiHat y) =
      fun y ↦ A y - (Pe : ℂ) * (deriv vHat y * (cNegBar y : ℂ)) := by
    ext y; simp only [A]; ring
  rw [hlhs_eq, intervalIntegral.integral_sub (hA_cont.intervalIntegrable 0 2)
    (hB2_cont.intervalIntegrable 0 2)]
  rw [hrhs_eq, intervalIntegral.integral_add (hA_cont.intervalIntegrable 0 2)
    (hB1_cont.intervalIntegrable 0 2)] at hFTC
  have hB1_mul : ∫ y in (0 : ℝ)..2, (Pe : ℂ) * (vHat y * ((deriv cNegBar y : ℝ) : ℂ)) =
      (Pe : ℂ) * ∫ y in (0 : ℝ)..2, vHat y * ((deriv cNegBar y : ℝ) : ℂ) :=
    intervalIntegral.integral_const_mul _ _
  have hB2_mul : ∫ y in (0 : ℝ)..2, (Pe : ℂ) * (deriv vHat y * (cNegBar y : ℂ)) =
      (Pe : ℂ) * ∫ y in (0 : ℝ)..2, deriv vHat y * (cNegBar y : ℂ) :=
    intervalIntegral.integral_const_mul _ _
  rw [hB1_mul, hibp] at hFTC
  rw [hB2_mul]
  linear_combination hFTC

/-- Whenever $V \neq 1$ and the electromigration--advection flux term is nonzero, the corrected
perturbation anion flux differs strictly from the printed expression in `FLMguide.tex:431-441`. -/
theorem perturbationAnionFlux_ne_printed {V : ℝ} (hV : V ≠ 1) {cNegBar phiBar : ℝ → ℝ}
    {cNegHat phiHat : ℝ → ℂ} {y : ℝ}
    (hflux : (cNegBar y : ℂ) * deriv phiHat y + cNegHat y * ((deriv phiBar y : ℝ) : ℂ) ≠ 0) :
    perturbationAnionFlux V cNegBar phiBar cNegHat phiHat y ≠
      perturbationAnionFluxPrinted cNegBar phiBar cNegHat phiHat y := by
  intro heq
  have hsub := perturbationAnionFlux_sub_printed V cNegBar phiBar cNegHat phiHat y
  rw [heq, sub_self] at hsub
  have h1V : (1 : ℂ) - (V : ℂ) ≠ 0 := by
    intro h0
    apply hV
    exact Complex.ofReal_injective (sub_eq_zero.mp h0).symm
  exact absurd hsub.symm (mul_ne_zero h1V hflux)

/-- Explicit smooth witness at $V = 2$ satisfying the channel base-state normalizations
($\int_0^2 \bar{c}_-\,dy = 2$, $\bar{\phi}(0)=0$, $\bar{\phi}(2)=1$) and potential boundary
conditions ($\hat{\phi}(0)=\hat{\phi}(2)=0$) where the printed flux vanishes at both walls
$y = 0, 2$ while the true Nernst--Planck perturbation anion flux is nonzero at both walls. -/
theorem perturbationAnionFlux_discrepancy_witness :
    ∃ (cNegBar phiBar : ℝ → ℝ) (cNegHat phiHat : ℝ → ℂ),
      Differentiable ℝ cNegBar ∧ Differentiable ℝ phiBar ∧
      Differentiable ℝ cNegHat ∧ Differentiable ℝ phiHat ∧
      (∫ y in (0 : ℝ)..2, cNegBar y) = 2 ∧
      phiBar 0 = 0 ∧ phiBar 2 = 1 ∧ phiHat 0 = 0 ∧ phiHat 2 = 0 ∧
      perturbationAnionFluxPrinted cNegBar phiBar cNegHat phiHat 0 = 0 ∧
      perturbationAnionFluxPrinted cNegBar phiBar cNegHat phiHat 2 = 0 ∧
      perturbationAnionFlux 2 cNegBar phiBar cNegHat phiHat 0 ≠ 0 ∧
      perturbationAnionFlux 2 cNegBar phiBar cNegHat phiHat 2 ≠ 0 := by
  let cNegBar : ℝ → ℝ := fun _ ↦ 1
  let phiBar : ℝ → ℝ := fun y ↦ y / 2
  let cNegHat : ℝ → ℂ := fun y ↦ ((y * (2 - y) : ℝ) : ℂ)
  let phiHat : ℝ → ℂ := fun y ↦ ((y * (2 - y) : ℝ) : ℂ)
  have hd_quad (y : ℝ) :
      HasDerivAt (fun s : ℝ ↦ ((s * (2 - s) : ℝ) : ℂ)) ((2 - 2 * y : ℝ) : ℂ) y := by
    have hp : HasDerivAt (fun s : ℝ ↦ s * (2 - s)) (1 * (2 - y) + y * (0 - 1)) y :=
      (hasDerivAt_id y).mul ((hasDerivAt_const y 2).sub (hasDerivAt_id y))
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (2 - s)) (2 - 2 * y) y := by
      convert hp using 1; ring
    exact HasDerivAt.ofReal_comp h1
  have hd_cN : deriv cNegHat = fun y ↦ ((2 - 2 * y : ℝ) : ℂ) :=
    funext fun y ↦ (hd_quad y).deriv
  have hd_pB : deriv phiBar = fun _ ↦ (1 / 2 : ℝ) := funext fun y ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) y :=
      (hasDerivAt_id y).div_const 2
    exact hp.deriv
  refine ⟨cNegBar, phiBar, cNegHat, phiHat, differentiable_const 1,
    (differentiable_id.div_const 2), (fun y ↦ (hd_quad y).differentiableAt),
    (fun y ↦ (hd_quad y).differentiableAt), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cNegBar]
  · simp [phiBar]
  · norm_num [phiBar]
  · simp [phiHat]
  · simp [phiHat]
  · rw [perturbationAnionFluxPrinted_apply, hd_cN, hd_pB]
    simp [cNegBar, cNegHat]
  · rw [perturbationAnionFluxPrinted_apply, hd_cN, hd_pB]
    simp [cNegBar, cNegHat]
  · rw [perturbationAnionFlux_apply, hd_cN, hd_pB]
    simp [cNegBar, cNegHat]; norm_num
  · rw [perturbationAnionFlux_apply, hd_cN, hd_pB]
    simp [cNegBar, cNegHat]; norm_num

/-! ### 2. Conjugate Shear-Rate Sign Discrepancy (`FLMguide.tex:2162`) -/

/-- The true identity for the shear-stress polymer work integrand in
`eq:app_normal_shear_decomposition`: $-(D\hat{u})^*\hat{\tau}_{p,xy} +
ik\hat{v}^*\hat{\tau}_{p,xy} = -\hat{\gamma}^*\hat{\tau}_{p,xy}$. -/
theorem conjugate_shearRate_true_identity (k : ℝ) (uHat vHat : ℝ → ℂ) (y : ℝ) (tauXY : ℂ) :
    -(starRingEnd ℂ (deriv uHat y)) * tauXY +
        Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) * tauXY =
      -(starRingEnd ℂ (shearRate k uHat vHat y)) * tauXY := by
  simp only [shearRate_apply, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The intermediate printed expression `-(D\hat{u} - ik\hat{v})^*\hat{\tau}_{p,xy}` in
`FLMguide.tex:2162` differs from `-(D\hat{u})^*\hat{\tau}_{p,xy} + ik\hat{v}^*\hat{\tau}_{p,xy}`
whenever $k \neq 0$, $\hat{v}(y) \neq 0$, and $\hat{\tau}_{p,xy} \neq 0$. -/
theorem conjugate_shearRate_sign_discrepancy {k : ℝ} (hk : k ≠ 0) (uHat vHat : ℝ → ℂ)
    (y : ℝ) {tauXY : ℂ} (hv : vHat y ≠ 0) (htau : tauXY ≠ 0) :
    -(starRingEnd ℂ (deriv uHat y - Complex.I * (k : ℂ) * vHat y)) * tauXY ≠
      -(starRingEnd ℂ (deriv uHat y)) * tauXY +
        Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) * tauXY := by
  intro heq
  have hdiff :
      (-(starRingEnd ℂ (deriv uHat y)) * tauXY +
          Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) * tauXY) -
        (-(starRingEnd ℂ (deriv uHat y - Complex.I * (k : ℂ) * vHat y)) * tauXY) =
        2 * Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) * tauXY := by
    simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [heq, sub_self] at hdiff
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hvconj : starRingEnd ℂ (vHat y) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hv
  have hprod : 2 * Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) * tauXY ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 Complex.I_ne_zero) hkC) hvconj) htau
  exact hprod hdiff.symm

/-- Concrete witness refuting the intermediate sign in `FLMguide.tex:2162` at $k = 1$,
$\hat{u} = 0$, $\hat{v} = 1$, and $\hat{\tau}_{p,xy} = 1$, where the printed middle expression
evaluates to $-i$ while the true value is $+i$. -/
theorem conjugate_shearRate_sign_witness :
    ∃ (k : ℝ) (uHat vHat : ℝ → ℂ) (y : ℝ) (tauXY : ℂ),
      k ≠ 0 ∧ vHat y ≠ 0 ∧ tauXY ≠ 0 ∧
      -(starRingEnd ℂ (deriv uHat y - Complex.I * (k : ℂ) * vHat y)) * tauXY ≠
        -(starRingEnd ℂ (deriv uHat y)) * tauXY +
          Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) * tauXY ∧
      -(starRingEnd ℂ (deriv uHat y - Complex.I * (k : ℂ) * vHat y)) * tauXY = -Complex.I ∧
      -(starRingEnd ℂ (deriv uHat y)) * tauXY +
          Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) * tauXY = Complex.I := by
  refine ⟨1, (fun _ ↦ 0), (fun _ ↦ 1), 0, 1, one_ne_zero, one_ne_zero, one_ne_zero,
    conjugate_shearRate_sign_discrepancy one_ne_zero _ _ 0 one_ne_zero one_ne_zero, ?_, ?_⟩
  · simp
  · simp

end Papers.arxiv_2610_02474
