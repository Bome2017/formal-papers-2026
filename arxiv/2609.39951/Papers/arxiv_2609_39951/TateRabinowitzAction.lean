module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, "Spectral
   Numbers in Tate Rabinowitz Floer Homology", arXiv:2609.39951,
   https://arxiv.org/abs/2609.39951, DOI: https://doi.org/10.3842/SIGMA.2026.098. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2609_39951.RabinowitzAction
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Liouville.Radial
public import TauCeti.Topology.Circle.AddCircle

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Tate Rabinowitz Action Functional

This module formalizes the standard exact symplectic plane `(ℂ, ω_ℂ = dx ∧ dy = dλ_ℂ)`, the
plane moment Hamiltonian `μ_κ(z) = π |z|² - κ`, its Hamiltonian vector field
`X_{μ_κ}(z) = 2π i z`, the winding loops `w^ℓ` and target circle rotations on `SmoothLoopSpace`,
the domain-to-target equivariance `(r • w^ℓ)(t) = e^{2π i ℓ r} w^ℓ(t)`, the natural critical-point
equivalence `ℤ × S¹ ≃ crit 𝒜^{μ_κ}` for `κ > 0`, the critical action formula
`𝒜^{μ_κ}(e^{2π i r} w^ℓ, ℓ) = κ ℓ`, and the Tate space
`𝒯 = (𝓛_M × ℝ) ×_{S¹} (𝓛_ℂ × ℝ)` together with the descended Tate Rabinowitz action functional
`𝔄^H_κ([v, τ, w, σ]) = 𝒜^H(v, τ) + 𝒜^{μ_κ}(w, σ)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_39951.complexSymplecticForm`,
  `Papers.arxiv_2609_39951.complexLiouvilleForm`,
  `Papers.arxiv_2609_39951.isExactSymplecticForm_complex`: the standard exact symplectic
  structure `ω_ℂ = dx ∧ dy` and radial primitive `λ_ℂ = (x dy - y dx) / 2` on `ℂ`.
* `Papers.arxiv_2609_39951.planeMomentHamiltonian`,
  `Papers.arxiv_2609_39951.rabinowitzHamVectorField_planeMomentHamiltonian`: the moment
  Hamiltonian `μ_κ(z) = π ‖z‖² - κ` and its Hamiltonian vector field `X_{μ_κ}(z) = 2π i z`.
* `Papers.arxiv_2609_39951.circleRotate`, `Papers.arxiv_2609_39951.targetRotateLoop`,
  `Papers.arxiv_2609_39951.planeWindingLoop`: target `S¹`-rotations `z ↦ e^{2π i r} z` and
  standard winding loops `t ↦ √(κ / π) e^{2π i ℓ t}`, with target-rotation invariance
  `rabinowitzAction_targetRotateLoop` and domain-to-target equivariance
  `reparamLoop_targetRotateLoop_planeWindingLoop`.
* `Papers.arxiv_2609_39951.planeCriticalEquiv`,
  `Papers.arxiv_2609_39951.rabinowitzAction_planeCritical`: for `κ > 0`, the canonical bijection
  `ℤ × AddCircle (1 : ℝ) ≃ {p // IsRabinowitzCriticalPoint complexSymplecticForm (μ_κ) p}` and the
  critical action value `𝒜^{μ_κ}(planeCriticalEquiv hκ (ℓ, r)) = κ * ℓ`.
* `Papers.arxiv_2609_39951.tateSetoid`, `Papers.arxiv_2609_39951.TateSpace`,
  `Papers.arxiv_2609_39951.tateRabinowitzAction`: the diagonal `S¹`-quotient Tate space
  `(𝓛_M × ℝ) ×_{S¹} (𝓛_ℂ × ℝ)` and the descended Tate Rabinowitz action functional `𝔄^H_κ`.

## Source correspondence

* `rabquant16.tex`, Section 3 ("The Tate Rabinowitz action
  functional", lines 217–272) and the winding-loop equivariance identity from Section 4
  (lines 300–305).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Real

namespace Papers.arxiv_2609_39951

/-! ### Standard exact symplectic structure on `ℂ` -/

/-- The standard smooth symplectic two-form `ω_ℂ = dx ∧ dy` on `ℂ`. -/
def complexSymplecticForm : TauCeti.SmoothTwoForm 𝓘(ℝ, ℂ) ℂ :=
  TauCeti.stdComplexSymplecticForm.constSmooth

/-- Unfolding formula for `complexSymplecticForm`. -/
theorem complexSymplecticForm_def :
    complexSymplecticForm = TauCeti.stdComplexSymplecticForm.constSmooth :=
  (rfl)

/-- Pointwise evaluation `ω_ℂ(u, w) = u.re * w.im - u.im * w.re`. -/
@[grind =]
theorem complexSymplecticForm_eval₂ (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z) :
    complexSymplecticForm.eval₂ z u w =
      (NormedSpace.fromTangentSpace z u).re * (NormedSpace.fromTangentSpace z w).im -
        (NormedSpace.fromTangentSpace z u).im * (NormedSpace.fromTangentSpace z w).re := by
  rw [complexSymplecticForm_def, TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply,
    TauCeti.stdComplexSymplecticForm_apply]

/-- The standard radial Liouville primitive `λ_ℂ = (x dy - y dx) / 2` on `ℂ`. -/
def complexLiouvilleForm : TauCeti.SmoothForm 𝓘(ℝ, ℂ) ℂ ℝ 1 :=
  TauCeti.stdComplexSymplecticForm.radialPrimitive

/-- Unfolding formula for `complexLiouvilleForm`. -/
theorem complexLiouvilleForm_def :
    complexLiouvilleForm = TauCeti.stdComplexSymplecticForm.radialPrimitive :=
  (rfl)

/-- Pointwise evaluation `λ_ℂ|_z(u) = (z.re * u.im - z.im * u.re) / 2`. -/
@[simp, grind =]
theorem complexLiouvilleForm_apply (z : ℂ) (u : TangentSpace 𝓘(ℝ, ℂ) z) :
    complexLiouvilleForm.1 z ![u] =
      2⁻¹ * (z.re * (NormedSpace.fromTangentSpace z u).im -
        z.im * (NormedSpace.fromTangentSpace z u).re) := by
  rw [complexLiouvilleForm_def, TauCeti.SymplecticForm.radialPrimitive_apply]
  exact congrArg (2⁻¹ * ·) (TauCeti.stdComplexSymplecticForm_apply z
    (NormedSpace.fromTangentSpace z u))

/-- `(ℂ, ω_ℂ, λ_ℂ)` is an exact symplectic manifold: `ω_ℂ` is symplectic and `ω_ℂ = dλ_ℂ`. -/
theorem isExactSymplecticForm_complex :
    IsExactSymplecticForm complexSymplecticForm complexLiouvilleForm := by
  rw [isExactSymplecticForm_iff, complexSymplecticForm_def, complexLiouvilleForm_def]
  exact ⟨TauCeti.SymplecticForm.isSymplectic_constSmooth _,
    (TauCeti.SymplecticForm.mextDeriv_radialPrimitive TauCeti.stdComplexSymplecticForm).symm⟩

/-! ### Moment Hamiltonian `μ_κ` and Hamiltonian vector field on `ℂ` -/

/-- The plane moment Hamiltonian `μ_κ(z) = π ‖z‖² - κ` generating circle rotations on `ℂ`. -/
def planeMomentHamiltonian (κ : ℝ) (z : ℂ) : ℝ :=
  Real.pi * ‖z‖ ^ 2 - κ

/-- Unfolding formula for `planeMomentHamiltonian`. -/
theorem planeMomentHamiltonian_def (κ : ℝ) (z : ℂ) :
    planeMomentHamiltonian κ z = Real.pi * ‖z‖ ^ 2 - κ :=
  (rfl)

@[simp, grind =]
theorem planeMomentHamiltonian_apply (κ : ℝ) (z : ℂ) :
    planeMomentHamiltonian κ z = Real.pi * ‖z‖ ^ 2 - κ :=
  (rfl)

/-- Coordinate expansion `μ_κ(z) = π (z.re² + z.im²) - κ`. -/
theorem planeMomentHamiltonian_eq_re_im (κ : ℝ) (z : ℂ) :
    planeMomentHamiltonian κ z = Real.pi * (z.re ^ 2 + z.im ^ 2) - κ := by
  rw [planeMomentHamiltonian_def, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `planeMomentHamiltonian κ` is smooth (`C^∞`). -/
theorem contDiff_planeMomentHamiltonian (κ : ℝ) :
    ContDiff ℝ ∞ (planeMomentHamiltonian κ) := by
  have heq : planeMomentHamiltonian κ =
      fun z : ℂ ↦ Real.pi * (z.re ^ 2 + z.im ^ 2) - κ :=
    funext (planeMomentHamiltonian_eq_re_im κ)
  rw [heq]
  exact (contDiff_const.mul
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).sub contDiff_const

private theorem hasFDerivAt_planeMomentHamiltonian (κ : ℝ) (z : ℂ) :
    HasFDerivAt (planeMomentHamiltonian κ)
      ((2 * Real.pi * z.re) • Complex.reCLM + (2 * Real.pi * z.im) • Complex.imCLM) z := by
  have heq : planeMomentHamiltonian κ =
      fun w : ℂ ↦ Real.pi * (w.re ^ 2 + w.im ^ 2) - κ :=
    funext (planeMomentHamiltonian_eq_re_im κ)
  rw [heq]
  have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 • z.re ^ (2 - 1)) • Complex.reCLM) z :=
    Complex.reCLM.hasFDerivAt.pow 2
  have him : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 • z.im ^ (2 - 1)) • Complex.imCLM) z :=
    Complex.imCLM.hasFDerivAt.pow 2
  have htot := ((hre.add him).const_mul Real.pi).sub_const κ
  refine htot.congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    nsmul_eq_mul]
  ring

/-- **Hamiltonian vector field of `μ_κ` on `ℂ`**: under `dH = ω_ℂ(·, X_H)`,
`X_{μ_κ}(z) = 2π i z`. -/
@[simp]
theorem rabinowitzHamVectorField_planeMomentHamiltonian (κ : ℝ) (z : ℂ) :
    NormedSpace.fromTangentSpace z
      (rabinowitzHamVectorField complexSymplecticForm (planeMomentHamiltonian κ) z) =
      (2 * Real.pi : ℂ) * Complex.I * z := by
  have hnd := isExactSymplecticForm_complex.isNondegenerate
  let X : (w : ℂ) → TangentSpace 𝓘(ℝ, ℂ) w :=
    fun w ↦ (NormedSpace.fromTangentSpace w).symm ((2 * Real.pi : ℂ) * Complex.I * w)
  have hX : X = rabinowitzHamVectorField complexSymplecticForm (planeMomentHamiltonian κ) := by
    rw [← eq_rabinowitzHamVectorField_iff hnd]
    intro w u
    rw [complexSymplecticForm_eval₂]
    dsimp only [X]
    rw [ContinuousLinearEquiv.apply_symm_apply, mvfderiv_eq_fderiv,
      (hasFDerivAt_planeMomentHamiltonian κ w).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    let u' : ℂ := NormedSpace.fromTangentSpace w u
    change u'.re * ((2 * ↑Real.pi) * Complex.I * w).im -
        u'.im * ((2 * ↑Real.pi) * Complex.I * w).re =
      ((2 * Real.pi * w.re) • Complex.reCLM + (2 * Real.pi * w.im) • Complex.imCLM) u'
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [← hX]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

/-! ### Target circle rotations and standard winding loops on `ℂ` -/

/-- Target rotation `z ↦ e^{2π i r} z` on `ℂ` by `r ∈ AddCircle (1 : ℝ)`. -/
def circleRotate (r : AddCircle (1 : ℝ)) (z : ℂ) : ℂ :=
  (AddCircle.toCircle r : ℂ) * z

/-- Unfolding formula for `circleRotate`. -/
theorem circleRotate_def (r : AddCircle (1 : ℝ)) (z : ℂ) :
    circleRotate r z = (AddCircle.toCircle r : ℂ) * z :=
  (rfl)

@[simp, grind =]
theorem circleRotate_apply (r : AddCircle (1 : ℝ)) (z : ℂ) :
    circleRotate r z = (AddCircle.toCircle r : ℂ) * z :=
  (rfl)

/-- Real-angle evaluation `circleRotate [s] z = exp(2π i s) * z`. -/
theorem circleRotate_coe (s : ℝ) (z : ℂ) :
    circleRotate (s : AddCircle (1 : ℝ)) z =
      Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) * z := by
  rw [circleRotate_def, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem circleRotate_zero (z : ℂ) : circleRotate 0 z = z := by
  simp

theorem circleRotate_add (r₁ r₂ : AddCircle (1 : ℝ)) (z : ℂ) :
    circleRotate (r₁ + r₂) z = circleRotate r₁ (circleRotate r₂ z) := by
  rw [circleRotate_def, AddCircle.toCircle_add, Circle.coe_mul, mul_assoc]
  rfl

theorem norm_circleRotate (r : AddCircle (1 : ℝ)) (z : ℂ) :
    ‖circleRotate r z‖ = ‖z‖ := by
  rw [circleRotate_def, norm_mul, Circle.norm_coe, one_mul]

theorem planeMomentHamiltonian_circleRotate (κ : ℝ) (r : AddCircle (1 : ℝ)) (z : ℂ) :
    planeMomentHamiltonian κ (circleRotate r z) = planeMomentHamiltonian κ z := by
  simp

/-- Smoothness of `t ↦ circleRotate r (w t)` for a smooth loop `w`. -/
theorem contMDiff_circleRotate_comp (r : AddCircle (1 : ℝ))
    (w : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t ↦ circleRotate r (w t)) := by
  have hlin : ContDiff ℝ ∞ (fun z : ℂ ↦ circleRotate r z) :=
    (contDiff_const (c := (AddCircle.toCircle r : ℂ))).mul contDiff_id
  exact hlin.contMDiff.comp w.contMDiff

/-- Target rotation `z ↦ e^{2π i r} z` on `SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ`. -/
def targetRotateLoop (r : AddCircle (1 : ℝ)) (w : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ) :
    SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ :=
  ⟨fun t ↦ circleRotate r (w t), contMDiff_circleRotate_comp r w⟩

/-- Unfolding formula for `targetRotateLoop`. -/
theorem targetRotateLoop_def (r : AddCircle (1 : ℝ)) (w : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ) :
    targetRotateLoop r w = ⟨fun t ↦ circleRotate r (w t), contMDiff_circleRotate_comp r w⟩ :=
  (rfl)

@[simp, grind =]
theorem targetRotateLoop_apply (r : AddCircle (1 : ℝ)) (w : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ)
    (t : AddCircle (1 : ℝ)) :
    targetRotateLoop r w t = circleRotate r (w t) :=
  (rfl)

@[simp]
theorem targetRotateLoop_zero (w : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ) :
    targetRotateLoop 0 w = w := by
  ext t
  simp

theorem targetRotateLoop_add (r₁ r₂ : AddCircle (1 : ℝ)) (w : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ) :
    targetRotateLoop (r₁ + r₂) w = targetRotateLoop r₁ (targetRotateLoop r₂ w) := by
  ext t
  rw [targetRotateLoop_apply, targetRotateLoop_apply, targetRotateLoop_apply, circleRotate_add]

/-- Pointwise invariance of `complexLiouvilleForm` under multiplication by a unit complex number. -/
private theorem complexLiouvilleForm_unit_mul (c z u : ℂ) (hc : ‖c‖ = 1) :
    complexLiouvilleForm.1 (c * z) ![((NormedSpace.fromTangentSpace (c * z)).symm (c * u))] =
      complexLiouvilleForm.1 z ![(NormedSpace.fromTangentSpace z).symm u] := by
  rw [complexLiouvilleForm_apply, complexLiouvilleForm_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hsq : c.re ^ 2 + c.im ^ 2 = 1 := by
    have h1 : Complex.normSq c = 1 := by rw [← Complex.sq_norm, hc, one_pow]
    rw [Complex.normSq_apply] at h1
    linarith [sq (c.re), sq (c.im), h1]
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination 2⁻¹ * (z.re * u.im - z.im * u.re) * hsq

/-- **Invariance of the plane Rabinowitz action under target circle rotations**:
`𝒜^{μ_κ}(e^{2π i r} w, σ) = 𝒜^{μ_κ}(w, σ)`. -/
@[simp]
theorem rabinowitzAction_targetRotateLoop (κ : ℝ) (r : AddCircle (1 : ℝ))
    (w : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ) (σ : ℝ) :
    rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ)
        (targetRotateLoop r w, σ) =
      rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ) (w, σ) := by
  rw [rabinowitzAction_eq_intervalIntegral, rabinowitzAction_eq_intervalIntegral]
  let c : ℂ := (AddCircle.toCircle r : ℂ)
  have hc : ‖c‖ = 1 := Circle.norm_coe _
  have hγ_sm : ContDiff ℝ ∞ (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) := by
    have hl := contMDiff_loopLift w
    rw [loopLift_def] at hl
    exact contMDiff_iff_contDiff.mp hl
  have harea :
      (∫ t in (0 : ℝ)..1,
        complexLiouvilleForm.1 (targetRotateLoop r w (t : AddCircle (1 : ℝ)))
          fun _ ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
            (fun s : ℝ ↦ targetRotateLoop r w (s : AddCircle (1 : ℝ))) t) =
      ∫ t in (0 : ℝ)..1,
        complexLiouvilleForm.1 (w (t : AddCircle (1 : ℝ)))
          fun _ ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
            (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd_w : HasDerivAt (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ)))
        (deriv (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) t) t :=
      ((hγ_sm.differentiable (by simp)) t).hasDerivAt
    have hd_rot : HasDerivAt (fun s : ℝ ↦ c * w (s : AddCircle (1 : ℝ)))
        (c * deriv (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) t) t :=
      hd_w.const_mul c
    have hfun : (fun s : ℝ ↦ targetRotateLoop r w (s : AddCircle (1 : ℝ))) =
        fun s : ℝ ↦ c * w (s : AddCircle (1 : ℝ)) := rfl
    have hpt_eq : targetRotateLoop r w (t : AddCircle (1 : ℝ)) =
        c * w (t : AddCircle (1 : ℝ)) := rfl
    have hcv_rot : TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
        (fun s : ℝ ↦ targetRotateLoop r w (s : AddCircle (1 : ℝ))) t =
        (NormedSpace.fromTangentSpace
          (targetRotateLoop r w (t : AddCircle (1 : ℝ)))).symm
          (c * deriv (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) t) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_apply,
        TauCeti.Manifold.curveVelocity_eq_deriv, hfun, hd_rot.deriv]
    have hcv_w : TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
        (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) t =
        (NormedSpace.fromTangentSpace (w (t : AddCircle (1 : ℝ)))).symm
          (deriv (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) t) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_apply,
        TauCeti.Manifold.curveVelocity_eq_deriv]
    have hvec1 : (fun _ : Fin 1 ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
        (fun s : ℝ ↦ targetRotateLoop r w (s : AddCircle (1 : ℝ))) t) =
        ![((NormedSpace.fromTangentSpace
          (targetRotateLoop r w (t : AddCircle (1 : ℝ)))).symm
          (c * deriv (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) t))] :=
      funext fun i ↦ by fin_cases i; exact hcv_rot
    have hvec2 : (fun _ : Fin 1 ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
        (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) t) =
        ![((NormedSpace.fromTangentSpace (w (t : AddCircle (1 : ℝ)))).symm
          (deriv (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) t))] :=
      funext fun i ↦ by fin_cases i; exact hcv_w
    rw [hvec1, hvec2]
    exact complexLiouvilleForm_unit_mul c _ _ hc
  have hH :
      (∫ t in (0 : ℝ)..1,
        planeMomentHamiltonian κ (targetRotateLoop r w (t : AddCircle (1 : ℝ)))) =
      ∫ t in (0 : ℝ)..1, planeMomentHamiltonian κ (w (t : AddCircle (1 : ℝ))) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp
  rw [harea, hH]

private theorem periodic_windingCurve (κ : ℝ) (ℓ : ℤ) :
    Function.Periodic
      (fun t : ℝ ↦ (Real.sqrt (κ / Real.pi) : ℂ) *
        Complex.exp ((2 * Real.pi * (ℓ : ℝ) * t : ℝ) * Complex.I)) 1 := by
  intro t
  dsimp only
  congr 1
  have hexp : (((2 * Real.pi * (ℓ : ℝ) * (t + 1) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * (ℓ : ℝ) * t : ℝ) : ℂ) * Complex.I +
        (ℓ : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem contMDiff_windingCurve (κ : ℝ) (ℓ : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t : ℝ ↦ (Real.sqrt (κ / Real.pi) : ℂ) *
        Complex.exp ((2 * Real.pi * (ℓ : ℝ) * t : ℝ) * Complex.I)) := by
  refine contMDiff_iff_contDiff.mpr (contDiff_const.mul ?_)
  have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ ((2 * Real.pi * (ℓ : ℝ) * t : ℝ) : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  exact Complex.contDiff_exp.comp hlin

/-- The standard winding loop `w^ℓ(t) = √(κ / π) e^{2π i ℓ t}` in `SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ`. -/
def planeWindingLoop (κ : ℝ) (ℓ : ℤ) : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ :=
  mkSmoothLoop
    (fun t : ℝ ↦ (Real.sqrt (κ / Real.pi) : ℂ) *
      Complex.exp ((2 * Real.pi * (ℓ : ℝ) * t : ℝ) * Complex.I))
    (periodic_windingCurve κ ℓ) (contMDiff_windingCurve κ ℓ)

/-- Unfolding formula for `planeWindingLoop` on real lifts. -/
@[simp, grind =]
theorem planeWindingLoop_coe (κ : ℝ) (ℓ : ℤ) (t : ℝ) :
    planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ)) =
      (Real.sqrt (κ / Real.pi) : ℂ) *
        Complex.exp ((2 * Real.pi * (ℓ : ℝ) * t : ℝ) * Complex.I) :=
  mkSmoothLoop_coe _ _ _ t

/-- Evaluation of `planeWindingLoop` at `0 : AddCircle (1 : ℝ)` gives `√(κ / π)`. -/
@[simp]
theorem planeWindingLoop_zero_pt (κ : ℝ) (ℓ : ℤ) :
    planeWindingLoop κ ℓ 0 = (Real.sqrt (κ / Real.pi) : ℂ) := by
  change planeWindingLoop κ ℓ ((0 : ℝ) : AddCircle (1 : ℝ)) = _
  rw [planeWindingLoop_coe]
  simp

/-- **Domain-to-target equivariance on winding loops**:
`s • (e^{2π i r} w^ℓ) = e^{2π i (r + ℓ • s)} w^ℓ`. -/
theorem reparamLoop_targetRotateLoop_planeWindingLoop (κ : ℝ) (ℓ : ℤ)
    (r s : AddCircle (1 : ℝ)) :
    reparamLoop s (targetRotateLoop r (planeWindingLoop κ ℓ)) =
      targetRotateLoop (r + ℓ • s) (planeWindingLoop κ ℓ) := by
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective r
  obtain ⟨s₀, rfl⟩ := QuotientAddGroup.mk_surjective s
  apply SmoothLoopSpace.ext_real
  intro t
  have hts : (t : AddCircle (1 : ℝ)) + (s₀ : AddCircle (1 : ℝ)) =
      ((t + s₀ : ℝ) : AddCircle (1 : ℝ)) := (AddCircle.coe_add (1 : ℝ) t s₀).symm
  have hrls : (r₀ : AddCircle (1 : ℝ)) + ℓ • (s₀ : AddCircle (1 : ℝ)) =
      ((r₀ + (ℓ : ℝ) * s₀ : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← AddCircle.coe_add]
  rw [reparamLoop_apply, targetRotateLoop_apply, targetRotateLoop_apply, hts, hrls,
    planeWindingLoop_coe, planeWindingLoop_coe, circleRotate_coe, circleRotate_coe]
  have hexp : Complex.exp (((2 * Real.pi * r₀ : ℝ) : ℂ) * Complex.I) *
      (↑(Real.sqrt (κ / Real.pi)) *
        Complex.exp (((2 * Real.pi * (ℓ : ℝ) * (t + s₀) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((2 * Real.pi * (r₀ + (ℓ : ℝ) * s₀) : ℝ) : ℂ) * Complex.I) *
        (↑(Real.sqrt (κ / Real.pi)) *
          Complex.exp (((2 * Real.pi * (ℓ : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_left_comm (Complex.exp _) (↑(Real.sqrt (κ / Real.pi))) _,
      mul_left_comm (Complex.exp _) (↑(Real.sqrt (κ / Real.pi))) _,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  exact hexp

/-- Specialization of domain-to-target equivariance at `r = 0`:
`s • w^ℓ = e^{2π i (ℓ • s)} w^ℓ`. -/
theorem reparamLoop_planeWindingLoop (κ : ℝ) (ℓ : ℤ) (s : AddCircle (1 : ℝ)) :
    reparamLoop s (planeWindingLoop κ ℓ) =
      targetRotateLoop (ℓ • s) (planeWindingLoop κ ℓ) := by
  have h := reparamLoop_targetRotateLoop_planeWindingLoop κ ℓ 0 s
  rwa [targetRotateLoop_zero, zero_add] at h

/-! ### Complete classification of critical points of `𝒜^{μ_κ}` and critical action values -/

private theorem hasDerivAt_planeWindingLoop (κ : ℝ) (ℓ : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ planeWindingLoop κ ℓ (s : AddCircle (1 : ℝ)))
      ((2 * Real.pi * (ℓ : ℝ) : ℂ) * Complex.I *
        planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ))) t := by
  have hfun : (fun s : ℝ ↦ planeWindingLoop κ ℓ (s : AddCircle (1 : ℝ))) =
      fun s : ℝ ↦ (Real.sqrt (κ / Real.pi) : ℂ) *
        Complex.exp ((2 * Real.pi * (ℓ : ℝ) * s : ℝ) * Complex.I) :=
    funext (planeWindingLoop_coe κ ℓ)
  rw [hfun, planeWindingLoop_coe]
  have hlin : HasDerivAt (fun s : ℝ ↦ ((2 * Real.pi * (ℓ : ℝ) * s : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * (ℓ : ℝ) : ℝ) : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (ℓ : ℝ) * s) (2 * Real.pi * (ℓ : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (ℓ : ℝ))
    exact (h1.ofReal_comp).mul_const Complex.I
  have hexp := (Complex.hasDerivAt_exp _).comp t hlin
  refine (hexp.const_mul (Real.sqrt (κ / Real.pi) : ℂ)).congr_deriv ?_
  push_cast
  ring

/-- For `κ ≥ 0`, every rotated winding pair `(e^{2π i r} w^ℓ, ℓ)` is a critical point of
`𝒜^{μ_κ}`. -/
theorem isRabinowitzCriticalPoint_planeWindingLoop {κ : ℝ} (hκ : 0 ≤ κ)
    (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ)
      (targetRotateLoop r (planeWindingLoop κ ℓ), (ℓ : ℝ)) := by
  rw [isRabinowitzCriticalPoint_iff_real]
  let c : ℂ := (AddCircle.toCircle r : ℂ)
  constructor
  · intro t
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
    rw [NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.curveVelocity_eq_deriv,
      map_smul, rabinowitzHamVectorField_planeMomentHamiltonian]
    have hd : HasDerivAt
        (fun s : ℝ ↦ targetRotateLoop r (planeWindingLoop κ ℓ) (s : AddCircle (1 : ℝ)))
        (c * ((2 * Real.pi * (ℓ : ℝ) : ℂ) * Complex.I *
          planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ)))) t :=
      (hasDerivAt_planeWindingLoop κ ℓ t).const_mul c
    rw [hd.deriv, targetRotateLoop_apply, circleRotate_apply, Complex.real_smul]
    push_cast
    ring
  · intro t
    rw [targetRotateLoop_apply, planeMomentHamiltonian_circleRotate,
      planeMomentHamiltonian_apply, planeWindingLoop_coe, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (div_nonneg hκ Real.pi_pos.le)]
    field_simp [Real.pi_ne_zero]
    ring

/-- **Action value on standard winding loops**: for `κ ≥ 0`,
`𝒜^{μ_κ}(w^ℓ, ℓ) = κ * ℓ`. -/
@[simp]
theorem rabinowitzAction_planeWindingLoop {κ : ℝ} (hκ : 0 ≤ κ) (ℓ : ℤ) :
    rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ)
        (planeWindingLoop κ ℓ, (ℓ : ℝ)) = κ * (ℓ : ℝ) := by
  rw [rabinowitzAction_eq_intervalIntegral]
  have hcrit := isRabinowitzCriticalPoint_planeWindingLoop hκ ℓ 0
  rw [targetRotateLoop_zero, isRabinowitzCriticalPoint_iff] at hcrit
  rcases hcrit with ⟨_, hcritH⟩
  have hH_zero : (∫ t in (0 : ℝ)..1,
      planeMomentHamiltonian κ (planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ)))) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦
      hcritH (t : AddCircle (1 : ℝ))).trans intervalIntegral.integral_zero
  have hintegrand (t : ℝ) :
      complexLiouvilleForm.1 (planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ)))
        (fun _ ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
          (fun s : ℝ ↦ planeWindingLoop κ ℓ (s : AddCircle (1 : ℝ))) t) = κ * (ℓ : ℝ) := by
    have hcv : TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
        (fun s : ℝ ↦ planeWindingLoop κ ℓ (s : AddCircle (1 : ℝ))) t =
        (NormedSpace.fromTangentSpace (planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ)))).symm
          ((2 * Real.pi * (ℓ : ℝ) : ℂ) * Complex.I *
            planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ))) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_apply,
        TauCeti.Manifold.curveVelocity_eq_deriv, (hasDerivAt_planeWindingLoop κ ℓ t).deriv]
    have hvec : (fun _ : Fin 1 ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
        (fun s : ℝ ↦ planeWindingLoop κ ℓ (s : AddCircle (1 : ℝ))) t) =
        ![((NormedSpace.fromTangentSpace (planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ)))).symm
          ((2 * Real.pi * (ℓ : ℝ) : ℂ) * Complex.I *
            planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ))))] :=
      funext fun i ↦ by fin_cases i; exact hcv
    rw [hvec, complexLiouvilleForm_apply, ContinuousLinearEquiv.apply_symm_apply]
    let z := planeWindingLoop κ ℓ (t : AddCircle (1 : ℝ))
    have hz_sq : z.re ^ 2 + z.im ^ 2 = κ / Real.pi := by
      have h0 : planeMomentHamiltonian κ z = 0 := hcritH (t : AddCircle (1 : ℝ))
      rw [planeMomentHamiltonian_eq_re_im] at h0
      have hpi := Real.pi_ne_zero
      field_simp [hpi]
      linarith
    have hre_vel : ((2 * (Real.pi : ℂ) * ((ℓ : ℝ) : ℂ)) * Complex.I * z).re =
        -(2 * Real.pi * (ℓ : ℝ) * z.im) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have him_vel : ((2 * (Real.pi : ℂ) * ((ℓ : ℝ) : ℂ)) * Complex.I * z).im =
        2 * Real.pi * (ℓ : ℝ) * z.re := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    change 2⁻¹ * (z.re * ((2 * (Real.pi : ℂ) * ((ℓ : ℝ) : ℂ)) * Complex.I * z).im -
        z.im * ((2 * (Real.pi : ℂ) * ((ℓ : ℝ) : ℂ)) * Complex.I * z).re) = κ * (ℓ : ℝ)
    rw [hre_vel, him_vel]
    have halg : 2⁻¹ * (z.re * (2 * Real.pi * (ℓ : ℝ) * z.re) -
        z.im * -(2 * Real.pi * (ℓ : ℝ) * z.im)) =
        Real.pi * (ℓ : ℝ) * (z.re ^ 2 + z.im ^ 2) := by ring
    rw [halg, hz_sq]
    field_simp [Real.pi_ne_zero]
  rw [hH_zero, mul_zero, sub_zero, intervalIntegral.integral_congr fun t _ ↦ hintegrand t]
  simp

/-- **Action value on critical winding loops**: for `κ ≥ 0`,
`𝒜^{μ_κ}(e^{2π i r} w^ℓ, ℓ) = κ * ℓ`. -/
theorem rabinowitzAction_targetRotateLoop_planeWindingLoop {κ : ℝ} (hκ : 0 ≤ κ)
    (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ)
        (targetRotateLoop r (planeWindingLoop κ ℓ), (ℓ : ℝ)) = κ * (ℓ : ℝ) := by
  rw [rabinowitzAction_targetRotateLoop, rabinowitzAction_planeWindingLoop hκ]

/-- Uniqueness & classification of critical points of `𝒜^{μ_κ}` on `ℂ` when `κ > 0`: every
critical point `(w, σ)` has `σ = ℓ` for a unique integer `ℓ : ℤ` and `w = e^{2π i r} w^ℓ` for a
unique angle `r ∈ AddCircle (1 : ℝ)`. -/
theorem isRabinowitzCriticalPoint_plane_iff {κ : ℝ} (hκ : 0 < κ)
    (w : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ) (σ : ℝ) :
    IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ) (w, σ) ↔
      ∃ (ℓ : ℤ) (r : AddCircle (1 : ℝ)),
        σ = (ℓ : ℝ) ∧ w = targetRotateLoop r (planeWindingLoop κ ℓ) := by
  constructor
  · intro hcrit
    rw [isRabinowitzCriticalPoint_iff] at hcrit
    rcases hcrit with ⟨hcritVel, hcritH⟩
    let R : ℝ := Real.sqrt (κ / Real.pi)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hκ Real.pi_pos)
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    -- Solve the linear ODE `w'(t) = 2π i σ w(t)` by differentiating `e^{-2π i σ t} w(t)`.
    let q : ℝ → ℂ := fun t ↦
      Complex.exp (-(((2 * Real.pi * σ * t : ℝ) : ℂ) * Complex.I)) * w (t : AddCircle (1 : ℝ))
    have hq_deriv : ∀ t : ℝ, HasDerivAt q 0 t := by
      intro t
      have hw_sm : ContDiff ℝ ∞ (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ))) := by
        have hl := contMDiff_loopLift w
        rw [loopLift_def] at hl
        exact contMDiff_iff_contDiff.mp hl
      have hw_d : HasDerivAt (fun s : ℝ ↦ w (s : AddCircle (1 : ℝ)))
          ((2 * Real.pi : ℂ) * Complex.I * w (t : AddCircle (1 : ℝ)) * (σ : ℂ)) t := by
        have hd0 := ((hw_sm.differentiable (by simp)) t).hasDerivAt
        have hvel := congrArg (NormedSpace.fromTangentSpace (w (t : AddCircle (1 : ℝ))))
          (hcritVel t)
        rw [NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.curveVelocity_eq_deriv,
          map_smul, rabinowitzHamVectorField_planeMomentHamiltonian, Complex.real_smul] at hvel
        refine hd0.congr_deriv ?_
        rw [hvel]
        ring
      have hlin : HasDerivAt (fun s : ℝ ↦ -(((2 * Real.pi * σ * s : ℝ) : ℂ) * Complex.I))
          (-(((2 * Real.pi * σ : ℝ) : ℂ) * Complex.I)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * σ * s) (2 * Real.pi * σ) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * σ)
        exact ((h1.ofReal_comp).mul_const Complex.I).neg
      have hexp_d := (Complex.hasDerivAt_exp _).comp t hlin
      refine (hexp_d.mul hw_d).congr_deriv ?_
      dsimp only [Function.comp_apply]
      push_cast
      ring
    have hq_const : ∀ t : ℝ, q t = w 0 := by
      intro t
      have h0 : q 0 = w 0 := by
        dsimp only [q]
        simp
      rw [← h0]
      exact is_const_of_deriv_eq_zero (fun s ↦ (hq_deriv s).differentiableAt)
        (fun s ↦ (hq_deriv s).deriv) t 0
    have hw_eq (t : ℝ) : w (t : AddCircle (1 : ℝ)) =
        w 0 * Complex.exp (((2 * Real.pi * σ * t : ℝ) : ℂ) * Complex.I) := by
      have hqt := hq_const t
      dsimp only [q] at hqt
      calc w (t : AddCircle (1 : ℝ))
          = Complex.exp (((2 * Real.pi * σ * t : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (-(((2 * Real.pi * σ * t : ℝ) : ℂ) * Complex.I)) *
                w (t : AddCircle (1 : ℝ))) := by
            rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        _ = w 0 * Complex.exp (((2 * Real.pi * σ * t : ℝ) : ℂ) * Complex.I) := by
            rw [hqt, mul_comm]
    -- Energy constraint `μ_κ(w 0) = 0` gives `‖w 0‖ = R > 0`.
    have hw0_norm : ‖w 0‖ = R := by
      have h0 := hcritH 0
      rw [planeMomentHamiltonian_apply] at h0
      have hsq : ‖w 0‖ ^ 2 = κ / Real.pi := by
        have hpi := Real.pi_ne_zero
        field_simp [hpi]
        linarith
      rw [← Real.sqrt_sq (norm_nonneg (w 0)), hsq]
    have hw0_ne : w 0 ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hw0_norm
      exact hR_pos.ne hw0_norm
    -- Periodicity `w [1] = w [0]` gives `exp(2π i σ) = 1`, hence `σ ∈ ℤ`.
    have hexp_one : Complex.exp (((2 * Real.pi * σ : ℝ) : ℂ) * Complex.I) = 1 := by
      have hper : w ((1 : ℝ) : AddCircle (1 : ℝ)) = w ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        have hl := loopLift_one_eq_zero w
        rwa [loopLift_apply, loopLift_apply] at hl
      rw [hw_eq 1, hw_eq 0] at hper
      simp only [mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hper
      exact mul_left_cancel₀ hw0_ne (hper.trans (mul_one (w 0)).symm)
    obtain ⟨ℓ, hℓ_eq⟩ := Complex.exp_eq_one_iff.mp hexp_one
    have hσ_eq : σ = (ℓ : ℝ) := by
      have hdiv : ((2 * Real.pi * σ : ℝ) : ℂ) = (ℓ : ℂ) * (2 * Real.pi : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        linear_combination hℓ_eq
      have hreal : 2 * Real.pi * σ = (ℓ : ℝ) * (2 * Real.pi) := by
        exact_mod_cast hdiv
      nlinarith [Real.pi_pos]
    -- Unit complex number `u := w 0 / R ∈ Circle` corresponds to `r ∈ AddCircle (1 : ℝ)`.
    let u : Circle := ⟨w 0 / (R : ℂ), by
      change w 0 / (R : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, hw0_norm, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']⟩
    let r : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm u
    have htoCircle_r : (AddCircle.toCircle r : ℂ) = w 0 / (R : ℂ) := by
      have hr : AddCircle.homeomorphCircle one_ne_zero r = u :=
        (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply u
      rw [AddCircle.homeomorphCircle_apply] at hr
      exact congrArg Subtype.val hr
    have hw0_rot : (AddCircle.toCircle r : ℂ) * (R : ℂ) = w 0 := by
      rw [htoCircle_r, div_mul_cancel₀ _ hR_ne]
    refine ⟨ℓ, r, hσ_eq, ?_⟩
    apply SmoothLoopSpace.ext_real
    intro t
    rw [hw_eq t, hσ_eq, targetRotateLoop_apply, circleRotate_apply, planeWindingLoop_coe,
      ← mul_assoc, hw0_rot]
  · rintro ⟨ℓ, r, rfl, rfl⟩
    exact isRabinowitzCriticalPoint_planeWindingLoop hκ.le ℓ r

/-- Forward map `(ℓ, r) ↦ (e^{2π i r} w^ℓ, ℓ)` from `ℤ × AddCircle (1 : ℝ)` to the critical locus
`crit 𝒜^{μ_κ}` for `κ > 0`. -/
def planeCriticalOfPair {κ : ℝ} (hκ : 0 < κ) (p : ℤ × AddCircle (1 : ℝ)) :
    {q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ //
      IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ) q} :=
  ⟨(targetRotateLoop p.2 (planeWindingLoop κ p.1), (p.1 : ℝ)),
    isRabinowitzCriticalPoint_planeWindingLoop hκ.le p.1 p.2⟩

/-- **Natural bijection `ℤ × S¹ ≃ crit 𝒜^{μ_κ}`** for `κ > 0`. -/
def planeCriticalEquiv {κ : ℝ} (hκ : 0 < κ) :
    ℤ × AddCircle (1 : ℝ) ≃
      {q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ //
        IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ) q} :=
  Equiv.ofBijective (planeCriticalOfPair hκ)
    ⟨by
      rintro ⟨ℓ₁, r₁⟩ ⟨ℓ₂, r₂⟩ heq
      have hval := congrArg Subtype.val heq
      have hℓ : (ℓ₁ : ℝ) = (ℓ₂ : ℝ) := congrArg Prod.snd hval
      have hℓ_eq : ℓ₁ = ℓ₂ := Int.cast_injective hℓ
      subst hℓ_eq
      have hw : targetRotateLoop r₁ (planeWindingLoop κ ℓ₁) 0 =
          targetRotateLoop r₂ (planeWindingLoop κ ℓ₁) 0 :=
        congrArg (fun p : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ ↦ p.1 0) hval
      simp only [targetRotateLoop_apply, circleRotate_apply, planeWindingLoop_zero_pt] at hw
      have hR_pos : 0 < Real.sqrt (κ / Real.pi) :=
        Real.sqrt_pos.mpr (div_pos hκ Real.pi_pos)
      have hR_ne : (Real.sqrt (κ / Real.pi) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hcirc : AddCircle.toCircle r₁ = AddCircle.toCircle r₂ :=
        Subtype.ext (mul_right_cancel₀ hR_ne hw)
      have hr_eq : r₁ = r₂ :=
        (AddCircle.homeomorphCircle one_ne_zero).injective (by
          rwa [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply])
      exact Prod.ext rfl hr_eq,
    by
      rintro ⟨⟨w, σ⟩, hcrit⟩
      obtain ⟨ℓ, r, rfl, rfl⟩ := (isRabinowitzCriticalPoint_plane_iff hκ w σ).mp hcrit
      exact ⟨(ℓ, r), rfl⟩⟩

@[simp, grind =]
theorem planeCriticalEquiv_apply_fst {κ : ℝ} (hκ : 0 < κ) (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    ((planeCriticalEquiv hκ (ℓ, r)).1).1 = targetRotateLoop r (planeWindingLoop κ ℓ) :=
  (rfl)

@[simp, grind =]
theorem planeCriticalEquiv_apply_snd {κ : ℝ} (hκ : 0 < κ) (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    ((planeCriticalEquiv hκ (ℓ, r)).1).2 = (ℓ : ℝ) :=
  (rfl)

/-- **Critical action formula on `crit 𝒜^{μ_κ}`**: under `planeCriticalEquiv`,
`𝒜^{μ_κ}(e^{2π i r} w^ℓ, ℓ) = κ * ℓ`. -/
@[simp]
theorem rabinowitzAction_planeCritical {κ : ℝ} (hκ : 0 < κ) (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ)
      (planeCriticalEquiv hκ (ℓ, r)).1 = κ * (ℓ : ℝ) :=
  rabinowitzAction_targetRotateLoop_planeWindingLoop hκ.le ℓ r

/-! ### The Tate space and the Tate Rabinowitz action functional -/

section TateSpace

/-- Extended target circle rotation `(r, w, η) ↦ (e^{2π i r} w, η)` on
`SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ` (trivial on `ℝ`). -/
def targetRotatePair (r : AddCircle (1 : ℝ)) (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ :=
  (targetRotateLoop r q.1, q.2)

/-- Unfolding formula for `targetRotatePair`. -/
theorem targetRotatePair_def (r : AddCircle (1 : ℝ)) (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    targetRotatePair r q = (targetRotateLoop r q.1, q.2) :=
  (rfl)

@[grind =]
theorem targetRotatePair_mk (r : AddCircle (1 : ℝ)) (w : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ) (η : ℝ) :
    targetRotatePair r (w, η) = (targetRotateLoop r w, η) :=
  (rfl)

@[simp]
theorem targetRotatePair_zero (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    targetRotatePair 0 q = q := by
  rcases q with ⟨w, η⟩
  simp [targetRotatePair_mk]

theorem targetRotatePair_add (r₁ r₂ : AddCircle (1 : ℝ)) (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    targetRotatePair (r₁ + r₂) q = targetRotatePair r₁ (targetRotatePair r₂ q) := by
  rcases q with ⟨w, η⟩
  simp [targetRotatePair_mk, targetRotateLoop_add]

/-- Invariance of `𝒜^{μ_κ}` under `targetRotatePair`. -/
@[simp]
theorem rabinowitzAction_targetRotatePair (κ : ℝ) (r : AddCircle (1 : ℝ))
    (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ) (targetRotatePair r q) =
      rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ) q := by
  rcases q with ⟨w, η⟩
  exact rabinowitzAction_targetRotateLoop κ r w η

variable {Eₘ Hₘ : Type*} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ]
  [TopologicalSpace Hₘ] (I : ModelWithCorners ℝ Eₘ Hₘ)
  (M : Type*) [TopologicalSpace M] [ChartedSpace Hₘ M]

/-- Diagonal `S¹`-orbit equivalence relation on
`(SmoothLoopSpace I M × ℝ) × (SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ)`:
`(p₁, q₁) ~ (p₂, q₂)` iff `∃ r ∈ AddCircle (1 : ℝ)` with
`(p₂, q₂) = (reparamPair r p₁, targetRotatePair r q₁)` (domain reparametrization on `𝓛_M × ℝ`,
target rotation on `𝓛_ℂ × ℝ`). -/
def tateSetoid : Setoid ((SmoothLoopSpace I M × ℝ) × (SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ)) where
  r x y := ∃ r : AddCircle (1 : ℝ), y = (reparamPair r x.1, targetRotatePair r x.2)
  iseqv :=
    { refl := fun x ↦ ⟨0, by simp⟩
      symm := by
        rintro x y ⟨r, rfl⟩
        refine ⟨-r, ?_⟩
        simp [← reparamPair_add, ← targetRotatePair_add]
      trans := by
        rintro x y z ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
        refine ⟨r₂ + r₁, ?_⟩
        simp [reparamPair_add, targetRotatePair_add] }

/-- The **Tate space** `𝒯 = (𝓛_M × ℝ) ×_{S¹} (𝓛_ℂ × ℝ)`, quotient of
`(SmoothLoopSpace I M × ℝ) × (SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ)` by the diagonal `S¹`-action
`(ρ, v, τ, w, η) ↦ (ρ_* v, τ, e^{2π i ρ} w, η)`. -/
abbrev TateSpace : Type _ :=
  Quotient (tateSetoid I M)

variable {I M}

/-- Quotient projection `[p, q] ∈ TateSpace I M` from `(p, q) ∈ (𝓛_M × ℝ) × (𝓛_ℂ × ℝ)`. -/
def mkTateSpace (p : SmoothLoopSpace I M × ℝ) (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    TateSpace I M :=
  Quotient.mk (tateSetoid I M) (p, q)

/-- Unfolding formula for `mkTateSpace`. -/
theorem mkTateSpace_def (p : SmoothLoopSpace I M × ℝ) (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    mkTateSpace p q = Quotient.mk (tateSetoid I M) (p, q) :=
  (rfl)

/-- Diagonal `S¹`-orbit invariance in `TateSpace`:
`[r • p, targetRotatePair r q] = [p, q]`. -/
@[simp]
theorem mkTateSpace_reparam_targetRotate (r : AddCircle (1 : ℝ))
    (p : SmoothLoopSpace I M × ℝ) (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    mkTateSpace (reparamPair r p) (targetRotatePair r q) = mkTateSpace p q := by
  rw [mkTateSpace_def, mkTateSpace_def]
  exact (Quotient.sound (s := tateSetoid I M) (a := (p, q))
    (b := (reparamPair r p, targetRotatePair r q)) ⟨r, rfl⟩).symm

/-- Exact quotient equality criterion in `TateSpace`. -/
theorem mkTateSpace_eq_iff {p₁ p₂ : SmoothLoopSpace I M × ℝ}
    {q₁ q₂ : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ} :
    mkTateSpace p₁ q₁ = mkTateSpace p₂ q₂ ↔
      ∃ r : AddCircle (1 : ℝ), p₂ = reparamPair r p₁ ∧ q₂ = targetRotatePair r q₁ := by
  rw [mkTateSpace_def, mkTateSpace_def, Quotient.eq]
  change (∃ r : AddCircle (1 : ℝ), (p₂, q₂) = (reparamPair r p₁, targetRotatePair r q₁)) ↔ _
  simp [Prod.ext_iff]

variable [IsManifold I ∞ M]

/-- Upstairs sum action `(p, q) ↦ 𝒜^H(p) + 𝒜^{μ_κ}(q)` before passing to the `S¹`-quotient. -/
def tateRabinowitzActionUpstairs (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ) (κ : ℝ)
    (x : (SmoothLoopSpace I M × ℝ) × (SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ)) : ℝ :=
  rabinowitzAction α H x.1 +
    rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ) x.2

/-- Unfolding formula for `tateRabinowitzActionUpstairs`. -/
theorem tateRabinowitzActionUpstairs_def (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ) (κ : ℝ)
    (p : SmoothLoopSpace I M × ℝ) (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    tateRabinowitzActionUpstairs α H κ (p, q) =
      rabinowitzAction α H p +
        rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ) q :=
  (rfl)

/-- The **Tate Rabinowitz action functional**
`𝔄^H_κ([v, τ, w, σ]) = 𝒜^H(v, τ) + 𝒜^{μ_κ}(w, σ)` well-defined on `TateSpace I M` by domain
`S¹`-invariance of `𝒜^H` and target `S¹`-invariance of `𝒜^{μ_κ}`. -/
def tateRabinowitzAction (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ) (κ : ℝ) :
    TateSpace I M → ℝ :=
  Quotient.lift (s := tateSetoid I M) (tateRabinowitzActionUpstairs α H κ) (by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨r, h⟩
    injection h with hp hq
    subst hp; subst hq
    simp [tateRabinowitzActionUpstairs_def])

/-- Unfolding formula for `tateRabinowitzAction`. -/
theorem tateRabinowitzAction_def (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ) (κ : ℝ)
    (z : TateSpace I M) :
    tateRabinowitzAction α H κ z =
      Quotient.lift (s := tateSetoid I M) (tateRabinowitzActionUpstairs α H κ)
        (by
          rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨r, h⟩
          injection h with hp hq
          subst hp; subst hq
          simp [tateRabinowitzActionUpstairs_def]) z :=
  (rfl)

/-- Evaluation of `tateRabinowitzAction` on a quotient class `[p, q]`. -/
@[simp, grind =]
theorem tateRabinowitzAction_mk (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ) (κ : ℝ)
    (p : SmoothLoopSpace I M × ℝ) (q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    tateRabinowitzAction α H κ (mkTateSpace p q) =
      rabinowitzAction α H p +
        rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ) q :=
  (rfl)

/-- Evaluation of `tateRabinowitzAction` when the second factor is a plane critical winding loop
`(e^{2π i r} w^ℓ, ℓ)` (`κ ≥ 0`):
`𝔄^H_κ([v, τ, e^{2π i r} w^ℓ, ℓ]) = 𝒜^H(v, τ) + κ * ℓ`. -/
theorem tateRabinowitzAction_mk_planeWindingLoop (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (p : SmoothLoopSpace I M × ℝ) (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    tateRabinowitzAction α H κ
        (mkTateSpace p (targetRotateLoop r (planeWindingLoop κ ℓ), (ℓ : ℝ))) =
      rabinowitzAction α H p + κ * (ℓ : ℝ) := by
  rw [tateRabinowitzAction_mk, rabinowitzAction_targetRotateLoop_planeWindingLoop hκ]

/-- **Invariance of `tateRabinowitzAction` under exact changes of primitive on `M`**: if
`α' - α = df` for a `C¹` function `f : M → ℝ`, then `tateRabinowitzAction α' H κ` equals
`tateRabinowitzAction α H κ` on all of `TateSpace I M`. -/
theorem tateRabinowitzAction_eq_of_sub_eq_mextDeriv {α α' : TauCeti.SmoothForm I M ℝ 1}
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hsub : α'.1 - α.1 = TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f))
    (H : M → ℝ) (κ : ℝ) (z : TateSpace I M) :
    tateRabinowitzAction α' H κ z = tateRabinowitzAction α H κ z := by
  refine Quotient.inductionOn z fun ⟨p, q⟩ ↦ ?_
  rw [← mkTateSpace_def, tateRabinowitzAction_mk, tateRabinowitzAction_mk,
    rabinowitzAction_eq_of_sub_eq_mextDeriv hf hsub]

end TateSpace

end Papers.arxiv_2609_39951
