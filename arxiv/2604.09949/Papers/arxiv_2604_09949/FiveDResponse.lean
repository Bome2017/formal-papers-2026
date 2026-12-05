module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2604_09949.FiveDGeometry
public import Papers.arxiv_2604_09949.WholeLineReduction

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Three-Parameter 5D Response Family and 5D-Solenoidal One-Inversion Model

Formalizes the three-parameter 5D axisymmetric response family, exact energy and scaling
identities, frozen physical parameter comparison, 5D-solenoidal one-inversion model, and
transverse-independent axial diagnostic of Rishad Shahmurov, *"Vorticity-Response Blowup in
Axisymmetric Models"* (`arXiv:2604.09949`):

1. Physical axisymmetric Navier--Stokes equations in the 5D lifted variables `(F, G, \Phi)` with
   the physical 3D-incompressible recovery `b_2[\Phi]`.
2. Five-dimensional Fourier realization of the fractional inverse Laplacian
   `\mathcal{A}^{-\beta} = (-\Delta_5)^{-\beta}`, the squared fractional norm
   `invLap5Energy`, and the three-parameter response family `(m, \kappa, \beta)`.
3. Exact weighted `L^2(d\mu_5)` energy balance for the response family (including the
   intermediate pre-energy and `(m/2) I` identities) and exact Navier--Stokes scaling showing
   that `\beta = 2` is critical, `\beta < 2` supercritical, and `\beta > 2` subcritical, while
   the frozen physical response `(2, -\nu^{-1}, 2)` is critical and dissipative.
4. The 5D-solenoidal one-inversion model `(m, \kappa, \beta) = (4, 1, 1)` with its exact energy
   production `2 \|\nabla W\|_{L^2(d\mu_5)}^2`, `\lambda^3` scaling, and one-dimensional
   transverse-independent axial diagnostic with Fujita-type supersolution inequality.

## Main declarations

* `Papers.arxiv_2604_09949.sourceOfF`,
  `Papers.arxiv_2604_09949.IsPhysicalAxisymmetricNS`: physical axisymmetric Navier--Stokes
  equations in 5D variables.
* `Papers.arxiv_2604_09949.fourierLift5`, `Papers.arxiv_2604_09949.invLap5Energy`,
  `Papers.arxiv_2604_09949.IsInvLap5Response`, `Papers.arxiv_2604_09949.Is5DResponseModel`:
  Fourier realization of `\mathcal{A}^{-\beta}` and the three-parameter response family.
* `Papers.arxiv_2604_09949.energy_prebalance_of_pde`,
  `Papers.arxiv_2604_09949.energy_balance_mI`,
  `Papers.arxiv_2604_09949.energy_balance_of_is5DResponseModel`: weighted 5D energy balance.
* `Papers.arxiv_2604_09949.scaleNS`, `Papers.arxiv_2604_09949.gradMu5NormSq_scaleNS`,
  `Papers.arxiv_2604_09949.invLap5Energy_source_scaleNS`,
  `Papers.arxiv_2604_09949.isScaleCritical_iff_beta_eq_two`,
  `Papers.arxiv_2604_09949.frozenPhysicalParams`: Navier--Stokes scaling and frozen physical
  parameters.
* `Papers.arxiv_2604_09949.IsOld5DModel`,
  `Papers.arxiv_2604_09949.energy_balance_of_isOld5DModel`,
  `Papers.arxiv_2604_09949.gradMu5NormSq_oldW_scaleNS`: 5D-solenoidal one-inversion model.
* `Papers.arxiv_2604_09949.IsAxialDiagnosticModel`,
  `Papers.arxiv_2604_09949.isAxialDiagnosticModel_of_transverse_independent`,
  `Papers.arxiv_2604_09949.axialDiagnostic_supersolution`: transverse-independent axial
  diagnostic and Fujita supersolution inequality.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`).
* `(eq:physicalF)--(eq:physicalb)` -- `sourceOfF`, `IsPhysicalAxisymmetricNS`.
* `(eq:response)--(eq:Fmodel)` -- `fourierLift5`, `invLap5Energy`, `IsInvLap5Response`,
  `Is5DResponseModel`.
* `thm:5denergy` (`(eq:preenergy)`, `(eq:mI)`, `(eq:5denergy)`) -- `energy_prebalance_of_pde`,
  `energy_balance_mI`, `energy_balance_of_is5DResponseModel`.
* `prop:scaling` (`(eq:Fscale)--(eq:beta2)`) -- `scaleNS`, `gradMu5NormSq_scaleNS`,
  `sourceOfF_scaleNS`, `invLap5Energy_source_scaleNS`, `isScaleCritical_iff_beta_eq_two`,
  `isScaleSupercritical_iff_beta_lt_two`, `isScaleSubcritical_iff_beta_gt_two`.
* `(eq:frozenphysical)` -- `frozenPhysicalParams`, `frozenPhysicalParams_energy_coeff`,
  `frozenPhysicalParams_dissipative`, `frozenPhysicalParams_scaleCritical`.
* `(eq:oldW)--(eq:oldmodel)`, `prop:oldenergy` (`(eq:oldenergy)`) -- `IsOld5DModel`,
  `energy_balance_of_isOld5DModel`, `scaleOldW`, `lap5_scaleOldW_eq_sourceOfF_scaleNS`,
  `gradMu5NormSq_oldW_scaleNS`.
* `(eq:axialdiag)` -- `IsAxialDiagnosticModel`,
  `isAxialDiagnosticModel_of_transverse_independent`, `axialDiagnostic_supersolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ComplexInnerProductSpace ENNReal FourierTransform SchwartzMap

section PhysicalAndResponseModels

/-- Swirl source term `S(t, r, z) = \partial_z (F(t, r, z)^2)`. -/
def sourceOfF (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  partialZ (fun q ↦ F t q ^ 2) p

/-- Definitional formula for `sourceOfF`. -/
theorem sourceOfF_def (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    sourceOfF F t p = partialZ (fun q ↦ F t q ^ 2) p := by rfl

/-- Physical axisymmetric Navier--Stokes equations in the 5D lifted variables
`(F, G, \Phi) = (u^\theta / r, \omega^\theta / r, \psi^\theta / r)` with the 3D-incompressible
velocity recovery `b_2[\Phi]`. -/
def IsPhysicalAxisymmetricNS (ν : ℝ) (T : Set ℝ) (F G Φ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ T, ∀ p : ℝ × ℝ, 0 < p.1 →
    timeDeriv2D F t p + responseVelR (Φ t) p * partialR (F t) p +
        responseVelZ 2 (Φ t) p * partialZ (F t) p =
      ν * lap5 (F t) p + 2 * partialZ (Φ t) p * F t p ∧
    timeDeriv2D G t p + responseVelR (Φ t) p * partialR (G t) p +
        responseVelZ 2 (Φ t) p * partialZ (G t) p =
      ν * lap5 (G t) p + sourceOfF F t p ∧
    -lap5 (Φ t) p = G t p

@[simp] theorem isPhysicalAxisymmetricNS_iff (ν : ℝ) (T : Set ℝ) (F G Φ : ℝ → ℝ × ℝ → ℝ) :
    IsPhysicalAxisymmetricNS ν T F G Φ ↔
      ∀ t ∈ T, ∀ p : ℝ × ℝ, 0 < p.1 →
        timeDeriv2D F t p + responseVelR (Φ t) p * partialR (F t) p +
            responseVelZ 2 (Φ t) p * partialZ (F t) p =
          ν * lap5 (F t) p + 2 * partialZ (Φ t) p * F t p ∧
        timeDeriv2D G t p + responseVelR (Φ t) p * partialR (G t) p +
            responseVelZ 2 (Φ t) p * partialZ (G t) p =
          ν * lap5 (G t) p + sourceOfF F t p ∧
        -lap5 (Φ t) p = G t p := by rfl

/-- 5D Euclidean Fourier transform of the axisymmetric lift of a meridional field. -/
def fourierLift5 (f : ℝ × ℝ → ℝ) (ξ : Vec5) : ℂ :=
  𝓕 (fun x : Vec5 ↦ (lift5 f x : ℂ)) ξ

/-- Definitional formula for `fourierLift5`. -/
theorem fourierLift5_def (f : ℝ × ℝ → ℝ) (ξ : Vec5) :
    fourierLift5 f ξ = 𝓕 (fun x : Vec5 ↦ (lift5 f x : ℂ)) ξ := by rfl

/-- Squared `L^2(d\mu_5)` fractional inverse-Laplacian energy
`\|\mathcal{A}^{-\beta / 2} s\|_{L^2(d\mu_5)}^2` defined via Plancherel on `ℝ⁵`,
where `\mathcal{A} = -\Delta_5` has Fourier symbol `(2 \pi \|\xi\|)^2`. -/
def invLap5Energy (β : ℝ) (s : ℝ × ℝ → ℝ) : ℝ :=
  sphere3Vol⁻¹ * ∫ ξ : Vec5, (2 * Real.pi * ‖ξ‖) ^ (-2 * β) * ‖fourierLift5 s ξ‖ ^ 2

/-- Definitional formula for `invLap5Energy`. -/
theorem invLap5Energy_def (β : ℝ) (s : ℝ × ℝ → ℝ) :
    invLap5Energy β s =
      sphere3Vol⁻¹ * ∫ ξ : Vec5, (2 * Real.pi * ‖ξ‖) ^ (-2 * β) * ‖fourierLift5 s ξ‖ ^ 2 := by
  rfl

/-- Nonnegativity of `invLap5Energy`. -/
theorem invLap5Energy_nonneg (β : ℝ) (s : ℝ × ℝ → ℝ) : 0 ≤ invLap5Energy β s := by
  rw [invLap5Energy_def]
  refine mul_nonneg (inv_nonneg.mpr sphere3Vol_pos.le) (integral_nonneg fun ξ ↦ ?_)
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

/-- Instantaneous fractional elliptic response law `\Phi = -\kappa \mathcal{A}^{-\beta} s`
realized via the 5D Fourier inverse transform: `s \in L^1(\mathbb{R}^5)`, the multiplier
`(2\pi\|\xi\|)^{-2\beta} \widehat{s}(\xi)` belongs to `L^1(\mathbb{R}^5)`,
`s \in \dot{H}^{-\beta}(\mathbb{R}^5)`, and `\Phi` agrees a.e. with the 5D inverse Fourier
transform of `-\kappa (2\pi\|\xi\|)^{-2\beta} \widehat{s}`. -/
def IsInvLap5Response (κ β : ℝ) (Φ s : ℝ × ℝ → ℝ) : Prop :=
  Integrable (lift5 s) ∧
  Integrable (fun ξ : Vec5 ↦ (2 * Real.pi * ‖ξ‖) ^ (-2 * β) • fourierLift5 s ξ) ∧
  Integrable (fun ξ : Vec5 ↦ (2 * Real.pi * ‖ξ‖) ^ (-2 * β) * ‖fourierLift5 s ξ‖ ^ 2) ∧
  ∀ᵐ x : Vec5,
    (lift5 Φ x : ℂ) =
      𝓕⁻ (fun ξ : Vec5 ↦
        (-(κ : ℝ) * (2 * Real.pi * ‖ξ‖) ^ (-2 * β) : ℝ) • fourierLift5 s ξ) x

@[simp] theorem isInvLap5Response_iff (κ β : ℝ) (Φ s : ℝ × ℝ → ℝ) :
    IsInvLap5Response κ β Φ s ↔
      Integrable (lift5 s) ∧
      Integrable (fun ξ : Vec5 ↦ (2 * Real.pi * ‖ξ‖) ^ (-2 * β) • fourierLift5 s ξ) ∧
      Integrable (fun ξ : Vec5 ↦ (2 * Real.pi * ‖ξ‖) ^ (-2 * β) * ‖fourierLift5 s ξ‖ ^ 2) ∧
      ∀ᵐ x : Vec5,
        (lift5 Φ x : ℂ) =
          𝓕⁻ (fun ξ : Vec5 ↦
            (-(κ : ℝ) * (2 * Real.pi * ‖ξ‖) ^ (-2 * β) : ℝ) • fourierLift5 s ξ) x := by
  rfl

/-- Three-parameter 5D instantaneous response model with transport parameter `m`, response
orientation `\kappa`, elliptic depth `\beta`, and viscosity `\nu`. -/
def Is5DResponseModel (m κ β ν : ℝ) (T : Set ℝ) (F Φ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  (∀ t ∈ T, ∀ p : ℝ × ℝ, 0 < p.1 →
    timeDeriv2D F t p + responseVelR (Φ t) p * partialR (F t) p +
        responseVelZ m (Φ t) p * partialZ (F t) p =
      ν * lap5 (F t) p + 2 * partialZ (Φ t) p * F t p) ∧
  ∀ t ∈ T, IsInvLap5Response κ β (Φ t) (sourceOfF F t)

@[simp] theorem is5DResponseModel_iff (m κ β ν : ℝ) (T : Set ℝ) (F Φ : ℝ → ℝ × ℝ → ℝ) :
    Is5DResponseModel m κ β ν T F Φ ↔
      (∀ t ∈ T, ∀ p : ℝ × ℝ, 0 < p.1 →
        timeDeriv2D F t p + responseVelR (Φ t) p * partialR (F t) p +
            responseVelZ m (Φ t) p * partialZ (F t) p =
          ν * lap5 (F t) p + 2 * partialZ (Φ t) p * F t p) ∧
      ∀ t ∈ T, IsInvLap5Response κ β (Φ t) (sourceOfF F t) := by rfl

/-- Plancherel pairing on `L^1 \cap L^2(\mathbb{R}^5)` for real axisymmetric lifts. -/
theorem integral_lift5_mul_eq_fourier {Φ s : ℝ × ℝ → ℝ}
    (hΦ1 : Integrable (lift5 Φ)) (hΦ2 : MemLp (lift5 Φ) 2)
    (hs1 : Integrable (lift5 s)) (hs2 : MemLp (lift5 s) 2) :
    ∫ x : Vec5, lift5 Φ x * lift5 s x =
      (∫ ξ : Vec5, ⟪fourierLift5 Φ ξ, fourierLift5 s ξ⟫_ℂ).re := by
  let fC : Vec5 → ℂ := fun x ↦ (lift5 Φ x : ℂ)
  let gC : Vec5 → ℂ := fun x ↦ (lift5 s x : ℂ)
  have hfC1 : Integrable fC := Complex.ofRealCLM.integrable_comp hΦ1
  have hgC1 : Integrable gC := Complex.ofRealCLM.integrable_comp hs1
  have hfC2 : MemLp fC 2 := Complex.ofRealCLM.comp_memLp' hΦ2
  have hgC2 : MemLp gC 2 := Complex.ofRealCLM.comp_memLp' hs2
  let fLp : Lp ℂ 2 (volume : Measure Vec5) := hfC2.toLp fC
  let gLp : Lp ℂ 2 (volume : Measure Vec5) := hgC2.toLp gC
  have hplanch : ⟪𝓕 fLp, 𝓕 gLp⟫_ℂ = ⟪fLp, gLp⟫_ℂ := MeasureTheory.Lp.inner_fourier_eq fLp gLp
  have hrhs : ⟪fLp, gLp⟫_ℂ = ((∫ x : Vec5, lift5 Φ x * lift5 s x : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x : Vec5 ↦ ⟪fLp x, gLp x⟫_ℂ) =ᵐ[volume]
        fun x : Vec5 ↦ ((lift5 Φ x * lift5 s x : ℝ) : ℂ) := by
      filter_upwards [hfC2.coeFn_toLp, hgC2.coeFn_toLp] with x hx hy
      rw [hx, hy, RCLike.inner_apply]
      simp only [fC, gC, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [integral_congr_ae hae]
    exact Complex.ofRealCLM.integral_comp_comm (hΦ2.integrable_mul hs2)
  have hlhs : ⟪𝓕 fLp, 𝓕 gLp⟫_ℂ = ∫ ξ : Vec5, ⟪fourierLift5 Φ ξ, fourierLift5 s ξ⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfC1.coeFn_fourier_toLp hfC2, hgC1.coeFn_fourier_toLp hgC2] with ξ hξ1 hξ2
    rw [hξ1, hξ2, fourierLift5_def, fourierLift5_def]
  have heq : (∫ ξ : Vec5, ⟪fourierLift5 Φ ξ, fourierLift5 s ξ⟫_ℂ) =
      ((∫ x : Vec5, lift5 Φ x * lift5 s x : ℝ) : ℂ) := by
    rw [← hlhs, hplanch, hrhs]
  rw [heq, Complex.ofReal_re]

/-- Exact energy pairing for the instantaneous response law `\Phi = -\kappa \mathcal{A}^{-\beta} s`:
`-\int \Phi s \, d\mu_5 = \kappa \|\mathcal{A}^{-\beta / 2} s\|_{L^2(d\mu_5)}^2`. -/
theorem neg_integral_mu5_mul_eq_mul_invLap5Energy {κ β : ℝ} {Φ s : ℝ × ℝ → ℝ}
    (hResp : IsInvLap5Response κ β Φ s) :
    -∫ p, Φ p * s p ∂mu5 = κ * invLap5Energy β s := by
  rcases hResp with ⟨hs1, hG0, _, hInv⟩
  let G : Vec5 → ℂ := fun ξ ↦ (-(κ : ℝ) * (2 * Real.pi * ‖ξ‖) ^ (-2 * β) : ℝ) • fourierLift5 s ξ
  have hG_eq : G = fun ξ ↦ (-κ : ℝ) • ((2 * Real.pi * ‖ξ‖) ^ (-2 * β) • fourierLift5 s ξ) := by
    ext ξ
    dsimp only [G]
    rw [smul_smul, neg_mul]
  have hG : Integrable G volume := by
    rw [hG_eq]
    exact hG0.smul (-κ)
  have hsC : Integrable (fun x : Vec5 ↦ (lift5 s x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hs1
  let Fprod : Vec5 → Vec5 → ℂ := fun x ξ ↦ (Real.fourierChar ⟪ξ, x⟫_ℝ • G ξ) * (lift5 s x : ℂ)
  have hchar : Continuous (fun p : Vec5 × Vec5 ↦ (Real.fourierChar ⟪p.2, p.1⟫_ℝ : ℂ)) := by
    have hfun : (fun p : Vec5 × Vec5 ↦ (Real.fourierChar ⟪p.2, p.1⟫_ℝ : ℂ)) =
        fun p : Vec5 × Vec5 ↦ Complex.exp (↑(2 * Real.pi * ⟪p.2, p.1⟫_ℝ) * Complex.I) := by
      ext p
      exact Real.fourierChar_apply _
    rw [hfun]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_snd.inner continuous_fst))).mul continuous_const)
  have hmeas : AEStronglyMeasurable (Function.uncurry Fprod) (volume.prod volume) := by
    have hG_meas : AEStronglyMeasurable (fun p : Vec5 × Vec5 ↦ G p.2) (volume.prod volume) :=
      hG.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hs_meas : AEStronglyMeasurable
        (fun p : Vec5 × Vec5 ↦ (lift5 s p.1 : ℂ)) (volume.prod volume) :=
      hsC.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hfun : Function.uncurry Fprod =
        fun p : Vec5 × Vec5 ↦
          ((Real.fourierChar ⟪p.2, p.1⟫_ℝ : ℂ) * G p.2) * (lift5 s p.1 : ℂ) := by
      ext ⟨x, ξ⟩
      simp only [Function.uncurry_apply_pair, Fprod, Circle.smul_def, smul_eq_mul]
    rw [hfun]
    exact (hchar.aestronglyMeasurable.mul hG_meas).mul hs_meas
  have hFprod : Integrable (Function.uncurry Fprod) (volume.prod volume) := by
    refine (hsC.norm.mul_prod hG.norm).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    change ‖(Real.fourierChar ⟪p.2, p.1⟫_ℝ • G p.2) * (lift5 s p.1 : ℂ)‖ ≤
      ‖(lift5 s p.1 : ℂ)‖ * ‖G p.2‖
    rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul, mul_comm]
  have hswap := MeasureTheory.integral_integral_swap hFprod
  have hconj : ∀ ξ : Vec5, fourierLift5 s (-ξ) = starRingEnd ℂ (fourierLift5 s ξ) := fun ξ ↦ by
    rw [fourierLift5_def, fourierLift5_def, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal,
      Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    congr 2
    rw [inner_neg_right]
    push_cast
    ring
  have heqC : ((∫ x : Vec5, lift5 Φ x * lift5 s x : ℝ) : ℂ) =
      ∫ ξ : Vec5,
        (((-κ) * ((2 * Real.pi * ‖ξ‖) ^ (-2 * β) * ‖fourierLift5 s ξ‖ ^ 2) : ℝ) : ℂ) := by
    calc ((∫ x : Vec5, lift5 Φ x * lift5 s x : ℝ) : ℂ)
        = ∫ x : Vec5, (lift5 Φ x : ℂ) * (lift5 s x : ℂ) := by
          have hmul : (fun x : Vec5 ↦ (lift5 Φ x : ℂ) * (lift5 s x : ℂ)) =
              fun x : Vec5 ↦ ((lift5 Φ x * lift5 s x : ℝ) : ℂ) :=
            funext fun x ↦ (Complex.ofReal_mul _ _).symm
          rw [hmul]
          exact (integral_ofReal (𝕜 := ℂ)).symm
      _ = ∫ x : Vec5, (𝓕⁻ G x) * (lift5 s x : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [hInv] with x hx
          rw [hx]
      _ = ∫ x : Vec5, ∫ ξ : Vec5, Fprod x ξ := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [Real.fourierInv_eq, ← MeasureTheory.integral_mul_const]
      _ = ∫ ξ : Vec5, ∫ x : Vec5, Fprod x ξ := hswap
      _ = ∫ ξ : Vec5, G ξ * fourierLift5 s (-ξ) := by
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          have hfx : (fun x : Vec5 ↦ Fprod x ξ) =
              fun x : Vec5 ↦ G ξ * (Real.fourierChar (-⟪x, -ξ⟫_ℝ) • (lift5 s x : ℂ)) := by
            ext x
            dsimp only [Fprod]
            have hinn : ⟪ξ, x⟫_ℝ = -⟪x, -ξ⟫_ℝ := by rw [real_inner_comm, inner_neg_right, neg_neg]
            rw [hinn, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
            ring
          rw [hfx, MeasureTheory.integral_const_mul, fourierLift5_def, Real.fourier_eq]
      _ = ∫ ξ : Vec5,
            (((-κ) * ((2 * Real.pi * ‖ξ‖) ^ (-2 * β) * ‖fourierLift5 s ξ‖ ^ 2) : ℝ) : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [hconj ξ]
          dsimp only [G]
          rw [Complex.real_smul]
          have hsq : fourierLift5 s ξ * starRingEnd ℂ (fourierLift5 s ξ) =
              ((‖fourierLift5 s ξ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (((-κ * (2 * Real.pi * ‖ξ‖) ^ (-2 * β) : ℝ) : ℂ) * fourierLift5 s ξ) *
                  starRingEnd ℂ (fourierLift5 s ξ)
              = ((-κ * (2 * Real.pi * ‖ξ‖) ^ (-2 * β) : ℝ) : ℂ) *
                  (fourierLift5 s ξ * starRingEnd ℂ (fourierLift5 s ξ)) := by ring
            _ = ((-κ * (2 * Real.pi * ‖ξ‖) ^ (-2 * β) : ℝ) : ℂ) *
                  ((‖fourierLift5 s ξ‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
            _ = (((-κ) * ((2 * Real.pi * ‖ξ‖) ^ (-2 * β) *
                  ‖fourierLift5 s ξ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have hofReal :
      (∫ a : Vec5,
          (((-κ) * ((2 * Real.pi * ‖a‖) ^ (-2 * β) * ‖fourierLift5 s a‖ ^ 2) : ℝ) : ℂ)) =
        ((∫ a : Vec5,
          (-κ) * ((2 * Real.pi * ‖a‖) ^ (-2 * β) * ‖fourierLift5 s a‖ ^ 2) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofReal] at heqC
  have h5 := Complex.ofReal_injective heqC
  rw [integral_const_mul] at h5
  have hlift : (fun x : Vec5 ↦ lift5 Φ x * lift5 s x) = lift5 (fun p ↦ Φ p * s p) := by
    ext x
    simp only [lift5_apply]
  rw [hlift, integral_lift5_eq_sphere3Vol_mul_integral_mu5] at h5
  rw [invLap5Energy_def]
  have hs : sphere3Vol ≠ 0 := sphere3Vol_pos.ne'
  have hdiv : ∫ p, Φ p * s p ∂mu5 =
      sphere3Vol⁻¹ * ((-κ) *
        ∫ ξ : Vec5, (2 * Real.pi * ‖ξ‖) ^ (-2 * β) * ‖fourierLift5 s ξ‖ ^ 2) := by
    rw [← h5, inv_mul_cancel_left₀ hs]
  rw [hdiv]
  ring

/-- Consistency check at `\beta = 1, \kappa = 1`: when `W` satisfies the inverse-Laplacian
response law for `\Delta_5 W` and permits meridional integration by parts,
`invLap5Energy 1 (lap5 W) = gradMu5NormSq W`. -/
theorem invLap5Energy_one_lap5_eq_gradMu5NormSq {W : ℝ × ℝ → ℝ}
    (hResp : IsInvLap5Response 1 1 W (lap5 W))
    (hWR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ W (r', z)) r)
    (hWZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ W (r, z')) z)
    (hWRR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ partialR W (r', z)) r)
    (hWZZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ partialZ W (r, z')) z)
    (h1R : Integrable (fun p ↦ partialR W p ^ 2) mu5)
    (h2R : Integrable (fun p ↦ (partialRR W p + (3 / p.1) * partialR W p) * W p) mu5)
    (h1Z : Integrable (fun p ↦ partialZ W p ^ 2) mu5)
    (h2Z : Integrable (fun p ↦ partialZZ W p * W p) mu5)
    (hzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR W (r, z) * W (r, z)) (𝓝[>] 0) (𝓝 0))
    (htopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR W (r, z) * W (r, z)) atTop (𝓝 0))
    (hbotZ : ∀ r > 0, Tendsto (fun z ↦ partialZ W (r, z) * W (r, z)) atBot (𝓝 0))
    (htopZ : ∀ r > 0, Tendsto (fun z ↦ partialZ W (r, z) * W (r, z)) atTop (𝓝 0)) :
    invLap5Energy 1 (lap5 W) = gradMu5NormSq W := by
  have h1 := neg_integral_mu5_mul_eq_mul_invLap5Energy hResp
  have h2 := integral_mu5_self_mul_lap5 hWR hWZ hWRR hWZZ h1R h2R h1Z h2Z
    hzeroR htopR hbotZ htopZ
  linarith

end PhysicalAndResponseModels

section EnergyBalance

/-- Differentiation under the weighted integral sign for the squared `L^2(d\mu_5)` norm:
`\frac{1}{2} \frac{d}{dt} \|F(t)\|_{L^2(d\mu_5)}^2 = \int F \partial_t F \, d\mu_5`. -/
theorem hasDerivAt_l2Mu5NormSq {F : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t)
    (hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun p ↦ F τ p ^ 2) mu5)
    (hF_int : Integrable (fun p ↦ F t p ^ 2) mu5)
    (hF'_meas : AEStronglyMeasurable (fun p ↦ 2 * F t p * timeDeriv2D F t p) mu5)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound mu5)
    (hbound : ∀ᵐ p ∂mu5, ∀ τ ∈ s, ‖2 * F τ p * timeDeriv2D F τ p‖ ≤ bound p)
    (hdiff : ∀ᵐ p ∂mu5, ∀ τ ∈ s, DifferentiableAt ℝ (fun u ↦ F u p) τ) :
    HasDerivAt (fun τ ↦ l2Mu5NormSq (F τ)) (2 * ∫ p, F t p * timeDeriv2D F t p ∂mu5) t := by
  have hsq_diff : ∀ᵐ p ∂mu5, ∀ τ ∈ s,
      HasDerivAt (fun u ↦ F u p ^ 2) (2 * F τ p * timeDeriv2D F τ p) τ := by
    filter_upwards [hdiff] with p hp τ hτ
    have hd := (hp τ hτ).hasDerivAt.pow 2
    convert hd using 1
    rw [timeDeriv2D_def]
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hsq_diff).2
  have hfun : (fun τ ↦ l2Mu5NormSq (F τ)) = fun τ ↦ ∫ p, F τ p ^ 2 ∂mu5 := by
    ext τ
    exact l2Mu5NormSq_def (F τ)
  rw [hfun]
  convert hmain using 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ by ring)

/-- Pre-energy balance obtained by pairing the scalar evolution with `F` in `L^2(d\mu_5)` and
integrating the viscous term `\nu \Delta_5 F` by parts. -/
theorem energy_prebalance_of_pde {m ν t : ℝ} {F Φ : ℝ → ℝ × ℝ → ℝ} {s : Set ℝ}
    (hpde : ∀ p : ℝ × ℝ, 0 < p.1 →
      timeDeriv2D F t p + responseVelR (Φ t) p * partialR (F t) p +
          responseVelZ m (Φ t) p * partialZ (F t) p =
        ν * lap5 (F t) p + 2 * partialZ (Φ t) p * F t p)
    (hs : s ∈ 𝓝 t)
    (hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun p ↦ F τ p ^ 2) mu5)
    (hF_int : Integrable (fun p ↦ F t p ^ 2) mu5)
    (hF'_meas : AEStronglyMeasurable (fun p ↦ 2 * F t p * timeDeriv2D F t p) mu5)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound mu5)
    (hbound : ∀ᵐ p ∂mu5, ∀ τ ∈ s, ‖2 * F τ p * timeDeriv2D F τ p‖ ≤ bound p)
    (hdiff : ∀ᵐ p ∂mu5, ∀ τ ∈ s, DifferentiableAt ℝ (fun u ↦ F u p) τ)
    (hFt_int : Integrable (fun p ↦ F t p * timeDeriv2D F t p) mu5)
    (hadv_int : Integrable (fun p ↦
      F t p * (responseVelR (Φ t) p * partialR (F t) p +
        responseVelZ m (Φ t) p * partialZ (F t) p)) mu5)
    (hlap_int : Integrable (fun p ↦ F t p * lap5 (F t) p) mu5)
    (hstr_int : Integrable (fun p ↦ partialZ (Φ t) p * F t p ^ 2) mu5)
    (hfR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ F t (r', z)) r)
    (hfZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ F t (r, z')) z)
    (hfRR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ partialR (F t) (r', z)) r)
    (hfZZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ partialZ (F t) (r, z')) z)
    (h1R : Integrable (fun p ↦ partialR (F t) p ^ 2) mu5)
    (h2R : Integrable (fun p ↦ (partialRR (F t) p + (3 / p.1) * partialR (F t) p) * F t p) mu5)
    (h1Z : Integrable (fun p ↦ partialZ (F t) p ^ 2) mu5)
    (h2Z : Integrable (fun p ↦ partialZZ (F t) p * F t p) mu5)
    (hzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (F t) (r, z) * F t (r, z)) (𝓝[>] 0) (𝓝 0))
    (htopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (F t) (r, z) * F t (r, z)) atTop (𝓝 0))
    (hbotZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (F t) (r, z) * F t (r, z)) atBot (𝓝 0))
    (htopZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (F t) (r, z) * F t (r, z)) atTop (𝓝 0)) :
    (1 / 2) * deriv (fun τ ↦ l2Mu5NormSq (F τ)) t +
        ∫ p, F t p * (responseVelR (Φ t) p * partialR (F t) p +
          responseVelZ m (Φ t) p * partialZ (F t) p) ∂mu5 =
      -ν * gradMu5NormSq (F t) + 2 * ∫ p, partialZ (Φ t) p * F t p ^ 2 ∂mu5 := by
  have hdt := hasDerivAt_l2Mu5NormSq hs hF_meas hF_int hF'_meas hbound_int hbound hdiff
  have hae : (fun p ↦ F t p * timeDeriv2D F t p +
      F t p * (responseVelR (Φ t) p * partialR (F t) p +
        responseVelZ m (Φ t) p * partialZ (F t) p)) =ᵐ[mu5]
      fun p ↦ ν * (F t p * lap5 (F t) p) + 2 * (partialZ (Φ t) p * F t p ^ 2) := by
    filter_upwards [ae_mu5_fst_pos] with p hp
    have heq := hpde p hp
    linear_combination F t p * heq
  have hint_eq := integral_congr_ae hae
  rw [integral_add hFt_int hadv_int,
    integral_add (hlap_int.const_mul ν) (hstr_int.const_mul 2),
    integral_const_mul, integral_const_mul] at hint_eq
  have hlap := integral_mu5_self_mul_lap5 hfR hfZ hfRR hfZZ h1R h2R h1Z h2Z
    hzeroR htopR hbotZ htopZ
  rw [hlap] at hint_eq
  rw [hdt.deriv]
  linarith

/-- Advection integral identity from the weighted 5D divergence formula:
`\int F (b_m[\Phi] \cdot \nabla F) \, d\mu_5 = -\frac{m - 4}{2} \int \Phi_z F^2 \, d\mu_5`. -/
theorem integral_mu5_advect_sq_eq {m : ℝ} {F Φ : ℝ × ℝ → ℝ}
    (hΦ : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 Φ p)
    (hfR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ F (r', z)) r)
    (hfZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ F (r, z')) z)
    (huR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ responseVelR Φ (r', z)) r)
    (huZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ responseVelZ m Φ (r, z')) z)
    (h1R : Integrable (fun p ↦ responseVelR Φ p * partialR (fun q ↦ F q ^ 2) p) mu5)
    (h2R : Integrable (fun p ↦
      (partialR (responseVelR Φ) p + (3 / p.1) * responseVelR Φ p) * F p ^ 2) mu5)
    (h1Z : Integrable (fun p ↦ responseVelZ m Φ p * partialZ (fun q ↦ F q ^ 2) p) mu5)
    (h2Z : Integrable (fun p ↦ partialZ (responseVelZ m Φ) p * F p ^ 2) mu5)
    (hzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * responseVelR Φ (r, z) * F (r, z) ^ 2) (𝓝[>] 0) (𝓝 0))
    (htopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * responseVelR Φ (r, z) * F (r, z) ^ 2) atTop (𝓝 0))
    (hbotZ : ∀ r > 0, Tendsto (fun z ↦ responseVelZ m Φ (r, z) * F (r, z) ^ 2) atBot (𝓝 0))
    (htopZ : ∀ r > 0, Tendsto (fun z ↦ responseVelZ m Φ (r, z) * F (r, z) ^ 2) atTop (𝓝 0)) :
    ∫ p, F p * (responseVelR Φ p * partialR F p + responseVelZ m Φ p * partialZ F p) ∂mu5 =
      -((m - 4) / 2) * ∫ p, partialZ Φ p * F p ^ 2 ∂mu5 := by
  have hhR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ F (r', z) ^ 2) r := fun z r hr ↦
    (hfR z r hr).pow 2
  have hhZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ F (r, z') ^ 2) z := fun r hr z ↦
    (hfZ r hr z).pow 2
  have hhalf : (fun p ↦ F p * (responseVelR Φ p * partialR F p +
      responseVelZ m Φ p * partialZ F p)) =ᵐ[mu5]
      fun p ↦ (1 / 2) * (responseVelR Φ p * partialR (fun q ↦ F q ^ 2) p +
        responseVelZ m Φ p * partialZ (fun q ↦ F q ^ 2) p) := by
    filter_upwards [ae_mu5_fst_pos] with p hp
    have hRsq : partialR (fun q ↦ F q ^ 2) p = 2 * F p * partialR F p := by
      rw [partialR_def, partialR_def]
      have hd : HasDerivAt (fun r' ↦ F (r', p.2) ^ 2)
          (2 * F p ^ (2 - 1) * deriv (fun r' ↦ F (r', p.2)) p.1) p.1 :=
        (hfR p.2 p.1 hp).hasDerivAt.pow 2
      rw [hd.deriv]
      ring
    have hZsq : partialZ (fun q ↦ F q ^ 2) p = 2 * F p * partialZ F p := by
      rw [partialZ_def, partialZ_def]
      have hd : HasDerivAt (fun z' ↦ F (p.1, z') ^ 2)
          (2 * F p ^ (2 - 1) * deriv (fun z' ↦ F (p.1, z')) p.2) p.2 :=
        (hfZ p.1 hp p.2).hasDerivAt.pow 2
      rw [hd.deriv]
      ring
    rw [hRsq, hZsq]
    ring
  have hibp := integral_mu5_divMu5_mul huR huZ hhR hhZ h1R h2R h1Z h2Z
    hzeroR htopR hbotZ htopZ
  have hdiv_ae : (fun p ↦ divMu5 (responseVelR Φ) (responseVelZ m Φ) p * F p ^ 2) =ᵐ[mu5]
      fun p ↦ (m - 4) * (partialZ Φ p * F p ^ 2) := by
    filter_upwards [ae_mu5_fst_pos] with p hp
    rw [divMu5_responseVel (hΦ p hp) hp.ne']
    ring
  rw [integral_congr_ae hhalf, integral_const_mul, hibp, integral_congr_ae hdiv_ae,
    integral_const_mul]
  ring

/-- Intermediate weighted energy balance in terms of the stretching integral
`I = \int \Phi_z F^2 \, d\mu_5`:
`\frac{1}{2} \frac{d}{dt} \|F\|_{L^2(d\mu_5)}^2 + \nu \|\nabla F\|_{L^2(d\mu_5)}^2 = (m / 2) I`. -/
theorem energy_balance_mI {m ν t : ℝ} {F Φ : ℝ → ℝ × ℝ → ℝ} {s : Set ℝ}
    (hpde : ∀ p : ℝ × ℝ, 0 < p.1 →
      timeDeriv2D F t p + responseVelR (Φ t) p * partialR (F t) p +
          responseVelZ m (Φ t) p * partialZ (F t) p =
        ν * lap5 (F t) p + 2 * partialZ (Φ t) p * F t p)
    (hs : s ∈ 𝓝 t)
    (hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun p ↦ F τ p ^ 2) mu5)
    (hF_int : Integrable (fun p ↦ F t p ^ 2) mu5)
    (hF'_meas : AEStronglyMeasurable (fun p ↦ 2 * F t p * timeDeriv2D F t p) mu5)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound mu5)
    (hbound : ∀ᵐ p ∂mu5, ∀ τ ∈ s, ‖2 * F τ p * timeDeriv2D F τ p‖ ≤ bound p)
    (hdiff : ∀ᵐ p ∂mu5, ∀ τ ∈ s, DifferentiableAt ℝ (fun u ↦ F u p) τ)
    (hFt_int : Integrable (fun p ↦ F t p * timeDeriv2D F t p) mu5)
    (hadv_int : Integrable (fun p ↦
      F t p * (responseVelR (Φ t) p * partialR (F t) p +
        responseVelZ m (Φ t) p * partialZ (F t) p)) mu5)
    (hlap_int : Integrable (fun p ↦ F t p * lap5 (F t) p) mu5)
    (hstr_int : Integrable (fun p ↦ partialZ (Φ t) p * F t p ^ 2) mu5)
    (hΦ : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 (Φ t) p)
    (hfR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ F t (r', z)) r)
    (hfZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ F t (r, z')) z)
    (hfRR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ partialR (F t) (r', z)) r)
    (hfZZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ partialZ (F t) (r, z')) z)
    (h1R : Integrable (fun p ↦ partialR (F t) p ^ 2) mu5)
    (h2R : Integrable (fun p ↦ (partialRR (F t) p + (3 / p.1) * partialR (F t) p) * F t p) mu5)
    (h1Z : Integrable (fun p ↦ partialZ (F t) p ^ 2) mu5)
    (h2Z : Integrable (fun p ↦ partialZZ (F t) p * F t p) mu5)
    (hzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (F t) (r, z) * F t (r, z)) (𝓝[>] 0) (𝓝 0))
    (htopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (F t) (r, z) * F t (r, z)) atTop (𝓝 0))
    (hbotZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (F t) (r, z) * F t (r, z)) atBot (𝓝 0))
    (htopZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (F t) (r, z) * F t (r, z)) atTop (𝓝 0))
    (huR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ responseVelR (Φ t) (r', z)) r)
    (huZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ responseVelZ m (Φ t) (r, z')) z)
    (hb1R : Integrable (fun p ↦ responseVelR (Φ t) p * partialR (fun q ↦ F t q ^ 2) p) mu5)
    (hb2R : Integrable (fun p ↦
      (partialR (responseVelR (Φ t)) p + (3 / p.1) * responseVelR (Φ t) p) * F t p ^ 2) mu5)
    (hb1Z : Integrable (fun p ↦ responseVelZ m (Φ t) p * partialZ (fun q ↦ F t q ^ 2) p) mu5)
    (hb2Z : Integrable (fun p ↦ partialZ (responseVelZ m (Φ t)) p * F t p ^ 2) mu5)
    (hbzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * responseVelR (Φ t) (r, z) * F t (r, z) ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hbtopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * responseVelR (Φ t) (r, z) * F t (r, z) ^ 2)
      atTop (𝓝 0))
    (hbbotZ : ∀ r > 0, Tendsto (fun z ↦ responseVelZ m (Φ t) (r, z) * F t (r, z) ^ 2)
      atBot (𝓝 0))
    (hbtopZ : ∀ r > 0, Tendsto (fun z ↦ responseVelZ m (Φ t) (r, z) * F t (r, z) ^ 2)
      atTop (𝓝 0)) :
    (1 / 2) * deriv (fun τ ↦ l2Mu5NormSq (F τ)) t + ν * gradMu5NormSq (F t) =
      (m / 2) * ∫ p, partialZ (Φ t) p * F t p ^ 2 ∂mu5 := by
  have hpre := energy_prebalance_of_pde hpde hs hF_meas hF_int hF'_meas hbound_int hbound hdiff
    hFt_int hadv_int hlap_int hstr_int hfR hfZ hfRR hfZZ h1R h2R h1Z h2Z
    hzeroR htopR hbotZ htopZ
  have hadv := integral_mu5_advect_sq_eq hΦ hfR hfZ huR huZ hb1R hb2R hb1Z hb2Z
    hbzeroR hbtopR hbbotZ hbtopZ
  linarith

/-- **5D Energy Balance for the Three-Parameter Response Family**: every smooth decaying solution
of the `(m, \kappa, \beta)` instantaneous response model satisfies
`\frac{1}{2} \frac{d}{dt} \|F\|_{L^2(d\mu_5)}^2 + \nu \|\nabla F\|_{L^2(d\mu_5)}^2 =
\frac{m \kappa}{2} \|\mathcal{A}^{-\beta / 2} S\|_{L^2(d\mu_5)}^2`. -/
theorem energy_balance_of_is5DResponseModel {m κ β ν t : ℝ} {T : Set ℝ}
    {F Φ : ℝ → ℝ × ℝ → ℝ} {s : Set ℝ}
    (hModel : Is5DResponseModel m κ β ν T F Φ) (ht : t ∈ T)
    (hs : s ∈ 𝓝 t)
    (hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun p ↦ F τ p ^ 2) mu5)
    (hF_int : Integrable (fun p ↦ F t p ^ 2) mu5)
    (hF'_meas : AEStronglyMeasurable (fun p ↦ 2 * F t p * timeDeriv2D F t p) mu5)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound mu5)
    (hbound : ∀ᵐ p ∂mu5, ∀ τ ∈ s, ‖2 * F τ p * timeDeriv2D F τ p‖ ≤ bound p)
    (hdiff : ∀ᵐ p ∂mu5, ∀ τ ∈ s, DifferentiableAt ℝ (fun u ↦ F u p) τ)
    (hFt_int : Integrable (fun p ↦ F t p * timeDeriv2D F t p) mu5)
    (hadv_int : Integrable (fun p ↦
      F t p * (responseVelR (Φ t) p * partialR (F t) p +
        responseVelZ m (Φ t) p * partialZ (F t) p)) mu5)
    (hlap_int : Integrable (fun p ↦ F t p * lap5 (F t) p) mu5)
    (hstr_int : Integrable (fun p ↦ partialZ (Φ t) p * F t p ^ 2) mu5)
    (hΦS_int : Integrable (fun p ↦ Φ t p * sourceOfF F t p) mu5)
    (hΦ : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 (Φ t) p)
    (hfR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ F t (r', z)) r)
    (hfZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ F t (r, z')) z)
    (hfRR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ partialR (F t) (r', z)) r)
    (hfZZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ partialZ (F t) (r, z')) z)
    (h1R : Integrable (fun p ↦ partialR (F t) p ^ 2) mu5)
    (h2R : Integrable (fun p ↦ (partialRR (F t) p + (3 / p.1) * partialR (F t) p) * F t p) mu5)
    (h1Z : Integrable (fun p ↦ partialZ (F t) p ^ 2) mu5)
    (h2Z : Integrable (fun p ↦ partialZZ (F t) p * F t p) mu5)
    (hzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (F t) (r, z) * F t (r, z)) (𝓝[>] 0) (𝓝 0))
    (htopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (F t) (r, z) * F t (r, z)) atTop (𝓝 0))
    (hbotZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (F t) (r, z) * F t (r, z)) atBot (𝓝 0))
    (htopZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (F t) (r, z) * F t (r, z)) atTop (𝓝 0))
    (huR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ responseVelR (Φ t) (r', z)) r)
    (huZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ responseVelZ m (Φ t) (r, z')) z)
    (hb1R : Integrable (fun p ↦ responseVelR (Φ t) p * partialR (fun q ↦ F t q ^ 2) p) mu5)
    (hb2R : Integrable (fun p ↦
      (partialR (responseVelR (Φ t)) p + (3 / p.1) * responseVelR (Φ t) p) * F t p ^ 2) mu5)
    (hb1Z : Integrable (fun p ↦ responseVelZ m (Φ t) p * partialZ (fun q ↦ F t q ^ 2) p) mu5)
    (hb2Z : Integrable (fun p ↦ partialZ (responseVelZ m (Φ t)) p * F t p ^ 2) mu5)
    (hbzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * responseVelR (Φ t) (r, z) * F t (r, z) ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hbtopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * responseVelR (Φ t) (r, z) * F t (r, z) ^ 2)
      atTop (𝓝 0))
    (hbbotZ : ∀ r > 0, Tendsto (fun z ↦ responseVelZ m (Φ t) (r, z) * F t (r, z) ^ 2)
      atBot (𝓝 0))
    (hbtopZ : ∀ r > 0, Tendsto (fun z ↦ responseVelZ m (Φ t) (r, z) * F t (r, z) ^ 2)
      atTop (𝓝 0))
    (hΦFbot : ∀ r > 0, Tendsto (fun z ↦ Φ t (r, z) * F t (r, z) ^ 2) atBot (𝓝 0))
    (hΦFtop : ∀ r > 0, Tendsto (fun z ↦ Φ t (r, z) * F t (r, z) ^ 2) atTop (𝓝 0)) :
    (1 / 2) * deriv (fun τ ↦ l2Mu5NormSq (F τ)) t + ν * gradMu5NormSq (F t) =
      (m * κ / 2) * invLap5Energy β (sourceOfF F t) := by
  have hmI := energy_balance_mI (hModel.1 t ht) hs hF_meas hF_int hF'_meas hbound_int hbound
    hdiff hFt_int hadv_int hlap_int hstr_int hΦ hfR hfZ hfRR hfZZ h1R h2R h1Z h2Z
    hzeroR htopR hbotZ htopZ huR huZ hb1R hb2R hb1Z hb2Z hbzeroR hbtopR hbbotZ hbtopZ
  have hΦZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ Φ t (r, z')) z := fun r hr z ↦
    ((hΦ (r, z) hr).differentiableAt (by norm_num)).comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) r z).differentiableAt
  have hFsqZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ F t (r, z') ^ 2) z := fun r hr z ↦
    (hfZ r hr z).pow 2
  have hI_eq : ∫ p, partialZ (Φ t) p * F t p ^ 2 ∂mu5 = -∫ p, Φ t p * sourceOfF F t p ∂mu5 :=
    integral_mu5_partialZ_mul hΦZ hFsqZ hstr_int hΦS_int hΦFbot hΦFtop
  have hpair := neg_integral_mu5_mul_eq_mul_invLap5Energy (hModel.2 t ht)
  rw [hmI, hI_eq, hpair]
  ring

end EnergyBalance

section NavierStokesScaling

/-- Navier--Stokes parabolic rescaling
`F_\lambda(t, r, z) = \lambda^2 F(\lambda^2 t, \lambda r, \lambda z)`. -/
def scaleNS (lam : ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  lam ^ 2 * F (lam ^ 2 * t) (lam * p.1, lam * p.2)

@[simp] theorem scaleNS_apply (lam : ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    scaleNS lam F t p = lam ^ 2 * F (lam ^ 2 * t) (lam * p.1, lam * p.2) := by rfl

private lemma deriv_const_mul_comp_mul_left (c lam : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun u ↦ c * g (lam * u)) x = c * lam * deriv g (lam * x) := by
  rw [deriv_const_mul_field, deriv_comp_mul_left lam g x, smul_eq_mul]
  ring

/-- Radial derivative scaling under Navier--Stokes rescaling. -/
theorem partialR_scaleNS (lam : ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    partialR (scaleNS lam F t) p =
      lam ^ 3 * partialR (F (lam ^ 2 * t)) (lam * p.1, lam * p.2) := by
  rw [partialR_def, partialR_def]
  have h := deriv_const_mul_comp_mul_left (lam ^ 2) lam (fun u ↦ F (lam ^ 2 * t) (u, lam * p.2)) p.1
  change deriv (fun r ↦ lam ^ 2 * F (lam ^ 2 * t) (lam * r, lam * p.2)) p.1 = _
  rw [h]
  ring

/-- Axial derivative scaling under Navier--Stokes rescaling. -/
theorem partialZ_scaleNS (lam : ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    partialZ (scaleNS lam F t) p =
      lam ^ 3 * partialZ (F (lam ^ 2 * t)) (lam * p.1, lam * p.2) := by
  rw [partialZ_def, partialZ_def]
  have h := deriv_const_mul_comp_mul_left (lam ^ 2) lam (fun u ↦ F (lam ^ 2 * t) (lam * p.1, u)) p.2
  change deriv (fun z ↦ lam ^ 2 * F (lam ^ 2 * t) (lam * p.1, lam * z)) p.2 = _
  rw [h]
  ring

/-- Pointwise squared meridional gradient scaling under Navier--Stokes rescaling. -/
theorem meridGradSq_scaleNS (lam : ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    meridGradSq (scaleNS lam F t) p =
      lam ^ 6 * meridGradSq (F (lam ^ 2 * t)) (lam * p.1, lam * p.2) := by
  rw [meridGradSq_def, meridGradSq_def, partialR_scaleNS, partialZ_scaleNS]
  ring

/-- **Viscous term scaling**: under Navier--Stokes rescaling with `\lambda > 0`,
`\|\nabla F_\lambda(t)\|_{L^2(d\mu_5)}^2 = \lambda \|\nabla F(\lambda^2 t)\|_{L^2(d\mu_5)}^2`. -/
theorem gradMu5NormSq_scaleNS {lam : ℝ} (hlam : 0 < lam) (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    gradMu5NormSq (scaleNS lam F t) = lam * gradMu5NormSq (F (lam ^ 2 * t)) := by
  rw [gradMu5NormSq_def, gradMu5NormSq_def]
  simp_rw [meridGradSq_scaleNS]
  rw [integral_const_mul, integral_mu5_comp_scale hlam]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp [hne]

/-- Pointwise scaling of the swirl source `S = \partial_z (F^2)` under Navier--Stokes rescaling:
`S_\lambda(t, r, z) = \lambda^5 S(\lambda^2 t, \lambda r, \lambda z)`. -/
theorem sourceOfF_scaleNS (lam : ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    sourceOfF (scaleNS lam F) t p =
      lam ^ 5 * sourceOfF F (lam ^ 2 * t) (lam * p.1, lam * p.2) := by
  rw [sourceOfF_def, sourceOfF_def, partialZ_def, partialZ_def]
  have hfun : (fun z ↦ scaleNS lam F t (p.1, z) ^ 2) =
      fun z ↦ lam ^ 4 * F (lam ^ 2 * t) (lam * p.1, lam * z) ^ 2 := by
    ext z
    simp only [scaleNS_apply]
    ring
  rw [hfun]
  have h := deriv_const_mul_comp_mul_left (lam ^ 4) lam
    (fun u ↦ F (lam ^ 2 * t) (lam * p.1, u) ^ 2) p.2
  rw [h]
  ring

/-- 5D Fourier transform of the rescaled swirl source:
`\widehat{S_\lambda}(\xi) = \widehat{S}(\lambda^{-1} \xi)` for `\lambda > 0`. -/
theorem fourierLift5_source_scaleNS {lam : ℝ} (hlam : 0 < lam) (F : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) (ξ : Vec5) :
    fourierLift5 (sourceOfF (scaleNS lam F) t) ξ =
      fourierLift5 (sourceOfF F (lam ^ 2 * t)) (lam⁻¹ • ξ) := by
  rw [fourierLift5_def, fourierLift5_def]
  let g : Vec5 → ℂ := fun y ↦ (lift5 (sourceOfF F (lam ^ 2 * t)) y : ℂ)
  have hfun : (fun x : Vec5 ↦ (lift5 (sourceOfF (scaleNS lam F) t) x : ℂ)) =
      fun x : Vec5 ↦ (lam ^ 5 : ℝ) • g (lam • x) := by
    ext x
    dsimp only [g]
    rw [lift5_apply, lift5_apply, sourceOfF_scaleNS, axi5Coords_smul hlam.le x, axi5Coords_apply,
      Complex.real_smul, Complex.ofReal_mul]
  rw [hfun]
  have hsmul : 𝓕 (fun x : Vec5 ↦ (lam ^ 5 : ℝ) • g (lam • x)) ξ =
      (lam ^ 5 : ℝ) • 𝓕 (fun x : Vec5 ↦ g (lam • x)) ξ := by
    simp only [Real.fourier_eq]
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_comm]
  rw [hsmul, TauCeti.fourier_comp_smul g lam ξ, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos hlam 5), smul_smul, mul_inv_cancel₀ (pow_pos hlam 5).ne', one_smul]

/-- **Response term scaling**: under Navier--Stokes rescaling with `\lambda > 0`,
`\|\mathcal{A}^{-\beta / 2} S_\lambda(t)\|_{L^2(d\mu_5)}^2 =
\lambda^{5 - 2\beta} \|\mathcal{A}^{-\beta / 2} S(\lambda^2 t)\|_{L^2(d\mu_5)}^2`. -/
theorem invLap5Energy_source_scaleNS {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    invLap5Energy β (sourceOfF (scaleNS lam F) t) =
      lam ^ (5 - 2 * β) * invLap5Energy β (sourceOfF F (lam ^ 2 * t)) := by
  rw [invLap5Energy_def, invLap5Energy_def]
  simp_rw [fourierLift5_source_scaleNS hlam]
  have hchg : ∫ ξ : Vec5, (2 * Real.pi * ‖ξ‖) ^ (-2 * β) *
        ‖fourierLift5 (sourceOfF F (lam ^ 2 * t)) (lam⁻¹ • ξ)‖ ^ 2 =
      lam ^ 5 * ∫ η : Vec5, (2 * Real.pi * ‖lam • η‖) ^ (-2 * β) *
        ‖fourierLift5 (sourceOfF F (lam ^ 2 * t)) η‖ ^ 2 := by
    have hc := Measure.integral_comp_inv_smul (volume : Measure Vec5)
      (fun η : Vec5 ↦ (2 * Real.pi * ‖lam • η‖) ^ (-2 * β) *
        ‖fourierLift5 (sourceOfF F (lam ^ 2 * t)) η‖ ^ 2) lam
    rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hlam 5), smul_eq_mul] at hc
    rw [← hc]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_inv_smul₀ hlam.ne']
  rw [hchg]
  have hnorm : ∀ η : Vec5,
      (2 * Real.pi * ‖lam • η‖) ^ (-2 * β) *
          ‖fourierLift5 (sourceOfF F (lam ^ 2 * t)) η‖ ^ 2 =
        lam ^ (-2 * β) * ((2 * Real.pi * ‖η‖) ^ (-2 * β) *
          ‖fourierLift5 (sourceOfF F (lam ^ 2 * t)) η‖ ^ 2) := fun η ↦ by
    rw [norm_smul, Real.norm_of_nonneg hlam.le,
      show 2 * Real.pi * (lam * ‖η‖) = lam * (2 * Real.pi * ‖η‖) by ring,
      Real.mul_rpow hlam.le (by positivity), mul_assoc]
  simp_rw [hnorm]
  rw [integral_const_mul]
  have hexp : lam ^ (5 : ℕ) * lam ^ (-2 * β) = lam ^ (5 - 2 * β) := by
    rw [← Real.rpow_natCast lam 5, ← Real.rpow_add hlam]
    congr 1
    norm_num
    ring
  calc sphere3Vol⁻¹ * (lam ^ 5 * (lam ^ (-2 * β) *
          ∫ η : Vec5, (2 * Real.pi * ‖η‖) ^ (-2 * β) *
            ‖fourierLift5 (sourceOfF F (lam ^ 2 * t)) η‖ ^ 2))
      = (lam ^ (5 : ℕ) * lam ^ (-2 * β)) * (sphere3Vol⁻¹ *
          ∫ η : Vec5, (2 * Real.pi * ‖η‖) ^ (-2 * β) *
            ‖fourierLift5 (sourceOfF F (lam ^ 2 * t)) η‖ ^ 2) := by ring
    _ = lam ^ (5 - 2 * β) * (sphere3Vol⁻¹ *
          ∫ η : Vec5, (2 * Real.pi * ‖η‖) ^ (-2 * β) *
            ‖fourierLift5 (sourceOfF F (lam ^ 2 * t)) η‖ ^ 2) := by rw [hexp]

/-- The instantaneous response is scale-critical relative to diffusion (`5 - 2\beta = 1`)
if and only if `\beta = 2`. -/
theorem isScaleCritical_iff_beta_eq_two (β : ℝ) : (5 : ℝ) - 2 * β = 1 ↔ β = 2 := by
  constructor <;> intro h <;> linarith

/-- The instantaneous response is supercritical relative to diffusion (`1 < 5 - 2\beta`)
if and only if `\beta < 2`. -/
theorem isScaleSupercritical_iff_beta_lt_two (β : ℝ) : (1 : ℝ) < 5 - 2 * β ↔ β < 2 := by
  constructor <;> intro h <;> linarith

/-- The instantaneous response is subcritical relative to diffusion (`5 - 2\beta < 1`)
if and only if `2 < \beta`. -/
theorem isScaleSubcritical_iff_beta_gt_two (β : ℝ) : (5 : ℝ) - 2 * β < 1 ↔ 2 < β := by
  constructor <;> intro h <;> linarith

/-- Zero-temporal-frequency frozen physical parameters `(m, \kappa, \beta) = (2, -\nu^{-1}, 2)`. -/
def frozenPhysicalParams (ν : ℝ) : ℝ × ℝ × ℝ := (2, -ν⁻¹, 2)

/-- Definitional formula for `frozenPhysicalParams`. -/
theorem frozenPhysicalParams_def (ν : ℝ) : frozenPhysicalParams ν = (2, -ν⁻¹, 2) := by rfl

/-- The frozen physical response contributes energy coefficient `m \kappa / 2 = -\nu^{-1}`. -/
theorem frozenPhysicalParams_energy_coeff (ν : ℝ) :
    let p := frozenPhysicalParams ν
    p.1 * p.2.1 / 2 = -ν⁻¹ := by
  simp only [frozenPhysicalParams_def]
  ring

/-- For positive viscosity `\nu > 0`, the frozen physical response is strictly dissipative. -/
theorem frozenPhysicalParams_dissipative {ν : ℝ} (hν : 0 < ν) :
    let p := frozenPhysicalParams ν
    p.1 * p.2.1 / 2 < 0 := by
  dsimp only
  rw [frozenPhysicalParams_energy_coeff]
  exact neg_lt_zero.mpr (inv_pos.mpr hν)

/-- The frozen physical elliptic depth `\beta = 2` is scale-critical. -/
theorem frozenPhysicalParams_scaleCritical (ν : ℝ) :
    (5 : ℝ) - 2 * (frozenPhysicalParams ν).2.2 = 1 := by
  simp only [frozenPhysicalParams_def]
  norm_num

/-- Physical-geometry pumping response parameters `(m, \kappa, \beta) = (2, 1, 2)` from the
Section 5 parameter summary table (`main.tex:740`). -/
def pumpingPhysicalParams : ℝ × ℝ × ℝ := (2, 1, 2)

/-- Definitional formula for `pumpingPhysicalParams`. -/
theorem pumpingPhysicalParams_def : pumpingPhysicalParams = (2, 1, 2) := by rfl

/-- The physical-geometry pumping response contributes energy coefficient `m \kappa / 2 = 1 > 0`.
-/
theorem pumpingPhysicalParams_pumping :
    let p := pumpingPhysicalParams
    p.1 * p.2.1 / 2 = 1 ∧ 0 < p.1 * p.2.1 / 2 := by
  simp only [pumpingPhysicalParams_def]
  norm_num

/-- The physical-geometry pumping response with `\beta = 2` is scale-critical. -/
theorem pumpingPhysicalParams_scaleCritical :
    (5 : ℝ) - 2 * pumpingPhysicalParams.2.2 = 1 := by
  simp only [pumpingPhysicalParams_def]
  norm_num

end NavierStokesScaling

section OneInversionAndAxialDiagnostic

/-- 5D-solenoidal one-inversion scalar model `(m, \kappa, \beta) = (4, 1, 1)`:
`\Delta_5 W = \partial_z (F^2)` and `F_t + b_4[W] \cdot \nabla F = \nu \Delta_5 F + 2 W_z F`. -/
def IsOld5DModel (ν : ℝ) (T : Set ℝ) (F W : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ T, ∀ p : ℝ × ℝ, 0 < p.1 →
    lap5 (W t) p = sourceOfF F t p ∧
    timeDeriv2D F t p + responseVelR (W t) p * partialR (F t) p +
        responseVelZ 4 (W t) p * partialZ (F t) p =
      ν * lap5 (F t) p + 2 * partialZ (W t) p * F t p

@[simp] theorem isOld5DModel_iff (ν : ℝ) (T : Set ℝ) (F W : ℝ → ℝ × ℝ → ℝ) :
    IsOld5DModel ν T F W ↔
      ∀ t ∈ T, ∀ p : ℝ × ℝ, 0 < p.1 →
        lap5 (W t) p = sourceOfF F t p ∧
        timeDeriv2D F t p + responseVelR (W t) p * partialR (F t) p +
            responseVelZ 4 (W t) p * partialZ (F t) p =
          ν * lap5 (F t) p + 2 * partialZ (W t) p * F t p := by rfl

/-- **Energy identity for the 5D-solenoidal one-inversion model**: every smooth decaying solution
satisfies `\frac{1}{2} \frac{d}{dt} \|F\|_{L^2(d\mu_5)}^2 + \nu \|\nabla F\|_{L^2(d\mu_5)}^2 =
2 \|\nabla W\|_{L^2(d\mu_5)}^2`. -/
theorem energy_balance_of_isOld5DModel {ν t : ℝ} {T : Set ℝ} {F W : ℝ → ℝ × ℝ → ℝ} {s : Set ℝ}
    (hOld : IsOld5DModel ν T F W) (ht : t ∈ T)
    (hs : s ∈ 𝓝 t)
    (hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun p ↦ F τ p ^ 2) mu5)
    (hF_int : Integrable (fun p ↦ F t p ^ 2) mu5)
    (hF'_meas : AEStronglyMeasurable (fun p ↦ 2 * F t p * timeDeriv2D F t p) mu5)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound mu5)
    (hbound : ∀ᵐ p ∂mu5, ∀ τ ∈ s, ‖2 * F τ p * timeDeriv2D F τ p‖ ≤ bound p)
    (hdiff : ∀ᵐ p ∂mu5, ∀ τ ∈ s, DifferentiableAt ℝ (fun u ↦ F u p) τ)
    (hFt_int : Integrable (fun p ↦ F t p * timeDeriv2D F t p) mu5)
    (hadv_int : Integrable (fun p ↦
      F t p * (responseVelR (W t) p * partialR (F t) p +
        responseVelZ 4 (W t) p * partialZ (F t) p)) mu5)
    (hlap_int : Integrable (fun p ↦ F t p * lap5 (F t) p) mu5)
    (hstr_int : Integrable (fun p ↦ partialZ (W t) p * F t p ^ 2) mu5)
    (hWS_int : Integrable (fun p ↦ W t p * sourceOfF F t p) mu5)
    (hW : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 (W t) p)
    (hfR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ F t (r', z)) r)
    (hfZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ F t (r, z')) z)
    (hfRR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ partialR (F t) (r', z)) r)
    (hfZZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ partialZ (F t) (r, z')) z)
    (h1R : Integrable (fun p ↦ partialR (F t) p ^ 2) mu5)
    (h2R : Integrable (fun p ↦ (partialRR (F t) p + (3 / p.1) * partialR (F t) p) * F t p) mu5)
    (h1Z : Integrable (fun p ↦ partialZ (F t) p ^ 2) mu5)
    (h2Z : Integrable (fun p ↦ partialZZ (F t) p * F t p) mu5)
    (hzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (F t) (r, z) * F t (r, z)) (𝓝[>] 0) (𝓝 0))
    (htopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (F t) (r, z) * F t (r, z)) atTop (𝓝 0))
    (hbotZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (F t) (r, z) * F t (r, z)) atBot (𝓝 0))
    (htopZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (F t) (r, z) * F t (r, z)) atTop (𝓝 0))
    (huR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ responseVelR (W t) (r', z)) r)
    (huZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ responseVelZ 4 (W t) (r, z')) z)
    (hb1R : Integrable (fun p ↦ responseVelR (W t) p * partialR (fun q ↦ F t q ^ 2) p) mu5)
    (hb2R : Integrable (fun p ↦
      (partialR (responseVelR (W t)) p + (3 / p.1) * responseVelR (W t) p) * F t p ^ 2) mu5)
    (hb1Z : Integrable (fun p ↦ responseVelZ 4 (W t) p * partialZ (fun q ↦ F t q ^ 2) p) mu5)
    (hb2Z : Integrable (fun p ↦ partialZ (responseVelZ 4 (W t)) p * F t p ^ 2) mu5)
    (hbzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * responseVelR (W t) (r, z) * F t (r, z) ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hbtopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * responseVelR (W t) (r, z) * F t (r, z) ^ 2)
      atTop (𝓝 0))
    (hbbotZ : ∀ r > 0, Tendsto (fun z ↦ responseVelZ 4 (W t) (r, z) * F t (r, z) ^ 2)
      atBot (𝓝 0))
    (hbtopZ : ∀ r > 0, Tendsto (fun z ↦ responseVelZ 4 (W t) (r, z) * F t (r, z) ^ 2)
      atTop (𝓝 0))
    (hWFbot : ∀ r > 0, Tendsto (fun z ↦ W t (r, z) * F t (r, z) ^ 2) atBot (𝓝 0))
    (hWFtop : ∀ r > 0, Tendsto (fun z ↦ W t (r, z) * F t (r, z) ^ 2) atTop (𝓝 0))
    (hWRR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ partialR (W t) (r', z)) r)
    (hWZZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ partialZ (W t) (r, z')) z)
    (hW1R : Integrable (fun p ↦ partialR (W t) p ^ 2) mu5)
    (hW2R : Integrable (fun p ↦ (partialRR (W t) p + (3 / p.1) * partialR (W t) p) * W t p) mu5)
    (hW1Z : Integrable (fun p ↦ partialZ (W t) p ^ 2) mu5)
    (hW2Z : Integrable (fun p ↦ partialZZ (W t) p * W t p) mu5)
    (hWzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (W t) (r, z) * W t (r, z)) (𝓝[>] 0) (𝓝 0))
    (hWtopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR (W t) (r, z) * W t (r, z)) atTop (𝓝 0))
    (hWbotZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (W t) (r, z) * W t (r, z)) atBot (𝓝 0))
    (hWtopZ : ∀ r > 0, Tendsto (fun z ↦ partialZ (W t) (r, z) * W t (r, z)) atTop (𝓝 0)) :
    (1 / 2) * deriv (fun τ ↦ l2Mu5NormSq (F τ)) t + ν * gradMu5NormSq (F t) =
      2 * gradMu5NormSq (W t) := by
  have hmI := energy_balance_mI (m := 4) (fun p hp ↦ (hOld t ht p hp).2) hs hF_meas hF_int
    hF'_meas hbound_int hbound hdiff hFt_int hadv_int hlap_int hstr_int hW hfR hfZ hfRR hfZZ
    h1R h2R h1Z h2Z hzeroR htopR hbotZ htopZ huR huZ hb1R hb2R hb1Z hb2Z
    hbzeroR hbtopR hbbotZ hbtopZ
  have hWR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ W t (r', z)) r := fun z r hr ↦
    ((hW (r, z) hr).differentiableAt (by norm_num)).comp r
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) r z).differentiableAt
  have hWZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ W t (r, z')) z := fun r hr z ↦
    ((hW (r, z) hr).differentiableAt (by norm_num)).comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) r z).differentiableAt
  have hFsqZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ F t (r, z') ^ 2) z := fun r hr z ↦
    (hfZ r hr z).pow 2
  have hI_eq : ∫ p, partialZ (W t) p * F t p ^ 2 ∂mu5 = -∫ p, W t p * sourceOfF F t p ∂mu5 :=
    integral_mu5_partialZ_mul hWZ hFsqZ hstr_int hWS_int hWFbot hWFtop
  have hWS_ae : (fun p ↦ W t p * sourceOfF F t p) =ᵐ[mu5] fun p ↦ W t p * lap5 (W t) p := by
    filter_upwards [ae_mu5_fst_pos] with p hp
    rw [(hOld t ht p hp).1]
  have hWlap := integral_mu5_self_mul_lap5 hWR hWZ hWRR hWZZ hW1R hW2R hW1Z hW2Z
    hWzeroR hWtopR hWbotZ hWtopZ
  rw [hmI, hI_eq, integral_congr_ae hWS_ae, hWlap]
  ring

/-- Navier--Stokes compatible rescaling of the one-inversion potential `W`:
`W_\lambda(t, r, z) = \lambda^3 W(\lambda^2 t, \lambda r, \lambda z)`. -/
def scaleOldW (lam : ℝ) (W : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  lam ^ 3 * W (lam ^ 2 * t) (lam * p.1, lam * p.2)

@[simp] theorem scaleOldW_apply (lam : ℝ) (W : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    scaleOldW lam W t p = lam ^ 3 * W (lam ^ 2 * t) (lam * p.1, lam * p.2) := by rfl

private lemma partialR_scaleOldW (lam : ℝ) (W : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    partialR (scaleOldW lam W t) p =
      lam ^ 4 * partialR (W (lam ^ 2 * t)) (lam * p.1, lam * p.2) := by
  rw [partialR_def, partialR_def]
  have h := deriv_const_mul_comp_mul_left (lam ^ 3) lam (fun u ↦ W (lam ^ 2 * t) (u, lam * p.2)) p.1
  change deriv (fun r ↦ lam ^ 3 * W (lam ^ 2 * t) (lam * r, lam * p.2)) p.1 = _
  rw [h]
  ring

private lemma partialZ_scaleOldW (lam : ℝ) (W : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    partialZ (scaleOldW lam W t) p =
      lam ^ 4 * partialZ (W (lam ^ 2 * t)) (lam * p.1, lam * p.2) := by
  rw [partialZ_def, partialZ_def]
  have h := deriv_const_mul_comp_mul_left (lam ^ 3) lam (fun u ↦ W (lam ^ 2 * t) (lam * p.1, u)) p.2
  change deriv (fun z ↦ lam ^ 3 * W (lam ^ 2 * t) (lam * p.1, lam * z)) p.2 = _
  rw [h]
  ring

/-- Pointwise 5D Laplacian scaling of `scaleOldW`. -/
theorem lap5_scaleOldW {lam : ℝ} (hlam : 0 < lam) (W : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    lap5 (scaleOldW lam W t) p =
      lam ^ 5 * lap5 (W (lam ^ 2 * t)) (lam * p.1, lam * p.2) := by
  have hRR : partialRR (scaleOldW lam W t) p =
      lam ^ 5 * partialRR (W (lam ^ 2 * t)) (lam * p.1, lam * p.2) := by
    rw [partialRR_def, partialRR_def, partialR_def, partialR_def]
    have hfun : (fun r ↦ partialR (scaleOldW lam W t) (r, p.2)) =
        fun r ↦ lam ^ 4 * partialR (W (lam ^ 2 * t)) (lam * r, lam * p.2) :=
      funext fun r ↦ partialR_scaleOldW lam W t (r, p.2)
    rw [hfun]
    have h := deriv_const_mul_comp_mul_left (lam ^ 4) lam
      (fun u ↦ partialR (W (lam ^ 2 * t)) (u, lam * p.2)) p.1
    rw [h]
    ring
  have hZZ : partialZZ (scaleOldW lam W t) p =
      lam ^ 5 * partialZZ (W (lam ^ 2 * t)) (lam * p.1, lam * p.2) := by
    rw [partialZZ_def, partialZZ_def, partialZ_def, partialZ_def]
    have hfun : (fun z ↦ partialZ (scaleOldW lam W t) (p.1, z)) =
        fun z ↦ lam ^ 4 * partialZ (W (lam ^ 2 * t)) (lam * p.1, lam * z) :=
      funext fun z ↦ partialZ_scaleOldW lam W t (p.1, z)
    rw [hfun]
    have h := deriv_const_mul_comp_mul_left (lam ^ 4) lam
      (fun u ↦ partialZ (W (lam ^ 2 * t)) (lam * p.1, u)) p.2
    rw [h]
    ring
  rw [lap5_def, lap5_def, hRR, partialR_scaleOldW, hZZ]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp [hne]

/-- The rescaled potential `scaleOldW lam W` solves `\Delta_5 W_\lambda = \partial_z (F_\lambda^2)`
whenever `\Delta_5 W = \partial_z (F^2)` at the rescaled point. -/
theorem lap5_scaleOldW_eq_sourceOfF_scaleNS {lam : ℝ} (hlam : 0 < lam)
    {F W : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {p : ℝ × ℝ}
    (hW : lap5 (W (lam ^ 2 * t)) (lam * p.1, lam * p.2) =
      sourceOfF F (lam ^ 2 * t) (lam * p.1, lam * p.2)) :
    lap5 (scaleOldW lam W t) p = sourceOfF (scaleNS lam F) t p := by
  rw [lap5_scaleOldW hlam, hW, sourceOfF_scaleNS]

/-- **One-inversion production scaling**: under Navier--Stokes rescaling with `\lambda > 0`, the
production term `2 \|\nabla W_\lambda(t)\|_{L^2(d\mu_5)}^2` scales as `\lambda^3` (matching
`\beta = 1` in the response family), while the viscous term scales as `\lambda`. -/
theorem gradMu5NormSq_oldW_scaleNS {lam : ℝ} (hlam : 0 < lam) (W : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    2 * gradMu5NormSq (scaleOldW lam W t) =
      lam ^ 3 * (2 * gradMu5NormSq (W (lam ^ 2 * t))) := by
  have hgrad : ∀ p : ℝ × ℝ, meridGradSq (scaleOldW lam W t) p =
      lam ^ 8 * meridGradSq (W (lam ^ 2 * t)) (lam * p.1, lam * p.2) := fun p ↦ by
    rw [meridGradSq_def, meridGradSq_def, partialR_scaleOldW, partialZ_scaleOldW]
    ring
  rw [gradMu5NormSq_def, gradMu5NormSq_def]
  simp_rw [hgrad]
  rw [integral_const_mul, integral_mu5_comp_scale hlam]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp [hne]

/-- One-dimensional axial diagnostic system obtained by restricting the 5D-solenoidal
one-inversion model to transverse-independent profiles:
`f_t + 4 w f_z = \nu f_{zz} + 2 f^3`, `w_z = f^2`, `w(t, 0) = 0`. -/
def IsAxialDiagnosticModel (ν : ℝ) (T : Set ℝ) (f w : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ T, ∀ z : ℝ,
    timeDeriv f t z + 4 * w t z * spaceDeriv f t z =
      ν * spaceDeriv2 f t z + 2 * f t z ^ 3 ∧
    spaceDeriv w t z = f t z ^ 2) ∧
  ∀ t ∈ T, w t 0 = 0

@[simp] theorem isAxialDiagnosticModel_iff (ν : ℝ) (T : Set ℝ) (f w : ℝ → ℝ → ℝ) :
    IsAxialDiagnosticModel ν T f w ↔
      (∀ t ∈ T, ∀ z : ℝ,
        timeDeriv f t z + 4 * w t z * spaceDeriv f t z =
          ν * spaceDeriv2 f t z + 2 * f t z ^ 3 ∧
        spaceDeriv w t z = f t z ^ 2) ∧
      ∀ t ∈ T, w t 0 = 0 := by rfl

/-- A transverse-independent decaying solution `(F(t, r, z), W(t, r, z)) = (f(t, z), w(t, z))`
of the 5D-solenoidal one-inversion model with `w(t, 0) = 0` solves the 1D axial diagnostic
system. -/
theorem isAxialDiagnosticModel_of_transverse_independent {ν : ℝ} {T : Set ℝ}
    {f w : ℝ → ℝ → ℝ}
    (hOld : IsOld5DModel ν T (fun t p ↦ f t p.2) (fun t p ↦ w t p.2))
    (hf_diff : ∀ t ∈ T, Differentiable ℝ (f t))
    (hwz_diff : ∀ t ∈ T, Differentiable ℝ (spaceDeriv w t))
    (hf_decay : ∀ t ∈ T, Tendsto (f t) atTop (𝓝 0))
    (hwz_decay : ∀ t ∈ T, Tendsto (spaceDeriv w t) atTop (𝓝 0))
    (hw0 : ∀ t ∈ T, w t 0 = 0) :
    IsAxialDiagnosticModel ν T f w := by
  refine ⟨fun t ht z ↦ ?_, hw0⟩
  have hWZ : ∀ y : ℝ, spaceDeriv w t y = f t y ^ 2 := by
    let h : ℝ → ℝ := fun y ↦ spaceDeriv w t y - f t y ^ 2
    have hderiv0 : ∀ y : ℝ, deriv h y = 0 := fun y ↦ by
      have hlap := (hOld t ht (1, y) one_pos).1
      rw [lap5_def, sourceOfF_def] at hlap
      have hWR : partialR (fun p : ℝ × ℝ ↦ w t p.2) (1, y) = 0 := by
        rw [partialR_def]
        exact deriv_const 1 (w t y)
      have hWRR : partialRR (fun p : ℝ × ℝ ↦ w t p.2) (1, y) = 0 := by
        rw [partialRR_def, partialR_def]
        have hconst : (fun r : ℝ ↦ partialR (fun p : ℝ × ℝ ↦ w t p.2) (r, y)) = fun _ ↦ 0 := by
          ext r
          rw [partialR_def]
          exact deriv_const r (w t y)
        rw [hconst]
        exact deriv_const 1 0
      have hWZZ : partialZZ (fun p : ℝ × ℝ ↦ w t p.2) (1, y) = deriv (spaceDeriv w t) y := by
        rw [partialZZ_def, partialZ_def]
        congr 1
        ext u
        rw [partialZ_def, spaceDeriv_def]
      have hS : partialZ (fun q : ℝ × ℝ ↦ f t q.2 ^ 2) (1, y) = deriv (fun u ↦ f t u ^ 2) y := by
        rw [partialZ_def]
      rw [hWR, hWRR, hWZZ, hS] at hlap
      have hsub : deriv h y = deriv (spaceDeriv w t) y - deriv (fun u ↦ f t u ^ 2) y :=
        deriv_sub (hwz_diff t ht y) ((hf_diff t ht y).pow 2)
      rw [hsub]
      linarith
    have hconst : ∀ y : ℝ, h y = h 0 := fun y ↦
      is_const_of_deriv_eq_zero ((hwz_diff t ht).sub ((hf_diff t ht).pow 2)) hderiv0 y 0
    have htend : Tendsto h atTop (𝓝 0) := by
      have hsq : Tendsto (fun y ↦ f t y ^ 2) atTop (𝓝 (0 ^ 2)) := (hf_decay t ht).pow 2
      simpa [h] using (hwz_decay t ht).sub hsq
    have h0 : h 0 = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun y ↦ (hconst y).symm) htend
    intro y
    have hy : h y = 0 := (hconst y).trans h0
    dsimp only [h] at hy
    linarith
  have hpde := (hOld t ht (1, z) one_pos).2
  have hFR : partialR (fun p : ℝ × ℝ ↦ f t p.2) (1, z) = 0 := by
    rw [partialR_def]
    exact deriv_const 1 (f t z)
  have hFRR : partialRR (fun p : ℝ × ℝ ↦ f t p.2) (1, z) = 0 := by
    rw [partialRR_def, partialR_def]
    have hconst : (fun r : ℝ ↦ partialR (fun p : ℝ × ℝ ↦ f t p.2) (r, z)) = fun _ ↦ 0 := by
      ext r
      rw [partialR_def]
      exact deriv_const r (f t z)
    rw [hconst]
    exact deriv_const 1 0
  have hWR : partialR (fun p : ℝ × ℝ ↦ w t p.2) (1, z) = 0 := by
    rw [partialR_def]
    exact deriv_const 1 (w t z)
  have hFt : timeDeriv2D (fun s p ↦ f s p.2) t (1, z) = timeDeriv f t z := by
    rw [timeDeriv2D_def, timeDeriv_def]
  have hFZ : partialZ (fun p : ℝ × ℝ ↦ f t p.2) (1, z) = spaceDeriv f t z := by
    rw [partialZ_def, spaceDeriv_def]
  have hWZ1 : partialZ (fun p : ℝ × ℝ ↦ w t p.2) (1, z) = spaceDeriv w t z := by
    rw [partialZ_def, spaceDeriv_def]
  have hFZZ : partialZZ (fun p : ℝ × ℝ ↦ f t p.2) (1, z) = spaceDeriv2 f t z := by
    rw [partialZZ_def, partialZ_def, spaceDeriv2_def]
    congr 1
    ext u
    rw [partialZ_def]
  rw [responseVelR_apply, responseVelZ_apply, lap5_def,
    hFt, hFR, hFRR, hWR, hFZ, hWZ1, hFZZ, hWZ z] at hpde
  refine ⟨?_, hWZ z⟩
  linarith

/-- **Axial Fujita-type supersolution inequality**: for an even smooth solution `f` of the
1D axial diagnostic model that is nonincreasing on `(0, \infty)`, we have `w(t, z) \ge 0` for
`z \ge 0`, and `f_t - \nu f_{zz} = 2 f^3 - 4 w f_z \ge 2 f^3` everywhere on `ℝ`. -/
theorem axialDiagnostic_supersolution {ν t : ℝ} {T : Set ℝ} {f w : ℝ → ℝ → ℝ}
    (hAx : IsAxialDiagnosticModel ν T f w) (ht : t ∈ T)
    (hf_diff : Differentiable ℝ (f t))
    (hw_diff : Differentiable ℝ (w t))
    (hf_even : ∀ z, f t (-z) = f t z)
    (hf_anti : AntitoneOn (f t) (Ioi 0)) :
    (∀ z, 0 ≤ z → 0 ≤ w t z) ∧
      (∀ z, timeDeriv f t z - ν * spaceDeriv2 f t z =
        2 * f t z ^ 3 - 4 * w t z * spaceDeriv f t z) ∧
      (∀ z, 2 * f t z ^ 3 ≤ timeDeriv f t z - ν * spaceDeriv2 f t z) := by
  have hw_mono : Monotone (w t) := monotone_of_deriv_nonneg hw_diff fun z ↦ by
    have h := (hAx.1 t ht z).2
    rw [spaceDeriv_def] at h
    rw [h]
    exact sq_nonneg _
  have hw0 : w t 0 = 0 := hAx.2 t ht
  have hw_nonneg : ∀ z, 0 ≤ z → 0 ≤ w t z := fun z hz ↦ hw0 ▸ hw_mono hz
  have hw_nonpos : ∀ z, z ≤ 0 → w t z ≤ 0 := fun z hz ↦ hw0 ▸ hw_mono hz
  have hf'_pos : ∀ z, 0 < z → spaceDeriv f t z ≤ 0 := fun z hz ↦ by
    rw [spaceDeriv_def]
    have htend : Tendsto (fun h : ℝ ↦ h⁻¹ • (f t (z + h) - f t z))
        (𝓝[>] 0) (𝓝 (deriv (f t) z)) :=
      (hf_diff z).hasDerivAt.tendsto_slope_zero_right
    have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (f t (z + h) - f t z) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh'.le)
        (sub_nonpos.mpr (hf_anti hz (Set.mem_Ioi.mpr (by linarith)) (by linarith)))
    exact le_of_tendsto htend hle
  have hf'_odd : ∀ z, spaceDeriv f t (-z) = -spaceDeriv f t z := fun z ↦ by
    rw [spaceDeriv_def, spaceDeriv_def]
    have hcomp : HasDerivAt (f t ∘ Neg.neg) (-deriv (f t) (-z)) z := by
      simpa using (hf_diff (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have heq : f t ∘ Neg.neg = f t := funext hf_even
    rw [heq] at hcomp
    linarith [hcomp.deriv]
  have hprod : ∀ z, w t z * spaceDeriv f t z ≤ 0 := fun z ↦ by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hfz : 0 ≤ spaceDeriv f t z := by
        have hpos := hf'_pos (-z) (neg_pos.mpr hz)
        have hodd := hf'_odd z
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg (hw_nonpos z hz.le) hfz
    · rw [hw0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hw_nonneg z hz.le) (hf'_pos z hz)
  refine ⟨hw_nonneg, fun z ↦ ?_, fun z ↦ ?_⟩
  · linarith [(hAx.1 t ht z).1]
  · linarith [(hAx.1 t ht z).1, hprod z]

end OneInversionAndAxialDiagnostic

end Papers.arxiv_2604_09949

end
