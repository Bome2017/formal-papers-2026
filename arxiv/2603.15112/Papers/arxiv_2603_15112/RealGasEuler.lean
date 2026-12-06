module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Generalized Tadmor Conditions and Structure-Preserving
   Numerical Fluxes for the Compressible Flow of Real Gases", arXiv:2603.15112 (v1),
   https://arxiv.org/abs/2603.15112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15112.Defs
public import Papers.arxiv_2603_15112.DifferentialCompatibility
public import Papers.arxiv_2603_15112.HelmholtzThermodynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Real-Gas Compressible Euler Equations and Secondary Structures

Formalization of Section 4.1 of `arXiv:2603.15112v1` under standard Lean axioms: real-gas
compressible Euler flux, kinetic energy as a non-conservative secondary structure, and real-gas
mathematical entropy via Helmholtz thermodynamics and the Gibbs differential identity.

## Main declarations

- `realGasEulerFlux`, `realGasEulerFlux_idealGas_eq_eulerFlux`: real-gas Euler flux.
- `kineticEnergyFlux`, `kineticEnergyResidual`, `kineticEnergySecondaryStructure`,
  `kineticEnergy_balance_law`: kinetic energy secondary structure.
- `realGasEntropy`, `realGasEntropyFlux`, `realGasEntropyVar`, `realGasEntropyResidual`,
  `hasFDerivAt_realGasEntropy`, `gradient_realGasEntropy`, `realGasEntropy_fluxResidual_eq`,
  `realGasEntropy_primal_compat`, `realGasEntropy_conservation_law`: real-gas entropy.

## Source correspondence

- `shortened_sections/fluxes.tex`: Section 4.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15112

open NumericalAnalysis.SummationByParts
open scoped InnerProductSpace Topology

/-! ### 1. Real-Gas Euler Flux and Velocity Regularity -/

/-- Compressible Euler flux `f^i(u) = [m_i, v_i(u) m + p(u) e_i, v_i(u) (E + p(u))]` for an
arbitrary thermodynamic pressure function `p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ`. -/
def realGasEulerFlux {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 2)) :=
  consVec (consMomentum u i)
    (consVelocity u i • consMomentum u + p u • EuclideanSpace.single i 1)
    (consVelocity u i * (consTotalEnergy u + p u))

/-- Evaluation formula for `realGasEulerFlux`. -/
theorem realGasEulerFlux_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    realGasEulerFlux p i u =
      consVec (consMomentum u i)
        (consVelocity u i • consMomentum u + p u • EuclideanSpace.single i 1)
        (consVelocity u i * (consTotalEnergy u + p u)) := by rfl

/-- Mass density component of `realGasEulerFlux`. -/
@[simp, grind =]
theorem realGasEulerFlux_density {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consDensity (realGasEulerFlux p i u) = consMomentum u i := by
  rw [realGasEulerFlux_apply, consDensity_consVec]

/-- Momentum component of `realGasEulerFlux`. -/
@[simp, grind =]
theorem realGasEulerFlux_momentum {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consMomentum (realGasEulerFlux p i u) =
      consVelocity u i • consMomentum u + p u • EuclideanSpace.single i 1 := by
  rw [realGasEulerFlux_apply, consMomentum_consVec]

/-- Total-energy component of `realGasEulerFlux`. -/
@[simp, grind =]
theorem realGasEulerFlux_totalEnergy {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consTotalEnergy (realGasEulerFlux p i u) = consVelocity u i * (consTotalEnergy u + p u) := by
  rw [realGasEulerFlux_apply, consTotalEnergy_consVec]

/-- Bridge between `realGasEulerFlux` with ideal-gas pressure and upstream
`CompressibleEuler.eulerFlux`. -/
theorem realGasEulerFlux_idealGas_eq_eulerFlux {d : ℕ} (γ : ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    realGasEulerFlux (fun w ↦ CompressibleEuler.eulerPressureOfCons γ ((consEquiv d).symm w)) i u =
      consEquiv d (CompressibleEuler.eulerFlux γ i ((consEquiv d).symm u)) := by
  apply (consEquiv d).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [← consDensity_def, realGasEulerFlux_density, CompressibleEuler.eulerFlux_fst,
      consMomentum_def]
  · rw [← consMomentum_def, realGasEulerFlux_momentum, CompressibleEuler.eulerFlux_momentum,
      consVelocity_def, CompressibleEuler.velocityOfCons_apply, consMomentum_def]
  · rw [← consTotalEnergy_def, realGasEulerFlux_totalEnergy, CompressibleEuler.eulerFlux_energy,
      consTotalEnergy_def, consVelocity_def, CompressibleEuler.velocityOfCons_apply, mul_comm]

theorem inner_single_right_eq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) (c : ℝ) :
    ⟪v, c • EuclideanSpace.single i (1 : ℝ)⟫_ℝ = c * v i := by
  rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

private lemma hasFDerivAt_consVelocity {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : consDensity u ≠ 0) :
    HasFDerivAt consVelocity
      ((consDensity u)⁻¹ • ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).comp
            (consEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap)) -
          (innerSL ℝ (consVec 1 0 0)).smulRight
            ((consDensity u)⁻¹ ^ 2 • consMomentum u)) u := by
  have hfun : (consVelocity (d := d)) = fun w ↦ (consDensity w)⁻¹ • consMomentum w :=
    funext fun w ↦ consVelocity_eq_inv_smul w
  rw [hfun]
  have hinv : HasFDerivAt (fun w ↦ (consDensity w)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((consDensity u) ^ 2)⁻¹)).comp
        (innerSL ℝ (consVec (d := d) 1 0 0))) u :=
    (hasFDerivAt_inv hρ).comp u (hasFDerivAt_consDensity u)
  have hsmul := hinv.smul (hasFDerivAt_consMomentum u)
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun δu ↦ ?_)
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.toSpanSingleton_apply, add_apply]
  rw [smul_eq_mul, mul_neg, neg_smul, inv_pow, ← sub_eq_add_neg, smul_smul, mul_comm,
    ← smul_smul]

private lemma hasFDerivAt_consVelocity_comp {d : ℕ} (i : Fin d)
    {u : EuclideanSpace ℝ (Fin (d + 2))} (hρ : consDensity u ≠ 0) :
    HasFDerivAt (fun w ↦ consVelocity w i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        ((consDensity u)⁻¹ • ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).comp
            (consEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap)) -
          (innerSL ℝ (consVec 1 0 0)).smulRight
            ((consDensity u)⁻¹ ^ 2 • consMomentum u))) u :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp u (hasFDerivAt_consVelocity hρ)

private lemma fderiv_consVelocity_apply {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : consDensity u ≠ 0) (δu : EuclideanSpace ℝ (Fin (d + 2))) :
    fderiv ℝ consVelocity u δu =
      (consDensity u)⁻¹ • consMomentum δu -
        (consDensity δu / consDensity u) • consVelocity u := by
  rw [(hasFDerivAt_consVelocity hρ).fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_eq_cons_components, consDensity_consVec, consMomentum_consVec,
    consTotalEnergy_consVec, inner_zero_left, add_zero]
  change (consDensity u)⁻¹ • ((consEquiv d).symm δu).2.1 - _ = _
  rw [← consMomentum_def, smul_smul, consVelocity_eq_inv_smul, smul_smul, pow_two,
    div_eq_mul_inv]
  congr 2; ring

/-- `C¹` regularity of `consVelocity` at any state with nonzero density. -/
theorem contDiffAt_consVelocity {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : consDensity u ≠ 0) : ContDiffAt ℝ 1 (consVelocity (d := d)) u := by
  have hfun : (consVelocity (d := d)) = fun w ↦ (consDensity w)⁻¹ • consMomentum w :=
    funext fun w ↦ consVelocity_eq_inv_smul w
  rw [hfun]
  exact ((contDiff_consDensity.contDiffAt.of_le le_top).inv hρ).smul
    (contDiff_consMomentum.contDiffAt.of_le le_top)

/-- `C¹` regularity of `realGasEulerFlux p i` on open `U` with nonzero density and `C¹` `p`. -/
theorem contDiffOn_realGasEulerFlux {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hU : IsOpen U)
    (hρ : ∀ u ∈ U, consDensity u ≠ 0) {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hp : ContDiffOn ℝ 1 p U) (i : Fin d) :
    ContDiffOn ℝ 1 (realGasEulerFlux p i) U := by
  intro u hu
  have hpAt : ContDiffAt ℝ 1 p u := hp.contDiffAt (hU.mem_nhds hu)
  have hρu : consDensity u ≠ 0 := hρ u hu
  have hvelAt : ContDiffAt ℝ 1 (consVelocity (d := d)) u := contDiffAt_consVelocity hρu
  have hvelCompAt : ContDiffAt ℝ 1 (fun w ↦ consVelocity w i) u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.of_le le_top).comp u hvelAt
  have hmAt : ContDiffAt ℝ 1 (consMomentum (d := d)) u :=
    contDiff_consMomentum.contDiffAt.of_le le_top
  have hEAt : ContDiffAt ℝ 1 (consTotalEnergy (d := d)) u :=
    contDiff_consTotalEnergy.contDiffAt.of_le le_top
  have hfun : realGasEulerFlux p i = fun w ↦
      consEquiv d (consMomentum w i,
        consVelocity w i • consMomentum w + p w • EuclideanSpace.single i 1,
        consVelocity w i * (consTotalEnergy w + p w)) :=
    funext fun w ↦ by rw [realGasEulerFlux_apply, consVec_def]
  rw [hfun]
  refine ((consEquiv d).toContinuousLinearEquiv.contDiff.contDiffAt.of_le le_top |>.comp u ?_
    ).contDiffWithinAt
  have h1 : ContDiffAt ℝ 1 (fun w ↦ consMomentum w i) u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.of_le le_top).comp u hmAt
  have h2 : ContDiffAt ℝ 1 (fun w ↦ consVelocity w i • consMomentum w +
      p w • EuclideanSpace.single i (1 : ℝ)) u :=
    (hvelCompAt.smul hmAt).add (hpAt.smul contDiffAt_const)
  have h3 : ContDiffAt ℝ 1 (fun w ↦ consVelocity w i * (consTotalEnergy w + p w)) u :=
    hvelCompAt.mul (hEAt.add hpAt)
  exact h1.prodMk (h2.prodMk h3)

/-! ### 2. Kinetic Energy Secondary Structure -/

/-- Conservative kinetic-energy flux `F_k^i(u) = k(u) v_i(u)`. -/
def kineticEnergyFlux {d : ℕ} (i : Fin d) (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  consKineticEnergy u * consVelocity u i

/-- Evaluation formula for `kineticEnergyFlux`. -/
@[simp, grind =]
theorem kineticEnergyFlux_apply {d : ℕ} (i : Fin d) (u : EuclideanSpace ℝ (Fin (d + 2))) :
    kineticEnergyFlux i u = consKineticEnergy u * consVelocity u i := by rfl

/-- Kinetic-energy flux residual `ψ_k^i(u) = p(u) v_i(u)`. -/
def kineticEnergyResidual {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  p u * consVelocity u i

/-- Evaluation formula for `kineticEnergyResidual`. -/
@[simp, grind =]
theorem kineticEnergyResidual_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    kineticEnergyResidual p i u = p u * consVelocity u i := by rfl

private lemma contDiffOn_kineticEnergyFlux {d : ℕ} (i : Fin d) :
    ContDiffOn ℝ 1 (kineticEnergyFlux i) {u | consDensity u ≠ 0} := fun u hu ↦ by
  have hfun : kineticEnergyFlux i = fun w ↦ consKineticEnergy w * consVelocity w i :=
    funext fun w ↦ kineticEnergyFlux_apply i w
  rw [hfun]
  have hk := (contDiffOn_consKineticEnergy.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
    ((isOpen_ne.preimage contDiff_consDensity.continuous).mem_nhds hu)
  have hv := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.of_le le_top).comp u
    (contDiffAt_consVelocity hu)
  exact (hk.mul hv).contDiffWithinAt

/-- Explicit formula for the flux residual `ψ_k^i(u) = p(u) v_i(u)` of kinetic energy. -/
theorem kineticEnergy_fluxResidual_eq {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    {u : EuclideanSpace ℝ (Fin (d + 2))} (hρ : consDensity u ≠ 0) :
    fluxResidual consKineticEnergy (realGasEulerFlux p) kineticEnergyFlux i u =
      kineticEnergyResidual p i u := by
  rw [fluxResidual_apply, gradient_consKineticEnergy hρ, inner_eq_cons_components,
    consDensity_consVec, consMomentum_consVec, consTotalEnergy_consVec, realGasEulerFlux_density,
    realGasEulerFlux_momentum, realGasEulerFlux_totalEnergy, zero_mul, add_zero,
    kineticEnergyFlux_apply, kineticEnergyResidual_apply]
  have hnorm : -(1 / 2 : ℝ) * ‖consVelocity u‖ ^ 2 * consMomentum u i +
      ⟪consVelocity u, consVelocity u i • consMomentum u + p u • EuclideanSpace.single i 1⟫_ℝ =
      consKineticEnergy u * consVelocity u i + p u * consVelocity u i := by
    rw [inner_add_right, inner_smul_right, inner_single_right_eq]
    have hmv : ⟪consVelocity u, consMomentum u⟫_ℝ = consDensity u * ‖consVelocity u‖ ^ 2 := by
      rw [← smul_consVelocity hρ, inner_smul_right, real_inner_self_eq_norm_sq]
    have hm : consMomentum u i = consDensity u * consVelocity u i := by
      rw [consVelocity_apply, mul_div_cancel₀ _ hρ]
    rw [hmv, hm, consKineticEnergy_eq_half_mul_norm_sq hρ]
    ring
  linarith

/-- Generalized primal compatibility of kinetic energy for the real-gas Euler equations:
`⟨∇k(u), D f^i(u) δu⟩ = D(k v_i)(u) δu + v_i(u) Dp(u) δu`. -/
theorem kineticEnergy_primal_compat {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hp : ContDiffOn ℝ 1 p U) :
    SatisfiesGeneralizedPrimalCompatibility U (realGasEulerFlux p) consKineticEnergy
      kineticEnergyFlux (fun _ ↦ p) (fun i u ↦ consVelocity u i) := by
  rw [satisfiesGeneralizedPrimalCompatibility_iff]
  intro i u hu δu
  have hρu : consDensity u ≠ 0 := hρ u hu
  have hpDiff : DifferentiableAt ℝ p u :=
    (hp.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)
  have hvelDiff : DifferentiableAt ℝ (consVelocity (d := d)) u :=
    (hasFDerivAt_consVelocity hρu).differentiableAt
  have hvelComp : DifferentiableAt ℝ (fun w ↦ consVelocity w i) u :=
    (hasFDerivAt_consVelocity_comp i hρu).differentiableAt
  have hkinDiff : DifferentiableAt ℝ (consKineticEnergy (d := d)) u :=
    (hasFDerivAt_consKineticEnergy hρu).differentiableAt
  have hfDiff : DifferentiableAt ℝ (realGasEulerFlux p i) u :=
    ((contDiffOn_realGasEulerFlux hU hρ hp i).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hu)
  have hF_diff : DifferentiableAt ℝ (kineticEnergyFlux i) u :=
    (hkinDiff.mul hvelComp).hasFDerivAt.differentiableAt
  have hpsi : HasFDerivAt (kineticEnergyResidual p i)
      (consVelocity u i • fderiv ℝ p u + p u • fderiv ℝ (fun w ↦ consVelocity w i) u) u := by
    have hfun : kineticEnergyResidual p i = fun w ↦ p w * consVelocity w i :=
      funext fun w ↦ kineticEnergyResidual_apply p i w
    rw [hfun]
    exact (hpDiff.hasFDerivAt.mul hvelComp.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have hres : ∀ᶠ w in 𝓝 u,
      kineticEnergyResidual p i w =
        ⟪gradient consKineticEnergy w, realGasEulerFlux p i w⟫_ℝ - kineticEnergyFlux i w := by
    filter_upwards [hU.mem_nhds hu] with w hw
    rw [← fluxResidual_apply]
    exact (kineticEnergy_fluxResidual_eq p i (hρ w hw)).symm
  have hgrad_ev : (fun w ↦ consVec (-(1 / 2 : ℝ) * ‖consVelocity w‖ ^ 2) (consVelocity w) 0) =ᶠ[𝓝 u]
      gradient (consKineticEnergy (d := d)) := by
    filter_upwards [(isOpen_ne.preimage contDiff_consDensity.continuous).mem_nhds hρu] with w hw
    exact (gradient_consKineticEnergy hw).symm
  have hnormSq : HasFDerivAt (fun w ↦ -(1 / 2 : ℝ) * ‖consVelocity w‖ ^ 2)
      (-(innerSL ℝ (consVelocity u)).comp (fderiv ℝ consVelocity u)) u := by
    have hinner := HasFDerivAt.inner ℝ hvelDiff.hasFDerivAt hvelDiff.hasFDerivAt
    have hnorm : (fun w : EuclideanSpace ℝ (Fin (d + 2)) ↦ ‖consVelocity w‖ ^ 2) =
        fun w ↦ ⟪consVelocity w, consVelocity w⟫_ℝ :=
      funext fun w ↦ (real_inner_self_eq_norm_sq _).symm
    have h1 := (hnorm ▸ hinner).const_mul (-(1 / 2 : ℝ))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.smul_apply, smul_eq_mul,
      neg_apply, innerSL_apply_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    rw [real_inner_comm (fderiv ℝ consVelocity u v) (consVelocity u)]; ring
  have hvec : HasFDerivAt (fun w ↦
      consVec (-(1 / 2 : ℝ) * ‖consVelocity w‖ ^ 2) (consVelocity w) 0)
      ((consEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((-(innerSL ℝ (consVelocity u)).comp (fderiv ℝ consVelocity u)).prod
          ((fderiv ℝ consVelocity u).prod (0 : _ →L[ℝ] ℝ)))) u := by
    have hfun : (fun w ↦ consVec (-(1 / 2) * ‖consVelocity w‖ ^ 2) (consVelocity w) 0) =
        fun w ↦ consEquiv d (-(1 / 2) * ‖consVelocity w‖ ^ 2, consVelocity w, 0) :=
      funext fun w ↦ consVec_def _ _ _
    rw [hfun]
    exact (consEquiv d).toContinuousLinearEquiv.hasFDerivAt.comp u
      (hnormSq.prodMk (hvelDiff.hasFDerivAt.prodMk (hasFDerivAt_const 0 u)))
  have hgrad_k : HasFDerivAt (gradient (consKineticEnergy (d := d)))
      ((consEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((-(innerSL ℝ (consVelocity u)).comp (fderiv ℝ consVelocity u)).prod
          ((fderiv ℝ consVelocity u).prod (0 : _ →L[ℝ] ℝ)))) u :=
    hvec.congr_of_eventuallyEq hgrad_ev.symm
  have hderiv_res : HasFDerivAt (kineticEnergyResidual p i)
      ((innerSL ℝ (gradient consKineticEnergy u)).comp (fderiv ℝ (realGasEulerFlux p i) u) +
        (innerSL ℝ (realGasEulerFlux p i u)).comp (fderiv ℝ (gradient consKineticEnergy) u) -
        fderiv ℝ (kineticEnergyFlux i) u) u := by
    have hgk' : HasFDerivAt (gradient (consKineticEnergy (d := d)))
        (fderiv ℝ (gradient consKineticEnergy) u) u := by
      rw [hgrad_k.fderiv]; exact hgrad_k
    have hi := HasFDerivAt.inner ℝ hgk' hfDiff.hasFDerivAt
    have hprod := hi.sub hF_diff.hasFDerivAt
    refine (hprod.congr_of_eventuallyEq hres).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_sub, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Pi.sub_apply]
    rw [real_inner_comm (fderiv ℝ (gradient consKineticEnergy) u v)]
    rfl
  have h_eq := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ ↦ L δu)
    (hpsi.fderiv.symm.trans hderiv_res.fderiv)
  simp only [FunLike.coe_sub, FunLike.coe_smul, add_apply,
    ContinuousLinearMap.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply] at h_eq
  have h_dual : ⟪realGasEulerFlux p i u, fderiv ℝ (gradient consKineticEnergy) u δu⟫_ℝ =
      p u * fderiv ℝ (fun w ↦ consVelocity w i) u δu := by
    have hD_eq := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (d + 2)) ↦ L δu) hgrad_k.fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      neg_apply, innerSL_apply_apply, zero_apply] at hD_eq
    change fderiv ℝ (gradient consKineticEnergy) u δu =
      consEquiv d (-⟪consVelocity u, fderiv ℝ consVelocity u δu⟫_ℝ,
        fderiv ℝ consVelocity u δu, 0) at hD_eq
    have hp_term : ⟪p u • EuclideanSpace.single i (1 : ℝ), fderiv ℝ consVelocity u δu⟫_ℝ =
        p u * (fderiv ℝ consVelocity u δu) i := by
      rw [real_inner_comm, inner_single_right_eq]
    rw [hD_eq, ← consVec_def, inner_eq_cons_components, consDensity_consVec, consMomentum_consVec,
      consTotalEnergy_consVec, realGasEulerFlux_density, realGasEulerFlux_momentum,
      realGasEulerFlux_totalEnergy, mul_zero, add_zero, inner_add_left, inner_smul_left, hp_term]
    have hm : consMomentum u i = consDensity u * consVelocity u i := by
      rw [consVelocity_apply, mul_div_cancel₀ _ hρu]
    have hmv : ⟪consMomentum u, fderiv ℝ consVelocity u δu⟫_ℝ =
        consDensity u * ⟪consVelocity u, fderiv ℝ consVelocity u δu⟫_ℝ := by
      rw [← smul_consVelocity hρu, inner_smul_left, RCLike.conj_to_real]
    have hcomp : fderiv ℝ (fun w ↦ consVelocity w i) u δu =
        (fderiv ℝ consVelocity u δu) i := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp u
        hvelDiff.hasFDerivAt).fderiv
      change fderiv ℝ (fun w ↦ consVelocity w i) u = _ at h1
      rw [h1]; rfl
    rw [hm, hmv, hcomp]
    simp only [RCLike.conj_to_real]
    ring
  rw [h_dual] at h_eq
  linarith

/-- Package `consKineticEnergy` as a `SecondaryStructure` for `realGasEulerFlux p` on `U`. -/
def kineticEnergySecondaryStructure {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hp : ContDiffOn ℝ 1 p U) :
    SecondaryStructure U (realGasEulerFlux p) where
  q := consKineticEnergy
  Fq := kineticEnergyFlux
  Gq := fun _ ↦ p
  cq := fun i u ↦ consVelocity u i
  contDiffOn_q := contDiffOn_consKineticEnergy.mono fun _ hu ↦ hρ _ hu
  contDiffOn_Fq := fun i ↦ (contDiffOn_kineticEnergyFlux i).mono fun _ hu ↦ hρ _ hu
  contDiffOn_Gq := fun _ ↦ hp
  primal_compat := kineticEnergy_primal_compat hU hρ hp

@[simp, grind =]
theorem kineticEnergySecondaryStructure_q {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hp : ContDiffOn ℝ 1 p U) :
    (kineticEnergySecondaryStructure hU hρ hp).q = consKineticEnergy := by rfl

@[simp, grind =]
theorem kineticEnergySecondaryStructure_Fq {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hp : ContDiffOn ℝ 1 p U) :
    (kineticEnergySecondaryStructure hU hρ hp).Fq = kineticEnergyFlux := by rfl

@[simp, grind =]
theorem kineticEnergySecondaryStructure_Gq {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hp : ContDiffOn ℝ 1 p U) (i : Fin d) :
    (kineticEnergySecondaryStructure hU hρ hp).Gq i = p := by rfl

@[simp, grind =]
theorem kineticEnergySecondaryStructure_cq {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hp : ContDiffOn ℝ 1 p U) (i : Fin d) :
    (kineticEnergySecondaryStructure hU hρ hp).cq i = fun u ↦ consVelocity u i := by rfl

/-- Any `C^1` solution of the real-gas Euler equations satisfies the kinetic-energy balance law
(Eq. (34), `shortened_sections/fluxes.tex:27`):
`∂_t k + ∑_i ∂_{x_i}(k v_i) + ∑_i v_i ∂_{x_i} p = 0`. -/
theorem kineticEnergy_balance_law {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hp : ContDiffOn ℝ 1 p U)
    {tf : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin (d + 2))}
    (hsol : IsConservationLawSolution U (realGasEulerFlux p) tf u) :
    SatisfiesSecondaryBalanceLaw consKineticEnergy kineticEnergyFlux (fun _ ↦ p)
      (fun i w ↦ consVelocity w i) tf u :=
  (kineticEnergySecondaryStructure hU hρ hp).satisfiesSecondaryBalanceLaw hU
    (contDiffOn_realGasEulerFlux hU hρ hp) hsol

/-! ### 3. Real-Gas Entropy and Gibbs Identity -/

/-- Real-gas mathematical entropy `s(u) = -ρ σ(ρ, T(u))`. -/
def realGasEntropy {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  -consDensity u * helmholtzEntropy A (vec2 (consDensity u) (T u))

/-- Evaluation formula for `realGasEntropy`. -/
@[simp, grind =]
theorem realGasEntropy_apply {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (u : EuclideanSpace ℝ (Fin (d + 2))) :
    realGasEntropy A T u = -consDensity u * helmholtzEntropy A (vec2 (consDensity u) (T u)) := by
  rfl

/-- Real-gas entropy flux `F_s^i(u) = s(u) v_i(u)`. -/
def realGasEntropyFlux {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  realGasEntropy A T u * consVelocity u i

/-- Evaluation formula for `realGasEntropyFlux`. -/
@[simp, grind =]
theorem realGasEntropyFlux_apply {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    realGasEntropyFlux A T i u = realGasEntropy A T u * consVelocity u i := by rfl

/-- Real-gas entropy variables `η(u) = [(g - ||v||²/2)/T, v/T, -1/T]`. -/
def realGasEntropyVar {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (u : EuclideanSpace ℝ (Fin (d + 2))) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  consVec
    ((helmholtzGibbs A (vec2 (consDensity u) (T u)) - (1 / 2) * ‖consVelocity u‖ ^ 2) / T u)
    ((T u)⁻¹ • consVelocity u) (-(T u)⁻¹)

/-- Evaluation formula for `realGasEntropyVar`. -/
theorem realGasEntropyVar_apply {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (u : EuclideanSpace ℝ (Fin (d + 2))) :
    realGasEntropyVar A T u =
      consVec
        ((helmholtzGibbs A (vec2 (consDensity u) (T u)) - (1 / 2) * ‖consVelocity u‖ ^ 2) / T u)
        ((T u)⁻¹ • consVelocity u) (-(T u)⁻¹) := by rfl

/-- Density component of `realGasEntropyVar`. -/
@[simp, grind =]
theorem realGasEntropyVar_density {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consDensity (realGasEntropyVar A T u) =
      (helmholtzGibbs A (vec2 (consDensity u) (T u)) - (1 / 2) * ‖consVelocity u‖ ^ 2) / T u := by
  rw [realGasEntropyVar_apply, consDensity_consVec]

/-- Momentum component of `realGasEntropyVar`. -/
@[simp, grind =]
theorem realGasEntropyVar_momentum {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consMomentum (realGasEntropyVar A T u) = (T u)⁻¹ • consVelocity u := by
  rw [realGasEntropyVar_apply, consMomentum_consVec]

/-- Total-energy component of `realGasEntropyVar`. -/
@[simp, grind =]
theorem realGasEntropyVar_totalEnergy {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consTotalEnergy (realGasEntropyVar A T u) = -(T u)⁻¹ := by
  rw [realGasEntropyVar_apply, consTotalEnergy_consVec]

/-- Real-gas entropy flux potential `ψ_s^i(u) = v_i(u) p(u) / T(u)`. -/
def realGasEntropyResidual {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  consVelocity u i * helmholtzPressure A (vec2 (consDensity u) (T u)) / T u

/-- Evaluation formula for `realGasEntropyResidual`. -/
@[simp, grind =]
theorem realGasEntropyResidual_apply {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    realGasEntropyResidual A T i u =
      consVelocity u i * helmholtzPressure A (vec2 (consDensity u) (T u)) / T u := by rfl

/-- Gibbs differential identity for `realGasEntropy`: in a neighborhood where `E - k = ρ e(ρ, T)`,
`∇s(u) = η(u)`. -/
theorem hasFDerivAt_realGasEntropy {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (A : EuclideanSpace ℝ (Fin 2) → ℝ) (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    {u : EuclideanSpace ℝ (Fin (d + 2))} (hu : u ∈ U) (hρ : consDensity u ≠ 0) (hT : T u ≠ 0)
    (hA : DifferentiableAt ℝ A (vec2 (consDensity u) (T u)))
    (hTDiff : DifferentiableAt ℝ T u)
    (heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w))) :
    HasFDerivAt (realGasEntropy A T) (innerSL ℝ (realGasEntropyVar A T u)) u := by
  have hfun : ∀ w ∈ U, T w ≠ 0 → realGasEntropy A T w =
      (consDensity w * A (vec2 (consDensity w) (T w)) - consInternalEnergyDensity w) / T w := by
    intro w hw hTw
    rw [realGasEntropy_apply, heq w hw, helmholtz_legendre A (vec2 (consDensity w) (T w)),
      vec2_one]
    field_simp [hTw]; ring
  have hev : realGasEntropy A T =ᶠ[𝓝 u]
      fun w ↦ (consDensity w * A (vec2 (consDensity w) (T w)) - consInternalEnergyDensity w) /
        T w := by
    filter_upwards [hU.mem_nhds hu, hTDiff.continuousAt.eventually_ne hT] with w hw hTw
    exact hfun w hw hTw
  let τ := vec2 (consDensity u) (T u)
  have hτ : HasFDerivAt (fun w ↦ vec2 (consDensity w) (T w))
      ((innerSL ℝ (consVec (d := d) 1 0 0)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
        (fderiv ℝ T u).smulRight (EuclideanSpace.single (1 : Fin 2) 1)) u := by
    have h1 := (hasFDerivAt_consDensity u).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h2 := hTDiff.hasFDerivAt.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hfunτ : (fun w ↦ vec2 (consDensity w) (T w)) =
        (fun w ↦ consDensity w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          (fun w ↦ T w • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      ext w j; fin_cases j <;> simp
    rw [hfunτ]
    exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun δu ↦ by
      simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply])
  have hAcomp := (hasFDerivAt_helmholtz hA (by simpa [τ] using hρ)).comp u hτ
  have hnum := ((hasFDerivAt_consDensity u).mul hAcomp).sub
    (hasFDerivAt_consInternalEnergyDensity hρ)
  have hinvT : HasFDerivAt (fun w ↦ (T w)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(T u ^ 2)⁻¹)).comp (fderiv ℝ T u)) u :=
    (hasFDerivAt_inv hT).comp u hTDiff.hasFDerivAt
  have hdiv := hnum.mul hinvT
  have hev_mul : realGasEntropy A T =ᶠ[𝓝 u]
      fun w ↦ (consDensity w * A (vec2 (consDensity w) (T w)) - consInternalEnergyDensity w) *
        (T w)⁻¹ := by
    filter_upwards [hev] with w hw
    rw [hw, div_eq_mul_inv]
  refine (hdiv.congr_of_eventuallyEq hev_mul).congr_fderiv
    (ContinuousLinearMap.ext fun δu ↦ ?_)
  simp only [FunLike.coe_sub, FunLike.coe_smul, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply]
  rw [inner_eq_cons_components (realGasEntropyVar A T u) δu, realGasEntropyVar_density,
    realGasEntropyVar_momentum, realGasEntropyVar_totalEnergy]
  have hA_val : consDensity u * A τ - consInternalEnergyDensity u =
      -consDensity u * T u * helmholtzEntropy A τ := by
    rw [heq u hu, helmholtz_legendre A τ, vec2_one]; ring
  have hinner_d : ⟪consVec 1 0 0, δu⟫_ℝ = consDensity δu := by
    rw [inner_eq_cons_components]; simp
  have hinner_e : ⟪consVec ((1 / 2) * ‖consVelocity u‖ ^ 2) (-consVelocity u) 1, δu⟫_ℝ =
      (1 / 2) * ‖consVelocity u‖ ^ 2 * consDensity δu - ⟪consVelocity u, consMomentum δu⟫_ℝ +
        consTotalEnergy δu := by
    rw [inner_eq_cons_components]; simp [inner_neg_left]; ring
  have hinner_τ : ⟪vec2 (helmholtzPressure A τ / τ 0 ^ 2) (-helmholtzEntropy A τ),
      consDensity δu • EuclideanSpace.single (0 : Fin 2) 1 +
        fderiv ℝ T u δu • EuclideanSpace.single (1 : Fin 2) 1⟫_ℝ =
      (helmholtzPressure A τ / (consDensity u) ^ 2) * consDensity δu -
        helmholtzEntropy A τ * fderiv ℝ T u δu := by
    rw [inner_add_right, inner_single_right_eq, inner_single_right_eq]
    simp only [τ, vec2_zero, vec2_one]; ring
  have hg_val : helmholtzGibbs A τ = A τ + helmholtzPressure A τ / consDensity u := by
    simpa [τ, vec2_zero] using helmholtz_gibbs_eq_add_div A (τ := τ) (by simpa [τ] using hρ)
  have hη_in : ((helmholtzGibbs A τ - (1 / 2) * ‖consVelocity u‖ ^ 2) / T u) * consDensity δu +
      ⟪(T u)⁻¹ • consVelocity u, consMomentum δu⟫_ℝ + (-(T u)⁻¹) * consTotalEnergy δu =
      ((helmholtzGibbs A τ - (1 / 2) * ‖consVelocity u‖ ^ 2) * consDensity δu +
        ⟪consVelocity u, consMomentum δu⟫_ℝ - consTotalEnergy δu) / T u := by
    rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hT]; ring
  dsimp only [τ, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  rw [hinner_d, hinner_e, hinner_τ, hA_val, hη_in, hg_val]
  field_simp [hρ, hT]; ring

/-- Gradient formula `gradient (realGasEntropy A T) u = realGasEntropyVar A T u`. -/
theorem gradient_realGasEntropy {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (A : EuclideanSpace ℝ (Fin 2) → ℝ) (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    {u : EuclideanSpace ℝ (Fin (d + 2))} (hu : u ∈ U) (hρ : consDensity u ≠ 0) (hT : T u ≠ 0)
    (hA : DifferentiableAt ℝ A (vec2 (consDensity u) (T u)))
    (hTDiff : DifferentiableAt ℝ T u)
    (heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w))) :
    gradient (realGasEntropy A T) u = realGasEntropyVar A T u :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_realGasEntropy hU A T hu hρ hT hA hTDiff heq)).gradient

/-- Real-gas entropy flux potential equals `realGasEntropyResidual`. -/
theorem realGasEntropy_fluxResidual_eq {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hU : IsOpen U) (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    {u : EuclideanSpace ℝ (Fin (d + 2))} (hu : u ∈ U) (hρ : consDensity u ≠ 0) (hT : T u ≠ 0)
    (hA : DifferentiableAt ℝ A (vec2 (consDensity u) (T u)))
    (hTDiff : DifferentiableAt ℝ T u)
    (heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w)))
    (hp : p u = helmholtzPressure A (vec2 (consDensity u) (T u))) :
    fluxResidual (realGasEntropy A T) (realGasEulerFlux p) (realGasEntropyFlux A T) i u =
      realGasEntropyResidual A T i u := by
  rw [fluxResidual_apply, gradient_realGasEntropy hU A T hu hρ hT hA hTDiff heq,
    inner_eq_cons_components, realGasEntropyVar_density, realGasEntropyVar_momentum,
    realGasEntropyVar_totalEnergy, realGasEulerFlux_density, realGasEulerFlux_momentum,
    realGasEulerFlux_totalEnergy, realGasEntropyFlux_apply, realGasEntropy_apply,
    realGasEntropyResidual_apply]
  have hmv : ⟪(T u)⁻¹ • consVelocity u,
      consVelocity u i • consMomentum u + p u • EuclideanSpace.single i 1⟫_ℝ =
      (T u)⁻¹ * (consDensity u * ‖consVelocity u‖ ^ 2 * consVelocity u i +
        p u * consVelocity u i) := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_add_right, inner_smul_right,
      inner_single_right_eq]
    have hcm : ⟪consVelocity u, consMomentum u⟫_ℝ = consDensity u * ‖consVelocity u‖ ^ 2 := by
      rw [← smul_consVelocity hρ, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hcm]; ring
  have hm : consMomentum u i = consDensity u * consVelocity u i := by
    rw [consVelocity_apply, mul_div_cancel₀ _ hρ]
  have hE : consTotalEnergy u =
      consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) +
        (1 / 2) * consDensity u * ‖consVelocity u‖ ^ 2 := by
    rw [consTotalEnergy_eq_internal_add_kinetic, heq u hu,
      consKineticEnergy_eq_half_mul_norm_sq hρ]
  have hg : helmholtzGibbs A (vec2 (consDensity u) (T u)) =
      helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) +
        p u / consDensity u - T u * helmholtzEntropy A (vec2 (consDensity u) (T u)) := by
    rw [hp]; simpa [vec2_zero, vec2_one] using
      helmholtz_gibbs_eq_internal_add_pressure_div_sub A (τ := vec2 (consDensity u) (T u))
        (by simpa [vec2_zero] using hρ)
  rw [hmv, hm, hE, hg, hp]
  field_simp [hρ, hT]; ring

private lemma contDiffAt_partialSpace_of_contDiffOn {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {τ : EuclideanSpace ℝ (Fin 2)} (hτ : τ ∈ TSet) (i : Fin 2) :
    ContDiffAt ℝ 1 (partialSpace i A) τ := by
  have hfun : partialSpace i A =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ A :=
    funext fun x ↦ partialSpace_apply i A x
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp
    τ ((hA.contDiffAt (hOpen.mem_nhds hτ)).fderiv_right (m := 1) (by norm_num))

/-- `C¹` regularity of `realGasEntropy A T` on `U`. -/
theorem contDiffOn_realGasEntropy {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hTSet : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hTDiff : ContDiffOn ℝ 1 T U)
    (hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet) :
    ContDiffOn ℝ 1 (realGasEntropy A T) U := by
  intro u hu
  have hτ : ContDiffAt ℝ 1 (fun w ↦ vec2 (consDensity w) (T w)) u := by
    have hfun : (fun w ↦ vec2 (consDensity w) (T w)) =
        fun w ↦ consDensity w • EuclideanSpace.single (0 : Fin 2) 1 +
          T w • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext w j; fin_cases j <;> simp
    rw [hfun]
    exact ((contDiff_consDensity.contDiffAt.of_le le_top).smul contDiffAt_const).add
      ((hTDiff.contDiffAt (hU.mem_nhds hu)).smul contDiffAt_const)
  have hσ : ContDiffAt ℝ 1 (helmholtzEntropy A) (vec2 (consDensity u) (T u)) := by
    have hfun : helmholtzEntropy A = fun τ ↦ -partialSpace 1 A τ :=
      funext fun τ ↦ helmholtzEntropy_apply A τ
    rw [hfun]
    exact (contDiffAt_partialSpace_of_contDiffOn hTSet hA (hTmem u hu) 1).neg
  have hfun : realGasEntropy A T = fun w ↦ -consDensity w * helmholtzEntropy A
      (vec2 (consDensity w) (T w)) := funext fun w ↦ realGasEntropy_apply A T w
  rw [hfun]
  exact ((contDiff_consDensity.contDiffAt.of_le le_top).neg.mul (hσ.comp u hτ)).contDiffWithinAt

/-- `C¹` regularity of `realGasEntropyFlux A T i` on `U`. -/
theorem contDiffOn_realGasEntropyFlux {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hTSet : IsOpen TSet)
    (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hTDiff : ContDiffOn ℝ 1 T U)
    (hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet) (i : Fin d) :
    ContDiffOn ℝ 1 (realGasEntropyFlux A T i) U := by
  intro u hu
  have hfun : realGasEntropyFlux A T i = fun w ↦ realGasEntropy A T w * consVelocity w i :=
    funext fun w ↦ realGasEntropyFlux_apply A T i w
  rw [hfun]
  have hs := (contDiffOn_realGasEntropy hU hTSet hA hTDiff hTmem).contDiffAt (hU.mem_nhds hu)
  have hv := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.of_le le_top).comp u
    (contDiffAt_consVelocity (hρ u hu))
  exact (hs.mul hv).contDiffWithinAt

/-- `C¹` regularity of Helmholtz pressure `u ↦ helmholtzPressure A (ρ(u), T(u))` on `U`. -/
theorem contDiffOn_realGasPressure {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hTSet : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hTDiff : ContDiffOn ℝ 1 T U)
    (hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet) :
    ContDiffOn ℝ 1 (fun w ↦ helmholtzPressure A (vec2 (consDensity w) (T w))) U := by
  intro u hu
  have hτ : ContDiffAt ℝ 1 (fun w ↦ vec2 (consDensity w) (T w)) u := by
    have hfun : (fun w ↦ vec2 (consDensity w) (T w)) =
        fun w ↦ consDensity w • EuclideanSpace.single (0 : Fin 2) 1 +
          T w • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext w j; fin_cases j <;> simp
    rw [hfun]
    exact ((contDiff_consDensity.contDiffAt.of_le le_top).smul contDiffAt_const).add
      ((hTDiff.contDiffAt (hU.mem_nhds hu)).smul contDiffAt_const)
  have hpA : ContDiffAt ℝ 1 (helmholtzPressure A) (vec2 (consDensity u) (T u)) := by
    have hfun : helmholtzPressure A = fun τ ↦ τ 0 ^ 2 * partialSpace 0 A τ :=
      funext fun τ ↦ helmholtzPressure_apply A τ
    rw [hfun]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.of_le le_top).pow
      2).mul (contDiffAt_partialSpace_of_contDiffOn hTSet hA (hTmem u hu) 0)
  exact (hpA.comp u hτ).contDiffWithinAt

/-- Primal entropy compatibility for real-gas entropy from the Gibbs
differential identity for any `C^2` Helmholtz energy `A`. -/
theorem realGasEntropy_primal_compat {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hTSet : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hρ : ∀ u ∈ U, consDensity u ≠ 0) (hT : ∀ u ∈ U, T u ≠ 0)
    (hTDiff : ContDiffOn ℝ 1 T U)
    (hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet)
    (heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w)))
    (hp : ∀ u ∈ U, p u = helmholtzPressure A (vec2 (consDensity u) (T u))) :
    SatisfiesEntropyPrimalCompatibility U (realGasEulerFlux p) (realGasEntropy A T)
      (realGasEntropyFlux A T) := by
  rw [satisfiesEntropyPrimalCompatibility_iff]
  intro i u hu δu
  have hρu := hρ u hu
  have hTu := hT u hu
  have hTAt : DifferentiableAt ℝ T u :=
    (hTDiff.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)
  have hAAt : DifferentiableAt ℝ A (vec2 (consDensity u) (T u)) :=
    (hA.differentiableOn (by norm_num)).differentiableAt (hTSet.mem_nhds (hTmem u hu))
  have hsAt : HasFDerivAt (realGasEntropy A T) (innerSL ℝ (realGasEntropyVar A T u)) u :=
    hasFDerivAt_realGasEntropy hU A T hu hρu hTu hAAt hTAt heq
  have hpC1 : ContDiffOn ℝ 1 p U :=
    (contDiffOn_realGasPressure hU hTSet hA hTDiff hTmem).congr fun w hw ↦ hp w hw
  have hpDiff : DifferentiableAt ℝ p u :=
    (hpC1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)
  have hvelDiff : DifferentiableAt ℝ (consVelocity (d := d)) u :=
    (hasFDerivAt_consVelocity hρu).differentiableAt
  have hvelComp : DifferentiableAt ℝ (fun w ↦ consVelocity w i) u :=
    (hasFDerivAt_consVelocity_comp i hρu).differentiableAt
  have hgrad_s : gradient (realGasEntropy A T) u = realGasEntropyVar A T u :=
    (hasGradientAt_iff_hasFDerivAt.mpr hsAt).gradient
  rw [hgrad_s]
  have hDF : fderiv ℝ (realGasEntropyFlux A T i) u δu =
      consVelocity u i * (innerSL ℝ (realGasEntropyVar A T u)) δu +
        realGasEntropy A T u * fderiv ℝ (fun w ↦ consVelocity w i) u δu := by
    have hfun : realGasEntropyFlux A T i = fun w ↦ realGasEntropy A T w * consVelocity w i :=
      funext fun w ↦ realGasEntropyFlux_apply A T i w
    have hmul := (hsAt.mul hvelComp.hasFDerivAt).fderiv
    change fderiv ℝ (fun w ↦ realGasEntropy A T w * consVelocity w i) u = _ at hmul
    rw [← hfun] at hmul
    have h_ap := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ ↦ L δu) hmul
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h_ap
    rw [h_ap]; ring
  have hfDiff : DifferentiableAt ℝ (realGasEulerFlux p i) u :=
    ((contDiffOn_realGasEulerFlux hU hρ hpC1 i).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hu)
  have hmDiff : DifferentiableAt ℝ (consMomentum (d := d)) u :=
    (hasFDerivAt_consMomentum u).differentiableAt
  have hEDiff : DifferentiableAt ℝ (consTotalEnergy (d := d)) u :=
    (hasFDerivAt_consTotalEnergy u).differentiableAt
  have hDf_d : consDensity (fderiv ℝ (realGasEulerFlux p i) u δu) = consMomentum δu i := by
    have h1 := ((hasFDerivAt_consDensity (realGasEulerFlux p i u)).comp u
      hfDiff.hasFDerivAt).fderiv
    have hfun : consDensity ∘ realGasEulerFlux p i = fun w ↦ consMomentum w i :=
      funext fun w ↦ realGasEulerFlux_density p i w
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp u
      (hasFDerivAt_consMomentum u)).fderiv
    rw [hfun] at h1
    have h3 : (fderiv ℝ (fun w ↦ consMomentum w i) u) δu = consMomentum δu i := by
      have h_ap := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ ↦ L δu) h2
      simp only [ContinuousLinearMap.comp_apply] at h_ap
      change _ = (((consEquiv d).symm δu).2.1) i at h_ap
      rw [← consMomentum_def] at h_ap
      exact h_ap
    have h1_ap := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ ↦ L δu) h1
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h1_ap
    have hd_lhs : ⟪consVec (d := d) 1 0 0, fderiv ℝ (realGasEulerFlux p i) u δu⟫_ℝ =
        consDensity (fderiv ℝ (realGasEulerFlux p i) u δu) := by
      rw [inner_eq_cons_components]; simp
    rw [← hd_lhs, ← h1_ap, h3]
  have hDf_m : consMomentum (fderiv ℝ (realGasEulerFlux p i) u δu) =
      fderiv ℝ (fun w ↦ consVelocity w i) u δu • consMomentum u +
        consVelocity u i • consMomentum δu +
        fderiv ℝ p u δu • EuclideanSpace.single i 1 := by
    have h1 := ((hasFDerivAt_consMomentum (realGasEulerFlux p i u)).comp u
      hfDiff.hasFDerivAt).fderiv
    have hfun : consMomentum ∘ realGasEulerFlux p i =
        fun w ↦ consVelocity w i • consMomentum w + p w • EuclideanSpace.single i 1 :=
      funext fun w ↦ realGasEulerFlux_momentum p i w
    have h2 := ((hvelComp.hasFDerivAt.smul hmDiff.hasFDerivAt).add
      (hpDiff.hasFDerivAt.smul_const (EuclideanSpace.single i (1 : ℝ)))).fderiv
    rw [hfun] at h1
    have h1_ap := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin d) ↦ L δu) (h1.symm.trans h2)
    have hm_ap : fderiv ℝ (consMomentum (d := d)) u δu = consMomentum δu := by
      have hm_eq := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin d) ↦ L δu) (hasFDerivAt_consMomentum u).fderiv
      simp only [ContinuousLinearMap.comp_apply] at hm_eq
      change _ = ((consEquiv d).symm δu).2.1 at hm_eq
      rw [← consMomentum_def] at hm_eq
      exact hm_eq
    simp only [ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply] at h1_ap
    change ((consEquiv d).symm (fderiv ℝ (realGasEulerFlux p i) u δu)).2.1 = _ at h1_ap
    rw [← consMomentum_def] at h1_ap
    rw [h1_ap, hm_ap]; abel
  have hDf_E : consTotalEnergy (fderiv ℝ (realGasEulerFlux p i) u δu) =
      fderiv ℝ (fun w ↦ consVelocity w i) u δu * (consTotalEnergy u + p u) +
        consVelocity u i * (consTotalEnergy δu + fderiv ℝ p u δu) := by
    have h1 := ((hasFDerivAt_consTotalEnergy (realGasEulerFlux p i u)).comp u
      hfDiff.hasFDerivAt).fderiv
    have hfun : consTotalEnergy ∘ realGasEulerFlux p i =
        fun w ↦ consVelocity w i * (consTotalEnergy w + p w) :=
      funext fun w ↦ realGasEulerFlux_totalEnergy p i w
    have h2 := (hvelComp.hasFDerivAt.mul (hEDiff.hasFDerivAt.add hpDiff.hasFDerivAt)).fderiv
    rw [hfun] at h1
    have h1_ap := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ ↦ L δu)
      (h1.symm.trans h2)
    have hE_ap : fderiv ℝ (consTotalEnergy (d := d)) u δu = consTotalEnergy δu := by
      have hE_eq := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ ↦ L δu)
        (hasFDerivAt_consTotalEnergy u).fderiv
      simpa only [innerSL_apply_apply, inner_eq_cons_components, consDensity_consVec,
        consMomentum_consVec, consTotalEnergy_consVec, zero_mul, inner_zero_left, zero_add,
        one_mul] using hE_eq
    simp only [ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, Pi.add_apply] at h1_ap
    have h1_lhs : ⟪consVec (d := d) 0 0 1, fderiv ℝ (realGasEulerFlux p i) u δu⟫_ℝ =
        consTotalEnergy (fderiv ℝ (realGasEulerFlux p i) u δu) := by
      rw [inner_eq_cons_components]; simp
    rw [h1_lhs, hE_ap] at h1_ap
    rw [h1_ap]; ring
  rw [hDF, inner_eq_cons_components, hDf_d, hDf_m, hDf_E, realGasEntropyVar_density,
    realGasEntropyVar_momentum, realGasEntropyVar_totalEnergy]
  have hinner_u : (innerSL ℝ (realGasEntropyVar A T u)) δu =
      ((helmholtzGibbs A (vec2 (consDensity u) (T u)) - (1 / 2) * ‖consVelocity u‖ ^ 2) / T u) *
        consDensity δu +
      ⟪(T u)⁻¹ • consVelocity u, consMomentum δu⟫_ℝ + (-(T u)⁻¹) * consTotalEnergy δu := by
    rw [innerSL_apply_apply, inner_eq_cons_components, realGasEntropyVar_density,
      realGasEntropyVar_momentum, realGasEntropyVar_totalEnergy]
  have hDv_eq : fderiv ℝ (fun w ↦ consVelocity w i) u δu =
      (consMomentum δu i - consDensity δu * consVelocity u i) / consDensity u := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp u hvelDiff.hasFDerivAt).fderiv
    change fderiv ℝ (fun w ↦ consVelocity w i) u = _ at h1
    have h2 : fderiv ℝ (fun w ↦ consVelocity w i) u δu = (fderiv ℝ consVelocity u δu) i := by
      rw [h1]; rfl
    rw [h2, fderiv_consVelocity_apply hρu δu]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hρu]
  have hmv : ⟪(T u)⁻¹ • consVelocity u,
      fderiv ℝ (fun w ↦ consVelocity w i) u δu • consMomentum u +
        consVelocity u i • consMomentum δu +
        fderiv ℝ p u δu • EuclideanSpace.single i 1⟫_ℝ =
      (T u)⁻¹ * (fderiv ℝ (fun w ↦ consVelocity w i) u δu * (consDensity u * ‖consVelocity u‖ ^ 2) +
        consVelocity u i * ⟪consVelocity u, consMomentum δu⟫_ℝ +
        fderiv ℝ p u δu * consVelocity u i) := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_single_right_eq]
    have hcm : ⟪consVelocity u, consMomentum u⟫_ℝ = consDensity u * ‖consVelocity u‖ ^ 2 := by
      rw [← smul_consVelocity hρu, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hcm]
  have hE : consTotalEnergy u =
      consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) +
        (1 / 2) * consDensity u * ‖consVelocity u‖ ^ 2 := by
    rw [consTotalEnergy_eq_internal_add_kinetic, heq u hu,
      consKineticEnergy_eq_half_mul_norm_sq hρu]
  have hg : helmholtzGibbs A (vec2 (consDensity u) (T u)) =
      helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) +
        p u / consDensity u - T u * helmholtzEntropy A (vec2 (consDensity u) (T u)) := by
    rw [hp u hu]; simpa [vec2_zero, vec2_one] using
      helmholtz_gibbs_eq_internal_add_pressure_div_sub A (τ := vec2 (consDensity u) (T u))
        (by simpa [vec2_zero] using hρu)
  rw [hinner_u, hmv, realGasEntropy_apply, hDv_eq, hE, hg]
  have hvm_smul : ⟪(T u)⁻¹ • consVelocity u, consMomentum δu⟫_ℝ =
      (T u)⁻¹ * ⟪consVelocity u, consMomentum δu⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real]
  rw [hvm_smul]
  field_simp [hρu, hTu]; ring

/-- Any `C^1` solution of the real-gas Euler equations satisfies the entropy conservation law
(Eq. (35), `shortened_sections/fluxes.tex:32`): `∂_t s + ∑_i ∂_{x_i}(s v_i) = 0`. -/
theorem realGasEntropy_conservation_law {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hTSet : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hρ : ∀ u ∈ U, consDensity u ≠ 0) (hT : ∀ u ∈ U, T u ≠ 0)
    (hTDiff : ContDiffOn ℝ 1 T U)
    (hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet)
    (heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w)))
    (hp : ∀ u ∈ U, p u = helmholtzPressure A (vec2 (consDensity u) (T u)))
    {tf : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin (d + 2))}
    (hsol : IsConservationLawSolution U (realGasEulerFlux p) tf u) :
    SatisfiesEntropyConservationLaw (realGasEntropy A T) (realGasEntropyFlux A T) tf u := by
  have hpc := (satisfiesEntropyPrimalCompatibility_iff _ _ _ _).mp
    (realGasEntropy_primal_compat hU hTSet hA hρ hT hTDiff hTmem heq hp)
  have hpC1 : ContDiffOn ℝ 1 p U :=
    (contDiffOn_realGasPressure hU hTSet hA hTDiff hTmem).congr fun w hw ↦ hp w hw
  have hu_sm := ((isConservationLawSolution_iff U (realGasEulerFlux p) tf u).mp hsol).1
  have hu_prop := (isSmoothSpacetimeField_iff U tf u).mp hu_sm
  rw [satisfiesEntropyConservationLaw_iff]
  intro x t ht
  have ht_cc : t ∈ Set.Icc 0 tf := ⟨ht.1.le, ht.2⟩
  have hu_mem : u x t ∈ U := hu_prop.2.2 x t ht_cc
  have hs_diff : DifferentiableAt ℝ (realGasEntropy A T) (u x t) :=
    ((contDiffOn_realGasEntropy hU hTSet hA hTDiff hTmem).differentiableOn
      (by simp)).differentiableAt (hU.mem_nhds hu_mem)
  have hDiff_t : DifferentiableWithinAt ℝ (fun τ ↦ u x τ) (Set.Icc 0 tf) t := by
    have hpair : DifferentiableWithinAt ℝ (fun τ : ℝ ↦ (x, τ)) (Set.Icc 0 tf) t :=
      ((differentiableAt_const x).prodMk differentiableAt_id).differentiableWithinAt
    exact ((hu_prop.2.1.differentiableOn (by simp)) (x, t)
      (Set.mk_mem_prod (Set.mem_univ x) ht_cc)).comp t hpair
        (fun τ hτ ↦ Set.mk_mem_prod (Set.mem_univ x) hτ)
  have hDiff_x : DifferentiableAt ℝ (fun y ↦ u y t) x := by
    have hpair : DifferentiableWithinAt ℝ (fun y ↦ (y, t)) Set.univ x :=
      (differentiableAt_id.prodMk (differentiableAt_const t)).differentiableWithinAt
    exact (((hu_prop.2.1.differentiableOn (by simp)) (x, t)
      (Set.mk_mem_prod (Set.mem_univ x) ht_cc)).comp x hpair
        (fun y _ ↦ Set.mk_mem_prod (Set.mem_univ y) ht_cc)).differentiableAt Filter.univ_mem
  have hdt : partialTimeWithin tf (fun τ ↦ realGasEntropy A T (u x τ)) t =
      ⟪gradient (realGasEntropy A T) (u x t), partialTimeWithin tf (fun τ ↦ u x τ) t⟫_ℝ := by
    rw [partialTimeWithin_apply, partialTimeWithin_apply]
    have hs_grad : HasFDerivAt (realGasEntropy A T)
        (innerSL ℝ (gradient (realGasEntropy A T) (u x t))) (u x t) :=
      hasGradientAt_iff_hasFDerivAt.mp hs_diff.hasGradientAt
    have hcomp := hs_grad.comp_hasDerivWithinAt t hDiff_t.hasDerivWithinAt
    change HasDerivWithinAt (fun τ ↦ realGasEntropy A T (u x τ)) _ (Set.Icc 0 tf) t at hcomp
    rw [hcomp.derivWithin (uniqueDiffOn_Icc hu_prop.1 t ht_cc), innerSL_apply_apply]
  have hdx : ∀ i : Fin d,
      partialSpace i (fun y ↦ realGasEntropyFlux A T i (u y t)) x =
        ⟪gradient (realGasEntropy A T) (u x t),
          partialSpace i (fun y ↦ realGasEulerFlux p i (u y t)) x⟫_ℝ := by
    intro i
    have hFi_diff : DifferentiableAt ℝ (realGasEntropyFlux A T i) (u x t) :=
      ((contDiffOn_realGasEntropyFlux hU hTSet hρ hA hTDiff hTmem i).differentiableOn
        (by simp)).differentiableAt (hU.mem_nhds hu_mem)
    have hfi_diff : DifferentiableAt ℝ (realGasEulerFlux p i) (u x t) :=
      ((contDiffOn_realGasEulerFlux hU hρ hpC1 i).differentiableOn
        (by simp)).differentiableAt (hU.mem_nhds hu_mem)
    have hFc := (hFi_diff.hasFDerivAt.comp x hDiff_x.hasFDerivAt).fderiv
    have hfc := (hfi_diff.hasFDerivAt.comp x hDiff_x.hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ realGasEntropyFlux A T i (u y t)) x = _ at hFc
    change fderiv ℝ (fun y ↦ realGasEulerFlux p i (u y t)) x = _ at hfc
    rw [partialSpace_apply, partialSpace_apply, hFc, hfc,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact (hpc i (u x t) hu_mem (fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1))).symm
  have hcl := ((isConservationLawSolution_iff U (realGasEulerFlux p) tf u).mp hsol).2 x t ht
  rw [hdt]
  simp_rw [hdx]
  rw [← Finset.sum_congr rfl (fun _ _ ↦ rfl), ← inner_sum, ← inner_add_right, hcl,
    inner_zero_right]

end Papers.arxiv_2603_15112
