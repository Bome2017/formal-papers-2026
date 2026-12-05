module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Continuous Vlasov--Poisson--Fokker--Planck System and Micro--Macro Formulation

Formalization of the continuous Vlasov--Poisson--Fokker--Planck (VPFP) setup in the high-field
regime on $\Omega_x = \mathrm{AddCircle}\ L$ (`[Fact (0 < L)]`) and velocity domain $\mathbb{R}$,
together with the micro--macro decomposition and Section 2 equivalences of `arXiv:2610.25569v1`.

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Moments and spatial derivatives**: `velMomentCont`, `deriv_velMomentCont_eq`,
  `dxDeriv`, `dxDeriv_velMomentCont_mul_eq`, `integral_mul_dxDeriv_add_dxDeriv_mul`,
  `integral_dxDeriv_eq_zero`, `integral_mul_dxDeriv_eq_neg`.
- **Periodic Poisson operator and potential**: `periodicPrimitive`,
  `periodicPrimitiveLift`, `periodicPoisson`, `periodicPoissonCLM`,
  `integral_periodicPoisson_eq_zero`, `dxDeriv_periodicPoisson`,
  `dxDeriv_periodicPoisson_of_integral_eq_zero`, `hasDerivAt_periodicPoisson_eval`,
  `eq_periodicPoisson_of_dxDeriv_eq`, `periodicPotential`,
  `integral_periodicPotential_eq_zero`, `neg_dxDeriv_periodicPotential`,
  `neg_dxDeriv_dxDeriv_periodicPotential`,
  `neg_dxDeriv_dxDeriv_periodicPotential_of_integral_eq_zero`.
- **Shifted Maxwellian and collision operator**: `unitMaxwellian`, `shiftedMaxwellian`,
  `dRhoMaxwellian`, `dEMaxwellian`, `velMomentCont_shiftedMaxwellian`,
  `velMomentCont_mul_shiftedMaxwellian`, `velMomentCont_dRhoMaxwellian`,
  `velMomentCont_dEMaxwellian`, `velMomentCont_mul_dEMaxwellian`, `genFpCollision`,
  `genFpCollision_eq_deriv_shiftedMaxwellian`, `genFpCollision_eq_fokkerPlanck_sub_drift`,
  `genFpCollision_shiftedMaxwellian`, `genFpCollision_add_shiftedMaxwellian`,
  `velMomentCont_genFpCollision_eq_zero`.
- **Continuous equations and equivalences**: `IsVpfpOriginalEq`, `IsVpfpFluxEq`,
  `IsMicroMacroSplit`, `IsContinuousMacroEq`, `IsContinuousMacroUpdate`,
  `IsContinuousMicroEq`, `IsHighFieldLimitEq`, `firstOrderCorrectionRhs`,
  `IsFirstOrderCorrectionEq`, `IsTimeMomentDominated`, `IsSpaceFluxDominated`,
  `IsCollisionFluxDecaying`, `isVpfpOriginalEq_iff_isVpfpFluxEq`,
  `isContinuousMacroEq_continuity_of_vpfpFluxEq`,
  `isContinuousMacroUpdate_of_continuousMacroEq`, `integral_eq_of_isContinuousMacroEq`,
  `isHighFieldLimitEq_of_zero_fluctuation`, `micro_macro_eq_of_vpfpFluxEq`,
  `vpfpFluxEq_of_micro_macro`, `velMomentCont_firstOrderCorrectionRhs_eq_zero`.

## Source correspondence

Coverage of `main_final.tex` (Sections 1 and 2, lines 53–143):
- , : `IsVpfpOriginalEq`,
  `genFpCollision`, `IsVpfpFluxEq`, `isVpfpOriginalEq_iff_isVpfpFluxEq`.
-  & neutrality: `periodicPoisson`, `periodicPotential`,
  `neg_dxDeriv_periodicPotential`, `neg_dxDeriv_dxDeriv_periodicPotential`,
  `eq_periodicPoisson_of_dxDeriv_eq`, `integral_eq_of_isContinuousMacroEq`.
- : `shiftedMaxwellian`.
- , :
  `IsContinuousMacroEq`, `isContinuousMacroEq_continuity_of_vpfpFluxEq`,
  `IsHighFieldLimitEq`, `isHighFieldLimitEq_of_zero_fluctuation`.
- , ,
  , :
  `IsMicroMacroSplit`, `IsContinuousMacroUpdate`, `IsContinuousMicroEq`,
  `micro_macro_eq_of_vpfpFluxEq`, `vpfpFluxEq_of_micro_macro`.
- : `firstOrderCorrectionRhs`,
  `IsFirstOrderCorrectionEq`, `velMomentCont_firstOrderCorrectionRhs_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Velocity Moments and Periodic Spatial Differentiation -/

section VelocityMoment

/-- Continuous velocity moment $\langle z \rangle_v := \int_{\mathbb{R}} z(v)\,dv$. -/
noncomputable def velMomentCont (z : ℝ → ℝ) : ℝ := ∫ v : ℝ, z v

theorem velMomentCont_def (z : ℝ → ℝ) : velMomentCont z = ∫ v : ℝ, z v := rfl
@[simp] theorem velMomentCont_zero : velMomentCont (fun _ ↦ 0) = 0 := by simp [velMomentCont_def]
@[simp] theorem velMomentCont_neg (z : ℝ → ℝ) :
    velMomentCont (fun v ↦ -z v) = -velMomentCont z := by simp [velMomentCont_def, integral_neg]

/-- Linearity of `velMomentCont` under addition. -/
theorem velMomentCont_add {z₁ z₂ : ℝ → ℝ} (hz₁ : Integrable z₁) (hz₂ : Integrable z₂) :
    velMomentCont (fun v ↦ z₁ v + z₂ v) = velMomentCont z₁ + velMomentCont z₂ := by
  simpa only [velMomentCont_def] using integral_add hz₁ hz₂

/-- Linearity of `velMomentCont` under subtraction. -/
theorem velMomentCont_sub {z₁ z₂ : ℝ → ℝ} (hz₁ : Integrable z₁) (hz₂ : Integrable z₂) :
    velMomentCont (fun v ↦ z₁ v - z₂ v) = velMomentCont z₁ - velMomentCont z₂ := by
  simpa only [velMomentCont_def] using integral_sub hz₁ hz₂

/-- Homogeneity of `velMomentCont` under scalar multiplication. -/
theorem velMomentCont_smul (c : ℝ) (z : ℝ → ℝ) :
    velMomentCont (fun v ↦ c * z v) = c * velMomentCont z := by
  simpa only [velMomentCont_def] using integral_const_mul c z

/-- Invariance of `velMomentCont` under almost-everywhere equality. -/
theorem velMomentCont_congr_ae {z₁ z₂ : ℝ → ℝ} (h : z₁ =ᵐ[volume] z₂) :
    velMomentCont z₁ = velMomentCont z₂ := by
  simpa only [velMomentCont_def] using integral_congr_ae h

/-- Differentiating `velMomentCont (F r)` with respect to `r` under an integrable bound. -/
theorem deriv_velMomentCont_eq {F : ℝ → ℝ → ℝ} {t : ℝ} {s : Set ℝ} {b : ℝ → ℝ}
    (hs : s ∈ 𝓝 t) (hmeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) volume)
    (hint : Integrable (F t) volume)
    (hd_meas : AEStronglyMeasurable (fun v ↦ deriv (fun r : ℝ ↦ F r v) t) volume)
    (hb : Integrable b volume)
    (hdiff : ∀ v : ℝ, ∀ r ∈ s, DifferentiableAt ℝ (fun r' : ℝ ↦ F r' v) r)
    (hbound : ∀ v : ℝ, ∀ r ∈ s, ‖deriv (fun r' : ℝ ↦ F r' v) r‖ ≤ b v) :
    Integrable (fun v ↦ deriv (fun r : ℝ ↦ F r v) t) volume ∧
      deriv (fun r : ℝ ↦ velMomentCont (F r)) t =
        velMomentCont (fun v ↦ deriv (fun r : ℝ ↦ F r v) t) := by
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := fun r v ↦ deriv (fun r' : ℝ ↦ F r' v) r) hs hmeas hint hd_meas
    (ae_of_all volume hbound) hb (ae_of_all volume fun v r hr ↦ (hdiff v r hr).hasDerivAt)
  exact ⟨hres.1, hres.2.deriv⟩

end VelocityMoment

section SpatialDeriv

/-- Periodic spatial derivative $\partial_x u(x)$ on `AddCircle L`. -/
noncomputable def dxDeriv (L : ℝ) (u : AddCircle L → ℝ) (x : AddCircle L) : ℝ :=
  deriv (fun s : ℝ ↦ u (x + (s : AddCircle L))) 0

theorem dxDeriv_def (L : ℝ) (u : AddCircle L → ℝ) (x : AddCircle L) :
    dxDeriv L u x = deriv (fun s : ℝ ↦ u (x + (s : AddCircle L))) 0 := rfl

/-- Evaluation of `dxDeriv` at a real representative coincides with the real derivative. -/
theorem dxDeriv_coe (L : ℝ) (u : AddCircle L → ℝ) (t : ℝ) :
    dxDeriv L u (t : AddCircle L) = deriv (fun s : ℝ ↦ u (s : AddCircle L)) t := by
  have hfun : (fun s : ℝ ↦ u ((t : AddCircle L) + (s : AddCircle L))) =
      fun s : ℝ ↦ u (((t + s : ℝ) : AddCircle L)) := funext fun s ↦ by rw [AddCircle.coe_add]
  rw [dxDeriv_def, hfun, deriv_comp_const_add (fun r : ℝ ↦ u (r : AddCircle L)) t 0, add_zero]

/-- `dxDeriv` evaluated from a `HasDerivAt` witness along the real lift. -/
theorem dxDeriv_coe_eq_of_hasDerivAt {L : ℝ} {u : AddCircle L → ℝ} {d t : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ u (s : AddCircle L)) d t) :
    dxDeriv L u (t : AddCircle L) = d := by rw [dxDeriv_coe, h.deriv]

@[simp] theorem dxDeriv_const (L c : ℝ) (x : AddCircle L) : dxDeriv L (fun _ ↦ c) x = 0 := by
  simp [dxDeriv_def]
@[simp] theorem dxDeriv_neg (L : ℝ) (u : AddCircle L → ℝ) (x : AddCircle L) :
    dxDeriv L (fun y ↦ -u y) x = -dxDeriv L u x := by simp [dxDeriv_def]

/-- Scalar multiplication rule for `dxDeriv`. -/
theorem dxDeriv_smul (L c : ℝ) (u : AddCircle L → ℝ) (x : AddCircle L) :
    dxDeriv L (fun y ↦ c * u y) x = c * dxDeriv L u x := by
  simp [dxDeriv_def, deriv_const_mul_field]

/-- Sum rule for `dxDeriv`. -/
theorem dxDeriv_add {L : ℝ} {u v : AddCircle L → ℝ} {x : AddCircle L}
    (hu : DifferentiableAt ℝ (fun s : ℝ ↦ u (x + (s : AddCircle L))) 0)
    (hv : DifferentiableAt ℝ (fun s : ℝ ↦ v (x + (s : AddCircle L))) 0) :
    dxDeriv L (fun y ↦ u y + v y) x = dxDeriv L u x + dxDeriv L v x := by
  simpa only [dxDeriv_def] using deriv_fun_add hu hv

/-- Difference rule for `dxDeriv`. -/
theorem dxDeriv_sub {L : ℝ} {u v : AddCircle L → ℝ} {x : AddCircle L}
    (hu : DifferentiableAt ℝ (fun s : ℝ ↦ u (x + (s : AddCircle L))) 0)
    (hv : DifferentiableAt ℝ (fun s : ℝ ↦ v (x + (s : AddCircle L))) 0) :
    dxDeriv L (fun y ↦ u y - v y) x = dxDeriv L u x - dxDeriv L v x := by
  simpa only [dxDeriv_def] using deriv_fun_sub hu hv

/-- Product rule for `dxDeriv`. -/
theorem dxDeriv_mul {L : ℝ} {u v : AddCircle L → ℝ} {x : AddCircle L}
    (hu : DifferentiableAt ℝ (fun s : ℝ ↦ u (x + (s : AddCircle L))) 0)
    (hv : DifferentiableAt ℝ (fun s : ℝ ↦ v (x + (s : AddCircle L))) 0) :
    dxDeriv L (fun y ↦ u y * v y) x = dxDeriv L u x * v x + u x * dxDeriv L v x := by
  simpa only [dxDeriv_def, AddCircle.coe_zero, add_zero] using deriv_fun_mul hu hv

private lemma hasDerivAt_coe_of_diff {L : ℝ} {u : AddCircle L → ℝ}
    (hu : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ u (s : AddCircle L)) t) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (s : AddCircle L)) (dxDeriv L u (t : AddCircle L)) t := by
  rw [dxDeriv_coe]; exact (hu t).hasDerivAt

private lemma boundary_mul_sub_eq_zero {L : ℝ} (u v : AddCircle L → ℝ) :
    u (L : AddCircle L) * v (L : AddCircle L) -
      u ((0 : ℝ) : AddCircle L) * v ((0 : ℝ) : AddCircle L) = 0 := by
  rw [AddCircle.coe_period, AddCircle.coe_zero, sub_self]

/-- Differentiation under `dxDeriv` of `y ↦ velMomentCont (fun v ↦ v * F y v)`. -/
theorem dxDeriv_velMomentCont_mul_eq {L : ℝ} {F : AddCircle L → ℝ → ℝ} {x : AddCircle L}
    {s : Set ℝ} {b : ℝ → ℝ} (hs : s ∈ 𝓝 (0 : ℝ))
    (hmeas : ∀ᶠ (r : ℝ) in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun v ↦ v * F (x + (r : AddCircle L)) v) volume)
    (hint : Integrable (fun v ↦ v * F x v) volume)
    (hd_meas : AEStronglyMeasurable (fun v ↦ v * dxDeriv L (fun y ↦ F y v) x) volume)
    (hb : Integrable b volume)
    (hdiff : ∀ v : ℝ, ∀ r ∈ s, DifferentiableAt ℝ (fun r' : ℝ ↦ F (x + (r' : AddCircle L)) v) r)
    (hbound : ∀ v : ℝ, ∀ r ∈ s,
      ‖v * dxDeriv L (fun y ↦ F y v) (x + (r : AddCircle L))‖ ≤ b v) :
    Integrable (fun v ↦ v * dxDeriv L (fun y ↦ F y v) x) volume ∧
      dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * F y v)) x =
        velMomentCont (fun v ↦ v * dxDeriv L (fun y ↦ F y v) x) := by
  let G : ℝ → ℝ → ℝ := fun r v ↦ v * F (x + (r : AddCircle L)) v
  have hderivG : ∀ v r : ℝ,
      deriv (fun r' : ℝ ↦ G r' v) r = v * dxDeriv L (fun y ↦ F y v) (x + (r : AddCircle L)) := by
    intro v r
    have hshift : (fun r' : ℝ ↦ F (x + (r' : AddCircle L)) v) =
        fun r' : ℝ ↦ F ((x + (r : AddCircle L)) + ((r' - r : ℝ) : AddCircle L)) v :=
      funext fun r' ↦ by rw [AddCircle.coe_sub, add_assoc, add_sub_cancel]
    have hd2 : deriv (fun r' : ℝ ↦ F (x + (r' : AddCircle L)) v) r =
        dxDeriv L (fun y ↦ F y v) (x + (r : AddCircle L)) := by
      rw [dxDeriv_def, hshift]; simpa only [sub_self] using deriv_comp_sub_const
        (fun u : ℝ ↦ F ((x + (r : AddCircle L)) + (u : AddCircle L)) v) r r
    rw [deriv_const_mul_field v, hd2]
  have hG0 : ∀ v : ℝ, deriv (fun r : ℝ ↦ G r v) 0 = v * dxDeriv L (fun y ↦ F y v) x := fun v ↦ by
    rw [hderivG v 0, AddCircle.coe_zero, add_zero]
  obtain ⟨hIntG, hDerivEq⟩ := deriv_velMomentCont_eq hs hmeas
    (by simpa [G, AddCircle.coe_zero, add_zero] using hint)
    (hd_meas.congr (ae_of_all volume fun v ↦ (hG0 v).symm)) hb
    (fun v r hr ↦ (hdiff v r hr).const_mul v)
    (fun v r hr ↦ by rw [hderivG v r]; exact hbound v r hr)
  refine ⟨hIntG.congr (ae_of_all volume hG0), ?_⟩
  change deriv (fun r : ℝ ↦ velMomentCont (G r)) 0 = _
  rw [hDerivEq]; exact velMomentCont_congr_ae (ae_of_all volume hG0)

/-- Periodic integration by parts product identity on `AddCircle L`. -/
theorem integral_mul_dxDeriv_add_dxDeriv_mul {L : ℝ} [Fact (0 < L)] {u v : AddCircle L → ℝ}
    (hu : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ u (s : AddCircle L)) t)
    (hv : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ v (s : AddCircle L)) t)
    (hu' : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L u (t : AddCircle L)) volume 0 L)
    (hv' : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L v (t : AddCircle L)) volume 0 L) :
    ∫ x : AddCircle L, (u x * dxDeriv L v x + dxDeriv L u x * v x) = 0 := by
  rw [← AddCircle.intervalIntegral_preimage L 0, zero_add]
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub
    (fun t _ ↦ hasDerivAt_coe_of_diff hu t) (fun t _ ↦ hasDerivAt_coe_of_diff hv t) hu' hv'
  rw [boundary_mul_sub_eq_zero u v] at hibp; simpa only [add_comm] using hibp

/-- The integral of a periodic spatial derivative over `AddCircle L` vanishes. -/
theorem integral_dxDeriv_eq_zero {L : ℝ} [Fact (0 < L)] {u : AddCircle L → ℝ}
    (hu : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ u (s : AddCircle L)) t)
    (hu' : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L u (t : AddCircle L)) volume 0 L) :
    ∫ x : AddCircle L, dxDeriv L u x = 0 := by
  have h1' : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L (fun _ ↦ (1 : ℝ)) (t : AddCircle L))
      volume 0 L := by simp only [dxDeriv_const]; exact intervalIntegrable_const
  simpa only [dxDeriv_const, mul_zero, zero_add, mul_one] using
    integral_mul_dxDeriv_add_dxDeriv_mul hu (fun _ ↦ differentiableAt_const 1) hu' h1'

/-- Periodic integration by parts on `AddCircle L`. -/
theorem integral_mul_dxDeriv_eq_neg {L : ℝ} [Fact (0 < L)] {u v : AddCircle L → ℝ}
    (hu : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ u (s : AddCircle L)) t)
    (hv : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ v (s : AddCircle L)) t)
    (hu' : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L u (t : AddCircle L)) volume 0 L)
    (hv' : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L v (t : AddCircle L)) volume 0 L) :
    ∫ x : AddCircle L, u x * dxDeriv L v x = -∫ x : AddCircle L, dxDeriv L u x * v x := by
  rw [← AddCircle.intervalIntegral_preimage L 0, ← AddCircle.intervalIntegral_preimage L 0,
    zero_add]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ hasDerivAt_coe_of_diff hu t) (fun t _ ↦ hasDerivAt_coe_of_diff hv t) hu' hv'
  rwa [boundary_mul_sub_eq_zero u v, zero_sub] at hibp

end SpatialDeriv

/-! ### 2. Periodic Poisson Operator and Electrostatic Potential -/

section PoissonOperator

private lemma cont_int_ac {L : ℝ} [Fact (0 < L)] {f : AddCircle L → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private lemma integral_const_ac {L : ℝ} [hL : Fact (0 < L)] (c : ℝ) :
    ∫ _ : AddCircle L, c = L * c := by
  rw [integral_const, Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hL.out.le,
    smul_eq_mul]

/-- Real primitive of the zero-mean projection of `q` starting at `0`. -/
noncomputable def periodicPrimitive (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) (y : ℝ) : ℝ :=
  ∫ s in 0..y, (q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z)

theorem periodicPrimitive_def (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) (y : ℝ) :
    periodicPrimitive L q y =
      ∫ s in 0..y, (q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z) := rfl

private lemma cont_sub_mean {L : ℝ} [Fact (0 < L)] (q : C(AddCircle L, ℝ)) :
    Continuous (fun s : ℝ ↦ q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z) :=
  (q.continuous.comp (AddCircle.continuous_mk' L)).sub continuous_const

/-- Periodicity of `periodicPrimitive L q` with period `L`. -/
theorem periodicPrimitive_periodic (L : ℝ) [hL : Fact (0 < L)] (q : C(AddCircle L, ℝ)) :
    Function.Periodic (periodicPrimitive L q) L := fun y ↦ by
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun s : ℝ ↦ q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z) volume a b :=
    fun a b ↦ ((q.continuous.comp (AddCircle.continuous_mk' L)).sub
      continuous_const).intervalIntegrable a b
  have hper : Function.Periodic
      (fun s : ℝ ↦ q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z) L :=
    fun s ↦ by dsimp only; rw [AddCircle.coe_add_period]
  have hqc : IntervalIntegrable (fun s : ℝ ↦ q (s : AddCircle L)) volume 0 L :=
    (q.continuous.comp (AddCircle.continuous_mk' L)).intervalIntegrable 0 L
  have hper_int : ∫ s in 0..L, q (s : AddCircle L) = ∫ z : AddCircle L, q z := by
    simpa only [zero_add] using AddCircle.intervalIntegral_preimage L 0 q
  have h0L : ∫ s in 0..L, (q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z) = 0 := by
    rw [intervalIntegral.integral_sub hqc intervalIntegrable_const, hper_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hL.out.ne', one_mul, sub_self]
  rw [periodicPrimitive_def, periodicPrimitive_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 y) (hint y (y + L)),
    hper.intervalIntegral_add_eq y 0, zero_add, h0L, add_zero]

/-- Continuous periodic primitive of the zero-mean projection of `q` on `AddCircle L`. -/
noncomputable def periodicPrimitiveLift (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) :
    C(AddCircle L, ℝ) where
  toFun := (periodicPrimitive_periodic L q).lift
  continuous_toFun := Continuous.quotient_liftOn'
    (intervalIntegral.continuous_primitive (fun a b ↦
      ((q.continuous.comp (AddCircle.continuous_mk' L)).sub
        continuous_const).intervalIntegrable a b) 0) _

@[simp, grind =]
theorem periodicPrimitiveLift_coe (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) (t : ℝ) :
    periodicPrimitiveLift L q (t : AddCircle L) =
      ∫ s in 0..t, (q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z) := rfl

private lemma pLift_add {L : ℝ} [Fact (0 < L)] (q₁ q₂ : C(AddCircle L, ℝ)) :
    periodicPrimitiveLift L (q₁ + q₂) =
      periodicPrimitiveLift L q₁ + periodicPrimitiveLift L q₂ := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H y =>
    have hi : ∫ z : AddCircle L, (q₁ + q₂) z = (∫ z, q₁ z) + ∫ z, q₂ z :=
      integral_add (cont_int_ac q₁.continuous) (cont_int_ac q₂.continuous)
    simp only [periodicPrimitiveLift_coe]
    rw [ContinuousMap.add_apply, periodicPrimitiveLift_coe, periodicPrimitiveLift_coe,
      ← intervalIntegral.integral_add ((cont_sub_mean q₁).intervalIntegrable 0 y)
        ((cont_sub_mean q₂).intervalIntegrable 0 y)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hi]; simp only [ContinuousMap.add_apply]; ring

private lemma pLift_smul {L : ℝ} [Fact (0 < L)] (c : ℝ) (q : C(AddCircle L, ℝ)) :
    periodicPrimitiveLift L (c • q) = c • periodicPrimitiveLift L q := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H y =>
    have hi : ∫ z : AddCircle L, (c • q) z = c * ∫ z : AddCircle L, q z := by
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using integral_const_mul c q
    simp only [periodicPrimitiveLift_coe]
    rw [ContinuousMap.smul_apply, smul_eq_mul, periodicPrimitiveLift_coe,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hi]; simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring

/-- Zero-mean periodic Poisson operator $\mathcal{P} = -\partial_x (-\partial_{xx})^{-1}$. -/
noncomputable def periodicPoisson (L : ℝ) [Fact (0 < L)] :
    C(AddCircle L, ℝ) →ₗ[ℝ] C(AddCircle L, ℝ) where
  toFun q := periodicPrimitiveLift L q -
    ContinuousMap.const (AddCircle L) (L⁻¹ * ∫ z : AddCircle L, periodicPrimitiveLift L q z)
  map_add' q₁ q₂ := by
    ext x; have hl := pLift_add q₁ q₂
    have hi : ∫ z : AddCircle L, periodicPrimitiveLift L (q₁ + q₂) z =
        (∫ z, periodicPrimitiveLift L q₁ z) + ∫ z, periodicPrimitiveLift L q₂ z := by
      rw [hl]; exact integral_add (cont_int_ac (periodicPrimitiveLift L q₁).continuous)
        (cont_int_ac (periodicPrimitiveLift L q₂).continuous)
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply]
    rw [hi, hl]; simp only [ContinuousMap.add_apply]; ring
  map_smul' c q := by
    ext x; have hl := pLift_smul c q
    have hi : ∫ z : AddCircle L, periodicPrimitiveLift L (c • q) z =
        c * ∫ z, periodicPrimitiveLift L q z := by
      rw [hl]; simpa only [ContinuousMap.smul_apply, smul_eq_mul] using
        integral_const_mul c (periodicPrimitiveLift L q)
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply,
      RingHom.id_apply, smul_eq_mul]
    rw [hi, hl]; simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring

theorem periodicPoisson_def (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) :
    periodicPoisson L q = periodicPrimitiveLift L q -
      ContinuousMap.const (AddCircle L) (L⁻¹ * ∫ z : AddCircle L, periodicPrimitiveLift L q z) :=
  rfl

@[simp, grind =]
theorem periodicPoisson_apply (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) (x : AddCircle L) :
    periodicPoisson L q x = (periodicPrimitiveLift L q x) -
      L⁻¹ * ∫ z : AddCircle L, periodicPrimitiveLift L q z := rfl

theorem periodicPoisson_coe (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) (t : ℝ) :
    periodicPoisson L q (t : AddCircle L) =
      (∫ s in 0..t, (q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z)) -
        L⁻¹ * ∫ z : AddCircle L, periodicPrimitiveLift L q z := by
  rw [periodicPoisson_apply, periodicPrimitiveLift_coe]

/-- The periodic Poisson output `periodicPoisson L q` has zero spatial mean. -/
theorem integral_periodicPoisson_eq_zero (L : ℝ) [hL : Fact (0 < L)] (q : C(AddCircle L, ℝ)) :
    ∫ x : AddCircle L, periodicPoisson L q x = 0 := by
  simp_rw [periodicPoisson_apply]
  rw [integral_sub (cont_int_ac (periodicPrimitiveLift L q).continuous) (integrable_const _),
    integral_const_ac, ← mul_assoc, mul_inv_cancel₀ hL.out.ne', one_mul, sub_self]

/-- Real-coordinate differentiability of `periodicPoisson L q`. -/
theorem hasDerivAt_periodicPoisson_coe (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ periodicPoisson L q (s : AddCircle L))
      (q (t : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z) t := by
  have hc := cont_sub_mean q
  have hd : HasDerivAt (periodicPrimitive L q)
      (q (t : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  have heq : (fun s : ℝ ↦ periodicPoisson L q (s : AddCircle L)) =
      fun s : ℝ ↦ periodicPrimitive L q s -
        L⁻¹ * ∫ z : AddCircle L, periodicPrimitiveLift L q z :=
    funext (periodicPoisson_coe L q)
  rw [heq]; exact hd.sub_const _

/-- Pointwise spatial differentiability of `periodicPoisson L q` in `dxDeriv`. -/
theorem differentiableAt_periodicPoisson (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ))
    (x : AddCircle L) :
    DifferentiableAt ℝ (fun s : ℝ ↦ periodicPoisson L q (x + (s : AddCircle L))) 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    have hfun : (fun s : ℝ ↦ periodicPoisson L q ((t : AddCircle L) + (s : AddCircle L))) =
        fun s : ℝ ↦ periodicPoisson L q ((t + s : ℝ) : AddCircle L) :=
      funext fun s ↦ by rw [AddCircle.coe_add]
    rw [hfun]
    exact ((hasDerivAt_periodicPoisson_coe L q (t + 0)).comp_const_add t 0).differentiableAt

/-- Spatial derivative of `periodicPoisson L q` equals the zero-mean projection of `q`. -/
theorem dxDeriv_periodicPoisson (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ))
    (x : AddCircle L) : dxDeriv L (periodicPoisson L q) x = q x - L⁻¹ * ∫ z : AddCircle L, q z := by
  induction x using QuotientAddGroup.induction_on with
  | H t => exact dxDeriv_coe_eq_of_hasDerivAt (hasDerivAt_periodicPoisson_coe L q t)

/-- For any zero-mean `q`, `dxDeriv L (periodicPoisson L q) x = q x`. -/
theorem dxDeriv_periodicPoisson_of_integral_eq_zero (L : ℝ) [Fact (0 < L)]
    {q : C(AddCircle L, ℝ)} (hq : ∫ z : AddCircle L, q z = 0) (x : AddCircle L) :
    dxDeriv L (periodicPoisson L q) x = q x := by
  rw [dxDeriv_periodicPoisson, hq, mul_zero, sub_zero]

private lemma inv_mul_int_abs_le {L : ℝ} [hL : Fact (0 < L)] {f : AddCircle L → ℝ}
    (hf : Continuous f) {B : ℝ} (hB : ∀ x : AddCircle L, |f x| ≤ B) :
    |L⁻¹ * ∫ z : AddCircle L, f z| ≤ B := by
  have hL0 : 0 ≤ L := hL.out.le
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL0)]
  calc L⁻¹ * |∫ z : AddCircle L, f z|
      ≤ L⁻¹ * ∫ z : AddCircle L, |f z| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hL0)
    _ ≤ L⁻¹ * ∫ _ : AddCircle L, B := mul_le_mul_of_nonneg_left
        (integral_mono (cont_int_ac hf.abs) (integrable_const _) hB) (inv_nonneg.mpr hL0)
    _ = B := by rw [integral_const_ac, ← mul_assoc, inv_mul_cancel₀ hL.out.ne', one_mul]

/-- Operator norm bound `‖periodicPoisson L q‖ ≤ (4 * L) * ‖q‖`. -/
theorem norm_periodicPoisson_le (L : ℝ) [hL : Fact (0 < L)] (q : C(AddCircle L, ℝ)) :
    ‖periodicPoisson L q‖ ≤ (4 * L) * ‖q‖ := by
  have hL0 : 0 < L := hL.out
  rw [ContinuousMap.norm_le _ (by positivity)]
  have hq : ∀ z, |q z| ≤ ‖q‖ := fun z ↦ by simpa only [Real.norm_eq_abs] using q.norm_coe_le_norm z
  have hmean := inv_mul_int_abs_le q.continuous hq
  have hlift_b : ∀ x : AddCircle L, |periodicPrimitiveLift L q x| ≤ (2 * L) * ‖q‖ := by
    intro x; obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ioc x
    rw [periodicPrimitiveLift_coe, intervalIntegral.integral_of_le ht.1.le]
    calc |∫ s in Ioc 0 t, (q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z)|
        ≤ ∫ s in Ioc 0 t, |q (s : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc 0 t, (2 * ‖q‖) := setIntegral_mono_on
          ((cont_sub_mean q).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ ↦ by
            linarith [abs_sub (q (s : AddCircle L)) (L⁻¹ * ∫ z : AddCircle L, q z),
              hq (s : AddCircle L), hmean]
      _ = t * (2 * ‖q‖) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht.1.le, smul_eq_mul]
      _ ≤ (2 * L) * ‖q‖ := by nlinarith [ht.2, norm_nonneg q]
  have hlift_m := inv_mul_int_abs_le (periodicPrimitiveLift L q).continuous hlift_b
  intro x; rw [Real.norm_eq_abs, periodicPoisson_apply]
  linarith [abs_sub (periodicPrimitiveLift L q x)
    (L⁻¹ * ∫ z : AddCircle L, periodicPrimitiveLift L q z), hlift_b x, hlift_m]

/-- Continuous linear map packaging `periodicPoisson L` on `C(AddCircle L, ℝ)`. -/
noncomputable def periodicPoissonCLM (L : ℝ) [Fact (0 < L)] :
    C(AddCircle L, ℝ) →L[ℝ] C(AddCircle L, ℝ) :=
  (periodicPoisson L).mkContinuous (4 * L) (norm_periodicPoisson_le L)

@[simp, grind =] theorem periodicPoissonCLM_apply (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) :
    periodicPoissonCLM L q = periodicPoisson L q := rfl

/-- Time differentiation commutes with `periodicPoisson L`. -/
theorem hasDerivAt_periodicPoisson_eval {L : ℝ} [Fact (0 < L)] {ρ : ℝ → C(AddCircle L, ℝ)}
    {ρ_t : C(AddCircle L, ℝ)} {t : ℝ} (hρ : HasDerivAt ρ ρ_t t) (η : C(AddCircle L, ℝ))
    (x : AddCircle L) :
    HasDerivAt (fun s : ℝ ↦ periodicPoisson L (ρ s - η) x) (periodicPoisson L ρ_t x) t := by
  have hclm := (ContinuousMap.evalCLM ℝ x : C(AddCircle L, ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    t ((periodicPoissonCLM L).hasFDerivAt.comp_hasDerivAt t (hρ.sub_const η))
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, periodicPoissonCLM_apply] using hclm

/-- Uniqueness of the zero-mean periodic primitive. -/
theorem eq_periodicPoisson_of_dxDeriv_eq {L : ℝ} [hL : Fact (0 < L)] {q u : C(AddCircle L, ℝ)}
    (hu_mean : ∫ z : AddCircle L, u z = 0)
    (hu_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ u (s : AddCircle L)) t)
    (hu_dx : ∀ x : AddCircle L, dxDeriv L u x = q x - L⁻¹ * ∫ z : AddCircle L, q z) :
    u = periodicPoisson L q := by
  let w : C(AddCircle L, ℝ) := u - periodicPoisson L q
  have hw_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ w (s : AddCircle L)) 0 t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ u (s : AddCircle L))
        (q (t : AddCircle L) - L⁻¹ * ∫ z : AddCircle L, q z) t := by
      have h1 := (hu_diff t).hasDerivAt; rwa [← dxDeriv_coe, hu_dx] at h1
    convert hd1.sub (hasDerivAt_periodicPoisson_coe L q t) using 1; exact (sub_self _).symm
  have hw_diff : Differentiable ℝ (fun s : ℝ ↦ w (s : AddCircle L)) :=
    fun s ↦ (hw_d s).differentiableAt
  have hw_der : ∀ s : ℝ, deriv (fun r : ℝ ↦ w (r : AddCircle L)) s = 0 := fun s ↦ (hw_d s).deriv
  have hw_c : ∀ x : AddCircle L, w x = w 0 := fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | H t => simpa only [AddCircle.coe_zero] using is_const_of_deriv_eq_zero hw_diff hw_der t 0
  have hw_int : ∫ x : AddCircle L, w x = 0 := by
    simp only [w, ContinuousMap.sub_apply]
    rw [integral_sub (cont_int_ac u.continuous) (cont_int_ac (periodicPoisson L q).continuous),
      hu_mean, integral_periodicPoisson_eq_zero, sub_zero]
  have hmul : L * w 0 = 0 := by
    rw [← integral_const_ac, ← hw_int]
    exact integral_congr_ae (ae_of_all volume fun x ↦ (hw_c x).symm)
  have hw0 : w 0 = 0 := (mul_eq_zero.mp hmul).resolve_left hL.out.ne'
  ext x; exact sub_eq_zero.mp ((hw_c x).trans hw0)

/-- Zero-mean periodic electrostatic potential $\psi = -(-\partial_{xx})^{-1} q$. -/
noncomputable def periodicPotential (L : ℝ) [Fact (0 < L)] :
    C(AddCircle L, ℝ) →ₗ[ℝ] C(AddCircle L, ℝ) :=
  -(periodicPoisson L).comp (periodicPoisson L)

theorem periodicPotential_def (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) :
    periodicPotential L q = -periodicPoisson L (periodicPoisson L q) := rfl

@[simp, grind =]
theorem periodicPotential_apply (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) (x : AddCircle L) :
    periodicPotential L q x =
      (L⁻¹ * ∫ z : AddCircle L, periodicPrimitiveLift L (periodicPoisson L q) z) -
        periodicPrimitiveLift L (periodicPoisson L q) x := by
  rw [periodicPotential_def, ContinuousMap.neg_apply, periodicPoisson_apply, neg_sub]

theorem periodicPotential_eq (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) (x : AddCircle L) :
    periodicPotential L q x = -periodicPoisson L (periodicPoisson L q) x := rfl

/-- The electrostatic potential `periodicPotential L q` has zero spatial mean. -/
theorem integral_periodicPotential_eq_zero (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ)) :
    ∫ x : AddCircle L, periodicPotential L q x = 0 := by
  simp_rw [periodicPotential_eq]; rw [integral_neg, integral_periodicPoisson_eq_zero, neg_zero]

/-- Poisson field relation $E = -\partial_x \psi$ for `periodicPotential`. -/
theorem neg_dxDeriv_periodicPotential (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ))
    (x : AddCircle L) : -dxDeriv L (periodicPotential L q) x = periodicPoisson L q x := by
  change -dxDeriv L (fun y ↦ -periodicPoisson L (periodicPoisson L q) y) x = _
  rw [dxDeriv_neg, neg_neg]
  exact dxDeriv_periodicPoisson_of_integral_eq_zero L (integral_periodicPoisson_eq_zero L q) x

/-- Second-order Poisson identity $-\partial_{xx}\psi = q - L^{-1}\int q$. -/
theorem neg_dxDeriv_dxDeriv_periodicPotential (L : ℝ) [Fact (0 < L)] (q : C(AddCircle L, ℝ))
    (x : AddCircle L) :
    -dxDeriv L (dxDeriv L (periodicPotential L q)) x = q x - L⁻¹ * ∫ z : AddCircle L, q z := by
  have h1 : dxDeriv L (periodicPotential L q) = fun y ↦ -periodicPoisson L q y :=
    funext fun y ↦ by rw [← neg_dxDeriv_periodicPotential L q y, neg_neg]
  rw [h1, dxDeriv_neg, neg_neg, dxDeriv_periodicPoisson]

/-- Under spatial neutrality $\int q = 0$, $-\partial_{xx} \psi = q$. -/
theorem neg_dxDeriv_dxDeriv_periodicPotential_of_integral_eq_zero (L : ℝ) [Fact (0 < L)]
    {q : C(AddCircle L, ℝ)} (hq : ∫ z : AddCircle L, q z = 0) (x : AddCircle L) :
    -dxDeriv L (dxDeriv L (periodicPotential L q)) x = q x := by
  rw [neg_dxDeriv_dxDeriv_periodicPotential, hq, mul_zero, sub_zero]

private noncomputable def spatialIntegralCLM (L : ℝ) [Fact (0 < L)] :
    C(AddCircle L, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x : AddCircle L, u x
      map_add' := fun u v ↦ integral_add (cont_int_ac u.continuous) (cont_int_ac v.continuous)
      map_smul' := fun c u ↦ by
        simpa only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply] using
          integral_const_mul c u }
    L fun u ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ x : AddCircle L, u x|
          ≤ ∫ x : AddCircle L, |u x| := abs_integral_le_integral_abs
        _ ≤ ∫ _ : AddCircle L, ‖u‖ := integral_mono (cont_int_ac u.continuous.abs)
            (integrable_const _) fun x ↦ by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm x
        _ = L * ‖u‖ := integral_const_ac ‖u‖

private lemma spatialIntegralCLM_apply {L : ℝ} [Fact (0 < L)] (u : C(AddCircle L, ℝ)) :
    spatialIntegralCLM L u = ∫ x : AddCircle L, u x := rfl

end PoissonOperator

/-! ### 3. Shifted Maxwellian, Gaussian Moments, and Collision Operator -/

section Maxwellian

/-- Unit-mass shifted Maxwellian $M_1(E, v) := \frac{1}{\sqrt{2\pi}} \exp(-(v - E)^2 / 2)$. -/
noncomputable def unitMaxwellian (E v : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E) ^ 2) / 2)

theorem unitMaxwellian_def (E v : ℝ) :
    unitMaxwellian E v = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E) ^ 2) / 2) := rfl

/-- Shifted Maxwellian $M(\rho, E, v) := \frac{\rho}{\sqrt{2\pi}} \exp(-(v - E)^2 / 2)$. -/
noncomputable def shiftedMaxwellian (ρ E v : ℝ) : ℝ :=
  (ρ / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E) ^ 2) / 2)

theorem shiftedMaxwellian_def (ρ E v : ℝ) :
    shiftedMaxwellian ρ E v =
      (ρ / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E) ^ 2) / 2) := rfl

@[simp, grind =] theorem shiftedMaxwellian_zero (E v : ℝ) : shiftedMaxwellian 0 E v = 0 := by
  simp [shiftedMaxwellian_def]
@[simp, grind =] theorem shiftedMaxwellian_one (E v : ℝ) :
    shiftedMaxwellian 1 E v = unitMaxwellian E v := rfl
theorem shiftedMaxwellian_eq_mul_unitMaxwellian (ρ E v : ℝ) :
    shiftedMaxwellian ρ E v = ρ * unitMaxwellian E v := by
  rw [shiftedMaxwellian_def, unitMaxwellian_def]; ring

/-- Partial derivative $\partial_\rho M(\rho, E, v) = M_1(E, v)$. -/
noncomputable def dRhoMaxwellian (E v : ℝ) : ℝ := unitMaxwellian E v
theorem dRhoMaxwellian_def (E v : ℝ) :
    dRhoMaxwellian E v = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E) ^ 2) / 2) := rfl
theorem dRhoMaxwellian_eq_unitMaxwellian (E v : ℝ) : dRhoMaxwellian E v = unitMaxwellian E v := rfl

/-- Partial derivative $\partial_E M(\rho, E, v) = (v - E) M(\rho, E, v)$. -/
noncomputable def dEMaxwellian (ρ E v : ℝ) : ℝ := (v - E) * shiftedMaxwellian ρ E v
theorem dEMaxwellian_def (ρ E v : ℝ) :
    dEMaxwellian ρ E v = (v - E) * shiftedMaxwellian ρ E v := rfl
@[simp, grind =] theorem dEMaxwellian_zero (E v : ℝ) : dEMaxwellian 0 E v = 0 := by
  simp [dEMaxwellian_def]

/-- Strict positivity of `unitMaxwellian E v`. -/
theorem unitMaxwellian_pos (E v : ℝ) : 0 < unitMaxwellian E v := by
  rw [unitMaxwellian_def]; positivity

/-- Strict positivity of `dRhoMaxwellian E v`. -/
theorem dRhoMaxwellian_pos (E v : ℝ) : 0 < dRhoMaxwellian E v := unitMaxwellian_pos E v

/-- Strict positivity of `shiftedMaxwellian ρ E v` when `0 < ρ`. -/
theorem shiftedMaxwellian_pos {ρ : ℝ} (hρ : 0 < ρ) (E v : ℝ) : 0 < shiftedMaxwellian ρ E v := by
  rw [shiftedMaxwellian_eq_mul_unitMaxwellian]; exact mul_pos hρ (unitMaxwellian_pos E v)

/-- Nonnegativity of `shiftedMaxwellian ρ E v` when `0 ≤ ρ`. -/
theorem shiftedMaxwellian_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (E v : ℝ) : 0 ≤ shiftedMaxwellian ρ E v := by
  rw [shiftedMaxwellian_eq_mul_unitMaxwellian]; exact mul_nonneg hρ (unitMaxwellian_pos E v).le

/-- Derivative of `r ↦ shiftedMaxwellian r E v` with respect to `ρ`. -/
theorem hasDerivAt_shiftedMaxwellian_rho (ρ E v : ℝ) :
    HasDerivAt (fun r : ℝ ↦ shiftedMaxwellian r E v) (dRhoMaxwellian E v) ρ := by
  have hfun : (fun r : ℝ ↦ shiftedMaxwellian r E v) = fun r : ℝ ↦ r * dRhoMaxwellian E v :=
    funext fun r ↦ by rw [shiftedMaxwellian_eq_mul_unitMaxwellian, dRhoMaxwellian_eq_unitMaxwellian]
  rw [hfun]; simpa only [one_mul] using (hasDerivAt_id' ρ).mul_const (dRhoMaxwellian E v)

/-- Derivative of `e ↦ shiftedMaxwellian ρ e v` with respect to `E`. -/
theorem hasDerivAt_shiftedMaxwellian_E (ρ E v : ℝ) :
    HasDerivAt (fun e : ℝ ↦ shiftedMaxwellian ρ e v) (dEMaxwellian ρ E v) E := by
  have hsq : HasDerivAt (fun e : ℝ ↦ -((v - e) ^ 2) / 2) (v - E) E := by
    convert ((((hasDerivAt_id' E).const_sub v).pow 2).neg).div_const 2 using 1; ring
  convert (hsq.exp).const_mul (ρ / Real.sqrt (2 * Real.pi)) using 1
  · funext e; rw [shiftedMaxwellian_def]
  · rw [dEMaxwellian_def, shiftedMaxwellian_def]; ring

/-- Velocity derivative of `w ↦ shiftedMaxwellian ρ E w`. -/
theorem hasDerivAt_shiftedMaxwellian_v (ρ E v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ shiftedMaxwellian ρ E w) (-(v - E) * shiftedMaxwellian ρ E v) v := by
  have hsq : HasDerivAt (fun w : ℝ ↦ -((w - E) ^ 2) / 2) (-(v - E)) v := by
    convert ((((hasDerivAt_id' v).sub_const E).pow 2).neg).div_const 2 using 1; ring
  convert (hsq.exp).const_mul (ρ / Real.sqrt (2 * Real.pi)) using 1
  · funext w; rw [shiftedMaxwellian_def]
  · rw [shiftedMaxwellian_def]; ring

/-- Velocity derivative of `w ↦ unitMaxwellian E w`. -/
theorem hasDerivAt_unitMaxwellian_v (E v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ unitMaxwellian E w) (-(v - E) * unitMaxwellian E v) v :=
  hasDerivAt_shiftedMaxwellian_v 1 E v

/-- Chain rule for `s ↦ shiftedMaxwellian (α s) (β s) v`. -/
theorem hasDerivAt_shiftedMaxwellian_comp {α β : ℝ → ℝ} {α' β' s v : ℝ}
    (hα : HasDerivAt α α' s) (hβ : HasDerivAt β β' s) :
    HasDerivAt (fun r : ℝ ↦ shiftedMaxwellian (α r) (β r) v)
      (dRhoMaxwellian (β s) v * α' + dEMaxwellian (α s) (β s) v * β') s := by
  have hfun : (fun r : ℝ ↦ shiftedMaxwellian (α r) (β r) v) =
      fun r : ℝ ↦ α r * unitMaxwellian (β r) v :=
    funext fun r ↦ shiftedMaxwellian_eq_mul_unitMaxwellian (α r) (β r) v
  rw [hfun]
  have hunit : HasDerivAt (fun r : ℝ ↦ unitMaxwellian (β r) v) (dEMaxwellian 1 (β s) v * β') s := by
    convert ((hasDerivAt_shiftedMaxwellian_E 1 (β s) v).comp s hβ) using 1; rfl
  convert hα.mul hunit using 1
  rw [dRhoMaxwellian_eq_unitMaxwellian, dEMaxwellian_def, dEMaxwellian_def,
    shiftedMaxwellian_eq_mul_unitMaxwellian, shiftedMaxwellian_one]; ring

/-- `deriv` form of the chain rule for `s ↦ shiftedMaxwellian (α s) (β s) v`. -/
theorem deriv_shiftedMaxwellian_comp {α β : ℝ → ℝ} {s v : ℝ}
    (hα : DifferentiableAt ℝ α s) (hβ : DifferentiableAt ℝ β s) :
    deriv (fun r : ℝ ↦ shiftedMaxwellian (α r) (β r) v) s =
      dRhoMaxwellian (β s) v * deriv α s + dEMaxwellian (α s) (β s) v * deriv β s :=
  (hasDerivAt_shiftedMaxwellian_comp hα.hasDerivAt hβ.hasDerivAt).deriv

/-- Spatial `dxDeriv` chain rule for `y ↦ shiftedMaxwellian (ρ y) (E y) v`. -/
theorem dxDeriv_shiftedMaxwellian_comp {L : ℝ} {ρ E : AddCircle L → ℝ} {x : AddCircle L} {v : ℝ}
    (hρ : DifferentiableAt ℝ (fun s : ℝ ↦ ρ (x + (s : AddCircle L))) 0)
    (hE : DifferentiableAt ℝ (fun s : ℝ ↦ E (x + (s : AddCircle L))) 0) :
    dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) x =
      dRhoMaxwellian (E x) v * dxDeriv L ρ x + dEMaxwellian (ρ x) (E x) v * dxDeriv L E x := by
  simpa only [dxDeriv_def, AddCircle.coe_zero, add_zero] using deriv_shiftedMaxwellian_comp hρ hE

private lemma exp_half_sq_eq (E v : ℝ) :
    Real.exp (-((v - E) ^ 2) / 2) = Real.exp (-(1 / 2 : ℝ) * (v - E) ^ 2) := by ring_nf

private lemma integrable_std_gauss_two :
    Integrable (fun w : ℝ ↦ w ^ 2 * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) volume := by
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (s := (2 : ℝ)) (by norm_num) (by norm_num)

private lemma hasDerivAt_neg_exp_half_sq (x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * w ^ 2))
      (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := by
  have hsq : HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * w ^ 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))) using 1; ring
  convert (hsq.exp).neg using 1; ring

private lemma integral_std_gauss_zero :
    ∫ w : ℝ, Real.exp (-(1 / 2 : ℝ) * w ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussian (1 / 2 : ℝ), div_div_eq_mul_div, div_one, mul_comm Real.pi 2]

private lemma integral_std_gauss_one :
    ∫ w : ℝ, w * Real.exp (-(1 / 2 : ℝ) * w ^ 2) = 0 := by
  have ht : ∀ l : Filter ℝ, Tendsto (fun w : ℝ ↦ w ^ 2) l atTop →
      Tendsto (fun w : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * w ^ 2)) l (𝓝 0) := fun l hl ↦ by
    convert (Real.tendsto_exp_atBot.comp
      (hl.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))).neg using 1
    · rfl
    · simp only [neg_zero]
  have h2 : Tendsto (fun w : ℝ ↦ w ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have h2bot : Tendsto (fun w : ℝ ↦ w ^ 2) atBot atTop :=
    (h2.comp tendsto_neg_atBot_atTop).congr fun w ↦ by simp only [Function.comp_def, neg_sq]
  simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto hasDerivAt_neg_exp_half_sq
    (integrable_mul_exp_neg_mul_sq (by norm_num)) (ht atBot h2bot) (ht atTop h2)

private lemma integral_std_gauss_two :
    ∫ w : ℝ, w ^ 2 * Real.exp (-(1 / 2 : ℝ) * w ^ 2) = Real.sqrt (2 * Real.pi) := by
  have huv' : Integrable ((fun x : ℝ ↦ x) * fun x : ℝ ↦ x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      volume := integrable_std_gauss_two.congr (ae_of_all volume fun w ↦ by
        dsimp only [Pi.mul_apply]; ring)
  have hu'v : Integrable ((fun _ : ℝ ↦ (1 : ℝ)) * fun w : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * w ^ 2))
      volume := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).neg.congr
        (ae_of_all volume fun w ↦ by dsimp only [Pi.mul_apply, Pi.neg_apply]; ring)
  have huv : Integrable ((fun x : ℝ ↦ x) * fun w : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * w ^ 2))
      volume := (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).neg.congr
        (ae_of_all volume fun w ↦ by dsimp only [Pi.mul_apply, Pi.neg_apply]; ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hasDerivAt_id' x) (fun x _ ↦ hasDerivAt_neg_exp_half_sq x) huv' hu'v huv
  have hlhs : ∫ w : ℝ, w ^ 2 * Real.exp (-(1 / 2 : ℝ) * w ^ 2) =
      ∫ w : ℝ, w * (w * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) :=
    integral_congr_ae (ae_of_all volume fun w ↦ by ring)
  have hrhs : -∫ w : ℝ, (1 : ℝ) * (-Real.exp (-(1 / 2 : ℝ) * w ^ 2)) =
      ∫ w : ℝ, Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
    have heq : (fun w : ℝ ↦ (1 : ℝ) * (-Real.exp (-(1 / 2 : ℝ) * w ^ 2))) =
        fun w : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * w ^ 2) := funext fun _ ↦ one_mul _
    rw [heq, integral_neg, neg_neg]
  rw [hlhs, hibp, hrhs, integral_std_gauss_zero]

/-- Integrability of `unitMaxwellian E` over `ℝ`. -/
theorem integrable_unitMaxwellian (E : ℝ) : Integrable (unitMaxwellian E) volume :=
  (((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).comp_sub_right E).const_mul
    (1 / Real.sqrt (2 * Real.pi))).congr
    (ae_of_all volume fun v ↦ by rw [unitMaxwellian_def, exp_half_sq_eq])

/-- Integrability of `shiftedMaxwellian ρ E` over `ℝ`. -/
theorem integrable_shiftedMaxwellian (ρ E : ℝ) : Integrable (shiftedMaxwellian ρ E) volume :=
  ((integrable_unitMaxwellian E).const_mul ρ).congr
    (ae_of_all volume fun v ↦ (shiftedMaxwellian_eq_mul_unitMaxwellian ρ E v).symm)

/-- Integrability of `dRhoMaxwellian E` over `ℝ`. -/
theorem integrable_dRhoMaxwellian (E : ℝ) : Integrable (dRhoMaxwellian E) volume :=
  integrable_unitMaxwellian E

/-- Integrability of `v ↦ v * unitMaxwellian E v` over `ℝ`. -/
theorem integrable_mul_unitMaxwellian (E : ℝ) :
    Integrable (fun v : ℝ ↦ v * unitMaxwellian E v) volume := by
  have h1 := (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).comp_sub_right E
  have h0 := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).comp_sub_right E
  refine ((h1.add (h0.const_mul E)).const_mul (1 / Real.sqrt (2 * Real.pi))).congr
    (ae_of_all volume fun v ↦ ?_)
  dsimp only [Pi.add_apply]; rw [unitMaxwellian_def, exp_half_sq_eq]; ring

/-- Integrability of `v ↦ v * shiftedMaxwellian ρ E v` over `ℝ`. -/
theorem integrable_mul_shiftedMaxwellian (ρ E : ℝ) :
    Integrable (fun v : ℝ ↦ v * shiftedMaxwellian ρ E v) volume :=
  ((integrable_mul_unitMaxwellian E).const_mul ρ).congr
    (ae_of_all volume fun v ↦ by dsimp only; rw [shiftedMaxwellian_eq_mul_unitMaxwellian]; ring)

/-- Integrability of `dEMaxwellian ρ E` over `ℝ`. -/
theorem integrable_dEMaxwellian (ρ E : ℝ) : Integrable (dEMaxwellian ρ E) volume :=
  ((integrable_mul_shiftedMaxwellian ρ E).sub
    ((integrable_shiftedMaxwellian ρ E).const_mul E)).congr
    (ae_of_all volume fun v ↦ by dsimp only [Pi.sub_apply]; rw [dEMaxwellian_def]; ring)

/-- Integrability of `v ↦ (v - E) ^ 2 * shiftedMaxwellian ρ E v` over `ℝ`. -/
theorem integrable_sq_sub_mul_shiftedMaxwellian (ρ E : ℝ) :
    Integrable (fun v : ℝ ↦ (v - E) ^ 2 * shiftedMaxwellian ρ E v) volume :=
  ((integrable_std_gauss_two.comp_sub_right E).const_mul (ρ / Real.sqrt (2 * Real.pi))).congr
    (ae_of_all volume fun v ↦ by dsimp only; rw [shiftedMaxwellian_def, exp_half_sq_eq]; ring)

/-- Integrability of `v ↦ v * dEMaxwellian ρ E v` over `ℝ`. -/
theorem integrable_mul_dEMaxwellian (ρ E : ℝ) :
    Integrable (fun v : ℝ ↦ v * dEMaxwellian ρ E v) volume :=
  ((integrable_sq_sub_mul_shiftedMaxwellian ρ E).add
    ((integrable_dEMaxwellian ρ E).const_mul E)).congr
    (ae_of_all volume fun v ↦ by dsimp only [Pi.add_apply]; rw [dEMaxwellian_def]; ring)

private lemma sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)

/-- Zeroth velocity moment of the shifted Maxwellian: $\langle M \rangle_v = \rho$. -/
@[simp, grind =] theorem velMomentCont_shiftedMaxwellian (ρ E : ℝ) :
    velMomentCont (shiftedMaxwellian ρ E) = ρ := by
  have hfun : shiftedMaxwellian ρ E =
      fun v : ℝ ↦ (ρ / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * (v - E) ^ 2) :=
    funext fun v ↦ by rw [shiftedMaxwellian_def, exp_half_sq_eq]
  rw [velMomentCont_def, hfun, integral_const_mul,
    integral_sub_right_eq_self (fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * w ^ 2)) E,
    integral_std_gauss_zero, div_mul_cancel₀ _ sqrt_two_pi_pos.ne']

/-- Zeroth velocity moment of the unit Maxwellian: $\langle M_1 \rangle_v = 1$. -/
@[simp, grind =] theorem velMomentCont_unitMaxwellian (E : ℝ) :
    velMomentCont (unitMaxwellian E) = 1 :=
  velMomentCont_shiftedMaxwellian 1 E

/-- First velocity moment of the shifted Maxwellian: $\langle v M \rangle_v = \rho E$. -/
@[simp] theorem velMomentCont_mul_shiftedMaxwellian (ρ E : ℝ) :
    velMomentCont (fun v ↦ v * shiftedMaxwellian ρ E v) = ρ * E := by
  have hodd : ∫ v : ℝ, (v - E) * shiftedMaxwellian ρ E v = 0 := by
    have hfun : (fun v : ℝ ↦ (v - E) * shiftedMaxwellian ρ E v) = fun v : ℝ ↦
        (ρ / Real.sqrt (2 * Real.pi)) * ((v - E) * Real.exp (-(1 / 2 : ℝ) * (v - E) ^ 2)) :=
      funext fun v ↦ by rw [shiftedMaxwellian_def, exp_half_sq_eq]; ring
    rw [hfun, integral_const_mul,
      integral_sub_right_eq_self (fun w : ℝ ↦ w * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) E,
      integral_std_gauss_one, mul_zero]
  have hsplit : (fun v : ℝ ↦ v * shiftedMaxwellian ρ E v) =
      fun v : ℝ ↦ (v - E) * shiftedMaxwellian ρ E v + E * shiftedMaxwellian ρ E v :=
    funext fun _ ↦ by ring
  have hde : Integrable (fun v : ℝ ↦ (v - E) * shiftedMaxwellian ρ E v) volume :=
    integrable_dEMaxwellian ρ E
  rw [velMomentCont_def, hsplit,
    integral_add hde ((integrable_shiftedMaxwellian ρ E).const_mul E),
    hodd, zero_add, integral_const_mul]
  have hm : ∫ v : ℝ, shiftedMaxwellian ρ E v = ρ := velMomentCont_shiftedMaxwellian ρ E
  rw [hm, mul_comm]

/-- First velocity moment of the unit Maxwellian: $\langle v M_1 \rangle_v = E$. -/
@[simp] theorem velMomentCont_mul_unitMaxwellian (E : ℝ) :
    velMomentCont (fun v ↦ v * unitMaxwellian E v) = E := by
  simpa only [shiftedMaxwellian_one, one_mul] using velMomentCont_mul_shiftedMaxwellian 1 E

/-- Zeroth velocity moment of $\partial_\rho M$: $\langle \partial_\rho M \rangle_v = 1$. -/
@[simp, grind =] theorem velMomentCont_dRhoMaxwellian (E : ℝ) :
    velMomentCont (dRhoMaxwellian E) = 1 := by
  have heq : dRhoMaxwellian E = shiftedMaxwellian 1 E :=
    funext fun v ↦ by rw [dRhoMaxwellian_eq_unitMaxwellian, shiftedMaxwellian_one]
  rw [heq, velMomentCont_shiftedMaxwellian]

/-- Zeroth velocity moment of $\partial_E M$: $\langle \partial_E M \rangle_v = 0$. -/
@[simp, grind =] theorem velMomentCont_dEMaxwellian (ρ E : ℝ) :
    velMomentCont (dEMaxwellian ρ E) = 0 := by
  have hsplit : dEMaxwellian ρ E =
      fun v : ℝ ↦ v * shiftedMaxwellian ρ E v - E * shiftedMaxwellian ρ E v :=
    funext fun v ↦ by rw [dEMaxwellian_def]; ring
  rw [hsplit, velMomentCont_sub (integrable_mul_shiftedMaxwellian ρ E)
      ((integrable_shiftedMaxwellian ρ E).const_mul E),
    velMomentCont_mul_shiftedMaxwellian, velMomentCont_smul, velMomentCont_shiftedMaxwellian]; ring

/-- First velocity moment of $\partial_E M$: $\langle v\,\partial_E M \rangle_v = \rho$. -/
theorem velMomentCont_mul_dEMaxwellian (ρ E : ℝ) :
    velMomentCont (fun v ↦ v * dEMaxwellian ρ E v) = ρ := by
  have h2 : ∫ v : ℝ, (v - E) ^ 2 * shiftedMaxwellian ρ E v = ρ := by
    have hfun : (fun v : ℝ ↦ (v - E) ^ 2 * shiftedMaxwellian ρ E v) = fun v : ℝ ↦
        (ρ / Real.sqrt (2 * Real.pi)) * ((v - E) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (v - E) ^ 2)) :=
      funext fun v ↦ by rw [shiftedMaxwellian_def, exp_half_sq_eq]; ring
    rw [hfun, integral_const_mul,
      integral_sub_right_eq_self (fun w : ℝ ↦ w ^ 2 * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) E,
      integral_std_gauss_two, div_mul_cancel₀ _ sqrt_two_pi_pos.ne']
  have hsplit : (fun v : ℝ ↦ v * dEMaxwellian ρ E v) =
      fun v : ℝ ↦ (v - E) ^ 2 * shiftedMaxwellian ρ E v + E * dEMaxwellian ρ E v :=
    funext fun v ↦ by rw [dEMaxwellian_def]; ring
  rw [hsplit, velMomentCont_add (integrable_sq_sub_mul_shiftedMaxwellian ρ E)
      ((integrable_dEMaxwellian ρ E).const_mul E),
    velMomentCont_def, h2, velMomentCont_smul, velMomentCont_dEMaxwellian, mul_zero, add_zero]

/-- Generalized Fokker--Planck collision operator
$\mathcal{L}[E](f)(v) := \partial_v \bigl( M_1(E, v)\,\partial_v (f(v) / M_1(E, v)) \bigr)$. -/
noncomputable def genFpCollision (E : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  deriv (fun w : ℝ ↦ unitMaxwellian E w * deriv (fun u : ℝ ↦ f u / unitMaxwellian E u) w) v

theorem genFpCollision_def (E : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    genFpCollision E f v = deriv (fun w : ℝ ↦
      unitMaxwellian E w * deriv (fun u : ℝ ↦ f u / unitMaxwellian E u) w) v := rfl

@[simp, grind =] theorem genFpCollision_zero (E v : ℝ) :
    genFpCollision E (fun _ ↦ 0) v = 0 := by simp [genFpCollision_def]

/-- Scale invariance of $\mathcal{L}[E]$ with respect to any nonzero density factor. -/
theorem genFpCollision_eq_deriv_shiftedMaxwellian {ρ : ℝ} (hρ : ρ ≠ 0) (E : ℝ) (f : ℝ → ℝ)
    (v : ℝ) :
    genFpCollision E f v = deriv (fun w : ℝ ↦ shiftedMaxwellian ρ E w *
      deriv (fun u : ℝ ↦ f u / shiftedMaxwellian ρ E u) w) v := by
  rw [genFpCollision_def]; congr 1; funext w
  have hdiv : (fun u : ℝ ↦ f u / shiftedMaxwellian ρ E u) =
      fun u : ℝ ↦ ρ⁻¹ * (f u / unitMaxwellian E u) :=
    funext fun u ↦ by rw [shiftedMaxwellian_eq_mul_unitMaxwellian]; ring
  rw [hdiv, deriv_const_mul_field, shiftedMaxwellian_eq_mul_unitMaxwellian,
    ← mul_assoc, mul_comm (ρ * unitMaxwellian E w) ρ⁻¹, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]

private lemma flux_eq_deriv_add_drift {E : ℝ} {f : ℝ → ℝ} {w : ℝ} (hf : DifferentiableAt ℝ f w) :
    unitMaxwellian E w * deriv (fun u : ℝ ↦ f u / unitMaxwellian E u) w =
      deriv f w + (w - E) * f w := by
  have hMpos : unitMaxwellian E w ≠ 0 := (unitMaxwellian_pos E w).ne'
  have hdiv : HasDerivAt (fun u : ℝ ↦ f u / unitMaxwellian E u)
      ((deriv f w * unitMaxwellian E w - f w * (-(w - E) * unitMaxwellian E w)) /
        unitMaxwellian E w ^ 2) w :=
    hf.hasDerivAt.div (hasDerivAt_unitMaxwellian_v E w) hMpos
  rw [hdiv.deriv]; field_simp [hMpos]; ring

/-- Equivalence between $\mathcal{L}[E](f)$ and
$\partial_{vv} f + \partial_v(v f) - E\,\partial_v f$ under $C^2$ velocity regularity. -/
theorem genFpCollision_eq_fokkerPlanck_sub_drift {E : ℝ} {f : ℝ → ℝ} {v : ℝ}
    (hf₁ : ∀ᶠ w in 𝓝 v, DifferentiableAt ℝ f w) (hf₂ : DifferentiableAt ℝ (deriv f) v) :
    genFpCollision E f v =
      deriv (deriv f) v + deriv (fun w : ℝ ↦ w * f w) v - E * deriv f v := by
  have heq : (fun w : ℝ ↦ unitMaxwellian E w * deriv (fun u : ℝ ↦ f u / unitMaxwellian E u) w)
      =ᶠ[𝓝 v] fun w : ℝ ↦ deriv f w + (w - E) * f w :=
    hf₁.mono fun w hw ↦ flux_eq_deriv_add_drift hw
  rw [genFpCollision_def, heq.deriv_eq]
  have hfv : DifferentiableAt ℝ f v := hf₁.self_of_nhds
  have hprod : DifferentiableAt ℝ (fun w : ℝ ↦ w * f w) v := differentiableAt_id.fun_mul hfv
  have hlin : (fun w : ℝ ↦ deriv f w + (w - E) * f w) =
      fun w : ℝ ↦ deriv f w + (w * f w - E * f w) := funext fun _ ↦ by ring
  rw [hlin, deriv_fun_add hf₂ (hprod.fun_sub (hfv.const_mul E)),
    deriv_fun_sub hprod (hfv.const_mul E), deriv_const_mul_field]; ring

/-- The shifted Maxwellian lies in the kernel of $\mathcal{L}[E]$. -/
@[simp, grind =] theorem genFpCollision_shiftedMaxwellian (ρ E v : ℝ) :
    genFpCollision E (shiftedMaxwellian ρ E) v = 0 := by
  have hquot : (fun u : ℝ ↦ shiftedMaxwellian ρ E u / unitMaxwellian E u) = fun _ ↦ ρ :=
    funext fun u ↦ by
      rw [shiftedMaxwellian_eq_mul_unitMaxwellian,
        mul_div_cancel_right₀ _ (unitMaxwellian_pos E u).ne']
  simp only [genFpCollision_def, hquot, deriv_const', mul_zero]

/-- The unit Maxwellian lies in the kernel of $\mathcal{L}[E]$. -/
@[simp, grind =] theorem genFpCollision_unitMaxwellian (E v : ℝ) :
    genFpCollision E (unitMaxwellian E) v = 0 :=
  genFpCollision_shiftedMaxwellian 1 E v

/-- $\mathcal{L}[E](M(\rho, E, \cdot) + \varepsilon g) = \varepsilon\,\mathcal{L}[E](g)$. -/
theorem genFpCollision_add_shiftedMaxwellian (ρ ε E : ℝ) (g : ℝ → ℝ) (v : ℝ) :
    genFpCollision E (fun w ↦ shiftedMaxwellian ρ E w + ε * g w) v =
      ε * genFpCollision E g v := by
  rw [genFpCollision_def, genFpCollision_def]
  have hquot : (fun u : ℝ ↦ (shiftedMaxwellian ρ E u + ε * g u) / unitMaxwellian E u) =
      fun u : ℝ ↦ ρ + ε * (g u / unitMaxwellian E u) := funext fun u ↦ by
    rw [add_div, shiftedMaxwellian_eq_mul_unitMaxwellian,
      mul_div_cancel_right₀ _ (unitMaxwellian_pos E u).ne']; ring
  simp_rw [hquot, deriv_const_add, deriv_const_mul_field, ← mul_assoc,
    mul_comm (unitMaxwellian E _) ε, mul_assoc, deriv_const_mul_field]

/-- Vanishing velocity integral of $\mathcal{L}[E](f)$ under decay as $v \to \pm\infty$. -/
theorem velMomentCont_genFpCollision_eq_zero {E : ℝ} {f : ℝ → ℝ}
    (hflux : ∀ v : ℝ, DifferentiableAt ℝ
      (fun w : ℝ ↦ unitMaxwellian E w * deriv (fun u : ℝ ↦ f u / unitMaxwellian E u) w) v)
    (hint : Integrable (genFpCollision E f) volume)
    (hbot : Tendsto (fun w : ℝ ↦ unitMaxwellian E w *
      deriv (fun u : ℝ ↦ f u / unitMaxwellian E u) w) atBot (𝓝 0))
    (htop : Tendsto (fun w : ℝ ↦ unitMaxwellian E w *
      deriv (fun u : ℝ ↦ f u / unitMaxwellian E u) w) atTop (𝓝 0)) :
    velMomentCont (genFpCollision E f) = 0 := by
  rw [velMomentCont_def]
  simpa only [genFpCollision_def, sub_zero] using
    integral_of_hasDerivAt_of_tendsto (fun v ↦ (hflux v).hasDerivAt) hint hbot htop

/-- Corollary of `velMomentCont_genFpCollision_eq_zero` via $\partial_v f + (v - E) f$. -/
theorem velMomentCont_genFpCollision_eq_zero_of_decay {E : ℝ} {f : ℝ → ℝ}
    (hf₁ : ∀ v : ℝ, DifferentiableAt ℝ f v) (hf₂ : ∀ v : ℝ, DifferentiableAt ℝ (deriv f) v)
    (hint : Integrable (genFpCollision E f) volume)
    (hbot : Tendsto (fun w : ℝ ↦ deriv f w + (w - E) * f w) atBot (𝓝 0))
    (htop : Tendsto (fun w : ℝ ↦ deriv f w + (w - E) * f w) atTop (𝓝 0)) :
    velMomentCont (genFpCollision E f) = 0 := by
  have heq : (fun w : ℝ ↦ unitMaxwellian E w * deriv (fun u : ℝ ↦ f u / unitMaxwellian E u) w) =
      fun w : ℝ ↦ deriv f w + (w - E) * f w := funext fun w ↦ flux_eq_deriv_add_drift (hf₁ w)
  refine velMomentCont_genFpCollision_eq_zero ?_ hint ?_ ?_
  · intro v; rw [heq]; exact (hf₂ v).add (((differentiableAt_id.sub_const E)).mul (hf₁ v))
  · rwa [heq]
  · rwa [heq]

end Maxwellian

/-! ### 4. Continuous VPFP System and Micro--Macro Equivalences -/

section Equations

/-- Original scaled Vlasov--Poisson--Fokker--Planck system (`eq:VPFP-original`, `eq:Poisson`). -/
def IsVpfpOriginalEq (L : ℝ) [Fact (0 < L)] (ε : ℝ) (η : C(AddCircle L, ℝ))
    (f : ℝ → AddCircle L → ℝ → ℝ) (ρ E : ℝ → C(AddCircle L, ℝ)) : Prop :=
  (∀ t x, ρ t x = velMomentCont (f t x)) ∧ (∀ t, E t = periodicPoisson L (ρ t - η)) ∧
  ∀ t x v, deriv (fun s : ℝ ↦ f s x v) t + v * dxDeriv L (fun y ↦ f t y v) x +
    ε⁻¹ * E t x * deriv (f t x) v =
    ε⁻¹ * (deriv (deriv (f t x)) v + deriv (fun w : ℝ ↦ w * f t x w) v)

theorem isVpfpOriginalEq_def (L : ℝ) [Fact (0 < L)] (ε : ℝ) (η : C(AddCircle L, ℝ))
    (f : ℝ → AddCircle L → ℝ → ℝ) (ρ E : ℝ → C(AddCircle L, ℝ)) :
    IsVpfpOriginalEq L ε η f ρ E ↔
      (∀ t x, ρ t x = velMomentCont (f t x)) ∧ (∀ t, E t = periodicPoisson L (ρ t - η)) ∧
      ∀ t x v, deriv (fun s : ℝ ↦ f s x v) t + v * dxDeriv L (fun y ↦ f t y v) x +
        ε⁻¹ * E t x * deriv (f t x) v =
        ε⁻¹ * (deriv (deriv (f t x)) v + deriv (fun w : ℝ ↦ w * f t x w) v) := Iff.rfl

/-- Flux-form VPFP equation (`eq:VPFP_flux`, `eq:Poisson`) using $\mathcal{L}[E]$. -/
def IsVpfpFluxEq (L : ℝ) [Fact (0 < L)] (ε : ℝ) (η : C(AddCircle L, ℝ))
    (f : ℝ → AddCircle L → ℝ → ℝ) (ρ E : ℝ → C(AddCircle L, ℝ)) : Prop :=
  (∀ t x, ρ t x = velMomentCont (f t x)) ∧ (∀ t, E t = periodicPoisson L (ρ t - η)) ∧
  ∀ t x v, deriv (fun s : ℝ ↦ f s x v) t + v * dxDeriv L (fun y ↦ f t y v) x =
    ε⁻¹ * genFpCollision (E t x) (f t x) v

theorem isVpfpFluxEq_def (L : ℝ) [Fact (0 < L)] (ε : ℝ) (η : C(AddCircle L, ℝ))
    (f : ℝ → AddCircle L → ℝ → ℝ) (ρ E : ℝ → C(AddCircle L, ℝ)) :
    IsVpfpFluxEq L ε η f ρ E ↔
      (∀ t x, ρ t x = velMomentCont (f t x)) ∧ (∀ t, E t = periodicPoisson L (ρ t - η)) ∧
      ∀ t x v, deriv (fun s : ℝ ↦ f s x v) t + v * dxDeriv L (fun y ↦ f t y v) x =
        ε⁻¹ * genFpCollision (E t x) (f t x) v := Iff.rfl

/-- Micro--macro decomposition $f = M + \varepsilon g$ (`eq:continuous_macro_micro_split`). -/
def IsMicroMacroSplit (L : ℝ) (ε : ℝ) (ρ E : ℝ → C(AddCircle L, ℝ))
    (f g : ℝ → AddCircle L → ℝ → ℝ) : Prop :=
  ∀ t x v, f t x v = shiftedMaxwellian (ρ t x) (E t x) v + ε * g t x v

theorem isMicroMacroSplit_def (L : ℝ) (ε : ℝ) (ρ E : ℝ → C(AddCircle L, ℝ))
    (f g : ℝ → AddCircle L → ℝ → ℝ) :
    IsMicroMacroSplit L ε ρ E f g ↔
      ∀ t x v, f t x v = shiftedMaxwellian (ρ t x) (E t x) v + ε * g t x v := Iff.rfl

/-- Continuous macroscopic continuity equation (`eq:continuous_macro_equation`). -/
def IsContinuousMacroEq (L : ℝ) (f : ℝ → AddCircle L → ℝ → ℝ) (ρ : ℝ → C(AddCircle L, ℝ)) : Prop :=
  ∀ t x, deriv (fun s : ℝ ↦ ρ s x) t +
    dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * f t y v)) x = 0

theorem isContinuousMacroEq_def (L : ℝ) (f : ℝ → AddCircle L → ℝ → ℝ) (ρ : ℝ → C(AddCircle L, ℝ)) :
    IsContinuousMacroEq L f ρ ↔ ∀ t x, deriv (fun s : ℝ ↦ ρ s x) t +
      dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * f t y v)) x = 0 := Iff.rfl

/-- Micro--macro macroscopic update equation (`eq:continuous_macro_update`). -/
def IsContinuousMacroUpdate (L : ℝ) (ε : ℝ) (ρ E : ℝ → C(AddCircle L, ℝ))
    (g : ℝ → AddCircle L → ℝ → ℝ) : Prop :=
  ∀ t x, deriv (fun s : ℝ ↦ ρ s x) t + dxDeriv L (fun y ↦ ρ t y * E t y) x +
    ε * dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v)) x = 0

theorem isContinuousMacroUpdate_def (L : ℝ) (ε : ℝ) (ρ E : ℝ → C(AddCircle L, ℝ))
    (g : ℝ → AddCircle L → ℝ → ℝ) :
    IsContinuousMacroUpdate L ε ρ E g ↔
      ∀ t x, deriv (fun s : ℝ ↦ ρ s x) t + dxDeriv L (fun y ↦ ρ t y * E t y) x +
        ε * dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v)) x = 0 := Iff.rfl

/-- Micro--macro microscopic update equation (`eq:continuous_micro_update`). -/
def IsContinuousMicroEq (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ρ E : ℝ → C(AddCircle L, ℝ))
    (g : ℝ → AddCircle L → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∃ dFluxM dFluxG : C(AddCircle L, ℝ),
    (∀ x, dFluxM x = dxDeriv L (fun y ↦ ρ t y * E t y) x) ∧
    (∀ x, dFluxG x = dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v)) x) ∧
    ∀ x v, deriv (fun s : ℝ ↦ g s x v) t + v * dxDeriv L (fun y ↦ g t y v) x
      - dRhoMaxwellian (E t x) v * dFluxG x
      - dEMaxwellian (ρ t x) (E t x) v * periodicPoisson L dFluxG x
      + ε⁻¹ * (v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ t y) (E t y) v) x
        - dRhoMaxwellian (E t x) v * dFluxM x
        - dEMaxwellian (ρ t x) (E t x) v * periodicPoisson L dFluxM x)
      = ε⁻¹ * genFpCollision (E t x) (g t x) v

theorem isContinuousMicroEq_def (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ρ E : ℝ → C(AddCircle L, ℝ))
    (g : ℝ → AddCircle L → ℝ → ℝ) :
    IsContinuousMicroEq L ε ρ E g ↔
      ∀ t : ℝ, ∃ dFluxM dFluxG : C(AddCircle L, ℝ),
        (∀ x, dFluxM x = dxDeriv L (fun y ↦ ρ t y * E t y) x) ∧
        (∀ x, dFluxG x = dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v)) x) ∧
        ∀ x v, deriv (fun s : ℝ ↦ g s x v) t + v * dxDeriv L (fun y ↦ g t y v) x
          - dRhoMaxwellian (E t x) v * dFluxG x
          - dEMaxwellian (ρ t x) (E t x) v * periodicPoisson L dFluxG x
          + ε⁻¹ * (v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ t y) (E t y) v) x
            - dRhoMaxwellian (E t x) v * dFluxM x
            - dEMaxwellian (ρ t x) (E t x) v * periodicPoisson L dFluxM x)
          = ε⁻¹ * genFpCollision (E t x) (g t x) v := Iff.rfl

/-- High-field limit system (`eq:continuous_high_field_limit`). -/
def IsHighFieldLimitEq (L : ℝ) [Fact (0 < L)] (η : C(AddCircle L, ℝ))
    (ρ E : ℝ → C(AddCircle L, ℝ)) : Prop :=
  (∀ t, E t = periodicPoisson L (ρ t - η)) ∧
  ∀ t x, deriv (fun s : ℝ ↦ ρ s x) t + dxDeriv L (fun y ↦ ρ t y * E t y) x = 0

theorem isHighFieldLimitEq_def (L : ℝ) [Fact (0 < L)] (η : C(AddCircle L, ℝ))
    (ρ E : ℝ → C(AddCircle L, ℝ)) :
    IsHighFieldLimitEq L η ρ E ↔ (∀ t, E t = periodicPoisson L (ρ t - η)) ∧
      ∀ t x, deriv (fun s : ℝ ↦ ρ s x) t + dxDeriv L (fun y ↦ ρ t y * E t y) x = 0 := Iff.rfl

/-- Right-hand side of `eq:continuous_first_order_correction`. -/
noncomputable def firstOrderCorrectionRhs (L : ℝ) [Fact (0 < L)]
    (ρ E dFluxM : C(AddCircle L, ℝ)) (x : AddCircle L) (v : ℝ) : ℝ :=
  v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) x - dRhoMaxwellian (E x) v * dFluxM x -
    dEMaxwellian (ρ x) (E x) v * periodicPoisson L dFluxM x

theorem firstOrderCorrectionRhs_def (L : ℝ) [Fact (0 < L)]
    (ρ E dFluxM : C(AddCircle L, ℝ)) (x : AddCircle L) (v : ℝ) :
    firstOrderCorrectionRhs L ρ E dFluxM x v =
      v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) x -
        dRhoMaxwellian (E x) v * dFluxM x -
        dEMaxwellian (ρ x) (E x) v * periodicPoisson L dFluxM x := rfl

/-- Leading-order $O(\varepsilon)$ correction equation (`eq:continuous_first_order_correction`). -/
def IsFirstOrderCorrectionEq (L : ℝ) [Fact (0 < L)] (ρ E : C(AddCircle L, ℝ))
    (g : AddCircle L → ℝ → ℝ) : Prop :=
  ∃ dFluxM : C(AddCircle L, ℝ), (∀ x, dFluxM x = dxDeriv L (fun y ↦ ρ y * E y) x) ∧
    ∀ x v, genFpCollision (E x) (g x) v = firstOrderCorrectionRhs L ρ E dFluxM x v

theorem isFirstOrderCorrectionEq_def (L : ℝ) [Fact (0 < L)] (ρ E : C(AddCircle L, ℝ))
    (g : AddCircle L → ℝ → ℝ) :
    IsFirstOrderCorrectionEq L ρ E g ↔
      ∃ dFluxM : C(AddCircle L, ℝ), (∀ x, dFluxM x = dxDeriv L (fun y ↦ ρ y * E y) x) ∧
        ∀ x v, genFpCollision (E x) (g x) v = firstOrderCorrectionRhs L ρ E dFluxM x v := Iff.rfl

/-- Dominated time-differentiability in velocity justifying $\partial_t \langle f \rangle_v =
\langle \partial_t f \rangle_v$. -/
def IsTimeMomentDominated (L : ℝ) (f : ℝ → AddCircle L → ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (x : AddCircle L), ∃ (s : Set ℝ) (b : ℝ → ℝ),
    s ∈ 𝓝 t ∧ Integrable b volume ∧ (∀ᶠ r in 𝓝 t, AEStronglyMeasurable (f r x) volume) ∧
    Integrable (f t x) volume ∧
    AEStronglyMeasurable (fun v : ℝ ↦ deriv (fun r : ℝ ↦ f r x v) t) volume ∧
    ∀ v : ℝ, ∀ r ∈ s, DifferentiableAt ℝ (fun r' : ℝ ↦ f r' x v) r ∧
      ‖deriv (fun r' : ℝ ↦ f r' x v) r‖ ≤ b v

/-- Dominated spatial differentiability of $v f$ justifying $\partial_x \langle v f \rangle_v =
\langle v\,\partial_x f \rangle_v$. -/
def IsSpaceFluxDominated (L : ℝ) (f : ℝ → AddCircle L → ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (x : AddCircle L), ∃ (s : Set ℝ) (b : ℝ → ℝ),
    s ∈ 𝓝 (0 : ℝ) ∧ Integrable b volume ∧
    (∀ᶠ (r : ℝ) in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun v : ℝ ↦ v * f t (x + (r : AddCircle L)) v) volume) ∧
    Integrable (fun v : ℝ ↦ v * f t x v) volume ∧
    AEStronglyMeasurable (fun v : ℝ ↦ v * dxDeriv L (fun y ↦ f t y v) x) volume ∧
    ∀ v : ℝ, ∀ r ∈ s, DifferentiableAt ℝ (fun r' : ℝ ↦ f t (x + (r' : AddCircle L)) v) r ∧
      ‖v * dxDeriv L (fun y ↦ f t y v) (x + (r : AddCircle L))‖ ≤ b v

/-- Flux differentiability and vanishing velocity-flux limits as $v \to \pm\infty$. -/
def IsCollisionFluxDecaying (L : ℝ) (f : ℝ → AddCircle L → ℝ → ℝ)
    (E : ℝ → C(AddCircle L, ℝ)) : Prop :=
  ∀ (t : ℝ) (x : AddCircle L),
    (∀ v : ℝ, DifferentiableAt ℝ (fun w : ℝ ↦ unitMaxwellian (E t x) w *
      deriv (fun u : ℝ ↦ f t x u / unitMaxwellian (E t x) u) w) v) ∧
    Tendsto (fun w : ℝ ↦ unitMaxwellian (E t x) w *
      deriv (fun u : ℝ ↦ f t x u / unitMaxwellian (E t x) u) w) atBot (𝓝 0) ∧
    Tendsto (fun w : ℝ ↦ unitMaxwellian (E t x) w *
      deriv (fun u : ℝ ↦ f t x u / unitMaxwellian (E t x) u) w) atTop (𝓝 0)

private lemma eval_hasDerivAt_of_diff {L : ℝ} [Fact (0 < L)] {ρ : ℝ → C(AddCircle L, ℝ)}
    {t : ℝ} (hρ : DifferentiableAt ℝ ρ t) (x : AddCircle L) :
    HasDerivAt (fun s : ℝ ↦ ρ s x) (deriv ρ t x) t := by
  have hclm := (ContinuousMap.evalCLM ℝ x : C(AddCircle L, ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    t hρ.hasDerivAt
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using hclm

private lemma maxwellian_split_derivs {L : ℝ} [Fact (0 < L)] {ε : ℝ}
    {η : C(AddCircle L, ℝ)} {ρ E : ℝ → C(AddCircle L, ℝ)} {g : ℝ → AddCircle L → ℝ → ℝ}
    (hE : ∀ s : ℝ, E s = periodicPoisson L (ρ s - η))
    (hmacro : IsContinuousMacroUpdate L ε ρ E g)
    {t : ℝ} (hρ_t : DifferentiableAt ℝ ρ t)
    (hρ_x : ∀ x : AddCircle L, DifferentiableAt ℝ (fun s : ℝ ↦ ρ t (x + (s : AddCircle L))) 0)
    (dFluxM dFluxG : C(AddCircle L, ℝ))
    (hdM : ∀ x, dFluxM x = dxDeriv L (fun y ↦ ρ t y * E t y) x)
    (hdG : ∀ x, dFluxG x = dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v)) x)
    (x : AddCircle L) (v : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ shiftedMaxwellian (ρ s x) (E s x) v) t ∧
      DifferentiableAt ℝ (fun s : ℝ ↦
        shiftedMaxwellian (ρ t (x + (s : AddCircle L))) (E t (x + (s : AddCircle L))) v) 0 ∧
      deriv (fun s : ℝ ↦ shiftedMaxwellian (ρ s x) (E s x) v) t =
        -(dRhoMaxwellian (E t x) v * (dFluxM x + ε * dFluxG x) +
          dEMaxwellian (ρ t x) (E t x) v *
            (periodicPoisson L dFluxM x + ε * periodicPoisson L dFluxG x)) := by
  have hρ_t_eq : deriv ρ t = -(dFluxM + ε • dFluxG) := by
    ext y; have hev := (eval_hasDerivAt_of_diff hρ_t y).deriv
    have hupd := (isContinuousMacroUpdate_def L ε ρ E g).mp hmacro t y
    simp only [ContinuousMap.neg_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hdM y, hdG y]; linarith
  have hP_lin : periodicPoisson L (deriv ρ t) x =
      -(periodicPoisson L dFluxM x + ε * periodicPoisson L dFluxG x) := by
    rw [hρ_t_eq, map_neg, map_add, map_smul]
    simp only [ContinuousMap.neg_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
  have hρ_ev := eval_hasDerivAt_of_diff hρ_t x
  have hE_ev : HasDerivAt (fun s : ℝ ↦ E s x) (periodicPoisson L (deriv ρ t) x) t := by
    have hfun : (fun s : ℝ ↦ E s x) = fun s : ℝ ↦ periodicPoisson L (ρ s - η) x :=
      funext fun s ↦ by rw [hE s]
    rw [hfun]; exact hasDerivAt_periodicPoisson_eval hρ_t.hasDerivAt η x
  have hcomp_t := hasDerivAt_shiftedMaxwellian_comp (v := v) hρ_ev hE_ev
  have hE_x : DifferentiableAt ℝ (fun s : ℝ ↦ E t (x + (s : AddCircle L))) 0 := by
    rw [hE t]; exact differentiableAt_periodicPoisson L (ρ t - η) x
  have hcomp_x := hasDerivAt_shiftedMaxwellian_comp (v := v) (hρ_x x).hasDerivAt hE_x.hasDerivAt
  refine ⟨hcomp_t.differentiableAt, hcomp_x.differentiableAt, ?_⟩
  rw [hcomp_t.deriv, hP_lin, hρ_t_eq]
  simp only [ContinuousMap.neg_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul]; ring

/-- Equivalence between `IsVpfpOriginalEq` and `IsVpfpFluxEq` under $C^2$ velocity regularity. -/
theorem isVpfpOriginalEq_iff_isVpfpFluxEq {L : ℝ} [Fact (0 < L)] {ε : ℝ}
    {η : C(AddCircle L, ℝ)} {f : ℝ → AddCircle L → ℝ → ℝ} {ρ E : ℝ → C(AddCircle L, ℝ)}
    (hf₁ : ∀ (t : ℝ) (x : AddCircle L) (v : ℝ), DifferentiableAt ℝ (f t x) v)
    (hf₂ : ∀ (t : ℝ) (x : AddCircle L) (v : ℝ), DifferentiableAt ℝ (deriv (f t x)) v) :
    IsVpfpOriginalEq L ε η f ρ E ↔ IsVpfpFluxEq L ε η f ρ E := by
  rw [isVpfpOriginalEq_def, isVpfpFluxEq_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₃_congr fun t x v ↦ ?_
  rw [genFpCollision_eq_fokkerPlanck_sub_drift (Eventually.of_forall (hf₁ t x)) (hf₂ t x v),
    mul_sub]
  constructor <;> intro h <;> linarith

/-- Macroscopic continuity equation (`eq:continuous_macro_equation`) deduced from
`IsVpfpFluxEq`. -/
theorem isContinuousMacroEq_continuity_of_vpfpFluxEq {L : ℝ} [Fact (0 < L)] {ε : ℝ}
    (hε : ε ≠ 0) {η : C(AddCircle L, ℝ)} {f : ℝ → AddCircle L → ℝ → ℝ}
    {ρ E : ℝ → C(AddCircle L, ℝ)} (hflux : IsVpfpFluxEq L ε η f ρ E)
    (ht_dom : IsTimeMomentDominated L f) (hx_dom : IsSpaceFluxDominated L f)
    (hcol : IsCollisionFluxDecaying L f E) :
    IsContinuousMacroEq L f ρ := by
  rcases (isVpfpFluxEq_def L ε η f ρ E).mp hflux with ⟨hρ_eq, _, hpde⟩
  rw [isContinuousMacroEq_def]; intro t x
  obtain ⟨s₁, b₁, hs₁, hb₁, hm₁, hi₁, hdm₁, hbd₁⟩ := ht_dom t x
  obtain ⟨hInt_t, hDeriv_t⟩ := deriv_velMomentCont_eq hs₁ hm₁ hi₁ hdm₁ hb₁
    (fun v r hr ↦ (hbd₁ v r hr).1) (fun v r hr ↦ (hbd₁ v r hr).2)
  obtain ⟨s₂, b₂, hs₂, hb₂, hm₂, hi₂, hdm₂, hbd₂⟩ := hx_dom t x
  obtain ⟨hInt_x, hDeriv_x⟩ := dxDeriv_velMomentCont_mul_eq hs₂ hm₂ hi₂ hdm₂ hb₂
    (fun v r hr ↦ (hbd₂ v r hr).1) (fun v r hr ↦ (hbd₂ v r hr).2)
  have hρ_deriv : deriv (fun s : ℝ ↦ ρ s x) t =
      velMomentCont (fun v : ℝ ↦ deriv (fun r : ℝ ↦ f r x v) t) := by
    have hfun : (fun s : ℝ ↦ ρ s x) = fun s : ℝ ↦ velMomentCont (f s x) := funext fun s ↦ hρ_eq s x
    rw [hfun, hDeriv_t]
  have hInt_col : Integrable (genFpCollision (E t x) (f t x)) volume := by
    have hcol_eq : genFpCollision (E t x) (f t x) = fun v : ℝ ↦
        ε * (deriv (fun s : ℝ ↦ f s x v) t + v * dxDeriv L (fun y ↦ f t y v) x) :=
      funext fun v ↦ by rw [hpde t x v, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]
    rw [hcol_eq]; exact (hInt_t.add hInt_x).const_mul ε
  obtain ⟨hcol_diff, hcol_bot, hcol_top⟩ := hcol t x
  have hcol_zero := velMomentCont_genFpCollision_eq_zero hcol_diff hInt_col hcol_bot hcol_top
  have hmom := congrArg velMomentCont (funext (hpde t x))
  rwa [velMomentCont_add hInt_t hInt_x, velMomentCont_smul, hcol_zero, mul_zero,
    ← hρ_deriv, ← hDeriv_x] at hmom

/-- Macroscopic update equation (`eq:continuous_macro_update`) deduced from `IsContinuousMacroEq`
and `f = M + ε g`. -/
theorem isContinuousMacroUpdate_of_continuousMacroEq {L : ℝ} {ε : ℝ}
    {f g : ℝ → AddCircle L → ℝ → ℝ} {ρ E : ℝ → C(AddCircle L, ℝ)}
    (hmacro : IsContinuousMacroEq L f ρ) (hsplit : IsMicroMacroSplit L ε ρ E f g)
    (hg_vel_int : ∀ (t : ℝ) (x : AddCircle L), Integrable (fun v : ℝ ↦ v * g t x v) volume)
    (hρ_x : ∀ (t : ℝ) (x : AddCircle L),
      DifferentiableAt ℝ (fun s : ℝ ↦ ρ t (x + (s : AddCircle L))) 0)
    (hE_x : ∀ (t : ℝ) (x : AddCircle L),
      DifferentiableAt ℝ (fun s : ℝ ↦ E t (x + (s : AddCircle L))) 0)
    (hFluxG_x : ∀ (t : ℝ) (x : AddCircle L),
      DifferentiableAt ℝ (fun s : ℝ ↦
        velMomentCont (fun v : ℝ ↦ v * g t (x + (s : AddCircle L)) v)) 0) :
    IsContinuousMacroUpdate L ε ρ E g := by
  rw [isContinuousMacroUpdate_def]; intro t x
  have hflux_eq : (fun y : AddCircle L ↦ velMomentCont (fun v : ℝ ↦ v * f t y v)) =
      fun y : AddCircle L ↦ ρ t y * E t y + ε * velMomentCont (fun v : ℝ ↦ v * g t y v) := by
    funext y
    have hsplit_v : (fun v : ℝ ↦ v * f t y v) =
        fun v : ℝ ↦ v * shiftedMaxwellian (ρ t y) (E t y) v + ε * (v * g t y v) :=
      funext fun v ↦ by rw [(isMicroMacroSplit_def L ε ρ E f g).mp hsplit t y v]; ring
    rw [hsplit_v, velMomentCont_add (integrable_mul_shiftedMaxwellian (ρ t y) (E t y))
        ((hg_vel_int t y).const_mul ε),
      velMomentCont_mul_shiftedMaxwellian, velMomentCont_smul]
  have hdx : dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * f t y v)) x =
      dxDeriv L (fun y ↦ ρ t y * E t y) x +
        ε * dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v)) x := by
    rw [hflux_eq, dxDeriv_add ((hρ_x t x).mul (hE_x t x)) ((hFluxG_x t x).const_mul ε),
      dxDeriv_smul]
  linarith [(isContinuousMacroEq_def L f ρ).mp hmacro t x]

/-- Conservation of total spatial mass under `IsContinuousMacroEq`. -/
theorem integral_eq_of_isContinuousMacroEq {L : ℝ} [Fact (0 < L)]
    {f : ℝ → AddCircle L → ℝ → ℝ} {ρ : ℝ → C(AddCircle L, ℝ)}
    (hmacro : IsContinuousMacroEq L f ρ) (hρ_t : ∀ t : ℝ, DifferentiableAt ℝ ρ t)
    (hFlux_diff : ∀ (t s : ℝ),
      DifferentiableAt ℝ (fun r : ℝ ↦ velMomentCont (fun v : ℝ ↦ v * f t (r : AddCircle L) v)) s)
    (hFlux_int : ∀ t : ℝ, IntervalIntegrable
      (fun s : ℝ ↦ dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * f t y v)) (s : AddCircle L))
      volume 0 L) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x : AddCircle L, ρ s x) 0 t ∧
      ∫ x : AddCircle L, ρ t x = ∫ x : AddCircle L, ρ 0 x := by
  have hderiv_all : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ ∫ x : AddCircle L, ρ r x) 0 s := fun s ↦ by
    have hclm := (spatialIntegralCLM L).hasFDerivAt.comp_hasDerivAt s (hρ_t s).hasDerivAt
    have hzero : ∫ x : AddCircle L, deriv ρ s x = 0 := by
      have heq : (fun x : AddCircle L ↦ deriv ρ s x) =
          fun x : AddCircle L ↦ -dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * f s y v)) x :=
        funext fun x ↦ by
          have hev := (eval_hasDerivAt_of_diff (hρ_t s) x).deriv
          linarith [(isContinuousMacroEq_def L f ρ).mp hmacro s x]
      rw [heq, integral_neg, integral_dxDeriv_eq_zero (hFlux_diff s) (hFlux_int s), neg_zero]
    rw [← spatialIntegralCLM_apply (deriv ρ s)] at hzero; rw [hzero] at hclm; exact hclm
  exact ⟨hderiv_all t, is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv_all s).differentiableAt) (fun s ↦ (hderiv_all s).deriv) t 0⟩

/-- At zero fluctuation ($\varepsilon = 0$ or $g = 0$), `IsContinuousMacroUpdate` reduces to
`IsHighFieldLimitEq`. -/
theorem isHighFieldLimitEq_of_zero_fluctuation {L : ℝ} [Fact (0 < L)] {ε : ℝ}
    {η : C(AddCircle L, ℝ)} {ρ E : ℝ → C(AddCircle L, ℝ)} {g : ℝ → AddCircle L → ℝ → ℝ}
    (hpoisson : ∀ t : ℝ, E t = periodicPoisson L (ρ t - η))
    (hmacro : IsContinuousMacroUpdate L ε ρ E g) (hzero : ε = 0 ∨ ∀ t x v, g t x v = 0) :
    IsHighFieldLimitEq L η ρ E := by
  rw [isHighFieldLimitEq_def]; refine ⟨hpoisson, fun t x ↦ ?_⟩
  have h := (isContinuousMacroUpdate_def L ε ρ E g).mp hmacro t x
  rcases hzero with rfl | hg0
  · simpa only [zero_mul, add_zero] using h
  · have hgflux : (fun y : AddCircle L ↦ velMomentCont (fun v : ℝ ↦ v * g t y v)) =
        fun _ ↦ 0 := funext fun y ↦ by simp [hg0 t y]
    simpa only [hgflux, dxDeriv_const, mul_zero, add_zero] using h

/-- Forward micro--macro equivalence: `IsVpfpFluxEq` and $f = M + \varepsilon g$ imply
$\langle g \rangle_v = 0$, `IsContinuousMacroUpdate`, and `IsContinuousMicroEq`. -/
theorem micro_macro_eq_of_vpfpFluxEq {L : ℝ} [Fact (0 < L)] {ε : ℝ} (hε : ε ≠ 0)
    {η : C(AddCircle L, ℝ)} {f g : ℝ → AddCircle L → ℝ → ℝ} {ρ E : ℝ → C(AddCircle L, ℝ)}
    (hflux : IsVpfpFluxEq L ε η f ρ E) (hsplit : IsMicroMacroSplit L ε ρ E f g)
    (ht_dom : IsTimeMomentDominated L f) (hx_dom : IsSpaceFluxDominated L f)
    (hcol : IsCollisionFluxDecaying L f E) (hρ_t : ∀ t : ℝ, DifferentiableAt ℝ ρ t)
    (hρ_x : ∀ (t : ℝ) (x : AddCircle L),
      DifferentiableAt ℝ (fun s : ℝ ↦ ρ t (x + (s : AddCircle L))) 0)
    (hg_vel_int : ∀ (t : ℝ) (x : AddCircle L), Integrable (fun v : ℝ ↦ v * g t x v) volume)
    (hFluxG_x : ∀ (t : ℝ) (x : AddCircle L),
      DifferentiableAt ℝ (fun s : ℝ ↦
        velMomentCont (fun v : ℝ ↦ v * g t (x + (s : AddCircle L)) v)) 0)
    (hFluxM_cont : ∀ t : ℝ, Continuous (dxDeriv L (fun y ↦ ρ t y * E t y)))
    (hFluxG_cont : ∀ t : ℝ, Continuous (dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v)))) :
    (∀ (t : ℝ) (x : AddCircle L), velMomentCont (g t x) = 0) ∧
      IsContinuousMacroUpdate L ε ρ E g ∧ IsContinuousMicroEq L ε ρ E g := by
  rcases (isVpfpFluxEq_def L ε η f ρ E).mp hflux with ⟨hρ_eq, hE_eq, hpde⟩
  have hzero : ∀ (t : ℝ) (x : AddCircle L), velMomentCont (g t x) = 0 := fun t x ↦ by
    obtain ⟨_, _, _, _, _, hi, _, _⟩ := ht_dom t x
    have hg_fun : g t x = fun v : ℝ ↦ ε⁻¹ * (f t x v - shiftedMaxwellian (ρ t x) (E t x) v) :=
      funext fun v ↦ by
        rw [(isMicroMacroSplit_def L ε ρ E f g).mp hsplit t x v]; field_simp [hε]; ring
    rw [hg_fun, velMomentCont_smul, velMomentCont_sub hi (integrable_shiftedMaxwellian _ _),
      velMomentCont_shiftedMaxwellian, ← hρ_eq t x, sub_self, mul_zero]
  have hE_x : ∀ (t : ℝ) (x : AddCircle L),
      DifferentiableAt ℝ (fun s : ℝ ↦ E t (x + (s : AddCircle L))) 0 := fun t x ↦ by
    rw [hE_eq t]; exact differentiableAt_periodicPoisson L (ρ t - η) x
  have hmacro_upd := isContinuousMacroUpdate_of_continuousMacroEq
    (isContinuousMacroEq_continuity_of_vpfpFluxEq hε hflux ht_dom hx_dom hcol)
    hsplit hg_vel_int hρ_x hE_x hFluxG_x
  refine ⟨hzero, hmacro_upd, ?_⟩; rw [isContinuousMicroEq_def]; intro t
  let dFluxM : C(AddCircle L, ℝ) := ⟨dxDeriv L (fun y ↦ ρ t y * E t y), hFluxM_cont t⟩
  let dFluxG : C(AddCircle L, ℝ) :=
    ⟨dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v)), hFluxG_cont t⟩
  refine ⟨dFluxM, dFluxG, fun _ ↦ rfl, fun _ ↦ rfl, fun x v ↦ ?_⟩
  obtain ⟨hM_tdiff, hM_xdiff, hM_tderiv⟩ := maxwellian_split_derivs
    hE_eq hmacro_upd (hρ_t t) (hρ_x t) dFluxM dFluxG (fun _ ↦ rfl) (fun _ ↦ rfl) x v
  have hf_t : DifferentiableAt ℝ (fun r : ℝ ↦ f r x v) t := by
    obtain ⟨s₁, _, hs₁, _, _, _, _, hbd₁⟩ := ht_dom t x; exact (hbd₁ v t (mem_of_mem_nhds hs₁)).1
  have hf_x : DifferentiableAt ℝ (fun r : ℝ ↦ f t (x + (r : AddCircle L)) v) 0 := by
    obtain ⟨s₂, _, hs₂, _, _, _, _, hbd₂⟩ := hx_dom t x; exact (hbd₂ v 0 (mem_of_mem_nhds hs₂)).1
  have hg_fun : (fun s : ℝ ↦ g s x v) =
      fun s : ℝ ↦ ε⁻¹ * (f s x v - shiftedMaxwellian (ρ s x) (E s x) v) := funext fun s ↦ by
    rw [(isMicroMacroSplit_def L ε ρ E f g).mp hsplit s x v]; field_simp [hε]; ring
  have hg_xfun : (fun y : AddCircle L ↦ g t y v) =
      fun y : AddCircle L ↦ ε⁻¹ * (f t y v - shiftedMaxwellian (ρ t y) (E t y) v) :=
    funext fun y ↦ by
      rw [(isMicroMacroSplit_def L ε ρ E f g).mp hsplit t y v]; field_simp [hε]; ring
  have hcol_g : genFpCollision (E t x) (g t x) v = ε⁻¹ * genFpCollision (E t x) (f t x) v := by
    have hf_eq : f t x = fun w : ℝ ↦ shiftedMaxwellian (ρ t x) (E t x) w + ε * g t x w :=
      funext ((isMicroMacroSplit_def L ε ρ E f g).mp hsplit t x)
    rw [hf_eq, genFpCollision_add_shiftedMaxwellian]; field_simp [hε]
  have hcol_f : genFpCollision (E t x) (f t x) v =
      ε * (deriv (fun s : ℝ ↦ f s x v) t + v * dxDeriv L (fun y ↦ f t y v) x) := by
    rw [hpde t x v]; field_simp [hε]
  rw [hg_fun, deriv_const_mul_field, deriv_fun_sub hf_t hM_tdiff, hM_tderiv, hg_xfun,
    dxDeriv_smul, dxDeriv_sub hf_x hM_xdiff, hcol_g, hcol_f]
  field_simp [hε]; ring

/-- Reverse micro--macro equivalence: recovering `IsVpfpFluxEq` from the micro--macro system. -/
theorem vpfpFluxEq_of_micro_macro {L : ℝ} [Fact (0 < L)] {ε : ℝ} (hε : ε ≠ 0)
    {η : C(AddCircle L, ℝ)} {f g : ℝ → AddCircle L → ℝ → ℝ} {ρ E : ℝ → C(AddCircle L, ℝ)}
    (hsplit : IsMicroMacroSplit L ε ρ E f g)
    (hzero : ∀ (t : ℝ) (x : AddCircle L), velMomentCont (g t x) = 0)
    (hpoisson : ∀ t : ℝ, E t = periodicPoisson L (ρ t - η))
    (hmacro : IsContinuousMacroUpdate L ε ρ E g) (hmicro : IsContinuousMicroEq L ε ρ E g)
    (hg_int : ∀ (t : ℝ) (x : AddCircle L), Integrable (g t x) volume)
    (hρ_t : ∀ t : ℝ, DifferentiableAt ℝ ρ t)
    (hρ_x : ∀ (t : ℝ) (x : AddCircle L),
      DifferentiableAt ℝ (fun s : ℝ ↦ ρ t (x + (s : AddCircle L))) 0)
    (hg_tdiff : ∀ (t : ℝ) (x : AddCircle L) (v : ℝ), DifferentiableAt ℝ (fun s : ℝ ↦ g s x v) t)
    (hg_xdiff : ∀ (t : ℝ) (x : AddCircle L) (v : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ g t (x + (s : AddCircle L)) v) 0) :
    IsVpfpFluxEq L ε η f ρ E := by
  rw [isVpfpFluxEq_def]; refine ⟨fun t x ↦ ?_, hpoisson, fun t x v ↦ ?_⟩
  · have hf_fun : f t x = fun w : ℝ ↦ shiftedMaxwellian (ρ t x) (E t x) w + ε * g t x w :=
      funext ((isMicroMacroSplit_def L ε ρ E f g).mp hsplit t x)
    rw [hf_fun, velMomentCont_add (integrable_shiftedMaxwellian (ρ t x) (E t x))
        ((hg_int t x).const_mul ε),
      velMomentCont_shiftedMaxwellian, velMomentCont_smul, hzero t x, mul_zero, add_zero]
  · obtain ⟨dFluxM, dFluxG, hdM, hdG, hmic⟩ := (isContinuousMicroEq_def L ε ρ E g).mp hmicro t
    obtain ⟨hM_tdiff, hM_xdiff, hM_tderiv⟩ :=
      maxwellian_split_derivs hpoisson hmacro (hρ_t t) (hρ_x t) dFluxM dFluxG hdM hdG x v
    have hf_tderiv : deriv (fun s : ℝ ↦ f s x v) t =
        deriv (fun s : ℝ ↦ shiftedMaxwellian (ρ s x) (E s x) v) t +
          ε * deriv (fun s : ℝ ↦ g s x v) t := by
      have hfun : (fun s : ℝ ↦ f s x v) =
          fun s : ℝ ↦ shiftedMaxwellian (ρ s x) (E s x) v + ε * g s x v :=
        funext fun s ↦ (isMicroMacroSplit_def L ε ρ E f g).mp hsplit s x v
      rw [hfun, deriv_fun_add hM_tdiff ((hg_tdiff t x v).const_mul ε), deriv_const_mul_field]
    have hf_xderiv : dxDeriv L (fun y ↦ f t y v) x =
        dxDeriv L (fun y ↦ shiftedMaxwellian (ρ t y) (E t y) v) x +
          ε * dxDeriv L (fun y ↦ g t y v) x := by
      have hfun : (fun y : AddCircle L ↦ f t y v) =
          fun y : AddCircle L ↦ shiftedMaxwellian (ρ t y) (E t y) v + ε * g t y v :=
        funext fun y ↦ (isMicroMacroSplit_def L ε ρ E f g).mp hsplit t y v
      rw [hfun, dxDeriv_add hM_xdiff ((hg_xdiff t x v).const_mul ε), dxDeriv_smul]
    have hcol_f : genFpCollision (E t x) (f t x) v = ε * genFpCollision (E t x) (g t x) v := by
      have hf_eq : f t x = fun w : ℝ ↦ shiftedMaxwellian (ρ t x) (E t x) w + ε * g t x w :=
        funext ((isMicroMacroSplit_def L ε ρ E f g).mp hsplit t x)
      rw [hf_eq, genFpCollision_add_shiftedMaxwellian]
    have hmic_v := hmic x v; rw [hf_tderiv, hf_xderiv, hM_tderiv, hcol_f]
    field_simp [hε] at hmic_v ⊢; linarith

/-- Exact solvability identity for `firstOrderCorrectionRhs`:
$\langle v\,\partial_x M - \partial_\rho M\,\partial_x(\rho E) -
\partial_E M\,\mathcal{P}(\partial_x(\rho E)) \rangle_v = 0$. -/
theorem velMomentCont_firstOrderCorrectionRhs_eq_zero {L : ℝ} [Fact (0 < L)]
    {ρ E dFluxM : C(AddCircle L, ℝ)} {x : AddCircle L}
    (hdFlux : dFluxM x = dxDeriv L (fun y ↦ ρ y * E y) x)
    (hρ_x : DifferentiableAt ℝ (fun s : ℝ ↦ ρ (x + (s : AddCircle L))) 0)
    (hE_x : DifferentiableAt ℝ (fun s : ℝ ↦ E (x + (s : AddCircle L))) 0) :
    velMomentCont (firstOrderCorrectionRhs L ρ E dFluxM x) = 0 := by
  let a₁ : ℝ → ℝ := fun v ↦ dxDeriv L ρ x * (v * dRhoMaxwellian (E x) v)
  let a₂ : ℝ → ℝ := fun v ↦ dxDeriv L E x * (v * dEMaxwellian (ρ x) (E x) v)
  let a₃ : ℝ → ℝ := fun v ↦ dFluxM x * dRhoMaxwellian (E x) v
  let a₄ : ℝ → ℝ := fun v ↦ periodicPoisson L dFluxM x * dEMaxwellian (ρ x) (E x) v
  have hfun : firstOrderCorrectionRhs L ρ E dFluxM x = fun v : ℝ ↦ (a₁ v + a₂ v - a₃ v) - a₄ v :=
    funext fun v ↦ by
      simp only [a₁, a₂, a₃, a₄, firstOrderCorrectionRhs_def,
        dxDeriv_shiftedMaxwellian_comp hρ_x hE_x]; ring
  have hi1 : Integrable a₁ volume := (integrable_mul_unitMaxwellian (E x)).const_mul _
  have hi2 : Integrable a₂ volume := (integrable_mul_dEMaxwellian (ρ x) (E x)).const_mul _
  have hi3 : Integrable a₃ volume := (integrable_dRhoMaxwellian (E x)).const_mul _
  have hi4 : Integrable a₄ volume := (integrable_dEMaxwellian (ρ x) (E x)).const_mul _
  have hm1 : velMomentCont (fun v : ℝ ↦ v * dRhoMaxwellian (E x) v) = E x := by
    simpa only [dRhoMaxwellian_eq_unitMaxwellian, ← shiftedMaxwellian_one, one_mul] using
      velMomentCont_mul_shiftedMaxwellian 1 (E x)
  have hi12 : Integrable (fun v : ℝ ↦ a₁ v + a₂ v) volume := Integrable.fun_add hi1 hi2
  have hi123 : Integrable (fun v : ℝ ↦ a₁ v + a₂ v - a₃ v) volume :=
    (hi12.sub hi3).congr (ae_of_all volume fun _ ↦ rfl)
  rw [hfun, velMomentCont_sub hi123 hi4, velMomentCont_sub hi12 hi3, velMomentCont_add hi1 hi2]
  simp only [a₁, a₂, a₃, a₄, velMomentCont_smul, hm1, velMomentCont_mul_dEMaxwellian,
    velMomentCont_dRhoMaxwellian, velMomentCont_dEMaxwellian, hdFlux, dxDeriv_mul hρ_x hE_x]
  ring

end Equations

end Papers.arxiv_2610_25569
