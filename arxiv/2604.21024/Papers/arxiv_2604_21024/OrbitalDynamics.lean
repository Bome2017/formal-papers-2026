module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Marco Quadrelli, Rashied
   Amini, Maria Hakuba, Charles Reynerson, David Wiese, "Modeling and Control for Distributed
   Measurements of the Earth's Energy Imbalance", arXiv:2604.21024,
   https://arxiv.org/abs/2604.21024. Original paper copyright (c) 2026 the author(s) and (c) 2025
   California Institute of Technology (government sponsorship acknowledged), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_21024.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Sphere.GeographicChart

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Dynamics.RigidBody.FrameMotion
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 2: Reference Frames and Orbital Perturbation Dynamics (`arXiv:2604.21024`)

Formalizes the reference-frame kinematics and orbital perturbation models of
*Modeling and Control for Distributed Measurements of the Earth's Energy Imbalance*
(`arXiv:2604.21024`, Section 2, `Sections/2_dynamics.tex`):

## Main declarations

- **Reference frames**: `bodyRelLVLHRotation` (`R_BL = R_BI * R_LIᵀ`), `SO(3)` closure,
  orthogonality, and vector action.
- **Perturbed and Kepler two-body dynamics**: `orbitalPerturbedRHS`, `IsPerturbedTwoBodyOrbit`,
  `IsKeplerTwoBodyOrbit`, `keplerSpecificEnergy`, conservation of specific angular momentum
  `r t ⨯₃ v t` and specific Kepler energy along two-body trajectories, plus a circular LEO orbit
  witness on `earthCelestialParams`.
- **Geopotential model**: `geocentricLat`, `geocentricLon`, `geopotentialTerm`,
  `geopotentialTruncated`, `geopotential` (guarded `tsum`), `geopotentialTruncatedAccel`,
  `geopotentialAccel`, monopole reduction `geopotentialTruncated_zero`, termwise differentiability
  away from the polar axis, term-by-term gradient theorem `geopotential_acceleration_eq_gradient`,
  and exact degree-2 zonal `J₂` gradient witness `hasGradientAt_j2PotentialKernel`.
- **Atmospheric drag and solar radiation pressure**: `dragAccel`, `dotProduct_dragAccel_nonpos`,
  `dragAccel_norm`, `srpAccel`, umbra/absorptive/specular/penumbra specializations, and
  `dotProduct_eSun_srpAccel_nonpos`.
- **Third-body perturbations**: exact `thirdBodyAccel`, first-order `thirdBodyTidalAccel`
  (radial stretching and orthogonal compression), and `printedThirdBodyAccel` with counterexample
  witnesses for the missing tidal quadrupole term.
- **Earth tides and relativistic correction**: `tidalShiftedGeopotentialTruncated`,
  `tidalShiftedGeopotential`, additivity theorems, `relativisticAccel`, and
  `relativisticAccel_eq_vec`.
- **Earth albedo and blackbody exitance**: `earthAlbedoElementAccel`, `earthAlbedoAccel`,
  Lochry rewrite, positive radiation-pressure directionality, and
  `blackbody_exitance_eq_solarIrradiance_div_four` via `Geometry.Sphere.sphericalSurfaceIntegral`,
  with concrete witnesses on `earthCelestialParams`, `section4Spacecraft`, `knockeAlbedoCoeffs`,
  and `sampleEarthAlbedoElement`.

## Source correspondence

From `Sections/2_dynamics.tex`:
- Reference frames (`\S 2.1`): `bodyRelLVLHRotation` and `SO(3)` transition properties.
- Governing orbital equation (`\S 2.2`, `governing`): `orbitalPerturbedRHS`,
  `IsPerturbedTwoBodyOrbit`, `IsKeplerTwoBodyOrbit`, angular-momentum and energy conservation.
- Gravity acceleration (`\S 2.2.1`): `geopotentialTruncated`, `geopotential`, `geopotentialAccel`,
  `geopotentialTruncated_zero`, `geopotential_acceleration_eq_gradient`, `J₂` witness.
- Atmospheric drag (`\S 2.2.2`, `eq:drag`): `dragAccel`, dissipation, and norm formula.
- Solar radiation pressure (`\S 2.2.3`, `eq:srp`): `srpAccel`, umbra/penumbra/absorptive/specular.
- Third-body acceleration (`\S 2.2.4`): `thirdBodyAccel`, `thirdBodyTidalAccel`,
  `printedThirdBodyAccel`.
- Earth tides and relativistic correction (`\S 2.2.5`–`\S 2.2.6`): `tidalShiftedGeopotential`,
  `relativisticAccel`, `relativisticAccel_eq_vec`.
- Earth albedo and blackbody exitance (`\S 2.2.7`, `eq:total_albedo`, `eq:ind_albedo`):
  `earthAlbedoElementAccel`, `earthAlbedoAccel`, `blackbody_exitance_eq_solarIrradiance_div_four`.

## Formalization Notes

In `Sections/2_dynamics.tex` (third-body perturbation equation), the printed formula
`-\frac{\mu}{s^3} r` omits the directional tidal quadrupole term
`+3 \frac{\mu}{\|s\|^3} (r \cdot \hat{s}) \hat{s}` from the first-order expansion of the
differential third-body acceleration. Along the Earth–perturber line `r = c • s` (`c ≠ 0`),
the printed expression produces the opposite sign and half the magnitude of the tidal term; see
`printedThirdBodyAccel_ne_thirdBodyAccel_witness` and
`printedThirdBodyAccel_ne_thirdBodyTidalAccel_radial`.
-/

@[expose] public section

namespace Papers.arxiv_2604_21024

open scoped Matrix Gradient Real Topology

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x :=
  (dotProduct_self_nonneg' x).lt_of_ne' (mt dotProduct_self_eq_zero.mp hx)

/-! ### 1. Reference frames (`ECI`, `LVLH`, `Body`) -/

/-- Relative rotation matrix `R_{BL} = R_{BI} R_{LI}ᵀ` transforming vectors from the Local Vertical
Local Horizontal (`LVLH`) frame to the spacecraft body frame, given ECI-to-body rotation `R_BI`
and ECI-to-LVLH rotation `R_LI`. -/
def bodyRelLVLHRotation (R_BI R_LI : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  R_BI * R_LIᵀ

theorem bodyRelLVLHRotation_def (R_BI R_LI : Matrix (Fin 3) (Fin 3) ℝ) :
    bodyRelLVLHRotation R_BI R_LI = R_BI * R_LIᵀ := rfl

@[simp, grind =]
theorem bodyRelLVLHRotation_apply (R_BI R_LI : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    bodyRelLVLHRotation R_BI R_LI i j = (R_BI * R_LIᵀ) i j := rfl

/-- Applying `bodyRelLVLHRotation R_BI R_LI` to a vector `v` recovers `R_BI *ᵥ (R_LIᵀ *ᵥ v)`. -/
theorem bodyRelLVLHRotation_mulVec_eq (R_BI R_LI : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    bodyRelLVLHRotation R_BI R_LI *ᵥ v = R_BI *ᵥ (R_LIᵀ *ᵥ v) := by
  rw [bodyRelLVLHRotation_def, Matrix.mulVec_mulVec]

/-- If `R_BI, R_LI ∈ \mathrm{SO}(3)`, then `bodyRelLVLHRotation R_BI R_LI ∈ \mathrm{SO}(3)`. -/
theorem bodyRelLVLHRotation_mem_specialOrthogonalGroup {R_BI R_LI : Matrix (Fin 3) (Fin 3) ℝ}
    (hBI : R_BI ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hLI : R_LI ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    bodyRelLVLHRotation R_BI R_LI ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [bodyRelLVLHRotation_def]
  exact Submonoid.mul_mem _ hBI (Dynamics.transpose_mem_specialOrthogonalGroup hLI)

/-- Right orthogonality of `bodyRelLVLHRotation R_BI R_LI` when `R_BI, R_LI ∈ \mathrm{O}(3)`. -/
theorem bodyRelLVLHRotation_mul_transpose {R_BI R_LI : Matrix (Fin 3) (Fin 3) ℝ}
    (hBI : R_BI ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hLI : R_LI ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    bodyRelLVLHRotation R_BI R_LI * (bodyRelLVLHRotation R_BI R_LI)ᵀ = 1 := by
  rw [bodyRelLVLHRotation_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc R_LIᵀ, (Matrix.mem_orthogonalGroup_iff' _ _).mp hLI,
    Matrix.one_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp hBI]

/-- Left orthogonality of `bodyRelLVLHRotation R_BI R_LI` when `R_BI, R_LI ∈ \mathrm{O}(3)`. -/
theorem bodyRelLVLHRotation_transpose_mul {R_BI R_LI : Matrix (Fin 3) (Fin 3) ℝ}
    (hBI : R_BI ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hLI : R_LI ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (bodyRelLVLHRotation R_BI R_LI)ᵀ * bodyRelLVLHRotation R_BI R_LI = 1 := by
  rw [bodyRelLVLHRotation_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc R_BIᵀ, (Matrix.mem_orthogonalGroup_iff' _ _).mp hBI,
    Matrix.one_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp hLI]

/-- When the body and LVLH frames share `R ∈ \mathrm{O}(3)`, `bodyRelLVLHRotation R R = 1`. -/
theorem bodyRelLVLHRotation_self {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : bodyRelLVLHRotation R R = 1 := by
  rw [bodyRelLVLHRotation_def, (Matrix.mem_orthogonalGroup_iff _ _).mp hR]

/-! ### 2. Governing perturbed two-body dynamics and Kepler conservation laws -/

/-- Right-hand side `-\frac{\mu}{\|r\|^3} r + \nabla R(r)` of the perturbed two-body orbital
equation `\ddot{r} + \frac{\mu}{\|r\|^3} r = \frac{\partial R}{\partial r}` in the ECI frame. -/
noncomputable def orbitalPerturbedRHS (μ : ℝ) (R : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(μ / (Real.sqrt (r ⬝ᵥ r)) ^ 3) • r + WithLp.ofLp (gradient R (WithLp.toLp 2 r))

theorem orbitalPerturbedRHS_def (μ : ℝ) (R : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ) :
    orbitalPerturbedRHS μ R r =
      -(μ / (Real.sqrt (r ⬝ᵥ r)) ^ 3) • r + WithLp.ofLp (gradient R (WithLp.toLp 2 r)) := rfl

@[simp, grind =]
theorem orbitalPerturbedRHS_apply (μ : ℝ) (R : EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin 3 → ℝ)
    (i : Fin 3) :
    orbitalPerturbedRHS μ R r i =
      -(μ / (Real.sqrt (r ⬝ᵥ r)) ^ 3) * r i + gradient R (WithLp.toLp 2 r) i := by
  rw [orbitalPerturbedRHS_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]

/-- For zero perturbing potential `R = 0`, `orbitalPerturbedRHS` reduces to the pure Keplerian
central gravitational acceleration `-\frac{\mu}{\|r\|^3} r`. -/
@[simp, grind =]
theorem orbitalPerturbedRHS_zero_pert (μ : ℝ) (r : Fin 3 → ℝ) :
    orbitalPerturbedRHS μ (fun _ ↦ 0) r = -(μ / (Real.sqrt (r ⬝ᵥ r)) ^ 3) • r := by
  rw [orbitalPerturbedRHS_def, gradient_fun_const, WithLp.ofLp_zero, add_zero]

/-- Trajectory predicate stating that `(r, v)` solves perturbed two-body orbital dynamics. -/
def IsPerturbedTwoBodyOrbit (μ : ℝ) (R : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt r (v t) t ∧ HasDerivAt v (orbitalPerturbedRHS μ R (r t)) t

theorem isPerturbedTwoBodyOrbit_def (μ : ℝ) (R : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : ℝ → Fin 3 → ℝ) :
    IsPerturbedTwoBodyOrbit μ R r v =
      (∀ t : ℝ, HasDerivAt r (v t) t ∧ HasDerivAt v (orbitalPerturbedRHS μ R (r t)) t) := rfl

@[simp, grind =]
theorem isPerturbedTwoBodyOrbit_iff {μ : ℝ} {R : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r v : ℝ → Fin 3 → ℝ} :
    IsPerturbedTwoBodyOrbit μ R r v ↔
      ∀ t : ℝ, HasDerivAt r (v t) t ∧ HasDerivAt v (orbitalPerturbedRHS μ R (r t)) t := Iff.rfl

/-- Trajectory predicate for an unperturbed Kepler two-body orbit (`R = 0`). -/
def IsKeplerTwoBodyOrbit (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) : Prop :=
  IsPerturbedTwoBodyOrbit μ (fun _ ↦ 0) r v

theorem isKeplerTwoBodyOrbit_def (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) :
    IsKeplerTwoBodyOrbit μ r v = IsPerturbedTwoBodyOrbit μ (fun _ ↦ 0) r v := rfl

@[simp, grind =]
theorem isKeplerTwoBodyOrbit_iff {μ : ℝ} {r v : ℝ → Fin 3 → ℝ} :
    IsKeplerTwoBodyOrbit μ r v ↔
      ∀ t : ℝ,
        HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) • r t) t := by
  rw [isKeplerTwoBodyOrbit_def, isPerturbedTwoBodyOrbit_iff]
  simp only [orbitalPerturbedRHS_zero_pert]

/-- Derivative of Euclidean radius `s ↦ \sqrt{r(s) \cdot r(s)}` at `r t ≠ 0`. -/
theorem hasDerivAt_sqrt_dotProduct {r : ℝ → Fin 3 → ℝ} {v_t : Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt r v_t t) (hr_ne : r t ≠ 0) :
    HasDerivAt (fun s ↦ Real.sqrt (r s ⬝ᵥ r s)) ((r t ⬝ᵥ v_t) / Real.sqrt (r t ⬝ᵥ r t)) t := by
  have hpos : 0 < r t ⬝ᵥ r t := dotProduct_self_pos_of_ne_zero hr_ne
  refine ((Dynamics.hasDerivAt_dotProduct hr hr).sqrt hpos.ne').congr_deriv ?_
  rw [dotProduct_comm v_t (r t), ← two_mul, mul_div_mul_left _ _ two_ne_zero]

/-- **Conservation of specific angular momentum (derivative form)**: along any unperturbed Kepler
two-body orbit, `(d/dt)(r(t) \times v(t)) = 0`. -/
theorem hasDerivAt_angularMomentum_of_isKeplerTwoBodyOrbit {μ : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (h : IsKeplerTwoBodyOrbit μ r v) (t : ℝ) : HasDerivAt (fun s ↦ r s ⨯₃ v s) 0 t := by
  obtain ⟨hr, hv⟩ := isKeplerTwoBodyOrbit_iff.mp h t
  refine (Dynamics.hasDerivAt_cross hr hv).congr_deriv ?_
  rw [cross_self, zero_add, LinearMap.map_smul, cross_self, smul_zero]

/-- **Conservation of specific angular momentum**: along any unperturbed Kepler two-body orbit,
`r t \times v t = r 0 \times v 0` for all `t : ℝ`. -/
theorem angularMomentum_const_of_isKeplerTwoBodyOrbit {μ : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (h : IsKeplerTwoBodyOrbit μ r v) (t : ℝ) : r t ⨯₃ v t = r 0 ⨯₃ v 0 := by
  ext i
  exact is_const_of_deriv_eq_zero
    (fun s ↦ ((hasDerivAt_pi.mp (hasDerivAt_angularMomentum_of_isKeplerTwoBodyOrbit h s))
      i).differentiableAt)
    (fun s ↦ ((hasDerivAt_pi.mp (hasDerivAt_angularMomentum_of_isKeplerTwoBodyOrbit h s))
      i).deriv)
    t 0

/-- Specific Kepler mechanical energy `\frac{1}{2} \|v\|^2 - \frac{\mu}{\|r\|}`. -/
noncomputable def keplerSpecificEnergy (μ : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  (v ⬝ᵥ v) / 2 - μ / Real.sqrt (r ⬝ᵥ r)

theorem keplerSpecificEnergy_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    keplerSpecificEnergy μ r v = (v ⬝ᵥ v) / 2 - μ / Real.sqrt (r ⬝ᵥ r) := rfl

/-- **Conservation of specific Kepler energy (derivative form)**: at `r t ≠ 0` along an
unperturbed Kepler two-body orbit, `(d/dt)(\|v\|^2/2 - \mu/\|r\|) = 0`. -/
theorem hasDerivAt_keplerSpecificEnergy_of_isKeplerTwoBodyOrbit {μ : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (h : IsKeplerTwoBodyOrbit μ r v) {t : ℝ} (hr_ne : r t ≠ 0) :
    HasDerivAt (fun s ↦ keplerSpecificEnergy μ (r s) (v s)) 0 t := by
  obtain ⟨hr, hv⟩ := isKeplerTwoBodyOrbit_iff.mp h t
  let R : ℝ := Real.sqrt (r t ⬝ᵥ r t)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hr_ne)
  have hkin : HasDerivAt (fun s ↦ (v s ⬝ᵥ v s) / 2) (-(μ / R ^ 3) * (r t ⬝ᵥ v t)) t := by
    refine ((Dynamics.hasDerivAt_dotProduct hv hv).div_const 2).congr_deriv ?_
    rw [dotProduct_comm (-(μ / R ^ 3) • r t) (v t), dotProduct_smul, smul_eq_mul, ← two_mul,
      mul_div_cancel_left₀ _ two_ne_zero, dotProduct_comm (v t) (r t)]
  have hinv : HasDerivAt (fun s ↦ μ / Real.sqrt (r s ⬝ᵥ r s)) (-(μ * (r t ⬝ᵥ v t) / R ^ 3)) t := by
    have hfun : (fun s ↦ μ / Real.sqrt (r s ⬝ᵥ r s)) =
        fun s ↦ μ * (Real.sqrt (r s ⬝ᵥ r s))⁻¹ := funext fun s ↦ div_eq_mul_inv _ _
    rw [hfun]
    refine (((hasDerivAt_sqrt_dotProduct hr hr_ne).inv hR_pos.ne').const_mul μ).congr_deriv ?_
    change μ * (-((r t ⬝ᵥ v t) / R) / R ^ 2) = -(μ * (r t ⬝ᵥ v t) / R ^ 3)
    field_simp [hR_pos.ne']
  refine (hkin.sub hinv).congr_deriv ?_; ring

/-- **Conservation of specific Kepler energy**: along any collision-free unperturbed Kepler
two-body orbit (`∀ s, r s ≠ 0`), `keplerSpecificEnergy μ (r t) (v t)` is constant in `t`. -/
theorem keplerSpecificEnergy_const_of_isKeplerTwoBodyOrbit {μ : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (h : IsKeplerTwoBodyOrbit μ r v) (hr_ne : ∀ s : ℝ, r s ≠ 0) (t : ℝ) :
    keplerSpecificEnergy μ (r t) (v t) = keplerSpecificEnergy μ (r 0) (v 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_keplerSpecificEnergy_of_isKeplerTwoBodyOrbit h (hr_ne s)).differentiableAt)
    (fun s ↦ (hasDerivAt_keplerSpecificEnergy_of_isKeplerTwoBodyOrbit h (hr_ne s)).deriv)
    t 0

/-- Circular equatorial Kepler two-body orbit witness at radius `R₀ > 0` and mean motion
`ω = \sqrt{\mu / R₀^3}`. -/
theorem circularKeplerOrbit_isKeplerTwoBodyOrbit {μ R₀ ω : ℝ} (hR : 0 < R₀)
    (hω : ω ^ 2 = μ / R₀ ^ 3) :
    let r : ℝ → Fin 3 → ℝ := fun t ↦ ![R₀ * Real.cos (ω * t), R₀ * Real.sin (ω * t), 0]
    let v : ℝ → Fin 3 → ℝ :=
      fun t ↦ ![-(R₀ * ω * Real.sin (ω * t)), R₀ * ω * Real.cos (ω * t), 0]
    IsKeplerTwoBodyOrbit μ r v ∧ ∀ t : ℝ, r t ≠ 0 := by
  intro r v
  have hr_norm : ∀ t : ℝ, Real.sqrt (r t ⬝ᵥ r t) = R₀ := fun t ↦ by
    have hdot : r t ⬝ᵥ r t = R₀ ^ 2 := by
      simp only [r, Matrix.vec3_dotProduct, Matrix.cons_val]
      linear_combination R₀ ^ 2 * Real.cos_sq_add_sin_sq (ω * t)
    rw [hdot, Real.sqrt_sq hR.le]
  refine ⟨isKeplerTwoBodyOrbit_iff.mpr fun t ↦ ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
  · rw [hasDerivAt_pi]; intro i
    match i with
    | 0 =>
      refine (((Real.hasDerivAt_cos (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω)).const_mul R₀).congr_deriv ?_
      change R₀ * (-Real.sin (ω * t) * (ω * 1)) = -(R₀ * ω * Real.sin (ω * t)); ring
    | 1 =>
      refine (((Real.hasDerivAt_sin (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω)).const_mul R₀).congr_deriv ?_
      change R₀ * (Real.cos (ω * t) * (ω * 1)) = R₀ * ω * Real.cos (ω * t); ring
    | 2 => exact hasDerivAt_const t (0 : ℝ)
  · rw [hasDerivAt_pi]; intro i; rw [hr_norm t]
    match i with
    | 0 =>
      refine (((Real.hasDerivAt_sin (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω)).const_mul (R₀ * ω)).neg.congr_deriv ?_
      change -(R₀ * ω * (Real.cos (ω * t) * (ω * 1))) = -(μ / R₀ ^ 3) * (R₀ * Real.cos (ω * t))
      rw [← hω]; ring
    | 1 =>
      refine (((Real.hasDerivAt_cos (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω)).const_mul (R₀ * ω)).congr_deriv ?_
      change R₀ * ω * (-Real.sin (ω * t) * (ω * 1)) = -(μ / R₀ ^ 3) * (R₀ * Real.sin (ω * t))
      rw [← hω]; ring
    | 2 => refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_; change 0 = -(μ / R₀ ^ 3) * 0; ring
  · have hz := hr_norm t; rw [ht, zero_dotProduct, Real.sqrt_zero] at hz; linarith

/-- Non-degenerate 500 km circular LEO Kepler orbit witness using `earthCelestialParams`. -/
theorem earthCircularLEO_witness :
    let R₀ : ℝ := earthCelestialParams.earthRadius + 500000
    let ω : ℝ := Real.sqrt (earthCelestialParams.mu / R₀ ^ 3)
    let r : ℝ → Fin 3 → ℝ := fun t ↦ ![R₀ * Real.cos (ω * t), R₀ * Real.sin (ω * t), 0]
    let v : ℝ → Fin 3 → ℝ :=
      fun t ↦ ![-(R₀ * ω * Real.sin (ω * t)), R₀ * ω * Real.cos (ω * t), 0]
    IsKeplerTwoBodyOrbit earthCelestialParams.mu r v ∧
      ∀ t : ℝ, keplerSpecificEnergy earthCelestialParams.mu (r t) (v t) =
        -(earthCelestialParams.mu / (2 * R₀)) := by
  intro R₀ ω r v
  have hR : 0 < R₀ := by simp only [R₀, earthCelestialParams_earthRadius]; norm_num
  have hμ : 0 < earthCelestialParams.mu := by simp [earthCelestialParams_mu]
  have hω : ω ^ 2 = earthCelestialParams.mu / R₀ ^ 3 := Real.sq_sqrt (by positivity)
  obtain ⟨horb, _⟩ := circularKeplerOrbit_isKeplerTwoBodyOrbit hR hω
  refine ⟨horb, fun t ↦ ?_⟩
  have hdot : r t ⬝ᵥ r t = R₀ ^ 2 := by
    simp only [r, Matrix.vec3_dotProduct, Matrix.cons_val]
    linear_combination R₀ ^ 2 * Real.cos_sq_add_sin_sq (ω * t)
  have hvdot : v t ⬝ᵥ v t = (R₀ * ω) ^ 2 := by
    simp only [v, Matrix.vec3_dotProduct, Matrix.cons_val]
    linear_combination (R₀ * ω) ^ 2 * Real.sin_sq_add_cos_sq (ω * t)
  rw [keplerSpecificEnergy_def, hdot, hvdot, Real.sqrt_sq hR.le,
    show (R₀ * ω) ^ 2 = R₀ ^ 2 * ω ^ 2 by ring, hω]
  field_simp [hR.ne']; ring

/-! ### 3. Spherical harmonic geopotential potential and gradient acceleration -/

/-- Geocentric latitude `\phi = \arcsin(z / \|x\|)` for `x : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def geocentricLat (x : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.arcsin (x 2 / ‖x‖)

theorem geocentricLat_def (x : EuclideanSpace ℝ (Fin 3)) :
    geocentricLat x = Real.arcsin (x 2 / ‖x‖) := rfl

/-- Geocentric longitude `\lambda = \arg(x_0 + i x_1)` for `x : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def geocentricLon (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)

theorem geocentricLon_def (x : EuclideanSpace ℝ (Fin 3)) :
    geocentricLon x = Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) := rfl

/-- At any non-origin point `x ≠ 0`, `\sin(\mathrm{geocentricLat}(x)) = x_2 / \|x\|`. -/
@[simp, grind =]
theorem sin_geocentricLat {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Real.sin (geocentricLat x) = x 2 / ‖x‖ := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hbd : |x 2 / ‖x‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnorm, div_le_one hnorm]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
  rw [geocentricLat_def, Real.sin_arcsin (abs_le.mp hbd).1 (abs_le.mp hbd).2]

private lemma complex_xy_pow_eq_exp {x : EuclideanSpace ℝ (Fin 3)} (hxy : x 0 ^ 2 + x 1 ^ 2 ≠ 0)
    (m : ℕ) :
    (((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ)) ^ m =
      Complex.exp (((m : ℝ) * geocentricLon x : ℝ) * Complex.I) := by
  set z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := fun h ↦ hxy (by
    have h0 : x 0 = 0 := by simpa [z] using congrArg Complex.re h
    have h1 : x 1 = 0 := by simpa [z] using congrArg Complex.im h
    simp [h0, h1])
  have hzn : ‖z‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [z]
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
  have hunit : z / (‖z‖ : ℂ) = Complex.exp (geocentricLon x * Complex.I) := by
    rw [geocentricLon_def, div_eq_iff hnorm_ne, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  rw [← hzn, hunit, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Away from the polar axis (`x_0^2 + x_1^2 ≠ 0`), `\cos(m \lambda)` equals the real part of
`((x_0 + i x_1) / \sqrt{x_0^2 + x_1^2})^m`. -/
theorem cos_mul_geocentricLon {x : EuclideanSpace ℝ (Fin 3)} (hxy : x 0 ^ 2 + x 1 ^ 2 ≠ 0)
    (m : ℕ) :
    Real.cos ((m : ℝ) * geocentricLon x) =
      ((((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) /
        (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ)) ^ m).re := by
  rw [complex_xy_pow_eq_exp hxy m, Complex.exp_ofReal_mul_I_re]

/-- Away from the polar axis (`x_0^2 + x_1^2 ≠ 0`), `\sin(m \lambda)` equals the imaginary part
of `((x_0 + i x_1) / \sqrt{x_0^2 + x_1^2})^m`. -/
theorem sin_mul_geocentricLon {x : EuclideanSpace ℝ (Fin 3)} (hxy : x 0 ^ 2 + x 1 ^ 2 ≠ 0)
    (m : ℕ) :
    Real.sin ((m : ℝ) * geocentricLon x) =
      ((((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) /
        (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ)) ^ m).im := by
  rw [complex_xy_pow_eq_exp hxy m, Complex.exp_ofReal_mul_I_im]

/-- Degree-`n`, order-`m` spherical harmonic term of the Earth geopotential at `x`. -/
noncomputable def geopotentialTerm (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (n m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (cp.mu / ‖x‖) * (cp.earthRadius / ‖x‖) ^ n *
    Real.assocLegendre n (m : ℤ) (Real.sin (geocentricLat x)) *
    (C n m * Real.cos ((m : ℝ) * geocentricLon x) + S n m * Real.sin ((m : ℝ) * geocentricLon x))

theorem geopotentialTerm_def (cp : CelestialParams) (C S : ℕ → ℕ → ℝ) (n m : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    geopotentialTerm cp C S n m x =
      (cp.mu / ‖x‖) * (cp.earthRadius / ‖x‖) ^ n *
        Real.assocLegendre n (m : ℤ) (Real.sin (geocentricLat x)) *
        (C n m * Real.cos ((m : ℝ) * geocentricLon x) +
          S n m * Real.sin ((m : ℝ) * geocentricLon x)) := rfl

/-- Every spherical harmonic term with order `m > n` vanishes identically. -/
@[simp, grind =]
theorem geopotentialTerm_eq_zero_of_lt (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    {n m : ℕ} (hnm : n < m) (x : EuclideanSpace ℝ (Fin 3)) :
    geopotentialTerm cp C S n m x = 0 := by
  rw [geopotentialTerm_def, Real.assocLegendre_eq_zero_of_gt (Int.ofNat_lt.mpr hnm), mul_zero,
    zero_mul]

/-- Truncated degree-`N` spherical harmonic Earth geopotential on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def geopotentialTruncated (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m x

theorem geopotentialTruncated_def (cp : CelestialParams) (C S : ℕ → ℕ → ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    geopotentialTruncated cp C S N x =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (n + 1),
        geopotentialTerm cp C S n m x := rfl

/-- Monopole (`N = 0`) truncation of the geopotential reduces to `(\mu / \|x\|) C_{00}`. -/
@[simp, grind =]
theorem geopotentialTruncated_zero (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    geopotentialTruncated cp C S 0 x = (cp.mu / ‖x‖) * C 0 0 := by
  rw [geopotentialTruncated_def, Finset.sum_range_one, Finset.sum_range_one,
    geopotentialTerm_def, pow_zero, mul_one]
  simp only [Nat.cast_zero, Real.assocLegendre_zero_right, Polynomial.legendre_zero,
    Polynomial.eval_one, mul_one, zero_mul, Real.cos_zero, Real.sin_zero, mul_zero, add_zero]

/-- Infinite spherical harmonic Earth geopotential series on `EuclideanSpace ℝ (Fin 3)`, guarded
by `Summable` over degrees `n : ℕ`. -/
noncomputable def geopotential (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  @ite ℝ (Summable (fun n ↦ ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m x))
    (Classical.propDecidable _) (∑' n : ℕ, ∑' m : ℕ, geopotentialTerm cp C S n m x) 0

theorem geopotential_def (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    geopotential cp C S x =
      @ite ℝ (Summable (fun n ↦ ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m x))
        (Classical.propDecidable _) (∑' n : ℕ, ∑' m : ℕ, geopotentialTerm cp C S n m x) 0 := rfl

private lemma tsum_geopotentialTerm_eq_sum (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∑' m : ℕ, geopotentialTerm cp C S n m x) =
      ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m x := by
  refine tsum_eq_sum fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  exact geopotentialTerm_eq_zero_of_lt cp C S (Nat.lt_of_succ_le hm) x

/-- Unconditional equivalence between `geopotential` and the `tsum` over degrees `n` of finite
order sums `m ≤ n`. -/
theorem geopotential_eq_tsum_range (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    geopotential cp C S x =
      ∑' n : ℕ, ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m x := by
  rw [geopotential_def]
  split_ifs with hs
  · exact tsum_congr fun n ↦ tsum_geopotentialTerm_eq_sum cp C S n x
  · exact (tsum_eq_zero_of_not_summable hs).symm

/-- Convergence of `geopotentialTruncated` to `geopotential` under degree summability. -/
theorem tendsto_geopotentialTruncated {cp : CelestialParams} {C S : ℕ → ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hs : Summable (fun n ↦ ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m x)) :
    Filter.Tendsto (fun N ↦ geopotentialTruncated cp C S N x) Filter.atTop
      (nhds (geopotential cp C S x)) := by
  rw [geopotential_eq_tsum_range]
  exact (hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl

/-- A finite-degree spherical harmonic potential (`C n m = S n m = 0` for `n > N`) agrees with
its degree-`N` truncation `geopotentialTruncated`. -/
theorem geopotential_eq_geopotentialTruncated_of_vanish {cp : CelestialParams}
    {C S : ℕ → ℕ → ℝ} {N : ℕ} (hvan : ∀ n > N, ∀ m ≤ n, C n m = 0 ∧ S n m = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    geopotential cp C S x = geopotentialTruncated cp C S N x := by
  rw [geopotential_eq_tsum_range, geopotentialTruncated_def]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  obtain ⟨hC, hS⟩ := hvan n (Nat.lt_of_succ_le hn) m (Nat.le_of_lt_succ hm)
  rw [geopotentialTerm_def, hC, hS, zero_mul, zero_mul, add_zero, mul_zero]

/-- Truncated degree-`N` geopotential gravitational acceleration, defined as the finite sum of
gradients of spherical harmonic terms. -/
noncomputable def geopotentialTruncatedAccel (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (n + 1),
    gradient (geopotentialTerm cp C S n m) x

theorem geopotentialTruncatedAccel_def (cp : CelestialParams) (C S : ℕ → ℕ → ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    geopotentialTruncatedAccel cp C S N x =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (n + 1),
        gradient (geopotentialTerm cp C S n m) x := rfl

/-- Infinite-series geopotential gravitational acceleration `\nabla U(x)`, defined as the
termwise gradient series `\sum_{n=0}^{\infty} \sum_{m=0}^{\infty} \nabla U_{nm}(x)`. -/
noncomputable def geopotentialAccel (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑' n : ℕ, ∑' m : ℕ, gradient (geopotentialTerm cp C S n m) x

theorem geopotentialAccel_def (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    geopotentialAccel cp C S x =
      ∑' n : ℕ, ∑' m : ℕ, gradient (geopotentialTerm cp C S n m) x := rfl

/-! #### Gradient calculus helpers and differentiability away from the polar axis -/

private lemma hasGradientAt_coord (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) (PiLp.single 2 i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply]

private lemma hasGradientAt_norm_euclidean {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa only [sub_zero] using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 3)) x
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasGradientAt
    (g := fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) hsq
  have hfun : Real.sqrt ∘ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) = norm :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  have heq : (1 / (2 * Real.sqrt (‖x‖ ^ 2))) • ((2 : ℝ) • x) = ‖x‖⁻¹ • x := by
    rw [Real.sqrt_sq hpos.le, smul_smul]; congr 1; field_simp [hpos.ne']
  rw [hfun, heq] at hcomp; exact hcomp

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c

private lemma hasGradientAt_div_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) (hg0 : g x ≠ 0) :
    HasGradientAt (fun y ↦ f y / g y) ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv := (hasDerivAt_inv hg0).comp_hasGradientAt (g := g) hg
  have hmul := hf.hasFDerivAt.fun_mul hinv.hasFDerivAt
  have hfun : (fun y ↦ f y * (Inv.inv ∘ g) y) = fun y ↦ f y / g y :=
    funext fun y ↦ (div_eq_mul_inv _ _).symm
  rw [hfun] at hmul
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    inner_sub_left, smul_eq_mul, Function.comp_apply]
  field_simp [hg0]; ring

private lemma differentiableAt_div_field {E 𝕜' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] {f g : E → 𝕜'} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  have hfun : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  have hinv := ((hasDerivAt_inv hg0).hasFDerivAt.restrictScalars ℝ).comp x hg.hasFDerivAt
  exact hfun ▸ hf.mul hinv.differentiableAt

private lemma norm_sq_eq_sum_coords (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma isOpen_polarAxisCompl :
    IsOpen {y : EuclideanSpace ℝ (Fin 3) | y 0 ^ 2 + y 1 ^ 2 ≠ 0} :=
  isOpen_ne.preimage (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).pow 2).add
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).pow 2))

/-- Away from the polar axis (`x_0^2 + x_1^2 ≠ 0`), each spherical harmonic term
`geopotentialTerm cp C S n m` is differentiable at `x`. -/
theorem differentiableAt_geopotentialTerm (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (n m : ℕ) {x : EuclideanSpace ℝ (Fin 3)} (hxy : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    DifferentiableAt ℝ (geopotentialTerm cp C S n m) x := by
  have hxy_pos : 0 < x 0 ^ 2 + x 1 ^ 2 :=
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne' hxy
  have hx_ne : x ≠ 0 := fun h0 ↦ hxy (by simp [h0])
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
  have hc0 := (hasGradientAt_coord 0 x).differentiableAt
  have hc1 := (hasGradientAt_coord 1 x).differentiableAt
  have hc2 := (hasGradientAt_coord 2 x).differentiableAt
  have hnorm_diff := (hasGradientAt_norm_euclidean hx_ne).differentiableAt
  have hrad_diff := (differentiableAt_div_field (differentiableAt_const cp.mu) hnorm_diff
    hnorm_ne).mul ((differentiableAt_div_field (differentiableAt_const cp.earthRadius)
      hnorm_diff hnorm_ne).pow n)
  have hsin_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (geocentricLat y)) x :=
    (differentiableAt_div_field hc2 hnorm_diff hnorm_ne).congr_of_eventuallyEq
      ((isOpen_ne.eventually_mem hx_ne).mono fun y hy ↦ sin_geocentricLat hy)
  have h1sub : 1 - Real.sin (geocentricLat x) ^ 2 ≠ 0 := by
    rw [sin_geocentricLat hx_ne]
    have heq : 1 - (x 2 / ‖x‖) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / ‖x‖ ^ 2 := by
      field_simp [hnorm_ne]; linarith [norm_sq_eq_sum_coords x]
    rw [heq]; exact div_ne_zero hxy_pos.ne' (pow_ne_zero 2 hnorm_ne)
  have hleg_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.assocLegendre n (m : ℤ) (Real.sin (geocentricLat y))) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          Real.assocLegendre n (m : ℤ) (Real.sin (geocentricLat y))) =
        fun y ↦ (-1 : ℝ) ^ m * (1 - Real.sin (geocentricLat y) ^ 2) ^ ((m : ℝ) / 2) *
          ((Polynomial.derivative^[m]) (Polynomial.legendre n)).eval
            (Real.sin (geocentricLat y)) :=
      funext fun y ↦ Real.assocLegendre_natCast n m (Real.sin (geocentricLat y))
    rw [hfun]
    exact ((differentiableAt_const _).mul
      (((differentiableAt_const 1).sub (hsin_diff.pow 2)).rpow_const (Or.inl h1sub))).mul
      (((Polynomial.derivative^[m]) (Polynomial.legendre n)).differentiableAt.comp x hsin_diff)
  have hz_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 : ℂ) + (y 1 : ℂ) * Complex.I) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hc0).add
      ((Complex.ofRealCLM.differentiableAt.comp x hc1).mul (differentiableAt_const Complex.I))
  have hrxy_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (((hc0.pow 2).add (hc1.pow 2)).sqrt hxy)
  have hrxy_ne : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hxy_pos).ne'
  have hquot_pow := (differentiableAt_div_field hz_diff hrxy_diff hrxy_ne).pow m
  have hcos_diff := (Complex.reCLM.differentiableAt.comp x hquot_pow).congr_of_eventuallyEq
    ((isOpen_polarAxisCompl.eventually_mem hxy).mono fun y hy ↦ cos_mul_geocentricLon hy m)
  have hsin_lon_diff := (Complex.imCLM.differentiableAt.comp x hquot_pow).congr_of_eventuallyEq
    ((isOpen_polarAxisCompl.eventually_mem hxy).mono fun y hy ↦ sin_mul_geocentricLon hy m)
  have hfull : geopotentialTerm cp C S n m =
      fun y ↦ ((cp.mu / ‖y‖) * (cp.earthRadius / ‖y‖) ^ n) *
        Real.assocLegendre n (m : ℤ) (Real.sin (geocentricLat y)) *
        (C n m * Real.cos ((m : ℝ) * geocentricLon y) +
          S n m * Real.sin ((m : ℝ) * geocentricLon y)) :=
    funext fun y ↦ geopotentialTerm_def cp C S n m y
  rw [hfull]
  exact (hrad_diff.mul hleg_diff).mul
    (((differentiableAt_const _).mul hcos_diff).add ((differentiableAt_const _).mul hsin_lon_diff))

private lemma differentiableAt_geopotentialDegree (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (n : ℕ) {x : EuclideanSpace ℝ (Fin 3)} (hxy : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m y) x :=
  DifferentiableAt.fun_sum fun m _ ↦ differentiableAt_geopotentialTerm cp C S n m hxy

private lemma gradient_finset_sum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    gradient (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, gradient (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, gradient_fun_const']
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfn, TauCeti.gradient_add h1 h2, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Away from the polar axis (`x_0^2 + x_1^2 ≠ 0`), `geopotentialTruncated cp C S N` is
differentiable and its gradient equals `geopotentialTruncatedAccel cp C S N x`. -/
theorem geopotentialTruncatedAccel_eq_gradient (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (N : ℕ) {x : EuclideanSpace ℝ (Fin 3)} (hxy : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    HasGradientAt (geopotentialTruncated cp C S N) (geopotentialTruncatedAccel cp C S N x) x ∧
      geopotentialTruncatedAccel cp C S N x = gradient (geopotentialTruncated cp C S N) x := by
  have hdiff_deg : ∀ n ∈ Finset.range (N + 1),
      DifferentiableAt ℝ (fun y ↦ ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m y) x :=
    fun n _ ↦ differentiableAt_geopotentialDegree cp C S n hxy
  have hfn : geopotentialTruncated cp C S N =
      fun y ↦ ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (n + 1),
        geopotentialTerm cp C S n m y := funext fun y ↦ geopotentialTruncated_def cp C S N y
  have hdiff_all : DifferentiableAt ℝ (geopotentialTruncated cp C S N) x :=
    hfn ▸ DifferentiableAt.fun_sum hdiff_deg
  have hgrad_eq : geopotentialTruncatedAccel cp C S N x =
      gradient (geopotentialTruncated cp C S N) x := by
    rw [hfn, gradient_finset_sum _ hdiff_deg, geopotentialTruncatedAccel_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [gradient_finset_sum _ fun m _ ↦ differentiableAt_geopotentialTerm cp C S n m hxy]
  exact ⟨hgrad_eq ▸ hdiff_all.hasGradientAt, hgrad_eq⟩

private lemma tsum_gradient_geopotentialTerm_eq_sum (cp : CelestialParams) (C S : ℕ → ℕ → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∑' m : ℕ, gradient (geopotentialTerm cp C S n m) x) =
      ∑ m ∈ Finset.range (n + 1), gradient (geopotentialTerm cp C S n m) x := by
  refine tsum_eq_sum fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  have hzero : geopotentialTerm cp C S n m = fun _ ↦ 0 :=
    funext fun y ↦ geopotentialTerm_eq_zero_of_lt cp C S (Nat.lt_of_succ_le hm) y
  rw [hzero, gradient_fun_const']

/-- **Term-by-term geopotential acceleration equals `\nabla U(x)`**: on an open ball `B(x, δ)`
(`δ > 0`) disjoint from the polar axis (`y_0^2 + y_1^2 ≠ 0`), if the degree-wise Fréchet
derivatives satisfy a summable uniform bound `u` and the potential series converges at some
`x₀ ∈ B(x, δ)`, then `geopotential cp C S` is differentiable at `x` with gradient
`geopotentialAccel cp C S x`. -/
theorem geopotential_acceleration_eq_gradient {cp : CelestialParams} {C S : ℕ → ℕ → ℝ}
    {x x₀ : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ y ∈ Metric.ball x δ, y 0 ^ 2 + y 1 ^ 2 ≠ 0) (hx₀ : x₀ ∈ Metric.ball x δ)
    {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ n : ℕ, ∀ y ∈ Metric.ball x δ,
      ‖fderiv ℝ (fun z ↦ ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m z) y‖ ≤ u n)
    (hs₀ : Summable (fun n ↦ ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m x₀)) :
    HasGradientAt (geopotential cp C S) (geopotentialAccel cp C S x) x ∧
      geopotentialAccel cp C S x = gradient (geopotential cp C S) x := by
  let degPot : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun n y ↦ ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m y
  let degFDeriv : ℕ → EuclideanSpace ℝ (Fin 3) → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun n y ↦ fderiv ℝ (degPot n) y
  have hf_at : ∀ n : ℕ, ∀ y ∈ Metric.ball x δ, HasFDerivAt (degPot n) (degFDeriv n y) y :=
    fun n y hy ↦ (differentiableAt_geopotentialDegree cp C S n (hball y hy)).hasFDerivAt
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball x δ).isPreconnected hf_at hbound hx₀ hs₀ (Metric.mem_ball_self hδ)
  have heq_pot : geopotential cp C S = fun y ↦ ∑' n : ℕ, degPot n y :=
    funext fun y ↦ geopotential_eq_tsum_range cp C S y
  have hgrad_sum :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (∑' n : ℕ, degFDeriv n x) =
        geopotentialAccel cp C S x := by
    have hs_fderiv : Summable (fun n ↦ degFDeriv n x) :=
      .of_norm_bounded hu fun n ↦ hbound n x (Metric.mem_ball_self hδ)
    have hmap :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.map_tsum
        hs_fderiv
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (∑' n : ℕ, degFDeriv n x) =
      ∑' n : ℕ, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (degFDeriv n x) at hmap
    rw [hmap, geopotentialAccel_def]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_gradient_geopotentialTerm_eq_sum]
    change gradient (degPot n) x = _
    rw [gradient_finset_sum _ fun m _ ↦
      differentiableAt_geopotentialTerm cp C S n m (hball x (Metric.mem_ball_self hδ))]
  have hgrad : HasGradientAt (geopotential cp C S) (geopotentialAccel cp C S x) x := by
    rw [heq_pot, ← hgrad_sum, hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
    exact htsum
  exact ⟨hgrad, hgrad.gradient.symm⟩

/-- Degree-2 zonal `J₂` geopotential kernel `(x_0^2 + x_1^2 - 2 x_2^2) / \|x\|^5`. -/
noncomputable def j2PotentialKernel (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2) / ‖x‖ ^ 5

theorem j2PotentialKernel_def (x : EuclideanSpace ℝ (Fin 3)) :
    j2PotentialKernel x = (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2) / ‖x‖ ^ 5 := rfl

/-- Linking the degree-2 spherical harmonic `C_{20} = -J₂` perturbation term (`n = 2, m = 0`) to
`j2PotentialKernel`. -/
theorem geopotentialTerm_two_zero_eq_j2 (cp : CelestialParams) (C S : ℕ → ℕ → ℝ) (J₂ : ℝ)
    (hC20 : C 2 0 = -J₂) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    geopotentialTerm cp C S 2 0 x =
      (cp.mu * cp.earthRadius ^ 2 * J₂ / 2) * j2PotentialKernel x := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [geopotentialTerm_def, sin_geocentricLat hx, hC20, j2PotentialKernel_def]
  simp only [Nat.cast_zero, Real.assocLegendre_two_zero, zero_mul, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, add_zero]
  have hxyz : x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2 = ‖x‖ ^ 2 - 3 * x 2 ^ 2 := by
    linarith [norm_sq_eq_sum_coords x]
  rw [hxyz]; field_simp [hnorm_ne]; ring

/-- Explicit closed-form gradient of `j2PotentialKernel` at every non-origin point `x ≠ 0`. -/
theorem hasGradientAt_j2PotentialKernel {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasGradientAt j2PotentialKernel
      (WithLp.toLp 2
        ![3 * x 0 * (5 * x 2 ^ 2 - ‖x‖ ^ 2) / ‖x‖ ^ 7,
          3 * x 1 * (5 * x 2 ^ 2 - ‖x‖ ^ 2) / ‖x‖ ^ 7,
          3 * x 2 * (5 * x 2 ^ 2 - 3 * ‖x‖ ^ 2) / ‖x‖ ^ 7]) x := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hp : ∀ i : Fin 3, HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i ^ 2)
      (((2 : ℝ) * x i ^ (2 - 1)) • PiLp.single 2 i (1 : ℝ)) x := fun i ↦
    (hasDerivAt_pow 2 (x i)).comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
      (hasGradientAt_coord i x)
  have hnum :=
    hasGradientAt_sub (hasGradientAt_add (hp 0) (hp 1)) (hasGradientAt_const_mul 2 (hp 2))
  have hden := (hasDerivAt_pow 5 ‖x‖).comp_hasGradientAt
    (g := fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (hasGradientAt_norm_euclidean hx)
  have hdiv := hasGradientAt_div_real hnum hden (pow_ne_zero 5 hnorm_ne)
  have heq : x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2 = ‖x‖ ^ 2 - 3 * x 2 ^ 2 := by
    linarith [norm_sq_eq_sum_coords x]
  have hgrad :
      ((((fun z : ℝ ↦ z ^ 5) ∘ norm) x) ^ 2)⁻¹ • ((((fun z : ℝ ↦ z ^ 5) ∘ norm) x) •
          ((((2 : ℝ) * x 0 ^ (2 - 1)) • PiLp.single 2 0 (1 : ℝ) +
          ((2 : ℝ) * x 1 ^ (2 - 1)) • PiLp.single 2 1 (1 : ℝ)) -
          (2 : ℝ) • (((2 : ℝ) * x 2 ^ (2 - 1)) • PiLp.single 2 2 (1 : ℝ))) -
          (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2) • (((5 : ℝ) * ‖x‖ ^ (5 - 1)) • (‖x‖⁻¹ • x))) =
        WithLp.toLp 2
          ![3 * x 0 * (5 * x 2 ^ 2 - ‖x‖ ^ 2) / ‖x‖ ^ 7,
            3 * x 1 * (5 * x 2 ^ 2 - ‖x‖ ^ 2) / ‖x‖ ^ 7,
            3 * x 2 * (5 * x 2 ^ 2 - 3 * ‖x‖ ^ 2) / ‖x‖ ^ 7] := by
    ext i
    match i with
    | 0 | 1 | 2 =>
      simp only [Function.comp_apply, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
        PiLp.ofLp_single, Pi.single_apply, Fin.isValue, Nat.add_one_sub_one, pow_one]
      norm_num
      rw [heq]; field_simp [hnorm_ne]; ring
  exact hgrad ▸ hdiv

/-- Concrete non-equatorial, non-polar Earth `J₂` gradient witness on `earthCelestialParams`. -/
theorem earthJ2_gradient_witness :
    let R_E := earthCelestialParams.earthRadius
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![R_E + 500000, 0, R_E / 2]
    x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∧
      gradient j2PotentialKernel x =
        WithLp.toLp 2
          ![3 * x 0 * (5 * x 2 ^ 2 - ‖x‖ ^ 2) / ‖x‖ ^ 7, 0,
            3 * x 2 * (5 * x 2 ^ 2 - 3 * ‖x‖ ^ 2) / ‖x‖ ^ 7] := by
  intro R_E x
  have hxy : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    simp only [x, R_E, earthCelestialParams_earthRadius, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hx : x ≠ 0 := fun h0 ↦ hxy (by simp [h0])
  refine ⟨hxy, ?_⟩
  rw [(hasGradientAt_j2PotentialKernel hx).gradient]
  ext i; fin_cases i <;> simp [x]

/-! ### 4. Atmospheric drag acceleration -/

/-- Atmospheric drag acceleration
`-\frac{1}{2} C_D \frac{A}{m} \rho (v - v_{\mathrm{atm}}) \|v - v_{\mathrm{atm}}\|`. -/
noncomputable def dragAccel (sc : SpacecraftParams) (ρ : ℝ) (v vAtm : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(1 / 2 * sc.dragCoeff * (sc.refArea / sc.mass) * ρ *
    Real.sqrt ((v - vAtm) ⬝ᵥ (v - vAtm))) • (v - vAtm)

theorem dragAccel_def (sc : SpacecraftParams) (ρ : ℝ) (v vAtm : Fin 3 → ℝ) :
    dragAccel sc ρ v vAtm =
      -(1 / 2 * sc.dragCoeff * (sc.refArea / sc.mass) * ρ *
        Real.sqrt ((v - vAtm) ⬝ᵥ (v - vAtm))) • (v - vAtm) := rfl

@[simp, grind =]
theorem dragAccel_apply (sc : SpacecraftParams) (ρ : ℝ) (v vAtm : Fin 3 → ℝ) (i : Fin 3) :
    dragAccel sc ρ v vAtm i =
      -(1 / 2 * sc.dragCoeff * (sc.refArea / sc.mass) * ρ *
        Real.sqrt ((v - vAtm) ⬝ᵥ (v - vAtm))) * (v i - vAtm i) := by
  rw [dragAccel_def, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

/-- Atmospheric drag vanishes when `v = v_{\mathrm{atm}}`. -/
theorem dragAccel_eq_zero_of_eq (sc : SpacecraftParams) (ρ : ℝ) {v vAtm : Fin 3 → ℝ}
    (h : v = vAtm) : dragAccel sc ρ v vAtm = 0 := by rw [dragAccel_def, h, sub_self, smul_zero]

@[simp]
theorem dragAccel_self (sc : SpacecraftParams) (ρ : ℝ) (v : Fin 3 → ℝ) : dragAccel sc ρ v v = 0 :=
  dragAccel_eq_zero_of_eq sc ρ rfl

/-- Atmospheric drag is dissipative: `(v - v_{\mathrm{atm}}) \cdot \ddot{r}_{\mathrm{drag}} \le 0`
for physical spacecraft parameters and `0 ≤ ρ`. -/
theorem dotProduct_dragAccel_nonpos {sc : SpacecraftParams} (hsc : sc.IsPhysical)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (v vAtm : Fin 3 → ℝ) : (v - vAtm) ⬝ᵥ dragAccel sc ρ v vAtm ≤ 0 := by
  rw [SpacecraftParams.isPhysical_iff] at hsc; obtain ⟨hm, hA, hCd, _⟩ := hsc
  have hv : 0 ≤ (v - vAtm) ⬝ᵥ (v - vAtm) := dotProduct_self_nonneg' _
  rw [dragAccel_def, dotProduct_smul, smul_eq_mul, neg_mul, neg_nonpos]; positivity

/-- Euclidean magnitude of atmospheric drag acceleration:
`\|\ddot{r}_{\mathrm{drag}}\| = \frac{1}{2} C_D \frac{A}{m} \rho \|v - v_{\mathrm{atm}}\|^2`. -/
theorem dragAccel_norm {sc : SpacecraftParams} (hsc : sc.IsPhysical) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (v vAtm : Fin 3 → ℝ) :
    Real.sqrt (dragAccel sc ρ v vAtm ⬝ᵥ dragAccel sc ρ v vAtm) =
      1 / 2 * sc.dragCoeff * (sc.refArea / sc.mass) * ρ * ((v - vAtm) ⬝ᵥ (v - vAtm)) := by
  rw [SpacecraftParams.isPhysical_iff] at hsc; obtain ⟨hm, hA, hCd, _⟩ := hsc
  set vRel := v - vAtm; set k := 1 / 2 * sc.dragCoeff * (sc.refArea / sc.mass) * ρ
  have hk : 0 ≤ k := by positivity
  have hv : 0 ≤ vRel ⬝ᵥ vRel := dotProduct_self_nonneg' vRel
  rw [dragAccel_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsq : (-(k * Real.sqrt (vRel ⬝ᵥ vRel))) *
      ((-(k * Real.sqrt (vRel ⬝ᵥ vRel))) * (vRel ⬝ᵥ vRel)) = (k * (vRel ⬝ᵥ vRel)) ^ 2 := by
    calc (-(k * Real.sqrt (vRel ⬝ᵥ vRel))) *
          ((-(k * Real.sqrt (vRel ⬝ᵥ vRel))) * (vRel ⬝ᵥ vRel))
        = k ^ 2 * Real.sqrt (vRel ⬝ᵥ vRel) ^ 2 * (vRel ⬝ᵥ vRel) := by ring
      _ = k ^ 2 * (vRel ⬝ᵥ vRel) * (vRel ⬝ᵥ vRel) := by rw [Real.sq_sqrt hv]
      _ = (k * (vRel ⬝ᵥ vRel)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (mul_nonneg hk hv)]

/-- `EuclideanSpace` norm form of `dragAccel_norm`. -/
theorem norm_toLp_dragAccel {sc : SpacecraftParams} (hsc : sc.IsPhysical) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (v vAtm : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (dragAccel sc ρ v vAtm)‖ =
      1 / 2 * sc.dragCoeff * (sc.refArea / sc.mass) * ρ * ‖WithLp.toLp 2 (v - vAtm)‖ ^ 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← EuclideanSpace.dotProduct_ofLp_self,
    ← EuclideanSpace.dotProduct_ofLp_self]
  exact dragAccel_norm hsc hρ v vAtm

/-- Concrete atmospheric drag dissipation witness on `section4Spacecraft`. -/
theorem section4Spacecraft_drag_witness :
    let v : Fin 3 → ℝ := ![7600, 0, 0]; let vAtm : Fin 3 → ℝ := 0; let ρ : ℝ := 1 / 1000000000000
    (v - vAtm) ⬝ᵥ dragAccel section4Spacecraft ρ v vAtm < 0 := by
  intro v vAtm ρ
  simp only [dragAccel_def, section4Spacecraft_dragCoeff, section4Spacecraft_refArea,
    section4Spacecraft_mass, v, vAtm, ρ, sub_zero, dotProduct_smul, smul_eq_mul, neg_mul,
    neg_lt_zero]
  have hdot : (![7600, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![7600, 0, 0] = 57760000 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  rw [hdot]; have hpi : 0 < Real.pi := Real.pi_pos; positivity

/-! ### 5. Solar radiation pressure acceleration -/

/-- Solar radiation pressure acceleration
`-\eta P_\odot \frac{1\,\mathrm{AU}^2}{r_\odot^2} \frac{A}{m} \cos\theta
[(1 - \epsilon) e_\odot + 2 \epsilon \cos\theta \, n]`, where `\cos\theta = n \cdot e_\odot`. -/
noncomputable def srpAccel (cp : CelestialParams) (sc : SpacecraftParams) (η rSun : ℝ)
    (eSun n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(η * cp.solarPressureOneAU * (cp.au ^ 2 / rSun ^ 2) * (sc.refArea / sc.mass) *
    (n ⬝ᵥ eSun)) • ((1 - sc.reflectivity) • eSun + (2 * sc.reflectivity * (n ⬝ᵥ eSun)) • n)

theorem srpAccel_def (cp : CelestialParams) (sc : SpacecraftParams) (η rSun : ℝ)
    (eSun n : Fin 3 → ℝ) :
    srpAccel cp sc η rSun eSun n =
      -(η * cp.solarPressureOneAU * (cp.au ^ 2 / rSun ^ 2) * (sc.refArea / sc.mass) *
        (n ⬝ᵥ eSun)) • ((1 - sc.reflectivity) • eSun + (2 * sc.reflectivity * (n ⬝ᵥ eSun)) • n) :=
  rfl

@[simp, grind =]
theorem srpAccel_apply (cp : CelestialParams) (sc : SpacecraftParams) (η rSun : ℝ)
    (eSun n : Fin 3 → ℝ) (i : Fin 3) :
    srpAccel cp sc η rSun eSun n i =
      -(η * cp.solarPressureOneAU * (cp.au ^ 2 / rSun ^ 2) * (sc.refArea / sc.mass) *
        (n ⬝ᵥ eSun)) *
        ((1 - sc.reflectivity) * eSun i + 2 * sc.reflectivity * (n ⬝ᵥ eSun) * n i) := by
  rw [srpAccel_def, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Solar radiation pressure scales linearly in the shadow factor `η`. -/
theorem srpAccel_smul_eta (cp : CelestialParams) (sc : SpacecraftParams) (η rSun : ℝ)
    (eSun n : Fin 3 → ℝ) : srpAccel cp sc η rSun eSun n = η • srpAccel cp sc 1 rSun eSun n := by
  rw [srpAccel_def, srpAccel_def, smul_smul]; congr 1; ring

/-- In umbra (`η = 0`), solar radiation pressure vanishes identically. -/
theorem srpAccel_umbra (cp : CelestialParams) (sc : SpacecraftParams) {η : ℝ} (hη : η = 0)
    (rSun : ℝ) (eSun n : Fin 3 → ℝ) : srpAccel cp sc η rSun eSun n = 0 := by
  rw [srpAccel_smul_eta, hη, zero_smul]

@[simp]
theorem srpAccel_zero_eta (cp : CelestialParams) (sc : SpacecraftParams) (rSun : ℝ)
    (eSun n : Fin 3 → ℝ) : srpAccel cp sc 0 rSun eSun n = 0 :=
  srpAccel_umbra cp sc rfl rSun eSun n

/-- Purely absorptive surface (`\epsilon = 0`) experiences SRP purely along `-e_\odot`. -/
theorem srpAccel_absorptive (cp : CelestialParams) (sc : SpacecraftParams)
    (hε : sc.reflectivity = 0) (η rSun : ℝ) (eSun n : Fin 3 → ℝ) :
    srpAccel cp sc η rSun eSun n =
      -(η * cp.solarPressureOneAU * (cp.au ^ 2 / rSun ^ 2) * (sc.refArea / sc.mass) *
        (n ⬝ᵥ eSun)) • eSun := by
  rw [srpAccel_def, hε]; simp only [sub_zero, one_smul, mul_zero, zero_mul, zero_smul, add_zero]

/-- Purely specular surface (`\epsilon = 1`) experiences SRP purely along `-n`. -/
theorem srpAccel_specular (cp : CelestialParams) (sc : SpacecraftParams)
    (hε : sc.reflectivity = 1) (η rSun : ℝ) (eSun n : Fin 3 → ℝ) :
    srpAccel cp sc η rSun eSun n =
      -(2 * η * cp.solarPressureOneAU * (cp.au ^ 2 / rSun ^ 2) * (sc.refArea / sc.mass) *
        (n ⬝ᵥ eSun) ^ 2) • n := by
  rw [srpAccel_def, hε]; simp only [sub_self, zero_smul, zero_add, mul_one, smul_smul]
  congr 1; ring

private lemma dotProduct_eSun_srpAccel_eq (cp : CelestialParams) (sc : SpacecraftParams)
    (η rSun : ℝ) (eSun n : Fin 3 → ℝ) :
    eSun ⬝ᵥ srpAccel cp sc η rSun eSun n =
      -(η * cp.solarPressureOneAU * (cp.au ^ 2 / rSun ^ 2) * (sc.refArea / sc.mass) *
        (n ⬝ᵥ eSun) *
        ((1 - sc.reflectivity) * (eSun ⬝ᵥ eSun) + 2 * sc.reflectivity * (n ⬝ᵥ eSun) ^ 2)) := by
  rw [srpAccel_def, dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm eSun n]; ring

/-- Solar radiation pressure pushes away from the Sun
(`e_\odot \cdot \ddot{r}_{\mathrm{srp}} \le 0`) on an illuminated facet (`n \cdot e_\odot \ge 0`).
-/
theorem dotProduct_eSun_srpAccel_nonpos {cp : CelestialParams} (hcp : cp.IsPhysical)
    {sc : SpacecraftParams} (hsc : sc.IsPhysical) {η rSun : ℝ} (hη : 0 ≤ η) (hr : 0 < rSun)
    {eSun n : Fin 3 → ℝ} (hcos : 0 ≤ n ⬝ᵥ eSun) (he : eSun ⬝ᵥ eSun = 1) :
    eSun ⬝ᵥ srpAccel cp sc η rSun eSun n ≤ 0 := by
  rw [CelestialParams.isPhysical_iff] at hcp; rw [SpacecraftParams.isPhysical_iff] at hsc
  obtain ⟨_, _, _, hP, _, _⟩ := hcp; obtain ⟨hm, hA, _, hε0, hε1, _⟩ := hsc
  rw [dotProduct_eSun_srpAccel_eq, he, mul_one, neg_nonpos]
  exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (n ⬝ᵥ eSun)])

/-- Penumbra vs full sunlight: when `η ∈ (0, 1)` and the facet is positively illuminated with
`sc.refArea > 0`, penumbra SRP magnitude and anti-sunward thrust are strictly positive and
strictly less than in full sunlight (`η = 1`). -/
theorem srpAccel_penumbra_lt {cp : CelestialParams} (hcp : cp.IsPhysical)
    {sc : SpacecraftParams} (hsc : sc.IsPhysical) (hA_pos : 0 < sc.refArea)
    {η rSun : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hr : 0 < rSun)
    {eSun n : Fin 3 → ℝ} (hcos : 0 < n ⬝ᵥ eSun) (he : eSun ⬝ᵥ eSun = 1) :
    0 < -(eSun ⬝ᵥ srpAccel cp sc η rSun eSun n) ∧
      -(eSun ⬝ᵥ srpAccel cp sc η rSun eSun n) < -(eSun ⬝ᵥ srpAccel cp sc 1 rSun eSun n) ∧
      ‖WithLp.toLp 2 (srpAccel cp sc η rSun eSun n)‖ <
        ‖WithLp.toLp 2 (srpAccel cp sc 1 rSun eSun n)‖ := by
  rw [CelestialParams.isPhysical_iff] at hcp; rw [SpacecraftParams.isPhysical_iff] at hsc
  obtain ⟨_, _, _, hP, _, _⟩ := hcp; obtain ⟨hm, _, _, hε0, hε1, _⟩ := hsc
  have h1_pos : 0 < -(eSun ⬝ᵥ srpAccel cp sc 1 rSun eSun n) := by
    rw [dotProduct_eSun_srpAccel_eq, he, mul_one, neg_neg, one_mul]
    have ha : 0 < cp.solarPressureOneAU * (cp.au ^ 2 / rSun ^ 2) * (sc.refArea / sc.mass) *
        (n ⬝ᵥ eSun) := by positivity
    have hb : 0 < (1 - sc.reflectivity) + 2 * sc.reflectivity * (n ⬝ᵥ eSun) ^ 2 := by
      rcases eq_or_lt_of_le hε0 with h0 | hpos
      · rw [← h0]; nlinarith
      · nlinarith [mul_pos hpos (sq_pos_of_pos hcos)]
    exact mul_pos ha hb
  have hsrp_ne : WithLp.toLp 2 (srpAccel cp sc 1 rSun eSun n) ≠ 0 := fun h0 ↦ by
    have hdot0 : srpAccel cp sc 1 rSun eSun n = 0 := congrArg WithLp.ofLp h0
    rw [hdot0, dotProduct_zero, neg_zero] at h1_pos; exact lt_irrefl 0 h1_pos
  have heta : -(eSun ⬝ᵥ srpAccel cp sc η rSun eSun n) =
      η * (-(eSun ⬝ᵥ srpAccel cp sc 1 rSun eSun n)) := by
    rw [srpAccel_smul_eta, dotProduct_smul, smul_eq_mul]; ring
  have hnorm_eq : WithLp.toLp 2 (srpAccel cp sc η rSun eSun n) =
      η • WithLp.toLp 2 (srpAccel cp sc 1 rSun eSun n) := by ext i; rw [srpAccel_smul_eta]; rfl
  refine ⟨heta ▸ mul_pos hη0 h1_pos, heta ▸ by nlinarith, ?_⟩
  rw [hnorm_eq, norm_smul, Real.norm_of_nonneg hη0.le]; nlinarith [norm_pos_iff.mpr hsrp_ne]

/-- Concrete SRP benchmark witness on `earthCelestialParams` and `section4Spacecraft`. -/
theorem section4Spacecraft_srp_witness :
    let eSun : Fin 3 → ℝ := ![1, 0, 0]; let n : Fin 3 → ℝ := ![1, 0, 0]
    eSun ⬝ᵥ srpAccel earthCelestialParams section4Spacecraft 1 earthCelestialParams.au eSun n < 0 ∧
      srpAccel earthCelestialParams section4Spacecraft 0 earthCelestialParams.au eSun n = 0 := by
  intro eSun n
  have he : eSun ⬝ᵥ eSun = 1 := by norm_num [eSun, dotProduct, Fin.sum_univ_three]
  have hcos : 0 < n ⬝ᵥ eSun := by norm_num [eSun, n, dotProduct, Fin.sum_univ_three]
  have hau : 0 < earthCelestialParams.au := by simp [earthCelestialParams_au]
  have hA : 0 < section4Spacecraft.refArea := by simp [section4Spacecraft_refArea, Real.pi_pos]
  have hpen := srpAccel_penumbra_lt earthCelestialParams_isPhysical section4Spacecraft_isPhysical
    hA (η := 1 / 2) (by norm_num) (by norm_num) hau hcos he
  exact ⟨by linarith [lt_trans hpen.1 hpen.2.1], srpAccel_zero_eta _ _ _ _ _⟩

/-! ### 6. Third-body acceleration and tidal expansion (`Sections/2_dynamics.tex` Erratum) -/

/-- Exact differential Newtonian third-body gravitational acceleration on a geocentric spacecraft at
`r` due to a perturbing body of gravitational parameter `μ_k` at `s`. -/
noncomputable def thirdBodyAccel (μ_k : ℝ) (r s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -μ_k • ((Real.sqrt ((r - s) ⬝ᵥ (r - s)) ^ 3)⁻¹ • (r - s) +
    (Real.sqrt (s ⬝ᵥ s) ^ 3)⁻¹ • s)

theorem thirdBodyAccel_def (μ_k : ℝ) (r s : Fin 3 → ℝ) :
    thirdBodyAccel μ_k r s =
      -μ_k • ((Real.sqrt ((r - s) ⬝ᵥ (r - s)) ^ 3)⁻¹ • (r - s) +
        (Real.sqrt (s ⬝ᵥ s) ^ 3)⁻¹ • s) := rfl

@[simp, grind =]
theorem thirdBodyAccel_apply (μ_k : ℝ) (r s : Fin 3 → ℝ) (i : Fin 3) :
    thirdBodyAccel μ_k r s i =
      -μ_k * ((Real.sqrt ((r - s) ⬝ᵥ (r - s)) ^ 3)⁻¹ * (r i - s i) +
        (Real.sqrt (s ⬝ᵥ s) ^ 3)⁻¹ * s i) := by
  rw [thirdBodyAccel_def, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, Pi.sub_apply]

/-- First-order tidal quadrupole expansion of third-body gravitational acceleration:
`-\frac{\mu_k}{\|s\|^3} (r - 3 (r \cdot \hat{s}) \hat{s})` with `\hat{s} = s / \|s\|`. -/
noncomputable def thirdBodyTidalAccel (μ_k : ℝ) (r s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(μ_k / Real.sqrt (s ⬝ᵥ s) ^ 3) •
    (r - (3 * (r ⬝ᵥ ((Real.sqrt (s ⬝ᵥ s))⁻¹ • s))) • ((Real.sqrt (s ⬝ᵥ s))⁻¹ • s))

theorem thirdBodyTidalAccel_def (μ_k : ℝ) (r s : Fin 3 → ℝ) :
    thirdBodyTidalAccel μ_k r s =
      -(μ_k / Real.sqrt (s ⬝ᵥ s) ^ 3) •
        (r - (3 * (r ⬝ᵥ ((Real.sqrt (s ⬝ᵥ s))⁻¹ • s))) • ((Real.sqrt (s ⬝ᵥ s))⁻¹ • s)) := rfl

@[simp, grind =]
theorem thirdBodyTidalAccel_apply (μ_k : ℝ) (r s : Fin 3 → ℝ) (i : Fin 3) :
    thirdBodyTidalAccel μ_k r s i =
      -(μ_k / Real.sqrt (s ⬝ᵥ s) ^ 3) *
        (r i - 3 * (r ⬝ᵥ ((Real.sqrt (s ⬝ᵥ s))⁻¹ • s)) * ((Real.sqrt (s ⬝ᵥ s))⁻¹ * s i)) := by
  rw [thirdBodyTidalAccel_def, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Source paper's printed third-body formula `-\frac{\mu}{s^3} r`, omitting the directional
quadrupole term. -/
noncomputable def printedThirdBodyAccel (μ sNorm : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(μ / sNorm ^ 3) • r

theorem printedThirdBodyAccel_def (μ sNorm : ℝ) (r : Fin 3 → ℝ) :
    printedThirdBodyAccel μ sNorm r = -(μ / sNorm ^ 3) • r := rfl

@[simp, grind =]
theorem printedThirdBodyAccel_apply (μ sNorm : ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    printedThirdBodyAccel μ sNorm r i = -(μ / sNorm ^ 3) * r i := by
  rw [printedThirdBodyAccel_def, Pi.smul_apply, smul_eq_mul]

/-- Radial tidal stretching: along `r = c • s` (`s ≠ 0`),
`thirdBodyTidalAccel μ_k (c • s) s = +\frac{2 \mu_k}{\|s\|^3} (c • s)`. -/
theorem thirdBodyTidalAccel_radial (μ_k c : ℝ) {s : Fin 3 → ℝ} (hs : s ≠ 0) :
    thirdBodyTidalAccel μ_k (c • s) s = (2 * μ_k / Real.sqrt (s ⬝ᵥ s) ^ 3) • (c • s) := by
  have hdot_pos : 0 < s ⬝ᵥ s := dotProduct_self_pos_of_ne_zero hs
  have hsn_ne : Real.sqrt (s ⬝ᵥ s) ≠ 0 := (Real.sqrt_pos.mpr hdot_pos).ne'
  have hdot : (c • s) ⬝ᵥ ((Real.sqrt (s ⬝ᵥ s))⁻¹ • s) = c * Real.sqrt (s ⬝ᵥ s) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc c * ((Real.sqrt (s ⬝ᵥ s))⁻¹ * (s ⬝ᵥ s))
        = c * ((Real.sqrt (s ⬝ᵥ s))⁻¹ * (Real.sqrt (s ⬝ᵥ s) ^ 2)) := by
            rw [Real.sq_sqrt hdot_pos.le]
      _ = c * Real.sqrt (s ⬝ᵥ s) := by field_simp [hsn_ne]
  rw [thirdBodyTidalAccel_def, hdot, smul_smul]
  have hcoef : (3 * (c * Real.sqrt (s ⬝ᵥ s))) * (Real.sqrt (s ⬝ᵥ s))⁻¹ = 3 * c := by
    field_simp [hsn_ne]
  rw [hcoef]; ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Transverse tidal compression: when `r \perp s`, `thirdBodyTidalAccel` reduces to
`-\frac{\mu_k}{\|s\|^3} r`. -/
theorem thirdBodyTidalAccel_orthogonal (μ_k : ℝ) {r s : Fin 3 → ℝ} (hors : r ⬝ᵥ s = 0) :
    thirdBodyTidalAccel μ_k r s = -(μ_k / Real.sqrt (s ⬝ᵥ s) ^ 3) • r := by
  rw [thirdBodyTidalAccel_def, dotProduct_smul, hors, smul_zero, mul_zero, zero_smul, sub_zero]

/-- Exact radial witness evaluation: `thirdBodyAccel 1 ![1, 0, 0] ![2, 0, 0] = ![3 / 4, 0, 0]`. -/
theorem thirdBodyAccel_witness_eval :
    thirdBodyAccel 1 ![1, 0, 0] ![2, 0, 0] = ![3 / 4, 0, 0] := by
  have hs : (![2, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![2, 0, 0] = 4 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext i
  match i with
  | 0 => simp [thirdBodyAccel_apply, hs, h4]; norm_num
  | 1 | 2 => simp [thirdBodyAccel_apply, hs, h4]

/-- Printed formula evaluation at `\mu = 1`, `s = (2, 0, 0)`, `r = (1, 0, 0)` yields
`(-1/8, 0, 0)`. -/
theorem printedThirdBodyAccel_witness_eval :
    printedThirdBodyAccel 1 (Real.sqrt (![2, 0, 0] ⬝ᵥ ![2, 0, 0])) ![1, 0, 0] =
      ![-(1 / 8), 0, 0] := by
  have hs : (![2, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![2, 0, 0] = 4 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext i
  match i with
  | 0 => simp [printedThirdBodyAccel_apply, hs, h4]; norm_num
  | 1 | 2 => simp [printedThirdBodyAccel_apply, hs, h4]

/-- Source erratum witness (exact third-body force): `printedThirdBodyAccel` (`(-1/8, 0, 0)`)
disagrees in sign and magnitude with `thirdBodyAccel` (`(3/4, 0, 0)`). -/
theorem printedThirdBodyAccel_ne_thirdBodyAccel_witness :
    printedThirdBodyAccel 1 (Real.sqrt (![2, 0, 0] ⬝ᵥ ![2, 0, 0])) ![1, 0, 0] ≠
      thirdBodyAccel 1 ![1, 0, 0] ![2, 0, 0] := by
  rw [printedThirdBodyAccel_witness_eval, thirdBodyAccel_witness_eval]
  intro h; have h0 := congrFun h 0; norm_num at h0

/-- Source erratum witness (first-order tidal expansion): for `\mu_k > 0`, `s ≠ 0`, and
`r = c • s` (`c ≠ 0`), `printedThirdBodyAccel` disagrees with `thirdBodyTidalAccel`. -/
theorem printedThirdBodyAccel_ne_thirdBodyTidalAccel_radial {μ_k c : ℝ} (hμ : 0 < μ_k)
    (hc : c ≠ 0) {s : Fin 3 → ℝ} (hs : s ≠ 0) :
    printedThirdBodyAccel μ_k (Real.sqrt (s ⬝ᵥ s)) (c • s) ≠
      thirdBodyTidalAccel μ_k (c • s) s := by
  rw [printedThirdBodyAccel_def, thirdBodyTidalAccel_radial μ_k c hs]
  intro h
  have hsub :
      (-(μ_k / Real.sqrt (s ⬝ᵥ s) ^ 3) - 2 * μ_k / Real.sqrt (s ⬝ᵥ s) ^ 3) • (c • s) = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp hsub with hcoef | hvec
  · have hsn_pos : 0 < Real.sqrt (s ⬝ᵥ s) := Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hs)
    have hneg : -(3 * (μ_k / Real.sqrt (s ⬝ᵥ s) ^ 3)) = 0 := by linear_combination hcoef
    have hpos : 0 < 3 * (μ_k / Real.sqrt (s ⬝ᵥ s) ^ 3) := by positivity
    linarith
  · exact hs ((smul_eq_zero.mp hvec).resolve_left hc)

/-! ### 7. Earth tides and post-Newtonian relativistic correction -/

/-- Truncated degree-`N` Earth-tide-shifted spherical harmonic geopotential. -/
noncomputable def tidalShiftedGeopotentialTruncated (cp : CelestialParams)
    (C S dC dS : ℕ → ℕ → ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  geopotentialTruncated cp (fun n m ↦ C n m + dC n m) (fun n m ↦ S n m + dS n m) N x

theorem tidalShiftedGeopotentialTruncated_def (cp : CelestialParams) (C S dC dS : ℕ → ℕ → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    tidalShiftedGeopotentialTruncated cp C S dC dS N x =
      geopotentialTruncated cp (fun n m ↦ C n m + dC n m) (fun n m ↦ S n m + dS n m) N x := rfl

/-- Full Earth-tide-shifted spherical harmonic geopotential. -/
noncomputable def tidalShiftedGeopotential (cp : CelestialParams) (C S dC dS : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  geopotential cp (fun n m ↦ C n m + dC n m) (fun n m ↦ S n m + dS n m) x

theorem tidalShiftedGeopotential_def (cp : CelestialParams) (C S dC dS : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tidalShiftedGeopotential cp C S dC dS x =
      geopotential cp (fun n m ↦ C n m + dC n m) (fun n m ↦ S n m + dS n m) x := rfl

private lemma geopotentialTerm_add_coeffs (cp : CelestialParams) (C S dC dS : ℕ → ℕ → ℝ)
    (n m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    geopotentialTerm cp (fun a b ↦ C a b + dC a b) (fun a b ↦ S a b + dS a b) n m x =
      geopotentialTerm cp C S n m x + geopotentialTerm cp dC dS n m x := by
  simp only [geopotentialTerm_def]; ring

/-- Additivity of tidal coefficient shifts on finite degree-`N` truncations. -/
theorem tidalShiftedGeopotentialTruncated_eq_add (cp : CelestialParams) (C S dC dS : ℕ → ℕ → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    tidalShiftedGeopotentialTruncated cp C S dC dS N x =
      geopotentialTruncated cp C S N x + geopotentialTruncated cp dC dS N x := by
  rw [tidalShiftedGeopotentialTruncated_def, geopotentialTruncated_def,
    geopotentialTruncated_def, geopotentialTruncated_def]
  simp_rw [geopotentialTerm_add_coeffs, Finset.sum_add_distrib]

/-- Additivity of tidal coefficient shifts for convergent infinite geopotential series. -/
theorem tidalShiftedGeopotential_eq_add {cp : CelestialParams} {C S dC dS : ℕ → ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hs1 : Summable (fun n ↦ ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m x))
    (hs2 : Summable (fun n ↦ ∑ m ∈ Finset.range (n + 1), geopotentialTerm cp dC dS n m x)) :
    tidalShiftedGeopotential cp C S dC dS x = geopotential cp C S x + geopotential cp dC dS x := by
  rw [tidalShiftedGeopotential_def, geopotential_eq_tsum_range, geopotential_eq_tsum_range,
    geopotential_eq_tsum_range]
  have hsum : (fun n ↦ ∑ m ∈ Finset.range (n + 1),
      geopotentialTerm cp (fun a b ↦ C a b + dC a b) (fun a b ↦ S a b + dS a b) n m x) =
      (fun n ↦ (∑ m ∈ Finset.range (n + 1), geopotentialTerm cp C S n m x) +
        (∑ m ∈ Finset.range (n + 1), geopotentialTerm cp dC dS n m x)) := by
    ext n; simp_rw [geopotentialTerm_add_coeffs, Finset.sum_add_distrib]
  rw [hsum, hs1.tsum_add hs2]

/-- First-order Schwarzschild post-Newtonian relativistic acceleration correction. -/
noncomputable def relativisticAccel (cp : CelestialParams) (r v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let rN := Real.sqrt (r ⬝ᵥ r); let vN := Real.sqrt (v ⬝ᵥ v); let c2 := cp.speedOfLight ^ 2
  (cp.mu / rN ^ 2) •
    (((4 * cp.mu / (c2 * rN) - (v ⬝ᵥ v) / c2) • (rN⁻¹ • r)) +
      ((4 * (v ⬝ᵥ v) / c2 * ((rN⁻¹ • r) ⬝ᵥ (vN⁻¹ • v))) • (vN⁻¹ • v)))

theorem relativisticAccel_def (cp : CelestialParams) (r v : Fin 3 → ℝ) :
    relativisticAccel cp r v =
      (cp.mu / Real.sqrt (r ⬝ᵥ r) ^ 2) •
        (((4 * cp.mu / (cp.speedOfLight ^ 2 * Real.sqrt (r ⬝ᵥ r)) -
            (v ⬝ᵥ v) / cp.speedOfLight ^ 2) • ((Real.sqrt (r ⬝ᵥ r))⁻¹ • r)) +
          ((4 * (v ⬝ᵥ v) / cp.speedOfLight ^ 2 *
            (((Real.sqrt (r ⬝ᵥ r))⁻¹ • r) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v))) •
            ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v))) := rfl

@[simp, grind =]
theorem relativisticAccel_apply (cp : CelestialParams) (r v : Fin 3 → ℝ) (i : Fin 3) :
    relativisticAccel cp r v i =
      (cp.mu / Real.sqrt (r ⬝ᵥ r) ^ 2) *
        ((4 * cp.mu / (cp.speedOfLight ^ 2 * Real.sqrt (r ⬝ᵥ r)) -
            (v ⬝ᵥ v) / cp.speedOfLight ^ 2) * ((Real.sqrt (r ⬝ᵥ r))⁻¹ * r i) +
          (4 * (v ⬝ᵥ v) / cp.speedOfLight ^ 2 *
            (((Real.sqrt (r ⬝ᵥ r))⁻¹ • r) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v))) *
            ((Real.sqrt (v ⬝ᵥ v))⁻¹ * v i)) := by
  rw [relativisticAccel_def, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Vector simplification of the relativistic velocity-coupling term and full Schwarzschild
acceleration for nonzero `r` and `v`. -/
theorem relativisticAccel_eq_vec (cp : CelestialParams) {r v : Fin 3 → ℝ}
    (hr : r ≠ 0) (hv : v ≠ 0) :
    let rN := Real.sqrt (r ⬝ᵥ r); let vN := Real.sqrt (v ⬝ᵥ v)
    ((v ⬝ᵥ v) * ((rN⁻¹ • r) ⬝ᵥ (vN⁻¹ • v))) • (vN⁻¹ • v) = ((r ⬝ᵥ v) / rN) • v ∧
      relativisticAccel cp r v =
        (cp.mu / (cp.speedOfLight ^ 2 * rN ^ 3)) •
          (((4 * cp.mu / rN - (v ⬝ᵥ v)) • r) + (4 * (r ⬝ᵥ v)) • v) := by
  intro rN vN
  have hrN : rN ≠ 0 := (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hr)).ne'
  have hvN : vN ≠ 0 := (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hv)).ne'
  have hvSq : v ⬝ᵥ v = vN ^ 2 := (Real.sq_sqrt (dotProduct_self_nonneg' v)).symm
  have hvel : ((v ⬝ᵥ v) * ((rN⁻¹ • r) ⬝ᵥ (vN⁻¹ • v))) • (vN⁻¹ • v) = ((r ⬝ᵥ v) / rN) • v := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_smul]
    congr 1; rw [hvSq]; field_simp [hrN, hvN]
  refine ⟨hvel, ?_⟩
  rw [relativisticAccel_def]
  change (cp.mu / rN ^ 2) •
      (((4 * cp.mu / (cp.speedOfLight ^ 2 * rN) - (v ⬝ᵥ v) / cp.speedOfLight ^ 2) • (rN⁻¹ • r)) +
        (4 * (v ⬝ᵥ v) / cp.speedOfLight ^ 2 * ((rN⁻¹ • r) ⬝ᵥ (vN⁻¹ • v))) • (vN⁻¹ • v)) = _
  have hterm2 :
      (4 * (v ⬝ᵥ v) / cp.speedOfLight ^ 2 * ((rN⁻¹ • r) ⬝ᵥ (vN⁻¹ • v))) • (vN⁻¹ • v) =
        (4 / cp.speedOfLight ^ 2) • (((v ⬝ᵥ v) * ((rN⁻¹ • r) ⬝ᵥ (vN⁻¹ • v))) • (vN⁻¹ • v)) := by
    simp only [smul_smul]; congr 1; ring
  rw [hterm2, hvel, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1; field_simp [hrN]
  · congr 1; field_simp [hrN]

/-- Concrete relativistic acceleration witness on `earthCelestialParams` at `r = (7000 km, 0, 0)`,
`v = (0, 7.5 km/s, 0)`. -/
theorem earthRelativisticAccel_witness :
    let r : Fin 3 → ℝ := ![7000000, 0, 0]; let v : Fin 3 → ℝ := ![0, 7500, 0]
    relativisticAccel earthCelestialParams r v =
      (earthCelestialParams.mu / (earthCelestialParams.speedOfLight ^ 2 * 7000000 ^ 3)) •
        ((4 * earthCelestialParams.mu / 7000000 - 7500 ^ 2) • r) := by
  intro r v
  have hr : r ≠ 0 := fun h ↦ by have := congrFun h 0; simp [r] at this
  have hv : v ≠ 0 := fun h ↦ by have := congrFun h 1; simp [v] at this
  have hr_norm : Real.sqrt (r ⬝ᵥ r) = 7000000 := by
    have hdot : r ⬝ᵥ r = 7000000 ^ 2 := by norm_num [r, dotProduct, Fin.sum_univ_three]
    rw [hdot, Real.sqrt_sq (by norm_num)]
  have hv_sq : v ⬝ᵥ v = 7500 ^ 2 := by norm_num [v, dotProduct, Fin.sum_univ_three]
  have hrv : r ⬝ᵥ v = 0 := by norm_num [r, v, dotProduct, Fin.sum_univ_three]
  rw [(relativisticAccel_eq_vec earthCelestialParams hr hv).2, hr_norm, hv_sq, hrv, mul_zero,
    zero_smul, add_zero]

/-! ### 8. Earth albedo acceleration and blackbody exitance theorem -/

/-- Individual Earth surface element acceleration contribution
`\mathrm{d}\vec{a}_j = K (\nu a E_s \cos\theta_s + e M_b)
\frac{A_c}{m c \pi r^2} \cos\alpha \, \mathrm{d}A \, \hat{r}`. -/
noncomputable def earthAlbedoElementAccel (cp : CelestialParams) (sc : SpacecraftParams)
    (coeffs : AlbedoZonalCoeffs) (M_b orbitalRadius : ℝ) (el : EarthAlbedoElement) :
    Fin 3 → ℝ :=
  (sc.lochryFactor *
    ((el.lit * coeffs.albedo el.latitude * cp.solarIrradiance * el.zenithCos +
      coeffs.emissivity el.latitude * M_b) *
      (sc.refArea / (sc.mass * cp.speedOfLight * Real.pi * orbitalRadius ^ 2)) *
      el.viewCos * el.projectedArea)) • el.dir

theorem earthAlbedoElementAccel_def (cp : CelestialParams) (sc : SpacecraftParams)
    (coeffs : AlbedoZonalCoeffs) (M_b orbitalRadius : ℝ) (el : EarthAlbedoElement) :
    earthAlbedoElementAccel cp sc coeffs M_b orbitalRadius el =
      (sc.lochryFactor *
        ((el.lit * coeffs.albedo el.latitude * cp.solarIrradiance * el.zenithCos +
          coeffs.emissivity el.latitude * M_b) *
          (sc.refArea / (sc.mass * cp.speedOfLight * Real.pi * orbitalRadius ^ 2)) *
          el.viewCos * el.projectedArea)) • el.dir := rfl

@[simp, grind =]
theorem earthAlbedoElementAccel_apply (cp : CelestialParams) (sc : SpacecraftParams)
    (coeffs : AlbedoZonalCoeffs) (M_b orbitalRadius : ℝ) (el : EarthAlbedoElement) (i : Fin 3) :
    earthAlbedoElementAccel cp sc coeffs M_b orbitalRadius el i =
      sc.lochryFactor *
        ((el.lit * coeffs.albedo el.latitude * cp.solarIrradiance * el.zenithCos +
          coeffs.emissivity el.latitude * M_b) *
          (sc.refArea / (sc.mass * cp.speedOfLight * Real.pi * orbitalRadius ^ 2)) *
          el.viewCos * el.projectedArea) * el.dir i := by
  rw [earthAlbedoElementAccel_def, Pi.smul_apply, smul_eq_mul]

/-- Total Earth albedo and infrared radiation acceleration summed over `N` elements. -/
noncomputable def earthAlbedoAccel {N : ℕ} (cp : CelestialParams) (sc : SpacecraftParams)
    (coeffs : AlbedoZonalCoeffs) (M_b : ℝ) (orbitalRadii : Fin N → ℝ)
    (els : Fin N → EarthAlbedoElement) : Fin 3 → ℝ :=
  ∑ j : Fin N, earthAlbedoElementAccel cp sc coeffs M_b (orbitalRadii j) (els j)

theorem earthAlbedoAccel_def {N : ℕ} (cp : CelestialParams) (sc : SpacecraftParams)
    (coeffs : AlbedoZonalCoeffs) (M_b : ℝ) (orbitalRadii : Fin N → ℝ)
    (els : Fin N → EarthAlbedoElement) :
    earthAlbedoAccel cp sc coeffs M_b orbitalRadii els =
      ∑ j : Fin N, earthAlbedoElementAccel cp sc coeffs M_b (orbitalRadii j) (els j) := rfl

@[simp, grind =]
theorem earthAlbedoAccel_apply {N : ℕ} (cp : CelestialParams) (sc : SpacecraftParams)
    (coeffs : AlbedoZonalCoeffs) (M_b : ℝ) (orbitalRadii : Fin N → ℝ)
    (els : Fin N → EarthAlbedoElement) (i : Fin 3) :
    earthAlbedoAccel cp sc coeffs M_b orbitalRadii els i =
      ∑ j : Fin N, earthAlbedoElementAccel cp sc coeffs M_b (orbitalRadii j) (els j) i := by
  rw [earthAlbedoAccel_def, Finset.sum_apply]

/-- Lochry factor expansion `K = 1 + \eta_E` inside `earthAlbedoElementAccel`. -/
theorem earthAlbedoElementAccel_lochry (cp : CelestialParams) {sc : SpacecraftParams}
    (hL : sc.HasLochryReflectivity) (coeffs : AlbedoZonalCoeffs) (M_b orbitalRadius : ℝ)
    (el : EarthAlbedoElement) :
    earthAlbedoElementAccel cp sc coeffs M_b orbitalRadius el =
      ((1 + sc.reflectivity) *
        ((el.lit * coeffs.albedo el.latitude * cp.solarIrradiance * el.zenithCos +
          coeffs.emissivity el.latitude * M_b) *
          (sc.refArea / (sc.mass * cp.speedOfLight * Real.pi * orbitalRadius ^ 2)) *
          el.viewCos * el.projectedArea)) • el.dir := by
  rw [earthAlbedoElementAccel_def, (SpacecraftParams.hasLochryReflectivity_iff sc).mp hL]

/-- Physical outward directionality: each admissible Earth surface element produces a nonnegative
acceleration component along its unit line-of-sight vector `el.dir`. -/
theorem dotProduct_earthAlbedoElementAccel_nonneg {cp : CelestialParams} (hcp : cp.IsPhysical)
    {sc : SpacecraftParams} (hsc : sc.IsPhysical) {coeffs : AlbedoZonalCoeffs}
    (hco : coeffs.IsPhysical) {M_b orbitalRadius : ℝ} (hMb : 0 ≤ M_b)
    (hK : 0 ≤ sc.lochryFactor) {el : EarthAlbedoElement} (hel : el.IsPhysical) :
    0 ≤ earthAlbedoElementAccel cp sc coeffs M_b orbitalRadius el ⬝ᵥ el.dir := by
  rw [CelestialParams.isPhysical_iff] at hcp; rw [SpacecraftParams.isPhysical_iff] at hsc
  rw [AlbedoZonalCoeffs.isPhysical_iff] at hco; rw [EarthAlbedoElement.isPhysical_iff] at hel
  obtain ⟨_, _, hc, _, _, hEs⟩ := hcp; obtain ⟨hm, hA, _⟩ := hsc
  obtain ⟨ha0, _, he0, _⟩ := hco el.latitude
  obtain ⟨hdA, _, _, hα0, _, hlit, hlit_cos, hdir⟩ := hel
  rw [earthAlbedoElementAccel_def, smul_dotProduct, hdir, smul_eq_mul, mul_one]
  have hrefl : 0 ≤ el.lit * coeffs.albedo el.latitude * cp.solarIrradiance * el.zenithCos := by
    rcases hlit with h0 | h1
    · rw [h0, zero_mul, zero_mul, zero_mul]
    · rw [h1, one_mul]; exact mul_nonneg (mul_nonneg ha0 hEs.le) (hlit_cos h1)
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le; positivity

/-- Total solar power intercepted by a sphere of radius `R_E` under subsolar illumination
`E_s \max(\sin\theta, 0)` integrated via `Geometry.Sphere.sphericalSurfaceIntegral` equals
`\pi R_E^2 E_s`. -/
theorem sphericalSurfaceIntegral_incidentSolarFlux (R_E E_s : ℝ) :
    Geometry.Sphere.sphericalSurfaceIntegral R_E (fun θ _ ↦ E_s * max (Real.sin θ) 0) =
      Real.pi * R_E ^ 2 * E_s := by
  rw [Geometry.Sphere.sphericalSurfaceIntegral_def]
  have hinner : ∀ θ : ℝ,
      (∫ _φ in (0 : ℝ)..(2 * Real.pi), E_s * max (Real.sin θ) 0 * (R_E ^ 2 * Real.cos θ)) =
      (2 * Real.pi * E_s * R_E ^ 2) * (max (Real.sin θ) 0 * Real.cos θ) := fun θ ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun θ : ℝ ↦ max (Real.sin θ) 0 * Real.cos θ) :=
    (Real.continuous_sin.max continuous_const).mul Real.continuous_cos
  have hsplit : (∫ θ in (-Real.pi / 2)..(Real.pi / 2), max (Real.sin θ) 0 * Real.cos θ) =
      (∫ θ in (-Real.pi / 2)..(0 : ℝ), max (Real.sin θ) 0 * Real.cos θ) +
        (∫ θ in (0 : ℝ)..(Real.pi / 2), max (Real.sin θ) 0 * Real.cos θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi / 2) 0)
      (hcont.intervalIntegrable 0 (Real.pi / 2))).symm
  have hneg : ∫ θ in (-Real.pi / 2)..(0 : ℝ), max (Real.sin θ) 0 * Real.cos θ = 0 := by
    have heq : (∫ θ in (-Real.pi / 2)..(0 : ℝ), max (Real.sin θ) 0 * Real.cos θ) =
        ∫ _θ in (-Real.pi / 2)..(0 : ℝ), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp only
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hpos : 0 ≤ Real.sin (-θ) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩
      rw [Real.sin_neg] at hpos; rw [max_eq_right (by linarith : Real.sin θ ≤ 0), zero_mul]
    rw [heq, intervalIntegral.integral_const, smul_zero]
  have hpos : ∫ θ in (0 : ℝ)..(Real.pi / 2), max (Real.sin θ) 0 * Real.cos θ = 1 / 2 := by
    have heq : (∫ θ in (0 : ℝ)..(Real.pi / 2), max (Real.sin θ) 0 * Real.cos θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp only
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      rw [max_eq_left (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := fun θ _ ↦ by
      refine (((Real.hasDerivAt_sin θ).pow 2).div_const 2).congr_deriv ?_; ring
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable 0 (Real.pi / 2)),
      Real.sin_pi_div_two, Real.sin_zero]; norm_num
  rw [hsplit, hneg, hpos, zero_add]; ring

/-- **Blackbody exitance theorem**: averaging `E_s \max(\sin\theta, 0)` over the sphere of radius
`R_E > 0` yields `M_b = \frac{E_s}{4}`. -/
theorem blackbody_exitance_eq_solarIrradiance_div_four {R_E : ℝ} (hR : 0 < R_E) (E_s : ℝ) :
    Geometry.Sphere.sphericalSurfaceIntegral R_E (fun θ _ ↦ E_s * max (Real.sin θ) 0) /
      Geometry.Sphere.sphericalSurfaceIntegral R_E (fun _ _ ↦ 1) = E_s / 4 := by
  rw [sphericalSurfaceIntegral_incidentSolarFlux, Geometry.Sphere.sphericalSurfaceIntegral_const]
  field_simp [Real.pi_ne_zero, hR.ne']

/-- Specialization of `blackbody_exitance_eq_solarIrradiance_div_four` to `CelestialParams`. -/
theorem blackbody_exitance_celestial {cp : CelestialParams} (hcp : cp.IsPhysical) :
    Geometry.Sphere.sphericalSurfaceIntegral cp.earthRadius
        (fun θ _ ↦ cp.solarIrradiance * max (Real.sin θ) 0) /
      Geometry.Sphere.sphericalSurfaceIntegral cp.earthRadius (fun _ _ ↦ 1) =
      cp.solarIrradiance / 4 :=
  blackbody_exitance_eq_solarIrradiance_div_four
    (CelestialParams.isPhysical_iff cp |>.mp hcp).2.1 cp.solarIrradiance

/-- Concrete Earth albedo acceleration witness on `earthCelestialParams`, `section4Spacecraft`,
`knockeAlbedoCoeffs`, and `sampleEarthAlbedoElement` with blackbody exitance `M_b = E_s / 4`. -/
theorem section4EarthAlbedo_witness :
    let M_b := earthCelestialParams.solarIrradiance / 4
    0 < earthAlbedoElementAccel earthCelestialParams section4Spacecraft knockeAlbedoCoeffs M_b
      700000 sampleEarthAlbedoElement ⬝ᵥ sampleEarthAlbedoElement.dir := by
  intro M_b
  rw [earthAlbedoElementAccel_lochry earthCelestialParams section4Spacecraft_hasLochryReflectivity
    knockeAlbedoCoeffs M_b 700000 sampleEarthAlbedoElement, smul_dotProduct, smul_eq_mul,
    ((EarthAlbedoElement.isPhysical_iff sampleEarthAlbedoElement).mp
      sampleEarthAlbedoElement_isPhysical).2.2.2.2.2.2.2, mul_one]
  simp only [M_b, section4Spacecraft_reflectivity, section4Spacecraft_refArea,
    section4Spacecraft_mass, earthCelestialParams_solarIrradiance,
    earthCelestialParams_speedOfLight, sampleEarthAlbedoElement_lit,
    sampleEarthAlbedoElement_latitude, sampleEarthAlbedoElement_zenithCos,
    sampleEarthAlbedoElement_viewCos, sampleEarthAlbedoElement_projectedArea,
    AlbedoZonalCoeffs.albedo_eq, AlbedoZonalCoeffs.emissivity_eq,
    knockeAlbedoCoeffs_a0, knockeAlbedoCoeffs_a1, knockeAlbedoCoeffs_a2,
    knockeAlbedoCoeffs_e0, knockeAlbedoCoeffs_e1, knockeAlbedoCoeffs_e2, Real.sin_zero]
  have hpi : 0 < Real.pi := Real.pi_pos; norm_num; positivity

end Papers.arxiv_2604_21024
