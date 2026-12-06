module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Márkus, Katalin Gambár, "Quantized
   thermal current vortices", arXiv:2605.24158 (v1), https://arxiv.org/abs/2605.24158. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24158.ClassicalHall

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sommerfeld Flux Quantization, Bohr–Landau Radii, and Quantized Thermal Vortices

This module formalizes Sections 1 and 4 of Ferenc Márkus and Katalin Gambár,
*Quantized thermal current vortices* (`arXiv:2605.24158v1`), connecting the classical
deflected thermal current to Sommerfeld magnetic flux quantization and Bohr–Landau circular
orbits to obtain quantized thermal current vortices (*thermions*).

## Main declarations

* `Papers.arxiv_2605_24158.thermalHallAngle`,
  `Papers.arxiv_2605_24158.macroscopicHallRadius`,
  `Papers.arxiv_2605_24158.macroscopicHallRadius_eq_of_thermalHallAngle`,
  `Papers.arxiv_2605_24158.macroscopicHallRadius_benchmark`: thermal Hall angle
  $\theta_H = \kappa_{xy} / \kappa_{xx}$, macroscopic curvature radius $R = l / \theta_H$, and
  benchmark evaluation $R = 10^{-2}\text{ m}$ at $l = 10^{-6}\text{ m}$ and $\theta_H = 10^{-4}$.
* `Papers.arxiv_2605_24158.reducedPlanckConst`,
  `Papers.arxiv_2605_24158.magneticFluxQuantum`,
  `Papers.arxiv_2605_24158.characteristicThermalHallLength`: fundamental constants
  $\hbar = h / (2\pi)$, $\Phi_0 = h / e$, and quantum thermal Hall length
  $\lambda_{\mathrm{tha}} = \sqrt{\frac{h}{eB} \frac{\kappa_{xy}}{\kappa_{xx}}}$.
* `Papers.arxiv_2605_24158.circleParam`,
  `Papers.arxiv_2605_24158.circleTangent`,
  `Papers.arxiv_2605_24158.circleLineIntegral`,
  `Papers.arxiv_2605_24158.symmetricGaugeVectorPotential`,
  `Papers.arxiv_2605_24158.curlReal_symmetricGaugeVectorPotential`,
  `Papers.arxiv_2605_24158.circleLineIntegral_symmetricGaugeVectorPotential`,
  `Papers.arxiv_2605_24158.azimuthalVortexField`,
  `Papers.arxiv_2605_24158.circleLineIntegral_azimuthalVortexField`: planar circular contour
  integral $\oint_{C_r} \mathbf{F} \cdot d\mathbf{s}$, symmetric-gauge vector potential
  $\mathbf{A}(x) = \frac{1}{2} \mathbf{B}_0 \times x$ with
  $\nabla \times \mathbf{A} = \mathbf{B}_0$, and exact $2\pi r J'_\perp$ evaluation for
  azimuthal vortex fields.
* `Papers.arxiv_2605_24158.quantizedThermalCirculation_of_fluxQuantization`,
  `Papers.arxiv_2605_24158.quantizedEntropyCirculation_corrected`,
  `Papers.arxiv_2605_24158.quantizedCurrentRadiusProduct`: quantized thermal and entropy
  circulations from Sommerfeld flux quantization and the quantized product
  $(J'_\perp r)_n = -(\eta \hbar / e) n = -(\eta \Phi_0 / (2\pi)) n$.
* `Papers.arxiv_2605_24158.bohrLandauOrbitRadius`,
  `Papers.arxiv_2605_24158.bohrLandauRadius_of_symmetricGaugeFluxQuantization`,
 * `Papers.arxiv_2605_24158.quantizedThermalCurrentDensity`,
  `Papers.arxiv_2605_24158.quantizedThermalCurrentDensity_of_characteristicLength`,
  `Papers.arxiv_2605_24158.quantizedThermalCurrentDensity_of_proportionalLength`:
  Bohr–Landau cyclotron radii $r_n = \sqrt{\hbar / (e B)} \sqrt{n}$ and quantized thermion
  current densities $J'_{\perp n}$.
* `Papers.arxiv_2605_24158.errata_eq19_entropyCirculation_discrepancy`,
  `Papers.arxiv_2605_24158.exists_joint_quantized_thermal_vortex_realization`: explicit
  counterexample to the printed temperature factor in Eq. (19) and joint physical-realization
  witness across Sections 2–4.

## Source correspondence

Corresponds to `Quantized_thermal_current_vortices_3.tex`
(`arXiv:2605.24158v1`):
* Sec. 1 (`Introduction`): `thermalHallAngle`, `macroscopicHallRadius`,
  `macroscopicHallRadius_eq_of_thermalHallAngle`, `macroscopicHallRadius_benchmark`.
* Sec. 4:
  * Eqs. (16)–(18):
    `symmetricGaugeVectorPotential`, `curlReal_symmetricGaugeVectorPotential`,
    `divReal_symmetricGaugeVectorPotential`, `circleLineIntegral_symmetricGaugeVectorPotential`,
    `quantizedThermalCirculation_of_fluxQuantization`.
  * Eq. (19): `quantizedEntropyCirculation_corrected`,
    `errata_eq19_entropyCirculation_discrepancy`.
  * Eq. (20): `circleParam`, `circleTangent`,
    `circleLineIntegral`, `azimuthalVortexField`,
    `circleLineIntegral_azimuthalVortexField`, `quantizedCurrentRadiusProduct`.
  * Eqs. (21)–(23): `bohrLandauOrbitRadius`,
    `bohrLandauRadius_of_symmetricGaugeFluxQuantization`.
  * Eqs. (24)–(25): `quantizedThermalCurrentDensity`.
  * Eqs. (26)–(28): `characteristicThermalHallLength`,
    `quantizedThermalCurrentDensity_of_characteristicLength`,
    `quantizedThermalCurrentDensity_of_proportionalLength`.
-/

public section

namespace Papers.arxiv_2605_24158

open MeasureTheory Real intervalIntegral
open scoped RealInnerProductSpace

/-- Thermal Hall angle $\theta_H = \kappa_{xy} / \kappa_{xx}$ defined as the ratio of transverse
to longitudinal thermal conductivity (Sec. 1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def thermalHallAngle (κxx κxy : ℝ) : ℝ :=
  κxy / κxx

/-- Unfolding lemma for `thermalHallAngle`. -/
lemma thermalHallAngle_def (κxx κxy : ℝ) :
    thermalHallAngle κxx κxy = κxy / κxx := rfl

/-- Macroscopic thermal Hall curvature radius $R = l / \theta_H$ for mean free path $l$ and
thermal Hall angle $\theta_H$ (Sec. 1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def macroscopicHallRadius (l θH : ℝ) : ℝ :=
  l / θH

/-- Unfolding lemma for `macroscopicHallRadius`. -/
lemma macroscopicHallRadius_def (l θH : ℝ) :
    macroscopicHallRadius l θH = l / θH := rfl

/-- Expansion of the macroscopic thermal Hall curvature radius $R = l / \theta_H$ in terms of
longitudinal and transverse thermal conductivities $\kappa_{xx}$ and $\kappa_{xy}$. -/
theorem macroscopicHallRadius_eq_of_thermalHallAngle {l κxx κxy : ℝ}
    (hκxx : κxx ≠ 0) (hκxy : κxy ≠ 0) :
    macroscopicHallRadius l (thermalHallAngle κxx κxy) = l * κxx / κxy := by
  rw [macroscopicHallRadius_def, thermalHallAngle_def]
  field_simp [hκxx, hκxy]

/-- Macroscopic curvature radius benchmark from Section 1: for phonon mean free path
$l = 10^{-6}\,\mathrm{m}$ and thermal Hall angle $\theta_H = 10^{-4}$, the curvature radius is
$R = l / \theta_H = 10^{-2}\,\mathrm{m}$ ($10\,\mathrm{mm}$). -/
theorem macroscopicHallRadius_benchmark :
    macroscopicHallRadius ((10 : ℝ) ^ (-6 : ℤ)) ((10 : ℝ) ^ (-4 : ℤ)) = (10 : ℝ) ^ (-2 : ℤ) := by
  rw [macroscopicHallRadius_def]
  norm_num

/-- Reduced Planck constant $\hbar = h / (2\pi)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def reducedPlanckConst (h : ℝ) : ℝ :=
  h / (2 * π)

/-- Unfolding lemma for `reducedPlanckConst`. -/
lemma reducedPlanckConst_def (h : ℝ) :
    reducedPlanckConst h = h / (2 * π) := rfl

/-- Single-electron magnetic flux quantum $\Phi_0 = h / e$ (Sec. 4). -/
@[expose, nolint defsWithUnderscore]
noncomputable def magneticFluxQuantum (h e : ℝ) : ℝ :=
  h / e

/-- Unfolding lemma for `magneticFluxQuantum`. -/
lemma magneticFluxQuantum_def (h e : ℝ) :
    magneticFluxQuantum h e = h / e := rfl

/-- Fundamental identity $\hbar / e = \Phi_0 / (2\pi)$ relating the reduced Planck constant and
the magnetic flux quantum $\Phi_0 = h / e$ (Eq. (20)). -/
theorem reducedPlanckConst_div_charge_eq (h e : ℝ) :
    reducedPlanckConst h / e = magneticFluxQuantum h e / (2 * π) := by
  rw [reducedPlanckConst_def, magneticFluxQuantum_def]
  ring

/-- Counterclockwise parametrization $\gamma_r(\theta) = (r \cos \theta, r \sin \theta, 0)$ of the
circle of radius $r$ in the $(x,y)$-plane. -/
@[expose, nolint defsWithUnderscore]
noncomputable def circleParam (r θ : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![r * cos θ, r * sin θ, 0]

/-- Tangent vector $\gamma'_r(\theta) = (-r \sin \theta, r \cos \theta, 0)$ along the planar
circle of radius $r$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def circleTangent (r θ : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![-r * sin θ, r * cos θ, 0]

/-- Derivative of the circular contour parametrization $\theta \mapsto \gamma_r(\theta)$. -/
lemma hasDerivAt_circleParam (r θ : ℝ) :
    HasDerivAt (circleParam r) (circleTangent r θ) θ := by
  have h0 : HasDerivAt (fun s ↦ r * cos s) (-r * sin θ) θ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_cos θ).const_mul r
  have h1 : HasDerivAt (fun s ↦ r * sin s) (r * cos θ) θ :=
    (hasDerivAt_sin θ).const_mul r
  have h2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 θ := hasDerivAt_const θ 0
  have hpi : HasDerivAt (fun s ↦ ![r * cos s, r * sin s, 0])
      ![-r * sin θ, r * cos θ, 0] θ := by
    have hf : HasFDerivAt (fun s ↦ ![r * cos s, r * sin s, 0])
        (.pi fun j : Fin 3 ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (![-r * sin θ, r * cos θ, 0] j)) θ := by
      rw [hasFDerivAt_pi]
      intro j
      fin_cases j
      · exact h0.hasFDerivAt
      · exact h1.hasFDerivAt
      · exact h2.hasFDerivAt
    convert hf.hasDerivAt using 1
    ext j
    simp
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  exact e.hasFDerivAt.comp_hasDerivAt θ hpi

/-- Symmetric-gauge magnetic vector potential $\mathbf{A}(x) = \frac{1}{2} \mathbf{B}_0 \times x =
(-\frac{B_0}{2} x_1, \frac{B_0}{2} x_0, 0)$ generating the homogeneous out-of-plane field
$\mathbf{B}_0 = (0, 0, B_0)$ via $\mathbf{B}_0 = \nabla \times \mathbf{A}$ (Eq. (16)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def symmetricGaugeVectorPotential (B₀ : ℝ) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 ![-(B₀ / 2) * x 1, (B₀ / 2) * x 0, 0]

/-- Unfolding lemma for `symmetricGaugeVectorPotential`. -/
lemma symmetricGaugeVectorPotential_def (B₀ : ℝ) (x : Euclid3) :
    symmetricGaugeVectorPotential B₀ x = WithLp.toLp 2 ![-(B₀ / 2) * x 1, (B₀ / 2) * x 0, 0] :=
  rfl

/-- Curl of the symmetric-gauge vector potential:
$\nabla \times \mathbf{A}(x) = (0, 0, B_0)$ (Eq. (16)). -/
theorem curlReal_symmetricGaugeVectorPotential (B₀ : ℝ) (x : Euclid3) :
    curlReal (symmetricGaugeVectorPotential B₀) x = WithLp.toLp 2 ![0, 0, B₀] := by
  have hd0 : HasFDerivAt (fun y : Euclid3 ↦ -(B₀ / 2) * y 1)
      (-(B₀ / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousLinearMap) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul (-(B₀ / 2))
  have hd1 : HasFDerivAt (fun y : Euclid3 ↦ (B₀ / 2) * y 0)
      ((B₀ / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousLinearMap) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (B₀ / 2)
  have hd2 : HasFDerivAt (fun _ : Euclid3 ↦ (0 : ℝ)) (0 : Euclid3 →L[ℝ] ℝ) x :=
    hasFDerivAt_const (0 : ℝ) x
  have hA : symmetricGaugeVectorPotential B₀ =
      fun y ↦ WithLp.toLp 2 ![-(B₀ / 2) * y 1, (B₀ / 2) * y 0, 0] := rfl
  rw [hA]
  ext j
  fin_cases j <;> dsimp
  · rw [hd2.fderiv, hd1.fderiv]
    simp [EuclideanSpace.proj]
  · rw [hd0.fderiv, hd2.fderiv]
    simp [EuclideanSpace.proj]
  · rw [hd1.fderiv, hd0.fderiv]
    simp [EuclideanSpace.proj]

/-- Coulomb-gauge solenoidality of the symmetric-gauge vector potential:
$\nabla \cdot \mathbf{A}(x) = 0$. -/
theorem divReal_symmetricGaugeVectorPotential (B₀ : ℝ) (x : Euclid3) :
    divReal (symmetricGaugeVectorPotential B₀) x = 0 := by
  have hd0 : HasFDerivAt (fun y : Euclid3 ↦ -(B₀ / 2) * y 1)
      (-(B₀ / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousLinearMap) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul (-(B₀ / 2))
  have hd1 : HasFDerivAt (fun y : Euclid3 ↦ (B₀ / 2) * y 0)
      ((B₀ / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousLinearMap) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (B₀ / 2)
  have hd2 : HasFDerivAt (fun _ : Euclid3 ↦ (0 : ℝ)) (0 : Euclid3 →L[ℝ] ℝ) x :=
    hasFDerivAt_const (0 : ℝ) x
  rw [divReal_apply, Fin.sum_univ_three]
  simp only [symmetricGaugeVectorPotential, partialDerivReal_apply]
  dsimp
  rw [hd0.fderiv, hd1.fderiv, hd2.fderiv]
  simp [EuclideanSpace.proj]

/-- Oriented line integral $\oint_{C_r} \mathbf{F} \cdot d\mathbf{s} =
\int_0^{2\pi} \langle \mathbf{F}(\gamma_r(\theta)), \gamma'_r(\theta) \rangle\,d\theta$ around
the circle of radius $r$ in the $(x,y)$-plane. -/
@[expose, nolint defsWithUnderscore]
noncomputable def circleLineIntegral (F : Euclid3 → Euclid3) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ⟪F (circleParam r θ), circleTangent r θ⟫

/-- Unfolding lemma for `circleLineIntegral`. -/
lemma circleLineIntegral_def (F : Euclid3 → Euclid3) (r : ℝ) :
    circleLineIntegral F r =
      ∫ θ in (0 : ℝ)..(2 * π), ⟪F (circleParam r θ), circleTangent r θ⟫ := rfl

/-- Linearity of `circleLineIntegral` under constant scalar multiplication. -/
theorem circleLineIntegral_smul (c : ℝ) (F : Euclid3 → Euclid3) (r : ℝ) :
    circleLineIntegral (fun x ↦ c • F x) r = c * circleLineIntegral F r := by
  simp only [circleLineIntegral_def, inner_smul_left, starRingEnd_apply, star_trivial,
    intervalIntegral.integral_const_mul]

/-- Magnetic flux $\oint_{C_r} \mathbf{A} \cdot d\mathbf{s} = \pi r^2 B_0$ of the symmetric-gauge
vector potential $\mathbf{A}(x) = \frac{1}{2} \mathbf{B}_0 \times x$ around a planar circle of
radius $r$ (Eqs. (16)–(17)). -/
theorem circleLineIntegral_symmetricGaugeVectorPotential (B₀ r : ℝ) :
    circleLineIntegral (symmetricGaugeVectorPotential B₀) r = π * r ^ 2 * B₀ := by
  have hinner : ∀ θ : ℝ,
      ⟪symmetricGaugeVectorPotential B₀ (circleParam r θ), circleTangent r θ⟫ =
        (B₀ / 2) * r ^ 2 := by
    intro θ
    simp only [symmetricGaugeVectorPotential, circleParam, circleTangent,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    dsimp
    calc
      -r * sin θ * (-(B₀ / 2) * (r * sin θ)) +
          r * cos θ * ((B₀ / 2) * (r * cos θ)) + 0 * 0 =
          (B₀ / 2) * r ^ 2 * (sin θ ^ 2 + cos θ ^ 2) := by ring
      _ = (B₀ / 2) * r ^ 2 := by rw [sin_sq_add_cos_sq, mul_one]
  rw [circleLineIntegral_def]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Azimuthal vortex current field $\mathbf{J}'_\perp(x) = J'_\perp (-\sin \theta, \cos \theta, 0)$
of signed tangential amplitude $J'_\perp$ around the $z$-axis. -/
@[expose, nolint defsWithUnderscore]
noncomputable def azimuthalVortexField (Jperp : ℝ) (x : Euclid3) : Euclid3 :=
  let ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  WithLp.toLp 2 ![-Jperp * (x 1 / ρ), Jperp * (x 0 / ρ), 0]

/-- Evaluation of the tangential inner product $\langle \mathbf{J}'_\perp(\gamma_r(\theta)),
\gamma'_r(\theta) \rangle = r J'_\perp$ along a circle of radius $r > 0$. -/
lemma inner_azimuthalVortexField_circleTangent {r : ℝ} (hr : 0 < r) (Jperp θ : ℝ) :
    ⟪azimuthalVortexField Jperp (circleParam r θ), circleTangent r θ⟫ = r * Jperp := by
  have hsq : (circleParam r θ 0) ^ 2 + (circleParam r θ 1) ^ 2 = r ^ 2 := by
    simp only [circleParam, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
  have hρ : Real.sqrt ((circleParam r θ 0) ^ 2 + (circleParam r θ 1) ^ 2) = r := by
    rw [hsq, Real.sqrt_sq hr.le]
  have hr_ne : r ≠ 0 := hr.ne'
  dsimp only [azimuthalVortexField]
  rw [hρ]
  simp only [circleParam, circleTangent, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  dsimp
  have h1 : r * sin θ / r = sin θ := mul_div_cancel_left₀ _ hr_ne
  have h0 : r * cos θ / r = cos θ := mul_div_cancel_left₀ _ hr_ne
  rw [h1, h0]
  calc
    -r * sin θ * (-Jperp * sin θ) + r * cos θ * (Jperp * cos θ) + 0 * 0 =
        r * Jperp * (sin θ ^ 2 + cos θ ^ 2) := by ring
    _ = r * Jperp := by rw [sin_sq_add_cos_sq, mul_one]

/-- Circular contour integral $\oint_{C_r} \mathbf{J}'_\perp \cdot d\mathbf{s} = 2\pi r J'_\perp$
for an azimuthal vortex field of constant tangential amplitude $J'_\perp$ on a circle of radius
$r > 0$ (Eq. (20)). -/
theorem circleLineIntegral_azimuthalVortexField {r : ℝ} (hr : 0 < r) (Jperp : ℝ) :
    circleLineIntegral (azimuthalVortexField Jperp) r = 2 * π * r * Jperp := by
  rw [circleLineIntegral_def]
  simp_rw [inner_azimuthalVortexField_circleTangent hr Jperp]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Quantized thermal vortex circulation $\oint_{C_r} \mathbf{J}'_\perp \cdot d\mathbf{s} =
-\eta \frac{h}{e} n = -\eta \Phi_0 n$ derived from Sommerfeld flux quantization
$-e \oint_{C_r} \mathbf{A} \cdot d\mathbf{s} = n h$ and the vector-potential relation
$\mathbf{J}'_\perp = \eta \mathbf{A}$ (Eqs. (16)–(18)). -/
theorem quantizedThermalCirculation_of_fluxQuantization {e h η r : ℝ} (he : e ≠ 0) (n : ℤ)
    {A J'perp : Euclid3 → Euclid3} (hSommerfeld : -e * circleLineIntegral A r = (n : ℝ) * h)
    (hProp : ∀ x : Euclid3, J'perp x = η • A x) :
    circleLineIntegral J'perp r = -η * magneticFluxQuantum h e * (n : ℝ) := by
  have hA : circleLineIntegral A r = -(h / e) * (n : ℝ) := by
    have h1 : e * circleLineIntegral A r = -((n : ℝ) * h) := by linarith
    calc
      circleLineIntegral A r = (e * circleLineIntegral A r) / e := by
        rw [mul_div_cancel_left₀ _ he]
      _ = (-((n : ℝ) * h)) / e := by rw [h1]
      _ = -(h / e) * (n : ℝ) := by ring
  have hfun : J'perp = fun x ↦ η • A x := funext hProp
  rw [hfun, circleLineIntegral_smul, hA, magneticFluxQuantum_def]
  ring

/-- Quantized entropy vortex circulation $\oint_{C_r} \mathbf{J}'_{s\perp} \cdot d\mathbf{s} =
-\frac{\eta}{T_0} \Phi_0 n$ in an isothermal region at temperature $T_0 \ne 0$, following from
$\mathbf{J}'_{s\perp} = T_0^{-1} \mathbf{J}'_\perp$ (Eq. (14)) and
$\oint_{C_r} \mathbf{J}'_\perp \cdot d\mathbf{s} = -\eta \Phi_0 n$ (Eq. (18)). -/
theorem quantizedEntropyCirculation_corrected {T₀ η h e r : ℝ} (n : ℤ)
    {J'perp : Euclid3 → Euclid3}
    (hCirc : circleLineIntegral J'perp r = -η * magneticFluxQuantum h e * (n : ℝ)) :
    circleLineIntegral (fun x ↦ transverseEntropyCurrent T₀ (J'perp x)) r =
      -(η / T₀) * magneticFluxQuantum h e * (n : ℝ) := by
  have hfun : (fun x ↦ transverseEntropyCurrent T₀ (J'perp x)) = fun x ↦ T₀⁻¹ • J'perp x := rfl
  rw [hfun, circleLineIntegral_smul, hCirc]
  ring

/-- Counterexample showing that for $T_0 \notin \{0, 1\}$, $\eta \ne 0$, $n \ne 0$, $h > 0$,
and $e > 0$, the exact entropy circulation $-\frac{\eta}{T_0} \Phi_0 n$ differs from the formula
$-\eta T_0 \Phi_0 n$ printed in Eq. (19) (`Quantized_thermal_current_vortices_3.tex`, line 210). -/
theorem errata_eq19_entropyCirculation_discrepancy {T₀ η h e : ℝ}
    (hT₀ : T₀ ≠ 0) (hT₁ : T₀ ≠ 1) (hT_neg : T₀ ≠ -1) (hη : η ≠ 0) (hh : h ≠ 0) (he : e ≠ 0)
    {n : ℤ} (hn : n ≠ 0) :
    -(η / T₀) * magneticFluxQuantum h e * (n : ℝ) ≠
      -η * T₀ * magneticFluxQuantum h e * (n : ℝ) := by
  intro heq
  have hΦ : magneticFluxQuantum h e ≠ 0 := div_ne_zero hh he
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hdiff : η * magneticFluxQuantum h e * (n : ℝ) * (T₀ ^ 2 - 1) / T₀ = 0 := by
    have h0 : -(η / T₀) * magneticFluxQuantum h e * (n : ℝ) -
        (-η * T₀ * magneticFluxQuantum h e * (n : ℝ)) = 0 := sub_eq_zero.mpr heq
    convert h0 using 1
    field_simp [hT₀]
    ring
  have hnum : η * magneticFluxQuantum h e * (n : ℝ) * (T₀ ^ 2 - 1) = 0 :=
    (div_eq_zero_iff.mp hdiff).resolve_right hT₀
  have hsq : T₀ ^ 2 - 1 = 0 := by
    have hprod : η * magneticFluxQuantum h e * (n : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hη hΦ) hnR
    exact (mul_eq_zero.mp hnum).resolve_left hprod
  have hcases : T₀ = 1 ∨ T₀ = -1 := sq_eq_one_iff.mp (sub_eq_zero.mp hsq)
  exact hcases.elim hT₁ hT_neg

/-- Quantized current-radius product $(J'_\perp r)_n = -\frac{\eta \hbar}{e} n =
-\frac{\eta \Phi_0}{2\pi} n$ obtained by evaluating the circular contour integral at radius
$r > 0$ (Eq. (20)). -/
theorem quantizedCurrentRadiusProduct {r J'perp η h e : ℝ} (hr : 0 < r) (he : e ≠ 0) (n : ℤ)
    (hCirc : circleLineIntegral (azimuthalVortexField J'perp) r =
      -η * magneticFluxQuantum h e * (n : ℝ)) :
    J'perp * r = -(η * reducedPlanckConst h / e) * (n : ℝ) ∧
      -(η * reducedPlanckConst h / e) * (n : ℝ) =
        -(η * magneticFluxQuantum h e / (2 * π)) * (n : ℝ) := by
  rw [circleLineIntegral_azimuthalVortexField hr J'perp, magneticFluxQuantum_def] at hCirc
  have hpi : (2 * π) ≠ 0 := mul_ne_zero two_ne_zero pi_ne_zero
  constructor
  · rw [reducedPlanckConst_def]
    have h1 : (2 * π) * (J'perp * r) = -η * (h / e) * (n : ℝ) := by linarith
    calc
      J'perp * r = ((2 * π) * (J'perp * r)) / (2 * π) := by
        rw [mul_div_cancel_left₀ _ hpi]
      _ = (-η * (h / e) * (n : ℝ)) / (2 * π) := by rw [h1]
      _ = -(η * (h / (2 * π)) / e) * (n : ℝ) := by field_simp [hpi, he]
  · rw [reducedPlanckConst_def, magneticFluxQuantum_def]
    ring

/-- Bohr–Landau circular cyclotron radius $r_n = \sqrt{\frac{\hbar}{e B}} \sqrt{n}$ derived
from angular momentum quantization $m v r = n \hbar$ and centripetal Lorentz balance
$m v^2 / r = e v B$ for positive physical parameters $m, v, r, e, B, \hbar > 0$ (Eqs. (21)–(23)). -/
theorem bohrLandauOrbitRadius {m v r e B ℏ : ℝ}
    (hm : 0 < m) (hv : 0 < v) (hr : 0 < r) (he : 0 < e) (hB : 0 < B) (hℏ : 0 < ℏ) (n : ℕ)
    (hAngMom : m * v * r = (n : ℝ) * ℏ)
    (hLorentz : m * v ^ 2 / r = e * v * B) :
    r = Real.sqrt (ℏ / (e * B)) * Real.sqrt (n : ℝ) := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hv_ne : v ≠ 0 := hv.ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have heB_ne : e * B ≠ 0 := (mul_pos he hB).ne'
  have hmv : m * v = e * B * r := by
    have h1 : m * v ^ 2 = e * v * B * r := (div_eq_iff hr_ne).mp hLorentz
    have h2 : v * (m * v) = v * (e * B * r) := by
      linarith [(show v * (m * v) = m * v ^ 2 by ring),
        (show v * (e * B * r) = e * v * B * r by ring)]
    exact mul_left_cancel₀ hv_ne h2
  have hr_sq : r ^ 2 = (ℏ / (e * B)) * (n : ℝ) := by
    have h1 : (e * B * r) * r = (n : ℝ) * ℏ := by rw [← hmv]; exact hAngMom
    calc
      r ^ 2 = ((e * B * r) * r) / (e * B) := by field_simp [heB_ne]
      _ = ((n : ℝ) * ℏ) / (e * B) := by rw [h1]
      _ = (ℏ / (e * B)) * (n : ℝ) := by ring
  calc
    r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
    _ = Real.sqrt ((ℏ / (e * B)) * (n : ℝ)) := by rw [hr_sq]
    _ = Real.sqrt (ℏ / (e * B)) * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (div_nonneg hℏ.le (mul_pos he hB).le) (n : ℝ)

/-- Symmetric-gauge flux-quantization radius relation: enclosing $n$ flux quanta
$|e| \oint_{C_r} \mathbf{A}_{\mathrm{sym}} \cdot d\mathbf{s} = n h$ in the symmetric gauge
$\nabla \times \mathbf{A}_{\mathrm{sym}} = (0, 0, B)$ gives
$r = \sqrt{\frac{2\hbar}{e B}} \sqrt{n}$ (Eqs. (16)–(17), (23)). -/
theorem bohrLandauRadius_of_symmetricGaugeFluxQuantization {r e B h : ℝ}
    (hr : 0 < r) (he : 0 < e) (hB : 0 < B) (hh : 0 < h) (n : ℕ)
    (hFlux : e * circleLineIntegral (symmetricGaugeVectorPotential B) r = (n : ℝ) * h) :
    r = Real.sqrt (2 * reducedPlanckConst h / (e * B)) * Real.sqrt (n : ℝ) := by
  rw [circleLineIntegral_symmetricGaugeVectorPotential] at hFlux
  have hpi : π ≠ 0 := pi_ne_zero
  have heB : e * B ≠ 0 := (mul_pos he hB).ne'
  have hr_sq : r ^ 2 = (2 * reducedPlanckConst h / (e * B)) * (n : ℝ) := by
    rw [reducedPlanckConst_def]
    calc
      r ^ 2 = (e * (π * r ^ 2 * B)) / (e * B * π) := by field_simp [heB, hpi]
      _ = ((n : ℝ) * h) / (e * B * π) := by rw [hFlux]
      _ = (2 * (h / (2 * π)) / (e * B)) * (n : ℝ) := by field_simp [heB, hpi]
  calc
    r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
    _ = Real.sqrt ((2 * reducedPlanckConst h / (e * B)) * (n : ℝ)) := by rw [hr_sq]
    _ = Real.sqrt (2 * reducedPlanckConst h / (e * B)) * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul
        (div_nonneg (mul_nonneg zero_le_two (div_nonneg hh.le (by positivity)))
          (mul_pos he hB).le)
        (n : ℝ)

/-- Quantized thermal vortex current density $J'_{\perp n} = -\frac{\eta \hbar}{e r_0} \sqrt{n}$
obtained by combining the quantized current-radius product $(J'_{\perp n} r_n) =
-\frac{\eta \hbar}{e} n$ with the Bohr–Landau radius scaling $r_n = r_0 \sqrt{n}$ for
$r_0 > 0$ and $n \ge 1$ (Eqs. (24)–(25)). -/
theorem quantizedThermalCurrentDensity {J'perp_n r_n r₀ η ℏ e : ℝ}
    (hr₀ : 0 < r₀) (he : e ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hProd : J'perp_n * r_n = -(η * ℏ / e) * (n : ℝ))
    (hRad : r_n = r₀ * Real.sqrt (n : ℝ)) :
    J'perp_n = -(η * ℏ / (e * r₀)) * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_pos.ne'
  have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have h1 : J'perp_n * (r₀ * Real.sqrt (n : ℝ)) =
      (-(η * ℏ / (e * r₀)) * Real.sqrt (n : ℝ)) * (r₀ * Real.sqrt (n : ℝ)) := by
    conv_lhs => rw [← hRad, hProd]
    calc
      -(η * ℏ / e) * (n : ℝ) =
          -(η * ℏ / e) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
      _ = (-(η * ℏ / (e * r₀)) * Real.sqrt (n : ℝ)) * (r₀ * Real.sqrt (n : ℝ)) := by
        field_simp [he, hr₀_ne]
  exact mul_right_cancel₀ (mul_ne_zero hr₀_ne hsqrt_ne) h1

/-- Quantum thermal Hall characteristic length scale
$\lambda_{\mathrm{tha}} = \sqrt{\frac{h}{e B} \frac{\kappa_{xy}}{\kappa_{xx}}}$ (Eq. (26)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def characteristicThermalHallLength (h e B κxx κxy : ℝ) : ℝ :=
  Real.sqrt ((h / (e * B)) * (κxy / κxx))

/-- Unfolding lemma for `characteristicThermalHallLength`. -/
lemma characteristicThermalHallLength_def (h e B κxx κxy : ℝ) :
    characteristicThermalHallLength h e B κxx κxy =
      Real.sqrt ((h / (e * B)) * (κxy / κxx)) := rfl

/-- Quantized thermal vortex current density evaluated at the exact equality
$r_0 = \lambda_{\mathrm{tha}} = \sqrt{\frac{h}{e B} \frac{\kappa_{xy}}{\kappa_{xx}}}$
(replacing the paper's informal scaling $r_0 \sim \lambda_{\mathrm{tha}}$ of Eq. (27) with
equality), yielding the algebraically exact prefactor $-\frac{\eta}{2\pi}$ in
$J'_{\perp n} = -\frac{\eta}{2\pi} \sqrt{\frac{h B}{e} \frac{\kappa_{xx}}{\kappa_{xy}}}
\sqrt{n}$ whereas printed Eq. (28) writes $\sim$ and omits $(2\pi)^{-1}$ (Eqs. (26)–(28)). -/
theorem quantizedThermalCurrentDensity_of_characteristicLength
    {J'perp_n r_n η h e B κxx κxy : ℝ}
    (hh : 0 < h) (he : 0 < e) (hB : 0 < B) (hκxx : 0 < κxx) (hκxy : 0 < κxy)
    {n : ℕ} (hn : 1 ≤ n)
    (hProd : J'perp_n * r_n = -(η * reducedPlanckConst h / e) * (n : ℝ))
    (hRad : r_n = characteristicThermalHallLength h e B κxx κxy * Real.sqrt (n : ℝ)) :
    J'perp_n = -(η / (2 * π)) * Real.sqrt ((h * B / e) * (κxx / κxy)) * Real.sqrt (n : ℝ) := by
  have hr₀_pos : 0 < characteristicThermalHallLength h e B κxx κxy := by
    rw [characteristicThermalHallLength_def]
    exact Real.sqrt_pos.mpr (mul_pos (div_pos hh (mul_pos he hB)) (div_pos hκxy hκxx))
  have hbase := quantizedThermalCurrentDensity hr₀_pos he.ne' hn hProd hRad
  rw [hbase, characteristicThermalHallLength_def, reducedPlanckConst_def]
  have ha_nonneg : 0 ≤ (h / (e * B)) * (κxy / κxx) :=
    mul_nonneg (div_nonneg hh.le (mul_pos he hB).le) (div_nonneg hκxy.le hκxx.le)
  have hb_nonneg : 0 ≤ (h * B / e) * (κxx / κxy) :=
    mul_nonneg (div_nonneg (mul_pos hh hB).le he.le) (div_nonneg hκxx.le hκxy.le)
  have hprod_sqrt :
      Real.sqrt ((h / (e * B)) * (κxy / κxx)) * Real.sqrt ((h * B / e) * (κxx / κxy)) =
        h / e := by
    rw [← Real.sqrt_mul ha_nonneg]
    have hinside : ((h / (e * B)) * (κxy / κxx)) * ((h * B / e) * (κxx / κxy)) =
        (h / e) ^ 2 := by
      field_simp [he.ne', hB.ne', hκxx.ne', hκxy.ne']
    rw [hinside, Real.sqrt_sq (div_nonneg hh.le he.le)]
  have hr₀_ne : Real.sqrt ((h / (e * B)) * (κxy / κxx)) ≠ 0 := hr₀_pos.ne'
  have hpi_ne : (2 * π) ≠ 0 := mul_ne_zero two_ne_zero pi_ne_zero
  have hcoeff : η * (h / (2 * π)) / (e * Real.sqrt ((h / (e * B)) * (κxy / κxx))) =
      (η / (2 * π)) * Real.sqrt ((h * B / e) * (κxx / κxy)) := by
    apply mul_right_cancel₀ hr₀_ne
    calc
      (η * (h / (2 * π)) / (e * Real.sqrt ((h / (e * B)) * (κxy / κxx)))) *
          Real.sqrt ((h / (e * B)) * (κxy / κxx)) =
          (η / (2 * π)) * (h / e) := by
        field_simp [he.ne', hpi_ne, hr₀_ne]
      _ = (η / (2 * π)) *
            (Real.sqrt ((h / (e * B)) * (κxy / κxx)) *
              Real.sqrt ((h * B / e) * (κxx / κxy))) := by
        rw [hprod_sqrt]
      _ = ((η / (2 * π)) * Real.sqrt ((h * B / e) * (κxx / κxy))) *
            Real.sqrt ((h / (e * B)) * (κxy / κxx)) := by ring
  rw [hcoeff]
  ring

/-- Scaling form of the quantized thermal vortex current density for any proportionality factor
$r_0 = c \, \lambda_{\mathrm{tha}}$ ($c > 0$) representing Eq. (27)'s scaling relation
$r_0 \sim \lambda_{\mathrm{tha}}$, yielding
$J'_{\perp n} = -\frac{\eta}{2\pi c} \sqrt{\frac{h B}{e} \frac{\kappa_{xx}}{\kappa_{xy}}} \sqrt{n}$
(Eqs. (26)–(28)). Setting $c = 1$ recovers `quantizedThermalCurrentDensity_of_characteristicLength`,
while $c = (2\pi)^{-1}$ yields the printed scaling prefactor $-\eta$. -/
theorem quantizedThermalCurrentDensity_of_proportionalLength
    {J'perp_n r_n c η h e B κxx κxy : ℝ}
    (hc : 0 < c) (hh : 0 < h) (he : 0 < e) (hB : 0 < B) (hκxx : 0 < κxx) (hκxy : 0 < κxy)
    {n : ℕ} (hn : 1 ≤ n)
    (hProd : J'perp_n * r_n = -(η * reducedPlanckConst h / e) * (n : ℝ))
    (hRad : r_n = (c * characteristicThermalHallLength h e B κxx κxy) * Real.sqrt (n : ℝ)) :
    J'perp_n =
      -(η / (2 * π * c)) * Real.sqrt ((h * B / e) * (κxx / κxy)) * Real.sqrt (n : ℝ) := by
  have h1 :
      c * J'perp_n =
        -(η / (2 * π)) * Real.sqrt ((h * B / e) * (κxx / κxy)) * Real.sqrt (n : ℝ) := by
    refine quantizedThermalCurrentDensity_of_characteristicLength
      (r_n := characteristicThermalHallLength h e B κxx κxy * Real.sqrt (n : ℝ))
      hh he hB hκxx hκxy hn ?_ rfl
    calc
      c * J'perp_n * (characteristicThermalHallLength h e B κxx κxy * Real.sqrt (n : ℝ)) =
          J'perp_n * ((c * characteristicThermalHallLength h e B κxx κxy) * Real.sqrt (n : ℝ)) := by
        ring
      _ = J'perp_n * r_n := by rw [hRad]
      _ = -(η * reducedPlanckConst h / e) * (n : ℝ) := hProd
  have hc_ne : c ≠ 0 := hc.ne'
  calc
    J'perp_n = (c * J'perp_n) / c := by rw [mul_div_cancel_left₀ _ hc_ne]
    _ = (-(η / (2 * π)) * Real.sqrt ((h * B / e) * (κxx / κxy)) * Real.sqrt (n : ℝ)) / c := by
      rw [h1]
    _ = -(η / (2 * π * c)) * Real.sqrt ((h * B / e) * (κxx / κxy)) * Real.sqrt (n : ℝ) := by
      ring

/-- Intended-domain joint non-vacuity witness: exhibits a concrete non-degenerate physical
configuration with positive magnetic field, heat flux, temperature, conductivities, and Planck
constant in which the homogeneous out-of-plane field $\mathbf{B} = (0, 0, B_0)$, the
vector-potential couplings $\nabla \times \mathbf{A} = \mathbf{B}$ and
$\mathbf{J}'_\perp = \eta \mathbf{A}$ (Eq. (16)), classical thermal Hall deflection,
divergence-free thermal and entropy currents, Sommerfeld flux quantization at radius
$r = \lambda_{\mathrm{tha}}$ (with nonzero winding integer $n = -1$ under counterclockwise contour
orientation and $B_0 > 0$), and quantized thermion current circulation simultaneously hold with
nonzero observables. -/
theorem exists_joint_quantized_thermal_vortex_realization :
    ∃ (B₀ J₀ ε κ T₀ h e η κxx κxy : ℝ) (n : ℤ) (Bvec : Euclid3) (T : Euclid3 → ℝ)
      (A J'perp : Euclid3 → Euclid3),
      0 < B₀ ∧ 0 < J₀ ∧ 0 < ε ∧ 0 < κ ∧ 0 < T₀ ∧ 0 < h ∧ 0 < e ∧ 0 < η ∧
      0 < κxx ∧ 0 < κxy ∧ n ≠ 0 ∧
      Bvec = WithLp.toLp 2 ![0, 0, B₀] ∧
      (∀ x : Euclid3, curlReal A x = Bvec) ∧
      (∀ x : Euclid3, J'perp x = η • A x) ∧
      thermalHallDeflectionRate ε Bvec (fourierHeatFlux κ T 0) ≠ 0 ∧
      divReal (fun y ↦ thermalHallDeflectionRate ε Bvec (fourierHeatFlux κ T y)) 0 = 0 ∧
      divReal (fun y ↦ transverseEntropyCurrent T₀ (J'perp y)) 0 = 0 ∧
      -e * circleLineIntegral A (characteristicThermalHallLength h e B₀ κxx κxy) =
        (n : ℝ) * h ∧
      circleLineIntegral J'perp (characteristicThermalHallLength h e B₀ κxx κxy) =
        -η * magneticFluxQuantum h e * (n : ℝ) ∧
      circleLineIntegral J'perp (characteristicThermalHallLength h e B₀ κxx κxy) ≠ 0 := by
  let B₀ : ℝ := 2
  let J₀ : ℝ := 3
  let ε : ℝ := 1 / 2
  let κ : ℝ := 4
  let T₀ : ℝ := 5
  let h : ℝ := 6
  let e : ℝ := 1
  let η : ℝ := 1
  let κxx : ℝ := π
  let κxy : ℝ := 1
  let n : ℤ := -1
  let r₁ : ℝ := characteristicThermalHallLength h e B₀ κxx κxy
  let Bvec : Euclid3 := WithLp.toLp 2 ![0, 0, B₀]
  let T : Euclid3 → ℝ := fun x ↦ T₀ + (J₀ / κ) * x 0
  let A : Euclid3 → Euclid3 := symmetricGaugeVectorPotential B₀
  let J'perp : Euclid3 → Euclid3 := fun x ↦ η • A x
  have hr₁_sq : r₁ ^ 2 = (h / (e * B₀)) * (κxy / κxx) := by
    rw [show r₁ = characteristicThermalHallLength h e B₀ κxx κxy from rfl,
      characteristicThermalHallLength_def]
    exact Real.sq_sqrt (by positivity)
  have hT_c2 : ContDiff ℝ 2 T := by
    have hx0 : ContDiff ℝ 2 (fun x : Euclid3 ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    exact contDiff_const.add (contDiff_const.mul hx0)
  have hgradT0 : gradReal T 0 = WithLp.toLp 2 ![J₀ / κ, 0, 0] := by
    have hd : HasFDerivAt T
        ((J₀ / κ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousLinearMap) 0 := by
      have h1 : HasFDerivAt (fun x : Euclid3 ↦ T₀ + (J₀ / κ) * x 0)
          (0 + (J₀ / κ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousLinearMap) 0 :=
        (hasFDerivAt_const T₀ (0 : Euclid3)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (J₀ / κ))
      rwa [zero_add] at h1
    ext j
    fin_cases j <;> dsimp
    · rw [hd.fderiv]
      simp [EuclideanSpace.proj]
    · rw [hd.fderiv]
      simp [EuclideanSpace.proj]
    · rw [hd.fderiv]
      simp [EuclideanSpace.proj]
  have hflux0 : fourierHeatFlux κ T 0 = WithLp.toLp 2 ![J₀, 0, 0] := by
    rw [fourierHeatFlux_def, hgradT0]
    ext j
    fin_cases j <;> simp [κ, J₀]
    norm_num
  have hA_diff : DifferentiableAt ℝ A 0 := by
    have hd0 : DifferentiableAt ℝ (fun y : Euclid3 ↦ -(B₀ / 2) * y 1) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt).const_mul (-(B₀ / 2))
    have hd1 : DifferentiableAt ℝ (fun y : Euclid3 ↦ (B₀ / 2) * y 0) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt).const_mul (B₀ / 2)
    have hd2 : DifferentiableAt ℝ (fun _ : Euclid3 ↦ (0 : ℝ)) 0 := differentiableAt_const 0
    have hpi : DifferentiableAt ℝ (fun y : Euclid3 ↦ (A y).ofLp) 0 := by
      rw [differentiableAt_pi]
      intro j
      fin_cases j <;> dsimp [A, symmetricGaugeVectorPotential]
      · exact hd0
      · exact hd1
      · exact hd2
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp
      0 hpi
  have hA_circ : circleLineIntegral A r₁ = magneticFluxQuantum h e := by
    rw [show A = symmetricGaugeVectorPotential B₀ from rfl,
      circleLineIntegral_symmetricGaugeVectorPotential, hr₁_sq, magneticFluxQuantum_def]
    have hpi_ne : π ≠ 0 := pi_ne_zero
    dsimp [B₀, h, e, κxx, κxy]
    field_simp [hpi_ne]
  have hcirc_J : circleLineIntegral J'perp r₁ = -η * magneticFluxQuantum h e * (n : ℝ) := by
    rw [show J'perp = fun x ↦ η • A x from rfl, circleLineIntegral_smul, hA_circ]
    dsimp [n]
    ring
  refine ⟨B₀, J₀, ε, κ, T₀, h, e, η, κxx, κxy, n, Bvec, T, A, J'perp,
    by norm_num [B₀], by norm_num [J₀], by norm_num [ε], by norm_num [κ],
    by norm_num [T₀], by norm_num [h], by norm_num [e], by norm_num [η],
    Real.pi_pos, by norm_num [κxy], by decide, rfl,
    fun x ↦ curlReal_symmetricGaugeVectorPotential B₀ x, fun _ ↦ rfl,
    ?_, ?_, ?_, ?_, hcirc_J, ?_⟩
  · rw [hflux0, thermalHallDeflectionRate_axis_aligned]
    intro heq
    have h1 := congr_arg (fun v : Euclid3 ↦ v 1) heq
    simp [ε, B₀, J₀] at h1
  · exact divReal_deflectedCurrent_eq_zero ε κ Bvec hT_c2.contDiffAt
  · exact divReal_entropyCurrent_eq_zero T₀ (hA_diff.const_smul η)
      (by
        rw [show J'perp = fun x ↦ η • A x from rfl, divReal_const_smul η hA_diff,
          divReal_symmetricGaugeVectorPotential, mul_zero])
  · rw [hA_circ, magneticFluxQuantum_def]
    dsimp [e, h, n]
    ring
  · rw [hcirc_J, magneticFluxQuantum_def]
    dsimp [η, h, e, n]
    norm_num

end Papers.arxiv_2605_24158
