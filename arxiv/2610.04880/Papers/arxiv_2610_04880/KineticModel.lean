module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Zeng and Wei Su, "A general synthetic
   iterative scheme with high-order spatial discretization for rarefied gas mixture flows",
   arXiv:2610.04880, https://arxiv.org/abs/2610.04880. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, analyses, and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_04880/README.md.
-/

public import Papers.arxiv_2610_04880.KineticMoments

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Li Kinetic Model for Binary Monatomic Gas Mixtures

Formalization of Section 2.1 (`Li kinetic model`) of Jianan Zeng and Wei Su, *A general synthetic
iterative scheme with high-order spatial discretization for rarefied gas mixture flows*
(`arXiv:2610.04880`). Molecular velocity is modeled on 3D Euclidean space
`EuclideanSpace ℝ (Fin 3)` with Lebesgue measure `MeasureTheory.volume`, and second-order tensor
moments are represented as `Matrix (Fin 3) (Fin 3) ℝ`. The 3D Maxwellian and Li reference
distribution Gaussian moment theorems are imported and re-exported from
`Papers.arxiv-2610.04880.KineticMoments`.

## Main declarations

* **Scales, Knudsen number, viscosity (`\eqref{eq:Kn_define}`)**: `refVelocityScale`,
  `refTimeScale`, `speciesKnudsenNumber`,
  `powerLawViscosity`, `powerLawViscosity_maxwell`,
  `powerLawViscosity_hardSphere`.
* **Species moments (`\eqref{eq:getmoment}`)**: `vecOuterProduct`,
  `speciesMassDensity`, `speciesNumberDensity`,
  `speciesVelocity`, `peculiarVelocity`,
  `speciesTemperature`, `speciesPressureTensor`,
  `speciesPressure`, `speciesDeviatoricStress`,
  `speciesHeatFlux`, `speciesTotalEnergy`,
  `speciesTotalEnergy_eq`, `trace_speciesDeviatoricStress_eq_zero`.
* **Mixture moments (`\eqref{eq:mixture-moments}`)**: `mixtureNumberDensity`,
  `mixtureMassDensity`, `mixtureVelocity`,
  `diffusionVelocity`, `mixtureTemperature`,
  `mixturePressureTensor`, `mixtureHeatFlux`,
  `sum_smul_diffusionVelocity_eq_zero`,
  `mixtureTemperature_eq_integral`,
  `mixturePressureTensor_eq_integral`, `mixtureHeatFlux_eq_integral`.
* **Relaxation, collision, and conservation (`\eqref{eq:generalModel}`,
  `\eqref{reference distribution function}`)**: `selfRelaxationTime`,
  `crossRelaxationTime`, `liCollisionOperator`,
  `selfCollision_conservation`.
* **Auxiliary states & symmetries (`\eqref{eq:aux_para_intra}`, `\eqref{eq:aux_para_inter}`,
  `\eqref{eq:aux_heatflux}`)**: `liParamA`, `liParamB`,
  `liParamC`, `liParamD`, `liX`, `liY`,
  `liAuxVelocity`, `liAuxTemperature`, `liDufourGamma`,
  `liCrossHeatFlux`, `liAuxSelfHeatFlux`,
  `liAuxHeatFlux`, `liParamA_symm`, `liParamB_skew`,
  `liParamC_symm`, `liParamD_skew`, `liX_skew`,
  `liY_skew`, `liDufourGamma_skew`.
* **Non-vacuity witness**: `maxwellBinaryMixture_witness`.

## Source correspondence

* `2_kinetic.tex`: Section 2.1 (`\eqref{eq:Kn_define}`,
  `\eqref{eq:getmoment}`, `\eqref{eq:mixture-moments}`, `\eqref{eq:generalModel}`,
  `\eqref{reference distribution function}`, `\eqref{eq:aux_para_intra}`,
  `\eqref{eq:aux_para_inter}`, `\eqref{eq:aux_heatflux}`, and transport-parameter symmetries).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_04880

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped Matrix Nat

section ReferenceScalesAndKnudsen

/-- Reference thermal velocity scale `v₀ = √(k_B * T₀ / m₀)`. -/
def refVelocityScale (kB T₀ m₀ : ℝ) : ℝ := √(kB * T₀ / m₀)

theorem refVelocityScale_def (kB T₀ m₀ : ℝ) :
    refVelocityScale kB T₀ m₀ = √(kB * T₀ / m₀) := rfl

/-- `refVelocityScale` is strictly positive when `k_B`, `T₀`, and `m₀` are positive. -/
theorem refVelocityScale_pos {kB T₀ m₀ : ℝ} (hkB : 0 < kB) (hT : 0 < T₀) (hm : 0 < m₀) :
    0 < refVelocityScale kB T₀ m₀ := Real.sqrt_pos.mpr (by positivity)

/-- Square of `refVelocityScale` for nonnegative `k_B`, `T₀` and positive `m₀`. -/
theorem refVelocityScale_sq {kB T₀ m₀ : ℝ} (hkB : 0 ≤ kB) (hT : 0 ≤ T₀) (hm : 0 < m₀) :
    refVelocityScale kB T₀ m₀ ^ 2 = kB * T₀ / m₀ := Real.sq_sqrt (by positivity)

/-- Reference time scale `t₀ = L₀ / v₀` with `v₀ = refVelocityScale kB T₀ m₀`. -/
def refTimeScale (L₀ kB T₀ m₀ : ℝ) : ℝ := L₀ / refVelocityScale kB T₀ m₀

theorem refTimeScale_def (L₀ kB T₀ m₀ : ℝ) :
    refTimeScale L₀ kB T₀ m₀ = L₀ / refVelocityScale kB T₀ m₀ := rfl

/-- `refTimeScale` is strictly positive when `L₀`, `k_B`, `T₀`, and `m₀` are positive. -/
theorem refTimeScale_pos {L₀ kB T₀ m₀ : ℝ} (hL : 0 < L₀) (hkB : 0 < kB) (hT : 0 < T₀)
    (hm : 0 < m₀) : 0 < refTimeScale L₀ kB T₀ m₀ :=
  div_pos hL (refVelocityScale_pos hkB hT hm)

/-- Species Knudsen number `Kn_s = (μ_s(T₀) / (n₀ * L₀)) * √(π / (2 * m_s * k_B * T₀))`. -/
def speciesKnudsenNumber (μ₀ n₀ L₀ m kB T₀ : ℝ) : ℝ :=
  μ₀ / (n₀ * L₀) * √(Real.pi / (2 * m * kB * T₀))

theorem speciesKnudsenNumber_def (μ₀ n₀ L₀ m kB T₀ : ℝ) :
    speciesKnudsenNumber μ₀ n₀ L₀ m kB T₀ = μ₀ / (n₀ * L₀) * √(Real.pi / (2 * m * kB * T₀)) :=
  rfl

/-- `speciesKnudsenNumber` is strictly positive for positive dimensional reference quantities. -/
theorem speciesKnudsenNumber_pos {μ₀ n₀ L₀ m kB T₀ : ℝ} (hμ : 0 < μ₀) (hn : 0 < n₀)
    (hL : 0 < L₀) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T₀) :
    0 < speciesKnudsenNumber μ₀ n₀ L₀ m kB T₀ := by
  rw [speciesKnudsenNumber_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Power-law viscosity `μ_s(T_s) = μ_s(T₀) * (T_s / T₀) ^ ω_s`. -/
def powerLawViscosity (μ₀ T₀ T ω : ℝ) : ℝ := μ₀ * (T / T₀) ^ ω

theorem powerLawViscosity_def (μ₀ T₀ T ω : ℝ) :
    powerLawViscosity μ₀ T₀ T ω = μ₀ * (T / T₀) ^ ω := rfl

/-- `powerLawViscosity` is strictly positive for positive `μ₀`, `T₀`, and `T`. -/
theorem powerLawViscosity_pos {μ₀ T₀ T : ℝ} (hμ : 0 < μ₀) (hT₀ : 0 < T₀) (hT : 0 < T) (ω : ℝ) :
    0 < powerLawViscosity μ₀ T₀ T ω :=
  mul_pos hμ (Real.rpow_pos_of_pos (div_pos hT hT₀) ω)

/-- At the reference temperature `T₀ > 0`, `powerLawViscosity` recovers `μ₀`. -/
theorem powerLawViscosity_ref (μ₀ : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) (ω : ℝ) :
    powerLawViscosity μ₀ T₀ T₀ ω = μ₀ := by
  rw [powerLawViscosity_def, div_self hT₀.ne', Real.one_rpow, mul_one]

/-- Maxwell-molecule (`ω = 1`) specialization: `μ(T) = μ₀ * (T / T₀)`. -/
theorem powerLawViscosity_maxwell (μ₀ T₀ T : ℝ) :
    powerLawViscosity μ₀ T₀ T 1 = μ₀ * (T / T₀) := by rw [powerLawViscosity_def, Real.rpow_one]

/-- Hard-sphere (`ω = 1 / 2`) specialization for `0 ≤ T` and `0 < T₀`:
`μ(T) = μ₀ * √(T / T₀)`. -/
theorem powerLawViscosity_hardSphere (μ₀ : ℝ) {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 ≤ T) :
    powerLawViscosity μ₀ T₀ T (1 / 2) = μ₀ * √(T / T₀) := by
  have hnonneg : 0 ≤ T / T₀ := div_nonneg hT hT₀.le
  rw [powerLawViscosity_def, Real.sqrt_eq_rpow]

end ReferenceScalesAndKnudsen

section SpeciesMoments

/-- Outer product `u ⊗ v` of two 3D velocity vectors as a `3 × 3` real matrix. -/
def vecOuterProduct (u v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ u i * v j

theorem vecOuterProduct_def (u v : EuclideanSpace ℝ (Fin 3)) :
    vecOuterProduct u v = Matrix.of fun i j ↦ u i * v j := rfl

@[simp, grind =]
theorem vecOuterProduct_apply (u v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    vecOuterProduct u v i j = u i * v j := rfl

/-- Transposing `vecOuterProduct u v` swaps the two vectors. -/
theorem vecOuterProduct_transpose (u v : EuclideanSpace ℝ (Fin 3)) :
    (vecOuterProduct u v)ᵀ = vecOuterProduct v u := by ext i j; simp [mul_comm]

/-- Self outer product `u ⊗ u` is symmetric (Hermitian). -/
theorem vecOuterProduct_self_isHermitian (u : EuclideanSpace ℝ (Fin 3)) :
    (vecOuterProduct u u).IsHermitian := by ext i j; simp [mul_comm]

/-- Trace of the outer product `u ⊗ v` equals the inner product `⟪u, v⟫`. -/
theorem trace_vecOuterProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (vecOuterProduct u v) = inner ℝ u v := by
  simp only [Matrix.trace, Matrix.diag_apply, vecOuterProduct_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

@[simp, grind =]
theorem trace_vecOuterProduct_self (u : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (vecOuterProduct u u) = ‖u‖ ^ 2 := by
  rw [trace_vecOuterProduct, real_inner_self_eq_norm_sq]

/-- Species mass density `ρ_s = ∫ f_s(ξ) dξ`. -/
def speciesMassDensity (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ := ∫ ξ, f ξ

theorem speciesMassDensity_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    speciesMassDensity f = ∫ ξ, f ξ := rfl

/-- Species number density `n_s = ρ_s / m_s`. -/
def speciesNumberDensity (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  speciesMassDensity f / m

theorem speciesNumberDensity_def (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    speciesNumberDensity m f = speciesMassDensity f / m := rfl

/-- Species bulk velocity `u_s = ρ_s⁻¹ • ∫ f_s(ξ) • ξ dξ`. -/
def speciesVelocity (f : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (speciesMassDensity f)⁻¹ • ∫ ξ, f ξ • ξ

theorem speciesVelocity_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    speciesVelocity f = (speciesMassDensity f)⁻¹ • ∫ ξ, f ξ • ξ := rfl

/-- Momentum relation `ρ_s • u_s = ∫ f_s(ξ) • ξ dξ` when `ρ_s ≠ 0`. -/
theorem speciesMassDensity_smul_speciesVelocity {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : speciesMassDensity f ≠ 0) :
    speciesMassDensity f • speciesVelocity f = ∫ ξ, f ξ • ξ := by
  rw [speciesVelocity_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Species peculiar velocity `c_s(ξ) = ξ - u_s`. -/
def peculiarVelocity (f : EuclideanSpace ℝ (Fin 3) → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ξ - speciesVelocity f

theorem peculiarVelocity_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    peculiarVelocity f ξ = ξ - speciesVelocity f := rfl

private lemma integral_add_three_km {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f₁ f₂ f₃ : Ω → E}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x) ∂μ = ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ := by
  have h12 : ∫ x, (f₁ x + f₂ x) ∂μ = ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ := integral_add h₁ h₂
  rw [show (fun x ↦ f₁ x + f₂ x + f₃ x) = fun x ↦ (f₁ + f₂) x + f₃ x from rfl,
    integral_add (h₁.add h₂) h₃,
    show (fun a ↦ (f₁ + f₂) a) = fun a ↦ f₁ a + f₂ a from rfl, h12]

private lemma integrable_smul_peculiarVelocity {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f) (hfu : Integrable (fun ξ ↦ f ξ • ξ)) :
    Integrable (fun ξ ↦ f ξ • peculiarVelocity f ξ) := by
  have heq : (fun ξ ↦ f ξ • peculiarVelocity f ξ) =
      fun ξ ↦ f ξ • ξ - f ξ • speciesVelocity f := by
    funext ξ; simp [peculiarVelocity_def, smul_sub]
  rw [heq]; exact hfu.sub (hf.smul_const _)

/-- First peculiar velocity moment vanishes: `∫ f_s(ξ) • c_s(ξ) dξ = 0`. -/
theorem integral_smul_peculiarVelocity_eq_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : speciesMassDensity f ≠ 0) (hf : Integrable f)
    (hfu : Integrable (fun ξ ↦ f ξ • ξ)) :
    ∫ ξ, f ξ • peculiarVelocity f ξ = 0 := by
  have hsub : (fun ξ ↦ f ξ • peculiarVelocity f ξ) =
      fun ξ ↦ f ξ • ξ - f ξ • speciesVelocity f := by
    funext ξ; simp [peculiarVelocity_def, smul_sub]
  rw [hsub, integral_sub hfu (hf.smul_const _), integral_smul_const,
    ← speciesMassDensity_def, speciesMassDensity_smul_speciesVelocity hρ, sub_self]

/-- Species temperature `T_s` satisfying `(3 / 2) * n_s * T_s = ∫ (1 / 2) * ‖c_s‖^2 * f_s dξ`. -/
def speciesTemperature (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (2 / (3 * speciesNumberDensity m f)) * ∫ ξ, (1 / 2) * ‖peculiarVelocity f ξ‖ ^ 2 * f ξ

theorem speciesTemperature_def (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    speciesTemperature m f =
      (2 / (3 * speciesNumberDensity m f)) * ∫ ξ, (1 / 2) * ‖peculiarVelocity f ξ‖ ^ 2 * f ξ :=
  rfl

/-- Energy-moment identity `(3 / 2) * n_s * T_s = ∫ (1 / 2) * ‖c_s‖^2 * f_s dξ` for `m ≠ 0` and
`ρ_s ≠ 0`. -/
theorem three_halves_mul_speciesNumberDensity_mul_speciesTemperature {m : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hm : m ≠ 0) (hρ : speciesMassDensity f ≠ 0) :
    3 / 2 * speciesNumberDensity m f * speciesTemperature m f =
      ∫ ξ, (1 / 2) * ‖peculiarVelocity f ξ‖ ^ 2 * f ξ := by
  have hn : speciesNumberDensity m f ≠ 0 := by
    rw [speciesNumberDensity_def]; exact div_ne_zero hρ hm
  rw [speciesTemperature_def]; field_simp

/-- Unfactored temperature formula `T_s = (∫ ‖c_s‖^2 * f_s dξ) / (3 * n_s)`. -/
theorem speciesTemperature_eq_div {m : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : m ≠ 0) (hρ : speciesMassDensity f ≠ 0) :
    speciesTemperature m f =
      (∫ ξ, ‖peculiarVelocity f ξ‖ ^ 2 * f ξ) / (3 * speciesNumberDensity m f) := by
  have hn : speciesNumberDensity m f ≠ 0 := by
    rw [speciesNumberDensity_def]; exact div_ne_zero hρ hm
  have hhalf : ∫ ξ, (1 / 2 : ℝ) * ‖peculiarVelocity f ξ‖ ^ 2 * f ξ =
      (1 / 2) * ∫ ξ, ‖peculiarVelocity f ξ‖ ^ 2 * f ξ := by
    rw [← integral_const_mul]; congr 1; funext ξ; ring
  rw [speciesTemperature_def, hhalf]; field_simp

/-- Species pressure tensor `P_s = ∫ (c_s ⊗ c_s) f_s(ξ) dξ`. -/
def speciesPressureTensor (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∫ ξ, (peculiarVelocity f ξ i * peculiarVelocity f ξ j) * f ξ

theorem speciesPressureTensor_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    speciesPressureTensor f =
      Matrix.of fun i j ↦ ∫ ξ, (peculiarVelocity f ξ i * peculiarVelocity f ξ j) * f ξ := rfl

@[simp, grind =]
theorem speciesPressureTensor_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin 3) :
    speciesPressureTensor f i j = ∫ ξ, (peculiarVelocity f ξ i * peculiarVelocity f ξ j) * f ξ :=
  rfl

/-- `speciesPressureTensor f` is symmetric (Hermitian). -/
theorem speciesPressureTensor_isHermitian (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (speciesPressureTensor f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, speciesPressureTensor_apply]
  congr 1; funext ξ; ring

/-- Species scalar pressure `p_s = n_s * T_s`. -/
def speciesPressure (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  speciesNumberDensity m f * speciesTemperature m f

theorem speciesPressure_def (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    speciesPressure m f = speciesNumberDensity m f * speciesTemperature m f := rfl

/-- `3 * p_s = ∫ ‖c_s‖^2 * f_s(ξ) dξ` when `m ≠ 0` and `ρ_s ≠ 0`. -/
theorem three_mul_speciesPressure {m : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : m ≠ 0) (hρ : speciesMassDensity f ≠ 0) :
    3 * speciesPressure m f = ∫ ξ, ‖peculiarVelocity f ξ‖ ^ 2 * f ξ := by
  rw [speciesPressure_def, speciesTemperature_eq_div hm hρ]
  have hn : speciesNumberDensity m f ≠ 0 := by
    rw [speciesNumberDensity_def]; exact div_ne_zero hρ hm
  field_simp

/-- Species deviatoric stress tensor `σ_s = P_s - p_s * I`. -/
def speciesDeviatoricStress (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  speciesPressureTensor f - speciesPressure m f • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem speciesDeviatoricStress_def (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    speciesDeviatoricStress m f =
      speciesPressureTensor f - speciesPressure m f • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- `speciesDeviatoricStress m f` is symmetric (Hermitian). -/
theorem speciesDeviatoricStress_isHermitian (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (speciesDeviatoricStress m f).IsHermitian := by
  rw [speciesDeviatoricStress_def]
  exact (speciesPressureTensor_isHermitian f).sub
    (Matrix.isHermitian_one.smul (rfl : star (speciesPressure m f) = speciesPressure m f))

/-- Species heat flux vector `q_s = ∫ (1 / 2) * ‖c_s‖^2 * f_s(ξ) • c_s(ξ) dξ`. -/
def speciesHeatFlux (f : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ ξ, ((1 / 2) * ‖peculiarVelocity f ξ‖ ^ 2 * f ξ) • peculiarVelocity f ξ

theorem speciesHeatFlux_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    speciesHeatFlux f = ∫ ξ, ((1 / 2) * ‖peculiarVelocity f ξ‖ ^ 2 * f ξ) • peculiarVelocity f ξ :=
  rfl

/-- Species total energy density `E_s = ∫ (1 / 2) * ‖ξ‖^2 * f_s(ξ) dξ`. -/
def speciesTotalEnergy (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ ξ, (1 / 2) * ‖ξ‖ ^ 2 * f ξ

theorem speciesTotalEnergy_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    speciesTotalEnergy f = ∫ ξ, (1 / 2) * ‖ξ‖ ^ 2 * f ξ := rfl

private lemma integrable_of_norm_quad_bound {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f)
    (hfE : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ)) {g : EuclideanSpace ℝ (Fin 3) → E}
    (hg_meas : AEStronglyMeasurable g volume) (A B : ℝ)
    (hbound : ∀ ξ, ‖g ξ‖ ≤ A * (‖ξ‖ ^ 2 * |f ξ|) + B * |f ξ|) : Integrable g := by
  have h1 : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * |f ξ|) :=
    hfE.norm.congr (ae_of_all _ fun ξ ↦ by simp [Real.norm_eq_abs])
  exact ((h1.const_mul A).add (hf.norm.const_mul B)).mono' hg_meas (ae_of_all _ hbound)

private lemma norm_sub_sq_le_two_mul {u ξ : EuclideanSpace ℝ (Fin 3)} :
    ‖ξ - u‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
  have hsq : ‖ξ - u‖ ^ 2 ≤ (‖ξ‖ + ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ξ u) 2
  nlinarith [sq_nonneg (‖ξ‖ - ‖u‖)]

private lemma integrable_shift_coord_mul {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f) (hfE : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ))
    (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    Integrable (fun ξ ↦ ((ξ - u) i * (ξ - u) j) * f ξ) := by
  have hmeas : AEStronglyMeasurable (fun ξ ↦ ((ξ - u) i * (ξ - u) j) * f ξ) volume :=
    ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (ξ - u) i * (ξ - u) j)
      |>.aestronglyMeasurable).mul hf.aestronglyMeasurable
  refine integrable_of_norm_quad_bound hf hfE hmeas 2 (2 * ‖u‖ ^ 2) fun ξ ↦ ?_
  have hprod : |(ξ - u) i| * |(ξ - u) j| ≤ ‖ξ - u‖ ^ 2 := by
    simpa [sq] using mul_le_mul (PiLp.norm_apply_le (ξ - u) i) (PiLp.norm_apply_le (ξ - u) j)
      (abs_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc
    |(ξ - u) i| * |(ξ - u) j| * |f ξ| ≤ ‖ξ - u‖ ^ 2 * |f ξ| :=
      mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    _ ≤ (2 * ‖ξ‖ ^ 2 + 2 * ‖u‖ ^ 2) * |f ξ| :=
      mul_le_mul_of_nonneg_right norm_sub_sq_le_two_mul (abs_nonneg _)
    _ = 2 * (‖ξ‖ ^ 2 * |f ξ|) + 2 * ‖u‖ ^ 2 * |f ξ| := by ring

private lemma integrable_shift_norm_sq_mul {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f) (hfE : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ))
    (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun ξ ↦ (1 / 2) * ‖ξ - u‖ ^ 2 * f ξ) := by
  have hmeas : AEStronglyMeasurable (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - u‖ ^ 2 * f ξ) volume :=
    ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖ξ - u‖ ^ 2)
      |>.aestronglyMeasurable).mul hf.aestronglyMeasurable
  refine integrable_of_norm_quad_bound hf hfE hmeas 1 (‖u‖ ^ 2) fun ξ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (sq_nonneg _)]
  nlinarith [norm_sub_sq_le_two_mul (u := u) (ξ := ξ), abs_nonneg (f ξ)]

/-- Species total energy decomposition `E_s = (3 / 2) * n_s * T_s + (1 / 2) * ρ_s * ‖u_s‖^2`. -/
theorem speciesTotalEnergy_eq {m : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : 0 < m) (hρ : speciesMassDensity f ≠ 0)
    (hf : Integrable f) (hfu : Integrable (fun ξ ↦ f ξ • ξ))
    (hfE : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ)) :
    speciesTotalEnergy f =
      3 / 2 * speciesNumberDensity m f * speciesTemperature m f +
        1 / 2 * speciesMassDensity f * ‖speciesVelocity f‖ ^ 2 := by
  set u := speciesVelocity f
  have hsplit : (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * f ξ) =
      fun ξ ↦ (1 / 2 : ℝ) * ‖peculiarVelocity f ξ‖ ^ 2 * f ξ +
        inner ℝ u (f ξ • peculiarVelocity f ξ) + (1 / 2 : ℝ) * ‖u‖ ^ 2 * f ξ := by
    funext ξ
    have hnorm : ‖ξ‖ ^ 2 =
        ‖peculiarVelocity f ξ‖ ^ 2 + 2 * inner ℝ u (peculiarVelocity f ξ) + ‖u‖ ^ 2 := by
      have hadd : ξ = peculiarVelocity f ξ + u := by simp [u, peculiarVelocity_def]
      conv_lhs => rw [hadd, norm_add_sq_real, real_inner_comm]
    rw [hnorm, real_inner_smul_right]; ring
  have hpc := integrable_smul_peculiarVelocity hf hfu
  have hint1 : Integrable (fun ξ ↦ (1 / 2 : ℝ) * ‖peculiarVelocity f ξ‖ ^ 2 * f ξ) :=
    integrable_shift_norm_sq_mul hf hfE u
  have hint2 : Integrable (fun ξ ↦ inner ℝ u (f ξ • peculiarVelocity f ξ)) := hpc.const_inner u
  rw [speciesTotalEnergy_def, hsplit, integral_add_three_km hint1 hint2 (hf.const_mul _),
    integral_inner hpc, integral_smul_peculiarVelocity_eq_zero hρ hf hfu, inner_zero_right,
    add_zero, integral_const_mul, ← speciesMassDensity_def f,
    ← three_halves_mul_speciesNumberDensity_mul_speciesTemperature hm.ne' hρ]
  ring

/-- The deviatoric stress tensor `σ_s = P_s - p_s * I` is traceless (`trace σ_s = 0`). -/
theorem trace_speciesDeviatoricStress_eq_zero {m : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : 0 < m) (hρ : speciesMassDensity f ≠ 0)
    (hf : Integrable f) (hfE : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ)) :
    Matrix.trace (speciesDeviatoricStress m f) = 0 := by
  have hint : ∀ i : Fin 3,
      Integrable (fun ξ ↦ (peculiarVelocity f ξ i * peculiarVelocity f ξ i) * f ξ) :=
    fun i ↦ integrable_shift_coord_mul hf hfE (speciesVelocity f) i i
  have htrP : Matrix.trace (speciesPressureTensor f) = ∫ ξ, ‖peculiarVelocity f ξ‖ ^ 2 * f ξ := by
    simp only [Matrix.trace, Matrix.diag_apply, speciesPressureTensor_apply]
    rw [← integral_finsetSum _ (fun i _ ↦ hint i)]
    congr 1; funext ξ
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htrI : Matrix.trace (speciesPressure m f • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      3 * speciesPressure m f := by simp [Matrix.trace, Matrix.diag_apply]
  rw [speciesDeviatoricStress_def, Matrix.trace_sub, htrP, htrI,
    three_mul_speciesPressure hm.ne' hρ, sub_self]

end SpeciesMoments

section MixtureMoments

/-- Mixture number density `n = ∑ s, n_s`. -/
def mixtureNumberDensity (m : Fin 2 → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∑ s : Fin 2, speciesNumberDensity (m s) (f s)

theorem mixtureNumberDensity_def (m : Fin 2 → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) :
    mixtureNumberDensity m f = ∑ s : Fin 2, speciesNumberDensity (m s) (f s) := rfl

/-- Mixture mass density `ρ = ∑ s, ρ_s`. -/
def mixtureMassDensity (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∑ s : Fin 2, speciesMassDensity (f s)

theorem mixtureMassDensity_def (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) :
    mixtureMassDensity f = ∑ s : Fin 2, speciesMassDensity (f s) := rfl

/-- Mixture barycentric velocity `u = ρ⁻¹ • ∑ s, ρ_s • u_s`. -/
def mixtureVelocity (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (mixtureMassDensity f)⁻¹ • ∑ s : Fin 2, speciesMassDensity (f s) • speciesVelocity (f s)

theorem mixtureVelocity_def (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) :
    mixtureVelocity f =
      (mixtureMassDensity f)⁻¹ • ∑ s : Fin 2, speciesMassDensity (f s) • speciesVelocity (f s) :=
  rfl

/-- Barycentric momentum identity `ρ • u = ∑ s, ρ_s • u_s` when `ρ ≠ 0`. -/
theorem mixtureMassDensity_smul_mixtureVelocity {f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : mixtureMassDensity f ≠ 0) :
    mixtureMassDensity f • mixtureVelocity f =
      ∑ s : Fin 2, speciesMassDensity (f s) • speciesVelocity (f s) := by
  rw [mixtureVelocity_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Species diffusion velocity relative to the mixture velocity: `w_s = u_s - u`. -/
def diffusionVelocity (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) (s : Fin 2) :
    EuclideanSpace ℝ (Fin 3) :=
  speciesVelocity (f s) - mixtureVelocity f

theorem diffusionVelocity_def (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) (s : Fin 2) :
    diffusionVelocity f s = speciesVelocity (f s) - mixtureVelocity f := rfl

/-- Mass-weighted diffusion velocities sum to zero: `∑ s, ρ_s • w_s = 0` when `ρ ≠ 0`. -/
theorem sum_smul_diffusionVelocity_eq_zero {f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : mixtureMassDensity f ≠ 0) :
    ∑ s : Fin 2, speciesMassDensity (f s) • diffusionVelocity f s = 0 := by
  simp only [diffusionVelocity_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← mixtureMassDensity_def, mixtureMassDensity_smul_mixtureVelocity hρ, sub_self]

/-- Mixture temperature `T` satisfying
`(3 / 2) * n * T = ∑ s, (3 / 2) * n_s * T_s + (1 / 2) * ∑ s, ρ_s * ‖w_s‖^2`. -/
def mixtureTemperature (m : Fin 2 → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (2 / (3 * mixtureNumberDensity m f)) *
    (∑ s : Fin 2, 3 / 2 * speciesNumberDensity (m s) (f s) * speciesTemperature (m s) (f s) +
      1 / 2 * ∑ s : Fin 2, speciesMassDensity (f s) * ‖diffusionVelocity f s‖ ^ 2)

theorem mixtureTemperature_def (m : Fin 2 → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) :
    mixtureTemperature m f =
      (2 / (3 * mixtureNumberDensity m f)) *
        (∑ s : Fin 2, 3 / 2 * speciesNumberDensity (m s) (f s) * speciesTemperature (m s) (f s) +
          1 / 2 * ∑ s : Fin 2, speciesMassDensity (f s) * ‖diffusionVelocity f s‖ ^ 2) :=
  rfl

/-- Mixture internal-energy relation
`(3 / 2) * n * T = ∑ s, (3 / 2) * n_s * T_s + (1 / 2) * ∑ s, ρ_s * ‖w_s‖^2` when `n ≠ 0`. -/
theorem three_halves_mul_mixtureNumberDensity_mul_mixtureTemperature {m : Fin 2 → ℝ}
    {f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ} (hn : mixtureNumberDensity m f ≠ 0) :
    3 / 2 * mixtureNumberDensity m f * mixtureTemperature m f =
      ∑ s : Fin 2, 3 / 2 * speciesNumberDensity (m s) (f s) * speciesTemperature (m s) (f s) +
        1 / 2 * ∑ s : Fin 2, speciesMassDensity (f s) * ‖diffusionVelocity f s‖ ^ 2 := by
  rw [mixtureTemperature_def]; field_simp

/-- Mixture pressure tensor `P = ∑ s, P_s + ∑ s, ρ_s • (w_s ⊗ w_s)`. -/
def mixturePressureTensor (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ s : Fin 2, speciesPressureTensor (f s) +
    ∑ s : Fin 2, speciesMassDensity (f s) •
      vecOuterProduct (diffusionVelocity f s) (diffusionVelocity f s)

theorem mixturePressureTensor_def (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) :
    mixturePressureTensor f =
      ∑ s : Fin 2, speciesPressureTensor (f s) +
        ∑ s : Fin 2, speciesMassDensity (f s) •
          vecOuterProduct (diffusionVelocity f s) (diffusionVelocity f s) := rfl

/-- `mixturePressureTensor f` is symmetric (Hermitian). -/
theorem mixturePressureTensor_isHermitian (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) :
    (mixturePressureTensor f).IsHermitian := by
  rw [mixturePressureTensor_def]
  refine Matrix.IsHermitian.add ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun s _ ↦ speciesPressureTensor_isHermitian (f s)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun s _ ↦
      ((vecOuterProduct_self_isHermitian (diffusionVelocity f s)).smul
        (rfl : star (speciesMassDensity (f s)) = speciesMassDensity (f s))).eq

/-- Mixture heat flux vector `q = ∑ s, q_s + (3/2)•∑ s, (n_s T_s)•w_s + (1/2)•∑ s, (ρ_s ‖w_s‖²)•w_s
+ ∑ s, P_s w_s`. -/
def mixtureHeatFlux (m : Fin 2 → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ s : Fin 2, speciesHeatFlux (f s) +
    (3 / 2 : ℝ) • ∑ s : Fin 2,
      (speciesNumberDensity (m s) (f s) * speciesTemperature (m s) (f s)) • diffusionVelocity f s +
    (1 / 2 : ℝ) • ∑ s : Fin 2,
      (speciesMassDensity (f s) * ‖diffusionVelocity f s‖ ^ 2) • diffusionVelocity f s +
    ∑ s : Fin 2, (speciesPressureTensor (f s)).toEuclideanLin (diffusionVelocity f s)

theorem mixtureHeatFlux_def (m : Fin 2 → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) :
    mixtureHeatFlux m f =
      ∑ s : Fin 2, speciesHeatFlux (f s) +
        (3 / 2 : ℝ) • ∑ s : Fin 2,
          (speciesNumberDensity (m s) (f s) * speciesTemperature (m s) (f s)) •
            diffusionVelocity f s +
        (1 / 2 : ℝ) • ∑ s : Fin 2,
          (speciesMassDensity (f s) * ‖diffusionVelocity f s‖ ^ 2) • diffusionVelocity f s +
        ∑ s : Fin 2, (speciesPressureTensor (f s)).toEuclideanLin (diffusionVelocity f s) :=
  rfl

/-- Exact moment-shift identity for mixture temperature: `mixtureTemperature m f` equals the
kinetic energy moment relative to `mixtureVelocity f` normalized by `(3 / 2) * n`. -/
theorem mixtureTemperature_eq_integral {m : Fin 2 → ℝ}
    {f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : ∀ s, 0 < m s) (hρ : ∀ s, speciesMassDensity (f s) ≠ 0)
    (hn : mixtureNumberDensity m f ≠ 0)
    (hf : ∀ s, Integrable (f s)) (hfu : ∀ s, Integrable (fun ξ ↦ f s ξ • ξ))
    (hfE : ∀ s, Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f s ξ)) :
    mixtureTemperature m f =
      (2 / (3 * mixtureNumberDensity m f)) *
        ∑ s : Fin 2, ∫ ξ, (1 / 2) * ‖ξ - mixtureVelocity f‖ ^ 2 * f s ξ := by
  have hterm : ∀ s : Fin 2,
      ∫ ξ, (1 / 2) * ‖ξ - mixtureVelocity f‖ ^ 2 * f s ξ =
        3 / 2 * speciesNumberDensity (m s) (f s) * speciesTemperature (m s) (f s) +
          1 / 2 * (speciesMassDensity (f s) * ‖diffusionVelocity f s‖ ^ 2) := by
    intro s
    set c := peculiarVelocity (f s)
    set w := diffusionVelocity f s
    have hsplit : (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - mixtureVelocity f‖ ^ 2 * f s ξ) =
        fun ξ ↦ (1 / 2 : ℝ) * ‖c ξ‖ ^ 2 * f s ξ + inner ℝ w (f s ξ • c ξ) +
          (1 / 2 : ℝ) * ‖w‖ ^ 2 * f s ξ := by
      funext ξ
      have hc : ξ - mixtureVelocity f = c ξ + w := by
        simp [c, w, peculiarVelocity_def, diffusionVelocity_def]
      rw [hc, norm_add_sq_real, real_inner_smul_right, real_inner_comm w (c ξ)]; ring
    have hint1 : Integrable (fun ξ ↦ (1 / 2 : ℝ) * ‖c ξ‖ ^ 2 * f s ξ) :=
      integrable_shift_norm_sq_mul (hf s) (hfE s) (speciesVelocity (f s))
    have hpc := integrable_smul_peculiarVelocity (hf s) (hfu s)
    have hint2 : Integrable (fun ξ ↦ inner ℝ w (f s ξ • c ξ)) := hpc.const_inner w
    rw [hsplit, integral_add_three_km hint1 hint2 ((hf s).const_mul _),
      integral_inner hpc, integral_smul_peculiarVelocity_eq_zero (hρ s) (hf s) (hfu s),
      inner_zero_right, add_zero, integral_const_mul, ← speciesMassDensity_def (f s),
      ← three_halves_mul_speciesNumberDensity_mul_speciesTemperature (hm s).ne' (hρ s)]
    ring
  have _ := hn
  rw [mixtureTemperature_def]; congr 1
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact moment-shift identity for the mixture pressure tensor: `mixturePressureTensor f` equals
the summed velocity-moment matrix evaluated relative to `mixtureVelocity f`. -/
theorem mixturePressureTensor_eq_integral {f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : ∀ s, speciesMassDensity (f s) ≠ 0)
    (hf : ∀ s, Integrable (f s)) (hfu : ∀ s, Integrable (fun ξ ↦ f s ξ • ξ))
    (hfE : ∀ s, Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f s ξ)) :
    mixturePressureTensor f =
      Matrix.of fun i j ↦
        ∑ s : Fin 2, ∫ ξ, ((ξ - mixtureVelocity f) i * (ξ - mixtureVelocity f) j) * f s ξ := by
  ext i j
  simp only [mixturePressureTensor_def, Matrix.add_apply, Matrix.sum_apply,
    speciesPressureTensor_apply, Matrix.smul_apply, smul_eq_mul, vecOuterProduct_apply,
    Matrix.of_apply]
  have hterm : ∀ s : Fin 2,
      ∫ ξ, ((ξ - mixtureVelocity f) i * (ξ - mixtureVelocity f) j) * f s ξ =
        (∫ ξ, (peculiarVelocity (f s) ξ i * peculiarVelocity (f s) ξ j) * f s ξ) +
          speciesMassDensity (f s) * (diffusionVelocity f s i * diffusionVelocity f s j) := by
    intro s
    set c := peculiarVelocity (f s)
    set w := diffusionVelocity f s
    have hpc := integrable_smul_peculiarVelocity (hf s) (hfu s)
    have hcoord_int : ∀ k : Fin 3, Integrable (fun ξ ↦ c ξ k * f s ξ) := fun k ↦ by
      have heq : (fun ξ ↦ c ξ k * f s ξ) =
          fun ξ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) (f s ξ • c ξ) := by
        funext ξ; simp [mul_comm]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hpc
    have hcoord_zero : ∀ k : Fin 3, ∫ ξ, c ξ k * f s ξ = 0 := fun k ↦ by
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hpc
      rw [integral_smul_peculiarVelocity_eq_zero (hρ s) (hf s) (hfu s), map_zero] at hproj
      have heq : (fun ξ ↦ c ξ k * f s ξ) =
          fun ξ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) (f s ξ • c ξ) := by
        funext ξ; simp [mul_comm]
      rw [heq, hproj]
    let g4 : Fin 4 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      ![fun ξ ↦ (c ξ i * c ξ j) * f s ξ, fun ξ ↦ w j * (c ξ i * f s ξ),
        fun ξ ↦ w i * (c ξ j * f s ξ), fun ξ ↦ (w i * w j) * f s ξ]
    have hsplit : (fun ξ ↦ ((ξ - mixtureVelocity f) i * (ξ - mixtureVelocity f) j) * f s ξ) =
        fun ξ ↦ ∑ k : Fin 4, g4 k ξ := by
      funext ξ
      have hci : (ξ - mixtureVelocity f) i = c ξ i + w i := by
        simp [c, w, peculiarVelocity_def, diffusionVelocity_def]
      have hcj : (ξ - mixtureVelocity f) j = c ξ j + w j := by
        simp [c, w, peculiarVelocity_def, diffusionVelocity_def]
      simp only [Fin.sum_univ_four, g4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hci, hcj]
      ring
    have hg4 : ∀ k : Fin 4, Integrable (g4 k) := fun k ↦ by
      fin_cases k
      · exact integrable_shift_coord_mul (hf s) (hfE s) (speciesVelocity (f s)) i j
      · exact (hcoord_int i).const_mul _
      · exact (hcoord_int j).const_mul _
      · exact (hf s).const_mul _
    rw [hsplit, integral_finsetSum _ (fun k _ ↦ hg4 k), Fin.sum_univ_four]
    have h0 : ∫ ξ, g4 0 ξ = ∫ ξ, (c ξ i * c ξ j) * f s ξ := rfl
    have h1 : ∫ ξ, g4 1 ξ = w j * ∫ ξ, c ξ i * f s ξ := integral_const_mul _ _
    have h2 : ∫ ξ, g4 2 ξ = w i * ∫ ξ, c ξ j * f s ξ := integral_const_mul _ _
    have h3 : ∫ ξ, g4 3 ξ = (w i * w j) * speciesMassDensity (f s) :=
      (integral_const_mul _ _).trans (by rw [speciesMassDensity_def])
    rw [h0, h1, h2, h3, hcoord_zero i, hcoord_zero j, mul_zero, mul_zero, add_zero, add_zero]
    ring
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ (hterm s).symm

private lemma integrable_smul_of_norm_cubic_bound {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f) (hfu : Integrable (fun ξ ↦ f ξ • ξ))
    (hfE : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ))
    (hfq : Integrable (fun ξ ↦ (‖ξ‖ ^ 2 * f ξ) • ξ))
    {E : Type*} [NormedAddCommGroup E] {G : EuclideanSpace ℝ (Fin 3) → E}
    (hG_meas : AEStronglyMeasurable G volume) (A B C D : ℝ)
    (hbound : ∀ ξ, ‖G ξ‖ ≤
      A * (‖ξ‖ ^ 3 * |f ξ|) + B * (‖ξ‖ ^ 2 * |f ξ|) + C * (‖ξ‖ * |f ξ|) + D * |f ξ|) :
    Integrable G := by
  have h3 : Integrable (fun ξ ↦ ‖ξ‖ ^ 3 * |f ξ|) := hfq.norm.congr (ae_of_all _ fun ξ ↦ by
    dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]; ring)
  have h2 : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * |f ξ|) := hfE.norm.congr (ae_of_all _ fun ξ ↦ by
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)])
  have h1 : Integrable (fun ξ ↦ ‖ξ‖ * |f ξ|) := hfu.norm.congr (ae_of_all _ fun ξ ↦ by
    dsimp only; rw [norm_smul, Real.norm_eq_abs]; ring)
  exact ((((h3.const_mul A).add (h2.const_mul B)).add (h1.const_mul C)).add
    (hf.norm.const_mul D)).mono' hG_meas (ae_of_all _ hbound)

/-- Exact moment-shift identity for the mixture heat flux: `mixtureHeatFlux m f` equals the
summed third-order heat-flux moment evaluated relative to `mixtureVelocity f`. -/
theorem mixtureHeatFlux_eq_integral {m : Fin 2 → ℝ}
    {f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : ∀ s, 0 < m s) (hρ : ∀ s, speciesMassDensity (f s) ≠ 0)
    (hf : ∀ s, Integrable (f s)) (hfu : ∀ s, Integrable (fun ξ ↦ f s ξ • ξ))
    (hfE : ∀ s, Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f s ξ))
    (hfq : ∀ s, Integrable (fun ξ ↦ (‖ξ‖ ^ 2 * f s ξ) • ξ)) :
    mixtureHeatFlux m f =
      ∑ s : Fin 2, ∫ ξ, ((1 / 2) * ‖ξ - mixtureVelocity f‖ ^ 2 * f s ξ) •
        (ξ - mixtureVelocity f) := by
  have hterm : ∀ s : Fin 2,
      ∫ ξ, ((1 / 2) * ‖ξ - mixtureVelocity f‖ ^ 2 * f s ξ) • (ξ - mixtureVelocity f) =
        speciesHeatFlux (f s) +
          (3 / 2 : ℝ) • ((speciesNumberDensity (m s) (f s) * speciesTemperature (m s) (f s)) •
            diffusionVelocity f s) +
          (1 / 2 : ℝ) • ((speciesMassDensity (f s) * ‖diffusionVelocity f s‖ ^ 2) •
            diffusionVelocity f s) +
          (speciesPressureTensor (f s)).toEuclideanLin (diffusionVelocity f s) := by
    intro s
    set u_s := speciesVelocity (f s)
    set c := peculiarVelocity (f s)
    set w := diffusionVelocity f s
    let g6 : Fin 6 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      ![fun ξ ↦ ((1 / 2 : ℝ) * ‖c ξ‖ ^ 2 * f s ξ) • c ξ,
        fun ξ ↦ ((1 / 2 : ℝ) * ‖c ξ‖ ^ 2 * f s ξ) • w,
        fun ξ ↦ (inner ℝ (c ξ) w * f s ξ) • c ξ,
        fun ξ ↦ (inner ℝ (c ξ) w * f s ξ) • w,
        fun ξ ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2 * f s ξ) • c ξ,
        fun ξ ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2 * f s ξ) • w]
    have hsplit : (fun ξ ↦ ((1 / 2 : ℝ) * ‖ξ - mixtureVelocity f‖ ^ 2 * f s ξ) •
          (ξ - mixtureVelocity f)) = fun ξ ↦ ∑ k : Fin 6, g6 k ξ := by
      funext ξ
      have hcw : ξ - mixtureVelocity f = c ξ + w := by
        simp [c, w, peculiarVelocity_def, diffusionVelocity_def]
      rw [hcw, norm_add_sq_real, Fin.sum_univ_six]
      simp only [g6, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [smul_add, add_smul, mul_add, add_mul]; module
    have hmeas_c : Continuous c := continuous_id.sub continuous_const
    have hpc := integrable_smul_peculiarVelocity (hf s) (hfu s)
    have hint1 : Integrable (g6 0) := by
      refine integrable_smul_of_norm_cubic_bound (hf s) (hfu s) (hfE s) (hfq s)
        (((continuous_const.mul (hmeas_c.norm.pow 2)).aestronglyMeasurable.mul
          (hf s).aestronglyMeasurable).smul hmeas_c.aestronglyMeasurable)
        1 (3 * ‖u_s‖) (3 * ‖u_s‖ ^ 2) (‖u_s‖ ^ 3) fun ξ ↦ ?_
      have hcub : ‖c ξ‖ ^ 3 ≤ (‖ξ‖ + ‖u_s‖) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ξ u_s) 3
      dsimp [g6]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
      have h12 : (1 / 2 : ℝ) * ‖c ξ‖ ^ 2 * |f s ξ| * ‖c ξ‖ ≤ ‖c ξ‖ ^ 3 * |f s ξ| := by
        have h3c : (1 / 2 : ℝ) * ‖c ξ‖ ^ 3 ≤ ‖c ξ‖ ^ 3 := by
          linarith [pow_nonneg (norm_nonneg (c ξ)) 3]
        nlinarith [abs_nonneg (f s ξ),
          show ‖c ξ‖ ^ 2 * |f s ξ| * ‖c ξ‖ = ‖c ξ‖ ^ 3 * |f s ξ| by ring]
      calc
        1 / 2 * ‖c ξ‖ ^ 2 * |f s ξ| * ‖c ξ‖ ≤ ‖c ξ‖ ^ 3 * |f s ξ| := h12
        _ ≤ (‖ξ‖ + ‖u_s‖) ^ 3 * |f s ξ| := mul_le_mul_of_nonneg_right hcub (abs_nonneg _)
        _ = 1 * (‖ξ‖ ^ 3 * |f s ξ|) + 3 * ‖u_s‖ * (‖ξ‖ ^ 2 * |f s ξ|) +
              3 * ‖u_s‖ ^ 2 * (‖ξ‖ * |f s ξ|) + ‖u_s‖ ^ 3 * |f s ξ| := by ring
    have hint3 : Integrable (g6 2) := by
      refine integrable_of_norm_quad_bound (hf s) (hfE s)
        (((hmeas_c.inner continuous_const).aestronglyMeasurable.mul
          (hf s).aestronglyMeasurable).smul hmeas_c.aestronglyMeasurable)
        (2 * ‖w‖) (2 * ‖w‖ * ‖u_s‖ ^ 2) fun ξ ↦ ?_
      have hcs : |inner ℝ (c ξ) w| ≤ ‖c ξ‖ * ‖w‖ := abs_real_inner_le_norm (c ξ) w
      dsimp [g6]; rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc
        |inner ℝ (c ξ) w| * |f s ξ| * ‖c ξ‖ ≤ (‖c ξ‖ * ‖w‖) * |f s ξ| * ‖c ξ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcs (abs_nonneg _)) (norm_nonneg _)
        _ = ‖w‖ * (‖c ξ‖ ^ 2 * |f s ξ|) := by ring
        _ ≤ ‖w‖ * ((2 * ‖ξ‖ ^ 2 + 2 * ‖u_s‖ ^ 2) * |f s ξ|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right norm_sub_sq_le_two_mul (abs_nonneg _)) (norm_nonneg _)
        _ = 2 * ‖w‖ * (‖ξ‖ ^ 2 * |f s ξ|) + 2 * ‖w‖ * ‖u_s‖ ^ 2 * |f s ξ| := by ring
    have hint4 : Integrable (g6 4) := by
      have heq : g6 4 = fun ξ ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2) • (f s ξ • c ξ) := by
        funext ξ; dsimp [g6]; rw [smul_smul]
      rw [heq]; exact hpc.smul ((1 / 2 : ℝ) * ‖w‖ ^ 2)
    have hg6 : ∀ k : Fin 6, Integrable (g6 k) := fun k ↦ by
      fin_cases k
      · exact hint1
      · exact (integrable_shift_norm_sq_mul (hf s) (hfE s) u_s).smul_const w
      · exact hint3
      · have hsc : Integrable (fun ξ ↦ inner ℝ (c ξ) w * f s ξ) := by
          have heq : (fun ξ ↦ inner ℝ (c ξ) w * f s ξ) = fun ξ ↦ inner ℝ (f s ξ • c ξ) w := by
            funext ξ; rw [real_inner_smul_left]; ring
          rw [heq]; exact hpc.inner_const w
        exact hsc.smul_const w
      · exact hint4
      · exact ((hf s).const_mul _).smul_const w
    have hI2 : ∫ ξ, g6 1 ξ = (3 / 2 : ℝ) •
        ((speciesNumberDensity (m s) (f s) * speciesTemperature (m s) (f s)) • w) := by
      dsimp [g6]
      rw [integral_smul_const,
        ← three_halves_mul_speciesNumberDensity_mul_speciesTemperature (hm s).ne' (hρ s), smul_smul]
      congr 1; ring
    have hI3 : ∫ ξ, g6 2 ξ = (speciesPressureTensor (f s)).toEuclideanLin w := by
      ext i
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint3
      have hcoord : (fun ξ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (g6 2 ξ)) =
          fun ξ ↦ ∑ j : Fin 3, w j * ((c ξ i * c ξ j) * f s ξ) := by
        funext ξ
        dsimp [g6]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hint_j : ∀ j : Fin 3, Integrable (fun ξ ↦ w j * ((c ξ i * c ξ j) * f s ξ)) :=
        fun j ↦ (integrable_shift_coord_mul (hf s) (hfE s) u_s i j).const_mul _
      change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ξ, g6 2 ξ) =
        ((speciesPressureTensor (f s)).toEuclideanLin w) i
      rw [← hproj, hcoord, integral_finsetSum _ (fun j _ ↦ hint_j j)]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, speciesPressureTensor_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
    have hI4 : ∫ ξ, g6 3 ξ = 0 := by
      have heq : (fun ξ ↦ inner ℝ (c ξ) w * f s ξ) = fun ξ ↦ inner ℝ w (f s ξ • c ξ) := by
        funext ξ; rw [real_inner_comm, real_inner_smul_right]; ring
      dsimp [g6]
      rw [integral_smul_const, heq, integral_inner hpc,
        integral_smul_peculiarVelocity_eq_zero (hρ s) (hf s) (hfu s), inner_zero_right, zero_smul]
    have hI5 : ∫ ξ, g6 4 ξ = 0 := by
      have heq : g6 4 = fun ξ ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2) • (f s ξ • c ξ) := by
        funext ξ; dsimp [g6]; rw [smul_smul]
      rw [heq, integral_smul, integral_smul_peculiarVelocity_eq_zero (hρ s) (hf s) (hfu s),
        smul_zero]
    have hI6 : ∫ ξ, g6 5 ξ = (1 / 2 : ℝ) • ((speciesMassDensity (f s) * ‖w‖ ^ 2) • w) := by
      dsimp [g6]
      rw [integral_smul_const, integral_const_mul, ← speciesMassDensity_def, smul_smul]
      congr 1; ring
    rw [hsplit, integral_finsetSum _ (fun k _ ↦ hg6 k), Fin.sum_univ_six]
    have h0 : ∫ ξ, g6 0 ξ = speciesHeatFlux (f s) := rfl
    rw [h0, hI2, hI3, hI4, hI5, hI6]; abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, mixtureHeatFlux_def]

end MixtureMoments

section RelaxationTimesAndCollision

/-- Intra-species (self-collision) relaxation time
`τ_{ss} = Kn_s * √(2 * m_s / π) * (T_s ^ (ω_s - 1) / n_s)`. -/
def selfRelaxationTime (kn m T ω n : ℝ) : ℝ :=
  kn * √(2 * m / Real.pi) * (T ^ (ω - 1) / n)

theorem selfRelaxationTime_def (kn m T ω n : ℝ) :
    selfRelaxationTime kn m T ω n = kn * √(2 * m / Real.pi) * (T ^ (ω - 1) / n) := rfl

/-- `selfRelaxationTime` is strictly positive for positive `Kn_s`, `m_s`, `T_s`, and `n_s`. -/
theorem selfRelaxationTime_pos {kn m T n : ℝ} (hkn : 0 < kn) (hm : 0 < m) (hT : 0 < T)
    (hn : 0 < n) (ω : ℝ) : 0 < selfRelaxationTime kn m T ω n := by
  rw [selfRelaxationTime_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow : 0 < T ^ (ω - 1) := Real.rpow_pos_of_pos hT _
  positivity

/-- Maxwell-molecule (`ω = 1`) specialization: `τ_{ss} = Kn_s * √(2 * m_s / π) / n_s`. -/
theorem selfRelaxationTime_maxwell (kn m T n : ℝ) :
    selfRelaxationTime kn m T 1 n = kn * √(2 * m / Real.pi) / n := by
  rw [selfRelaxationTime_def, sub_self, Real.rpow_zero, one_div, ← div_eq_mul_inv]

/-- Inter-species (cross-collision) relaxation time `τ_{sr} = τ_{ss} * φ_{sr}⁻¹ * (n_s / n_r)`. -/
def crossRelaxationTime (τ_ss ϕ_sr n_s n_r : ℝ) : ℝ := τ_ss * ϕ_sr⁻¹ * (n_s / n_r)

theorem crossRelaxationTime_def (τ_ss ϕ_sr n_s n_r : ℝ) :
    crossRelaxationTime τ_ss ϕ_sr n_s n_r = τ_ss * ϕ_sr⁻¹ * (n_s / n_r) := rfl

/-- `crossRelaxationTime` is strictly positive for positive `τ_{ss}`, `φ_{sr}`, `n_s`, and `n_r`.
-/
theorem crossRelaxationTime_pos {τ_ss ϕ_sr n_s n_r : ℝ} (hτ : 0 < τ_ss) (hϕ : 0 < ϕ_sr)
    (hns : 0 < n_s) (hnr : 0 < n_r) : 0 < crossRelaxationTime τ_ss ϕ_sr n_s n_r := by
  rw [crossRelaxationTime_def]; positivity

/-- When `φ_{ss} = 1` and `n_s ≠ 0`, `crossRelaxationTime τ_{ss} 1 n_s n_s = τ_{ss}`. -/
theorem crossRelaxationTime_self (τ_ss : ℝ) {n_s : ℝ} (hn : n_s ≠ 0) :
    crossRelaxationTime τ_ss 1 n_s n_s = τ_ss := by
  rw [crossRelaxationTime_def, inv_one, mul_one, div_self hn, mul_one]

/-- Li kinetic collision operator `∑ r, (g_{sr}(ξ) - f_s(ξ)) / τ_{sr}` for a binary mixture. -/
def liCollisionOperator (g : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (τ : Fin 2 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ r : Fin 2, (g r ξ - f ξ) / τ r

theorem liCollisionOperator_def (g : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (τ : Fin 2 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    liCollisionOperator g f τ ξ = ∑ r : Fin 2, (g r ξ - f ξ) / τ r := rfl

/-- Self-collision conservation: when `g_ss` uses `(n_s, u_s, T_s, qHat_{ss})`, its mass, number
density, velocity, temperature, and total energy agree with those of `f`, and its heat flux equals
`(1 - Pr) • q_s`. -/
theorem selfCollision_conservation {m Pr : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : 0 < m) (hρ : speciesMassDensity f ≠ 0)
    (hf : Integrable f) (hfu : Integrable (fun ξ ↦ f ξ • ξ))
    (hfE : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ))
    (hT_pos : 0 < speciesTemperature m f) :
    let g := liReferenceDistribution m (speciesNumberDensity m f) (speciesTemperature m f)
      (speciesTemperature m f) (speciesVelocity f) ((1 - Pr) • speciesHeatFlux f)
    speciesMassDensity g = speciesMassDensity f ∧
      speciesNumberDensity m g = speciesNumberDensity m f ∧
      speciesVelocity g = speciesVelocity f ∧
      speciesTemperature m g = speciesTemperature m f ∧
      speciesTotalEnergy g = speciesTotalEnergy f ∧
      speciesHeatFlux g = (1 - Pr) • speciesHeatFlux f := by
  intro g
  set n_s := speciesNumberDensity m f
  set T_s := speciesTemperature m f
  set u_s := speciesVelocity f
  set qHat := (1 - Pr) • speciesHeatFlux f
  have hn_ne : n_s ≠ 0 := by
    rw [show n_s = speciesNumberDensity m f from rfl, speciesNumberDensity_def]
    exact div_ne_zero hρ hm.ne'
  have hmn : m * n_s = speciesMassDensity f := by
    simp [n_s, speciesNumberDensity_def, mul_div_cancel₀ _ hm.ne']
  have hmass : speciesMassDensity g = speciesMassDensity f := by
    rw [speciesMassDensity_def,
      integral_liReferenceDistribution_mass hm hT_pos n_s T_s u_s qHat, hmn]
  have hnum : speciesNumberDensity m g = n_s := by
    rw [speciesNumberDensity_def, hmass]; rfl
  have hvel : speciesVelocity g = u_s := by
    rw [speciesVelocity_def, hmass,
      integral_liReferenceDistribution_momentum hm hT_pos n_s T_s u_s qHat, hmn,
      smul_smul, inv_mul_cancel₀ hρ, one_smul]
  have hpec : peculiarVelocity g = fun ξ ↦ ξ - u_s := by funext ξ; rw [peculiarVelocity_def, hvel]
  have htemp : speciesTemperature m g = T_s := by
    rw [speciesTemperature_def, hnum, hpec,
      integral_liReferenceDistribution_energy hm hT_pos hn_ne T_s u_s qHat]
    field_simp
  have henergy : speciesTotalEnergy g = speciesTotalEnergy f := by
    rw [speciesTotalEnergy_def,
      integral_liReferenceDistribution_totalEnergy hm hT_pos hn_ne T_s u_s qHat, hmn,
      speciesTotalEnergy_eq hm hρ hf hfu hfE]
  have hflux : speciesHeatFlux g = qHat := by
    rw [speciesHeatFlux_def, hpec,
      integral_liReferenceDistribution_heatFlux hm hT_pos hn_ne T_s u_s qHat]
  exact ⟨hmass, hnum, hvel, htemp, henergy, hflux⟩

end RelaxationTimesAndCollision

section AuxiliaryParametersAndSymmetries

/-- Li transport parameter
`a_{sr} = T * (ρ_s * τ_{rs} + ρ_r * τ_{sr}) / (m_s * m_r * (n_s + n_r) * D_{sr})`. -/
def liParamA (T ρs ρr τrs τsr ms mr ns nr Dsr : ℝ) : ℝ :=
  T * (ρs * τrs + ρr * τsr) / (ms * mr * (ns + nr) * Dsr)

theorem liParamA_def (T ρs ρr τrs τsr ms mr ns nr Dsr : ℝ) :
    liParamA T ρs ρr τrs τsr ms mr ns nr Dsr =
      T * (ρs * τrs + ρr * τsr) / (ms * mr * (ns + nr) * Dsr) := rfl

/-- Li thermal-diffusion parameter
`b_{sr} = (n_s + n_r) * T * (ρ_s * τ_{rs} + ρ_r * τ_{sr}) * k_{T,sr} / (2 * ρ_s * ρ_r)`. -/
def liParamB (T ρs ρr τrs τsr ns nr kTsr : ℝ) : ℝ :=
  (ns + nr) * T * (ρs * τrs + ρr * τsr) * kTsr / (2 * ρs * ρr)

theorem liParamB_def (T ρs ρr τrs τsr ns nr kTsr : ℝ) :
    liParamB T ρs ρr τrs τsr ns nr kTsr =
      (ns + nr) * T * (ρs * τrs + ρr * τsr) * kTsr / (2 * ρs * ρr) := rfl

/-- Li temperature-relaxation parameter `c_{sr}` normalized by `(m_s + m_r) * (ρ_s τ_{rs} +
ρ_r τ_{sr})`. -/
def liParamC (asr ρs ρr τrs τsr ms mr ns nr : ℝ) : ℝ :=
  2 * asr * (ns * τrs + nr * τsr) * ms * mr / ((ms + mr) * (ρs * τrs + ρr * τsr))

theorem liParamC_def (asr ρs ρr τrs τsr ms mr ns nr : ℝ) :
    liParamC asr ρs ρr τrs τsr ms mr ns nr =
      2 * asr * (ns * τrs + nr * τsr) * ms * mr / ((ms + mr) * (ρs * τrs + ρr * τsr)) := rfl

/-- Li kinetic-heating parameter `d_{sr}` entering the interspecies energy-exchange scalar
`Y_{sr}`. -/
def liParamD (asr ρs ρr τrs τsr ms mr ns nr : ℝ) : ℝ :=
  asr * ms * mr / (3 * (ρs * τrs + ρr * τsr)) *
    (asr * (nr * ρr * τsr ^ 2 - ns * ρs * τrs ^ 2) / (ρs * τrs + ρr * τsr) -
      2 * (ρr * τsr - ρs * τrs) / (ms + mr))

theorem liParamD_def (asr ρs ρr τrs τsr ms mr ns nr : ℝ) :
    liParamD asr ρs ρr τrs τsr ms mr ns nr =
      asr * ms * mr / (3 * (ρs * τrs + ρr * τsr)) *
        (asr * (nr * ρr * τsr ^ 2 - ns * ρs * τrs ^ 2) / (ρs * τrs + ρr * τsr) -
          2 * (ρr * τsr - ρs * τrs) / (ms + mr)) := rfl

/-- Symmetry `a_{sr} = a_{rs}` when `D_{sr} = D_{rs}`. -/
theorem liParamA_symm (T ρs ρr τrs τsr ms mr ns nr : ℝ) {Dsr Drs : ℝ} (hD : Dsr = Drs) :
    liParamA T ρs ρr τrs τsr ms mr ns nr Dsr =
      liParamA T ρr ρs τsr τrs mr ms nr ns Drs := by
  rw [liParamA_def, liParamA_def, hD]; ring

/-- Skew-symmetry `b_{sr} = -b_{rs}` when `k_{T,sr} = -k_{T,rs}`. -/
theorem liParamB_skew (T ρs ρr τrs τsr ns nr : ℝ) {kTsr kTrs : ℝ} (hk : kTsr = -kTrs) :
    liParamB T ρs ρr τrs τsr ns nr kTsr = -liParamB T ρr ρs τsr τrs nr ns kTrs := by
  rw [liParamB_def, liParamB_def, hk]; ring

/-- Symmetry `c_{sr} = c_{rs}` when `a_{sr} = a_{rs}`. -/
theorem liParamC_symm {asr ars : ℝ} (ha : asr = ars) (ρs ρr τrs τsr ms mr ns nr : ℝ) :
    liParamC asr ρs ρr τrs τsr ms mr ns nr = liParamC ars ρr ρs τsr τrs mr ms nr ns := by
  rw [liParamC_def, liParamC_def, ha]; ring

/-- Skew-symmetry `d_{sr} = -d_{rs}` when `a_{sr} = a_{rs}`. -/
theorem liParamD_skew {asr ars : ℝ} (ha : asr = ars) (ρs ρr τrs τsr ms mr ns nr : ℝ) :
    liParamD asr ρs ρr τrs τsr ms mr ns nr = -liParamD ars ρr ρs τsr τrs mr ms nr ns := by
  rw [liParamD_def, liParamD_def, ha]; ring

/-- Velocity-relaxation driving vector
`X_{sr} = a_{sr} • (u_s - u_r) + b_{sr} • (∇ ln T_s + ∇ ln T_r)`. -/
def liX (asr bsr : ℝ) (us ur gradLogTs gradLogTr : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  asr • (us - ur) + bsr • (gradLogTs + gradLogTr)

theorem liX_def (asr bsr : ℝ) (us ur gradLogTs gradLogTr : EuclideanSpace ℝ (Fin 3)) :
    liX asr bsr us ur gradLogTs gradLogTr = asr • (us - ur) + bsr • (gradLogTs + gradLogTr) := rfl

/-- Skew-symmetry `X_{sr} = -X_{rs}` when `a_{sr} = a_{rs}` and `b_{sr} = -b_{rs}`. -/
theorem liX_skew {asr ars bsr brs : ℝ} (ha : asr = ars) (hb : bsr = -brs)
    (us ur gradLogTs gradLogTr : EuclideanSpace ℝ (Fin 3)) :
    liX asr bsr us ur gradLogTs gradLogTr = -liX ars brs ur us gradLogTr gradLogTs := by
  rw [liX_def, liX_def, ha, hb]
  simp only [neg_smul]
  rw [← neg_sub us ur, smul_neg, add_comm gradLogTr gradLogTs]; abel

/-- Energy-relaxation driving scalar `Y_{sr} = c_{sr} * (T_s - T_r) + d_{sr} * ‖u_s - u_r‖^2`.
-/
def liY (csr dsr Ts Tr : ℝ) (us ur : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  csr * (Ts - Tr) + dsr * ‖us - ur‖ ^ 2

theorem liY_def (csr dsr Ts Tr : ℝ) (us ur : EuclideanSpace ℝ (Fin 3)) :
    liY csr dsr Ts Tr us ur = csr * (Ts - Tr) + dsr * ‖us - ur‖ ^ 2 := rfl

/-- Skew-symmetry `Y_{sr} = -Y_{rs}` when `c_{sr} = c_{rs}` and `d_{sr} = -d_{rs}`. -/
theorem liY_skew {csr crs dsr drs : ℝ} (hc : csr = crs) (hd : dsr = -drs)
    (Ts Tr : ℝ) (us ur : EuclideanSpace ℝ (Fin 3)) :
    liY csr dsr Ts Tr us ur = -liY crs drs Tr Ts ur us := by
  rw [liY_def, liY_def, hc, hd, norm_sub_rev]; ring

/-- Auxiliary cross-collision velocity
`uHat_{sr} = u_s - (ρ_r * τ_{sr} / (ρ_s * τ_{rs} + ρ_r * τ_{sr})) • X_{sr}`. -/
def liAuxVelocity (us : EuclideanSpace ℝ (Fin 3)) (ρs ρr τrs τsr : ℝ)
    (Xsr : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  us - (ρr * τsr / (ρs * τrs + ρr * τsr)) • Xsr

theorem liAuxVelocity_def (us : EuclideanSpace ℝ (Fin 3)) (ρs ρr τrs τsr : ℝ)
    (Xsr : EuclideanSpace ℝ (Fin 3)) :
    liAuxVelocity us ρs ρr τrs τsr Xsr = us - (ρr * τsr / (ρs * τrs + ρr * τsr)) • Xsr := rfl

/-- Auxiliary cross-collision temperature `THat_{sr}` defined from `T_s`, `Y_{sr}`, and `X_{sr}`.
-/
def liAuxTemperature (Ts ns nr ρs ρr τrs τsr Ysr : ℝ)
    (Xsr us ur : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Ts - (nr * τsr / (ns * τrs + nr * τsr)) * Ysr -
    (ρs * ρr * τsr * τrs * inner ℝ Xsr (Xsr - (2 : ℝ) • (us - ur))) /
      (3 * (ns * τrs + nr * τsr) * (ρs * τrs + ρr * τsr))

theorem liAuxTemperature_def (Ts ns nr ρs ρr τrs τsr Ysr : ℝ)
    (Xsr us ur : EuclideanSpace ℝ (Fin 3)) :
    liAuxTemperature Ts ns nr ρs ρr τrs τsr Ysr Xsr us ur =
      Ts - (nr * τsr / (ns * τrs + nr * τsr)) * Ysr -
        (ρs * ρr * τsr * τrs * inner ℝ Xsr (Xsr - (2 : ℝ) • (us - ur))) /
          (3 * (ns * τrs + nr * τsr) * (ρs * τrs + ρr * τsr)) := rfl

/-- Dufour coupling coefficient `γ_{sr}` coupling cross-velocity heat flux difference to
thermal diffusion. -/
def liDufourGamma (ms mr τss τrr τsr τrs ϕsr ϕrs bsr asr Pr T : ℝ) : ℝ :=
  (1 / ms * (τss * τsr / (ϕsr * τss + τsr)) + 1 / mr * (τrr * τrs / (ϕrs * τrr + τrs)))⁻¹ *
    (4 * bsr * Pr / (5 * asr * T))

theorem liDufourGamma_def (ms mr τss τrr τsr τrs ϕsr ϕrs bsr asr Pr T : ℝ) :
    liDufourGamma ms mr τss τrr τsr τrs ϕsr ϕrs bsr asr Pr T =
      (1 / ms * (τss * τsr / (ϕsr * τss + τsr)) + 1 / mr * (τrr * τrs / (ϕrs * τrr + τrs)))⁻¹ *
        (4 * bsr * Pr / (5 * asr * T)) := rfl

/-- Skew-symmetry `γ_{sr} = -γ_{rs}` when `a_{sr} = a_{rs}` and `b_{sr} = -b_{rs}`. -/
theorem liDufourGamma_skew (ms mr τss τrr τsr τrs ϕsr ϕrs : ℝ) {bsr brs asr ars : ℝ}
    (ha : asr = ars) (hb : bsr = -brs) (Pr T : ℝ) :
    liDufourGamma ms mr τss τrr τsr τrs ϕsr ϕrs bsr asr Pr T =
      -liDufourGamma mr ms τrr τss τrs τsr ϕrs ϕsr brs ars Pr T := by
  rw [liDufourGamma_def, liDufourGamma_def, ha, hb]; ring_nf

/-- Cross-velocity heat flux `q_{sr} = ∫ (1 / 2) * ‖ξ - uHat_{sr}‖^2 * f_s(ξ) • (ξ - uHat_{sr}) dξ`.
-/
def liCrossHeatFlux (uHat : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ ξ, ((1 / 2) * ‖ξ - uHat‖ ^ 2 * f ξ) • (ξ - uHat)

theorem liCrossHeatFlux_def (uHat : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    liCrossHeatFlux uHat f = ∫ ξ, ((1 / 2) * ‖ξ - uHat‖ ^ 2 * f ξ) • (ξ - uHat) := rfl

/-- Evaluating `liCrossHeatFlux` at the species bulk velocity `u_s` recovers `speciesHeatFlux`. -/
theorem liCrossHeatFlux_speciesVelocity (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    liCrossHeatFlux (speciesVelocity f) f = speciesHeatFlux f := rfl

/-- Self-collision auxiliary heat flux `qHat_{ss} = (1 - Pr) • q_s`. -/
def liAuxSelfHeatFlux (Pr : ℝ) (qs : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - Pr) • qs

theorem liAuxSelfHeatFlux_def (Pr : ℝ) (qs : EuclideanSpace ℝ (Fin 3)) :
    liAuxSelfHeatFlux Pr qs = (1 - Pr) • qs := rfl

/-- Cross-collision auxiliary heat flux
`qHat_{sr} = (1 - φ_{sr} * Pr) • q_s + γ_{sr} • (q_{sr} - q_s)`. -/
def liAuxHeatFlux (ϕsr Pr γsr : ℝ) (qs qsr : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - ϕsr * Pr) • qs + γsr • (qsr - qs)

theorem liAuxHeatFlux_def (ϕsr Pr γsr : ℝ) (qs qsr : EuclideanSpace ℝ (Fin 3)) :
    liAuxHeatFlux ϕsr Pr γsr qs qsr = (1 - ϕsr * Pr) • qs + γsr • (qsr - qs) := rfl

/-- When `φ_{ss} = 1` and `q_{ss} = q_s`, `liAuxHeatFlux` reduces to `liAuxSelfHeatFlux`. -/
theorem liAuxHeatFlux_self (Pr γss : ℝ) (qs : EuclideanSpace ℝ (Fin 3)) :
    liAuxHeatFlux 1 Pr γss qs qs = liAuxSelfHeatFlux Pr qs := by
  simp [liAuxHeatFlux_def, liAuxSelfHeatFlux_def]

end AuxiliaryParametersAndSymmetries

section KineticModelWitnesses

/-- Concrete non-vacuity witness on a non-degenerate binary Maxwellian mixture (`m = ![1, 10]`,
positive number densities `n = ![1, 2]`, distinct temperatures `T = ![1, 2]`, and distinct bulk
velocities), verifying positivity of physical scales, species/mixture moments, and symmetries. -/
theorem maxwellBinaryMixture_witness :
    let m : Fin 2 → ℝ := ![1, 10]
    let n₀ : Fin 2 → ℝ := ![1, 2]
    let T₀ : Fin 2 → ℝ := ![1, 2]
    let u₀ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 0, 0], !₂[0, 2, 0]]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun s ξ ↦ m s * n₀ s * unitMaxwellian (m s) (T₀ s) (u₀ s) ξ
    0 < refVelocityScale 1 1 1 ∧
      0 < speciesKnudsenNumber 1 1 1 1 1 1 ∧
      powerLawViscosity 1 1 2 1 = 2 ∧
      speciesMassDensity (f 0) = 1 ∧
      speciesMassDensity (f 1) = 20 ∧
      speciesNumberDensity (m 0) (f 0) = 1 ∧
      speciesNumberDensity (m 1) (f 1) = 2 ∧
      speciesVelocity (f 0) = u₀ 0 ∧
      speciesVelocity (f 1) = u₀ 1 ∧
      speciesTemperature (m 0) (f 0) = 1 ∧
      speciesTemperature (m 1) (f 1) = 2 ∧
      mixtureNumberDensity m f = 3 ∧
      mixtureMassDensity f = 21 ∧
      mixtureVelocity f = !₂[1 / 21, 40 / 21, 0] ∧
      ∑ s : Fin 2, speciesMassDensity (f s) • diffusionVelocity f s = 0 ∧
      liParamA 1 1 20 1 1 1 10 1 2 1 = liParamA 1 20 1 1 1 10 1 2 1 1 ∧
      liParamB 1 1 20 1 1 1 2 0.1 = -liParamB 1 20 1 1 1 2 1 (-0.1) := by
  intro m n₀ T₀ u₀ f
  have hm : ∀ s : Fin 2, 0 < m s := fun s ↦ by fin_cases s <;> norm_num [m]
  have hT : ∀ s : Fin 2, 0 < T₀ s := fun s ↦ by fin_cases s <;> norm_num [T₀]
  have hρs : ∀ s : Fin 2, speciesMassDensity (f s) = m s * n₀ s := fun s ↦ by
    rw [speciesMassDensity_def]
    simp only [f]
    rw [integral_const_mul, integral_unitMaxwellian (hm s) (hT s) (u₀ s), mul_one]
  have hρ0 : speciesMassDensity (f 0) = 1 := by rw [hρs 0]; norm_num [m, n₀]
  have hρ1 : speciesMassDensity (f 1) = 20 := by rw [hρs 1]; norm_num [m, n₀]
  have hns : ∀ s : Fin 2, speciesNumberDensity (m s) (f s) = n₀ s := fun s ↦ by
    rw [speciesNumberDensity_def, hρs s, mul_div_cancel_left₀ _ (hm s).ne']
  have hn0 : speciesNumberDensity (m 0) (f 0) = 1 := by rw [hns 0]; norm_num [n₀]
  have hn1 : speciesNumberDensity (m 1) (f 1) = 2 := by rw [hns 1]; norm_num [n₀]
  have hus : ∀ s : Fin 2, speciesVelocity (f s) = u₀ s := fun s ↦ by
    rw [speciesVelocity_def, hρs s]
    have heq : (fun ξ ↦ f s ξ • ξ) =
        fun ξ ↦ (m s * n₀ s) • (unitMaxwellian (m s) (T₀ s) (u₀ s) ξ • ξ) := by
      funext ξ; simp [f, smul_smul]
    rw [heq, integral_smul, integral_vec_unitMaxwellian (hm s) (hT s) (u₀ s), smul_smul,
      inv_mul_cancel₀ (mul_pos (hm s) (by fin_cases s <;> norm_num [n₀])).ne', one_smul]
  have htemps : ∀ s : Fin 2, speciesTemperature (m s) (f s) = T₀ s := fun s ↦ by
    rw [speciesTemperature_def, hns s]
    have hpec : peculiarVelocity (f s) = fun ξ ↦ ξ - u₀ s := by
      funext ξ; rw [peculiarVelocity_def, hus s]
    have heq : (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - u₀ s‖ ^ 2 * f s ξ) =
        fun ξ ↦ (1 / 2 * (m s * n₀ s)) *
          (‖ξ - u₀ s‖ ^ 2 * unitMaxwellian (m s) (T₀ s) (u₀ s) ξ) := by
      funext ξ; simp only [f]; ring
    rw [hpec, heq, integral_const_mul, integral_norm_sq_sub_unitMaxwellian (hm s) (hT s) (u₀ s)]
    have hn_ne : n₀ s ≠ 0 := by fin_cases s <;> norm_num [n₀]
    have hm_ne : m s ≠ 0 := (hm s).ne'
    field_simp
  have hnmix : mixtureNumberDensity m f = 3 := by
    rw [mixtureNumberDensity_def, Fin.sum_univ_two, hn0, hn1]; norm_num
  have hρmix : mixtureMassDensity f = 21 := by
    rw [mixtureMassDensity_def, Fin.sum_univ_two, hρ0, hρ1]; norm_num
  have humix : mixtureVelocity f = !₂[1 / 21, 40 / 21, 0] := by
    rw [mixtureVelocity_def, hρmix, Fin.sum_univ_two, hρ0, hρ1, hus 0, hus 1]
    ext i; fin_cases i <;> simp [u₀]; norm_num
  refine ⟨refVelocityScale_pos one_pos one_pos one_pos,
    speciesKnudsenNumber_pos one_pos one_pos one_pos one_pos one_pos one_pos,
    by rw [powerLawViscosity_maxwell]; norm_num,
    hρ0, hρ1, hn0, hn1, hus 0, hus 1,
    by rw [htemps 0]; norm_num [T₀], by rw [htemps 1]; norm_num [T₀],
    hnmix, hρmix, humix,
    sum_smul_diffusionVelocity_eq_zero (by rw [hρmix]; norm_num),
    liParamA_symm 1 1 20 1 1 1 10 1 2 rfl,
    liParamB_skew 1 1 20 1 1 1 2 (by norm_num)⟩

end KineticModelWitnesses

end

end

end Papers.arxiv_2610_04880
