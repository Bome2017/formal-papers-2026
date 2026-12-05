module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24076.BernoulliEulerBeam
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Bernoulli–Euler Beam Cross-Sectional Moments and Hyperelastic Section Resultants

This module formalizes the cross-sectional geometric moments, Saint Venant–Kirchhoff equidistant
stress resultants, 2D Bochner cross-section integration, hyperelastic strain energy density, and
section-resultant reparameterization invariance from Section 3.2.3 (`961-994`) of Borković,
Gfrerer, and Sauer (`arXiv:2602.24076v1`), proved under standard Lean axioms. Multiplicative spin,
director variations, reference strain variations, and external point-moment virtual work are
formalized in `Papers.arxiv_2602_24076.BeamVariation`, and consistent linearizations (Appendix B)
in `Papers.arxiv_2602_24076.BeamLinearization`.

## Main declarations

* `Papers.arxiv_2602_24076.beamCrossArea`, `Papers.arxiv_2602_24076.beamMomentIzz`,
  `Papers.arxiv_2602_24076.beamMomentIyy`, and `Papers.arxiv_2602_24076.beamPolarMoment`:
  cross-sectional area `F`, second moments `I_{ςς}`, `I_{ηη}`, and polar moment `I_t` as 2D
  Bochner integrals over `A_B : Set (EuclideanSpace ℝ (Fin 2))`, with additivity
  `beamPolarMoment_eq_add`, exact area `π R_B²` and strict positivity on circular disks
  `Metric.closedBall 0 R_B`, and vanishing of first moments and product of inertia under
  coordinate reflections.
* `Papers.arxiv_2602_24076.beamEquidistantStress11`,
  `Papers.arxiv_2602_24076.beamEquidistantStress12`,
  `Papers.arxiv_2602_24076.beamEquidistantStress13`,
  `Papers.arxiv_2602_24076.beamSectionForce`, `Papers.arxiv_2602_24076.beamSectionTorque`,
  `Papers.arxiv_2602_24076.beamBendingMoment2`, `Papers.arxiv_2602_24076.beamBendingMoment3`,
  `Papers.arxiv_2602_24076.integral_crossSection_stvkVirtualWork_eq`,
  `Papers.arxiv_2602_24076.integral_closedBall_stvkVirtualWork_eq`,
  `Papers.arxiv_2602_24076.beamStrainEnergyDensity`, `Papers.arxiv_2602_24076.beamStrainEnergy`,
  `Papers.arxiv_2602_24076.beamVirtualWorkIntegrand`, and
  `Papers.arxiv_2602_24076.hasDerivAt_beamStrainEnergyDensity`: hyperelastic Saint
  Venant–Kirchhoff equidistant stresses and section resultants referenced to
  `A = beamMetricScalar R_B ξ`, exact 2D Bochner cross-section reduction, coincidence with the
  inextensible unit-speed formulas when `A = a = 1`, strain energy derivative, and
  reparameterization counterexample `erratum_beamSectionResultants_reparam`.

## Source correspondence

* `beamshell03.tex`, Section 3.2.3 (`964-994`): equidistant Saint
  Venant–Kirchhoff stresses, cross-sectional moments `F, I_{ςς}, I_{ηη}, I_t`, section force and
  moments `N, M^1, M^2, M^3`, and 2D cross-section virtual work reduction.

## Formalization notes

* `beamshell03.tex`, Section 3.2.3 (`967`, `973`, `986`, `arXiv:2602.24076v1`): line `967` prints
  current metric `a` in `\bar{S}^{11}, \bar{S}^{12}, \bar{S}^{13}`, line `973` omits the
  symmetry factor `2` in `2 \bar{S}^{12} δ\bar{ε}_{12} + 2 \bar{S}^{13} δ\bar{ε}_{13}`, and line
  `986` prints `N = (E F / a) ε_{11}`, `M^1 = (μ I_t / √a) κ_1`, `M^2 = (E I_{ςς} / a) κ_2`, and
  `M^3 = (E I_{ηη} / a) κ_3`. In the hyperelastic Saint Venant–Kirchhoff model referenced to the
  undeformed metric `A = A_{11}` (`J_B = √A`, `A^{11} = 1 / A`, `A^{22} = A^{33} = 1`), the exact
  section resultants are `(E F / A²) ε_{11}`, `(μ I_t / A) κ_1`, `(E I_{ςς} / A²) κ_2`, and
  `(E I_{ηη} / A²) κ_3`. The printed current-metric formulas coincide on inextensible unit-speed
  curves (`A = a = 1`) but violate reparameterization invariance when `R_B(ξ) = (2 ξ, 0, 0)`
  (`erratum_beamSectionResultants_reparam`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Measure Metric Real InnerProductSpace Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2602_24076

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Cross-sectional geometric moments and circular disk properties -/

/-- Cross-sectional area `F = ∫_{A_B} 1` of a measurable cross section `A_B ⊆ ℝ²`. -/
def beamCrossArea (A_B : Set ℝ²) : ℝ :=
  ∫ _ in A_B, (1 : ℝ)

theorem beamCrossArea_def (A_B : Set ℝ²) :
    beamCrossArea A_B = ∫ _ in A_B, (1 : ℝ) := by rfl

@[simp, grind =]
theorem beamCrossArea_apply (A_B : Set ℝ²) :
    beamCrossArea A_B = ∫ _ in A_B, (1 : ℝ) := by rfl

/-- Second moment of area `I_{ςς} = ∫_{A_B} ς²` about the `η`-axis (`q.ofLp 1 = ς`). -/
def beamMomentIzz (A_B : Set ℝ²) : ℝ :=
  ∫ q in A_B, (q.ofLp 1) ^ 2

theorem beamMomentIzz_def (A_B : Set ℝ²) :
    beamMomentIzz A_B = ∫ q in A_B, (q.ofLp 1) ^ 2 := by rfl

@[simp, grind =]
theorem beamMomentIzz_apply (A_B : Set ℝ²) :
    beamMomentIzz A_B = ∫ q in A_B, (q.ofLp 1) ^ 2 := by rfl

/-- Second moment of area `I_{ηη} = ∫_{A_B} η²` about the `ς`-axis (`q.ofLp 0 = η`). -/
def beamMomentIyy (A_B : Set ℝ²) : ℝ :=
  ∫ q in A_B, (q.ofLp 0) ^ 2

theorem beamMomentIyy_def (A_B : Set ℝ²) :
    beamMomentIyy A_B = ∫ q in A_B, (q.ofLp 0) ^ 2 := by rfl

@[simp, grind =]
theorem beamMomentIyy_apply (A_B : Set ℝ²) :
    beamMomentIyy A_B = ∫ q in A_B, (q.ofLp 0) ^ 2 := by rfl

/-- Polar moment of inertia `I_t = ∫_{A_B} (η² + ς²)` of a cross section `A_B ⊆ ℝ²`. -/
def beamPolarMoment (A_B : Set ℝ²) : ℝ :=
  ∫ q in A_B, ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2)

theorem beamPolarMoment_def (A_B : Set ℝ²) :
    beamPolarMoment A_B = ∫ q in A_B, ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2) := by rfl

@[simp, grind =]
theorem beamPolarMoment_apply (A_B : Set ℝ²) :
    beamPolarMoment A_B = ∫ q in A_B, ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2) := by rfl

theorem beamCrossArea_nonneg (A_B : Set ℝ²) : 0 ≤ beamCrossArea A_B := by
  rw [beamCrossArea_def]
  exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ zero_le_one)

theorem beamMomentIzz_nonneg (A_B : Set ℝ²) : 0 ≤ beamMomentIzz A_B := by
  rw [beamMomentIzz_def]
  exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun q ↦ sq_nonneg (q.ofLp 1))

theorem beamMomentIyy_nonneg (A_B : Set ℝ²) : 0 ≤ beamMomentIyy A_B := by
  rw [beamMomentIyy_def]
  exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun q ↦ sq_nonneg (q.ofLp 0))

theorem beamPolarMoment_nonneg (A_B : Set ℝ²) : 0 ≤ beamPolarMoment A_B := by
  rw [beamPolarMoment_def]
  exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun q ↦
    add_nonneg (sq_nonneg (q.ofLp 0)) (sq_nonneg (q.ofLp 1)))

/-- Polar moment additivity `I_t = I_{ηη} + I_{ςς}` when both second-moment integrands are
integrable on `A_B`. -/
theorem beamPolarMoment_eq_add {A_B : Set ℝ²}
    (h0 : IntegrableOn (fun q : ℝ² ↦ (q.ofLp 0) ^ 2) A_B)
    (h1 : IntegrableOn (fun q : ℝ² ↦ (q.ofLp 1) ^ 2) A_B) :
    beamPolarMoment A_B = beamMomentIyy A_B + beamMomentIzz A_B := by
  rw [beamPolarMoment_def, beamMomentIyy_def, beamMomentIzz_def, ← integral_add h0 h1]

/-- Polar moment additivity `I_t = I_{ηη} + I_{ςς}` on any compact cross section `A_B ⊆ ℝ²`. -/
theorem beamPolarMoment_eq_add_of_isCompact {A_B : Set ℝ²} (hK : IsCompact A_B) :
    beamPolarMoment A_B = beamMomentIyy A_B + beamMomentIzz A_B := by
  have hc0 : Continuous (fun q : ℝ² ↦ (q.ofLp 0) ^ 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2
  have hc1 : Continuous (fun q : ℝ² ↦ (q.ofLp 1) ^ 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2
  exact beamPolarMoment_eq_add (hc0.continuousOn.integrableOn_compact hK)
    (hc1.continuousOn.integrableOn_compact hK)

/-- First coordinate reflection `(η, ς) ↦ (-η, ς)` as a linear isometry equivalence on `ℝ²`. -/
private def reflectCoord0 : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun q := toLp 2 ![-q.ofLp 0, q.ofLp 1]
  invFun q := toLp 2 ![-q.ofLp 0, q.ofLp 1]
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c q := by ext i; fin_cases i <;> simp [mul_neg]
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

/-- Second coordinate reflection `(η, ς) ↦ (η, -ς)` as a linear isometry equivalence on `ℝ²`. -/
private def reflectCoord1 : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun q := toLp 2 ![q.ofLp 0, -q.ofLp 1]
  invFun q := toLp 2 ![q.ofLp 0, -q.ofLp 1]
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c q := by ext i; fin_cases i <;> simp [mul_neg]
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

private theorem integral_eq_zero_of_isometry_odd (R : ℝ² ≃ₗᵢ[ℝ] ℝ²) {A_B : Set ℝ²}
    (hinv : R ⁻¹' A_B = A_B) {f : ℝ² → ℝ} (hint : IntegrableOn f A_B)
    (hodd : ∀ q, f (R q) = -f q) :
    ∫ q in A_B, f q = 0 := by
  let e := R.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := R.measurePreserving
  have he_pre : e ⁻¹' A_B = A_B := hinv
  have h1 : ∫ q in A_B, f q = ∫ q in A_B, f (R q) := by
    have hpull := hmp.setIntegral_preimage_emb e.measurableEmbedding f A_B
    rw [he_pre] at hpull
    exact hpull.symm
  have hintR : IntegrableOn (fun q ↦ f (R q)) A_B := by
    have hinte :=
      (hmp.integrableOn_comp_preimage e.measurableEmbedding (f := f) (s := A_B)).2 hint
    rw [he_pre] at hinte
    exact hinte
  have hadd : (∫ q in A_B, f q + f (R q)) = (∫ q in A_B, f q) + ∫ q in A_B, f (R q) :=
    integral_add hint hintR
  have hzero : (∫ q in A_B, f q + f (R q)) = 0 := by
    simp only [hodd, add_neg_cancel, integral_zero]
  linarith

/-- Vanishing of the first moment `∫_{A_B} η = 0` on any cross section symmetric under
`(η, ς) ↦ (-η, ς)` on which `η` is integrable. -/
theorem setIntegral_coord0_eq_zero_of_symm {A_B : Set ℝ²}
    (hint : IntegrableOn (fun q : ℝ² ↦ q.ofLp 0) A_B)
    (hsym : ∀ q : ℝ², toLp 2 ![-q.ofLp 0, q.ofLp 1] ∈ A_B ↔ q ∈ A_B) :
    ∫ q in A_B, q.ofLp 0 = 0 :=
  integral_eq_zero_of_isometry_odd reflectCoord0 (Set.ext hsym) hint fun q ↦ by
    simp [reflectCoord0]

/-- Vanishing of the first moment `∫_{A_B} ς = 0` on any cross section symmetric under
`(η, ς) ↦ (η, -ς)` on which `ς` is integrable. -/
theorem setIntegral_coord1_eq_zero_of_symm {A_B : Set ℝ²}
    (hint : IntegrableOn (fun q : ℝ² ↦ q.ofLp 1) A_B)
    (hsym : ∀ q : ℝ², toLp 2 ![q.ofLp 0, -q.ofLp 1] ∈ A_B ↔ q ∈ A_B) :
    ∫ q in A_B, q.ofLp 1 = 0 :=
  integral_eq_zero_of_isometry_odd reflectCoord1 (Set.ext hsym) hint fun q ↦ by
    simp [reflectCoord1]

/-- Vanishing of the product of inertia `∫_{A_B} η ς = 0` on any cross section symmetric under
`(η, ς) ↦ (-η, ς)` on which `η ς` is integrable. -/
theorem setIntegral_coord0_mul_coord1_eq_zero_of_symm {A_B : Set ℝ²}
    (hint : IntegrableOn (fun q : ℝ² ↦ q.ofLp 0 * q.ofLp 1) A_B)
    (hsym : ∀ q : ℝ², toLp 2 ![-q.ofLp 0, q.ofLp 1] ∈ A_B ↔ q ∈ A_B) :
    ∫ q in A_B, q.ofLp 0 * q.ofLp 1 = 0 :=
  integral_eq_zero_of_isometry_odd reflectCoord0 (Set.ext hsym) hint fun q ↦ by
    simp [reflectCoord0]

/-- Vanishing of the first moment `∫_{A_B} η = 0` on any compact cross section symmetric under
`(η, ς) ↦ (-η, ς)`. -/
theorem setIntegral_coord0_eq_zero_of_isCompact_symm {A_B : Set ℝ²} (hK : IsCompact A_B)
    (hsym : ∀ q : ℝ², toLp 2 ![-q.ofLp 0, q.ofLp 1] ∈ A_B ↔ q ∈ A_B) :
    ∫ q in A_B, q.ofLp 0 = 0 := by
  have hc0 : Continuous (fun q : ℝ² ↦ q.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  exact setIntegral_coord0_eq_zero_of_symm (hc0.continuousOn.integrableOn_compact hK) hsym

/-- Vanishing of the first moment `∫_{A_B} ς = 0` on any compact cross section symmetric under
`(η, ς) ↦ (η, -ς)`. -/
theorem setIntegral_coord1_eq_zero_of_isCompact_symm {A_B : Set ℝ²} (hK : IsCompact A_B)
    (hsym : ∀ q : ℝ², toLp 2 ![q.ofLp 0, -q.ofLp 1] ∈ A_B ↔ q ∈ A_B) :
    ∫ q in A_B, q.ofLp 1 = 0 := by
  have hc1 : Continuous (fun q : ℝ² ↦ q.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact setIntegral_coord1_eq_zero_of_symm (hc1.continuousOn.integrableOn_compact hK) hsym

/-- Vanishing of the product of inertia `∫_{A_B} η ς = 0` on any compact cross section symmetric
under `(η, ς) ↦ (-η, ς)`. -/
theorem setIntegral_coord0_mul_coord1_eq_zero_of_isCompact_symm {A_B : Set ℝ²}
    (hK : IsCompact A_B)
    (hsym : ∀ q : ℝ², toLp 2 ![-q.ofLp 0, q.ofLp 1] ∈ A_B ↔ q ∈ A_B) :
    ∫ q in A_B, q.ofLp 0 * q.ofLp 1 = 0 := by
  have hc0 : Continuous (fun q : ℝ² ↦ q.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun q : ℝ² ↦ q.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hc01 : Continuous (fun q : ℝ² ↦ q.ofLp 0 * q.ofLp 1) := hc0.mul hc1
  exact setIntegral_coord0_mul_coord1_eq_zero_of_symm
    (hc01.continuousOn.integrableOn_compact hK) hsym

/-- Exact area `F = π * R_B ^ 2` of the circular cross section `Metric.closedBall 0 R_B`
(`0 ≤ R_B`). -/
theorem beamCrossArea_closedBall_eq {R_B : ℝ} (hR : 0 ≤ R_B) :
    beamCrossArea (Metric.closedBall (0 : ℝ²) R_B) = π * R_B ^ 2 := by
  rw [beamCrossArea_def, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- Strict positivity `0 < F` of the circular cross-sectional area for `0 < R_B`. -/
theorem beamCrossArea_closedBall_pos {R_B : ℝ} (hR : 0 < R_B) :
    0 < beamCrossArea (Metric.closedBall (0 : ℝ²) R_B) := by
  rw [beamCrossArea_closedBall_eq hR.le]
  positivity

/-- Vanishing of first moments and product of inertia on the circular cross section
`Metric.closedBall 0 R_B`. -/
theorem closedBall_firstMoments_and_product_eq_zero (R_B : ℝ) :
    (∫ q in Metric.closedBall (0 : ℝ²) R_B, q.ofLp 0) = 0 ∧
      (∫ q in Metric.closedBall (0 : ℝ²) R_B, q.ofLp 1) = 0 ∧
      (∫ q in Metric.closedBall (0 : ℝ²) R_B, q.ofLp 0 * q.ofLp 1) = 0 := by
  have hs0 : ∀ q : ℝ²,
      toLp 2 ![-q.ofLp 0, q.ofLp 1] ∈ Metric.closedBall (0 : ℝ²) R_B ↔
        q ∈ Metric.closedBall (0 : ℝ²) R_B := fun q ↦ by
    simp only [mem_closedBall_zero_iff]
    change ‖reflectCoord0 q‖ ≤ R_B ↔ ‖q‖ ≤ R_B
    rw [reflectCoord0.norm_map]
  have hs1 : ∀ q : ℝ²,
      toLp 2 ![q.ofLp 0, -q.ofLp 1] ∈ Metric.closedBall (0 : ℝ²) R_B ↔
        q ∈ Metric.closedBall (0 : ℝ²) R_B := fun q ↦ by
    simp only [mem_closedBall_zero_iff]
    change ‖reflectCoord1 q‖ ≤ R_B ↔ ‖q‖ ≤ R_B
    rw [reflectCoord1.norm_map]
  have hK : IsCompact (Metric.closedBall (0 : ℝ²) R_B) := isCompact_closedBall (0 : ℝ²) R_B
  exact ⟨setIntegral_coord0_eq_zero_of_isCompact_symm hK hs0,
    setIntegral_coord1_eq_zero_of_isCompact_symm hK hs1,
    setIntegral_coord0_mul_coord1_eq_zero_of_isCompact_symm hK hs0⟩

/-- Strict positivity of `I_{ηη}`, `I_{ςς}`, and `I_t` on the circular cross section
`Metric.closedBall 0 R_B` (`0 < R_B`). -/
theorem beamMoments_closedBall_pos {R_B : ℝ} (hR : 0 < R_B) :
    0 < beamMomentIyy (Metric.closedBall (0 : ℝ²) R_B) ∧
      0 < beamMomentIzz (Metric.closedBall (0 : ℝ²) R_B) ∧
      0 < beamPolarMoment (Metric.closedBall (0 : ℝ²) R_B) := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ²) R_B) := isCompact_closedBall (0 : ℝ²) R_B
  have pos_coord : ∀ i : Fin 2, 0 < ∫ q in Metric.closedBall (0 : ℝ²) R_B, (q.ofLp i) ^ 2 := by
    intro i
    have hcont : Continuous (fun q : ℝ² ↦ (q.ofLp i) ^ 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).pow 2
    have hint : IntegrableOn (fun q : ℝ² ↦ (q.ofLp i) ^ 2) (Metric.closedBall (0 : ℝ²) R_B) :=
      hcont.continuousOn.integrableOn_compact hK
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (f := fun q : ℝ² ↦ (q.ofLp i) ^ 2)
      (Filter.Eventually.of_forall fun q : ℝ² ↦ sq_nonneg (q.ofLp i)) hint]
    let p₀ : ℝ² := EuclideanSpace.single i (R_B / 2)
    have hsub : Metric.ball p₀ (R_B / 4) ⊆
        Function.support (fun q : ℝ² ↦ (q.ofLp i) ^ 2) ∩ Metric.closedBall (0 : ℝ²) R_B := by
      intro q hq
      rw [mem_ball, dist_eq_norm] at hq
      refine ⟨?_, ?_⟩
      · rw [Function.mem_support, ne_eq, sq_eq_zero_iff]
        intro hqi
        have hdiff_sq : ((q - p₀).ofLp i) ^ 2 ≤ ‖q - p₀‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          fin_cases i <;> simp [sq_nonneg]
        have hp₀i : p₀.ofLp i = R_B / 2 := by simp [p₀]
        have hval : (q - p₀).ofLp i = -(R_B / 2) := by
          rw [PiLp.sub_apply, hqi, hp₀i, zero_sub]
        rw [hval] at hdiff_sq
        nlinarith [norm_nonneg (q - p₀)]
      · rw [mem_closedBall_zero_iff]
        have hp₀_norm : ‖p₀‖ = R_B / 2 := by
          rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
        have htri : ‖q‖ ≤ ‖p₀‖ + ‖q - p₀‖ := norm_le_insert' q p₀
        linarith
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume p₀ (by linarith)) (measure_mono hsub)
  have h0 : 0 < beamMomentIyy (Metric.closedBall (0 : ℝ²) R_B) := by
    rw [beamMomentIyy_def]; exact pos_coord 0
  have h1 : 0 < beamMomentIzz (Metric.closedBall (0 : ℝ²) R_B) := by
    rw [beamMomentIzz_def]; exact pos_coord 1
  have hpol : 0 < beamPolarMoment (Metric.closedBall (0 : ℝ²) R_B) := by
    rw [beamPolarMoment_eq_add_of_isCompact hK]
    exact add_pos h0 h1
  exact ⟨h0, h1, hpol⟩

/-! ### Equidistant Saint Venant–Kirchhoff stresses, section resultants, and strain energy -/

/-- Equidistant axial second Piola–Kirchhoff stress `\bar{S}^{11} = (E / A²) \bar{ε}_{11}`
referenced to the undeformed metric scalar `A`. -/
def beamEquidistantStress11 (E A barEps11 : ℝ) : ℝ :=
  (E / A ^ 2) * barEps11

theorem beamEquidistantStress11_def (E A barEps11 : ℝ) :
    beamEquidistantStress11 E A barEps11 = (E / A ^ 2) * barEps11 := by rfl

@[simp, grind =]
theorem beamEquidistantStress11_apply (E A barEps11 : ℝ) :
    beamEquidistantStress11 E A barEps11 = (E / A ^ 2) * barEps11 := by rfl

/-- Equidistant shear second Piola–Kirchhoff stress `\bar{S}^{12} = (2 μ / A) \bar{ε}_{12}`
referenced to the undeformed metric scalar `A`. -/
def beamEquidistantStress12 (μ A barEps12 : ℝ) : ℝ :=
  (2 * μ / A) * barEps12

theorem beamEquidistantStress12_def (μ A barEps12 : ℝ) :
    beamEquidistantStress12 μ A barEps12 = (2 * μ / A) * barEps12 := by rfl

@[simp, grind =]
theorem beamEquidistantStress12_apply (μ A barEps12 : ℝ) :
    beamEquidistantStress12 μ A barEps12 = (2 * μ / A) * barEps12 := by rfl

/-- Equidistant shear second Piola–Kirchhoff stress `\bar{S}^{13} = (2 μ / A) \bar{ε}_{13}`
referenced to the undeformed metric scalar `A`. -/
def beamEquidistantStress13 (μ A barEps13 : ℝ) : ℝ :=
  (2 * μ / A) * barEps13

theorem beamEquidistantStress13_def (μ A barEps13 : ℝ) :
    beamEquidistantStress13 μ A barEps13 = (2 * μ / A) * barEps13 := by rfl

@[simp, grind =]
theorem beamEquidistantStress13_apply (μ A barEps13 : ℝ) :
    beamEquidistantStress13 μ A barEps13 = (2 * μ / A) * barEps13 := by rfl

/-- Hyperelastic axial section force resultant `N = (E F / A²) ε_{11}`. -/
def beamSectionForce (E F A ε₁₁ : ℝ) : ℝ :=
  (E * F / A ^ 2) * ε₁₁

theorem beamSectionForce_def (E F A ε₁₁ : ℝ) :
    beamSectionForce E F A ε₁₁ = (E * F / A ^ 2) * ε₁₁ := by rfl

@[simp, grind =]
theorem beamSectionForce_apply (E F A ε₁₁ : ℝ) :
    beamSectionForce E F A ε₁₁ = (E * F / A ^ 2) * ε₁₁ := by rfl

/-- Hyperelastic torsional section moment resultant `M¹ = (μ I_t / A) κ₁`. -/
def beamSectionTorque (μ I_t A κ₁ : ℝ) : ℝ :=
  (μ * I_t / A) * κ₁

theorem beamSectionTorque_def (μ I_t A κ₁ : ℝ) :
    beamSectionTorque μ I_t A κ₁ = (μ * I_t / A) * κ₁ := by rfl

@[simp, grind =]
theorem beamSectionTorque_apply (μ I_t A κ₁ : ℝ) :
    beamSectionTorque μ I_t A κ₁ = (μ * I_t / A) * κ₁ := by rfl

/-- Hyperelastic second bending moment resultant `M² = (E I_{ςς} / A²) κ₂`. -/
def beamBendingMoment2 (E I_zz A κ₂ : ℝ) : ℝ :=
  (E * I_zz / A ^ 2) * κ₂

theorem beamBendingMoment2_def (E I_zz A κ₂ : ℝ) :
    beamBendingMoment2 E I_zz A κ₂ = (E * I_zz / A ^ 2) * κ₂ := by rfl

@[simp, grind =]
theorem beamBendingMoment2_apply (E I_zz A κ₂ : ℝ) :
    beamBendingMoment2 E I_zz A κ₂ = (E * I_zz / A ^ 2) * κ₂ := by rfl

/-- Hyperelastic third bending moment resultant `M³ = (E I_{ηη} / A²) κ₃`. -/
def beamBendingMoment3 (E I_yy A κ₃ : ℝ) : ℝ :=
  (E * I_yy / A ^ 2) * κ₃

theorem beamBendingMoment3_def (E I_yy A κ₃ : ℝ) :
    beamBendingMoment3 E I_yy A κ₃ = (E * I_yy / A ^ 2) * κ₃ := by rfl

@[simp, grind =]
theorem beamBendingMoment3_apply (E I_yy A κ₃ : ℝ) :
    beamBendingMoment3 E I_yy A κ₃ = (E * I_yy / A ^ 2) * κ₃ := by rfl

/-- **Exact 2D Bochner cross-section integration of Saint Venant–Kirchhoff virtual work.**
Integrating the symmetric 3D tensor contraction `\bar{S}^{11} δ\bar{ε}_{11} +
2 \bar{S}^{12} δ\bar{ε}_{12} + 2 \bar{S}^{13} δ\bar{ε}_{13}` over any compact centroidal
principal-axis cross section `A_B ⊆ ℝ²` (`∫ η = ∫ ς = ∫ η ς = 0`) yields
`N δε_{11} + M¹ δκ₁ + M² δκ₂ + M³ δκ₃`. -/
theorem integral_crossSection_stvkVirtualWork_eq
    (E μ A ε₁₁ κ₁ κ₂ κ₃ δε₁₁ δκ₁ δκ₂ δκ₃ : ℝ) {A_B : Set ℝ²}
    (hK : IsCompact A_B)
    (hm0 : ∫ q in A_B, q.ofLp 0 = 0)
    (hm1 : ∫ q in A_B, q.ofLp 1 = 0)
    (hm01 : ∫ q in A_B, q.ofLp 0 * q.ofLp 1 = 0) :
    (∫ q in A_B,
      (beamEquidistantStress11 E A (ε₁₁ - q.ofLp 0 * κ₃ + q.ofLp 1 * κ₂) *
          (δε₁₁ - q.ofLp 0 * δκ₃ + q.ofLp 1 * δκ₂) +
        2 * beamEquidistantStress12 μ A (-(1 / 2 : ℝ) * q.ofLp 1 * κ₁) *
          (-(1 / 2 : ℝ) * q.ofLp 1 * δκ₁) +
        2 * beamEquidistantStress13 μ A ((1 / 2 : ℝ) * q.ofLp 0 * κ₁) *
          ((1 / 2 : ℝ) * q.ofLp 0 * δκ₁))) =
      beamSectionForce E (beamCrossArea A_B) A ε₁₁ * δε₁₁ +
        beamSectionTorque μ (beamPolarMoment A_B) A κ₁ * δκ₁ +
        beamBendingMoment2 E (beamMomentIzz A_B) A κ₂ * δκ₂ +
        beamBendingMoment3 E (beamMomentIyy A_B) A κ₃ * δκ₃ := by
  let c_const : ℝ := (E / A ^ 2) * ε₁₁ * δε₁₁
  let c_η : ℝ := -((E / A ^ 2) * (ε₁₁ * δκ₃ + κ₃ * δε₁₁))
  let c_ς : ℝ := (E / A ^ 2) * (ε₁₁ * δκ₂ + κ₂ * δε₁₁)
  let c_ης : ℝ := -((E / A ^ 2) * (κ₃ * δκ₂ + κ₂ * δκ₃))
  let c_η2 : ℝ := (E / A ^ 2) * κ₃ * δκ₃
  let c_ς2 : ℝ := (E / A ^ 2) * κ₂ * δκ₂
  let c_pol : ℝ := (μ / A) * κ₁ * δκ₁
  have hpoly : ∀ q : ℝ²,
      beamEquidistantStress11 E A (ε₁₁ - q.ofLp 0 * κ₃ + q.ofLp 1 * κ₂) *
          (δε₁₁ - q.ofLp 0 * δκ₃ + q.ofLp 1 * δκ₂) +
        2 * beamEquidistantStress12 μ A (-(1 / 2 : ℝ) * q.ofLp 1 * κ₁) *
          (-(1 / 2 : ℝ) * q.ofLp 1 * δκ₁) +
        2 * beamEquidistantStress13 μ A ((1 / 2 : ℝ) * q.ofLp 0 * κ₁) *
          ((1 / 2 : ℝ) * q.ofLp 0 * δκ₁) =
        (((((c_const * (1 : ℝ) + c_η * q.ofLp 0) + c_ς * q.ofLp 1) +
          c_ης * (q.ofLp 0 * q.ofLp 1)) + c_η2 * (q.ofLp 0) ^ 2) +
          c_ς2 * (q.ofLp 1) ^ 2) + c_pol * ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2) := fun q ↦ by
    simp only [beamEquidistantStress11_apply, beamEquidistantStress12_apply,
      beamEquidistantStress13_apply, c_const, c_η, c_ς, c_ης, c_η2, c_ς2, c_pol]
    ring
  simp_rw [hpoly]
  have hc0 : Continuous (fun q : ℝ² ↦ q.ofLp 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun q : ℝ² ↦ q.ofLp 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hi_1 : IntegrableOn (fun _ : ℝ² ↦ c_const * (1 : ℝ)) A_B :=
    (continuous_const.mul continuous_const).continuousOn.integrableOn_compact hK
  have hi_η : IntegrableOn (fun q : ℝ² ↦ c_η * q.ofLp 0) A_B :=
    (continuous_const.mul hc0).continuousOn.integrableOn_compact hK
  have hi_ς : IntegrableOn (fun q : ℝ² ↦ c_ς * q.ofLp 1) A_B :=
    (continuous_const.mul hc1).continuousOn.integrableOn_compact hK
  have hi_ης : IntegrableOn (fun q : ℝ² ↦ c_ης * (q.ofLp 0 * q.ofLp 1)) A_B :=
    (continuous_const.mul (hc0.mul hc1)).continuousOn.integrableOn_compact hK
  have hi_η2 : IntegrableOn (fun q : ℝ² ↦ c_η2 * (q.ofLp 0) ^ 2) A_B :=
    (continuous_const.mul (hc0.pow 2)).continuousOn.integrableOn_compact hK
  have hi_ς2 : IntegrableOn (fun q : ℝ² ↦ c_ς2 * (q.ofLp 1) ^ 2) A_B :=
    (continuous_const.mul (hc1.pow 2)).continuousOn.integrableOn_compact hK
  have hi_pol : IntegrableOn (fun q : ℝ² ↦ c_pol * ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2)) A_B :=
    (continuous_const.mul ((hc0.pow 2).add (hc1.pow 2))).continuousOn.integrableOn_compact hK
  let f₁ : ℝ² → ℝ := fun _ ↦ c_const * (1 : ℝ)
  let f₂ : ℝ² → ℝ := fun q ↦ c_η * q.ofLp 0
  let f₃ : ℝ² → ℝ := fun q ↦ c_ς * q.ofLp 1
  let f₄ : ℝ² → ℝ := fun q ↦ c_ης * (q.ofLp 0 * q.ofLp 1)
  let f₅ : ℝ² → ℝ := fun q ↦ c_η2 * (q.ofLp 0) ^ 2
  let f₆ : ℝ² → ℝ := fun q ↦ c_ς2 * (q.ofLp 1) ^ 2
  let f₇ : ℝ² → ℝ := fun q ↦ c_pol * ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2)
  have h12 : IntegrableOn (f₁ + f₂) A_B := hi_1.add hi_η
  have h123 : IntegrableOn (f₁ + f₂ + f₃) A_B := h12.add hi_ς
  have h1234 : IntegrableOn (f₁ + f₂ + f₃ + f₄) A_B := h123.add hi_ης
  have h12345 : IntegrableOn (f₁ + f₂ + f₃ + f₄ + f₅) A_B := h1234.add hi_η2
  have h123456 : IntegrableOn (f₁ + f₂ + f₃ + f₄ + f₅ + f₆) A_B := h12345.add hi_ς2
  change (∫ q in A_B, (f₁ + f₂ + f₃ + f₄ + f₅ + f₆) q + f₇ q) = _
  rw [integral_add h123456 hi_pol]
  change (∫ q in A_B, (f₁ + f₂ + f₃ + f₄ + f₅) q + f₆ q) + _ = _
  rw [integral_add h12345 hi_ς2]
  change (∫ q in A_B, (f₁ + f₂ + f₃ + f₄) q + f₅ q) + _ + _ = _
  rw [integral_add h1234 hi_η2]
  change (∫ q in A_B, (f₁ + f₂ + f₃) q + f₄ q) + _ + _ + _ = _
  rw [integral_add h123 hi_ης]
  change (∫ q in A_B, (f₁ + f₂) q + f₃ q) + _ + _ + _ + _ = _
  rw [integral_add h12 hi_ς]
  change (∫ q in A_B, f₁ q + f₂ q) + _ + _ + _ + _ + _ = _
  rw [integral_add hi_1 hi_η]
  dsimp only [f₁, f₂, f₃, f₄, f₅, f₆, f₇]
  simp only [integral_const_mul, hm0, hm1, hm01, mul_zero, add_zero,
    ← beamCrossArea_def, ← beamMomentIyy_def, ← beamMomentIzz_def, ← beamPolarMoment_def,
    beamSectionForce_apply, beamSectionTorque_apply, beamBendingMoment2_apply,
    beamBendingMoment3_apply, c_const, c_η2, c_ς2, c_pol]
  ring

/-- **Unconditional circular-disk specialization** of the 2D Bochner cross-section virtual work
integral on `Metric.closedBall (0 : ℝ²) R_B` with zero extra moment-vanishing hypotheses. -/
theorem integral_closedBall_stvkVirtualWork_eq
    (E μ A R_B ε₁₁ κ₁ κ₂ κ₃ δε₁₁ δκ₁ δκ₂ δκ₃ : ℝ) :
    let A_B := Metric.closedBall (0 : ℝ²) R_B
    (∫ q in A_B,
      (beamEquidistantStress11 E A (ε₁₁ - q.ofLp 0 * κ₃ + q.ofLp 1 * κ₂) *
          (δε₁₁ - q.ofLp 0 * δκ₃ + q.ofLp 1 * δκ₂) +
        2 * beamEquidistantStress12 μ A (-(1 / 2 : ℝ) * q.ofLp 1 * κ₁) *
          (-(1 / 2 : ℝ) * q.ofLp 1 * δκ₁) +
        2 * beamEquidistantStress13 μ A ((1 / 2 : ℝ) * q.ofLp 0 * κ₁) *
          ((1 / 2 : ℝ) * q.ofLp 0 * δκ₁))) =
      beamSectionForce E (beamCrossArea A_B) A ε₁₁ * δε₁₁ +
        beamSectionTorque μ (beamPolarMoment A_B) A κ₁ * δκ₁ +
        beamBendingMoment2 E (beamMomentIzz A_B) A κ₂ * δκ₂ +
        beamBendingMoment3 E (beamMomentIyy A_B) A κ₃ * δκ₃ := by
  obtain ⟨hm0, hm1, hm01⟩ := closedBall_firstMoments_and_product_eq_zero R_B
  exact integral_crossSection_stvkVirtualWork_eq E μ A ε₁₁ κ₁ κ₂ κ₃ δε₁₁ δκ₁ δκ₂ δκ₃
    (isCompact_closedBall (0 : ℝ²) R_B) hm0 hm1 hm01

/-- On unit-speed inextensible curves (`A = 1` and `a = 1`), the hyperelastic section resultants
coincide identically with `(E F / a) ε_{11}`, `(μ I_t / √a) κ₁`, `(E I_{ςς} / a) κ₂`, and
`(E I_{ηη} / a) κ₃`. -/
theorem beamSectionResultants_unitSpeed_inextensible_eq
    (E μ F I_t I_zz I_yy ε₁₁ κ₁ κ₂ κ₃ : ℝ) {A a : ℝ} (hA : A = 1) (ha : a = 1) :
    beamSectionForce E F A ε₁₁ = (E * F / a) * ε₁₁ ∧
      beamSectionTorque μ I_t A κ₁ = (μ * I_t / √a) * κ₁ ∧
      beamBendingMoment2 E I_zz A κ₂ = (E * I_zz / a) * κ₂ ∧
      beamBendingMoment3 E I_yy A κ₃ = (E * I_yy / a) * κ₃ := by
  subst hA; subst ha
  simp [beamSectionForce_apply, beamSectionTorque_apply, beamBendingMoment2_apply,
    beamBendingMoment3_apply]

/-- **Counterexample (reparameterization & finite-stretch discrepancy in printed section
resultants)**: on a straight beam parameterized by `R_B(ξ) = (2 ξ, 0, 0)` stretched to
`r_B(ξ) = (3 ξ, 0, 0)` with circular cross section `Metric.closedBall 0 R_disk` (`0 < R_disk`,
`0 < E`, `0 < μ`), `A = 4`, `J_B = 2`, `a = 9`, `j_B = 3`, `ε_{11} = 5 / 2`: all four hyperelastic
section resultants `beamSectionForce E F A ε₁₁`, `beamSectionTorque μ I_t A 1`,
`beamBendingMoment2 E I_zz A 1`, and `beamBendingMoment3 E I_yy A 1` strictly differ from the
printed current-metric expressions `(E F / a) ε₁₁`, `(μ I_t / √a) * 1`, `(E I_zz / a) * 1`, and
`(E I_yy / a) * 1`, while under `s = 2 ξ` (`ds / dξ = J_B = 2`) the hyperelastic integrand
satisfies the exact Jacobian pullback law `N(ξ) ε_{11}(ξ) J_B = 2 * N_unit(s) ε_{11,unit}(s)`. -/
theorem erratum_beamSectionResultants_reparam {E μ R_disk : ℝ}
    (hE : 0 < E) (hμ : 0 < μ) (hR : 0 < R_disk) (ξ : ℝ) :
    let R_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![2 * s, 0, 0]
    let r_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![3 * s, 0, 0]
    let A_B := Metric.closedBall (0 : ℝ²) R_disk
    let F := beamCrossArea A_B
    let I_zz := beamMomentIzz A_B
    let I_yy := beamMomentIyy A_B
    let I_t := beamPolarMoment A_B
    let A := beamMetricScalar R_B ξ
    let a := beamMetricScalar r_B ξ
    let ε₁₁ := beamAxialStrain R_B r_B ξ
    0 < beamJacobian R_B ξ ∧ 0 < beamJacobian r_B ξ ∧
      A = 4 ∧ a = 9 ∧ ε₁₁ = 5 / 2 ∧
      beamSectionForce E F A ε₁₁ ≠ (E * F / a) * ε₁₁ ∧
      beamSectionTorque μ I_t A 1 ≠ (μ * I_t / √a) * 1 ∧
      beamBendingMoment2 E I_zz A 1 ≠ (E * I_zz / a) * 1 ∧
      beamBendingMoment3 E I_yy A 1 ≠ (E * I_yy / a) * 1 ∧
      beamSectionForce E F A ε₁₁ * ε₁₁ * beamJacobian R_B ξ =
        2 * (beamSectionForce E F 1 (5 / 8 : ℝ) * (5 / 8 : ℝ)) := by
  intro R_B r_B A_B F I_zz I_yy I_t A a ε₁₁
  have hlin : ∀ c : ℝ, beamTangentVec (fun s : ℝ ↦ (toLp 2 ![c * s, 0, 0] : ℝ³)) ξ =
      toLp 2 ![c, 0, 0] := fun c ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ c * s) c ξ := by simpa using (hasDerivAt_id ξ).const_mul c
    have hf : HasFDerivWithinAt (fun s : ℝ ↦ (toLp 2 ![c * s, 0, 0] : ℝ³))
        (ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![c, 0, 0] : ℝ³)) univ ξ := by
      rw [hasFDerivWithinAt_euclidean]
      intro i
      have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
          ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![c, 0, 0] : ℝ³) =
          ContinuousLinearMap.toSpanSingleton ℝ (![c, 0, 0] i) := by ext; simp
      rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
      fin_cases i
      · simpa using hc
      · simpa using hasDerivAt_const ξ (0 : ℝ)
      · simpa using hasDerivAt_const ξ (0 : ℝ)
    exact (hasDerivWithinAt_univ.mp (hasDerivWithinAt_iff_hasFDerivWithinAt.mpr hf)).deriv
  have hdR : beamTangentVec R_B ξ = toLp 2 ![2, 0, 0] := hlin 2
  have hdr : beamTangentVec r_B ξ = toLp 2 ![3, 0, 0] := hlin 3
  have hA_val : A = 4 := by
    change ⟪beamTangentVec R_B ξ, beamTangentVec R_B ξ⟫ = 4
    rw [real_inner_self_eq_norm_sq, hdR, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp; norm_num
  have ha_val : a = 9 := by
    change ⟪beamTangentVec r_B ξ, beamTangentVec r_B ξ⟫ = 9
    rw [real_inner_self_eq_norm_sq, hdr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp; norm_num
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hjR_val : beamJacobian R_B ξ = 2 := by
    rw [beamJacobian_eq_sqrt, show beamMetricScalar R_B ξ = 4 from hA_val, hsq4]
  have hjr_val : beamJacobian r_B ξ = 3 := by
    rw [beamJacobian_eq_sqrt, show beamMetricScalar r_B ξ = 9 from ha_val, hsq9]
  have hε_val : ε₁₁ = 5 / 2 := by
    change (1 / 2 : ℝ) * (a - A) = 5 / 2
    rw [ha_val, hA_val]; norm_num
  have hF_pos : 0 < F := beamCrossArea_closedBall_pos hR
  obtain ⟨hIyy_pos, hIzz_pos, hIt_pos⟩ := beamMoments_closedBall_pos hR
  refine ⟨by linarith, by linarith, hA_val, ha_val, hε_val, ?_, ?_, ?_, ?_, ?_⟩
  · rw [beamSectionForce_apply, hA_val, ha_val, hε_val]
    intro heq
    have hEF : 0 < E * F := mul_pos hE hF_pos
    linarith
  · rw [beamSectionTorque_apply, hA_val, ha_val, hsq9]
    intro heq
    have hμIt : 0 < μ * I_t := mul_pos hμ hIt_pos
    linarith
  · rw [beamBendingMoment2_apply, hA_val, ha_val]
    intro heq
    have hEIzz : 0 < E * I_zz := mul_pos hE hIzz_pos
    linarith
  · rw [beamBendingMoment3_apply, hA_val, ha_val]
    intro heq
    have hEIyy : 0 < E * I_yy := mul_pos hE hIyy_pos
    linarith
  · rw [beamSectionForce_apply, beamSectionForce_apply, hA_val, hε_val, hjR_val]
    ring

/-- Pointwise hyperelastic Bernoulli–Euler beam strain energy density per unit parametric
coordinate `ξ`:
`(1 / 2) * (N ε_{11} + M¹ κ₁ + M² κ₂ + M³ κ₃) * J_B`. -/
def beamStrainEnergyDensity (E μ : ℝ) (A_B : Set ℝ²) (A J_B ε₁₁ κ₁ κ₂ κ₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (beamSectionForce E (beamCrossArea A_B) A ε₁₁ * ε₁₁ +
      beamSectionTorque μ (beamPolarMoment A_B) A κ₁ * κ₁ +
      beamBendingMoment2 E (beamMomentIzz A_B) A κ₂ * κ₂ +
      beamBendingMoment3 E (beamMomentIyy A_B) A κ₃ * κ₃) * J_B

theorem beamStrainEnergyDensity_def (E μ : ℝ) (A_B : Set ℝ²) (A J_B ε₁₁ κ₁ κ₂ κ₃ : ℝ) :
    beamStrainEnergyDensity E μ A_B A J_B ε₁₁ κ₁ κ₂ κ₃ =
      (1 / 2 : ℝ) *
        (beamSectionForce E (beamCrossArea A_B) A ε₁₁ * ε₁₁ +
          beamSectionTorque μ (beamPolarMoment A_B) A κ₁ * κ₁ +
          beamBendingMoment2 E (beamMomentIzz A_B) A κ₂ * κ₂ +
          beamBendingMoment3 E (beamMomentIyy A_B) A κ₃ * κ₃) * J_B := by rfl

@[simp, grind =]
theorem beamStrainEnergyDensity_apply (E μ : ℝ) (A_B : Set ℝ²) (A J_B ε₁₁ κ₁ κ₂ κ₃ : ℝ) :
    beamStrainEnergyDensity E μ A_B A J_B ε₁₁ κ₁ κ₂ κ₃ =
      (1 / 2 : ℝ) *
        (beamSectionForce E (beamCrossArea A_B) A ε₁₁ * ε₁₁ +
          beamSectionTorque μ (beamPolarMoment A_B) A κ₁ * κ₁ +
          beamBendingMoment2 E (beamMomentIzz A_B) A κ₂ * κ₂ +
          beamBendingMoment3 E (beamMomentIyy A_B) A κ₃ * κ₃) * J_B := by rfl

/-- Total Bernoulli–Euler beam strain energy integrated along `L_B ⊆ ℝ`. -/
def beamStrainEnergy (E μ : ℝ) (L_B : Set ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B a_2 a_3 : ℝ → ℝ³) : ℝ :=
  ∫ ξ in L_B,
    beamStrainEnergyDensity E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
      (beamAxialStrain R_B r_B ξ)
      (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a_2 a_3 ξ))
      (beamBendingStrain2 R_B A_3 r_B a_3 ξ)
      (beamBendingStrain3 R_B A_2 r_B a_2 ξ)

theorem beamStrainEnergy_def (E μ : ℝ) (L_B : Set ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B a_2 a_3 : ℝ → ℝ³) :
    beamStrainEnergy E μ L_B A_B R_B A_2 A_3 r_B a_2 a_3 =
      ∫ ξ in L_B,
        beamStrainEnergyDensity E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_B ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a_2 a_3 ξ))
          (beamBendingStrain2 R_B A_3 r_B a_3 ξ)
          (beamBendingStrain3 R_B A_2 r_B a_2 ξ) := by rfl

/-- Pointwise Bernoulli–Euler beam internal virtual work integrand per unit parametric coordinate:
`(N δε_{11} + M¹ δκ₁ + M² δκ₂ + M³ δκ₃) * J_B`. -/
def beamVirtualWorkIntegrand (E μ : ℝ) (A_B : Set ℝ²)
    (A J_B ε₁₁ κ₁ κ₂ κ₃ δε₁₁ δκ₁ δκ₂ δκ₃ : ℝ) : ℝ :=
  (beamSectionForce E (beamCrossArea A_B) A ε₁₁ * δε₁₁ +
    beamSectionTorque μ (beamPolarMoment A_B) A κ₁ * δκ₁ +
    beamBendingMoment2 E (beamMomentIzz A_B) A κ₂ * δκ₂ +
    beamBendingMoment3 E (beamMomentIyy A_B) A κ₃ * δκ₃) * J_B

theorem beamVirtualWorkIntegrand_def (E μ : ℝ) (A_B : Set ℝ²)
    (A J_B ε₁₁ κ₁ κ₂ κ₃ δε₁₁ δκ₁ δκ₂ δκ₃ : ℝ) :
    beamVirtualWorkIntegrand E μ A_B A J_B ε₁₁ κ₁ κ₂ κ₃ δε₁₁ δκ₁ δκ₂ δκ₃ =
      (beamSectionForce E (beamCrossArea A_B) A ε₁₁ * δε₁₁ +
        beamSectionTorque μ (beamPolarMoment A_B) A κ₁ * δκ₁ +
        beamBendingMoment2 E (beamMomentIzz A_B) A κ₂ * δκ₂ +
        beamBendingMoment3 E (beamMomentIyy A_B) A κ₃ * δκ₃) * J_B := by rfl

@[simp, grind =]
theorem beamVirtualWorkIntegrand_apply (E μ : ℝ) (A_B : Set ℝ²)
    (A J_B ε₁₁ κ₁ κ₂ κ₃ δε₁₁ δκ₁ δκ₂ δκ₃ : ℝ) :
    beamVirtualWorkIntegrand E μ A_B A J_B ε₁₁ κ₁ κ₂ κ₃ δε₁₁ δκ₁ δκ₂ δκ₃ =
      (beamSectionForce E (beamCrossArea A_B) A ε₁₁ * δε₁₁ +
        beamSectionTorque μ (beamPolarMoment A_B) A κ₁ * δκ₁ +
        beamBendingMoment2 E (beamMomentIzz A_B) A κ₂ * δκ₂ +
        beamBendingMoment3 E (beamMomentIyy A_B) A κ₃ * δκ₃) * J_B := by rfl

/-- Differentiating `beamStrainEnergyDensity` along any differentiable strain path
`(ε₁₁(t), κ₁(t), κ₂(t), κ₃(t))` yields `beamVirtualWorkIntegrand`. -/
theorem hasDerivAt_beamStrainEnergyDensity
    (E μ : ℝ) (A_B : Set ℝ²) (A J_B : ℝ)
    {ε₁₁ κ₁ κ₂ κ₃ : ℝ → ℝ} {δε₁₁ δκ₁ δκ₂ δκ₃ t₀ : ℝ}
    (hε : HasDerivAt ε₁₁ δε₁₁ t₀) (hκ₁ : HasDerivAt κ₁ δκ₁ t₀)
    (hκ₂ : HasDerivAt κ₂ δκ₂ t₀) (hκ₃ : HasDerivAt κ₃ δκ₃ t₀) :
    HasDerivAt
      (fun t ↦ beamStrainEnergyDensity E μ A_B A J_B (ε₁₁ t) (κ₁ t) (κ₂ t) (κ₃ t))
      (beamVirtualWorkIntegrand E μ A_B A J_B (ε₁₁ t₀) (κ₁ t₀) (κ₂ t₀) (κ₃ t₀)
        δε₁₁ δκ₁ δκ₂ δκ₃) t₀ := by
  have hF : HasDerivAt (fun t ↦ beamSectionForce E (beamCrossArea A_B) A (ε₁₁ t) * ε₁₁ t)
      (2 * beamSectionForce E (beamCrossArea A_B) A (ε₁₁ t₀) * δε₁₁) t₀ := by
    refine (((hε.const_mul (E * beamCrossArea A_B / A ^ 2)).mul hε)).congr_deriv ?_
    simp only [beamSectionForce_apply]; ring
  have hT : HasDerivAt (fun t ↦ beamSectionTorque μ (beamPolarMoment A_B) A (κ₁ t) * κ₁ t)
      (2 * beamSectionTorque μ (beamPolarMoment A_B) A (κ₁ t₀) * δκ₁) t₀ := by
    refine (((hκ₁.const_mul (μ * beamPolarMoment A_B / A)).mul hκ₁)).congr_deriv ?_
    simp only [beamSectionTorque_apply]; ring
  have hM2 : HasDerivAt (fun t ↦ beamBendingMoment2 E (beamMomentIzz A_B) A (κ₂ t) * κ₂ t)
      (2 * beamBendingMoment2 E (beamMomentIzz A_B) A (κ₂ t₀) * δκ₂) t₀ := by
    refine (((hκ₂.const_mul (E * beamMomentIzz A_B / A ^ 2)).mul hκ₂)).congr_deriv ?_
    simp only [beamBendingMoment2_apply]; ring
  have hM3 : HasDerivAt (fun t ↦ beamBendingMoment3 E (beamMomentIyy A_B) A (κ₃ t) * κ₃ t)
      (2 * beamBendingMoment3 E (beamMomentIyy A_B) A (κ₃ t₀) * δκ₃) t₀ := by
    refine (((hκ₃.const_mul (E * beamMomentIyy A_B / A ^ 2)).mul hκ₃)).congr_deriv ?_
    simp only [beamBendingMoment3_apply]; ring
  refine ((((hF.add hT).add hM2).add hM3).const_mul (1 / 2 : ℝ) |>.mul_const J_B).congr_deriv ?_
  simp only [beamVirtualWorkIntegrand_apply]; ring

end Papers.arxiv_2602_24076
end
