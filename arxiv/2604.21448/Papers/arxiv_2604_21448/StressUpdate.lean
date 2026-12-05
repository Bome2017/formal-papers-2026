module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Sachith Dunatunga, Ken
   Kamrin, "Continuum granular flow model with restitution-derived viscoelastic damping",
   arXiv:2604.21448 (v3), https://arxiv.org/abs/2604.21448v3, DOI:
   https://doi.org/10.1103/gcml-wkmk. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21448.Constitutive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Regime Viscoelastic–Viscoplastic Stress-Update Algorithm (`arxiv-2604.21448`)

Formalizes Section 3.2 (`\label{sec:modeling}`, lines 622–695) of Chandra, Dunatunga, and Kamrin
(2026), `arXiv:2604.21448v3`:

1. Incremental deformation kinematics, semi-implicit Jaumann elastic predictor, and rotationally
   neutralized viscoelastic trial stress.
2. Implicit radial return-mapping quadratic solver in `(p, τ)` invariant space incorporating the
   shear viscosity via `G̃ = G + η / Δt`, with strict root localization
   `S₀ < τ^{n+1} < min(τ^{tr}, S₂)` and unique consistency with the `μ(I)` yield law.
3. Co-directionality of the trial deviatoric stress, updated deviatoric stress, and plastic
   strain-rate tensor (`eq:deviatoric_director`), exact algebraic return-mapping equivalence
   (`eq:return_mapping_algebraic`), and viscous-decoupled elastic stress recovery
   (`eq:stress_update`).
4. Unified three-regime state update (open separation, viscoelastic solid, and viscoplastic flow)
   satisfying the Karush–Kuhn–Tucker yield conditions in every regime, together with a concrete
   glass-bead verification witness.

All declarations are proved under standard Lean axioms.

## Main declarations

- Predictor kinematics and trial stress: `incrementalDefGrad`, `updatedDefGrad`,
  `semiImplicitStressStep`, `jaumannElasticPredictor`, `isSymm_jaumannElasticPredictor`,
  `viscoelasticTrialStress`, `isSymm_viscoelasticTrialStress`,
  `viscoelasticTrialStress_conj_orthogonal`.
- Invariant radial return solver: `staticYieldThreshold`, `limitingYieldThreshold`,
  `effectiveShearModulus`, `inertialFactorXi`, `returnAlpha`, `returnCoeffB`, `returnCoeffH`,
  `updatedDeviatoricStress`, `updatedPlasticShearRate`, `returnDiscriminant_eq_sq_add_left`,
  `returnDiscriminant_eq_sq_add_right`, `returnDiscriminant_pos`,
  `updatedDeviatoricStress_eq_sub_sqrt`, `updatedDeviatoricStress_quad_eq_zero`,
  `updatedDeviatoricStress_mem_Ioo`, `updatedPlasticShearRate_pos`,
  `radialReturn_satisfies_muOfI`, `radialReturn_unique`.
- Tensor assembly, co-directionality, and three-regime update: `deviatoricDirector`,
  `updatedPlasticStrainRate`, `assembledStressTensor`, `updatedElasticStress`,
  `StressUpdateResult`, `stressUpdateStep`, `deviatoricDirector_codirectional`,
  `assembledStressTensor_eq_returnMapping`, `updatedElasticStress_eq_elasticCorrector`,
  `semiImplicitStressStep_eq_assembledStressTensor`, `stressUpdateStep_admissible`,
  `stressUpdateStep_glassBead_nonvacuous`.

## Source correspondence

* `article.tex` (`\label{sec:modeling}`, Section 3.2, lines
  622–695):
  - Semi-implicit stress integration and trial predictor (lines 624–642): `incrementalDefGrad`,
    `updatedDefGrad`, `semiImplicitStressStep`, `jaumannElasticPredictor`,
    `viscoelasticTrialStress`, `viscoelasticTrialStress_conj_orthogonal`.
  - Three-regime branching and `eq:mu_i_params` (lines 644–682): `staticYieldThreshold`,
    `limitingYieldThreshold`, `effectiveShearModulus`, `inertialFactorXi`, `returnAlpha`,
    `returnCoeffB`, `returnCoeffH`, `updatedDeviatoricStress`, `updatedPlasticShearRate`,
    `updatedDeviatoricStress_mem_Ioo`, `radialReturn_satisfies_muOfI`, `radialReturn_unique`.
  - `eq:return_mapping_algebraic`, `eq:deviatoric_director`, tensor assembly, and
    `eq:stress_update` (lines 651–692): `deviatoricDirector`, `updatedPlasticStrainRate`,
    `assembledStressTensor`, `updatedElasticStress`, `deviatoricDirector_codirectional`,
    `assembledStressTensor_eq_returnMapping`, `updatedElasticStress_eq_elasticCorrector`,
    `semiImplicitStressStep_eq_assembledStressTensor`, `stressUpdateStep`,
    `stressUpdateStep_admissible`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21448

open Matrix Elasticity
open scoped Matrix.Norms.Frobenius

/-! ### 1. Incremental Kinematics and Viscoelastic Trial Stress -/

/-- Incremental deformation gradient `ΔF^{n+1} = I + Δt L^{n+1}`. -/
def incrementalDefGrad (Δt : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Δt • L

theorem incrementalDefGrad_def (Δt : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    incrementalDefGrad Δt L = 1 + Δt • L := by rfl

@[simp]
theorem incrementalDefGrad_apply (Δt : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    incrementalDefGrad Δt L i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + Δt * L i j := by
  simp [incrementalDefGrad_def]

/-- Multiplicatively updated deformation gradient `F^{n+1} = ΔF^{n+1} F^n`. -/
def updatedDefGrad (Δt : ℝ) (L Fn : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  incrementalDefGrad Δt L * Fn

theorem updatedDefGrad_def (Δt : ℝ) (L Fn : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedDefGrad Δt L Fn = incrementalDefGrad Δt L * Fn := by rfl

@[simp]
theorem updatedDefGrad_apply (Δt : ℝ) (L Fn : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedDefGrad Δt L Fn = (1 + Δt • L) * Fn := by rfl

/-- Semi-implicit viscoelastic–viscoplastic stress integration step combining the Jaumann elastic
increment and Kelvin–Voigt viscous stress on `D^{n+1} - D^{p,n+1}`. -/
def semiImplicitStressStep (K G ϑ η Δt : ℝ)
    (σe D W Dp : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  σe + Δt • (elasticStressRate K G (D - Dp) + W * σe - σe * W) + viscousStress ϑ η (D - Dp)

theorem semiImplicitStressStep_def (K G ϑ η Δt : ℝ)
    (σe D W Dp : Matrix (Fin 3) (Fin 3) ℝ) :
    semiImplicitStressStep K G ϑ η Δt σe D W Dp =
      σe + Δt • (elasticStressRate K G (D - Dp) + W * σe - σe * W) +
        viscousStress ϑ η (D - Dp) := by rfl

/-- First-order Jaumann elastic trial stress operator
`σ^{e,n} + Δt (C : D + W σ^{e,n} - σ^{e,n} W)`. -/
def jaumannElasticPredictor (K G Δt : ℝ) (σe D W : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  σe + Δt • (elasticStressRate K G D + W * σe - σe * W)

theorem jaumannElasticPredictor_def (K G Δt : ℝ) (σe D W : Matrix (Fin 3) (Fin 3) ℝ) :
    jaumannElasticPredictor K G Δt σe D W =
      σe + Δt • (elasticStressRate K G D + W * σe - σe * W) := by rfl

/-- The Jaumann elastic trial stress is symmetric whenever `σe` and `D` are symmetric and `W` is
skew-symmetric. -/
theorem isSymm_jaumannElasticPredictor (K G Δt : ℝ) {σe D W : Matrix (Fin 3) (Fin 3) ℝ}
    (hσe : σe.IsSymm) (hD : D.IsSymm) (hW : Wᵀ = -W) :
    (jaumannElasticPredictor K G Δt σe D W).IsSymm := by
  have hel : (elasticStressRate K G D).IsSymm := by
    rw [elasticStressRate_eq_of_isSymm K G hD]
    exact (Matrix.isSymm_one.smul _).add ((Elasticity.isSymm_deviatoric hD).smul _)
  have hrot : (elasticStressRate K G D + W * σe - σe * W).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_add, transpose_mul, transpose_mul,
      hel.eq, hσe.eq, hW, neg_mul, mul_neg, sub_neg_eq_add]
    abel
  rw [jaumannElasticPredictor_def]
  exact hσe.add (hrot.smul Δt)

/-- Viscoelastic trial stress `Σ̂ + ϑ tr(D) I + 2 η dev(D)` built from a rotationally neutralized
elastic trial stress `Σ̂` and total strain-rate tensor `D`. -/
def viscoelasticTrialStress (ϑ η : ℝ) (σHat D : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  σHat + viscousStress ϑ η D

theorem viscoelasticTrialStress_def (ϑ η : ℝ) (σHat D : Matrix (Fin 3) (Fin 3) ℝ) :
    viscoelasticTrialStress ϑ η σHat D = σHat + viscousStress ϑ η D := by rfl

@[simp]
theorem viscoelasticTrialStress_apply (ϑ η : ℝ) (σHat D : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    viscoelasticTrialStress ϑ η σHat D i j = σHat i j + viscousStress ϑ η D i j := by rfl

/-- Symmetry of the viscoelastic trial stress when `σHat` and `D` are symmetric. -/
theorem isSymm_viscoelasticTrialStress (ϑ η : ℝ) {σHat D : Matrix (Fin 3) (Fin 3) ℝ}
    (hσHat : σHat.IsSymm) (hD : D.IsSymm) :
    (viscoelasticTrialStress ϑ η σHat D).IsSymm :=
  hσHat.add (isSymm_viscousStress ϑ η hD)

/-- Superposed rigid-body / orthogonal frame equivariance of `viscoelasticTrialStress`. -/
theorem viscoelasticTrialStress_conj_orthogonal (ϑ η : ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (σHat D : Matrix (Fin 3) (Fin 3) ℝ) :
    viscoelasticTrialStress ϑ η (Q * σHat * Qᵀ) (Q * D * Qᵀ) =
      Q * viscoelasticTrialStress ϑ η σHat D * Qᵀ := by
  rw [viscoelasticTrialStress_def, viscoelasticTrialStress_def,
    viscousStress_conj_orthogonal ϑ η hQ D, Matrix.mul_add, Matrix.add_mul]

/-! ### 2. Implicit Radial Return-Mapping Solver in Stress-Invariant Space -/

/-- Static frictional yield stress threshold `S₀ = μs p^{tr}`. -/
def staticYieldThreshold (μs pTr : ℝ) : ℝ := μs * pTr

theorem staticYieldThreshold_def (μs pTr : ℝ) : staticYieldThreshold μs pTr = μs * pTr := by rfl

@[simp]
theorem staticYieldThreshold_apply (μs pTr : ℝ) : staticYieldThreshold μs pTr = μs * pTr := by rfl

/-- Asymptotic high-rate frictional yield stress threshold `S₂ = μ₂ p^{tr}`. -/
def limitingYieldThreshold (μ2 pTr : ℝ) : ℝ := μ2 * pTr

theorem limitingYieldThreshold_def (μ2 pTr : ℝ) :
    limitingYieldThreshold μ2 pTr = μ2 * pTr := by rfl

@[simp]
theorem limitingYieldThreshold_apply (μ2 pTr : ℝ) :
    limitingYieldThreshold μ2 pTr = μ2 * pTr := by rfl

/-- Viscosity-augmented effective shear modulus `G̃ = G + η / Δt`. -/
def effectiveShearModulus (G η Δt : ℝ) : ℝ := G + η / Δt

theorem effectiveShearModulus_def (G η Δt : ℝ) :
    effectiveShearModulus G η Δt = G + η / Δt := by rfl

@[simp]
theorem effectiveShearModulus_apply (G η Δt : ℝ) :
    effectiveShearModulus G η Δt = G + η / Δt := by rfl

/-- Micro-inertial scaling parameter `ξ = I₀ / √(d^2 ρs)`. -/
def inertialFactorXi (I0 d ρs : ℝ) : ℝ := I0 / Real.sqrt (d ^ 2 * ρs)

theorem inertialFactorXi_def (I0 d ρs : ℝ) :
    inertialFactorXi I0 d ρs = I0 / Real.sqrt (d ^ 2 * ρs) := by rfl

@[simp]
theorem inertialFactorXi_apply (I0 d ρs : ℝ) :
    inertialFactorXi I0 d ρs = I0 / Real.sqrt (d ^ 2 * ρs) := by rfl

/-- Auxiliary stress-scale parameter `α = ξ G̃ Δt √p^{tr}` in the `μ(I)` radial return solver. -/
def returnAlpha (ξ GTilde Δt pTr : ℝ) : ℝ := ξ * GTilde * Δt * Real.sqrt pTr

theorem returnAlpha_def (ξ GTilde Δt pTr : ℝ) :
    returnAlpha ξ GTilde Δt pTr = ξ * GTilde * Δt * Real.sqrt pTr := by rfl

@[simp]
theorem returnAlpha_apply (ξ GTilde Δt pTr : ℝ) :
    returnAlpha ξ GTilde Δt pTr = ξ * GTilde * Δt * Real.sqrt pTr := by rfl

/-- Linear quadratic-return coefficient `B = S₂ + τ^{tr} + α`. -/
def returnCoeffB (S2 τTr α : ℝ) : ℝ := S2 + τTr + α

theorem returnCoeffB_def (S2 τTr α : ℝ) : returnCoeffB S2 τTr α = S2 + τTr + α := by rfl

@[simp]
theorem returnCoeffB_apply (S2 τTr α : ℝ) : returnCoeffB S2 τTr α = S2 + τTr + α := by rfl

/-- Constant quadratic-return coefficient `H = S₂ τ^{tr} + S₀ α`. -/
def returnCoeffH (S2 τTr S0 α : ℝ) : ℝ := S2 * τTr + S0 * α

theorem returnCoeffH_def (S2 τTr S0 α : ℝ) :
    returnCoeffH S2 τTr S0 α = S2 * τTr + S0 * α := by rfl

@[simp]
theorem returnCoeffH_apply (S2 τTr S0 α : ℝ) :
    returnCoeffH S2 τTr S0 α = S2 * τTr + S0 * α := by rfl

/-- Updated equivalent deviatoric stress `τ^{n+1} = 2 H / (B + √(B^2 - 4 H))`. -/
def updatedDeviatoricStress (B H : ℝ) : ℝ :=
  2 * H / (B + Real.sqrt (B ^ 2 - 4 * H))

theorem updatedDeviatoricStress_def (B H : ℝ) :
    updatedDeviatoricStress B H = 2 * H / (B + Real.sqrt (B ^ 2 - 4 * H)) := by rfl

@[simp]
theorem updatedDeviatoricStress_apply (B H : ℝ) :
    updatedDeviatoricStress B H = 2 * H / (B + Real.sqrt (B ^ 2 - 4 * H)) := by rfl

/-- Updated equivalent plastic shear strain rate `γ̇^{p,n+1} = (τ^{tr} - τ^{n+1}) / (G̃ Δt)`. -/
def updatedPlasticShearRate (τTr τNext GTilde Δt : ℝ) : ℝ :=
  (τTr - τNext) / (GTilde * Δt)

theorem updatedPlasticShearRate_def (τTr τNext GTilde Δt : ℝ) :
    updatedPlasticShearRate τTr τNext GTilde Δt = (τTr - τNext) / (GTilde * Δt) := by rfl

@[simp]
theorem updatedPlasticShearRate_apply (τTr τNext GTilde Δt : ℝ) :
    updatedPlasticShearRate τTr τNext GTilde Δt = (τTr - τNext) / (GTilde * Δt) := by rfl

/-- First sum-of-squares decomposition of the return discriminant `B^2 - 4 H`. -/
theorem returnDiscriminant_eq_sq_add_left (S2 τTr S0 α : ℝ) :
    returnCoeffB S2 τTr α ^ 2 - 4 * returnCoeffH S2 τTr S0 α =
      (S2 - τTr + α) ^ 2 + 4 * α * (τTr - S0) := by
  rw [returnCoeffB_def, returnCoeffH_def]
  ring

/-- Second sum-of-squares decomposition of the return discriminant `B^2 - 4 H`. -/
theorem returnDiscriminant_eq_sq_add_right (S2 τTr S0 α : ℝ) :
    returnCoeffB S2 τTr α ^ 2 - 4 * returnCoeffH S2 τTr S0 α =
      (τTr - S2 + α) ^ 2 + 4 * α * (S2 - S0) := by
  rw [returnCoeffB_def, returnCoeffH_def]
  ring

/-- Strict positivity of the return discriminant in the plastic flowing regime (`S₀ < τ^{tr}`,
`α > 0`). -/
theorem returnDiscriminant_pos {S2 τTr S0 α : ℝ} (hτ : S0 < τTr) (hα : 0 < α) :
    0 < returnCoeffB S2 τTr α ^ 2 - 4 * returnCoeffH S2 τTr S0 α := by
  rw [returnDiscriminant_eq_sq_add_left]
  have h1 : 0 ≤ (S2 - τTr + α) ^ 2 := sq_nonneg _
  have h2 : 0 < 4 * α * (τTr - S0) := by
    have : 0 < τTr - S0 := sub_pos.mpr hτ
    positivity
  linarith

/-- Equivalence between the Citardauq formula `2 H / (B + √(B^2 - 4 H))` and the smaller quadratic
root `(B - √(B^2 - 4 H)) / 2` whenever `B > 0` and `B^2 - 4 H ≥ 0`. -/
theorem updatedDeviatoricStress_eq_sub_sqrt {B H : ℝ} (hB : 0 < B) (hΔ : 0 ≤ B ^ 2 - 4 * H) :
    updatedDeviatoricStress B H = (B - Real.sqrt (B ^ 2 - 4 * H)) / 2 := by
  rw [updatedDeviatoricStress_def]
  have hden : 0 < B + Real.sqrt (B ^ 2 - 4 * H) := add_pos_of_pos_of_nonneg hB (Real.sqrt_nonneg _)
  rw [div_eq_div_iff hden.ne' two_ne_zero]
  have hsq : Real.sqrt (B ^ 2 - 4 * H) ^ 2 = B ^ 2 - 4 * H := Real.sq_sqrt hΔ
  nlinarith

/-- `updatedDeviatoricStress B H` solves the quadratic equation `τ^2 - B τ + H = 0`. -/
theorem updatedDeviatoricStress_quad_eq_zero {B H : ℝ} (hB : 0 < B) (hΔ : 0 ≤ B ^ 2 - 4 * H) :
    updatedDeviatoricStress B H ^ 2 - B * updatedDeviatoricStress B H + H = 0 := by
  rw [updatedDeviatoricStress_eq_sub_sqrt hB hΔ]
  have hsq : Real.sqrt (B ^ 2 - 4 * H) ^ 2 = B ^ 2 - 4 * H := Real.sq_sqrt hΔ
  nlinarith

/-- Strict localization of the updated deviatoric stress in the plastic flowing regime:
`S₀ < τ^{n+1} < min(τ^{tr}, S₂)`. -/
theorem updatedDeviatoricStress_mem_Ioo {S2 τTr S0 α : ℝ} (hS0 : 0 ≤ S0) (hS : S0 < S2)
    (hτ : S0 < τTr) (hα : 0 < α) :
    let B := returnCoeffB S2 τTr α
    let H := returnCoeffH S2 τTr S0 α
    updatedDeviatoricStress B H ∈ Set.Ioo S0 (min τTr S2) := by
  dsimp only
  set B := returnCoeffB S2 τTr α
  set H := returnCoeffH S2 τTr S0 α
  have hB : 0 < B := by dsimp [B]; rw [returnCoeffB_def]; linarith
  have hΔ : 0 < B ^ 2 - 4 * H := returnDiscriminant_pos hτ hα
  rw [updatedDeviatoricStress_eq_sub_sqrt hB hΔ.le, Set.mem_Ioo, lt_min_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hdiff_pos : 0 < B - 2 * S0 := by dsimp [B]; rw [returnCoeffB_def]; linarith
    have hsq_lt : B ^ 2 - 4 * H < (B - 2 * S0) ^ 2 := by
      have hid : (B - 2 * S0) ^ 2 - (B ^ 2 - 4 * H) = 4 * (S2 - S0) * (τTr - S0) := by
        dsimp [B, H]; rw [returnCoeffB_def, returnCoeffH_def]; ring
      have hpos : 0 < 4 * (S2 - S0) * (τTr - S0) :=
        mul_pos (mul_pos (by norm_num) (sub_pos.mpr hS)) (sub_pos.mpr hτ)
      linarith
    have hsqrt_lt : Real.sqrt (B ^ 2 - 4 * H) < B - 2 * S0 :=
      (Real.sqrt_lt' hdiff_pos).mpr hsq_lt
    linarith
  · have hsq_lt : (S2 - τTr + α) ^ 2 < B ^ 2 - 4 * H := by
      dsimp [B, H]; rw [returnDiscriminant_eq_sq_add_left]
      have : 0 < 4 * α * (τTr - S0) :=
        mul_pos (mul_pos (by norm_num) hα) (sub_pos.mpr hτ)
      linarith
    have habs_lt : |S2 - τTr + α| < Real.sqrt (B ^ 2 - 4 * H) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hle := le_abs_self (S2 - τTr + α)
    have hB_eq : B - 2 * τTr = S2 - τTr + α := by dsimp [B]; rw [returnCoeffB_def]; ring
    linarith
  · have hsq_lt : (τTr - S2 + α) ^ 2 < B ^ 2 - 4 * H := by
      dsimp [B, H]; rw [returnDiscriminant_eq_sq_add_right]
      have : 0 < 4 * α * (S2 - S0) :=
        mul_pos (mul_pos (by norm_num) hα) (sub_pos.mpr hS)
      linarith
    have habs_lt : |τTr - S2 + α| < Real.sqrt (B ^ 2 - 4 * H) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hle := le_abs_self (τTr - S2 + α)
    have hB_eq : B - 2 * S2 = τTr - S2 + α := by dsimp [B]; rw [returnCoeffB_def]; ring
    linarith

/-- In the plastic flowing regime, `updatedPlasticShearRate` is strictly positive. -/
theorem updatedPlasticShearRate_pos {S2 τTr S0 α GTilde Δt : ℝ} (hS0 : 0 ≤ S0) (hS : S0 < S2)
    (hτ : S0 < τTr) (hα : 0 < α) (hG : 0 < GTilde) (hΔt : 0 < Δt) :
    0 < updatedPlasticShearRate τTr
      (updatedDeviatoricStress (returnCoeffB S2 τTr α) (returnCoeffH S2 τTr S0 α)) GTilde Δt := by
  have hmem := updatedDeviatoricStress_mem_Ioo hS0 hS hτ hα
  have hlt : updatedDeviatoricStress (returnCoeffB S2 τTr α) (returnCoeffH S2 τTr S0 α) < τTr :=
    hmem.2.trans_le (min_le_left _ _)
  rw [updatedPlasticShearRate_def]
  exact div_pos (sub_pos.mpr hlt) (mul_pos hG hΔt)

/-- Exact consistency of the implicit radial return formula with the `μ(I)` Drucker–Prager yield
criterion and Karush–Kuhn–Tucker conditions. -/
theorem radialReturn_satisfies_muOfI {μs μ2 I0 d ρs GTilde Δt pTr τTr : ℝ}
    (hμs : 0 ≤ μs) (hμ : μs < μ2) (hI0 : 0 < I0) (hd : 0 < d) (hρs : 0 < ρs)
    (hG : 0 < GTilde) (hΔt : 0 < Δt) (hp : 0 < pTr)
    (hτ : staticYieldThreshold μs pTr < τTr) :
    let S0 := staticYieldThreshold μs pTr
    let S2 := limitingYieldThreshold μ2 pTr
    let ξ := inertialFactorXi I0 d ρs
    let α := returnAlpha ξ GTilde Δt pTr
    let τNext := updatedDeviatoricStress (returnCoeffB S2 τTr α) (returnCoeffH S2 τTr S0 α)
    let γDot := updatedPlasticShearRate τTr τNext GTilde Δt
    let I := inertialNumber d ρs pTr γDot
    0 < γDot ∧ 0 < I ∧ τNext = muOfI μs μ2 I0 I * pTr ∧
      IsYieldKKT (muOfI μs μ2 I0 I) pTr τNext γDot := by
  dsimp only
  set S0 := staticYieldThreshold μs pTr
  set S2 := limitingYieldThreshold μ2 pTr
  set ξ := inertialFactorXi I0 d ρs
  set α := returnAlpha ξ GTilde Δt pTr
  set B := returnCoeffB S2 τTr α
  set H := returnCoeffH S2 τTr S0 α
  set τNext := updatedDeviatoricStress B H
  set γDot := updatedPlasticShearRate τTr τNext GTilde Δt
  have hS0 : 0 ≤ S0 := mul_nonneg hμs hp.le
  have hS : S0 < S2 := by
    dsimp [S0, S2]
    rw [staticYieldThreshold_def, limitingYieldThreshold_def]
    exact mul_lt_mul_of_pos_right hμ hp
  have hdρ : 0 < d ^ 2 * ρs := by positivity
  have hsqrt_dρ : 0 < Real.sqrt (d ^ 2 * ρs) := Real.sqrt_pos.mpr hdρ
  have hξ : 0 < ξ := div_pos hI0 hsqrt_dρ
  have hα : 0 < α := by
    dsimp [α]
    rw [returnAlpha_def]
    exact mul_pos (mul_pos (mul_pos hξ hG) hΔt) (Real.sqrt_pos.mpr hp)
  have hB : 0 < B := by dsimp [B]; rw [returnCoeffB_def]; linarith
  have hΔ : 0 < B ^ 2 - 4 * H := returnDiscriminant_pos hτ hα
  have hγ : 0 < γDot := updatedPlasticShearRate_pos hS0 hS hτ hα hG hΔt
  have hτ_lt : τNext < τTr :=
    (updatedDeviatoricStress_mem_Ioo hS0 hS hτ hα).2.trans_le (min_le_left _ _)
  have hI_eq : inertialNumber d ρs pTr γDot = I0 * (τTr - τNext) / α := by
    rw [inertialNumber_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp),
      Real.sqrt_div hdρ.le]
    dsimp [γDot, α, ξ]
    rw [updatedPlasticShearRate_def, returnAlpha_def, inertialFactorXi_def]
    field_simp [hG.ne', hΔt.ne', hsqrt_dρ.ne', (Real.sqrt_pos.mpr hp).ne', hI0.ne']
  have hI_pos : 0 < inertialNumber d ρs pTr γDot := by
    rw [hI_eq]
    exact div_pos (mul_pos hI0 (sub_pos.mpr hτ_lt)) hα
  have hquad : τNext ^ 2 - B * τNext + H = 0 :=
    updatedDeviatoricStress_quad_eq_zero hB hΔ.le
  have hyield : τNext = muOfI μs μ2 I0 (inertialNumber d ρs pTr γDot) * pTr := by
    rw [muOfI_eq_div_add μs μ2 hI_pos hI0, hI_eq]
    have hden1 : I0 * (τTr - τNext) / α + I0 = I0 * (τTr - τNext + α) / α := by
      field_simp [hα.ne']
    have hden_pos : 0 < τTr - τNext + α := by linarith
    rw [hden1]
    have hsimp :
        (μs + (μ2 - μs) * (I0 * (τTr - τNext) / α) / (I0 * (τTr - τNext + α) / α)) * pTr =
          (S2 * (τTr - τNext) + S0 * α) / (τTr - τNext + α) := by
      dsimp [S0, S2]
      rw [staticYieldThreshold_def, limitingYieldThreshold_def]
      field_simp [hα.ne', hI0.ne', hden_pos.ne']
      ring
    rw [hsimp, eq_div_iff hden_pos.ne']
    dsimp [B, H] at hquad
    rw [returnCoeffB_def, returnCoeffH_def] at hquad
    linarith
  refine ⟨hγ, hI_pos, hyield, ?_⟩
  rw [isYieldKKT_iff]
  exact ⟨by rw [hyield, sub_self, mul_zero], hγ.le, by rw [hyield]⟩

/-- Uniqueness of the `μ(I)` radial return solution `(τ^{n+1}, γ̇^{p,n+1})` among all pairs
`(τ, γ̇)` with `γ̇ ≥ 0`. -/
theorem radialReturn_unique {μs μ2 I0 d ρs GTilde Δt pTr τTr τ γDot : ℝ}
    (hμs : 0 ≤ μs) (hμ : μs < μ2) (hI0 : 0 < I0) (hd : 0 < d) (hρs : 0 < ρs)
    (hG : 0 < GTilde) (hΔt : 0 < Δt) (hp : 0 < pTr)
    (hτTr : staticYieldThreshold μs pTr < τTr)
    (hγ : 0 ≤ γDot) (hlin : τ = τTr - GTilde * Δt * γDot)
    (hyield : τ = muOfI μs μ2 I0 (inertialNumber d ρs pTr γDot) * pTr) :
    let S0 := staticYieldThreshold μs pTr
    let S2 := limitingYieldThreshold μ2 pTr
    let ξ := inertialFactorXi I0 d ρs
    let α := returnAlpha ξ GTilde Δt pTr
    τ = updatedDeviatoricStress (returnCoeffB S2 τTr α) (returnCoeffH S2 τTr S0 α) ∧
      γDot = updatedPlasticShearRate τTr τ GTilde Δt := by
  dsimp only
  set S0 := staticYieldThreshold μs pTr
  set S2 := limitingYieldThreshold μ2 pTr
  set ξ := inertialFactorXi I0 d ρs
  set α := returnAlpha ξ GTilde Δt pTr
  set B := returnCoeffB S2 τTr α
  set H := returnCoeffH S2 τTr S0 α
  have hγ_pos : 0 < γDot := by
    rcases eq_or_lt_of_le hγ with rfl | hpos
    · exfalso
      rw [mul_zero, sub_zero] at hlin
      rw [inertialNumber_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp), zero_mul,
        muOfI_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h] at hyield
      dsimp [S0] at hτTr
      rw [staticYieldThreshold_def] at hτTr
      linarith
    · exact hpos
  have hτ_lt : τ < τTr := by
    have : 0 < GTilde * Δt * γDot := mul_pos (mul_pos hG hΔt) hγ_pos
    linarith
  have hdρ : 0 < d ^ 2 * ρs := by positivity
  have hsqrt_dρ : 0 < Real.sqrt (d ^ 2 * ρs) := Real.sqrt_pos.mpr hdρ
  have hξ : 0 < ξ := div_pos hI0 hsqrt_dρ
  have hα : 0 < α := by
    dsimp [α]
    rw [returnAlpha_def]
    exact mul_pos (mul_pos (mul_pos hξ hG) hΔt) (Real.sqrt_pos.mpr hp)
  have hγ_eq : γDot = (τTr - τ) / (GTilde * Δt) := by
    field_simp [hG.ne', hΔt.ne']
    linarith
  have hI_eq : inertialNumber d ρs pTr γDot = I0 * (τTr - τ) / α := by
    rw [inertialNumber_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp), hγ_eq,
      Real.sqrt_div hdρ.le]
    dsimp [α, ξ]
    rw [returnAlpha_def, inertialFactorXi_def]
    field_simp [hG.ne', hΔt.ne', hsqrt_dρ.ne', (Real.sqrt_pos.mpr hp).ne', hI0.ne']
  have hI_pos : 0 < inertialNumber d ρs pTr γDot := by
    rw [hI_eq]
    exact div_pos (mul_pos hI0 (sub_pos.mpr hτ_lt)) hα
  have hquad : τ ^ 2 - B * τ + H = 0 := by
    rw [muOfI_eq_div_add μs μ2 hI_pos hI0, hI_eq] at hyield
    have hden_pos : 0 < τTr - τ + α := by linarith
    have hden1 : I0 * (τTr - τ) / α + I0 = I0 * (τTr - τ + α) / α := by
      field_simp [hα.ne']
    rw [hden1] at hyield
    have hsimp :
        (μs + (μ2 - μs) * (I0 * (τTr - τ) / α) / (I0 * (τTr - τ + α) / α)) * pTr =
          (S2 * (τTr - τ) + S0 * α) / (τTr - τ + α) := by
      dsimp [S0, S2]
      rw [staticYieldThreshold_def, limitingYieldThreshold_def]
      field_simp [hα.ne', hI0.ne', hden_pos.ne']
      ring
    rw [hsimp, eq_div_iff hden_pos.ne'] at hyield
    dsimp [B, H]
    rw [returnCoeffB_def, returnCoeffH_def]
    linarith
  have hS0 : 0 ≤ S0 := mul_nonneg hμs hp.le
  have hB : 0 < B := by
    have hS2 : S0 < S2 := by
      dsimp [S0, S2]
      rw [staticYieldThreshold_def, limitingYieldThreshold_def]
      exact mul_lt_mul_of_pos_right hμ hp
    dsimp [B]; rw [returnCoeffB_def]; linarith
  have hΔ : 0 < B ^ 2 - 4 * H := returnDiscriminant_pos hτTr hα
  set rMinus := (B - Real.sqrt (B ^ 2 - 4 * H)) / 2
  set rPlus := (B + Real.sqrt (B ^ 2 - 4 * H)) / 2
  have hfac : (τ - rMinus) * (τ - rPlus) = 0 := by
    have hsq : Real.sqrt (B ^ 2 - 4 * H) ^ 2 = B ^ 2 - 4 * H := Real.sq_sqrt hΔ.le
    calc (τ - rMinus) * (τ - rPlus)
        = τ ^ 2 - B * τ + (B ^ 2 - Real.sqrt (B ^ 2 - 4 * H) ^ 2) / 4 := by
            dsimp [rMinus, rPlus]; ring
      _ = τ ^ 2 - B * τ + H := by rw [hsq]; ring
      _ = 0 := hquad
  have hτ_ne_plus : τ ≠ rPlus := by
    have hsq_lt : (-(S2 - τTr + α)) ^ 2 < B ^ 2 - 4 * H := by
      rw [neg_sq]
      dsimp [B, H]
      rw [returnDiscriminant_eq_sq_add_left]
      have : 0 < 4 * α * (τTr - S0) :=
        mul_pos (mul_pos (by norm_num) hα) (sub_pos.mpr hτTr)
      linarith
    have habs_lt : |-(S2 - τTr + α)| < Real.sqrt (B ^ 2 - 4 * H) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hle := le_abs_self (-(S2 - τTr + α))
    have hplus_gt : τTr < rPlus := by
      have hB_sub : B - 2 * τTr = S2 - τTr + α := by dsimp [B]; rw [returnCoeffB_def]; ring
      dsimp [rPlus]
      linarith
    exact (hτ_lt.trans hplus_gt).ne
  have hτ_eq : τ = updatedDeviatoricStress B H := by
    rw [updatedDeviatoricStress_eq_sub_sqrt hB hΔ.le]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · dsimp [rMinus] at h1; linarith
    · exact absurd (sub_eq_zero.mp h2) hτ_ne_plus
  exact ⟨hτ_eq, by rw [updatedPlasticShearRate_def]; exact hγ_eq⟩

/-! ### 3. Tensor Co-Directionality, Return Mapping, and Three-Regime Update -/

/-- Unit deviatoric stress director `N = dev(σ^{tr}) / ‖dev(σ^{tr})‖_F`
(`0` when `dev(σ^{tr}) = 0`). -/
def deviatoricDirector (σTr : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := Elasticity.deviatoric σTr
  if ‖s‖ = 0 then 0 else (‖s‖⁻¹) • s

theorem deviatoricDirector_def (σTr : Matrix (Fin 3) (Fin 3) ℝ) :
    deviatoricDirector σTr =
      let s := Elasticity.deviatoric σTr
      if ‖s‖ = 0 then 0 else (‖s‖⁻¹) • s := by rfl

/-- Updated plastic strain-rate tensor `D^{p,n+1} = (γ̇^{p,n+1} / √2) N`. -/
def updatedPlasticStrainRate (γDot : ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (γDot / Real.sqrt 2) • N

theorem updatedPlasticStrainRate_def (γDot : ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedPlasticStrainRate γDot N = (γDot / Real.sqrt 2) • N := by rfl

@[simp]
theorem updatedPlasticStrainRate_apply (γDot : ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    updatedPlasticStrainRate γDot N i j = (γDot / Real.sqrt 2) * N i j := by
  simp [updatedPlasticStrainRate_def]

/-- Reconstructed end-of-step Cauchy stress `(τ^{n+1} / τ^{tr}) dev(σ^{tr}) - p^{n+1} I`. -/
def assembledStressTensor (pNext τTr τNext : ℝ) (σTr : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (τNext / τTr) • Elasticity.deviatoric σTr - pNext • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem assembledStressTensor_def (pNext τTr τNext : ℝ) (σTr : Matrix (Fin 3) (Fin 3) ℝ) :
    assembledStressTensor pNext τTr τNext σTr =
      (τNext / τTr) • Elasticity.deviatoric σTr - pNext • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

/-- Stored elastic Cauchy stress update `σ^{n+1} - ϑ tr(D) I - 2 η (dev(D) - (γ̇ / √2) N)`. -/
def updatedElasticStress (ϑ η γDot : ℝ) (σNext D N : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  σNext - (ϑ * D.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    (2 * η) • (Elasticity.deviatoric D - (γDot / Real.sqrt 2) • N)

theorem updatedElasticStress_def (ϑ η γDot : ℝ) (σNext D N : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedElasticStress ϑ η γDot σNext D N =
      σNext - (ϑ * D.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (2 * η) • (Elasticity.deviatoric D - (γDot / Real.sqrt 2) • N) := by rfl

/-- Symmetry, trace-free property, and unit Frobenius norm of `deviatoricDirector` for symmetric
`σTr` with `equivDeviatoricStress σTr > 0`. -/
theorem deviatoricDirector_props {σTr : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σTr.IsSymm)
    (hτ : 0 < equivDeviatoricStress σTr) :
    (deviatoricDirector σTr).IsSymm ∧
      (deviatoricDirector σTr).trace = 0 ∧
      Elasticity.deviatoric (deviatoricDirector σTr) = deviatoricDirector σTr ∧
      ‖deviatoricDirector σTr‖ = 1 := by
  have hnorm_eq : ‖Elasticity.deviatoric σTr‖ = Real.sqrt 2 * equivDeviatoricStress σTr :=
    norm_deviatoric_eq_sqrt_two_mul_equivDeviatoricStress hσ
  have hnorm_pos : 0 < ‖Elasticity.deviatoric σTr‖ := by
    rw [hnorm_eq]; positivity
  have hdir : deviatoricDirector σTr =
      (‖Elasticity.deviatoric σTr‖⁻¹) • Elasticity.deviatoric σTr := by
    rw [deviatoricDirector_def]; dsimp only
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnorm_pos.ne'
  rw [hdir]
  have htr : ((‖Elasticity.deviatoric σTr‖⁻¹) • Elasticity.deviatoric σTr).trace = 0 := by
    rw [trace_smul, Elasticity.trace_deviatoric, smul_zero]
  refine ⟨(Elasticity.isSymm_deviatoric hσ).smul _, htr,
    Elasticity.deviatoric_eq_self_iff.mpr htr, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
    inv_mul_cancel₀ hnorm_pos.ne']

/-- Exact invariants of `assembledStressTensor`: when `σTr` is symmetric with `τTr > 0` and
`τNext ≥ 0`, `meanPressure` equals `pNext` and `equivDeviatoricStress` equals `τNext`. -/
theorem invariants_assembledStressTensor {pNext τTr τNext : ℝ} {σTr : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σTr.IsSymm) (hτTr : 0 < equivDeviatoricStress σTr)
    (hτEq : τTr = equivDeviatoricStress σTr) (hτNext : 0 ≤ τNext) :
    (assembledStressTensor pNext τTr τNext σTr).IsSymm ∧
      Elasticity.deviatoric (assembledStressTensor pNext τTr τNext σTr) =
        (τNext / τTr) • Elasticity.deviatoric σTr ∧
      meanPressure (assembledStressTensor pNext τTr τNext σTr) = pNext ∧
      equivDeviatoricStress (assembledStressTensor pNext τTr τNext σTr) = τNext := by
  have hsymm : (assembledStressTensor pNext τTr τNext σTr).IsSymm := by
    rw [assembledStressTensor_def]
    exact ((Elasticity.isSymm_deviatoric hσ).smul _).sub (Matrix.isSymm_one.smul _)
  have hdev : Elasticity.deviatoric (assembledStressTensor pNext τTr τNext σTr) =
      (τNext / τTr) • Elasticity.deviatoric σTr := by
    rw [assembledStressTensor_def, Elasticity.deviatoric_sub, Elasticity.deviatoric_smul,
      Elasticity.deviatoric_deviatoric, Elasticity.deviatoric_smul, Elasticity.deviatoric_one,
      smul_zero, sub_zero]
  have hp : meanPressure (assembledStressTensor pNext τTr τNext σTr) = pNext := by
    rw [meanPressure_def, Elasticity.tensorInvariant1_def, assembledStressTensor_def,
      trace_sub, trace_smul, Elasticity.trace_deviatoric, smul_zero, trace_smul, trace_one,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hτ : equivDeviatoricStress (assembledStressTensor pNext τTr τNext σTr) = τNext := by
    have hτTr' : 0 < τTr := by rwa [hτEq]
    have hnorm := norm_deviatoric_eq_sqrt_two_mul_equivDeviatoricStress hsymm
    have hnormTr := norm_deviatoric_eq_sqrt_two_mul_equivDeviatoricStress hσ
    rw [hdev, norm_smul, Real.norm_eq_abs, hnormTr, ← hτEq,
      abs_of_nonneg (div_nonneg hτNext hτTr'.le)] at hnorm
    have hrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hcancel : (τNext / τTr) * (Real.sqrt 2 * τTr) = Real.sqrt 2 * τNext := by
      field_simp [hτTr'.ne']
    rw [hcancel] at hnorm
    exact mul_left_cancel₀ hrt2.ne' hnorm.symm
  exact ⟨hsymm, hdev, hp, hτ⟩

/-- Co-directionality of the trial deviatoric stress, updated deviatoric stress, and plastic
strain-rate tensor (`eq:deviatoric_director`), together with consistency with
`plasticFlowRateTensor`. -/
theorem deviatoricDirector_codirectional {pNext τNext γDot : ℝ} {σTr : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σTr.IsSymm) (hτTr : 0 < equivDeviatoricStress σTr) (hτNext : 0 < τNext)
    (hγ : 0 < γDot) :
    let τTr := equivDeviatoricStress σTr
    let N := deviatoricDirector σTr
    let σNext := assembledStressTensor pNext τTr τNext σTr
    let Dp := updatedPlasticStrainRate γDot N
    (‖Elasticity.deviatoric σNext‖⁻¹) • Elasticity.deviatoric σNext = N ∧
      (‖Elasticity.deviatoric Dp‖⁻¹) • Elasticity.deviatoric Dp = N ∧
      Dp = plasticFlowRateTensor σNext γDot := by
  dsimp only
  set τTr := equivDeviatoricStress σTr
  set N := deviatoricDirector σTr
  set σNext := assembledStressTensor pNext τTr τNext σTr
  set Dp := updatedPlasticStrainRate γDot N
  obtain ⟨_, _, hdevN, hnormN⟩ := deviatoricDirector_props hσ hτTr
  obtain ⟨hsymmNext, hdevNext, _, hτNext_eq⟩ :=
    invariants_assembledStressTensor hσ hτTr rfl hτNext.le
  have hnormTr : ‖Elasticity.deviatoric σTr‖ = Real.sqrt 2 * τTr :=
    norm_deviatoric_eq_sqrt_two_mul_equivDeviatoricStress hσ
  have hnormTr_pos : 0 < ‖Elasticity.deviatoric σTr‖ := by rw [hnormTr]; positivity
  have hN_eq : N = (‖Elasticity.deviatoric σTr‖⁻¹) • Elasticity.deviatoric σTr := by
    dsimp [N]; rw [deviatoricDirector_def]; dsimp only
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnormTr_pos.ne'
  have hratio_pos : 0 < τNext / τTr := div_pos hτNext hτTr
  have h1 : (‖Elasticity.deviatoric σNext‖⁻¹) • Elasticity.deviatoric σNext = N := by
    rw [hdevNext, norm_smul, Real.norm_eq_abs, abs_of_pos hratio_pos, mul_inv, smul_smul]
    have hmul : (τNext / τTr)⁻¹ * ‖Elasticity.deviatoric σTr‖⁻¹ * (τNext / τTr) =
        ‖Elasticity.deviatoric σTr‖⁻¹ := by
      field_simp [hratio_pos.ne', hnormTr_pos.ne']
    rw [hmul, ← hN_eq]
  have hdevDp : Elasticity.deviatoric Dp = Dp := by
    dsimp [Dp]; rw [updatedPlasticStrainRate_def, Elasticity.deviatoric_smul, hdevN]
  have hscale_pos : 0 < γDot / Real.sqrt 2 := div_pos hγ (by positivity)
  have h2 : (‖Elasticity.deviatoric Dp‖⁻¹) • Elasticity.deviatoric Dp = N := by
    rw [hdevDp]
    dsimp [Dp]
    rw [updatedPlasticStrainRate_def, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos,
      hnormN, mul_one, inv_smul_smul₀ hscale_pos.ne']
  have h3 : Dp = plasticFlowRateTensor σNext γDot := by
    rw [plasticFlowRateTensor_def]; dsimp only
    rw [hτNext_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hτNext.ne', hdevNext]
    dsimp [Dp]
    rw [updatedPlasticStrainRate_def, hN_eq, hnormTr, smul_smul, smul_smul]
    congr 1
    have hrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc γDot / Real.sqrt 2 * (Real.sqrt 2 * τTr)⁻¹
        = γDot / ((Real.sqrt 2 * Real.sqrt 2) * τTr) := by
            field_simp [hrt2, hτTr.ne']
      _ = γDot / (2 * τNext) * (τNext / τTr) := by
            rw [hsq]
            field_simp [hτNext.ne', hτTr.ne']
  exact ⟨h1, h2, h3⟩

/-- Algebraic equivalence between invariant stress assembly and the tensor return-mapping step
`σ^{tr} - Δt (C : Dp) - ϑ tr(Dp) I - 2 η dev(Dp)` (`eq:return_mapping_algebraic`). -/
theorem assembledStressTensor_eq_returnMapping (K G ϑ η Δt τNext : ℝ)
    {σTr : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σTr.IsSymm) (hτTr : 0 < equivDeviatoricStress σTr)
    (hGΔt : effectiveShearModulus G η Δt * Δt ≠ 0) (hΔt : Δt ≠ 0) :
    let pTr := meanPressure σTr
    let τTr := equivDeviatoricStress σTr
    let γDot := updatedPlasticShearRate τTr τNext (effectiveShearModulus G η Δt) Δt
    let Dp := updatedPlasticStrainRate γDot (deviatoricDirector σTr)
    assembledStressTensor pTr τTr τNext σTr =
      σTr - Δt • elasticStressRate K G Dp -
        (ϑ * Dp.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (2 * η) • Elasticity.deviatoric Dp := by
  dsimp only
  set pTr := meanPressure σTr
  set τTr := equivDeviatoricStress σTr
  set γDot := updatedPlasticShearRate τTr τNext (effectiveShearModulus G η Δt) Δt
  set N := deviatoricDirector σTr
  set Dp := updatedPlasticStrainRate γDot N
  obtain ⟨hsymmN, htrN, hdevN, _⟩ := deviatoricDirector_props hσ hτTr
  have hsymmDp : Dp.IsSymm := by dsimp [Dp]; rw [updatedPlasticStrainRate_def]; exact hsymmN.smul _
  have htrDp : Dp.trace = 0 := by
    dsimp [Dp]; rw [updatedPlasticStrainRate_def, trace_smul, htrN, smul_zero]
  have hdevDp : Elasticity.deviatoric Dp = Dp :=
    Elasticity.deviatoric_eq_self_iff.mpr htrDp
  have helDp : elasticStressRate K G Dp = (2 * G) • Dp := by
    rw [elasticStressRate_eq_of_isSymm K G hsymmDp, htrDp, mul_zero, zero_smul, zero_add, hdevDp]
  have hnormTr : ‖Elasticity.deviatoric σTr‖ = Real.sqrt 2 * τTr :=
    norm_deviatoric_eq_sqrt_two_mul_equivDeviatoricStress hσ
  have hnormTr_pos : 0 < ‖Elasticity.deviatoric σTr‖ := by rw [hnormTr]; positivity
  have hDp_eq : Dp = ((τTr - τNext) / (2 * (G * Δt + η) * τTr)) • Elasticity.deviatoric σTr := by
    dsimp [Dp, N, γDot]
    rw [updatedPlasticStrainRate_def, deviatoricDirector_def]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnormTr_pos.ne', hnormTr, updatedPlasticShearRate_def,
      effectiveShearModulus_def, smul_smul]
    congr 1
    have hrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hGeff : G * Δt + η ≠ 0 := by
      rw [effectiveShearModulus_def] at hGΔt
      intro h0
      apply hGΔt
      field_simp [hΔt]
      linarith
    calc (τTr - τNext) / ((G + η / Δt) * Δt) / Real.sqrt 2 * (Real.sqrt 2 * τTr)⁻¹
        = (τTr - τNext) / ((G * Δt + η) * (Real.sqrt 2 * Real.sqrt 2) * τTr) := by
            field_simp [hΔt, hrt2, hτTr.ne', hGeff]
      _ = (τTr - τNext) / (2 * (G * Δt + η) * τTr) := by rw [hsq]; ring
  have hσTr_decomp : σTr = Elasticity.deviatoric σTr - pTr • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    dsimp [pTr]
    rw [meanPressure_def, Elasticity.tensorInvariant1_def, Elasticity.deviatoric_def,
      Fintype.card_fin, Nat.cast_ofNat, smul_smul]
    have hscalar_p : -(1 / 3 : ℝ) * σTr.trace = -((3 : ℝ)⁻¹ * σTr.trace) := by ring
    rw [hscalar_p, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hGeff : G * Δt + η ≠ 0 := by
    rw [effectiveShearModulus_def] at hGΔt
    intro h0
    apply hGΔt
    field_simp [hΔt]
    linarith
  have hGeff' : Δt * G + η ≠ 0 := by intro h0; exact hGeff (by linarith)
  set c := (τTr - τNext) / (2 * (G * Δt + η) * τTr)
  have hscalar : τNext / τTr = 1 - Δt * (2 * G) * c - (2 * η) * c := by
    dsimp [c]
    field_simp [hτTr.ne', hGeff, hGeff']
    ring
  rw [helDp, htrDp, mul_zero, zero_smul, sub_zero, hdevDp, assembledStressTensor_def, hDp_eq,
    smul_smul, smul_smul, smul_smul, hscalar, sub_smul, sub_smul, one_smul]
  calc Elasticity.deviatoric σTr - (Δt * (2 * G) * c) • Elasticity.deviatoric σTr -
        (2 * η * c) • Elasticity.deviatoric σTr - pTr • 1
      = (Elasticity.deviatoric σTr - pTr • 1) -
          (Δt * (2 * G) * c) • Elasticity.deviatoric σTr -
          (2 * η * c) • Elasticity.deviatoric σTr := by abel
    _ = σTr - (Δt * (2 * G) * c) • Elasticity.deviatoric σTr -
          (2 * η * c) • Elasticity.deviatoric σTr := by rw [← hσTr_decomp]

/-- Viscous decoupling of the stored elastic stress (`eq:stress_update`): recovering `σ^{e,n+1}`
from `σ^{n+1}` cancels the bulk and shear viscosities `(ϑ, η)` identically, yielding pure elastic
return `Σ̂ - Δt (C : D^{p,n+1})`. -/
theorem updatedElasticStress_eq_elasticCorrector (K G ϑ η Δt τNext : ℝ)
    {σHat D : Matrix (Fin 3) (Fin 3) ℝ} (hσHat : σHat.IsSymm) (hD : D.IsSymm)
    (hτTr : 0 < equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D))
    (hGΔt : effectiveShearModulus G η Δt * Δt ≠ 0) (hΔt : Δt ≠ 0) :
    let σTr := viscoelasticTrialStress ϑ η σHat D
    let pTr := meanPressure σTr
    let τTr := equivDeviatoricStress σTr
    let N := deviatoricDirector σTr
    let γDot := updatedPlasticShearRate τTr τNext (effectiveShearModulus G η Δt) Δt
    let Dp := updatedPlasticStrainRate γDot N
    let σNext := assembledStressTensor pTr τTr τNext σTr
    updatedElasticStress ϑ η γDot σNext D N = σHat - Δt • elasticStressRate K G Dp ∧
      σNext = updatedElasticStress ϑ η γDot σNext D N + viscousStress ϑ η (D - Dp) := by
  dsimp only
  set σTr := viscoelasticTrialStress ϑ η σHat D
  set pTr := meanPressure σTr
  set τTr := equivDeviatoricStress σTr
  set N := deviatoricDirector σTr
  set γDot := updatedPlasticShearRate τTr τNext (effectiveShearModulus G η Δt) Δt
  set Dp := updatedPlasticStrainRate γDot N
  set σNext := assembledStressTensor pTr τTr τNext σTr
  have hσTr : σTr.IsSymm := isSymm_viscoelasticTrialStress ϑ η hσHat hD
  obtain ⟨_, htrN, hdevN, _⟩ := deviatoricDirector_props hσTr hτTr
  have htrDp : Dp.trace = 0 := by
    dsimp [Dp]; rw [updatedPlasticStrainRate_def, trace_smul, htrN, smul_zero]
  have hdevDp : Elasticity.deviatoric Dp = Dp :=
    Elasticity.deviatoric_eq_self_iff.mpr htrDp
  have hret : σNext = σTr - Δt • elasticStressRate K G Dp -
      (ϑ * Dp.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (2 * η) • Elasticity.deviatoric Dp :=
    assembledStressTensor_eq_returnMapping K G ϑ η Δt τNext hσTr hτTr hGΔt hΔt
  have h1 : updatedElasticStress ϑ η γDot σNext D N = σHat - Δt • elasticStressRate K G Dp := by
    rw [updatedElasticStress_def, hret]
    dsimp only [σTr]
    rw [viscoelasticTrialStress_def, viscousStress_def, htrDp, mul_zero, zero_smul, sub_zero,
      hdevDp]
    dsimp only [Dp]
    rw [updatedPlasticStrainRate_def, smul_sub]
    abel
  refine ⟨h1, ?_⟩
  rw [updatedElasticStress_def, viscousStress_def, trace_sub, htrDp, sub_zero,
    Elasticity.deviatoric_sub, hdevDp]
  dsimp only [Dp]
  rw [updatedPlasticStrainRate_def]
  abel

/-- When the elastic trial state is `jaumannElasticPredictor`, `assembledStressTensor` agrees
identically with the semi-implicit update `semiImplicitStressStep`. -/
theorem semiImplicitStressStep_eq_assembledStressTensor (K G ϑ η Δt τNext : ℝ)
    {σe D W : Matrix (Fin 3) (Fin 3) ℝ} (hσe : σe.IsSymm) (hD : D.IsSymm) (hW : Wᵀ = -W)
    (hτTr : 0 < equivDeviatoricStress
      (viscoelasticTrialStress ϑ η (jaumannElasticPredictor K G Δt σe D W) D))
    (hGΔt : effectiveShearModulus G η Δt * Δt ≠ 0) (hΔt : Δt ≠ 0) :
    let σHat := jaumannElasticPredictor K G Δt σe D W
    let σTr := viscoelasticTrialStress ϑ η σHat D
    let pTr := meanPressure σTr
    let τTr := equivDeviatoricStress σTr
    let γDot := updatedPlasticShearRate τTr τNext (effectiveShearModulus G η Δt) Δt
    let Dp := updatedPlasticStrainRate γDot (deviatoricDirector σTr)
    assembledStressTensor pTr τTr τNext σTr = semiImplicitStressStep K G ϑ η Δt σe D W Dp := by
  dsimp only
  set σHat := jaumannElasticPredictor K G Δt σe D W
  set σTr := viscoelasticTrialStress ϑ η σHat D
  set pTr := meanPressure σTr
  set τTr := equivDeviatoricStress σTr
  set N := deviatoricDirector σTr
  set γDot := updatedPlasticShearRate τTr τNext (effectiveShearModulus G η Δt) Δt
  set Dp := updatedPlasticStrainRate γDot N
  have hσHat : σHat.IsSymm := isSymm_jaumannElasticPredictor K G Δt hσe hD hW
  obtain ⟨h1, h2⟩ :=
    updatedElasticStress_eq_elasticCorrector K G ϑ η Δt τNext hσHat hD hτTr hGΔt hΔt
  change updatedElasticStress ϑ η γDot (assembledStressTensor pTr τTr τNext σTr) D N =
      σHat - Δt • elasticStressRate K G Dp at h1
  change assembledStressTensor pTr τTr τNext σTr =
      updatedElasticStress ϑ η γDot (assembledStressTensor pTr τTr τNext σTr) D N +
        viscousStress ϑ η (D - Dp) at h2
  rw [h2, h1]
  dsimp only [σHat]
  rw [jaumannElasticPredictor_def, semiImplicitStressStep_def]
  have hel_lin : elasticStressRate K G (D - Dp) =
      elasticStressRate K G D - elasticStressRate K G Dp := by
    ext i j
    simp only [elasticStressRate_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [hel_lin, smul_sub, smul_add]
  abel

/-- Output bundle of the three-regime viscoelastic–viscoplastic stress-update step. -/
structure StressUpdateResult where
  /-- Updated total Cauchy stress tensor `σ^{n+1}`. -/
  stress : Matrix (Fin 3) (Fin 3) ℝ
  /-- Updated stored elastic Cauchy stress tensor `σ^{e,n+1}`. -/
  elasticStress : Matrix (Fin 3) (Fin 3) ℝ
  /-- Updated equivalent plastic shear strain rate `γ̇^{p,n+1}`. -/
  plasticShearRate : ℝ
  /-- Updated plastic strain-rate tensor `D^{p,n+1}`. -/
  plasticStrainRate : Matrix (Fin 3) (Fin 3) ℝ

/-- Complete three-regime viscoelastic–viscoplastic stress-update operator covering open granular
separation (`p^{tr} ≤ 0`), viscoelastic solid compression (`p^{tr} > 0 ∧ τ^{tr} ≤ S₀`), and
rate-dependent `μ(I)` viscoplastic flow (`p^{tr} > 0 ∧ S₀ < τ^{tr}`). -/
def stressUpdateStep (G ϑ η μs μ2 I0 d ρs Δt : ℝ)
    (σHat D : Matrix (Fin 3) (Fin 3) ℝ) : StressUpdateResult :=
  let σTr := viscoelasticTrialStress ϑ η σHat D
  let pTr := meanPressure σTr
  let τTr := equivDeviatoricStress σTr
  if pTr ≤ 0 then
    { stress := 0
      elasticStress := 0
      plasticShearRate := 0
      plasticStrainRate := 0 }
  else
    let S0 := staticYieldThreshold μs pTr
    if τTr ≤ S0 then
      { stress := σTr
        elasticStress := σHat
        plasticShearRate := 0
        plasticStrainRate := 0 }
    else
      let S2 := limitingYieldThreshold μ2 pTr
      let GTilde := effectiveShearModulus G η Δt
      let ξ := inertialFactorXi I0 d ρs
      let α := returnAlpha ξ GTilde Δt pTr
      let τNext := updatedDeviatoricStress (returnCoeffB S2 τTr α) (returnCoeffH S2 τTr S0 α)
      let γDot := updatedPlasticShearRate τTr τNext GTilde Δt
      let N := deviatoricDirector σTr
      let Dp := updatedPlasticStrainRate γDot N
      let σNext := assembledStressTensor pTr τTr τNext σTr
      { stress := σNext
        elasticStress := updatedElasticStress ϑ η γDot σNext D N
        plasticShearRate := γDot
        plasticStrainRate := Dp }

/-- Across all three physical regimes (separation, viscoelastic solid, and viscoplastic flow),
`stressUpdateStep` produces symmetric total and elastic stresses, non-negative compressive
pressure, trace-free symmetric plastic flow rate, and exact `μ(I)` Karush–Kuhn–Tucker
complementarity. -/
theorem stressUpdateStep_admissible {G ϑ η μs μ2 I0 d ρs Δt : ℝ}
    {σHat D : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : 0 < G) (hη : 0 ≤ η) (hμs : 0 ≤ μs) (hμ : μs < μ2) (hI0 : 0 < I0)
    (hd : 0 < d) (hρs : 0 < ρs) (hΔt : 0 < Δt) (hσHat : σHat.IsSymm) (hD : D.IsSymm) :
    let res := stressUpdateStep G ϑ η μs μ2 I0 d ρs Δt σHat D
    let p := meanPressure res.stress
    let τ := equivDeviatoricStress res.stress
    let I := inertialNumber d ρs p res.plasticShearRate
    res.stress.IsSymm ∧
      res.elasticStress.IsSymm ∧
      res.plasticStrainRate.IsSymm ∧
      res.plasticStrainRate.trace = 0 ∧
      0 ≤ p ∧
      IsYieldKKT (muOfI μs μ2 I0 I) p τ res.plasticShearRate ∧
      (0 < p → res.stress = res.elasticStress + viscousStress ϑ η (D - res.plasticStrainRate)) := by
  dsimp only
  rw [stressUpdateStep]
  dsimp only
  set σTr := viscoelasticTrialStress ϑ η σHat D
  set pTr := meanPressure σTr
  set τTr := equivDeviatoricStress σTr
  have hσTr : σTr.IsSymm := isSymm_viscoelasticTrialStress ϑ η hσHat hD
  split_ifs with hp_le hτ_le
  · dsimp only
    have hp0 : meanPressure (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      rw [meanPressure_def, Elasticity.tensorInvariant1_def, trace_zero, mul_zero]
    have hτ0 : equivDeviatoricStress (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      rw [equivDeviatoricStress_def, Elasticity.deviatoricInvariant2_eq_half_frobenius_norm_sq
        Matrix.isSymm_zero, Elasticity.deviatoric_zero, norm_zero]
      simp
    rw [hp0, hτ0]
    refine ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, Matrix.isSymm_zero, trace_zero (Fin 3) ℝ,
      le_rfl, ?_, fun hp_pos ↦ absurd hp_pos (lt_irrefl 0)⟩
    rw [isYieldKKT_iff]
    simp
  · dsimp only
    have hp_pos : 0 < pTr := not_le.mp hp_le
    have hI0_val : inertialNumber d ρs pTr 0 = 0 := by
      rw [inertialNumber_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp_le, zero_mul]
    have hμ0 : muOfI μs μ2 I0 (inertialNumber d ρs pTr 0) = μs := by
      rw [hI0_val, muOfI_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    refine ⟨hσTr, hσHat, Matrix.isSymm_zero, trace_zero (Fin 3) ℝ, hp_pos.le, ?_, fun _ ↦ ?_⟩
    · rw [isYieldKKT_iff, hμ0]
      rw [staticYieldThreshold_def] at hτ_le
      exact ⟨zero_mul _, le_rfl, hτ_le⟩
    · rw [sub_zero]
      rfl
  · dsimp only
    have hp_pos : 0 < pTr := not_le.mp hp_le
    have hS0_lt : staticYieldThreshold μs pTr < τTr := not_le.mp hτ_le
    have hS0_nn : 0 ≤ staticYieldThreshold μs pTr := mul_nonneg hμs hp_pos.le
    have hτTr_pos : 0 < τTr := lt_of_le_of_lt hS0_nn hS0_lt
    have hGeff_pos : 0 < effectiveShearModulus G η Δt := by
      rw [effectiveShearModulus_def]
      exact add_pos_of_pos_of_nonneg hG (div_nonneg hη hΔt.le)
    set S0 := staticYieldThreshold μs pTr
    set S2 := limitingYieldThreshold μ2 pTr
    set GTilde := effectiveShearModulus G η Δt
    set ξ := inertialFactorXi I0 d ρs
    set α := returnAlpha ξ GTilde Δt pTr
    set τNext := updatedDeviatoricStress (returnCoeffB S2 τTr α) (returnCoeffH S2 τTr S0 α)
    set γDot := updatedPlasticShearRate τTr τNext GTilde Δt
    set N := deviatoricDirector σTr
    set Dp := updatedPlasticStrainRate γDot N
    set σNext := assembledStressTensor pTr τTr τNext σTr
    have hS : S0 < S2 := by
      dsimp [S0, S2]
      rw [staticYieldThreshold_def, limitingYieldThreshold_def]
      exact mul_lt_mul_of_pos_right hμ hp_pos
    have hα : 0 < α := by
      have hdρ : 0 < d ^ 2 * ρs := by positivity
      have hξ : 0 < ξ := div_pos hI0 (Real.sqrt_pos.mpr hdρ)
      dsimp [α]
      rw [returnAlpha_def]
      exact mul_pos (mul_pos (mul_pos hξ hGeff_pos) hΔt) (Real.sqrt_pos.mpr hp_pos)
    have hτNext_mem := updatedDeviatoricStress_mem_Ioo hS0_nn hS hS0_lt hα
    have hτNext_pos : 0 < τNext := lt_of_le_of_lt hS0_nn hτNext_mem.1
    obtain ⟨hsymmNext, _, hpNext, hτNext_inv⟩ :=
      invariants_assembledStressTensor hσTr hτTr_pos rfl hτNext_pos.le
    obtain ⟨hsymmN, htrN, _, _⟩ := deviatoricDirector_props hσTr hτTr_pos
    have hsymmDp : Dp.IsSymm := by
      dsimp [Dp]; rw [updatedPlasticStrainRate_def]; exact hsymmN.smul _
    have htrDp : Dp.trace = 0 := by
      dsimp [Dp]; rw [updatedPlasticStrainRate_def, trace_smul, htrN, smul_zero]
    obtain ⟨_, _, _, hKKT⟩ :=
      radialReturn_satisfies_muOfI hμs hμ hI0 hd hρs hGeff_pos hΔt hp_pos hS0_lt
    have hGΔt_ne : GTilde * Δt ≠ 0 := (mul_pos hGeff_pos hΔt).ne'
    obtain ⟨hσe_eq, hdecomp⟩ :=
      updatedElasticStress_eq_elasticCorrector 0 G ϑ η Δt τNext hσHat hD hτTr_pos hGΔt_ne hΔt.ne'
    change updatedElasticStress ϑ η γDot σNext D N = σHat - Δt • elasticStressRate 0 G Dp at hσe_eq
    change σNext = updatedElasticStress ϑ η γDot σNext D N + viscousStress ϑ η (D - Dp) at hdecomp
    have hsymm_σe : (updatedElasticStress ϑ η γDot σNext D N).IsSymm := by
      rw [hσe_eq, elasticStressRate_eq_of_isSymm 0 G hsymmDp]
      exact hσHat.sub (((Matrix.isSymm_one.smul _).add
        ((Elasticity.isSymm_deviatoric hsymmDp).smul _)).smul Δt)
    rw [hpNext, hτNext_inv]
    exact ⟨hsymmNext, hsymm_σe, hsymmDp, htrDp, hp_pos.le, hKKT, fun _ ↦ hdecomp⟩

/-- Non-vacuity witness for `stressUpdateStep` on concrete glass-bead parameters in the active
plastic flowing branch (`p^{tr} > 0`, `τ^{tr} > μs p^{tr}`). -/
theorem stressUpdateStep_glassBead_nonvacuous :
    ∃ (G ϑ η μs μ2 I0 d ρs Δt : ℝ) (σHat D : Matrix (Fin 3) (Fin 3) ℝ),
      let res := stressUpdateStep G ϑ η μs μ2 I0 d ρs Δt σHat D
      0 < G ∧ 0 < ϑ ∧ 0 < η ∧ 0 < Δt ∧ σHat.IsSymm ∧ D.IsSymm ∧
      0 < meanPressure res.stress ∧
      0 < res.plasticShearRate ∧
      staticYieldThreshold μs (meanPressure res.stress) < equivDeviatoricStress res.stress ∧
      equivDeviatoricStress res.stress < limitingYieldThreshold μ2 (meanPressure res.stress) ∧
      IsYieldKKT
        (muOfI μs μ2 I0 (inertialNumber d ρs (meanPressure res.stress) res.plasticShearRate))
        (meanPressure res.stress) (equivDeviatoricStress res.stress) res.plasticShearRate := by
  let G : ℝ := 7700000
  let ϑ : ℝ := 100
  let η : ℝ := 46
  let μs : ℝ := 38 / 100
  let μ2 : ℝ := 65 / 100
  let I0 : ℝ := 3 / 10
  let d : ℝ := 1 / 1000
  let ρs : ℝ := 2500
  let Δt : ℝ := 1 / 100000
  let σHat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-100, 80, 0], ![80, -100, 0], ![0, 0, -100]]
  let D : Matrix (Fin 3) (Fin 3) ℝ := 0
  have hσHat : σHat.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [σHat]
  have hD : D.IsSymm := Matrix.isSymm_zero
  have hσTr_eq : viscoelasticTrialStress ϑ η σHat D = σHat := by
    rw [viscoelasticTrialStress_def, viscousStress_def]
    simp [D]
  have hpTr : meanPressure (viscoelasticTrialStress ϑ η σHat D) = 100 := by
    rw [hσTr_eq, meanPressure_def, Elasticity.tensorInvariant1_def]
    have htr : σHat.trace = -300 := by simp [σHat, Matrix.trace, Fin.sum_univ_three]; norm_num
    rw [htr]; norm_num
  have hτTr : equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D) = 80 := by
    rw [hσTr_eq, equivDeviatoricStress_def, Elasticity.deviatoricInvariant2_def]
    have hdev : Elasticity.deviatoric σHat =
        Matrix.of ![![0, 80, 0], ![80, 0, 0], ![0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Elasticity.deviatoric_apply, σHat, Matrix.trace, Fin.sum_univ_three] <;> norm_num
    rw [hdev]
    have htr : (Matrix.of ![![0, (80 : ℝ), 0], ![80, 0, 0], ![0, 0, 0]] *
        Matrix.of ![![0, (80 : ℝ), 0], ![80, 0, 0], ![0, 0, 0]]).trace = 12800 := by
      simp [Matrix.trace, Fin.sum_univ_three]; norm_num
    rw [htr]
    have h6400 : (1 / 2 : ℝ) * 12800 = 80 ^ 2 := by norm_num
    rw [h6400, Real.sqrt_sq (by norm_num)]
  refine ⟨G, ϑ, η, μs, μ2, I0, d, ρs, Δt, σHat, D, ?_⟩
  dsimp only
  have hG_pos : 0 < G := by dsimp [G]; norm_num
  have hϑ_pos : 0 < ϑ := by dsimp [ϑ]; norm_num
  have hη_pos : 0 < η := by dsimp [η]; norm_num
  have hΔt_pos : 0 < Δt := by dsimp [Δt]; norm_num
  have hμs_nn : 0 ≤ μs := by dsimp [μs]; norm_num
  have hμ_lt : μs < μ2 := by dsimp [μs, μ2]; norm_num
  have hI0_pos : 0 < I0 := by dsimp [I0]; norm_num
  have hd_pos : 0 < d := by dsimp [d]; norm_num
  have hρs_pos : 0 < ρs := by dsimp [ρs]; norm_num
  have hadm := stressUpdateStep_admissible (ϑ := ϑ) hG_pos hη_pos.le hμs_nn hμ_lt hI0_pos hd_pos
    hρs_pos hΔt_pos hσHat hD
  have hp_not_le : ¬ meanPressure (viscoelasticTrialStress ϑ η σHat D) ≤ 0 := by
    rw [hpTr]; norm_num
  have hτ_not_le : ¬ equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D) ≤
      staticYieldThreshold μs (meanPressure (viscoelasticTrialStress ϑ η σHat D)) := by
    rw [hpTr, hτTr, staticYieldThreshold_def]; dsimp [μs]; norm_num
  have hS0_lt : staticYieldThreshold μs (meanPressure (viscoelasticTrialStress ϑ η σHat D)) <
      equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D) := not_le.mp hτ_not_le
  have hp_pos : 0 < meanPressure (viscoelasticTrialStress ϑ η σHat D) := by rw [hpTr]; norm_num
  have hτ_pos : 0 < equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D) := by
    rw [hτTr]; norm_num
  have hS0_nn :
      0 ≤ staticYieldThreshold μs (meanPressure (viscoelasticTrialStress ϑ η σHat D)) := by
    rw [hpTr, staticYieldThreshold_def]; dsimp [μs]; norm_num
  have hS : staticYieldThreshold μs (meanPressure (viscoelasticTrialStress ϑ η σHat D)) <
      limitingYieldThreshold μ2 (meanPressure (viscoelasticTrialStress ϑ η σHat D)) := by
    rw [hpTr, staticYieldThreshold_def, limitingYieldThreshold_def]; dsimp [μs, μ2]; norm_num
  have hGeff_pos : 0 < effectiveShearModulus G η Δt := by
    rw [effectiveShearModulus_def]; dsimp [G, η, Δt]; norm_num
  have hα_pos : 0 < returnAlpha (inertialFactorXi I0 d ρs) (effectiveShearModulus G η Δt) Δt
      (meanPressure (viscoelasticTrialStress ϑ η σHat D)) := by
    rw [returnAlpha_def, inertialFactorXi_def, hpTr]
    dsimp [I0, d, ρs, Δt]
    positivity
  have hmem := updatedDeviatoricStress_mem_Ioo hS0_nn hS hS0_lt hα_pos
  have hγ_pos := updatedPlasticShearRate_pos hS0_nn hS hS0_lt hα_pos hGeff_pos hΔt_pos
  have hres_branch :
      (stressUpdateStep G ϑ η μs μ2 I0 d ρs Δt σHat D).plasticShearRate =
        updatedPlasticShearRate (equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D))
          (updatedDeviatoricStress
            (returnCoeffB
              (limitingYieldThreshold μ2 (meanPressure (viscoelasticTrialStress ϑ η σHat D)))
              (equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D))
              (returnAlpha (inertialFactorXi I0 d ρs) (effectiveShearModulus G η Δt) Δt
                (meanPressure (viscoelasticTrialStress ϑ η σHat D))))
            (returnCoeffH
              (limitingYieldThreshold μ2 (meanPressure (viscoelasticTrialStress ϑ η σHat D)))
              (equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D))
              (staticYieldThreshold μs (meanPressure (viscoelasticTrialStress ϑ η σHat D)))
              (returnAlpha (inertialFactorXi I0 d ρs) (effectiveShearModulus G η Δt) Δt
                (meanPressure (viscoelasticTrialStress ϑ η σHat D)))))
          (effectiveShearModulus G η Δt) Δt := by
    rw [stressUpdateStep]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_not_le,
      ite_eq_right_iff.mpr fun h ↦ absurd h hτ_not_le]
  have hres_stress :
      (stressUpdateStep G ϑ η μs μ2 I0 d ρs Δt σHat D).stress =
        assembledStressTensor (meanPressure (viscoelasticTrialStress ϑ η σHat D))
          (equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D))
          (updatedDeviatoricStress
            (returnCoeffB
              (limitingYieldThreshold μ2 (meanPressure (viscoelasticTrialStress ϑ η σHat D)))
              (equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D))
              (returnAlpha (inertialFactorXi I0 d ρs) (effectiveShearModulus G η Δt) Δt
                (meanPressure (viscoelasticTrialStress ϑ η σHat D))))
            (returnCoeffH
              (limitingYieldThreshold μ2 (meanPressure (viscoelasticTrialStress ϑ η σHat D)))
              (equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D))
              (staticYieldThreshold μs (meanPressure (viscoelasticTrialStress ϑ η σHat D)))
              (returnAlpha (inertialFactorXi I0 d ρs) (effectiveShearModulus G η Δt) Δt
                (meanPressure (viscoelasticTrialStress ϑ η σHat D)))))
          (viscoelasticTrialStress ϑ η σHat D) := by
    rw [stressUpdateStep]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_not_le,
      ite_eq_right_iff.mpr fun h ↦ absurd h hτ_not_le]
  have hτNext_nn : 0 ≤ updatedDeviatoricStress
      (returnCoeffB
        (limitingYieldThreshold μ2 (meanPressure (viscoelasticTrialStress ϑ η σHat D)))
        (equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D))
        (returnAlpha (inertialFactorXi I0 d ρs) (effectiveShearModulus G η Δt) Δt
          (meanPressure (viscoelasticTrialStress ϑ η σHat D))))
      (returnCoeffH
        (limitingYieldThreshold μ2 (meanPressure (viscoelasticTrialStress ϑ η σHat D)))
        (equivDeviatoricStress (viscoelasticTrialStress ϑ η σHat D))
        (staticYieldThreshold μs (meanPressure (viscoelasticTrialStress ϑ η σHat D)))
        (returnAlpha (inertialFactorXi I0 d ρs) (effectiveShearModulus G η Δt) Δt
          (meanPressure (viscoelasticTrialStress ϑ η σHat D)))) := by
    have : 0 ≤ staticYieldThreshold μs (meanPressure (viscoelasticTrialStress ϑ η σHat D)) := by
      rw [hpTr, staticYieldThreshold_def]; dsimp [μs]; norm_num
    exact le_trans this hmem.1.le
  obtain ⟨_, _, hp_res, hτ_res⟩ :=
    invariants_assembledStressTensor (isSymm_viscoelasticTrialStress ϑ η hσHat hD) hτ_pos rfl
      hτNext_nn
  refine ⟨hG_pos, hϑ_pos, hη_pos, hΔt_pos, hσHat, hD, ?_, ?_, ?_, ?_, hadm.2.2.2.2.2.1⟩
  · rw [hres_stress, hp_res]; exact hp_pos
  · rw [hres_branch]; exact hγ_pos
  · rw [hres_stress, hp_res, hτ_res]; exact hmem.1
  · rw [hres_stress, hp_res, hτ_res]; exact hmem.2.trans_le (min_le_right _ _)

end Papers.arxiv_2604_21448
