module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Lorenzon, Francesco Regazzoni,
   "Optimal Transport Dropout for Structured Predictive Uncertainty", arXiv:2609.33377 (v1),
   https://arxiv.org/abs/2609.33377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EnergyDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2609_33377.Diagnostics
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Distributions.EnergyDistance.Properness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier

/-!
# Optimal Transport Dropout: Model Formulation, Objective, and Flows

Formalization of Sections 3.1–3.3, Section 4.2 (ensemble dispersion), Appendix C (implementation
details), and Appendix G (conditional and low-latent generalizations) of
Lorenzon and Regazzoni, *Optimal Transport Dropout for Structured Predictive Uncertainty*
(`arXiv:2609.33377v1`).

## Main declarations

- `Papers.«arxiv-2609.33377».modulate`, `unitCubeMask`, `factorisedMaskLaw`, `transportedMaskLaw`,
  `inducedPredictiveLaw`, `inducedPredictiveLaw_eq_map_comp`, and
  `exists_transportedMaskLaw_not_factorised`: mask modulation, pushforward predictive
  distribution, and proof that mask transport escapes the factorised family.
- `Papers.«arxiv-2609.33377».paperEnergyDistance`, `paperEnergyDistance_nonneg`,
  `paperEnergyDistance_eq_zero_iff`, `expectedEnergyScore_sub_self_eq_half_paperEnergyDistance`,
  `expectedEnergyScore_strict_proper`, and `energyScore_eq_half_paperEnergyDistance_dirac`:
  Energy Distance, Energy Score, and strict properness.
- `Papers.«arxiv-2609.33377».kineticActionENNReal`, `kineticAction`,
  `lagrangian_continuityEquation`, `half_wassersteinEDist_sq_le_kineticActionENNReal`, and
  `half_wassersteinEDist_toReal_sq_le_kineticAction`: dynamic continuity equation and
  Benamou–Brenier action bound.
- `Papers.«arxiv-2609.33377».otdTrainingObjective`, `populationRisk`,
  `populationRisk_sub_optimal_eq_integral_energyDistanceSq`, `populationRisk_dirac_eq_zero_iff`,
  `ensembleDispersion`, `ensembleDispersion_nonneg`: OTD training objective, population risk, and
  ensemble predictive dispersion.
- `Papers.«arxiv-2609.33377».logit`, `relaxedMask`, `relaxedMaskVec`, `relaxedMask_half_one`,
  `map_relaxedMask_half_one_uniformMeasure`, `map_relaxedMaskVec_half_one_factorised`,
  `hasDerivAt_sigmoid_logitTrajectory`, `uniformTimeStep`, `uniformTimeGrid`, `eulerLogitStep`,
  `heunLogitStep`, `mcKineticAction`, `mcOtdTrainingObjective`, `modulatedLayerStep`,
  `lowLatentPredictor`, `conditionalPredictor`: Concrete sampling, logit dynamics, discretization,
  and generalized architectures.

## Source correspondence

* `main.tex` (`arXiv:2609.33377v1`):
  - Section 3.1 (`lines 50–63`): `modulate`, `unitCubeMask`, `factorisedMaskLaw`,
    `transportedMaskLaw`, `inducedPredictiveLaw`, `inducedPredictiveLaw_eq_map_comp`,
    `exists_transportedMaskLaw_not_factorised`.
  - Section 3.2 (`lines 65–144`, `\label{eq:energy_distance}`, `\label{eq:energy_score}`):
    `paperEnergyDistance`, `paperEnergyDistance_eq_integral`, `paperEnergyDistance_nonneg`,
    `paperEnergyDistance_eq_zero_iff`, `expectedEnergyScore_sub_self_eq_half_paperEnergyDistance`,
    `expectedEnergyScore_strict_proper`, `energyScore_eq_half_paperEnergyDistance_dirac`,
    `kineticActionENNReal`, `kineticAction`, `lagrangian_continuityEquation`,
    `half_wassersteinEDist_sq_le_kineticActionENNReal`,
    `half_wassersteinEDist_toReal_sq_le_kineticAction`, `otdTrainingObjective`.
  - Section 3.3 (`lines 146–154`): `populationRisk`,
    `populationRisk_sub_optimal_eq_integral_energyDistanceSq`, `populationRisk_optimal_le`,
    `populationRisk_dirac_eq_zero_iff`.
  - Section 4.2 (`lines 269–276`): `ensembleDispersion`, `ensembleDispersion_nonneg`,
    `ensembleDispersion_eq_zero_iff`.
  - Appendix C (`\label{sec:appendix_implementation}`, `lines 764–985`): `logit`,
    `logit_eq_log_sub`, `relaxedMask`, `relaxedMask_half_one`,
    `map_relaxedMask_half_one_uniformMeasure`, `relaxedMaskVec`,
    `map_relaxedMaskVec_half_one_factorised`, `hasDerivAt_sigmoid_logitTrajectory`,
    `uniformTimeStep`, `uniformTimeGrid`, `eulerLogitStep`, `heunLogitStep`, `mcKineticAction`,
    `mcOtdTrainingObjective`, `modulatedLayerStep`.
  - Appendix G (`\label{sec:appendix_generalisation}`, `lines 1744–1758`):
    `lowLatentPredictor`, `conditionalPredictor`, `lowLatentPredictor_id_eq`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_33377

/-! ### Section 3.1: Modulated Representations and Transported Mask Laws -/

section MaskTransport

/-- Componentwise multiplicative modulation `Z ⊙ h` of a hidden representation `h` by a mask
`Z`. -/
def modulate {d : ℕ} (z h : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ z i * h i

/-- Definitional expansion of `modulate`. -/
theorem modulate_def {d : ℕ} (z h : Fin d → ℝ) :
    modulate z h = fun i ↦ z i * h i := by
  unfold modulate; rfl

/-- Coordinatewise evaluation of `modulate`. -/
@[simp]
theorem modulate_apply {d : ℕ} (z h : Fin d → ℝ) (i : Fin d) :
    modulate z h i = z i * h i := by
  unfold modulate; rfl

/-- Modulating by the all-ones mask leaves a hidden vector unchanged. -/
@[simp]
theorem modulate_one {d : ℕ} (h : Fin d → ℝ) : modulate (fun _ ↦ 1) h = h := by
  ext i
  simp

/-- Modulating by the all-zeros mask zeroes out the hidden vector. -/
@[simp]
theorem modulate_zero {d : ℕ} (h : Fin d → ℝ) : modulate 0 h = 0 := by
  ext i
  simp

/-- The unit hypercube `[0, 1]^d` of dropout masks. -/
def unitCubeMask (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional expansion of `unitCubeMask`. -/
theorem unitCubeMask_def (d : ℕ) :
    unitCubeMask d = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
  unfold unitCubeMask; rfl

/-- Membership characterization for `unitCubeMask`. -/
@[simp]
theorem mem_unitCubeMask {d : ℕ} {z : Fin d → ℝ} :
    z ∈ unitCubeMask d ↔ ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitCubeMask
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Factorised reference mask law `ρ₀ = ⊗_{ℓ=1}^{d_z} ρ_{0,ℓ}` on `ℝ^{d_z}`. -/
noncomputable def factorisedMaskLaw {d : ℕ} (ρ : Fin d → Measure ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi ρ

/-- Definitional expansion of `factorisedMaskLaw`. -/
theorem factorisedMaskLaw_def {d : ℕ} (ρ : Fin d → Measure ℝ) :
    factorisedMaskLaw ρ = Measure.pi ρ := by
  unfold factorisedMaskLaw; rfl

/-- A product of probability marginals yields a probability mask law. -/
theorem isProbabilityMeasure_factorisedMaskLaw {d : ℕ} (ρ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] :
    IsProbabilityMeasure (factorisedMaskLaw ρ) := by
  rw [factorisedMaskLaw_def]
  exact Measure.pi.instIsProbabilityMeasure ρ

/-- Transported mask law `ρ₁^ψ = (T_ψ)_# ρ₀` pushed forward along a map `T`. -/
noncomputable def transportedMaskLaw {Z : Type*} [MeasurableSpace Z] (ρ₀ : Measure Z)
    (T : Z → Z) : Measure Z :=
  ρ₀.map T

/-- Definitional expansion of `transportedMaskLaw`. -/
theorem transportedMaskLaw_def {Z : Type*} [MeasurableSpace Z] (ρ₀ : Measure Z) (T : Z → Z) :
    transportedMaskLaw ρ₀ T = ρ₀.map T := by
  unfold transportedMaskLaw; rfl

/-- Pushing a probability mask law along a measurable transport map preserves total mass one. -/
theorem isProbabilityMeasure_transportedMaskLaw {Z : Type*} [MeasurableSpace Z]
    (ρ₀ : Measure Z) [IsProbabilityMeasure ρ₀] {T : Z → Z} (hT : Measurable T) :
    IsProbabilityMeasure (transportedMaskLaw ρ₀ T) := by
  rw [transportedMaskLaw_def]
  exact ⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Induced predictive conditional distribution `P^{θ,ψ}(· | x) = (G_θ(x, ·))_# ρ₁^ψ`. -/
noncomputable def inducedPredictiveLaw {X Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (ρ₀ : Measure Z) (T : Z → Z) (G : X → Z → Y) (x : X) : Measure Y :=
  (transportedMaskLaw ρ₀ T).map (G x)

/-- Definitional expansion of `inducedPredictiveLaw`. -/
theorem inducedPredictiveLaw_def {X Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (ρ₀ : Measure Z) (T : Z → Z) (G : X → Z → Y) (x : X) :
    inducedPredictiveLaw ρ₀ T G x = (transportedMaskLaw ρ₀ T).map (G x) := by
  unfold inducedPredictiveLaw; rfl

/-- Composition formula `P^{θ,ψ}(· | x) = (G_θ(x, T_ψ(·)))_# ρ₀`. -/
theorem inducedPredictiveLaw_eq_map_comp {X Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (ρ₀ : Measure Z) {T : Z → Z} (hT : Measurable T) {G : X → Z → Y}
    (hG : ∀ x, Measurable (G x)) (x : X) :
    inducedPredictiveLaw ρ₀ T G x = ρ₀.map (fun z ↦ G x (T z)) := by
  rw [inducedPredictiveLaw_def, transportedMaskLaw_def, Measure.map_map (hG x) hT]
  rfl

/-- Under measurability of `T` and `G x`, the induced predictive law is a probability measure. -/
theorem isProbabilityMeasure_inducedPredictiveLaw {X Z Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] (ρ₀ : Measure Z) [IsProbabilityMeasure ρ₀] {T : Z → Z}
    (hT : Measurable T) {G : X → Z → Y} (hG : ∀ x, Measurable (G x)) (x : X) :
    IsProbabilityMeasure (inducedPredictiveLaw ρ₀ T G x) := by
  rw [inducedPredictiveLaw_eq_map_comp ρ₀ hT hG x]
  have hc : Measurable (fun z ↦ G x (T z)) := (hG x).comp hT
  exact ⟨by rw [Measure.map_apply hc MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Non-factorization witness: transporting a factorised uniform mask law on `[0, 1]^2` by
`T(z₀, z₁) = (z₀, z₀)` produces a mask law supported on `[0, 1]^2` with uniform marginals that
is not equal to the product of its marginals. -/
theorem exists_transportedMaskLaw_not_factorised :
    let u := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
    let ρ₀ : Measure (Fin 2 → ℝ) := factorisedMaskLaw (fun _ ↦ u)
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z _ ↦ z 0
    let ρ₁ : Measure (Fin 2 → ℝ) := transportedMaskLaw ρ₀ T
    IsProbabilityMeasure ρ₁ ∧
      (∀ᵐ z ∂ρ₁, z ∈ unitCubeMask 2) ∧
      (∀ i : Fin 2, ρ₁.map (fun z ↦ z i) = u) ∧
      ρ₁ ≠ factorisedMaskLaw (fun i ↦ ρ₁.map (fun z ↦ z i)) := by
  intro u ρ₀ T ρ₁
  have hu_prob : IsProbabilityMeasure u :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 1)
  have hρ₀_prob : IsProbabilityMeasure ρ₀ := isProbabilityMeasure_factorisedMaskLaw (fun _ ↦ u)
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0
  have hρ₁_prob : IsProbabilityMeasure ρ₁ :=
    isProbabilityMeasure_transportedMaskLaw ρ₀ hT_meas
  have hcoord0 : ρ₀.map (fun z : Fin 2 → ℝ ↦ z 0) = u := by
    rw [show ρ₀ = Measure.pi (fun _ : Fin 2 ↦ u) from factorisedMaskLaw_def _]
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ u) 0).map_eq
  have hmarg : ∀ i : Fin 2, ρ₁.map (fun z ↦ z i) = u := by
    intro i
    rw [show ρ₁ = ρ₀.map T from transportedMaskLaw_def _ _,
      Measure.map_map (measurable_pi_apply i) hT_meas]
    exact hcoord0
  have hae_cube : ∀ᵐ z ∂ρ₁, z ∈ unitCubeMask 2 := by
    have hae_u : ∀ᵐ x ∂u, x ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)] with
        x hx
      exact Set.Ioc_subset_Icc_self hx
    have hae0 : ∀ᵐ z ∂ρ₀, z 0 ∈ Set.Icc (0 : ℝ) 1 := by
      have hm : Measurable (fun z : Fin 2 → ℝ ↦ z 0) := measurable_pi_apply 0
      have h0 : ∀ᵐ x ∂(ρ₀.map (fun z : Fin 2 → ℝ ↦ z 0)), x ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hcoord0]
        exact hae_u
      exact (ae_map_iff hm.aemeasurable measurableSet_Icc).mp h0
    rw [show ρ₁ = ρ₀.map T from transportedMaskLaw_def _ _, ae_map_iff hT_meas.aemeasurable
      (by unfold unitCubeMask; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    filter_upwards [hae0] with z hz
    rw [mem_unitCubeMask]
    intro _
    exact hz
  have hneq : ρ₁ ≠ factorisedMaskLaw (fun i ↦ ρ₁.map (fun z ↦ z i)) := by
    intro heq
    let S : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Iic (1 / 2 : ℝ)
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
    have hpre : T ⁻¹' S = Set.pi Set.univ (Fin.cases (Set.Iic (1 / 2 : ℝ)) fun _ ↦ Set.univ) := by
      ext z
      simp only [Set.mem_preimage, S, Set.mem_pi, Set.mem_univ, forall_true_left, T]
      constructor
      · intro h i
        fin_cases i
        · exact h 0
        · trivial
      · intro h _
        exact h 0
    have hu_half_real : (u (Set.Iic (1 / 2 : ℝ))).toReal = 1 / 2 := by
      have hcdf : ProbabilityTheory.cdf u (1 / 2) = 1 / 2 := by
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 1)]
        norm_num
      rwa [ProbabilityTheory.cdf_eq_real, measureReal_def] at hcdf
    have h1 : (ρ₁ S).toReal = 1 / 2 := by
      rw [show ρ₁ = ρ₀.map T from transportedMaskLaw_def _ _, Measure.map_apply hT_meas hS_meas,
        hpre, show ρ₀ = Measure.pi (fun _ : Fin 2 ↦ u) from factorisedMaskLaw_def _,
        Measure.pi_pi, Fin.prod_univ_two]
      change (u (Set.Iic (1 / 2 : ℝ)) * u Set.univ).toReal = 1 / 2
      rw [ENNReal.toReal_mul, hu_half_real, measure_univ, ENNReal.toReal_one, mul_one]
    have h2 : (factorisedMaskLaw (fun i ↦ ρ₁.map (fun z ↦ z i)) S).toReal = 1 / 4 := by
      simp_rw [hmarg]
      rw [factorisedMaskLaw_def, Measure.pi_pi, Fin.prod_univ_two]
      change (u (Set.Iic (1 / 2 : ℝ)) * u (Set.Iic (1 / 2 : ℝ))).toReal = 1 / 4
      rw [ENNReal.toReal_mul, hu_half_real]
      norm_num
    have h12 : (ρ₁ S).toReal = (factorisedMaskLaw (fun i ↦ ρ₁.map (fun z ↦ z i)) S).toReal :=
      congrArg (fun m : Measure (Fin 2 → ℝ) ↦ (m S).toReal) heq
    linarith
  exact ⟨hρ₁_prob, hae_cube, hmarg, hneq⟩

end MaskTransport

/-! ### Section 3.2: Energy Distance, Energy Score, and Strict Properness -/

section EnergyScoreSection

/-- Squared Energy Distance normalization
`ℰ_d(P, Q) = 2 E[‖Y - V‖] - E[‖Y - Y'‖] - E[‖V - V'‖]`, equal to twice
`ProbabilityTheory.energyDistanceSq P Q`. -/
noncomputable def paperEnergyDistance {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P Q : Measure E) : ℝ :=
  2 * ProbabilityTheory.energyDistanceSq P Q

/-- Definitional expansion of `paperEnergyDistance`. -/
theorem paperEnergyDistance_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P Q : Measure E) :
    paperEnergyDistance P Q = 2 * ProbabilityTheory.energyDistanceSq P Q := by
  unfold paperEnergyDistance; rfl

/-- Explicit pairwise-expectation formula for `paperEnergyDistance`. -/
theorem paperEnergyDistance_eq_integral {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P Q : Measure E) :
    paperEnergyDistance P Q =
      2 * (∫ p : E × E, ‖p.1 - p.2‖ ∂(P.prod Q)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ∂(P.prod P)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ∂(Q.prod Q)) := by
  rw [paperEnergyDistance_def, ProbabilityTheory.energyDistanceSq_def]
  ring

/-- Nonnegativity of `paperEnergyDistance` on finite-dimensional real inner product spaces. -/
theorem paperEnergyDistance_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable id P) (hQ : Integrable id Q) :
    0 ≤ paperEnergyDistance P Q := by
  rw [paperEnergyDistance_def]
  exact mul_nonneg zero_le_two
    (ProbabilityTheory.energyDistanceSq_nonneg_of_finiteDimensional hP hQ)

/-- Identity of indiscernibles `ℰ_d(P, Q) = 0 ↔ P = Q` on finite-dimensional real inner product
spaces. -/
theorem paperEnergyDistance_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable id P) (hQ : Integrable id Q) :
    paperEnergyDistance P Q = 0 ↔ P = Q := by
  rw [paperEnergyDistance_def, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or]
  exact ProbabilityTheory.energyDistanceSq_eq_zero_iff hP hQ

/-- Excess expected Energy Score identity:
`E_{V~Q}[S_ES(P, V)] - E_{V~Q}[S_ES(Q, V)] = (1 / 2) ℰ_d(P, Q)`. -/
theorem expectedEnergyScore_sub_self_eq_half_paperEnergyDistance {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] {P Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable id P) (hQ : Integrable id Q) :
    (∫ v, ProbabilityTheory.energyScore P v ∂Q) -
        (∫ v, ProbabilityTheory.energyScore Q v ∂Q) =
      (1 / 2 : ℝ) * paperEnergyDistance P Q := by
  rw [← ProbabilityTheory.expectedEnergyScore_eq_integral_energyScore hP hQ,
    ← ProbabilityTheory.expectedEnergyScore_eq_integral_energyScore hQ hQ,
    ← ProbabilityTheory.energyDistanceSq_eq_expectedEnergyScore_sub, paperEnergyDistance_def]
  ring

/-- Strict properness of the Energy Score on finite-dimensional real inner product spaces:
whenever `P ≠ Q` have finite first moments,
`E_{V~Q}[S_ES(Q, V)] < E_{V~Q}[S_ES(P, V)]`. -/
theorem expectedEnergyScore_strict_proper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable id P) (hQ : Integrable id Q) (hne : P ≠ Q) :
    (∫ v, ProbabilityTheory.energyScore Q v ∂Q) <
      (∫ v, ProbabilityTheory.energyScore P v ∂Q) := by
  rw [← ProbabilityTheory.expectedEnergyScore_eq_integral_energyScore hQ hQ,
    ← ProbabilityTheory.expectedEnergyScore_eq_integral_energyScore hP hQ]
  exact ProbabilityTheory.expectedEnergyScore_strict_proper hP hQ hne

/-- Deterministic-target Energy Score identity `S_ES(P, y) = (1 / 2) ℰ_d(P, δ_y)`. -/
theorem energyScore_eq_half_paperEnergyDistance_dirac {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] {P : Measure E}
    [IsProbabilityMeasure P] (hP : Integrable id P) (y : E) :
    ProbabilityTheory.energyScore P y = (1 / 2 : ℝ) * paperEnergyDistance P (Measure.dirac y) := by
  rw [paperEnergyDistance_def, ProbabilityTheory.energyDistanceSq_dirac_right hP y]
  ring

end EnergyScoreSection

/-! ### Section 3.2: Dynamic Transport, Continuity Equation, and Kinetic Action -/

section KineticActionSection

/-- Extended-real kinetic action `(1 / 2) ∫₀¹ ∫ ‖v_t(z)‖² dμ_t(z) dt` on `(0, 1)`. -/
noncomputable def kineticActionENNReal {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : ℝ → Measure E) (v : ℝ → E → E) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ z, ‖v t z‖ₑ ^ (2 : ℝ) ∂(μ t)

/-- Definitional expansion of `kineticActionENNReal`. -/
theorem kineticActionENNReal_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : ℝ → Measure E) (v : ℝ → E → E) :
    kineticActionENNReal μ v =
      (1 / 2 : ℝ≥0∞) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ z, ‖v t z‖ₑ ^ (2 : ℝ) ∂(μ t) := by
  unfold kineticActionENNReal; rfl

/-- Real-valued kinetic action `𝒜(ψ) = (1 / 2) ∫₀¹ E_{z~μ_t} ‖v(t, z)‖² dt`. -/
noncomputable def kineticAction {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : ℝ → Measure E) (v : ℝ → E → E) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, ∫ z, ‖v t z‖ ^ 2 ∂(μ t)

/-- Definitional expansion of `kineticAction`. -/
theorem kineticAction_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : ℝ → Measure E) (v : ℝ → E → E) :
    kineticAction μ v = (1 / 2 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, ∫ z, ‖v t z‖ ^ 2 ∂(μ t) := by
  unfold kineticAction; rfl

/-- The kinetic action is always nonnegative. -/
theorem kineticAction_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : ℝ → Measure E) (v : ℝ → E → E) :
    0 ≤ kineticAction μ v := by
  rw [kineticAction_def]
  exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _)

/-- Bridging identity between `kineticActionENNReal` and `kineticAction` for integrable velocity
fields. -/
theorem kineticActionENNReal_eq_ofReal_kineticAction {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : ℝ → Measure E} {v : ℝ → E → E}
    (hv_int : ∀ t, Integrable (fun z ↦ ‖v t z‖ ^ 2) (μ t))
    (hint_t : IntegrableOn (fun t ↦ ∫ z, ‖v t z‖ ^ 2 ∂(μ t)) (Set.Ioo (0 : ℝ) 1)) :
    kineticActionENNReal μ v = ENNReal.ofReal (kineticAction μ v) := by
  rw [kineticActionENNReal_def, kineticAction_def]
  have hinner : ∀ t : ℝ, (∫⁻ z, ‖v t z‖ₑ ^ (2 : ℝ) ∂(μ t)) =
      ENNReal.ofReal (∫ z, ‖v t z‖ ^ 2 ∂(μ t)) := by
    intro t
    have hfun : (fun z ↦ ‖v t z‖ₑ ^ (2 : ℝ)) = fun z ↦ ENNReal.ofReal (‖v t z‖ ^ 2) := by
      ext z
      rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal (hv_int t) (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]
    simp
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num)]

/-- Lagrangian ODE solutions `dz_t/dt = v(t, z_t)` generate a weak solution `μ_t = P.map (γ · t)`
of the continuity equation `∂_t μ_t + ∇·(μ_t v) = 0` on `(0, 1)`. -/
theorem lagrangian_continuityEquation {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {γ : Ω → ℝ → E} {v : ℝ → E → E}
    (hγ : Measurable (Function.uncurry γ)) (hv : Measurable (Function.uncurry v))
    (hac : ∀ᵐ ω ∂P, AbsolutelyContinuousOnInterval (γ ω) 0 1)
    (hderiv : ∀ᵐ ω ∂P, ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt (γ ω) (v t (γ ω t)) t)
    (hint : ∫⁻ ω, (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖v t (γ ω t)‖ₑ) ∂P < ∞) :
    TauCeti.IsContinuityEquation (fun t ↦ P.map (γ · t)) v 0 1 :=
  TauCeti.isContinuityEquation_map P hγ hv hac hderiv hint

/-- Benamou–Brenier action bound `(1 / 2) W_2^2(μ₀, μ₁) ≤ 𝒜(ψ)` in extended reals for any
narrowly continuous curve solving the continuity equation on `(0, 1)`. -/
theorem half_wassersteinEDist_sq_le_kineticActionENNReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    (hce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1)
    (hν : ContinuousOn ν (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure (ν 0 : Measure E)] :
    (1 / 2 : ℝ≥0∞) * TauCeti.wassersteinEDist 2 (ν 0 : Measure E) (ν 1) ^ (2 : ℝ) ≤
      kineticActionENNReal (fun t ↦ (ν t : Measure E)) v := by
  have hbb := hce.wassersteinEDist_rpow_le hν zero_le_one (p := 2) (by norm_num) (by simp)
  have hone : ENNReal.ofReal ((1 - 0 : ℝ) ^ ((2 : ℝ≥0∞).toReal - 1)) = 1 := by norm_num
  rw [hone, one_mul, ENNReal.toReal_ofNat] at hbb
  rw [kineticActionENNReal_def]
  gcongr

/-- Real-valued Benamou–Brenier action bound `(1 / 2) W_2(μ₀, μ₁)^2 ≤ 𝒜(ψ)` under finite
kinetic action. -/
theorem half_wassersteinEDist_toReal_sq_le_kineticAction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    (hce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1)
    (hν : ContinuousOn ν (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure (ν 0 : Measure E)]
    (hv_int : ∀ t, Integrable (fun z ↦ ‖v t z‖ ^ 2) (ν t : Measure E))
    (hint_t : IntegrableOn (fun t ↦ ∫ z, ‖v t z‖ ^ 2 ∂(ν t : Measure E)) (Set.Ioo (0 : ℝ) 1)) :
    (1 / 2 : ℝ) * (TauCeti.wassersteinEDist 2 (ν 0 : Measure E) (ν 1)).toReal ^ 2 ≤
      kineticAction (fun t ↦ (ν t : Measure E)) v := by
  have hbb := half_wassersteinEDist_sq_le_kineticActionENNReal hce hν
  rw [kineticActionENNReal_eq_ofReal_kineticAction hv_int hint_t] at hbb
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbb
  rw [ENNReal.toReal_ofReal (kineticAction_nonneg _ _), ENNReal.rpow_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] at hle
  exact hle

end KineticActionSection

/-! ### Sections 3.2, 3.3, and 4.2: Training Objective, Population Risk, and Dispersion -/

section ObjectivesAndDispersion

/-- Regularised empirical OTD training objective
`ℒ_n(θ, ψ) = (1 / n) ∑_{i=1}^n S_ES(P_i, y_i) + λ 𝒜(ψ)`. -/
noncomputable def otdTrainingObjective {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] (n : ℕ) (P : Fin n → Measure E) (y : Fin n → E)
    (lam : ℝ) (μ : ℝ → Measure F) (v : ℝ → F → F) : ℝ :=
  (∑ i : Fin n, ProbabilityTheory.energyScore (P i) (y i)) / (n : ℝ) + lam * kineticAction μ v

/-- Definitional expansion of `otdTrainingObjective`. -/
theorem otdTrainingObjective_def {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] (n : ℕ) (P : Fin n → Measure E) (y : Fin n → E)
    (lam : ℝ) (μ : ℝ → Measure F) (v : ℝ → F → F) :
    otdTrainingObjective n P y lam μ v =
      (∑ i : Fin n, ProbabilityTheory.energyScore (P i) (y i)) / (n : ℝ) +
        lam * kineticAction μ v := by
  unfold otdTrainingObjective; rfl

/-- Unregularised Energy-Score population risk `ℛ(P) = E_X E_{Y~P^*_X}[S_ES(P_X, Y)]`. -/
noncomputable def populationRisk {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] (μX : Measure X) (Pstar P : X → Measure E) : ℝ :=
  ∫ x, ∫ y, ProbabilityTheory.energyScore (P x) y ∂(Pstar x) ∂μX

/-- Definitional expansion of `populationRisk`. -/
theorem populationRisk_def {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] (μX : Measure X) (Pstar P : X → Measure E) :
    populationRisk μX Pstar P =
      ∫ x, ∫ y, ProbabilityTheory.energyScore (P x) y ∂(Pstar x) ∂μX := by
  unfold populationRisk; rfl

/-- Population excess risk identity:
`ℛ(P) - ℛ(P^*) = ∫_X energyDistanceSq (P x) (Pstar x) dμX(x) ≥ 0`. -/
theorem populationRisk_sub_optimal_eq_integral_energyDistanceSq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μX : Measure X) (Pstar P : X → Measure E)
    [∀ x, IsProbabilityMeasure (Pstar x)] [∀ x, IsProbabilityMeasure (P x)]
    (hPstar : ∀ x, Integrable id (Pstar x)) (hP : ∀ x, Integrable id (P x))
    (hInt1 : Integrable (fun x ↦ ∫ y, ProbabilityTheory.energyScore (P x) y ∂(Pstar x)) μX)
    (hInt2 : Integrable (fun x ↦ ∫ y, ProbabilityTheory.energyScore (Pstar x) y ∂(Pstar x)) μX) :
    populationRisk μX Pstar P - populationRisk μX Pstar Pstar =
      ∫ x, ProbabilityTheory.energyDistanceSq (P x) (Pstar x) ∂μX := by
  rw [populationRisk_def, populationRisk_def, ← integral_sub hInt1 hInt2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← ProbabilityTheory.expectedEnergyScore_eq_integral_energyScore (hP x) (hPstar x),
    ← ProbabilityTheory.expectedEnergyScore_eq_integral_energyScore (hPstar x) (hPstar x),
    ProbabilityTheory.energyDistanceSq_eq_expectedEnergyScore_sub]

/-- Nonnegativity of population excess risk. -/
theorem populationRisk_optimal_le {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μX : Measure X) (Pstar P : X → Measure E)
    [∀ x, IsProbabilityMeasure (Pstar x)] [∀ x, IsProbabilityMeasure (P x)]
    (hPstar : ∀ x, Integrable id (Pstar x)) (hP : ∀ x, Integrable id (P x))
    (hInt1 : Integrable (fun x ↦ ∫ y, ProbabilityTheory.energyScore (P x) y ∂(Pstar x)) μX)
    (hInt2 : Integrable (fun x ↦ ∫ y, ProbabilityTheory.energyScore (Pstar x) y ∂(Pstar x)) μX) :
    populationRisk μX Pstar Pstar ≤ populationRisk μX Pstar P := by
  have h := populationRisk_sub_optimal_eq_integral_energyDistanceSq μX Pstar P hPstar hP hInt1 hInt2
  have hnn : 0 ≤ ∫ x, ProbabilityTheory.energyDistanceSq (P x) (Pstar x) ∂μX :=
    integral_nonneg fun x ↦
      ProbabilityTheory.energyDistanceSq_nonneg_of_finiteDimensional (hP x) (hPstar x)
  linarith

/-- Deterministic-target collapse: when `P^*_x = δ_{f(x)}`, `populationRisk` equals
`∫ S_ES(P_x, f(x)) dμ_X(x)` and vanishes iff `P_x = δ_{f(x)}` for `μ_X`-a.e. `x`. -/
theorem populationRisk_dirac_eq_zero_iff {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μX : Measure X) (f : X → E) (P : X → Measure E)
    [∀ x, IsProbabilityMeasure (P x)] (hP : ∀ x, Integrable id (P x))
    (hInt : Integrable (fun x ↦ ProbabilityTheory.energyScore (P x) (f x)) μX) :
    populationRisk μX (fun x ↦ Measure.dirac (f x)) P = 0 ↔
      ∀ᵐ x ∂μX, P x = Measure.dirac (f x) := by
  have heq : populationRisk μX (fun x ↦ Measure.dirac (f x)) P =
      ∫ x, ProbabilityTheory.energyScore (P x) (f x) ∂μX := by
    rw [populationRisk_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hf : Integrable id (Measure.dirac (f x)) := integrable_dirac (by simp)
    rw [← ProbabilityTheory.expectedEnergyScore_eq_integral_energyScore (hP x) hf,
      ← ProbabilityTheory.energyDistanceSq_dirac_right (hP x) (f x),
      ProbabilityTheory.energyDistanceSq_eq_expectedEnergyScore_sub,
      ProbabilityTheory.expectedEnergyScore_dirac, sub_self, norm_zero, sub_zero]
  rw [heq, integral_eq_zero_iff_of_nonneg
      (fun x ↦ ProbabilityTheory.energyScore_nonneg (hP x) (f x)) hInt]
  refine eventually_congr (ae_of_all _ fun x ↦ ?_)
  exact ProbabilityTheory.energyScore_eq_zero_iff_dirac (hP x) (f x)

/-- Ensemble predictive dispersion
`𝒰_{d_𝒴}(P) = (1 / 2) ∫_𝒳 E_{U,U'~P_x}[‖U - U'‖] ν(dx)`. -/
noncomputable def ensembleDispersion {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] (ν : Measure X) (P : X → Measure E) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ∫ p : E × E, ‖p.1 - p.2‖ ∂((P x).prod (P x)) ∂ν

/-- Definitional expansion of `ensembleDispersion`. -/
theorem ensembleDispersion_def {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] (ν : Measure X) (P : X → Measure E) :
    ensembleDispersion ν P =
      (1 / 2 : ℝ) * ∫ x, ∫ p : E × E, ‖p.1 - p.2‖ ∂((P x).prod (P x)) ∂ν := by
  unfold ensembleDispersion; rfl

/-- Nonnegativity of `ensembleDispersion`. -/
theorem ensembleDispersion_nonneg {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] (ν : Measure X) (P : X → Measure E) :
    0 ≤ ensembleDispersion ν P := by
  rw [ensembleDispersion_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)

/-- Ensemble dispersion vanishes if and only if `P x` is almost everywhere a Dirac point mass. -/
theorem ensembleDispersion_eq_zero_iff {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (ν : Measure X) (P : X → Measure E) [∀ x, IsProbabilityMeasure (P x)]
    (hP : ∀ x, Integrable id (P x))
    (hInt : Integrable (fun x ↦ ∫ p : E × E, ‖p.1 - p.2‖ ∂((P x).prod (P x))) ν) :
    ensembleDispersion ν P = 0 ↔ ∀ᵐ x ∂ν, ∃ c : E, P x = Measure.dirac c := by
  rw [ensembleDispersion_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hInt]
  refine eventually_congr (ae_of_all _ fun x ↦ ?_)
  have hprod : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) ((P x).prod (P x)) :=
    ProbabilityTheory.integrable_norm_sub_prod (hP x) (hP x)
  constructor
  · intro hx
    have hae : (fun p : E × E ↦ ‖p.1 - p.2‖) =ᵐ[(P x).prod (P x)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hprod).mp hx
    have hae' : ∀ᵐ a ∂(P x), ∀ᵐ b ∂(P x), ‖a - b‖ = 0 :=
      Measure.ae_ae_of_ae_prod hae
    obtain ⟨c, hc⟩ := hae'.exists
    refine ⟨c, ?_⟩
    have hconst : (fun b : E ↦ b) =ᵐ[P x] fun _ ↦ c := by
      filter_upwards [hc] with b hb
      exact (sub_eq_zero.mp (norm_eq_zero.mp hb)).symm
    have hmap : (P x).map (fun b : E ↦ b) = (P x).map (fun _ : E ↦ c) :=
      Measure.map_congr hconst
    simpa [Measure.map_id, Measure.map_const, measure_univ] using hmap
  · rintro ⟨c, hc⟩
    simp [hc, Measure.dirac_prod_dirac]

end ObjectivesAndDispersion

/-! ### Appendices C & G: Concrete Sampling, Logit Dynamics, and Generalizations -/

section ImplementationAndGeneralization

/-- Logit transform `logit(x) = log (x / (1 - x))`. -/
noncomputable def logit (x : ℝ) : ℝ :=
  Real.log (x / (1 - x))

/-- Definitional expansion of `logit`. -/
theorem logit_def (x : ℝ) : logit x = Real.log (x / (1 - x)) := by
  unfold logit; rfl

/-- On `(0, 1)`, `logit x = log x - log (1 - x)`. -/
theorem logit_eq_log_sub {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    logit x = Real.log x - Real.log (1 - x) := by
  rw [logit_def, Real.log_div h0.ne' (sub_pos.mpr h1).ne']

/-- At `p = 1 / 2`, `logit (1 / 2) = 0`. -/
theorem logit_half : logit (1 / 2 : ℝ) = 0 := by
  rw [logit_def]
  norm_num

/-- Binary Concrete relaxed mask transform `z₀ = σ((logit(p) + logit(u)) / τ)`. -/
noncomputable def relaxedMask (p τ u : ℝ) : ℝ :=
  Real.sigmoid ((logit p + logit u) / τ)

/-- Definitional expansion of `relaxedMask`. -/
theorem relaxedMask_def (p τ u : ℝ) :
    relaxedMask p τ u = Real.sigmoid ((logit p + logit u) / τ) := by
  unfold relaxedMask; rfl

/-- Every Concrete relaxed mask value lies strictly inside `(0, 1)`. -/
theorem relaxedMask_mem_Ioo (p τ u : ℝ) : relaxedMask p τ u ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [relaxedMask_def]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- For `p = 1 / 2` and `τ = 1`, `relaxedMask (1 / 2) 1 u = u` for all `u ∈ (0, 1)`. -/
theorem relaxedMask_half_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    relaxedMask (1 / 2) 1 u = u := by
  rw [relaxedMask_def, logit_half, zero_add, div_one, logit_def]
  exact Real.sigmoid_log_div_one_sub hu.1 hu.2

/-- Exact uniform recovery: for `p = 1 / 2` and `τ = 1`, pushing `Uniform(0, 1)` forward by
`relaxedMask (1 / 2) 1` reproduces `Uniform(0, 1)`. -/
theorem map_relaxedMask_half_one_uniformMeasure :
    (TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map (relaxedMask (1 / 2) 1) =
      TauCeti.Probability.uniformMeasure (0 : ℝ) 1 := by
  let u := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hae_Ioo : ∀ᵐ x ∂u, x ∈ Set.Ioo (0 : ℝ) 1 := by
    have hae_Ioc := TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)
    have h1 : u {1} = 0 := by
      simp [u, TauCeti.Probability.uniformMeasure_apply]
    have hae_ne : ∀ᵐ x ∂u, x ≠ (1 : ℝ) := ae_iff.mpr (by simpa using h1)
    filter_upwards [hae_Ioc, hae_ne] with x hx hne
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  have hcongr : relaxedMask (1 / 2) 1 =ᵐ[u] id := by
    filter_upwards [hae_Ioo] with x hx
    exact relaxedMask_half_one hx
  rw [Measure.map_congr hcongr, Measure.map_id]

/-- Componentwise binary Concrete relaxed mask vector on `ℝ^{d}`. -/
noncomputable def relaxedMaskVec (d : ℕ) (p τ : ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ relaxedMask p τ (u i)

/-- Definitional expansion of `relaxedMaskVec`. -/
theorem relaxedMaskVec_def (d : ℕ) (p τ : ℝ) (u : Fin d → ℝ) :
    relaxedMaskVec d p τ u = fun i ↦ relaxedMask p τ (u i) := by
  unfold relaxedMaskVec; rfl

/-- Coordinatewise evaluation of `relaxedMaskVec`. -/
@[simp]
theorem relaxedMaskVec_apply (d : ℕ) (p τ : ℝ) (u : Fin d → ℝ) (i : Fin d) :
    relaxedMaskVec d p τ u i = relaxedMask p τ (u i) := by
  unfold relaxedMaskVec; rfl

/-- Every vector produced by `relaxedMaskVec` lies in `(0, 1)^d` and hence inside
`unitCubeMask d`. -/
theorem relaxedMaskVec_mem_unitCubeMask (d : ℕ) (p τ : ℝ) (u : Fin d → ℝ) :
    relaxedMaskVec d p τ u ∈ unitCubeMask d := by
  rw [mem_unitCubeMask]
  intro i
  exact Set.Ioo_subset_Icc_self (relaxedMask_mem_Ioo p τ (u i))

/-- For `p = 1 / 2` and `τ = 1`, pushing the factorised `Uniform(0, 1)^d` law forward by
`relaxedMaskVec d (1 / 2) 1` reproduces `Uniform(0, 1)^d`. -/
theorem map_relaxedMaskVec_half_one_factorised (d : ℕ) :
    (factorisedMaskLaw (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)).map
        (relaxedMaskVec d (1 / 2) 1) =
      factorisedMaskLaw (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1) := by
  let u := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hu_prob : IsProbabilityMeasure u :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 1)
  have hmeas : Measurable (relaxedMask (1 / 2) 1) := by
    unfold relaxedMask
    refine continuous_sigmoid.measurable.comp ?_
    refine (measurable_const.add ?_).div_const 1
    unfold logit
    exact Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))
  have hmap_prob : IsProbabilityMeasure (u.map (relaxedMask (1 / 2) 1)) := by
    rw [show u.map (relaxedMask (1 / 2) 1) = u from map_relaxedMask_half_one_uniformMeasure]
    exact hu_prob
  have hfun : relaxedMaskVec d (1 / 2) 1 = fun z i ↦ relaxedMask (1 / 2) 1 (z i) :=
    funext fun z ↦ relaxedMaskVec_def d (1 / 2) 1 z
  rw [factorisedMaskLaw_def, hfun, Measure.pi_map_pi (fun _ : Fin d ↦ hmeas.aemeasurable)]
  simp only [map_relaxedMask_half_one_uniformMeasure]

/-- Induced mask-space ODE velocity: if `m(t)` satisfies `dm_t/dt = ṽ_ψ(t, σ(m_t))`
componentwise and `z_t = σ(m_t)`, then `z_t ∈ (0, 1)^{d_z}` and
`dz_t/dt = z_t ⊙ (1 - z_t) ⊙ ṽ_ψ(t, z_t)`. -/
theorem hasDerivAt_sigmoid_logitTrajectory {d : ℕ} (m : ℝ → Fin d → ℝ)
    (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (t : ℝ)
    (hm : ∀ i, HasDerivAt (fun s ↦ m s i) (vtilde t (fun j ↦ Real.sigmoid (m t j)) i) t) :
    let z : ℝ → Fin d → ℝ := fun s j ↦ Real.sigmoid (m s j)
    (∀ i, z t i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ i, HasDerivAt (fun s ↦ z s i)
        (z t i * (1 - z t i) * vtilde t (z t) i) t := by
  intro z
  refine ⟨fun i ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, fun i ↦ ?_⟩
  have hd := (Real.hasDerivAt_sigmoid (m t i)).comp t (hm i)
  simpa only [z, Function.comp_def] using hd

/-- Uniform time step `Δt = 1 / L` for an `L`-step discretisation of `[0, 1]`. -/
noncomputable def uniformTimeStep (L : ℕ) : ℝ :=
  (L : ℝ)⁻¹

/-- Definitional expansion of `uniformTimeStep`. -/
theorem uniformTimeStep_def (L : ℕ) : uniformTimeStep L = (L : ℝ)⁻¹ := by
  unfold uniformTimeStep; rfl

/-- Uniform left-endpoint time grid `t_ℓ = ℓ / L` on `[0, 1)` for `L` integration steps. -/
noncomputable def uniformTimeGrid (L : ℕ) (l : Fin L) : ℝ :=
  (l : ℝ) / (L : ℝ)

/-- Every node of `uniformTimeGrid L` lies in `[0, 1)` when `0 < L`. -/
theorem uniformTimeGrid_mem_Ico {L : ℕ} (hL : 0 < L) (l : Fin L) :
    uniformTimeGrid L l ∈ Set.Ico (0 : ℝ) 1 := by
  unfold uniformTimeGrid
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨div_nonneg (Nat.cast_nonneg _) hL_pos.le, ?_⟩
  rw [div_lt_one hL_pos]
  exact Nat.cast_lt.mpr l.isLt

/-- Single Euler step in unconstrained logit space. -/
noncomputable def eulerLogitStep {d : ℕ} (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (t Δt : ℝ) (m : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ m i + Δt * vtilde t (fun j ↦ Real.sigmoid (m j)) i

/-- Definitional expansion of `eulerLogitStep`. -/
theorem eulerLogitStep_def {d : ℕ} (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (t Δt : ℝ) (m : Fin d → ℝ) :
    eulerLogitStep vtilde t Δt m =
      fun i ↦ m i + Δt * vtilde t (fun j ↦ Real.sigmoid (m j)) i := by
  unfold eulerLogitStep; rfl

/-- Single Heun predictor-corrector step in unconstrained logit space. -/
noncomputable def heunLogitStep {d : ℕ} (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (t tnext Δt : ℝ) (m : Fin d → ℝ) : Fin d → ℝ :=
  let mpred := eulerLogitStep vtilde t Δt m
  fun i ↦ m i + (Δt / 2) *
    (vtilde t (fun j ↦ Real.sigmoid (m j)) i + vtilde tnext (fun j ↦ Real.sigmoid (mpred j)) i)

/-- Definitional expansion of `heunLogitStep`. -/
theorem heunLogitStep_def {d : ℕ} (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (t tnext Δt : ℝ) (m : Fin d → ℝ) :
    heunLogitStep vtilde t tnext Δt m =
      let mpred := eulerLogitStep vtilde t Δt m
      fun i ↦ m i + (Δt / 2) *
        (vtilde t (fun j ↦ Real.sigmoid (m j)) i +
          vtilde tnext (fun j ↦ Real.sigmoid (mpred j)) i) := by
  unfold heunLogitStep; rfl

/-- Monte Carlo Euler kinetic action estimator `Â_K(ψ)` in bounded mask space. -/
noncomputable def mcKineticAction {d : ℕ} (K L : ℕ) (tGrid : Fin L → ℝ) (Δt : ℝ)
    (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (z : Fin K → Fin L → Fin d → ℝ) : ℝ :=
  (∑ k : Fin K, (1 / 2 : ℝ) * ∑ l : Fin L, Δt *
      ∑ i : Fin d, (z k l i * (1 - z k l i) * vtilde (tGrid l) (z k l) i) ^ 2) / (K : ℝ)

/-- Nonnegativity of `mcKineticAction` whenever `0 ≤ Δt`. -/
theorem mcKineticAction_nonneg {d : ℕ} (K L : ℕ) (tGrid : Fin L → ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (z : Fin K → Fin L → Fin d → ℝ) :
    0 ≤ mcKineticAction K L tGrid Δt vtilde z := by
  unfold mcKineticAction
  refine div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg hΔt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)))
    (Nat.cast_nonneg K)

/-- Complete empirical Monte Carlo OTD training objective combining the batch-averaged unbiased
Monte Carlo Energy Score with kinetic-action regularisation:
`meanMcEnergyScore n K_ES yhat y + λ_kin * mcKineticAction K_kin L tGrid Δt vtilde z`. -/
noncomputable def mcOtdTrainingObjective {E : Type*} [NormedAddCommGroup E] {d : ℕ}
    (n K_ES K_kin L : ℕ) (yhat : Fin n → Fin K_ES → E) (y : Fin n → E) (lam : ℝ)
    (tGrid : Fin L → ℝ) (Δt : ℝ) (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (z : Fin K_kin → Fin L → Fin d → ℝ) : ℝ :=
  meanMcEnergyScore n K_ES yhat y + lam * mcKineticAction K_kin L tGrid Δt vtilde z

/-- Definitional expansion of `mcOtdTrainingObjective`. -/
theorem mcOtdTrainingObjective_def {E : Type*} [NormedAddCommGroup E] {d : ℕ}
    (n K_ES K_kin L : ℕ) (yhat : Fin n → Fin K_ES → E) (y : Fin n → E) (lam : ℝ)
    (tGrid : Fin L → ℝ) (Δt : ℝ) (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (z : Fin K_kin → Fin L → Fin d → ℝ) :
    mcOtdTrainingObjective n K_ES K_kin L yhat y lam tGrid Δt vtilde z =
      meanMcEnergyScore n K_ES yhat y + lam * mcKineticAction K_kin L tGrid Δt vtilde z := by
  unfold mcOtdTrainingObjective; rfl

/-- Nonnegativity of `mcOtdTrainingObjective` whenever `2 ≤ K_ES`, `0 ≤ lam`, and `0 ≤ Δt`. -/
theorem mcOtdTrainingObjective_nonneg {E : Type*} [NormedAddCommGroup E] {d : ℕ}
    (n : ℕ) {K_ES : ℕ} (hK : 2 ≤ K_ES) (K_kin L : ℕ) (yhat : Fin n → Fin K_ES → E)
    (y : Fin n → E) {lam : ℝ} (hlam : 0 ≤ lam) (tGrid : Fin L → ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (vtilde : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (z : Fin K_kin → Fin L → Fin d → ℝ) :
    0 ≤ mcOtdTrainingObjective n K_ES K_kin L yhat y lam tGrid Δt vtilde z := by
  rw [mcOtdTrainingObjective_def]
  exact add_nonneg (meanMcEnergyScore_nonneg hK yhat y)
    (mul_nonneg hlam (mcKineticAction_nonneg K_kin L tGrid hΔt vtilde z))

/-- Modulated hidden-layer update `h_i = φ(W_i h_{i-1} + b_i) ⊙ z_1^{(i)}`. -/
def modulatedLayerStep {din dout : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin dout) (Fin din) ℝ)
    (b z : Fin dout → ℝ) (h : Fin din → ℝ) : Fin dout → ℝ :=
  modulate z fun i ↦ act ((∑ j : Fin din, W i j * h j) + b i)

/-- Low-latent modulated predictor lifting a lower-dimensional mask `z : Z` via `lift : Z → H`
to the hidden-layer mask space `H` before modulation. -/
def lowLatentPredictor {X Y Z H : Type*} (lift : Z → H) (G : X → H → Y) (x : X) (z : Z) : Y :=
  G x (lift z)

/-- Conditional OT predictor passing a latent variable `z` directly alongside the input `x`. -/
def conditionalPredictor {X Z Y : Type*} (G : X → Z → Y) (x : X) (z : Z) : Y :=
  G x z

/-- Evaluating `lowLatentPredictor` with the identity lift `lift = id` (when `Z = H`) reduces
to `conditionalPredictor`. -/
@[simp]
theorem lowLatentPredictor_id_eq {X H Y : Type*} (G : X → H → Y) (x : X) (z : H) :
    lowLatentPredictor id G x z = conditionalPredictor G x z := by
  unfold lowLatentPredictor conditionalPredictor
  rfl

end ImplementationAndGeneralization

end Papers.arxiv_2609_33377


