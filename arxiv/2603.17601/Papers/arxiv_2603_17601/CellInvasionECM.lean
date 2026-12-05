module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Carles Falcó, Ruth E.
   Baker, "An Optimal Control Approach to Nonlinear Wave Speed Selection in Reaction-Diffusion
   Equations", arXiv:2603.17601 (v1), https://arxiv.org/abs/2603.17601v1, DOI:
   https://doi.org/10.1137/26m186345x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17601.TwoSpeciesWeakCoupling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_17601.PushedCriterion
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Models of Cell Invasion into Extracellular Matrix

Formalizes Subsection 4.1 (`main.tex` lines 715–774) of
`arXiv:2603.17601v1` under standard Lean axioms: volume-filling cell diffusion `1 - ρ₂` coupled to
ECM degradation `-κ * ρ₁ * ρ₂` under Colson (`f_C`) and Browning (`f_B`) proliferation reactions.

## Main declarations
- `ecmDiffusivity`, `ecmColsonReaction`, `ecmBrowningReaction`, `IsECMInvasionWaveBoundary`,
  `linearMarginalSpeed_ecmColson`, `linearMarginalSpeed_ecmBrowning`: PDE/ODE and linear speeds.
- `ecmLeadingOrderProfile`, `hasDerivAt_ecmLeadingOrderProfile_optimalSlope`,
  `eq_ecmLeadingOrderProfile_of_optimalSlope_ode`: leading-order ECM profile and ODE uniqueness.
- `twoSpeciesBetaNumerator_colson_eq`, `ecmColsonPrintedNumerator`,
  `twoSpeciesBetaNumerator_colson_ne_printed`, `twoSpeciesBetaNumerator_browning_eq`,
  `twoSpeciesBetaNumerator_browning_ecmLeadingOrderProfile_eq`, `ecmBrowningPrintedNumerator`,
  `ecmBrowningPrintedNumerator_lt_twoSpeciesBetaNumerator_one`: repaired `M_C`, `M_B` and errata.
- `tendsto_twoSpeciesBetaFunctional_colson_two`, `tendsto_twoSpeciesBetaFunctional_browning_two`,
  `eventually_exists_gt_linear_colson`, `eventually_exists_gt_linear_browning`,
  `ecmInvasionWave_benchmark`: linear speed recovery, large-`κ` selection, and wave benchmark.

## Source correspondence
- `\label{eq:ECM_u}`, boundary limits, linear speeds (lines 715–741): §1.
- Leading-order profile, `\label{eq:N_vp}`–`\label{eq:N2}`, selection (lines 742–774): §§2–5.

## Formalization Notes
- **README.md#formalization-notes Item 8 (`\label{eq:N1}`, line 753 of `arXiv:2603.17601v1`)**:
  prints denominator
  `(ν / (1 - ν)) * (1 - u) ^ (κ * β / c ^ 2 + 1)` instead of
  `1 + (ν / (1 - ν)) * (1 - u) ^ (κ * β / c ^ 2)`; disproved in
  `twoSpeciesBetaNumerator_colson_ne_printed`, repaired in `twoSpeciesBetaNumerator_colson_eq`.
- **README.md#formalization-notes Item 9 (`\label{eq:N2}`, line 758 of `arXiv:2603.17601v1`)**:
  prints third numerator
  term `-γ * (1 - u₁) ^ (1 - β) * (1 - u₁) ^ (β + η)` instead of
  `-γ * u₁ ^ (2 - β) * (1 - u₁) ^ (β + η)`; disproved in
  `ecmBrowningPrintedNumerator_lt_twoSpeciesBetaNumerator_one`, repaired in
  `twoSpeciesBetaNumerator_browning_ecmLeadingOrderProfile_eq`.
-/

public section
open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2603_17601

/-! ### 1. ECM invasion PDE, reaction models, boundary conditions, and linear marginal speeds -/
section ECMModels
/-- Volume-filling cell diffusivity `D(ρ₁, ρ₂) = 1 - ρ₂` reduced linearly by ECM density `ρ₂`. -/
def ecmDiffusivity : ℝ → ℝ → ℝ := fun _ ρ₂ ↦ 1 - ρ₂
/-- Definitional unfolding of `ecmDiffusivity`. -/
theorem ecmDiffusivity_def (ρ₁ ρ₂ : ℝ) : ecmDiffusivity ρ₁ ρ₂ = 1 - ρ₂ := by rfl
@[simp, grind =] theorem ecmDiffusivity_apply (ρ₁ ρ₂ : ℝ) :
    ecmDiffusivity ρ₁ ρ₂ = 1 - ρ₂ := by rfl
/-- Logistic cell proliferation reaction `f_C(ρ₁, ρ₂) = ρ₁ * (1 - ρ₁)`. -/
def ecmColsonReaction : ℝ → ℝ → ℝ := fun ρ₁ _ ↦ ρ₁ * (1 - ρ₁)
/-- Definitional unfolding of `ecmColsonReaction`. -/
theorem ecmColsonReaction_def (ρ₁ ρ₂ : ℝ) : ecmColsonReaction ρ₁ ρ₂ = ρ₁ * (1 - ρ₁) := by rfl
@[simp, grind =] theorem ecmColsonReaction_apply (ρ₁ ρ₂ : ℝ) :
    ecmColsonReaction ρ₁ ρ₂ = ρ₁ * (1 - ρ₁) := by rfl
/-- Leading-edge vanishing `ecmColsonReaction 0 ρ₂ = 0` for every `ρ₂`. -/
theorem ecmColsonReaction_zero_left (ρ₂ : ℝ) : ecmColsonReaction 0 ρ₂ = 0 := by simp
/-- Back-edge vanishing `ecmColsonReaction 1 ρ₂ = 0` for every `ρ₂`. -/
theorem ecmColsonReaction_one_left (ρ₂ : ℝ) : ecmColsonReaction 1 ρ₂ = 0 := by simp
/-- Volume-filling proliferation reaction `f_B(ρ₁, ρ₂) = ρ₁ * (1 - ρ₁ - ρ₂)`. -/
def ecmBrowningReaction (ρ₁ ρ₂ : ℝ) : ℝ := ρ₁ * (1 - ρ₁ - ρ₂)
/-- Definitional unfolding of `ecmBrowningReaction`. -/
theorem ecmBrowningReaction_def (ρ₁ ρ₂ : ℝ) :
    ecmBrowningReaction ρ₁ ρ₂ = ρ₁ * (1 - ρ₁ - ρ₂) := by rfl
@[simp, grind =] theorem ecmBrowningReaction_apply (ρ₁ ρ₂ : ℝ) :
    ecmBrowningReaction ρ₁ ρ₂ = ρ₁ * (1 - ρ₁ - ρ₂) := by rfl
/-- Leading-edge vanishing `ecmBrowningReaction 0 ρ₂ = 0` for every `ρ₂`. -/
theorem ecmBrowningReaction_zero_left (ρ₂ : ℝ) : ecmBrowningReaction 0 ρ₂ = 0 := by simp
/-- Invaded back-edge equilibrium `ecmBrowningReaction 1 0 = 0` at `(ρ₁, ρ₂) = (1, 0)`. -/
theorem ecmBrowningReaction_one_zero : ecmBrowningReaction 1 0 = 0 := by simp
/-- Moving-frame limits `(u₁, u₂) → (1, 0)` at `-∞` and `(0, ν)` at `+∞` (`0 ≤ ν ≤ 1`). -/
def IsECMInvasionWaveBoundary (ν : ℝ) (u₁ u₂ : ℝ → ℝ) : Prop :=
  0 ≤ ν ∧ ν ≤ 1 ∧ Tendsto u₁ atBot (𝓝 1) ∧ Tendsto u₂ atBot (𝓝 0) ∧
    Tendsto u₁ atTop (𝓝 0) ∧ Tendsto u₂ atTop (𝓝 ν)
/-- Definitional unfolding of `IsECMInvasionWaveBoundary`. -/
theorem isECMInvasionWaveBoundary_def (ν : ℝ) (u₁ u₂ : ℝ → ℝ) :
    IsECMInvasionWaveBoundary ν u₁ u₂ = (0 ≤ ν ∧ ν ≤ 1 ∧ Tendsto u₁ atBot (𝓝 1) ∧
      Tendsto u₂ atBot (𝓝 0) ∧ Tendsto u₁ atTop (𝓝 0) ∧ Tendsto u₂ atTop (𝓝 ν)) := by rfl
@[simp, grind =] theorem isECMInvasionWaveBoundary_iff {ν : ℝ} {u₁ u₂ : ℝ → ℝ} :
    IsECMInvasionWaveBoundary ν u₁ u₂ ↔ 0 ≤ ν ∧ ν ≤ 1 ∧ Tendsto u₁ atBot (𝓝 1) ∧
      Tendsto u₂ atBot (𝓝 0) ∧ Tendsto u₁ atTop (𝓝 0) ∧ Tendsto u₂ atTop (𝓝 ν) := by exact Iff.rfl
/-- Explicit PDE specialization of `IsMultispeciesRDSolution` to the cell–ECM invasion system. -/
theorem isMultispeciesRDSolution_ecm_iff {κ : ℝ} {f ρ₁ ρ₂ : ℝ → ℝ → ℝ} :
    IsMultispeciesRDSolution ecmDiffusivity f (degradationReaction κ) ρ₁ ρ₂ ↔
      ∀ x t : ℝ, 0 ≤ t → DifferentiableAt ℝ (fun s ↦ ρ₁ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ₁ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ (1 - ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ ρ₂ x s) t ∧
        deriv (fun s ↦ ρ₁ x s) t =
          deriv (fun y ↦ (1 - ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y) x + f (ρ₁ x t) (ρ₂ x t) ∧
        deriv (fun s ↦ ρ₂ x s) t = -κ * ρ₁ x t * ρ₂ x t := by simp [isMultispeciesRDSolution_iff]
/-- Explicit travelling-wave ODE specialization of `IsMultispeciesTravellingWaveODE`. -/
theorem isMultispeciesTravellingWaveODE_ecm_iff {c κ : ℝ} {f : ℝ → ℝ → ℝ} {u₁ v u₂ : ℝ → ℝ} :
    IsMultispeciesTravellingWaveODE c ecmDiffusivity f (degradationReaction κ) u₁ v u₂ ↔
      ∀ z : ℝ, HasDerivAt u₁ (-v z) z ∧
        HasDerivAt (fun ξ ↦ (1 - u₂ ξ) * v ξ) (-c * v z + f (u₁ z) (u₂ z)) z ∧
        DifferentiableAt ℝ u₂ z ∧ c * deriv u₂ z = κ * u₁ z * u₂ z := by
  simp only [isMultispeciesTravellingWaveODE_iff, ecmDiffusivity_apply,
    degradationReaction_apply, smul_eq_mul]
  exact forall_congr' fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Explicit phase-plane ODE specialization of `IsMultispeciesPhasePlaneODE`. -/
theorem isMultispeciesPhasePlaneODE_ecm_iff {c κ : ℝ} {f : ℝ → ℝ → ℝ} {v u₂ : ℝ → ℝ} :
    IsMultispeciesPhasePlaneODE c ecmDiffusivity f (degradationReaction κ) v u₂ ↔
      ∀ q ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun r ↦ (1 - u₂ r) * v r) q ∧
        v q * deriv (fun r ↦ (1 - u₂ r) * v r) q = c * v q - f q (u₂ q) ∧
        DifferentiableAt ℝ u₂ q ∧ c * v q * deriv u₂ q = -κ * q * u₂ q := by
  simp [isMultispeciesPhasePlaneODE_iff, mul_assoc]
/-- Spatial far-field limits as `x → ±∞` at fixed time `t` under `IsECMInvasionWaveBoundary`. -/
theorem ecm_travellingWave_spatial_limits
    {ν c : ℝ} {u₁ u₂ : ℝ → ℝ} (hbc : IsECMInvasionWaveBoundary ν u₁ u₂) (t : ℝ) :
    Tendsto (fun x ↦ u₁ (x - c * t)) atBot (𝓝 1) ∧ Tendsto (fun x ↦ u₂ (x - c * t)) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ u₁ (x - c * t)) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ u₂ (x - c * t)) atTop (𝓝 ν) := by
  rw [isECMInvasionWaveBoundary_iff] at hbc
  have hb : Tendsto (fun x ↦ x - c * t) atBot atBot :=
    (tendsto_atBot_add_const_right _ (-(c * t)) tendsto_id).congr fun x ↦ (sub_eq_add_neg x _).symm
  have ht : Tendsto (fun x ↦ x - c * t) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-(c * t)) tendsto_id).congr fun x ↦ (sub_eq_add_neg x _).symm
  exact ⟨hbc.2.2.1.comp hb, hbc.2.2.2.1.comp hb, hbc.2.2.2.2.1.comp ht, hbc.2.2.2.2.2.comp ht⟩
private lemma hasDerivAt_ecmColsonReaction_zero (ν : ℝ) :
    HasDerivAt (fun u₁ ↦ ecmColsonReaction u₁ ν) 1 0 :=
  (((hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_id' (0 : ℝ)).const_sub 1)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
private lemma hasDerivAt_ecmBrowningReaction_zero (ν : ℝ) :
    HasDerivAt (fun u₁ ↦ ecmBrowningReaction u₁ ν) (1 - ν) 0 :=
  (((hasDerivAt_id' (0 : ℝ)).mul (((hasDerivAt_id' (0 : ℝ)).const_sub 1).sub_const ν))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
/-- Linear marginal wave speed `2 * √(1 - ν)` for the Colson ECM model at `(0, ν)`. -/
theorem linearMarginalSpeed_ecmColson (ν : ℝ) :
    linearMarginalSpeed (ecmDiffusivity 0 ν) (deriv (fun u₁ ↦ ecmColsonReaction u₁ ν) 0) =
      2 * Real.sqrt (1 - ν) := by
  rw [linearMarginalSpeed_apply, ecmDiffusivity_apply,
    (hasDerivAt_ecmColsonReaction_zero ν).deriv, mul_one]
/-- Linear marginal wave speed `2 * (1 - ν)` for the Browning ECM model at `(0, ν)` (`ν ≤ 1`). -/
theorem linearMarginalSpeed_ecmBrowning {ν : ℝ} (hν : ν ≤ 1) :
    linearMarginalSpeed (ecmDiffusivity 0 ν) (deriv (fun u₁ ↦ ecmBrowningReaction u₁ ν) 0) =
      2 * (1 - ν) := by
  rw [linearMarginalSpeed_apply, ecmDiffusivity_apply,
    (hasDerivAt_ecmBrowningReaction_zero ν).deriv, ← sq, Real.sqrt_sq (sub_nonneg.mpr hν)]
end ECMModels

/-! ### 2. Exact leading-order ECM profile and phase-plane ODE resolution -/
section LeadingOrderProfile
/-- Exact leading-order ECM profile `u₂(u₁) = ν * (1 - u₁) ^ η / (1 - ν + ν * (1 - u₁) ^ η)`. -/
noncomputable def ecmLeadingOrderProfile (ν η u₁ : ℝ) : ℝ :=
  ν * (1 - u₁) ^ η / (1 - ν + ν * (1 - u₁) ^ η)
/-- Definitional unfolding of `ecmLeadingOrderProfile`. -/
theorem ecmLeadingOrderProfile_def (ν η u₁ : ℝ) :
    ecmLeadingOrderProfile ν η u₁ = ν * (1 - u₁) ^ η / (1 - ν + ν * (1 - u₁) ^ η) := by rfl
@[simp, grind =] theorem ecmLeadingOrderProfile_apply (ν η u₁ : ℝ) :
    ecmLeadingOrderProfile ν η u₁ = ν * (1 - u₁) ^ η / (1 - ν + ν * (1 - u₁) ^ η) := by rfl
/-- Odds-ratio representation of `ecmLeadingOrderProfile` with `γ = ν / (1 - ν)` for `ν ≠ 1`. -/
theorem ecmLeadingOrderProfile_eq_div_one_add {ν : ℝ} (hν : ν ≠ 1) (η u₁ : ℝ) :
    ecmLeadingOrderProfile ν η u₁ =
      (ν / (1 - ν)) * (1 - u₁) ^ η / (1 + (ν / (1 - ν)) * (1 - u₁) ^ η) := by
  have h1ν : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  rw [ecmLeadingOrderProfile_apply, div_mul_eq_mul_div, one_add_div h1ν,
    div_div_div_cancel_right₀ h1ν]
private lemma ecmLeadingOrderProfile_denom_pos
    {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) (η : ℝ) {u₁ : ℝ} (hu₁ : u₁ < 1) :
    0 < 1 - ν + ν * (1 - u₁) ^ η := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν_lt
  · simpa using Real.rpow_pos_of_pos (sub_pos.mpr hu₁) η
  · linarith [sub_pos.mpr hν_lt, mul_nonneg hν.1 (Real.rpow_nonneg (sub_pos.mpr hu₁).le η)]
/-- Complementary diffusivity identity `1 - u₂(u₁) = 1 / (1 + (ν / (1 - ν)) * (1 - u₁) ^ η)`. -/
theorem one_sub_ecmLeadingOrderProfile_eq_div_one_add
    {ν : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (η : ℝ) {u₁ : ℝ} (hu₁ : u₁ ≤ 1) :
    1 - ecmLeadingOrderProfile ν η u₁ = 1 / (1 + (ν / (1 - ν)) * (1 - u₁) ^ η) := by
  have hden : 1 - ν + ν * (1 - u₁) ^ η ≠ 0 :=
    (by linarith [sub_pos.mpr hν.2, mul_nonneg hν.1 (Real.rpow_nonneg (sub_nonneg.mpr hu₁) η)] :
      0 < 1 - ν + ν * (1 - u₁) ^ η).ne'
  rw [ecmLeadingOrderProfile_apply]; field_simp [(sub_pos.mpr hν.2).ne', hden]; ring
/-- Leading-edge initial condition `ecmLeadingOrderProfile ν η 0 = ν`. -/
theorem ecmLeadingOrderProfile_zero (ν η : ℝ) : ecmLeadingOrderProfile ν η 0 = ν := by simp
/-- Vanishing limit `Tendsto (ecmLeadingOrderProfile ν η) (𝓝[<] 1) (𝓝 0)` (`ν ≠ 1`, `0 < η`). -/
theorem tendsto_ecmLeadingOrderProfile_one {ν η : ℝ} (hν : ν ≠ 1) (hη : 0 < η) :
    Tendsto (ecmLeadingOrderProfile ν η) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous fun u₁ : ℝ ↦ 1 - u₁ := continuous_const.sub continuous_id
  have hr := ((Real.continuous_rpow_const hη.le).tendsto' 0 0 (Real.zero_rpow hη.ne')).comp
    (by simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds :
      Tendsto (fun u₁ : ℝ ↦ 1 - u₁) (𝓝[<] 1) (𝓝 0))
  have hdiv := (hr.const_mul ν).div ((hr.const_mul ν).const_add (1 - ν))
    (by simpa using sub_ne_zero.mpr hν.symm)
  rw [mul_zero, zero_div] at hdiv; exact hdiv.congr fun _ ↦ rfl
/-- Nonnegativity `0 ≤ ecmLeadingOrderProfile ν η u₁` for `ν ∈ [0, 1]` and `u₁ ≤ 1`. -/
theorem ecmLeadingOrderProfile_nonneg
    {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) (η : ℝ) {u₁ : ℝ} (hu₁ : u₁ ≤ 1) :
    0 ≤ ecmLeadingOrderProfile ν η u₁ := by
  have hw : 0 ≤ (1 - u₁) ^ η := Real.rpow_nonneg (sub_nonneg.mpr hu₁) η
  exact div_nonneg (mul_nonneg hν.1 hw) (add_nonneg (sub_nonneg.mpr hν.2) (mul_nonneg hν.1 hw))
/-- Upper bound `ecmLeadingOrderProfile ν η u₁ ≤ ν` on `[0, 1)` when `ν ∈ [0, 1]` and `0 ≤ η`. -/
theorem ecmLeadingOrderProfile_le
    {ν η u₁ : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) (hη : 0 ≤ η) (hu₁ : u₁ ∈ Ico (0 : ℝ) 1) :
    ecmLeadingOrderProfile ν η u₁ ≤ ν := by
  rw [ecmLeadingOrderProfile_apply, div_le_iff₀ (ecmLeadingOrderProfile_denom_pos hν η hu₁.2)]
  have hw : (1 - u₁) ^ η ≤ 1 := Real.rpow_le_one (sub_pos.mpr hu₁.2).le (by linarith [hu₁.1]) hη
  linarith [mul_nonneg (mul_nonneg hν.1 (sub_nonneg.mpr hν.2)) (sub_nonneg.mpr hw),
    show ν * (1 - ν + ν * (1 - u₁) ^ η) - ν * (1 - u₁) ^ η =
      ν * (1 - ν) * (1 - (1 - u₁) ^ η) by ring]
private lemma hasDerivAt_ecmLeadingOrderProfile
    {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) (η : ℝ) {u₁ : ℝ} (hu₁ : u₁ < 1) :
    HasDerivAt (ecmLeadingOrderProfile ν η) (-η * ((1 - ecmLeadingOrderProfile ν η u₁) *
      ecmLeadingOrderProfile ν η u₁ / (1 - u₁))) u₁ := by
  have hu1_pos : 0 < 1 - u₁ := sub_pos.mpr hu₁
  have hden_ne := (ecmLeadingOrderProfile_denom_pos hν η hu₁).ne'
  have hw_d : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ η) (-η * (1 - u₁) ^ (η - 1)) u₁ :=
    (((hasDerivAt_id' u₁).const_sub 1).rpow_const (Or.inl hu1_pos.ne')).congr_deriv (by ring)
  have hnum_d := hw_d.const_mul ν
  have hrpow : (1 - u₁) ^ (η - 1) * (1 - u₁) = (1 - u₁) ^ η := by
    rw [← Real.rpow_add_one hu1_pos.ne', sub_add_cancel]
  exact ((hnum_d.div (hnum_d.const_add (1 - ν)) hden_ne).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
      rw [ecmLeadingOrderProfile_apply]; field_simp [hden_ne, hu1_pos.ne']
      linear_combination -η * ν * (1 - ν) * hrpow)
/-- Exact resolution of the leading-order ECM phase-plane state ODE on `(0, 1)` along
`twoSpeciesOptimalSlope` for the power-ratio test family with `η = κ * β / c ^ 2`. -/
theorem hasDerivAt_ecmLeadingOrderProfile_optimalSlope
    {ν κ c β u₁ : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (hc : c ≠ 0) (hβ : β ≠ 0)
    (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    let u₂ := ecmLeadingOrderProfile ν (κ * β / c ^ 2)
    HasDerivAt u₂ (-(κ / c) * (u₁ * u₂ u₁ / twoSpeciesOptimalSlope c ecmDiffusivity
      (powerRatioTest β) (powerRatioTestNegDeriv β) u₂ u₁)) u₁ := by
  dsimp only
  have hD_ne : ecmDiffusivity u₁ (ecmLeadingOrderProfile ν (κ * β / c ^ 2) u₁) ≠ 0 := by
    rw [ecmDiffusivity_apply, one_sub_ecmLeadingOrderProfile_eq_div_one_add hν _ hu₁.2.le]
    exact one_div_ne_zero (by
      linarith [mul_nonneg (div_nonneg hν.1 (sub_pos.mpr hν.2).le)
        (Real.rpow_nonneg (sub_pos.mpr hu₁.2).le (κ * β / c ^ 2))])
  rw [leadingOrder_secondary_ode_powerRatioTest_eq hc hβ hu₁ hD_ne, ecmDiffusivity_apply]
  exact hasDerivAt_ecmLeadingOrderProfile ⟨hν.1, hν.2.le⟩ (κ * β / c ^ 2) hu₁.2
/-- Uniqueness of `ecmLeadingOrderProfile ν (κ * β / c ^ 2)` among continuous `[0, 1)` solutions
with `u₂ 0 = ν` and `u₂ q ∈ (0, 1)` on `(0, 1)` solving the `twoSpeciesOptimalSlope` ODE. -/
theorem eq_ecmLeadingOrderProfile_of_optimalSlope_ode
    {ν κ c β : ℝ} {u₂ : ℝ → ℝ} (hν : ν ≠ 1) (hc : c ≠ 0) (hβ : β ≠ 0)
    (hu₂_cont : ContinuousOn u₂ (Ico (0 : ℝ) 1)) (hu₂_zero : u₂ 0 = ν)
    (hu₂_mem : ∀ q ∈ Ioo (0 : ℝ) 1, u₂ q ∈ Ioo (0 : ℝ) 1)
    (hu₂_ode : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q /
      twoSpeciesOptimalSlope c ecmDiffusivity (powerRatioTest β) (powerRatioTestNegDeriv β)
        u₂ q)) q) :
    ∀ u₁ ∈ Ico (0 : ℝ) 1, u₂ u₁ = ecmLeadingOrderProfile ν (κ * β / c ^ 2) u₁ := by
  set η := κ * β / c ^ 2; intro u₁ hu₁; rcases eq_or_lt_of_le hu₁.1 with rfl | hu₁_pos
  · rw [hu₂_zero, ecmLeadingOrderProfile_zero]
  · have h1u₂_ne : ∀ q ∈ Icc (0 : ℝ) u₁, 1 - u₂ q ≠ 0 := fun q hq ↦ by
      rcases eq_or_lt_of_le hq.1 with rfl | hq0
      · exact hu₂_zero ▸ sub_ne_zero.mpr hν.symm
      · exact sub_ne_zero.mpr (hu₂_mem q ⟨hq0, hq.2.trans_lt hu₁.2⟩).2.ne.symm
    let H : ℝ → ℝ := fun q ↦ (u₂ q / (1 - u₂ q)) * (1 - q) ^ (-η)
    have hu_c : ContinuousOn u₂ (Icc 0 u₁) := hu₂_cont.mono fun q hq ↦ ⟨hq.1, hq.2.trans_lt hu₁.2⟩
    have hH_c : ContinuousOn H (Icc 0 u₁) := (hu_c.div (continuousOn_const.sub hu_c) h1u₂_ne).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun q (hq : q ∈ Icc 0 u₁) ↦
        Or.inl (sub_pos.mpr (hq.2.trans_lt hu₁.2)).ne')
    have hH_d : ∀ q ∈ Ioo (0 : ℝ) u₁, HasDerivAt H 0 q := fun q hq ↦ by
      have hq1 : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans hu₁.2⟩
      have h1q : 0 < 1 - q := sub_pos.mpr hq1.2; have h1u := h1u₂_ne q ⟨hq.1.le, hq.2.le⟩
      have hD_ne : ecmDiffusivity q (u₂ q) ≠ 0 := ecmDiffusivity_apply q (u₂ q) ▸ h1u
      have hrew := leadingOrder_secondary_ode_powerRatioTest_eq (κ := κ) hc hβ hq1 hD_ne
      rw [ecmDiffusivity_apply] at hrew
      have hd_u : HasDerivAt u₂ (-η * ((1 - u₂ q) * u₂ q / (1 - q))) q := hrew ▸ hu₂_ode q hq1
      have hd_q : HasDerivAt (fun r ↦ u₂ r / (1 - u₂ r)) _ q :=
        (hd_u.div (hd_u.const_sub 1) h1u).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hd_r : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ (-η)) (η * (1 - q) ^ (-η - 1)) q :=
        (((hasDerivAt_id' q).const_sub 1).rpow_const (Or.inl h1q.ne')).congr_deriv (by ring)
      have hrp : (1 - q) ^ (-η - 1) * (1 - q) = (1 - q) ^ (-η) := by
        rw [← Real.rpow_add_one h1q.ne', sub_add_cancel]
      exact ((hd_q.mul hd_r).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by field_simp [h1u, h1q.ne']; linear_combination η * u₂ q * hrp)
    have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu₁_pos.le hH_c
      (fun q hq ↦ (hH_d q hq).hasDerivWithinAt) intervalIntegrable_const
    have h1ν : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
    have hHeq : (u₂ u₁ / (1 - u₂ u₁)) * (1 - u₁) ^ (-η) = ν / (1 - ν) := by
      simp only [intervalIntegral.integral_zero] at hint
      linarith [show H 0 = ν / (1 - ν) by simp [H, hu₂_zero]]
    rw [Real.rpow_neg (sub_pos.mpr hu₁.2).le] at hHeq
    field_simp [h1u₂_ne u₁ ⟨hu₁_pos.le, le_rfl⟩, h1ν,
      (Real.rpow_pos_of_pos (sub_pos.mpr hu₁.2) η).ne'] at hHeq
    have hlin : u₂ u₁ * (1 - ν + ν * (1 - u₁) ^ η) = ν * (1 - u₁) ^ η := by linarith
    rwa [ecmLeadingOrderProfile_apply,
      eq_div_iff (fun hz ↦ h1ν (by rw [hz, mul_zero] at hlin; linarith))]
end LeadingOrderProfile

private lemma integral_quad_Ioo (a b c : ℝ) :
    (∫ u in Ioo (0 : ℝ) 1, (a + b * u + c * u ^ 2)) = a + b / 2 + c / 3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let P : ℝ → ℝ := fun u ↦ a * u + b / 2 * u ^ 2 + c / 3 * u ^ 3
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt P (a + b * u + c * u ^ 2) u := fun u _ ↦
    (((((hasDerivAt_id' u).const_mul a).add (((hasDerivAt_id' u).pow 2).const_mul (b / 2))).add
      (((hasDerivAt_id' u).pow 3).const_mul (c / 3))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u : ℝ ↦ a + b * u + c * u ^ 2).intervalIntegrable 0 1)]
  dsimp [P]; ring

/-! ### 3. Colson `M_C(β)` integral formula and Item 8 disproof -/
section ColsonNumerator
/-- Sharp repaired integral formula for the Colson Beta numerator `M_C(β)` on `ν ∈ [0, 1)`. -/
theorem twoSpeciesBetaNumerator_colson_eq {ν : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (κ c β : ℝ) :
    twoSpeciesBetaNumerator ecmDiffusivity ecmColsonReaction
        (ecmLeadingOrderProfile ν (κ * β / c ^ 2)) β =
      ∫ u in Ioo (0 : ℝ) 1, u ^ (1 - β) * (1 - u) ^ (1 + β) /
        (1 + (ν / (1 - ν)) * (1 - u) ^ (κ * β / c ^ 2)) := by
  rw [twoSpeciesBetaNumerator_eq_integral_rpow]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [ecmDiffusivity_apply, ecmColsonReaction_apply,
    one_sub_ecmLeadingOrderProfile_eq_div_one_add hν _ hu.2.le,
    show 1 / (1 + (ν / (1 - ν)) * (1 - u) ^ (κ * β / c ^ 2)) * (u * (1 - u)) *
      u ^ (-β) * (1 - u) ^ β = ((u ^ (-β) * u) * ((1 - u) ^ β * (1 - u))) /
      (1 + (ν / (1 - ν)) * (1 - u) ^ (κ * β / c ^ 2)) by ring,
    ← Real.rpow_add_one hu.1.ne', ← Real.rpow_add_one (sub_pos.mpr hu.2).ne',
    show -β + 1 = 1 - β by ring, add_comm β 1]
/-- Printed Colson numerator with `+ 1` inside the exponent `(κ * β / c ^ 2 + 1)`. -/
noncomputable def ecmColsonPrintedNumerator (ν κ c β : ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1,
    u ^ (1 - β) * (1 - u) ^ (1 + β) / ((ν / (1 - ν)) * (1 - u) ^ (κ * β / c ^ 2 + 1))
/-- Definitional unfolding of `ecmColsonPrintedNumerator`. -/
theorem ecmColsonPrintedNumerator_def (ν κ c β : ℝ) :
    ecmColsonPrintedNumerator ν κ c β = ∫ u in Ioo (0 : ℝ) 1,
      u ^ (1 - β) * (1 - u) ^ (1 + β) / ((ν / (1 - ν)) * (1 - u) ^ (κ * β / c ^ 2 + 1)) := by rfl
@[simp, grind =] theorem ecmColsonPrintedNumerator_apply (ν κ c β : ℝ) :
    ecmColsonPrintedNumerator ν κ c β = ∫ u in Ioo (0 : ℝ) 1,
      u ^ (1 - β) * (1 - u) ^ (1 + β) / ((ν / (1 - ν)) * (1 - u) ^ (κ * β / c ^ 2 + 1)) := by rfl
/-- At `κ = 0` and `β = 1`, the true Colson numerator equals `(1 - ν) / 3` on `ν ∈ [0, 1)`. -/
theorem twoSpeciesBetaNumerator_colson_zero_one {ν : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (c : ℝ) :
    twoSpeciesBetaNumerator ecmDiffusivity ecmColsonReaction
        (ecmLeadingOrderProfile ν (0 * 1 / c ^ 2)) 1 = (1 - ν) / 3 := by
  have h1ν : 1 - ν ≠ 0 := (sub_pos.mpr hν.2).ne'
  rw [twoSpeciesBetaNumerator_colson_eq hν 0 c 1,
    setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ show (_ : ℝ) =
      (1 - ν) + (-2 * (1 - ν)) * u + (1 - ν) * u ^ 2 by
      simp only [sub_self, zero_div, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_zero,
        Real.rpow_two, mul_one, one_mul]; field_simp [h1ν]; ring, integral_quad_Ioo]; ring
/-- At `κ = 0` and `β = 1`, `ecmColsonPrintedNumerator` equals `(1 - ν) / (2 * ν)` on `(0, 1)`. -/
theorem ecmColsonPrintedNumerator_zero_one {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ecmColsonPrintedNumerator ν 0 c 1 = (1 - ν) / (2 * ν) := by
  have h1ν : 1 - ν ≠ 0 := (sub_pos.mpr hν.2).ne'
  rw [ecmColsonPrintedNumerator_apply,
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ show (_ : ℝ) =
      (1 - ν) / ν + (-(1 - ν) / ν) * u + 0 * u ^ 2 by
      rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
        show (0 : ℝ) * 1 / c ^ 2 + 1 = 1 by ring, Real.rpow_zero, Real.rpow_one, Real.rpow_two,
        one_mul]; field_simp [h1ν, hν.1.ne', (sub_pos.mpr hu.2).ne']; ring,
    integral_quad_Ioo]; ring
/-- Counterexample on strictly positive parameters (`ν = 1 / 2`, `κ = c ^ 2`, `c ≠ 0`, `β = 1`)
disproving `twoSpeciesBetaNumerator = ecmColsonPrintedNumerator`. -/
theorem twoSpeciesBetaNumerator_colson_ne_printed {c : ℝ} (hc : c ≠ 0) :
    twoSpeciesBetaNumerator ecmDiffusivity ecmColsonReaction
        (ecmLeadingOrderProfile (1 / 2) (c ^ 2 * 1 / c ^ 2)) 1 ≠
      ecmColsonPrintedNumerator (1 / 2) (c ^ 2) c 1 := by
  have heta : c ^ 2 * 1 / c ^ 2 = 1 := by field_simp [hc]
  have hprint : ecmColsonPrintedNumerator (1 / 2) (c ^ 2) c 1 = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    rw [ecmColsonPrintedNumerator_apply, setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      show (_ : ℝ) = 1 by rw [heta, show (1 : ℝ) - 1 = 0 by norm_num,
        show (1 : ℝ) + 1 = 2 by norm_num, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num,
        Real.rpow_zero, one_mul, div_self (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) 2).ne'],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have htrue : twoSpeciesBetaNumerator ecmDiffusivity ecmColsonReaction
      (ecmLeadingOrderProfile (1 / 2) (c ^ 2 * 1 / c ^ 2)) 1 =
      ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 / (2 - u) := by
    rw [twoSpeciesBetaNumerator_colson_eq ⟨by norm_num, by norm_num⟩ (c ^ 2) c 1,
      setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ show (_ : ℝ) = (1 - u) ^ 2 / (2 - u) by
        rw [heta, show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
          Real.rpow_zero, Real.rpow_one, Real.rpow_two]; norm_num; ring,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hiv : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ 2 / (2 - u)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn fun u (hu : u ∈ Icc 0 1) ↦
      (by linarith [hu.2] : (0 : ℝ) < 2 - u).ne').intervalIntegrable_of_Icc zero_le_one
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_const (c := (1 : ℝ))).sub hiv)
    (fun u hu ↦ sub_pos.mpr ((div_lt_one (by linarith [hu.2])).mpr (by nlinarith [hu.1, hu.2])))
    zero_lt_one
  rw [intervalIntegral.integral_sub intervalIntegrable_const hiv] at hpos; linarith
/-- Universal refutation of `twoSpeciesBetaNumerator = ecmColsonPrintedNumerator` on `(0, 1)`. -/
theorem not_forall_twoSpeciesBetaNumerator_colson_eq_printed :
    ¬ ∀ (ν κ c β : ℝ), ν ∈ Ioo (0 : ℝ) 1 → 0 < κ → 0 < c → β ∈ Ioo (0 : ℝ) 2 →
      twoSpeciesBetaNumerator ecmDiffusivity ecmColsonReaction
        (ecmLeadingOrderProfile ν (κ * β / c ^ 2)) β = ecmColsonPrintedNumerator ν κ c β :=
  fun hall ↦ twoSpeciesBetaNumerator_colson_ne_printed one_ne_zero
    (by simpa using
      hall (1 / 2) 1 1 1 ⟨by norm_num, by norm_num⟩ one_pos one_pos ⟨by norm_num, by norm_num⟩)
end ColsonNumerator

/-! ### 4. Browning `M_B(β)` integral expansion and Item 9 disproof -/
section BrowningNumerator
/-- Factored integral representation of the Browning Beta numerator `M_B(β)`. -/
theorem twoSpeciesBetaNumerator_browning_eq (u₂ : ℝ → ℝ) (β : ℝ) :
    twoSpeciesBetaNumerator ecmDiffusivity ecmBrowningReaction u₂ β =
      ∫ u₁ in Ioo (0 : ℝ) 1, (1 - u₂ u₁) * (1 - u₁ - u₂ u₁) * u₁ ^ (1 - β) * (1 - u₁) ^ β := by
  rw [twoSpeciesBetaNumerator_eq_integral_rpow]
  refine setIntegral_congr_fun measurableSet_Ioo fun u₁ hu₁ ↦ ?_
  rw [ecmDiffusivity_apply, ecmBrowningReaction_apply,
    show (1 - u₂ u₁) * (u₁ * (1 - u₁ - u₂ u₁)) * u₁ ^ (-β) * (1 - u₁) ^ β =
      (1 - u₂ u₁) * (1 - u₁ - u₂ u₁) * (u₁ ^ (-β) * u₁) * (1 - u₁) ^ β by ring,
    ← Real.rpow_add_one hu₁.1.ne', show -β + 1 = 1 - β by ring]
/-- Sharp repaired single-fraction integral formula for the Browning leading-order Beta numerator
on `ν ∈ [0, 1)` with `γ = ν / (1 - ν)`. -/
theorem twoSpeciesBetaNumerator_browning_ecmLeadingOrderProfile_eq
    {ν : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (η β : ℝ) :
    twoSpeciesBetaNumerator ecmDiffusivity ecmBrowningReaction (ecmLeadingOrderProfile ν η) β =
      ∫ u₁ in Ioo (0 : ℝ) 1,
        (u₁ ^ (1 - β) * (1 - u₁) ^ β - u₁ ^ (2 - β) * (1 - u₁) ^ β -
            (ν / (1 - ν)) * u₁ ^ (2 - β) * (1 - u₁) ^ (β + η)) /
          (1 + (ν / (1 - ν)) * (1 - u₁) ^ η) ^ 2 := by
  rw [twoSpeciesBetaNumerator_browning_eq]
  refine setIntegral_congr_fun measurableSet_Ioo fun u₁ hu₁ ↦ ?_
  have hu1_pos : 0 < 1 - u₁ := sub_pos.mpr hu₁.2
  have hden_pos : 0 < 1 + (ν / (1 - ν)) * (1 - u₁) ^ η := by
    linarith [mul_nonneg (div_nonneg hν.1 (sub_pos.mpr hν.2).le) (Real.rpow_nonneg hu1_pos.le η)]
  rw [one_sub_ecmLeadingOrderProfile_eq_div_one_add hν η hu₁.2.le,
    ecmLeadingOrderProfile_eq_div_one_add hν.2.ne η u₁]
  set γ := ν / (1 - ν); set w := (1 - u₁) ^ η
  rw [show 1 - u₁ - γ * w / (1 + γ * w) = (1 - u₁ - γ * u₁ * w) / (1 + γ * w) by
      field_simp [hden_pos.ne']; ring,
    show 1 / (1 + γ * w) * ((1 - u₁ - γ * u₁ * w) / (1 + γ * w)) * u₁ ^ (1 - β) * (1 - u₁) ^ β =
      (u₁ ^ (1 - β) * (1 - u₁) ^ β - (u₁ ^ (1 - β) * u₁) * (1 - u₁) ^ β -
        γ * (u₁ ^ (1 - β) * u₁) * (w * (1 - u₁) ^ β)) / (1 + γ * w) ^ 2 by
      field_simp [hden_pos.ne'],
    ← Real.rpow_add_one hu₁.1.ne', ← Real.rpow_add hu1_pos,
    show 1 - β + 1 = 2 - β by ring, add_comm η β]
/-- Printed Browning single-fraction expression with third numerator term
`-(ν / (1 - ν)) * (1 - u₁) ^ (1 - β) * (1 - u₁) ^ (β + η)`. -/
noncomputable def ecmBrowningPrintedNumerator (ν η β : ℝ) : ℝ :=
  ∫ u₁ in Ioo (0 : ℝ) 1, (u₁ ^ (1 - β) * (1 - u₁) ^ β - u₁ ^ (2 - β) * (1 - u₁) ^ β -
      (ν / (1 - ν)) * (1 - u₁) ^ (1 - β) * (1 - u₁) ^ (β + η)) /
    (1 + (ν / (1 - ν)) * (1 - u₁) ^ η) ^ 2
/-- Definitional unfolding of `ecmBrowningPrintedNumerator`. -/
theorem ecmBrowningPrintedNumerator_def (ν η β : ℝ) :
    ecmBrowningPrintedNumerator ν η β = ∫ u₁ in Ioo (0 : ℝ) 1,
      (u₁ ^ (1 - β) * (1 - u₁) ^ β - u₁ ^ (2 - β) * (1 - u₁) ^ β -
          (ν / (1 - ν)) * (1 - u₁) ^ (1 - β) * (1 - u₁) ^ (β + η)) /
        (1 + (ν / (1 - ν)) * (1 - u₁) ^ η) ^ 2 := by rfl
@[simp, grind =] theorem ecmBrowningPrintedNumerator_apply (ν η β : ℝ) :
    ecmBrowningPrintedNumerator ν η β = ∫ u₁ in Ioo (0 : ℝ) 1,
      (u₁ ^ (1 - β) * (1 - u₁) ^ β - u₁ ^ (2 - β) * (1 - u₁) ^ β -
          (ν / (1 - ν)) * (1 - u₁) ^ (1 - β) * (1 - u₁) ^ (β + η)) /
        (1 + (ν / (1 - ν)) * (1 - u₁) ^ η) ^ 2 := by rfl
/-- At `β = 1`, for every `ν ∈ (0, 1)` and `η ≥ 0`, `ecmBrowningPrintedNumerator ν η 1` is
strictly smaller than the true Browning numerator `twoSpeciesBetaNumerator`. -/
theorem ecmBrowningPrintedNumerator_lt_twoSpeciesBetaNumerator_one
    {ν η : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (hη : 0 ≤ η) :
    ecmBrowningPrintedNumerator ν η 1 <
      twoSpeciesBetaNumerator ecmDiffusivity ecmBrowningReaction
        (ecmLeadingOrderProfile ν η) 1 := by
  set γ := ν / (1 - ν); have hγ : 0 < γ := div_pos hν.1 (sub_pos.mpr hν.2)
  let g : (ℝ → ℝ) → ℝ → ℝ := fun w u₁ ↦
    ((1 - u₁) - u₁ * (1 - u₁) - γ * w u₁ * (1 - u₁) ^ ((1 : ℝ) + η)) / (1 + γ * (1 - u₁) ^ η) ^ 2
  have htrue : twoSpeciesBetaNumerator ecmDiffusivity ecmBrowningReaction
      (ecmLeadingOrderProfile ν η) 1 = ∫ u₁ in (0 : ℝ)..1, g id u₁ := by
    rw [twoSpeciesBetaNumerator_browning_ecmLeadingOrderProfile_eq ⟨hν.1.le, hν.2⟩ η 1,
      setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ show _ = g id u₁ by
        dsimp [g, γ]
        simp only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_zero, Real.rpow_one,
          one_mul],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hprint : ecmBrowningPrintedNumerator ν η 1 = ∫ u₁ in (0 : ℝ)..1, g (fun _ ↦ 1) u₁ := by
    rw [ecmBrowningPrintedNumerator_apply, setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦
      show _ = g (fun _ ↦ 1) u₁ by
        dsimp [g, γ]
        simp only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_zero, Real.rpow_one,
          one_mul],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h1u_c : Continuous fun u₁ : ℝ ↦ (1 - u₁) ^ η :=
    (Real.continuous_rpow_const hη).comp (continuous_const.sub continuous_id)
  have h1u_c1 : Continuous fun u₁ : ℝ ↦ (1 - u₁) ^ ((1 : ℝ) + η) :=
    (Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub continuous_id)
  have hiv : ∀ w : ℝ → ℝ, Continuous w → IntervalIntegrable (g w) volume 0 1 := fun w hw ↦
    ((by fun_prop : Continuous fun u₁ ↦
        (1 - u₁) - u₁ * (1 - u₁) - γ * w u₁ * (1 - u₁) ^ ((1 : ℝ) + η)).continuousOn.div
      (by fun_prop : Continuous fun u₁ ↦ (1 + γ * (1 - u₁) ^ η) ^ 2).continuousOn
      fun u₁ (hu₁ : u₁ ∈ Icc 0 1) ↦
        (by nlinarith [mul_nonneg hγ.le (Real.rpow_nonneg (sub_nonneg.mpr hu₁.2) η)] :
          (0 : ℝ) < (1 + γ * (1 - u₁) ^ η) ^ 2).ne').intervalIntegrable_of_Icc zero_le_one
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hiv id continuous_id).sub (hiv _ continuous_const))
    (fun u₁ hu₁ ↦ by
      have hu1 : 0 < 1 - u₁ := sub_pos.mpr hu₁.2
      have hr : (1 - u₁) * (1 - u₁) ^ ((1 : ℝ) + η) = (1 - u₁) ^ ((2 : ℝ) + η) := by
        rw [mul_comm, ← Real.rpow_add_one hu1.ne', show 1 + η + 1 = 2 + η by ring]
      rw [show g id u₁ - g (fun _ ↦ 1) u₁ =
          γ * (1 - u₁) ^ ((2 : ℝ) + η) / (1 + γ * (1 - u₁) ^ η) ^ 2 by
        dsimp [g]; rw [← sub_div]; congr 1; linear_combination γ * hr]
      exact div_pos (mul_pos hγ (Real.rpow_pos_of_pos hu1 _))
        (sq_pos_of_pos (by linarith [mul_nonneg hγ.le (Real.rpow_nonneg hu1.le η)]))) zero_lt_one
  rw [intervalIntegral.integral_sub (hiv id continuous_id) (hiv _ continuous_const)] at hpos
  linarith
/-- At `ν = 1 / 2`, `η = 0`, and `β = 1`, the true Browning numerator equals `1 / 24 > 0`. -/
theorem twoSpeciesBetaNumerator_browning_half_zero_one :
    twoSpeciesBetaNumerator ecmDiffusivity ecmBrowningReaction
        (ecmLeadingOrderProfile (1 / 2) 0) 1 = 1 / 24 := by
  rw [twoSpeciesBetaNumerator_browning_ecmLeadingOrderProfile_eq ⟨by norm_num, by norm_num⟩ 0 1,
    setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ show (_ : ℝ) =
      (1 / 4 : ℝ) + (-3 / 4) * u₁ + (1 / 2) * u₁ ^ 2 by
      simp only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num, add_zero, Real.rpow_zero,
        Real.rpow_one]; norm_num; ring, integral_quad_Ioo]; norm_num
/-- At `ν = 1 / 2`, `η = 0`, and `β = 1`, `ecmBrowningPrintedNumerator` equals `-1 / 24 < 0`. -/
theorem ecmBrowningPrintedNumerator_half_zero_one :
    ecmBrowningPrintedNumerator (1 / 2) 0 1 = -1 / 24 := by
  rw [ecmBrowningPrintedNumerator_apply,
    setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ show (_ : ℝ) =
      (0 : ℝ) + (-1 / 4) * u₁ + (1 / 4) * u₁ ^ 2 by
      simp only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num, add_zero, Real.rpow_zero,
        Real.rpow_one]; norm_num; ring, integral_quad_Ioo]; norm_num
/-- Strict disequality between the true Browning Beta numerator and `ecmBrowningPrintedNumerator`
at `β = 1` for every `ν ∈ (0, 1)` and `η ≥ 0`. -/
theorem twoSpeciesBetaNumerator_browning_ne_printed
    {ν η : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (hη : 0 ≤ η) :
    twoSpeciesBetaNumerator ecmDiffusivity ecmBrowningReaction (ecmLeadingOrderProfile ν η) 1 ≠
      ecmBrowningPrintedNumerator ν η 1 :=
  (ecmBrowningPrintedNumerator_lt_twoSpeciesBetaNumerator_one hν hη).ne'
/-- Universal refutation of `twoSpeciesBetaNumerator = ecmBrowningPrintedNumerator`. -/
theorem not_forall_twoSpeciesBetaNumerator_browning_eq_printed :
    ¬ ∀ (ν η β : ℝ), ν ∈ Ioo (0 : ℝ) 1 → 0 < η → β ∈ Ioo (0 : ℝ) 2 →
      twoSpeciesBetaNumerator ecmDiffusivity ecmBrowningReaction (ecmLeadingOrderProfile ν η) β =
        ecmBrowningPrintedNumerator ν η β := fun hall ↦
  twoSpeciesBetaNumerator_browning_ne_printed ⟨by norm_num, by norm_num⟩ zero_le_one
    (hall (1 / 2) 1 1 ⟨by norm_num, by norm_num⟩ one_pos ⟨by norm_num, by norm_num⟩)
end BrowningNumerator

/-! ### 5. Linear marginal recovery, large-`κ` speed selection, and wave benchmark -/
section NonlinearSpeedSelection
private lemma one_sub_nat_mul_le_pow {u : ℝ} (hu1 : u ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * u ≤ (1 - u) ^ n
  | 0 => by simp
  | n + 1 => by
      push_cast; rw [pow_succ]
      exact (show 1 - ((n : ℝ) + 1) * u ≤ (1 - (n : ℝ) * u) * (1 - u) by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg u)]).trans
        (mul_le_mul_of_nonneg_right (one_sub_nat_mul_le_pow hu1 n) (by linarith))
private lemma norm_mul_rpow_le {y K β u₁ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hy : |y| ≤ K * u₁) :
    ‖y * u₁ ^ (-β) * (1 - u₁) ^ β‖ ≤ K * (u₁ ^ ((2 - β) - 1) * (1 - u₁) ^ ((1 + β) - 1)) := by
  have hw : 0 ≤ u₁ ^ (-β) * (1 - u₁) ^ β :=
    mul_nonneg (Real.rpow_nonneg hu₁.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu₁.2).le _)
  rw [Real.norm_eq_abs, mul_assoc y, abs_mul, abs_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_right hy hw).trans_eq (by
    rw [mul_assoc K, ← mul_assoc u₁, mul_comm u₁ (u₁ ^ (-β)), ← Real.rpow_add_one hu₁.1.ne',
      show -β + 1 = (2 - β) - 1 by ring, show (1 + β) - 1 = β by ring])
private lemma integrableOn_rpow_of_abs_le_mul
    (g : ℝ → ℝ) {K β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2) (hg : Measurable g)
    (hbdd : ∀ u₁ ∈ Ioo (0 : ℝ) 1, |g u₁| ≤ K * u₁) :
    IntegrableOn (fun u₁ ↦ g u₁ * u₁ ^ (-β) * (1 - u₁) ^ β) (Ioo (0 : ℝ) 1) :=
  (((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 2 - β) (b := 1 + β)).mpr
    ⟨by linarith [hβ.2], by linarith [hβ.1]⟩).const_mul K).mono'
    ((hg.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioo) fun u₁ hu₁ ↦
      norm_mul_rpow_le hu₁ (hbdd u₁ hu₁))
private lemma tendsto_twoSpeciesBetaFunctional_ecm_two
    {ν κ c f'₀ : ℝ} {f : ℝ → ℝ → ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (hf_cont : Continuous (Function.uncurry f)) (hf0 : f 0 ν = 0)
    (hf' : HasDerivAt (fun u₁ ↦ f u₁ ν) f'₀ 0)
    (hf_bdd : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) ν, |(1 - y) * f u₁ y| ≤ 1 * u₁)
    (hf_lip : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) ν,
      |(1 - y) * f u₁ y - (1 - ν) * f u₁ ν| ≤ 2 * (ν - y) * u₁) :
    Tendsto (fun β ↦ twoSpeciesBetaFunctional ecmDiffusivity f
        (ecmLeadingOrderProfile ν (κ * β / c ^ 2)) β) (𝓝[<] 2) (𝓝 (2 * (1 - ν) * f'₀)) := by
  let N : ℕ := ⌈2 * κ / c ^ 2⌉₊
  let f_pm : ℝ → ℝ → ℝ := fun s u₁ ↦ (1 - ν) * f u₁ ν + s * (2 * (N : ℝ) * u₁ ^ 2)
  have hpm_m : ∀ s : ℝ, Measurable fun u₁ ↦ (1 : ℝ) * f_pm s u₁ := fun s ↦ measurable_const.mul
    ((measurable_const.mul (hf_cont.measurable.comp (measurable_id.prodMk measurable_const))).add
      (by fun_prop))
  have hpm_bdd : ∀ s : ℝ, |s| ≤ 1 → ∀ u₁ ∈ Ioo (0 : ℝ) 1,
      |(1 : ℝ) * f_pm s u₁| ≤ (1 + 2 * (N : ℝ)) * u₁ := fun s hs u₁ hu₁ ↦ by
    rw [one_mul]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul s, abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ) * u₁ ^ 2)]
    linarith [hf_bdd u₁ hu₁ ν ⟨hν.1, le_rfl⟩, mul_le_mul hs (mul_le_mul_of_nonneg_left
      (by nlinarith [hu₁.1, hu₁.2] : u₁ ^ 2 ≤ u₁) (by positivity : 0 ≤ 2 * (N : ℝ)))
      (by positivity) zero_le_one]
  have hpm_lim : ∀ s : ℝ, |s| ≤ 1 → Tendsto (betaVariationalFunctional (fun _ ↦ 1) (f_pm s))
      (𝓝[<] 2) (𝓝 (2 * (1 - ν) * f'₀)) := fun s hs ↦ by
    have hd : HasDerivAt (f_pm s) ((1 - ν) * f'₀) 0 :=
      (((hf'.const_mul (1 - ν)).add
        ((((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (2 * (N : ℝ))).const_mul s))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    simpa [mul_assoc] using tendsto_betaVariationalFunctional_of_hasDerivAt (M := 1 + 2 * (N : ℝ))
      continuousAt_const (by simp [f_pm, hf0]) hd (hpm_m s).aestronglyMeasurable
      fun u₁ hu₁ ↦ (hpm_bdd s hs u₁ hu₁).trans (mul_le_of_le_one_right (by positivity) hu₁.2.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hpm_lim (-1) (by norm_num))
    (hpm_lim 1 (by norm_num)) ?_ ?_
  all_goals
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_two : (0 : ℝ) < 2)] with β hβ
    set η := κ * β / c ^ 2; have hη_nn := div_nonneg (mul_nonneg hκ hβ.1.le) (sq_nonneg c)
    have hη_le : η ≤ (N : ℝ) := (div_le_div_of_nonneg_right (by nlinarith [hβ.2, hκ])
      (sq_nonneg c)).trans (Nat.le_ceil _)
    have hu2_m : Measurable (ecmLeadingOrderProfile ν η) := by
      unfold ecmLeadingOrderProfile; fun_prop
    have hint_β := integrableOn_rpow_of_abs_le_mul
      (fun u₁ ↦ ecmDiffusivity u₁ (ecmLeadingOrderProfile ν η u₁) *
        f u₁ (ecmLeadingOrderProfile ν η u₁)) hβ
      ((measurable_const.sub hu2_m).mul (hf_cont.measurable.comp (measurable_id.prodMk hu2_m)))
      fun u₁ hu₁ ↦ hf_bdd u₁ hu₁ _ ⟨ecmLeadingOrderProfile_nonneg ⟨hν.1, hν.2.le⟩ _ hu₁.2.le,
        ecmLeadingOrderProfile_le ⟨hν.1, hν.2.le⟩ hη_nn ⟨hu₁.1.le, hu₁.2⟩⟩
    rw [twoSpeciesBetaFunctional_eq_betaVariationalFunctional, betaVariationalFunctional_apply,
      betaVariationalFunctional_apply]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hβ.1.le)
      (ProbabilityTheory.beta_pos (by linarith [hβ.2]) (by linarith [hβ.1])).le
    first
    | (refine setIntegral_mono_on (integrableOn_rpow_of_abs_le_mul _ hβ (hpm_m (-1))
          (hpm_bdd (-1) (by norm_num))) hint_β measurableSet_Ioo fun u₁ hu₁ ↦ ?_)
    | (refine setIntegral_mono_on hint_β (integrableOn_rpow_of_abs_le_mul _ hβ (hpm_m 1)
          (hpm_bdd 1 (by norm_num))) measurableSet_Ioo fun u₁ hu₁ ↦ ?_)
    have hw_le : 1 - (N : ℝ) * u₁ ≤ (1 - u₁) ^ η :=
      ((one_sub_nat_mul_le_pow hu₁.2.le N).trans_eq (Real.rpow_natCast _ N).symm).trans
        (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hu₁.2) (by linarith [hu₁.1]) hη_le)
    have hw0 := Real.rpow_nonneg (sub_pos.mpr hu₁.2).le η
    have hw1 := Real.rpow_le_one (sub_pos.mpr hu₁.2).le (by linarith [hu₁.1]) hη_nn
    have hprof_ge : ν * (1 - u₁) ^ η ≤ ecmLeadingOrderProfile ν η u₁ :=
      (le_div_iff₀ (ecmLeadingOrderProfile_denom_pos ⟨hν.1, hν.2.le⟩ η hu₁.2)).mpr (by
        linarith [mul_nonneg (mul_nonneg hν.1 hw0) (mul_nonneg hν.1 (sub_nonneg.mpr hw1)),
          show ν * (1 - u₁) ^ η - ν * (1 - u₁) ^ η * (1 - ν + ν * (1 - u₁) ^ η) =
            (ν * (1 - u₁) ^ η) * (ν * (1 - (1 - u₁) ^ η)) by ring])
    have hlip := abs_le.mp (hf_lip u₁ hu₁ _
      ⟨ecmLeadingOrderProfile_nonneg ⟨hν.1, hν.2.le⟩ η hu₁.2.le,
        ecmLeadingOrderProfile_le ⟨hν.1, hν.2.le⟩ hη_nn ⟨hu₁.1.le, hu₁.2⟩⟩)
    rw [mul_assoc _ (u₁ ^ (-β)), mul_assoc _ (u₁ ^ (-β))]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (Real.rpow_nonneg hu₁.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu₁.2).le _))
    have hgap_le : 2 * (ν - ecmLeadingOrderProfile ν η u₁) * u₁ ≤ 2 * (N : ℝ) * u₁ ^ 2 := by
      have hsub1 : ν - ecmLeadingOrderProfile ν η u₁ ≤ (N : ℝ) * u₁ :=
        (sub_le_sub_left hprof_ge ν).trans
          ((show ν - ν * (1 - u₁) ^ η = ν * (1 - (1 - u₁) ^ η) by ring).trans_le
            ((mul_le_of_le_one_left (sub_nonneg.mpr hw1) hν.2.le).trans (by linarith [hw_le])))
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub1 zero_le_two)
        hu₁.1.le).trans_eq (by ring)
    dsimp [f_pm, ecmDiffusivity]; linarith [hlip.1, hlip.2, hgap_le]
private lemma abs_ecmColson_prod_le
    {u₁ y : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |(1 - y) * ecmColsonReaction u₁ y| ≤ 1 * u₁ := by
  rw [ecmColsonReaction_apply, abs_of_nonneg
    (mul_nonneg (sub_nonneg.mpr hy.2) (mul_nonneg hu₁.1.le (sub_pos.mpr hu₁.2).le))]
  nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr hy.2) (by linarith [hu₁.1] : 1 - u₁ ≤ 1),
    hy.1, hu₁.1]
private lemma abs_ecmBrowning_prod_le
    {u₁ y : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |(1 - y) * ecmBrowningReaction u₁ y| ≤ 1 * u₁ := by
  rw [ecmBrowningReaction_apply, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hy.2),
    abs_of_pos hu₁.1]
  nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr hy.2) (abs_le.mpr
    ⟨by linarith [hu₁.2, hy.2], by linarith [hu₁.1, hy.1]⟩ : |1 - u₁ - y| ≤ 1), hy.1, hu₁.1]
/-- Leading-edge recovery of linear marginal stability for the Colson ECM model: as `β → 2⁻`,
`twoSpeciesBetaFunctional` converges to `2 * (1 - ν)` (`ν ∈ [0, 1)`, `0 ≤ κ`). -/
theorem tendsto_twoSpeciesBetaFunctional_colson_two
    {ν κ : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (hκ : 0 ≤ κ) (c : ℝ) :
    Tendsto (fun β ↦ twoSpeciesBetaFunctional ecmDiffusivity ecmColsonReaction
        (ecmLeadingOrderProfile ν (κ * β / c ^ 2)) β) (𝓝[<] 2) (𝓝 (2 * (1 - ν))) := by
  simpa using tendsto_twoSpeciesBetaFunctional_ecm_two (c := c) (f := ecmColsonReaction) hν hκ
    (by change Continuous fun p : ℝ × ℝ ↦ p.1 * (1 - p.1); fun_prop)
    (ecmColsonReaction_zero_left ν) (hasDerivAt_ecmColsonReaction_zero ν)
    (fun _ hu₁ _ hy ↦ abs_ecmColson_prod_le hu₁ ⟨hy.1, hy.2.trans hν.2.le⟩) fun u₁ hu₁ y hy ↦ by
      rw [ecmColsonReaction_apply, ecmColsonReaction_apply,
        show (1 - y) * (u₁ * (1 - u₁)) - (1 - ν) * (u₁ * (1 - u₁)) =
          (ν - y) * (1 - u₁) * u₁ by ring,
        abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) (sub_pos.mpr hu₁.2).le)
          hu₁.1.le)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hy.2, hu₁.1]) hu₁.1.le
/-- Leading-edge recovery of linear marginal stability for the Browning ECM model: as `β → 2⁻`,
`twoSpeciesBetaFunctional` converges to `2 * (1 - ν) ^ 2` (`ν ∈ [0, 1)`, `0 ≤ κ`). -/
theorem tendsto_twoSpeciesBetaFunctional_browning_two
    {ν κ : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (hκ : 0 ≤ κ) (c : ℝ) :
    Tendsto (fun β ↦ twoSpeciesBetaFunctional ecmDiffusivity ecmBrowningReaction
        (ecmLeadingOrderProfile ν (κ * β / c ^ 2)) β) (𝓝[<] 2) (𝓝 (2 * (1 - ν) ^ 2)) := by
  convert tendsto_twoSpeciesBetaFunctional_ecm_two (c := c) (f := ecmBrowningReaction) hν hκ
    (by change Continuous fun p : ℝ × ℝ ↦ p.1 * (1 - p.1 - p.2); fun_prop)
    (ecmBrowningReaction_zero_left ν) (hasDerivAt_ecmBrowningReaction_zero ν)
    (fun _ hu₁ _ hy ↦ abs_ecmBrowning_prod_le hu₁ ⟨hy.1, hy.2.trans hν.2.le⟩)
    (fun u₁ hu₁ y hy ↦ by
      rw [ecmBrowningReaction_apply, ecmBrowningReaction_apply,
        show (1 - y) * (u₁ * (1 - u₁ - y)) - (1 - ν) * (u₁ * (1 - u₁ - ν)) =
          (ν - y) * u₁ * (2 - u₁ - ν - y) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) hu₁.1.le)]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hu₁.2, hν.2, hy.2],
        by linarith [hu₁.1, hν.1, hy.1]⟩ : |2 - u₁ - ν - y| ≤ 2)
        (mul_nonneg (sub_nonneg.mpr hy.2) hu₁.1.le)).trans_eq (by ring)) using 2
  ring
private lemma tendsto_twoSpeciesBetaFunctional_ecm_atTop
    {ν c β : ℝ} {f : ℝ → ℝ → ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (hc : c ≠ 0) (hβ : β ∈ Ioo (0 : ℝ) 2)
    (hf_cont : Continuous (Function.uncurry f)) (hf0 : ∀ u₁ : ℝ, f u₁ 0 = u₁ * (1 - u₁))
    (hf_bdd : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |(1 - y) * f u₁ y| ≤ 1 * u₁) :
    Tendsto (fun κ ↦ twoSpeciesBetaFunctional ecmDiffusivity f
        (ecmLeadingOrderProfile ν (κ * β / c ^ 2)) β) atTop (𝓝 β) := by
  have hdct : Tendsto (fun κ : ℝ ↦ ∫ u₁ in Ioo (0 : ℝ) 1,
      ecmDiffusivity u₁ (ecmLeadingOrderProfile ν (κ * β / c ^ 2) u₁) *
        f u₁ (ecmLeadingOrderProfile ν (κ * β / c ^ 2) u₁) * u₁ ^ (-β) * (1 - u₁) ^ β)
      atTop (𝓝 (∫ u₁ in Ioo (0 : ℝ) 1, u₁ ^ ((2 - β) - 1) * (1 - u₁) ^ ((2 + β) - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u₁ : ℝ ↦ u₁ ^ ((2 - β) - 1) * (1 - u₁) ^ ((1 + β) - 1)) ?_ ?_
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
        ⟨by linarith [hβ.2], by linarith [hβ.1]⟩) ?_
    · refine Eventually.of_forall fun κ ↦ ?_
      have hu2 : Measurable (ecmLeadingOrderProfile ν (κ * β / c ^ 2)) := by
        unfold ecmLeadingOrderProfile; fun_prop
      exact ((((measurable_const.sub hu2).mul
        (hf_cont.measurable.comp (measurable_id.prodMk hu2))).mul (by fun_prop)).mul
        (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.mono (Ici_mem_atTop (0 : ℝ)) fun κ (hκ : 0 ≤ κ) ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
      simpa only [one_mul] using norm_mul_rpow_le (K := 1) hu₁ (by
        rw [ecmDiffusivity_apply]; exact hf_bdd u₁ hu₁ _
          ⟨ecmLeadingOrderProfile_nonneg ⟨hν.1, hν.2.le⟩ _ hu₁.2.le,
            (ecmLeadingOrderProfile_le ⟨hν.1, hν.2.le⟩
              (div_nonneg (mul_nonneg hκ hβ.1.le) (sq_nonneg c))
              ⟨hu₁.1.le, hu₁.2⟩).trans hν.2.le⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
      have hw : Tendsto (fun κ : ℝ ↦ (1 - u₁) ^ (κ * β / c ^ 2)) atTop (𝓝 0) :=
        ((tendsto_rpow_atTop_of_base_lt_one (1 - u₁) (by linarith [hu₁.2]) (by linarith [hu₁.1]))
          |>.comp (Filter.Tendsto.atTop_mul_const (div_pos hβ.1 (sq_pos_of_ne_zero hc))
            tendsto_id)).congr fun κ ↦ by dsimp; rw [mul_div_assoc]
      have hr : Tendsto (fun κ ↦ ecmLeadingOrderProfile ν (κ * β / c ^ 2) u₁) atTop (𝓝 0) := by
        have hdiv := (hw.const_mul ν).div ((hw.const_mul ν).const_add (1 - ν))
          (by simpa using (sub_pos.mpr hν.2).ne')
        rw [mul_zero, zero_div] at hdiv; exact hdiv.congr fun _ ↦ rfl
      have hf_lim : Tendsto (fun κ : ℝ ↦ f u₁ (ecmLeadingOrderProfile ν (κ * β / c ^ 2) u₁))
          atTop (𝓝 (f u₁ 0)) := ((hf_cont.tendsto (u₁, 0)).comp
            ((tendsto_const_nhds (x := u₁)).prodMk_nhds hr)).congr fun _ ↦ rfl
      have hprod := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hr).mul hf_lim).mul_const
        (u₁ ^ (-β))).mul_const ((1 - u₁) ^ β)
      rw [hf0 u₁, sub_zero, one_mul, show u₁ * (1 - u₁) * u₁ ^ (-β) * (1 - u₁) ^ β =
          (u₁ ^ (-β) * u₁) * ((1 - u₁) ^ β * (1 - u₁)) by ring, ← Real.rpow_add_one hu₁.1.ne',
        ← Real.rpow_add_one (sub_pos.mpr hu₁.2).ne', show -β + 1 = (2 - β) - 1 by ring,
        show β + 1 = (2 + β) - 1 by ring] at hprod
      exact hprod.congr fun _ ↦ rfl
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [hβ.2]) (by linarith [hβ.1])] at hdct
  have hfunc := ((hdct.congr fun κ ↦ (twoSpeciesBetaNumerator_eq_integral_rpow _ _ _ _).symm)
    |>.const_mul β).div_const (ProbabilityTheory.beta (2 - β) (2 + β))
  rw [mul_div_cancel_right₀ β
    (ProbabilityTheory.beta_pos (by linarith [hβ.2]) (by linarith [hβ.1])).ne'] at hfunc
  exact hfunc.congr fun κ ↦ (twoSpeciesBetaFunctional_apply _ _ _ _).symm
/-- Nonlinear wave speed selection for the Colson ECM model: for every `ν ∈ (0, 1)` and `c ≠ 0`,
for sufficiently large `κ`, `∃ β ∈ (0, 2)` with `twoSpeciesBetaFunctional > 2 * (1 - ν)`. -/
theorem eventually_exists_gt_linear_colson {ν c : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0) :
    ∀ᶠ κ in atTop, ∃ β ∈ Ioo (0 : ℝ) 2, 2 * (1 - ν) <
      twoSpeciesBetaFunctional ecmDiffusivity ecmColsonReaction
        (ecmLeadingOrderProfile ν (κ * β / c ^ 2)) β := by
  have hβ_mem : 2 - ν ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hν.2], by linarith [hν.1]⟩
  filter_upwards [(tendsto_twoSpeciesBetaFunctional_ecm_atTop (c := c) (f := ecmColsonReaction)
    ⟨hν.1.le, hν.2⟩ hc hβ_mem (by change Continuous fun p : ℝ × ℝ ↦ p.1 * (1 - p.1); fun_prop)
    (fun _ ↦ rfl) fun _ hu₁ _ hy ↦ abs_ecmColson_prod_le hu₁ hy).eventually
    (lt_mem_nhds (by linarith [hν.1] : 2 * (1 - ν) < 2 - ν))] with κ hκ
  exact ⟨2 - ν, hβ_mem, hκ⟩
/-- Nonlinear wave speed selection for the Browning ECM model: for every `ν ∈ (0, 1)` and `c ≠ 0`,
for sufficiently large `κ`, `∃ β ∈ (0, 2)` with `twoSpeciesBetaFunctional > 2 * (1 - ν) ^ 2`. -/
theorem eventually_exists_gt_linear_browning {ν c : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0) :
    ∀ᶠ κ in atTop, ∃ β ∈ Ioo (0 : ℝ) 2, 2 * (1 - ν) ^ 2 <
      twoSpeciesBetaFunctional ecmDiffusivity ecmBrowningReaction
        (ecmLeadingOrderProfile ν (κ * β / c ^ 2)) β := by
  have hβ_mem : 2 - ν ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hν.2], by linarith [hν.1]⟩
  filter_upwards [(tendsto_twoSpeciesBetaFunctional_ecm_atTop (c := c) (f := ecmBrowningReaction)
    ⟨hν.1.le, hν.2⟩ hc hβ_mem
    (by change Continuous fun p : ℝ × ℝ ↦ p.1 * (1 - p.1 - p.2); fun_prop) (fun _ ↦ by simp)
    fun _ hu₁ _ hy ↦ abs_ecmBrowning_prod_le hu₁ hy).eventually
    (lt_mem_nhds (by nlinarith [hν.1, hν.2] : 2 * (1 - ν) ^ 2 < 2 - ν))] with κ hκ
  exact ⟨2 - ν, hβ_mem, hκ⟩
/-- Joint non-vacuity benchmark for the cell–ECM invasion PDE, travelling-wave ODE, spatial
boundary conditions, phase-plane ODE on `(0, 1)`, and variational wave-speed bound. -/
theorem ecmInvasionWave_benchmark :
    let c : ℝ := 2; let κ : ℝ := 2; let ν : ℝ := 1 / 2
    let f : ℝ → ℝ → ℝ := fun ρ₁ ρ₂ ↦ ρ₁ * (1 - ρ₁) * (c - (1 - ρ₂) * (1 - 2 * ρ₁) - ρ₁ * ρ₂)
    let u₁ : ℝ → ℝ := fun z ↦ (1 + Real.exp z)⁻¹; let v : ℝ → ℝ := fun q ↦ q * (1 - q)
    let u₂_prof : ℝ → ℝ := fun q ↦ ν * (1 - q); let u₂ : ℝ → ℝ := fun z ↦ u₂_prof (u₁ z)
    (∀ ρ₂ : ℝ, f 0 ρ₂ = 0 ∧ f 1 ρ₂ = 0) ∧ IsECMInvasionWaveBoundary ν u₁ u₂ ∧
      IsMultispeciesTravellingWaveODE c ecmDiffusivity f (degradationReaction κ)
        u₁ (fun z ↦ v (u₁ z)) u₂ ∧
      IsMultispeciesRDSolution ecmDiffusivity f (degradationReaction κ)
        (fun x t ↦ u₁ (x - c * t)) (fun x t ↦ u₂ (x - c * t)) ∧
      IsMultispeciesPhasePlaneODE c ecmDiffusivity f (degradationReaction κ) v u₂_prof ∧
      sSup (twoSpeciesBetaFunctional ecmDiffusivity f u₂_prof '' Ico (0 : ℝ) 2) ≤
        1 / 2 * c ^ 2 := by
  intro c κ ν f u₁ v u₂_prof u₂
  have hu₁_deriv : ∀ z : ℝ, HasDerivAt u₁ (-v (u₁ z)) z := fun z ↦ by
    have hden : 1 + Real.exp z ≠ 0 := (by linarith [Real.exp_pos z] : 0 < 1 + Real.exp z).ne'
    exact ((((Real.hasDerivAt_exp z).const_add 1).inv hden).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [u₁, v]; field_simp [hden]; ring)
  have hbot : Tendsto u₁ atBot (𝓝 1) := by
    simpa [u₁] using (Real.tendsto_exp_atBot.const_add (1 : ℝ)).inv₀ (by norm_num)
  have htop : Tendsto u₁ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop)
  have hbc : IsECMInvasionWaveBoundary ν u₁ u₂ := isECMInvasionWaveBoundary_iff.mpr
    ⟨by norm_num, by norm_num, hbot,
      by simpa [u₂, u₂_prof, ν] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hbot).const_mul ν,
      htop,
      by simpa [u₂, u₂_prof, ν] using ((tendsto_const_nhds (x := (1 : ℝ))).sub htop).const_mul ν⟩
  have hpp : IsMultispeciesPhasePlaneODE c ecmDiffusivity f
      (degradationReaction κ) v u₂_prof := by
    rw [isMultispeciesPhasePlaneODE_ecm_iff]; intro q _
    have hd_u2 : HasDerivAt u₂_prof (-ν) q :=
      (((hasDerivAt_id' q).const_sub 1).const_mul ν).congr_deriv (by ring)
    have hd_f : HasDerivAt (fun r ↦ (1 - u₂_prof r) * v r) _ q :=
      (((hd_u2.const_sub 1).mul ((hasDerivAt_id' q).mul ((hasDerivAt_id' q).const_sub 1)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    exact ⟨hd_f.differentiableAt, by rw [hd_f.deriv]; dsimp [c, ν, f, v, u₂_prof]; ring,
      hd_u2.differentiableAt, by rw [hd_u2.deriv]; dsimp [c, κ, ν, v, u₂_prof]; ring⟩
  have hrange : Set.range u₁ = Ioo (0 : ℝ) 1 := by
    ext q; refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨inv_pos.mpr (by linarith [Real.exp_pos z]),
      inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos z])⟩,
      fun ⟨hq0, hq1⟩ ↦ ⟨Real.log ((1 - q) / q), ?_⟩⟩
    dsimp [u₁]; rw [Real.exp_log (div_pos (sub_pos.mpr hq1) hq0)]; field_simp [hq0.ne']; ring
  have htw := (isMultispeciesTravellingWaveODE_comp_iff hu₁_deriv hrange
    fun q hq ↦ mul_pos hq.1 (sub_pos.mpr hq.2)).mpr hpp
  have hcont : Continuous fun q : ℝ ↦ (1 - u₂_prof q) * f q (u₂_prof q) := by
    dsimp [c, ν, f, u₂_prof]; fun_prop
  have hsSup := sSup_twoSpeciesBetaFunctional_le_half_sq_speed_of_flux_bound (M_f := 3) (M_p := 1)
    hpp (hcont.aestronglyMeasurable.congr (Eventually.of_forall fun q ↦ by simp))
    (fun q hq ↦ by
      have hq0 := hq.1; have hq1 := sub_pos.mpr hq.2
      rw [ecmDiffusivity_apply, show (1 - u₂_prof q) * f q (u₂_prof q) =
        (3 / 4 * (1 + q) * (1 + q ^ 2)) * (q * (1 - q)) by dsimp [c, ν, f, u₂_prof]; ring,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by
        linarith [show 3 - 3 / 4 * (1 + q) * (1 + q ^ 2) = 3 / 4 * (1 - q) * (3 + 2 * q + q ^ 2)
          by ring, (by positivity : 0 < 3 / 4 * (1 - q) * (3 + 2 * q + q ^ 2))]) (by positivity))
    (fun q hq ↦ by
      have hq0 := hq.1; have hq1 := sub_pos.mpr hq.2
      rw [ecmDiffusivity_apply, show (1 - u₂_prof q) * v q =
        (1 / 2 * (1 + q)) * (q * (1 - q)) by dsimp [ν, v, u₂_prof]; ring,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact ⟨fun ρ₂ ↦ ⟨by ring, by ring⟩, hbc, htw, htw.isMultispeciesRDSolution, hpp, hsSup⟩
end NonlinearSpeedSelection

end Papers.arxiv_2603_17601
