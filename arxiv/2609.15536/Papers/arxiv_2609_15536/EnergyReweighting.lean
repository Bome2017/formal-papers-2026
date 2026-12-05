module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Shuo Lu, Wei Guo, Xinghui
   Zhong, "Physics-Guided Conditional Flow Matching with Energy Regularization for Robust PDE
   Inverse Problems", arXiv:2609.15536, https://arxiv.org/abs/2609.15536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15536.FlowMatching
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy-Regularized Flow Matching (ERFM)

This module formalizes Stage 2 of Physics-Guided Conditional Flow Matching with Energy
Regularization (ERFM) from `arXiv:2609.15536`, verified under standard Lean axioms.

## Main declarations

* `stageOneObsMisfit`, `stageOnePhysResidual`, `rawErrorScore`, `sampleMad`, `normalizedError`,
  `signedSquash`, and `energyScore`: frozen Stage-1 physics-data residuals, median/MAD
  normalization, odd bounded signed squashing `x ↦ x / (1 + |x|)`, and energy scores.
* `erfmWeight`, `erfmWeight_strictAnti`, `erfmLoss`, `erfmLoss_nonneg`, and `erfmLoss_le_cfmLoss`:
  decreasing sigmoid energy weighting `w(E) = σ(-λ E)` and energy-weighted CFM objective.
* `normalizedErfmWeight`, `reweightedCfmLoss`, `erfmNormConst`, `erfm_reweight_identity`,
  `erfm_hasFDerivAt_identity`, `erfm_fderiv_identity`, `erfm_gradient_identity`,
  `erfm_isMinOn_iff`, and `erfm_isLocalMinOn_iff`: empirical reweighting equivalence, gradient
  scaling, and invariance of global and local minimizers.
* `populationNormConst`, `populationTiltedMeasure`,
  `isProbabilityMeasure_populationTiltedMeasure`, and `population_erfm_reweight_identity`:
  population-level energy-tilted probability measure and risk identity.
* `compositeErfmLoss`, `compositeErfmLoss_nonneg`, and `compositeErfmLoss_le_pgCfmLoss`: composite
  Stage-2 refinement objective combining `ℒ_ERFM` with retained local/global PDE and boundary
  penalties.

## Source correspondence

* Section 4.1 (`sec:erfm-energy`, `eq:raw-error`–`eq:energy-score`): `stageOneObsMisfit`,
  `stageOnePhysResidual`, `rawErrorScore`, `sampleMad`, `normalizedError`, `signedSquash`,
  `energyScore`.
* Section 4.2 (`sec:erfm-weighted-loss`, `eq:weighting-function`–`eq:er-fm-loss`): `erfmWeight`,
  `erfmLoss`.
* Section 4.3 (`sec:erfm-theory`, `thm:erfm-reweight`, `eq:normalized-erfm-weights`–
  `eq:erfm-gradient-identity`): `normalizedErfmWeight`, `reweightedCfmLoss`, `erfmNormConst`,
  `erfm_reweight_identity`, `erfm_hasFDerivAt_identity`, `erfm_fderiv_identity`,
  `erfm_gradient_identity`, `erfm_isMinOn_iff`, `erfm_isLocalMinOn_iff`.
* Section 4.3 population counterpart (`eq:population-tilted-distribution`): `populationNormConst`,
  `populationTiltedMeasure`, `isProbabilityMeasure_populationTiltedMeasure`,
  `population_erfm_reweight_identity`.
* Section 4.4 (`sec:erfm-refinement`, `eq:erfm-loss`, `alg:erfm`): `compositeErfmLoss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_15536

open scoped BigOperators Topology

section PhysicsDataEnergyScore

/-- Observation misfit magnitude `r_i^{obs} = ‖u_i^0 - y_i‖` of the frozen Stage-1 deterministic
global flow prediction `u_i^0 = globalFlowField v₀ a₀ K₂ ξ` against observation `y`. -/
noncomputable def stageOneObsMisfit {Ξ U A : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v₀ : ℝ → U → Ξ → A → U) (a₀ : Ξ → A) (K₂ : ℕ) (ξ : Ξ) (y : U) : ℝ :=
  ‖globalFlowField v₀ a₀ K₂ ξ - y‖

lemma stageOneObsMisfit_def {Ξ U A : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v₀ : ℝ → U → Ξ → A → U) (a₀ : Ξ → A) (K₂ : ℕ) (ξ : Ξ) (y : U) :
    stageOneObsMisfit v₀ a₀ K₂ ξ y = ‖globalFlowField v₀ a₀ K₂ ξ - y‖ := by
  unfold stageOneObsMisfit
  rfl

lemma stageOneObsMisfit_nonneg {Ξ U A : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v₀ : ℝ → U → Ξ → A → U) (a₀ : Ξ → A) (K₂ : ℕ) (ξ : Ξ) (y : U) :
    0 ≤ stageOneObsMisfit v₀ a₀ K₂ ξ y := by
  rw [stageOneObsMisfit_def]
  exact norm_nonneg _

/-- Physics residual magnitude `r_i^{phys} = ‖ℛ_i^0‖` of the frozen Stage-1 deterministic global
flow prediction under the PDE residual operator `ℱ`. -/
noncomputable def stageOnePhysResidual {Ξ U A R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R]
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (v₀ : ℝ → U → Ξ → A → U) (a₀ : Ξ → A) (K₂ : ℕ) (ξ : Ξ) : ℝ :=
  ‖globalPdeResidual ℱ v₀ a₀ K₂ ξ‖

lemma stageOnePhysResidual_def {Ξ U A R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R]
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (v₀ : ℝ → U → Ξ → A → U) (a₀ : Ξ → A) (K₂ : ℕ) (ξ : Ξ) :
    stageOnePhysResidual ℱ v₀ a₀ K₂ ξ = ‖globalPdeResidual ℱ v₀ a₀ K₂ ξ‖ := by
  unfold stageOnePhysResidual
  rfl

lemma stageOnePhysResidual_nonneg {Ξ U A R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R]
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (v₀ : ℝ → U → Ξ → A → U) (a₀ : Ξ → A) (K₂ : ℕ) (ξ : Ξ) :
    0 ≤ stageOnePhysResidual ℱ v₀ a₀ K₂ ξ := by
  rw [stageOnePhysResidual_def]
  exact norm_nonneg _

/-- Combined raw physics-data error score `e_i = ω_obs * r_i^{obs} + ω_phys * r_i^{phys}`. -/
def rawErrorScore (ωObs ωPhys rObs rPhys : ℝ) : ℝ :=
  ωObs * rObs + ωPhys * rPhys

lemma rawErrorScore_def (ωObs ωPhys rObs rPhys : ℝ) :
    rawErrorScore ωObs ωPhys rObs rPhys = ωObs * rObs + ωPhys * rPhys := by
  unfold rawErrorScore
  rfl

/-- Nonnegativity of `rawErrorScore` when weights and error magnitudes are nonnegative. -/
lemma rawErrorScore_nonneg {ωObs ωPhys rObs rPhys : ℝ}
    (hωObs : 0 ≤ ωObs) (hωPhys : 0 ≤ ωPhys) (hrObs : 0 ≤ rObs) (hrPhys : 0 ≤ rPhys) :
    0 ≤ rawErrorScore ωObs ωPhys rObs rPhys := by
  rw [rawErrorScore_def]
  exact add_nonneg (mul_nonneg hωObs hrObs) (mul_nonneg hωPhys hrPhys)

/-- Sample median absolute deviation `MAD := median_{1 ≤ i ≤ N} |e_i - median(e)|` built on
`ProbabilityTheory.centralSampleMedian`. -/
noncomputable def sampleMad {N : ℕ} [NeZero N] (e : Fin N → ℝ) : ℝ :=
  ProbabilityTheory.centralSampleMedian (fun i ↦ |e i - ProbabilityTheory.centralSampleMedian e|)

lemma sampleMad_def {N : ℕ} [NeZero N] (e : Fin N → ℝ) :
    sampleMad e = ProbabilityTheory.centralSampleMedian
      (fun i ↦ |e i - ProbabilityTheory.centralSampleMedian e|) := by
  unfold sampleMad
  rfl

/-- The sample median absolute deviation `sampleMad e` is always nonnegative. -/
theorem sampleMad_nonneg {N : ℕ} [NeZero N] (e : Fin N → ℝ) : 0 ≤ sampleMad e := by
  rw [sampleMad_def]
  exact ProbabilityTheory.centralSampleMedian_nonneg_of_forall_nonneg fun _ ↦ abs_nonneg _

/-- Adding a strictly positive stability constant `δ > 0` to `sampleMad e` gives a strictly
positive denominator `sampleMad e + δ > 0`. -/
theorem sampleMad_add_pos {N : ℕ} [NeZero N] (e : Fin N → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < sampleMad e + δ := by
  linarith [sampleMad_nonneg e]

/-- Median/MAD-normalized dimensionless error score
`ẽ_i = (e_i - (median(e) + κ * MAD(e))) / (MAD(e) + δ)`. -/
noncomputable def normalizedError {N : ℕ} [NeZero N] (e : Fin N → ℝ) (κ δ : ℝ) (i : Fin N) : ℝ :=
  (e i - (ProbabilityTheory.centralSampleMedian e + κ * sampleMad e)) / (sampleMad e + δ)

lemma normalizedError_def {N : ℕ} [NeZero N] (e : Fin N → ℝ) (κ δ : ℝ) (i : Fin N) :
    normalizedError e κ δ i =
      (e i - (ProbabilityTheory.centralSampleMedian e + κ * sampleMad e)) /
        (sampleMad e + δ) := by
  unfold normalizedError
  rfl

/-- Order preservation of `normalizedError` for `0 < δ`. -/
theorem normalizedError_mono_of_le {N : ℕ} [NeZero N] (e : Fin N → ℝ) (κ δ : ℝ) {i j : Fin N}
    (hij : e i ≤ e j) (hδ : 0 < δ) :
    normalizedError e κ δ i ≤ normalizedError e κ δ j := by
  rw [normalizedError_def, normalizedError_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hij _) (sampleMad_add_pos e hδ).le

/-- Odd bounded signed squashing function `ρ(x) = x / (1 + |x|)`. -/
noncomputable def signedSquash (x : ℝ) : ℝ :=
  x / (1 + |x|)

lemma signedSquash_def (x : ℝ) : signedSquash x = x / (1 + |x|) := by
  unfold signedSquash
  rfl

/-- `signedSquash` vanishes at `0`. -/
@[simp]
theorem signedSquash_zero : signedSquash 0 = 0 := by
  rw [signedSquash_def]
  simp

/-- `signedSquash` is an odd function: `ρ(-x) = -ρ(x)`. -/
@[simp]
theorem signedSquash_neg (x : ℝ) : signedSquash (-x) = -signedSquash x := by
  rw [signedSquash_def, signedSquash_def, abs_neg, neg_div]

/-- `signedSquash` takes values strictly inside `(-1, 1)`. -/
theorem abs_signedSquash_lt_one (x : ℝ) : |signedSquash x| < 1 := by
  have hden : 0 < 1 + |x| := by positivity
  rw [signedSquash_def, abs_div, abs_of_pos hden, div_lt_one hden]
  linarith

/-- `signedSquash` is strictly increasing on `ℝ`. -/
theorem signedSquash_strictMono : StrictMono signedSquash := by
  intro a b hab
  have ha_den : 0 < 1 + |a| := by positivity
  have hb_den : 0 < 1 + |b| := by positivity
  rw [signedSquash_def, signedSquash_def, div_lt_div_iff₀ ha_den hb_den]
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  · linarith
  · rw [abs_of_neg ha, abs_of_nonneg hb]
    nlinarith
  · rw [abs_of_neg ha, abs_of_neg hb]
    nlinarith

/-- Final bounded physics-data energy score `E_i = ρ(ẽ_i) = ẽ_i / (1 + |ẽ_i|)`. -/
noncomputable def energyScore {N : ℕ} [NeZero N] (e : Fin N → ℝ) (κ δ : ℝ) (i : Fin N) : ℝ :=
  signedSquash (normalizedError e κ δ i)

lemma energyScore_def {N : ℕ} [NeZero N] (e : Fin N → ℝ) (κ δ : ℝ) (i : Fin N) :
    energyScore e κ δ i = signedSquash (normalizedError e κ δ i) := by
  unfold energyScore
  rfl

/-- Every energy score lies strictly in `(-1, 1)`. -/
theorem abs_energyScore_lt_one {N : ℕ} [NeZero N] (e : Fin N → ℝ) (κ δ : ℝ) (i : Fin N) :
    |energyScore e κ δ i| < 1 := by
  rw [energyScore_def]
  exact abs_signedSquash_lt_one _

/-- Higher raw error score yields a higher (or equal) energy score whenever `0 < δ`. -/
theorem energyScore_mono_of_le {N : ℕ} [NeZero N] (e : Fin N → ℝ) (κ δ : ℝ) {i j : Fin N}
    (hij : e i ≤ e j) (hδ : 0 < δ) :
    energyScore e κ δ i ≤ energyScore e κ δ j := by
  rw [energyScore_def, energyScore_def]
  exact signedSquash_strictMono.monotone (normalizedError_mono_of_le e κ δ hij hδ)

end PhysicsDataEnergyScore

section EnergyWeightedFlowMatching

/-- Sigmoid energy-weighting function `w(E) = σ(-λ E)` with inverse temperature `λ`. -/
noncomputable def erfmWeight (lam E : ℝ) : ℝ :=
  Real.sigmoid (-lam * E)

lemma erfmWeight_def (lam E : ℝ) : erfmWeight lam E = Real.sigmoid (-lam * E) := by
  unfold erfmWeight
  rfl

/-- `erfmWeight` is strictly positive for all `lam, E ∈ ℝ`. -/
theorem erfmWeight_pos (lam E : ℝ) : 0 < erfmWeight lam E := by
  rw [erfmWeight_def]
  exact Real.sigmoid_pos _

/-- `erfmWeight` is strictly less than `1` for all `lam, E ∈ ℝ`. -/
theorem erfmWeight_lt_one (lam E : ℝ) : erfmWeight lam E < 1 := by
  rw [erfmWeight_def]
  exact Real.sigmoid_lt_one _

/-- `erfmWeight` takes values in `(0, 1]`. -/
theorem erfmWeight_mem_Ioc (lam E : ℝ) : erfmWeight lam E ∈ Set.Ioc 0 1 :=
  ⟨erfmWeight_pos lam E, (erfmWeight_lt_one lam E).le⟩

/-- For strictly positive inverse temperature `0 < lam`, `E ↦ erfmWeight lam E` is strictly
antitone (strictly decreasing), assigning smaller weights to higher-energy samples. -/
theorem erfmWeight_strictAnti {lam : ℝ} (hlam : 0 < lam) : StrictAnti (erfmWeight lam) := by
  intro E₁ E₂ hE
  rw [erfmWeight_def, erfmWeight_def]
  exact Real.sigmoid_strictMono (mul_lt_mul_of_neg_left hE (neg_lt_zero.mpr hlam))

/-- Empirical energy-regularized flow-matching (ERFM) objective
`ℒ_ERFM(θ, Φ) = (1 / N) * ∑ i, w_i * ‖v(t_i, s̄(t_i), ξ_i, a(ξ_i)) - (y_i - ε_i)‖²`. -/
noncomputable def erfmLoss {E Ξ A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A) (w : Fin N → ℝ)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, w i * bridgeSampleLoss v a (ξ i) (y i) (ε i) (t i)

lemma erfmLoss_def {E Ξ A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A) (w : Fin N → ℝ)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) :
    erfmLoss v a w ξ y ε t =
      (1 / (N : ℝ)) * ∑ i : Fin N, w i * bridgeSampleLoss v a (ξ i) (y i) (ε i) (t i) := by
  unfold erfmLoss
  rfl

/-- When all sample weights are nonnegative, `erfmLoss` is nonnegative. -/
theorem erfmLoss_nonneg {E Ξ A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) :
    0 ≤ erfmLoss v a w ξ y ε t := by
  rw [erfmLoss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (bridgeSampleLoss_nonneg _ _ _ _ _ _))

/-- Because energy weights satisfy `w_i ≤ 1`, `erfmLoss` is bounded above by the unweighted
empirical CFM objective `empiricalCfmLoss`. -/
theorem erfmLoss_le_cfmLoss {E Ξ A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A) {w : Fin N → ℝ} (hw : ∀ i, w i ≤ 1)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) :
    erfmLoss v a w ξ y ε t ≤ empiricalCfmLoss v a ξ y ε t := by
  rw [erfmLoss_def, empiricalCfmLoss_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have hloss := bridgeSampleLoss_nonneg v a (ξ i) (y i) (ε i) (t i)
  simpa using mul_le_mul_of_nonneg_right (hw i) hloss

end EnergyWeightedFlowMatching

section ReweightingInterpretation

/-- Normalized empirical ERFM weight `w̃_i = w_i / ∑_{j=1}^N w_j`. -/
noncomputable def normalizedErfmWeight {N : ℕ} (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  w i / ∑ j : Fin N, w j

lemma normalizedErfmWeight_def {N : ℕ} (w : Fin N → ℝ) (i : Fin N) :
    normalizedErfmWeight w i = w i / ∑ j : Fin N, w j := by
  unfold normalizedErfmWeight
  rfl

/-- Strict positivity of normalized weights when `N ≥ 1` and all `w_j > 0`. -/
theorem normalizedErfmWeight_pos {N : ℕ} [NeZero N] {w : Fin N → ℝ} (hw : ∀ j, 0 < w j)
    (i : Fin N) : 0 < normalizedErfmWeight w i := by
  rw [normalizedErfmWeight_def]
  exact div_pos (hw i) (Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty)

/-- Normalized ERFM weights sum to `1` whenever the total weight is nonzero. -/
theorem sum_normalizedErfmWeight_eq_one {N : ℕ} {w : Fin N → ℝ} (hsum : ∑ j : Fin N, w j ≠ 0) :
    ∑ i : Fin N, normalizedErfmWeight w i = 1 := by
  simp only [normalizedErfmWeight_def, ← Finset.sum_div]
  exact div_self hsum

/-- Standard observation-conditioned CFM objective evaluated under the tilted empirical index
distribution `p̃(i) = w̃_i`: `ℒ̃_CFM(θ, Φ) = ∑_{i=1}^N w̃_i * ℓ_i(θ, Φ)`. -/
noncomputable def reweightedCfmLoss {E Ξ A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (v : ℝ → E → Ξ → A → E) (a : Ξ → A) (w : Fin N → ℝ)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, normalizedErfmWeight w i * bridgeSampleLoss v a (ξ i) (y i) (ε i) (t i)

lemma reweightedCfmLoss_def {E Ξ A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (v : ℝ → E → Ξ → A → E) (a : Ξ → A) (w : Fin N → ℝ)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) :
    reweightedCfmLoss v a w ξ y ε t =
      ∑ i : Fin N, normalizedErfmWeight w i * bridgeSampleLoss v a (ξ i) (y i) (ε i) (t i) := by
  unfold reweightedCfmLoss
  rfl

/-- ERFM normalization constant `C_w = (1 / N) * ∑_{j=1}^N w_j`. -/
noncomputable def erfmNormConst {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, w j

lemma erfmNormConst_def {N : ℕ} (w : Fin N → ℝ) :
    erfmNormConst w = (1 / (N : ℝ)) * ∑ j : Fin N, w j := by
  unfold erfmNormConst
  rfl

/-- Strict positivity of `C_w = (1 / N) * ∑_{j=1}^N w_j` when `N ≥ 1` and all `w_j > 0`. -/
theorem erfmNormConst_pos {N : ℕ} [NeZero N] {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) :
    0 < erfmNormConst w := by
  rw [erfmNormConst_def]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact mul_pos (one_div_pos.mpr hN) (Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty)

private lemma erfm_reweight_identity_of_sum_ne_zero {E Ξ A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A) {w : Fin N → ℝ} (hsum : ∑ j : Fin N, w j ≠ 0)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) :
    erfmLoss v a w ξ y ε t = erfmNormConst w * reweightedCfmLoss v a w ξ y ε t := by
  rw [erfmLoss_def, erfmNormConst_def, reweightedCfmLoss_def]
  simp only [normalizedErfmWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [mul_assoc, mul_div_cancel₀ _ hsum]

/-- Theorem 4.1(a): For fixed positive weights `w_i > 0` (`N ≥ 1`), the ERFM objective equals
`C_w * ℒ̃_CFM(θ, Φ)` where `C_w = (1 / N) * ∑_{j=1}^N w_j > 0`. -/
theorem erfm_reweight_identity {E Ξ A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} [NeZero N] (v : ℝ → E → Ξ → A → E) (a : Ξ → A)
    {w : Fin N → ℝ} (hw : ∀ j, 0 < w j)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) :
    erfmLoss v a w ξ y ε t = erfmNormConst w * reweightedCfmLoss v a w ξ y ε t :=
  erfm_reweight_identity_of_sum_ne_zero v a
    (Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty).ne' ξ y ε t

/-- Theorem 4.1(b), Fréchet derivative witness form: for fixed `w_j > 0`, any Fréchet derivative
`g` of `reweightedCfmLoss` at `p₀` scales to `erfmNormConst w • g` for `erfmLoss`. -/
theorem erfm_hasFDerivAt_identity {P U Ξ A : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {N : ℕ} [NeZero N]
    (vParam : P → ℝ → U → Ξ → A → U) (aParam : P → Ξ → A)
    {w : Fin N → ℝ} (hw : ∀ j, 0 < w j)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    {g : P →L[ℝ] ℝ} {p₀ : P}
    (hg : HasFDerivAt (fun p ↦ reweightedCfmLoss (vParam p) (aParam p) w ξ y ε t) g p₀) :
    HasFDerivAt (fun p ↦ erfmLoss (vParam p) (aParam p) w ξ y ε t) (erfmNormConst w • g) p₀ := by
  have hfun : (fun p ↦ erfmLoss (vParam p) (aParam p) w ξ y ε t) =
      fun p ↦ erfmNormConst w • reweightedCfmLoss (vParam p) (aParam p) w ξ y ε t := by
    ext p
    rw [smul_eq_mul, erfm_reweight_identity (vParam p) (aParam p) hw ξ y ε t]
  rw [hfun]
  exact hg.const_smul (erfmNormConst w)

/-- Theorem 4.1(b), `fderiv` form: `fderiv ℝ ℒ_ERFM p₀ = C_w • fderiv ℝ ℒ̃_CFM p₀`. -/
theorem erfm_fderiv_identity {P U Ξ A : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {N : ℕ} [NeZero N]
    (vParam : P → ℝ → U → Ξ → A → U) (aParam : P → Ξ → A)
    {w : Fin N → ℝ} (hw : ∀ j, 0 < w j)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ) (p₀ : P) :
    fderiv ℝ (fun p ↦ erfmLoss (vParam p) (aParam p) w ξ y ε t) p₀ =
      erfmNormConst w •
        fderiv ℝ (fun p ↦ reweightedCfmLoss (vParam p) (aParam p) w ξ y ε t) p₀ := by
  have hfun : (fun p ↦ erfmLoss (vParam p) (aParam p) w ξ y ε t) =
      erfmNormConst w • fun p ↦ reweightedCfmLoss (vParam p) (aParam p) w ξ y ε t := by
    ext p
    simp [smul_eq_mul, erfm_reweight_identity (vParam p) (aParam p) hw ξ y ε t]
  rw [hfun, fderiv_const_smul_field]
  rfl

/-- Theorem 4.1(b), Hilbert-space `gradient` form:
`∇_{(θ, Φ)} ℒ_ERFM(p₀) = C_w • ∇_{(θ, Φ)} ℒ̃_CFM(p₀)`. -/
theorem erfm_gradient_identity {P U Ξ A : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {N : ℕ} [NeZero N]
    (vParam : P → ℝ → U → Ξ → A → U) (aParam : P → Ξ → A)
    {w : Fin N → ℝ} (hw : ∀ j, 0 < w j)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ) (p₀ : P) :
    gradient (fun p ↦ erfmLoss (vParam p) (aParam p) w ξ y ε t) p₀ =
      erfmNormConst w •
        gradient (fun p ↦ reweightedCfmLoss (vParam p) (aParam p) w ξ y ε t) p₀ := by
  rw [gradient, gradient, erfm_fderiv_identity vParam aParam hw ξ y ε t p₀, map_smul]

/-- Theorem 4.1(c), global minimizer equivalence: because `C_w > 0`, `erfmLoss` and
`reweightedCfmLoss` have the exact same global minimizers on any constraint set `S`. -/
theorem erfm_isMinOn_iff {P U Ξ A : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {N : ℕ} [NeZero N]
    (vParam : P → ℝ → U → Ξ → A → U) (aParam : P → Ξ → A)
    {w : Fin N → ℝ} (hw : ∀ j, 0 < w j)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (S : Set P) (pStar : P) :
    IsMinOn (fun p ↦ erfmLoss (vParam p) (aParam p) w ξ y ε t) S pStar ↔
      IsMinOn (fun p ↦ reweightedCfmLoss (vParam p) (aParam p) w ξ y ε t) S pStar := by
  have hCw : 0 < erfmNormConst w := erfmNormConst_pos hw
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    erfm_reweight_identity _ _ hw ξ y ε t, mul_le_mul_iff_right₀ hCw]

/-- Theorem 4.1(c), local minimizer equivalence: because `C_w > 0`, `erfmLoss` and
`reweightedCfmLoss` have the exact same local minimizers on any constraint set `S`. -/
theorem erfm_isLocalMinOn_iff {P U Ξ A : Type*}
    [TopologicalSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {N : ℕ} [NeZero N]
    (vParam : P → ℝ → U → Ξ → A → U) (aParam : P → Ξ → A)
    {w : Fin N → ℝ} (hw : ∀ j, 0 < w j)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (S : Set P) (pStar : P) :
    IsLocalMinOn (fun p ↦ erfmLoss (vParam p) (aParam p) w ξ y ε t) S pStar ↔
      IsLocalMinOn (fun p ↦ reweightedCfmLoss (vParam p) (aParam p) w ξ y ε t) S pStar := by
  have hCw : 0 < erfmNormConst w := erfmNormConst_pos hw
  simp only [IsLocalMinOn, IsMinFilter,
    erfm_reweight_identity _ _ hw ξ y ε t, mul_le_mul_iff_right₀ hCw]

end ReweightingInterpretation

section PopulationCounterpart

/-- Population normalization constant `C_w = ∫ w(E(z)) p_data(dz)`. -/
noncomputable def populationNormConst {Z : Type*} [MeasurableSpace Z]
    (pData : MeasureTheory.Measure Z) (E : Z → ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ z, w (E z) ∂pData

lemma populationNormConst_def {Z : Type*} [MeasurableSpace Z]
    (pData : MeasureTheory.Measure Z) (E : Z → ℝ) (w : ℝ → ℝ) :
    populationNormConst pData E w = ∫ z, w (E z) ∂pData := by
  unfold populationNormConst
  rfl

/-- Energy-tilted population measure `q(dz) = (w(E(z)) / C_w) p_data(dz)` defined via
`MeasureTheory.Measure.withDensity`. -/
noncomputable def populationTiltedMeasure {Z : Type*} [MeasurableSpace Z]
    (pData : MeasureTheory.Measure Z) (E : Z → ℝ) (w : ℝ → ℝ) : MeasureTheory.Measure Z :=
  pData.withDensity (fun z ↦ ENNReal.ofReal (w (E z) / populationNormConst pData E w))

lemma populationTiltedMeasure_def {Z : Type*} [MeasurableSpace Z]
    (pData : MeasureTheory.Measure Z) (E : Z → ℝ) (w : ℝ → ℝ) :
    populationTiltedMeasure pData E w =
      pData.withDensity (fun z ↦ ENNReal.ofReal (w (E z) / populationNormConst pData E w)) := by
  unfold populationTiltedMeasure
  rfl

/-- When `w ∘ E` is nonnegative, measurable, integrable under `pData`, and has strictly positive
integral `0 < C_w`, the tilted measure `populationTiltedMeasure pData E w` is a probability
measure. -/
theorem isProbabilityMeasure_populationTiltedMeasure {Z : Type*} [MeasurableSpace Z]
    (pData : MeasureTheory.Measure Z) (E : Z → ℝ) (w : ℝ → ℝ)
    (_hE : Measurable E) (_hw : Measurable w) (hwNonneg : ∀ r, 0 ≤ w r)
    (hInt : MeasureTheory.Integrable (fun z ↦ w (E z)) pData)
    (hPos : 0 < populationNormConst pData E w) :
    MeasureTheory.IsProbabilityMeasure (populationTiltedMeasure pData E w) := by
  refine ⟨?_⟩
  rw [populationTiltedMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.setLIntegral_univ]
  have hgInt : MeasureTheory.Integrable (fun z ↦ w (E z) / populationNormConst pData E w) pData :=
    hInt.div_const (populationNormConst pData E w)
  have hgNonneg : 0 ≤ᵐ[pData] fun z ↦ w (E z) / populationNormConst pData E w :=
    Filter.Eventually.of_forall fun z ↦ div_nonneg (hwNonneg (E z)) hPos.le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgInt hgNonneg,
    MeasureTheory.integral_div, ← populationNormConst_def, div_self hPos.ne', ENNReal.ofReal_one]

/-- Population reweighting identity: for any real normed space `F` and integrand `ℓ : Z → F`,
`∫ z, w(E(z)) • ℓ(z) ∂pData = C_w • ∫ z, ℓ(z) ∂q`. -/
theorem population_erfm_reweight_identity {Z F : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (pData : MeasureTheory.Measure Z) (E : Z → ℝ) (w : ℝ → ℝ) (ℓ : Z → F)
    (hE : Measurable E) (hw : Measurable w) (hwNonneg : ∀ r, 0 ≤ w r)
    (hPos : 0 < populationNormConst pData E w) :
    ∫ z, w (E z) • ℓ z ∂pData =
      populationNormConst pData E w • ∫ z, ℓ z ∂(populationTiltedMeasure pData E w) := by
  have hfMeas : Measurable (fun z ↦ ENNReal.ofReal (w (E z) / populationNormConst pData E w)) :=
    ((hw.comp hE).div_const _).ennreal_ofReal
  have hfTop :
      ∀ᵐ z ∂pData, ENNReal.ofReal (w (E z) / populationNormConst pData E w) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [populationTiltedMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hfMeas hfTop ℓ,
    ← MeasureTheory.integral_smul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hnonneg : 0 ≤ w (E z) / populationNormConst pData E w :=
    div_nonneg (hwNonneg (E z)) hPos.le
  rw [ENNReal.toReal_ofReal hnonneg, smul_smul, mul_div_cancel₀ _ hPos.ne']

end PopulationCounterpart

section StageTwoCompositeObjective

/-- Composite Stage-2 ERFM refinement objective
`𝒥_ERFM(θ, Φ) = ℒ_ERFM + lamLoc * ℒ_{PDE,loc} + lamPde * ℒ_PDE + lamBcu * ℒ_{BC}^u +
lamBca * ℒ_{BC}^a`. -/
noncomputable def compositeErfmLoss {Ξ U A R Bu : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedAddCommGroup Bu] [NormedAddCommGroup A]
    {N N_R N_Bu N_Ba : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (w : Fin N → ℝ) (K₁ K₂ : ℕ)
    (lamLoc lamPde lamBcu lamBca : ℝ)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (ξRes : Fin N_R → Ξ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu)
    (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) : ℝ :=
  erfmLoss v a w ξ y ε t
    + lamLoc * empiricalLocalPdeLoss ℱ v a K₁ ξ y ε t
    + lamPde * empiricalGlobalPdeLoss ℱ v a K₂ ξRes
    + lamBcu * empiricalStateBcLoss ℬu v a K₂ ξBu uBc
    + lamBca * empiricalCoeffBcLoss a ξBa aBc

lemma compositeErfmLoss_def {Ξ U A R Bu : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedAddCommGroup Bu] [NormedAddCommGroup A]
    {N N_R N_Bu N_Ba : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (w : Fin N → ℝ) (K₁ K₂ : ℕ)
    (lamLoc lamPde lamBcu lamBca : ℝ)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (ξRes : Fin N_R → Ξ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu)
    (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) :
    compositeErfmLoss ℱ ℬu v a w K₁ K₂ lamLoc lamPde lamBcu lamBca ξ y ε t ξRes ξBu uBc ξBa aBc =
      erfmLoss v a w ξ y ε t
        + lamLoc * empiricalLocalPdeLoss ℱ v a K₁ ξ y ε t
        + lamPde * empiricalGlobalPdeLoss ℱ v a K₂ ξRes
        + lamBcu * empiricalStateBcLoss ℬu v a K₂ ξBu uBc
        + lamBca * empiricalCoeffBcLoss a ξBa aBc := by
  unfold compositeErfmLoss
  rfl

/-- For nonnegative sample weights `w_i ≥ 0` and nonnegative penalty coefficients
`lamLoc, lamPde, lamBcu, lamBca ≥ 0`, the composite Stage-2 ERFM objective is nonnegative. -/
theorem compositeErfmLoss_nonneg {Ξ U A R Bu : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedAddCommGroup Bu] [NormedAddCommGroup A]
    {N N_R N_Bu N_Ba : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (K₁ K₂ : ℕ)
    {lamLoc lamPde lamBcu lamBca : ℝ}
    (hLoc : 0 ≤ lamLoc) (hPde : 0 ≤ lamPde) (hBcu : 0 ≤ lamBcu) (hBca : 0 ≤ lamBca)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (ξRes : Fin N_R → Ξ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu)
    (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) :
    0 ≤ compositeErfmLoss ℱ ℬu v a w K₁ K₂ lamLoc lamPde lamBcu lamBca
      ξ y ε t ξRes ξBu uBc ξBa aBc := by
  rw [compositeErfmLoss_def]
  have h0 := erfmLoss_nonneg v a hw ξ y ε t
  have h1 := mul_nonneg hLoc (empiricalLocalPdeLoss_nonneg ℱ v a K₁ ξ y ε t)
  have h2 := mul_nonneg hPde (empiricalGlobalPdeLoss_nonneg ℱ v a K₂ ξRes)
  have h3 := mul_nonneg hBcu (empiricalStateBcLoss_nonneg ℬu v a K₂ ξBu uBc)
  have h4 := mul_nonneg hBca (empiricalCoeffBcLoss_nonneg a ξBa aBc)
  linarith

/-- Because each energy weight satisfies `w_i ≤ 1`, the composite Stage-2 ERFM objective is
bounded above by the Stage-1 PG-CFM objective `pgCfmLoss` with the same penalty weights. -/
theorem compositeErfmLoss_le_pgCfmLoss {Ξ U A R Bu : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedAddCommGroup Bu] [NormedAddCommGroup A]
    {N N_R N_Bu N_Ba : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) {w : Fin N → ℝ} (hw : ∀ i, w i ≤ 1) (K₁ K₂ : ℕ)
    (lamLoc lamPde lamBcu lamBca : ℝ)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (ξRes : Fin N_R → Ξ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu)
    (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) :
    compositeErfmLoss ℱ ℬu v a w K₁ K₂ lamLoc lamPde lamBcu lamBca
      ξ y ε t ξRes ξBu uBc ξBa aBc ≤
      pgCfmLoss ℱ ℬu v a K₁ K₂ lamLoc lamPde lamBcu lamBca
        ξ y ε t ξRes ξBu uBc ξBa aBc := by
  rw [compositeErfmLoss_def, pgCfmLoss_def]
  have h0 := erfmLoss_le_cfmLoss v a hw ξ y ε t
  linarith

end StageTwoCompositeObjective

end Papers.arxiv_2609_15536
