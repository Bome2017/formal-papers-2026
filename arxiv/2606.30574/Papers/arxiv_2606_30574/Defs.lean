module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Minimax Risk Framework for Valid Transport Map Estimation

Core definitions for the minimax framework of Balakrishnan (arXiv:2606.30574v1):
- Hellinger affinity, squared Hellinger distance (`1 - ρ`), statistical total variation
  (`tvDist / 2`), i.i.d. product measures, and minimax two-point testing error;
- valid deterministic transport maps, `L^p` valid-projection loss (`lvalidp`, `lvalid`),
  squared-Euclidean OT-map loss (`lot`, `otLoss`), and deterministic minimax risks
  (`validminimaxrisk`, `otminimaxrisk`, `wtwominimaxrisk`);
- stochastic transport kernels (`IsValidStochasticMap`), stochastic projection loss
  (`lvalidsp`, `lvalids`), and stochastic valid minimax risk (`validsminimaxrisk`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_30574

section DivergencesAndTesting

variable {α : Type*} [MeasurableSpace α]

/-- Squared Hellinger distance as defined in arXiv:2606.30574v1 (§1.1):
`H²(P, Q) := 1 - ρ(P, Q)`. Note that this equals half of `InformationTheory.hellingerSq P Q`. -/
def hellingerSqDist (μ ν : Measure α) : ℝ :=
  1 - hellingerAffinity μ ν

/-- Definitional unfolding of `hellingerSqDist`. -/
theorem hellingerSqDist_def (μ ν : Measure α) :
    hellingerSqDist μ ν = 1 - hellingerAffinity μ ν := by rfl

/-- Relation between the paper's `hellingerSqDist` and `InformationTheory.hellingerSq` for
probability measures: `hellingerSqDist μ ν = hellingerSq μ ν / 2`. -/
theorem hellingerSqDist_eq_half_hellingerSq (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerSqDist μ ν = hellingerSq μ ν / 2 := by
  rw [hellingerSqDist_def, hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
  ring

/-- Symmetry of `hellingerSqDist`. -/
theorem hellingerSqDist_comm (μ ν : Measure α) :
    hellingerSqDist μ ν = hellingerSqDist ν μ := by
  simp only [hellingerSqDist_def, hellingerAffinity_comm]

/-- Nonnegativity of `hellingerSqDist` for probability measures. -/
theorem hellingerSqDist_nonneg (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ hellingerSqDist μ ν := by
  rw [hellingerSqDist_def]
  linarith [hellingerAffinity_le_one μ ν]

/-- Self-distance vanishes for probability measures. -/
@[simp]
theorem hellingerSqDist_self (μ : Measure α) [IsProbabilityMeasure μ] :
    hellingerSqDist μ μ = 0 := by
  simp [hellingerSqDist_def]

/-- Statistical total variation distance in `[0, 1]`, equal to `MeasureTheory.tvDist μ ν / 2`. -/
def tvStat (μ ν : Measure α) : ℝ :=
  tvDist μ ν / 2

/-- Definitional unfolding of `tvStat`. -/
theorem tvStat_def (μ ν : Measure α) : tvStat μ ν = tvDist μ ν / 2 := by rfl

/-- Le Cam's bound `TV(P, Q)² ≤ 1 - ρ(P, Q)²` in `[0, 1]` scaling. -/
theorem tvStat_sq_le_one_sub_sq_hellingerAffinity (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvStat μ ν ^ 2 ≤ 1 - hellingerAffinity μ ν ^ 2 := by
  rw [tvStat_def, div_pow]
  have h := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ ν
  linarith

/-- Nonnegativity of `tvStat`. -/
theorem tvStat_nonneg (μ ν : Measure α) : 0 ≤ tvStat μ ν :=
  div_nonneg (tvDist_nonneg) zero_le_two

/-- `tvStat μ ν ≤ √(1 - ρ(μ, ν)²)`. -/
theorem tvStat_le_sqrt_one_sub_sq_hellingerAffinity (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvStat μ ν ≤ √(1 - hellingerAffinity μ ν ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  exact tvStat_sq_le_one_sub_sq_hellingerAffinity μ ν

/-- Product law of `n` i.i.d. observations from `ν`. -/
def iidSampleMeasure (n : ℕ) (ν : Measure α) : Measure (Fin n → α) :=
  Measure.pi fun _ : Fin n ↦ ν

/-- Definitional unfolding of `iidSampleMeasure`. -/
theorem iidSampleMeasure_def (n : ℕ) (ν : Measure α) :
    iidSampleMeasure n ν = Measure.pi (fun _ : Fin n ↦ ν) := by rfl

instance instIsProbabilityMeasure_iidSampleMeasure (n : ℕ) (ν : Measure α)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidSampleMeasure n ν) := by
  dsimp [iidSampleMeasure]
  infer_instance

/-- Minimax two-point testing error `e_n = inf_ψ max_{i ∈ {0, 1}} ν_i^{⊗ n}(ψ ≠ i)`
over all measurable tests `ψ : (Fin n → α) → Fin 2`. -/
def minimaxTestingError (n : ℕ) (ν₀ ν₁ : Measure α) : ℝ≥0∞ :=
  ⨅ (ψ : (Fin n → α) → Fin 2) (_ : Measurable ψ),
    max (iidSampleMeasure n ν₀ {y | ψ y ≠ 0}) (iidSampleMeasure n ν₁ {y | ψ y ≠ 1})

/-- Definitional unfolding of `minimaxTestingError`. -/
theorem minimaxTestingError_def (n : ℕ) (ν₀ ν₁ : Measure α) :
    minimaxTestingError n ν₀ ν₁ =
      ⨅ (ψ : (Fin n → α) → Fin 2) (_ : Measurable ψ),
        max (iidSampleMeasure n ν₀ {y | ψ y ≠ 0}) (iidSampleMeasure n ν₁ {y | ψ y ≠ 1}) := by rfl

/-- Upper bound on `minimaxTestingError` from any measurable test `ψ`. -/
theorem minimaxTestingError_le (n : ℕ) (ν₀ ν₁ : Measure α) {ψ : (Fin n → α) → Fin 2}
    (hψ : Measurable ψ) :
    minimaxTestingError n ν₀ ν₁ ≤
      max (iidSampleMeasure n ν₀ {y | ψ y ≠ 0}) (iidSampleMeasure n ν₁ {y | ψ y ≠ 1}) :=
  iInf₂_le ψ hψ

/-- Lower bound on `minimaxTestingError` from a uniform lower bound over measurable tests. -/
theorem le_minimaxTestingError {n : ℕ} {ν₀ ν₁ : Measure α} {c : ℝ≥0∞}
    (hc : ∀ ψ : (Fin n → α) → Fin 2, Measurable ψ →
      c ≤ max (iidSampleMeasure n ν₀ {y | ψ y ≠ 0}) (iidSampleMeasure n ν₁ {y | ψ y ≠ 1})) :
    c ≤ minimaxTestingError n ν₀ ν₁ :=
  le_iInf₂ hc

end DivergencesAndTesting

section ValidMapsAndLosses

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [MeasurableSpace E]

/-- A Borel-measurable valid transport map pushing `μ` onto `ν`. -/
def IsValidTransportMap (μ : Measure X) (ν : Measure Y) (T : X → Y) : Prop :=
  Measurable T ∧ Measure.map T μ = ν

/-- Equivalence characterization of `IsValidTransportMap`. -/
@[simp]
theorem isValidTransportMap_iff {μ : Measure X} {ν : Measure Y} {T : X → Y} :
    IsValidTransportMap μ ν T ↔ Measurable T ∧ Measure.map T μ = ν := by rfl

/-- Converting an `IsValidTransportMap` witness into a `TauCeti` / Mathlib `HasLaw` witness. -/
theorem IsValidTransportMap.hasLaw {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : IsValidTransportMap μ ν T) : HasLaw T ν μ :=
  ⟨hT.1.aemeasurable, hT.2⟩

/-- Composition of valid transport maps is valid. -/
theorem IsValidTransportMap.comp {Z : Type*} [MeasurableSpace Z] {μ : Measure X}
    {ν : Measure Y} {ρ : Measure Z} {T : X → Y} {S : Y → Z}
    (hS : IsValidTransportMap ν ρ S) (hT : IsValidTransportMap μ ν T) :
    IsValidTransportMap μ ρ (S ∘ T) :=
  ⟨hS.1.comp hT.1, by rw [← hS.2, ← hT.2, Measure.map_map hS.1 hT.1]⟩

/-- A Borel-measurable quadratic optimal transport map from `μ` to `ν` for `edist(·, ·)²`. -/
def IsQuadraticOTMap (μ ν : Measure E) (T : E → E) : Prop :=
  Measurable T ∧ IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν T

/-- Equivalence characterization of `IsQuadraticOTMap`. -/
@[simp]
theorem isQuadraticOTMap_iff {μ ν : Measure E} {T : E → E} :
    IsQuadraticOTMap μ ν T ↔
      Measurable T ∧
        IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν T := by
  rfl

/-- Every quadratic OT map is a valid transport map. -/
theorem IsQuadraticOTMap.isValidTransportMap {μ ν : Measure E} {T : E → E}
    (hT : IsQuadraticOTMap μ ν T) : IsValidTransportMap μ ν T :=
  ⟨hT.1, hT.2.map_eq⟩

/-- The `p`-th power valid-map projection loss
`L_{valid, p}(T_hat) := inf_{T_# μ = ν} ∫ ‖T_hat(x) - T(x)‖^p dμ(x)` in `ℝ≥0∞`
(taking `⊤` when no valid transport map exists). -/
def lvalidp (p : ℝ) (μ ν : Measure E) (T_hat : E → E) : ℝ≥0∞ :=
  ⨅ (T : E → E) (_ : IsValidTransportMap μ ν T), ∫⁻ x, edist (T_hat x) (T x) ^ p ∂μ

/-- Definitional unfolding of `lvalidp`. -/
theorem lvalidp_def (p : ℝ) (μ ν : Measure E) (T_hat : E → E) :
    lvalidp p μ ν T_hat =
      ⨅ (T : E → E) (_ : IsValidTransportMap μ ν T), ∫⁻ x, edist (T_hat x) (T x) ^ p ∂μ := by rfl

/-- Upper bound on `lvalidp` from any valid transport map `T`. -/
theorem lvalidp_le_lintegral {p : ℝ} {μ ν : Measure E} {T_hat T : E → E}
    (hT : IsValidTransportMap μ ν T) :
    lvalidp p μ ν T_hat ≤ ∫⁻ x, edist (T_hat x) (T x) ^ p ∂μ :=
  iInf₂_le T hT

/-- Lower bound on `lvalidp` from a uniform lower bound over valid transport maps. -/
theorem le_lvalidp {p : ℝ} {μ ν : Measure E} {T_hat : E → E} {c : ℝ≥0∞}
    (hc : ∀ T : E → E, IsValidTransportMap μ ν T →
      c ≤ ∫⁻ x, edist (T_hat x) (T x) ^ p ∂μ) :
    c ≤ lvalidp p μ ν T_hat :=
  le_iInf₂ hc

/-- When no valid transport map exists, `lvalidp` takes the empty-infimum value `⊤`. -/
theorem lvalidp_eq_top_of_not_exists {p : ℝ} {μ ν : Measure E} (T_hat : E → E)
    (hnone : ¬ ∃ T : E → E, IsValidTransportMap μ ν T) :
    lvalidp p μ ν T_hat = ⊤ := by
  rw [lvalidp_def, iInf₂_eq_top]
  intro T hT
  exact absurd ⟨T, hT⟩ hnone

/-- Squared valid-map projection loss `L_valid(T_hat) = L_{valid, 2}(T_hat)`. -/
def lvalid (μ ν : Measure E) (T_hat : E → E) : ℝ≥0∞ :=
  lvalidp 2 μ ν T_hat

/-- Definitional unfolding of `lvalid`. -/
theorem lvalid_def (μ ν : Measure E) (T_hat : E → E) :
    lvalid μ ν T_hat = lvalidp 2 μ ν T_hat := by rfl

/-- Upper bound on `lvalid` from any valid transport map `T`. -/
theorem lvalid_le_lintegral {μ ν : Measure E} {T_hat T : E → E}
    (hT : IsValidTransportMap μ ν T) :
    lvalid μ ν T_hat ≤ ∫⁻ x, edist (T_hat x) (T x) ^ (2 : ℝ) ∂μ :=
  lvalidp_le_lintegral hT

/-- Lower bound on `lvalid` from a uniform lower bound over valid transport maps. -/
theorem le_lvalid {μ ν : Measure E} {T_hat : E → E} {c : ℝ≥0∞}
    (hc : ∀ T : E → E, IsValidTransportMap μ ν T →
      c ≤ ∫⁻ x, edist (T_hat x) (T x) ^ (2 : ℝ) ∂μ) :
    c ≤ lvalid μ ν T_hat :=
  le_lvalidp hc

/-- Squared `L²(μ)` OT-map loss against a specified target map `T₀`. -/
def lot (μ : Measure E) (T₀ T_hat : E → E) : ℝ≥0∞ :=
  ∫⁻ x, edist (T_hat x) (T₀ x) ^ (2 : ℝ) ∂μ

/-- Definitional unfolding of `lot`. -/
theorem lot_def (μ : Measure E) (T₀ T_hat : E → E) :
    lot μ T₀ T_hat = ∫⁻ x, edist (T_hat x) (T₀ x) ^ (2 : ℝ) ∂μ := by rfl

/-- Equivalence of `edist` form of `lot` and `‖·‖ₑ` form. -/
theorem lot_eq_lintegral_enorm_sub_sq (μ : Measure E) (T₀ T_hat : E → E) :
    lot μ T₀ T_hat = ∫⁻ x, ‖T_hat x - T₀ x‖ₑ ^ (2 : ℝ) ∂μ := by
  simp only [lot_def, eDist_eq_eNorm_sub]

/-- Target-distribution form of OT-map loss, taking the infimum over quadratic OT maps
(equals `lot μ T₀ T_hat` whenever the quadratic OT map `T₀` is `μ`-a.e. unique). -/
def otLoss (μ ν : Measure E) (T_hat : E → E) : ℝ≥0∞ :=
  ⨅ (T : E → E) (_ : IsQuadraticOTMap μ ν T), lot μ T T_hat

/-- Definitional unfolding of `otLoss`. -/
theorem otLoss_def (μ ν : Measure E) (T_hat : E → E) :
    otLoss μ ν T_hat = ⨅ (T : E → E) (_ : IsQuadraticOTMap μ ν T), lot μ T T_hat := by rfl

/-- Pointwise dominance `lvalid ≤ otLoss`. -/
theorem lvalid_le_otLoss (μ ν : Measure E) (T_hat : E → E) :
    lvalid μ ν T_hat ≤ otLoss μ ν T_hat := by
  refine le_iInf₂ fun T hT ↦ ?_
  exact lvalid_le_lintegral hT.isValidTransportMap

/-- If `T₀` is a quadratic OT map from `μ` to `ν` and every other quadratic OT map agrees with `T₀`
`μ`-a.e., then `otLoss μ ν T_hat = lot μ T₀ T_hat`. -/
theorem otLoss_eq_lot {μ ν : Measure E} {T₀ : E → E} (T_hat : E → E)
    (hT₀ : IsQuadraticOTMap μ ν T₀)
    (huniq : ∀ T : E → E, IsQuadraticOTMap μ ν T → T =ᵐ[μ] T₀) :
    otLoss μ ν T_hat = lot μ T₀ T_hat := by
  refine le_antisymm (iInf₂_le T₀ hT₀) (le_iInf₂ fun T hT ↦ ?_)
  rw [lot_def, lot_def]
  refine lintegral_mono_ae ?_
  filter_upwards [huniq T hT] with x hx
  rw [hx]

end ValidMapsAndLosses

section MinimaxRisks

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Valid-map risk of a sample-dependent estimator `T_hat` under source `μ` and target `ν`. -/
def rvalid (n : ℕ) (μ ν : Measure E) (T_hat : (Fin n → E) → E → E) : ℝ≥0∞ :=
  ∫⁻ y, lvalid μ ν (T_hat y) ∂(iidSampleMeasure n ν)

/-- Definitional unfolding of `rvalid`. -/
theorem rvalid_def (n : ℕ) (μ ν : Measure E) (T_hat : (Fin n → E) → E → E) :
    rvalid n μ ν T_hat = ∫⁻ y, lvalid μ ν (T_hat y) ∂(iidSampleMeasure n ν) := by rfl

/-- OT-map risk of `T_hat` against a specific target OT map `T₀`. -/
def rot (n : ℕ) (μ ν : Measure E) (T₀ : E → E) (T_hat : (Fin n → E) → E → E) : ℝ≥0∞ :=
  ∫⁻ y, lot μ T₀ (T_hat y) ∂(iidSampleMeasure n ν)

/-- Definitional unfolding of `rot`. -/
theorem rot_def (n : ℕ) (μ ν : Measure E) (T₀ : E → E) (T_hat : (Fin n → E) → E → E) :
    rot n μ ν T₀ T_hat = ∫⁻ y, lot μ T₀ (T_hat y) ∂(iidSampleMeasure n ν) := by rfl

/-- OT-map risk of `T_hat` using `otLoss`. -/
def otRisk (n : ℕ) (μ ν : Measure E) (T_hat : (Fin n → E) → E → E) : ℝ≥0∞ :=
  ∫⁻ y, otLoss μ ν (T_hat y) ∂(iidSampleMeasure n ν)

/-- Definitional unfolding of `otRisk`. -/
theorem otRisk_def (n : ℕ) (μ ν : Measure E) (T_hat : (Fin n → E) → E → E) :
    otRisk n μ ν T_hat = ∫⁻ y, otLoss μ ν (T_hat y) ∂(iidSampleMeasure n ν) := by rfl

/-- Pointwise dominance `rvalid ≤ otRisk`. -/
theorem rvalid_le_otRisk (n : ℕ) (μ ν : Measure E) (T_hat : (Fin n → E) → E → E) :
    rvalid n μ ν T_hat ≤ otRisk n μ ν T_hat :=
  lintegral_mono fun y ↦ lvalid_le_otLoss μ ν (T_hat y)

/-- Valid-map minimax risk `M_valid(𝔑)` over all jointly measurable deterministic map estimators
`T_hat : (Fin n → E) → E → E`. -/
def validminimaxrisk (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E)) : ℝ≥0∞ :=
  ⨅ (T_hat : (Fin n → E) → E → E) (_ : Measurable (Function.uncurry T_hat)),
    ⨆ (ν : Measure E) (_ : ν ∈ 𝔑), rvalid n μ ν T_hat

/-- Definitional unfolding of `validminimaxrisk`. -/
theorem validminimaxrisk_def (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E)) :
    validminimaxrisk n μ 𝔑 =
      ⨅ (T_hat : (Fin n → E) → E → E) (_ : Measurable (Function.uncurry T_hat)),
        ⨆ (ν : Measure E) (_ : ν ∈ 𝔑), rvalid n μ ν T_hat := by rfl

/-- Upper bound on `validminimaxrisk` from a jointly measurable map estimator. -/
theorem validminimaxrisk_le (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E))
    {T_hat : (Fin n → E) → E → E} (hT : Measurable (Function.uncurry T_hat)) :
    validminimaxrisk n μ 𝔑 ≤ ⨆ (ν : Measure E) (_ : ν ∈ 𝔑), rvalid n μ ν T_hat :=
  iInf₂_le T_hat hT

/-- Lower bound on `validminimaxrisk` from a uniform lower bound over measurable map estimators. -/
theorem le_validminimaxrisk {n : ℕ} {μ : Measure E} {𝔑 : Set (Measure E)} {c : ℝ≥0∞}
    (hc : ∀ T_hat : (Fin n → E) → E → E, Measurable (Function.uncurry T_hat) →
      c ≤ ⨆ (ν : Measure E) (_ : ν ∈ 𝔑), rvalid n μ ν T_hat) :
    c ≤ validminimaxrisk n μ 𝔑 :=
  le_iInf₂ hc

/-- OT-map minimax risk `M_OT(𝔑)` over all jointly measurable map estimators. -/
def otminimaxrisk (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E)) : ℝ≥0∞ :=
  ⨅ (T_hat : (Fin n → E) → E → E) (_ : Measurable (Function.uncurry T_hat)),
    ⨆ (ν : Measure E) (_ : ν ∈ 𝔑), otRisk n μ ν T_hat

/-- Definitional unfolding of `otminimaxrisk`. -/
theorem otminimaxrisk_def (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E)) :
    otminimaxrisk n μ 𝔑 =
      ⨅ (T_hat : (Fin n → E) → E → E) (_ : Measurable (Function.uncurry T_hat)),
        ⨆ (ν : Measure E) (_ : ν ∈ 𝔑), otRisk n μ ν T_hat := by rfl

/-- Upper bound on `otminimaxrisk` from a jointly measurable map estimator. -/
theorem otminimaxrisk_le (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E))
    {T_hat : (Fin n → E) → E → E} (hT : Measurable (Function.uncurry T_hat)) :
    otminimaxrisk n μ 𝔑 ≤ ⨆ (ν : Measure E) (_ : ν ∈ 𝔑), otRisk n μ ν T_hat :=
  iInf₂_le T_hat hT

/-- Lower bound on `otminimaxrisk` from a uniform lower bound over measurable map estimators. -/
theorem le_otminimaxrisk {n : ℕ} {μ : Measure E} {𝔑 : Set (Measure E)} {c : ℝ≥0∞}
    (hc : ∀ T_hat : (Fin n → E) → E → E, Measurable (Function.uncurry T_hat) →
      c ≤ ⨆ (ν : Measure E) (_ : ν ∈ 𝔑), otRisk n μ ν T_hat) :
    c ≤ otminimaxrisk n μ 𝔑 :=
  le_iInf₂ hc

/-- Minimax inequality `M_valid(𝔑) ≤ M_OT(𝔑)`. -/
theorem validminimaxrisk_le_otminimaxrisk (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E)) :
    validminimaxrisk n μ 𝔑 ≤ otminimaxrisk n μ 𝔑 :=
  iInf₂_mono fun T_hat _ ↦ iSup₂_mono fun ν _ ↦ rvalid_le_otRisk n μ ν T_hat

/-- Squared 2-Wasserstein minimax distribution-estimation risk `M_{W₂}(𝔑)` over all
measurable probability-measure estimators `ν_hat : (Fin n → E) → ProbabilityMeasure E`. -/
def wtwominimaxrisk (n : ℕ) (𝔑 : Set (Measure E)) : ℝ≥0∞ :=
  ⨅ (ν_hat : (Fin n → E) → ProbabilityMeasure E) (_ : Measurable ν_hat),
    ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
      ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ) ∂(iidSampleMeasure n ν)

/-- Definitional unfolding of `wtwominimaxrisk`. -/
theorem wtwominimaxrisk_def (n : ℕ) (𝔑 : Set (Measure E)) :
    wtwominimaxrisk n 𝔑 =
      ⨅ (ν_hat : (Fin n → E) → ProbabilityMeasure E) (_ : Measurable ν_hat),
        ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
          ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ) ∂(iidSampleMeasure n ν) := by
  rfl

/-- Upper bound on `wtwominimaxrisk` from a measurable distribution estimator. -/
theorem wtwominimaxrisk_le (n : ℕ) (𝔑 : Set (Measure E))
    {ν_hat : (Fin n → E) → ProbabilityMeasure E} (hν : Measurable ν_hat) :
    wtwominimaxrisk n 𝔑 ≤
      ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
        ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ) ∂(iidSampleMeasure n ν) :=
  iInf₂_le ν_hat hν

/-- Lower bound on `wtwominimaxrisk` from a uniform lower bound over measurable distribution
estimators. -/
theorem le_wtwominimaxrisk {n : ℕ} {𝔑 : Set (Measure E)} {c : ℝ≥0∞}
    (hc : ∀ ν_hat : (Fin n → E) → ProbabilityMeasure E, Measurable ν_hat →
      c ≤ ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
        ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ) ∂(iidSampleMeasure n ν)) :
    c ≤ wtwominimaxrisk n 𝔑 :=
  le_iInf₂ hc

end MinimaxRisks

section InducedDistEstimator

variable {E : Type*} [MeasurableSpace E]

/-- Measurability of the distribution estimator induced by pushing `μ` through a jointly
measurable map estimator `T_hat`. -/
theorem measurable_inducedDistEstimator {n : ℕ} (μ : Measure E) [IsProbabilityMeasure μ]
    {T_hat : (Fin n → E) → E → E} (hT : Measurable (Function.uncurry T_hat)) :
    Measurable (fun y : Fin n → E ↦
      (⟨μ.map (T_hat y), by
        have hm : Measurable (T_hat y) := hT.comp (measurable_const.prodMk measurable_id)
        exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure E)) :=
  (TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hT).subtype_mk

end InducedDistEstimator

section StochasticMaps

variable {E : Type*} [MeasurableSpace E]

/-- A valid stochastic transport from `μ` to `ν` is a Markov kernel `K : Kernel E E` whose
pushforward mixture `K ∘ₘ μ` equals `ν`. -/
def IsValidStochasticMap (μ ν : Measure E) (K : Kernel E E) : Prop :=
  IsMarkovKernel K ∧ K ∘ₘ μ = ν

/-- Equivalence characterization of `IsValidStochasticMap`. -/
@[simp]
theorem isValidStochasticMap_iff {μ ν : Measure E} {K : Kernel E E} :
    IsValidStochasticMap μ ν K ↔ IsMarkovKernel K ∧ K ∘ₘ μ = ν := by rfl

/-- Slice kernel of a sample-dependent Markov kernel estimator `K_hat : Kernel ((Fin n → E) × E) E`
at data vector `y : Fin n → E`. -/
def sliceKernel {n : ℕ} (K_hat : Kernel ((Fin n → E) × E) E) (y : Fin n → E) : Kernel E E :=
  K_hat.comap (Prod.mk y) measurable_prodMk_left

/-- Definitional unfolding of `sliceKernel`. -/
theorem sliceKernel_def {n : ℕ} (K_hat : Kernel ((Fin n → E) × E) E) (y : Fin n → E) :
    sliceKernel K_hat y = K_hat.comap (Prod.mk y) measurable_prodMk_left := by rfl

@[simp]
theorem sliceKernel_apply {n : ℕ} (K_hat : Kernel ((Fin n → E) × E) E) (y : Fin n → E) (x : E) :
    sliceKernel K_hat y x = K_hat (y, x) := by
  simp [sliceKernel]

instance instIsMarkovKernel_sliceKernel {n : ℕ} (K_hat : Kernel ((Fin n → E) × E) E)
    [IsMarkovKernel K_hat] (y : Fin n → E) : IsMarkovKernel (sliceKernel K_hat y) := by
  dsimp [sliceKernel]
  infer_instance

section

variable [NormedAddCommGroup E]

/-- Stochastic `L^p` valid-map projection loss:
`inf_{K : K ∘ₘ μ = ν} ∫ W_p^p(K_hat(· | x), K(· | x)) dμ(x)`. -/
def lvalidsp (p : ℝ≥0∞) (μ ν : Measure E) (K_hat : Kernel E E) : ℝ≥0∞ :=
  ⨅ (K : Kernel E E) (_ : IsValidStochasticMap μ ν K),
    ∫⁻ x, wassersteinEDist p (K_hat x) (K x) ^ p.toReal ∂μ

/-- Definitional unfolding of `lvalidsp`. -/
theorem lvalidsp_def (p : ℝ≥0∞) (μ ν : Measure E) (K_hat : Kernel E E) :
    lvalidsp p μ ν K_hat =
      ⨅ (K : Kernel E E) (_ : IsValidStochasticMap μ ν K),
        ∫⁻ x, wassersteinEDist p (K_hat x) (K x) ^ p.toReal ∂μ := by rfl

/-- Upper bound on `lvalidsp` from any valid stochastic transport `K`. -/
theorem lvalidsp_le_lintegral {p : ℝ≥0∞} {μ ν : Measure E} {K_hat K : Kernel E E}
    (hK : IsValidStochasticMap μ ν K) :
    lvalidsp p μ ν K_hat ≤ ∫⁻ x, wassersteinEDist p (K_hat x) (K x) ^ p.toReal ∂μ :=
  iInf₂_le K hK

/-- Lower bound on `lvalidsp` from a uniform lower bound over valid stochastic transports. -/
theorem le_lvalidsp {p : ℝ≥0∞} {μ ν : Measure E} {K_hat : Kernel E E} {c : ℝ≥0∞}
    (hc : ∀ K : Kernel E E, IsValidStochasticMap μ ν K →
      c ≤ ∫⁻ x, wassersteinEDist p (K_hat x) (K x) ^ p.toReal ∂μ) :
    c ≤ lvalidsp p μ ν K_hat :=
  le_iInf₂ hc

/-- Squared stochastic valid-map projection loss `L^S_valid(K_hat)`. -/
def lvalids (μ ν : Measure E) (K_hat : Kernel E E) : ℝ≥0∞ :=
  lvalidsp 2 μ ν K_hat

/-- Definitional unfolding of `lvalids`. -/
theorem lvalids_def (μ ν : Measure E) (K_hat : Kernel E E) :
    lvalids μ ν K_hat = lvalidsp 2 μ ν K_hat := by rfl

/-- Stochastic valid-map minimax risk `M^S_valid(𝔑)` over all Markov kernel estimators
`K_hat : Kernel ((Fin n → E) × E) E`. -/
def validsminimaxrisk (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E)) : ℝ≥0∞ :=
  ⨅ (K_hat : Kernel ((Fin n → E) × E) E) (_ : IsMarkovKernel K_hat),
    ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
      ∫⁻ y, lvalids μ ν (sliceKernel K_hat y) ∂(iidSampleMeasure n ν)

/-- Definitional unfolding of `validsminimaxrisk`. -/
theorem validsminimaxrisk_def (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E)) :
    validsminimaxrisk n μ 𝔑 =
      ⨅ (K_hat : Kernel ((Fin n → E) × E) E) (_ : IsMarkovKernel K_hat),
        ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
          ∫⁻ y, lvalids μ ν (sliceKernel K_hat y) ∂(iidSampleMeasure n ν) := by rfl

/-- Upper bound on `validsminimaxrisk` from any Markov kernel estimator. -/
theorem validsminimaxrisk_le (n : ℕ) (μ : Measure E) (𝔑 : Set (Measure E))
    (K_hat : Kernel ((Fin n → E) × E) E) [hK : IsMarkovKernel K_hat] :
    validsminimaxrisk n μ 𝔑 ≤
      ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
        ∫⁻ y, lvalids μ ν (sliceKernel K_hat y) ∂(iidSampleMeasure n ν) :=
  iInf₂_le K_hat hK

/-- Lower bound on `validsminimaxrisk` from a uniform lower bound over Markov kernel
estimators. -/
theorem le_validsminimaxrisk {n : ℕ} {μ : Measure E} {𝔑 : Set (Measure E)} {c : ℝ≥0∞}
    (hc : ∀ K_hat : Kernel ((Fin n → E) × E) E, IsMarkovKernel K_hat →
      c ≤ ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
        ∫⁻ y, lvalids μ ν (sliceKernel K_hat y) ∂(iidSampleMeasure n ν)) :
    c ≤ validsminimaxrisk n μ 𝔑 :=
  le_iInf₂ hc

end

end StochasticMaps

end Papers.arxiv_2606_30574

end
