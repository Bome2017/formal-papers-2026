module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Saco, "Fixed-Horizon
   Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
   Propensities", arXiv:2602.15559 (v1), https://arxiv.org/abs/2602.15559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.Probability.CondVar
public import TauCeti.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Definitions, Estimators, and Assumptions for Adaptive AIPW/DML

This module formalizes the core definitions, data and pre-treatment filtrations, doubly robust
AIPW score, cross-fitted estimators, quadratic variations, Wald confidence interval, and
standing assumptions from Section 2 (`sec:model`), Section 3 (`sec:estimation`), and Section 4
(`sec:studentized_clt`) of Gabriel Saco, *Fixed-Horizon Self-Normalized Inference for Adaptive
Experiments via Martingale AIPW/DML with Logged Propensities* (`arXiv:2602.15559v1`).

## Main declarations

* `Papers.«arxiv-2602.15559».dataFiltration`,
  `Papers.«arxiv-2602.15559».preTreatSigma`: data history `ℱ_t` and pre-treatment `𝒢_t`.
* `Papers.«arxiv-2602.15559».drScore`, `Papers.«arxiv-2602.15559».scoredOutcome`,
  `Papers.«arxiv-2602.15559».ateEst`, `Papers.«arxiv-2602.15559».sampleVarEst`,
  `Papers.«arxiv-2602.15559».centeredScore`, `Papers.«arxiv-2602.15559».scoreSum`,
  `Papers.«arxiv-2602.15559».realizedQuadVar`, `Papers.«arxiv-2602.15559».predQuadVar`,
  `Papers.«arxiv-2602.15559».waldSE`, `Papers.«arxiv-2602.15559».inWaldCI`: AIPW/DML score,
  estimator, sample variance, realized/predictable quadratic variations, and Wald interval.
* `Papers.«arxiv-2602.15559».oracleReg`, `Papers.«arxiv-2602.15559».oracleCate`,
  `Papers.«arxiv-2602.15559».condOutcomeVar`: superpopulation regression, CATE, and variance.
* `Papers.«arxiv-2602.15559».IsLoggingIntegrity`, `Papers.«arxiv-2602.15559».IsSUTVA`,
  `Papers.«arxiv-2602.15559».IsIIDArrivals`, `Papers.«arxiv-2602.15559».IsExogenousPropensity`,
  `Papers.«arxiv-2602.15559».IsSeqRandomized`, `Papers.«arxiv-2602.15559».HasOverlap`,
  `Papers.«arxiv-2602.15559».HasOutcomeMoments`, `Papers.«arxiv-2602.15559».IsPredictableNuis`,
  `Papers.«arxiv-2602.15559».HasNuisStability`, `Papers.«arxiv-2602.15559».HasVarGrowth`,
  `Papers.«arxiv-2602.15559».IsVarStabilized`, `Papers.«arxiv-2602.15559».HasL2NuisConsistency`,
  `Papers.«arxiv-2602.15559».HasNontrivialNoise`: formal assumption predicates.
* `Papers.«arxiv-2602.15559».binCount`, `Papers.«arxiv-2602.15559».binAvgTreat`,
  `Papers.«arxiv-2602.15559».binAvgPropensity`: logging-audit calibration diagnostics.

## Source correspondence

Formalizes `manuscript3.tex` (`arXiv:2602.15559v1`):
* `\eqref{eq:Ft}`, `\eqref{eq:Gt}`: `dataRecord`, `dataFiltration`, `preTreatSigma`.
* `\label{def:propensity}` & `\label{ass:logging_integrity}`: `IsExogenousPropensity`,
  `IsLoggingIntegrity`.
* `\label{rem:logging_audit}`: `binCount`, `binAvgTreat`, `binAvgPropensity`,
  `binAvgTreat_sub_binAvgPropensity_eq`.
* `\label{ass:sutva}`, `\eqref{eq:theta0}`: `IsSUTVA`, `targetATE`.
* `\label{ass:iid}`–`\label{ass:nuis_stab}`: `IsIIDArrivals`, `IsSeqRandomized`, `HasOverlap`,
  `HasOutcomeMoments`, `HasNuisStability`.
* `\eqref{eq:phi_def}`, `\label{ass:predictable_nuis}`, `\label{ass:T_det}`,
  `\eqref{eq:phi_hat}`–`\eqref{eq:ci}`, `\eqref{eq:quadratic_variations}`: `drScore`,
  `IsPredictableNuis`, `IsDeterministicScoredSet`, `scoredOutcome`, `ateEst`, `sampleVarEst`,
  `centeredScore`, `scoreSum`, `realizedQuadVar`, `predQuadVar`, `waldSE`, `inWaldCI`.
* `\label{ass:var_growth}`, `\label{ass:stab}`, `\label{ass:l2}`, `\label{ass:noise}`:
  `HasVarGrowth`, `IsVarStabilized`, `HasL2NuisConsistency`, `HasNontrivialNoise`.

## Formalization notes

None for the definitions and assumptions in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_15559

/-! ### Data Filtration and Pre-Treatment Sigma-Field -/

section Filtrations

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳]

/-- The logged unit record `Z_t = (X_t, A_t, Y_t, π_t)`. -/
def dataRecord (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool) (Y pi : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    𝒳 × Bool × ℝ × ℝ :=
  (X t ω, A t ω, Y t ω, pi t ω)

omit [MeasurableSpace 𝒳] in
theorem dataRecord_def (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool) (Y pi : ℕ → Ω → ℝ) :
    dataRecord X A Y pi = fun t ω ↦ (X t ω, A t ω, Y t ω, pi t ω) := by rfl

omit [MeasurableSpace 𝒳] in
@[simp, grind =]
theorem dataRecord_apply (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool) (Y pi : ℕ → Ω → ℝ) (t : ℕ)
    (ω : Ω) :
    dataRecord X A Y pi t ω = (X t ω, A t ω, Y t ω, pi t ω) := by rfl

private lemma measurable_dataRecord {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t)) (t : ℕ) :
    Measurable (dataRecord X A Y pi t) :=
  (hX t).prodMk ((hA t).prodMk ((hY t).prodMk (hpi t)))

/-- The experimental data filtration `ℱ_0 = ⊥`, `ℱ_t = σ(Z_1, ..., Z_t)` for `t ≥ 1`. -/
def dataFiltration (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool) (Y pi : ℕ → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t)) : Filtration ℕ mΩ where
  seq t := if t = 0 then ⊥ else
    ⨆ s ∈ Finset.Icc 1 t, MeasurableSpace.comap (dataRecord X A Y pi s) inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp only [hi, ↓reduceIte, hj]
      exact iSup₂_mono' fun s hs ↦ ⟨s, Finset.Icc_subset_Icc_right hij hs, le_rfl⟩
  le' t := by
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      exact iSup₂_le fun s _ ↦ (measurable_dataRecord hX hA hY hpi s).comap_le

theorem dataFiltration_def (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool) (Y pi : ℕ → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t)) (t : ℕ) :
    dataFiltration X A Y pi hX hA hY hpi t = if t = 0 then ⊥ else
      ⨆ s ∈ Finset.Icc 1 t, MeasurableSpace.comap (dataRecord X A Y pi s) inferInstance := by
  rfl

@[simp]
theorem dataFiltration_zero (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool) (Y pi : ℕ → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t)) :
    dataFiltration X A Y pi hX hA hY hpi 0 = ⊥ := by
  simp [dataFiltration_def]

@[simp]
theorem dataFiltration_succ (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool) (Y pi : ℕ → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t)) (t : ℕ) :
    dataFiltration X A Y pi hX hA hY hpi (t + 1) =
      ⨆ s ∈ Finset.Icc 1 (t + 1),
        MeasurableSpace.comap (dataRecord X A Y pi s) inferInstance := by
  simp [dataFiltration_def]

theorem dataRecord_comap_le_dataFiltration (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool)
    (Y pi : ℕ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t))
    {s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) :
    MeasurableSpace.comap (dataRecord X A Y pi s) inferInstance ≤
      dataFiltration X A Y pi hX hA hY hpi t := by
  have ht0 : t ≠ 0 := by omega
  rw [dataFiltration_def]; simp only [ht0, ↓reduceIte]
  exact le_iSup₂ (f := fun u (_ : u ∈ Finset.Icc 1 t) ↦
    MeasurableSpace.comap (dataRecord X A Y pi u) inferInstance) s (Finset.mem_Icc.mpr ⟨hs1, hst⟩)

theorem measurable_X_dataFiltration (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool)
    (Y pi : ℕ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t))
    {s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) :
    Measurable[dataFiltration X A Y pi hX hA hY hpi t] (X s) :=
  (measurable_fst.comp (comap_measurable (dataRecord X A Y pi s))).mono
    (dataRecord_comap_le_dataFiltration X A Y pi hX hA hY hpi hs1 hst) le_rfl

theorem measurable_A_dataFiltration (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool)
    (Y pi : ℕ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t))
    {s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) :
    Measurable[dataFiltration X A Y pi hX hA hY hpi t] (A s) :=
  ((measurable_fst.comp measurable_snd).comp (comap_measurable (dataRecord X A Y pi s))).mono
    (dataRecord_comap_le_dataFiltration X A Y pi hX hA hY hpi hs1 hst) le_rfl

theorem measurable_Y_dataFiltration (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool)
    (Y pi : ℕ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t))
    {s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) :
    Measurable[dataFiltration X A Y pi hX hA hY hpi t] (Y s) :=
  (((measurable_fst.comp measurable_snd).comp measurable_snd).comp
    (comap_measurable (dataRecord X A Y pi s))).mono
    (dataRecord_comap_le_dataFiltration X A Y pi hX hA hY hpi hs1 hst) le_rfl

theorem measurable_pi_dataFiltration (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool)
    (Y pi : ℕ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t))
    {s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) :
    Measurable[dataFiltration X A Y pi hX hA hY hpi t] (pi s) :=
  (((measurable_snd.comp measurable_snd).comp measurable_snd).comp
    (comap_measurable (dataRecord X A Y pi s))).mono
    (dataRecord_comap_le_dataFiltration X A Y pi hX hA hY hpi hs1 hst) le_rfl

/-- The pre-treatment `σ`-field `𝒢_t = σ(ℱ_{t-1}, X_t, π_t)` immediately before assignment. -/
@[instance_reducible]
def preTreatSigma (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳) (pi : ℕ → Ω → ℝ) (t : ℕ) :
    MeasurableSpace Ω :=
  ℱ (t - 1) ⊔ MeasurableSpace.comap (X t) inferInstance ⊔
    MeasurableSpace.comap (pi t) inferInstance

theorem preTreatSigma_def (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳) (pi : ℕ → Ω → ℝ) (t : ℕ) :
    preTreatSigma ℱ X pi t = ℱ (t - 1) ⊔ MeasurableSpace.comap (X t) inferInstance ⊔
      MeasurableSpace.comap (pi t) inferInstance := by rfl

theorem preTreatSigma_le (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → 𝒳} {pi : ℕ → Ω → ℝ} {t : ℕ}
    (hXt : Measurable (X t)) (hpit : Measurable (pi t)) :
    preTreatSigma ℱ X pi t ≤ mΩ :=
  sup_le (sup_le (ℱ.le (t - 1)) hXt.comap_le) hpit.comap_le

theorem filtration_pred_le_preTreatSigma (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳)
    (pi : ℕ → Ω → ℝ) (t : ℕ) : ℱ (t - 1) ≤ preTreatSigma ℱ X pi t :=
  le_sup_left.trans le_sup_left

theorem comap_X_le_preTreatSigma (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳)
    (pi : ℕ → Ω → ℝ) (t : ℕ) :
    MeasurableSpace.comap (X t) inferInstance ≤ preTreatSigma ℱ X pi t :=
  le_sup_right.trans le_sup_left

theorem comap_pi_le_preTreatSigma (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳)
    (pi : ℕ → Ω → ℝ) (t : ℕ) :
    MeasurableSpace.comap (pi t) inferInstance ≤ preTreatSigma ℱ X pi t :=
  le_sup_right

theorem preTreatSigma_le_dataFiltration (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool) (Y pi : ℕ → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t)) {t : ℕ} (ht : 1 ≤ t) :
    preTreatSigma (dataFiltration X A Y pi hX hA hY hpi) X pi t ≤
      dataFiltration X A Y pi hX hA hY hpi t := by
  refine sup_le (sup_le ((dataFiltration X A Y pi hX hA hY hpi).mono (Nat.sub_le t 1)) ?_) ?_
  · exact (measurable_X_dataFiltration X A Y pi hX hA hY hpi ht le_rfl).comap_le
  · exact (measurable_pi_dataFiltration X A Y pi hX hA hY hpi ht le_rfl).comap_le

end Filtrations

/-! ### Doubly Robust Score, Estimators, and Quadratic Variations -/

section Estimators

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω}

/-- Real-valued treatment indicator `1_{A = true}`. -/
noncomputable def trtIndReal (A : Ω → Bool) (ω : Ω) : ℝ :=
  {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω

theorem trtIndReal_def (A : Ω → Bool) :
    trtIndReal A = {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem trtIndReal_apply (A : Ω → Bool) (ω : Ω) :
    trtIndReal A ω = {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω := by rfl

theorem trtIndReal_eq_true {A : Ω → Bool} {ω : Ω} (h : A ω = true) :
    trtIndReal A ω = 1 := by
  simp [trtIndReal_apply, h]

theorem trtIndReal_eq_false {A : Ω → Bool} {ω : Ω} (h : A ω = false) :
    trtIndReal A ω = 0 := by
  simp [trtIndReal_apply, h]

theorem one_sub_trtIndReal (A : Ω → Bool) (ω : Ω) :
    1 - trtIndReal A ω = {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  cases h : A ω <;> simp [h]

/-- The AIPW / doubly robust score `φ_t(m, π)` for binary treatment and regression pair `(m₀, m₁)`.
-/
noncomputable def drScore (A : Ω → Bool) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (m0 m1 : Ω → 𝒳 → ℝ) (pi : Ω → ℝ) (ω : Ω) : ℝ :=
  {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / pi ω * (Y ω - m1 ω (X ω)) -
    {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω / (1 - pi ω) * (Y ω - m0 ω (X ω)) +
    m1 ω (X ω) - m0 ω (X ω)

theorem drScore_def (A : Ω → Bool) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (m0 m1 : Ω → 𝒳 → ℝ) (pi : Ω → ℝ) :
    drScore A X Y m0 m1 pi = fun ω ↦
      {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / pi ω * (Y ω - m1 ω (X ω)) -
        {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω / (1 - pi ω) * (Y ω - m0 ω (X ω)) +
        m1 ω (X ω) - m0 ω (X ω) := by rfl

@[simp, grind =]
theorem drScore_apply (A : Ω → Bool) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (m0 m1 : Ω → 𝒳 → ℝ) (pi : Ω → ℝ) (ω : Ω) :
    drScore A X Y m0 m1 pi ω =
      {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / pi ω * (Y ω - m1 ω (X ω)) -
        {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω / (1 - pi ω) * (Y ω - m0 ω (X ω)) +
        m1 ω (X ω) - m0 ω (X ω) := by rfl

/-- The cross-fitted pseudo-outcome `φ̂_t = φ_t(m̂_{t-1}, π_t)` at unit `t`. -/
noncomputable def scoredOutcome (A : ℕ → Ω → Bool) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (m0 m1 : ℕ → Ω → 𝒳 → ℝ) (pi : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω

theorem scoredOutcome_def (A : ℕ → Ω → Bool) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (m0 m1 : ℕ → Ω → 𝒳 → ℝ) (pi : ℕ → Ω → ℝ) :
    scoredOutcome A X Y m0 m1 pi = fun t ω ↦
      drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω := by rfl

@[simp, grind =]
theorem scoredOutcome_apply (A : ℕ → Ω → Bool) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (m0 m1 : ℕ → Ω → 𝒳 → ℝ) (pi : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    scoredOutcome A X Y m0 m1 pi t ω =
      drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω := by rfl

/-- The predictable AIPW/DML ATE estimator `θ̂ = (1 / |𝒯|) ∑_{t ∈ 𝒯} φ̂_t`. -/
noncomputable def ateEst (Tset : Finset ℕ) (φ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (Tset.card : ℝ)⁻¹ * ∑ t ∈ Tset, φ t ω

theorem ateEst_def (Tset : Finset ℕ) (φ : ℕ → Ω → ℝ) :
    ateEst Tset φ = fun ω ↦ (Tset.card : ℝ)⁻¹ * ∑ t ∈ Tset, φ t ω := by rfl

@[simp, grind =]
theorem ateEst_apply (Tset : Finset ℕ) (φ : ℕ → Ω → ℝ) (ω : Ω) :
    ateEst Tset φ ω = (Tset.card : ℝ)⁻¹ * ∑ t ∈ Tset, φ t ω := by rfl

/-- The sample variance estimator `V̂ = (|𝒯| - 1)⁻¹ ∑_{t ∈ 𝒯} (φ̂_t - θ̂)^2`. -/
noncomputable def sampleVarEst (Tset : Finset ℕ) (φ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ((Tset.card : ℝ) - 1)⁻¹ * ∑ t ∈ Tset, (φ t ω - ateEst Tset φ ω) ^ 2

theorem sampleVarEst_def (Tset : Finset ℕ) (φ : ℕ → Ω → ℝ) :
    sampleVarEst Tset φ = fun ω ↦
      ((Tset.card : ℝ) - 1)⁻¹ * ∑ t ∈ Tset, (φ t ω - ateEst Tset φ ω) ^ 2 := by rfl

@[simp, grind =]
theorem sampleVarEst_apply (Tset : Finset ℕ) (φ : ℕ → Ω → ℝ) (ω : Ω) :
    sampleVarEst Tset φ ω =
      ((Tset.card : ℝ) - 1)⁻¹ * ∑ t ∈ Tset, (φ t ω - ateEst Tset φ ω) ^ 2 := by rfl

/-- Centered score increment `ξ_t = φ̂_t - θ_0`. -/
def centeredScore (φ : ℕ → Ω → ℝ) (θ0 : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  φ t ω - θ0

theorem centeredScore_def (φ : ℕ → Ω → ℝ) (θ0 : ℝ) :
    centeredScore φ θ0 = fun t ω ↦ φ t ω - θ0 := by rfl

@[simp, grind =]
theorem centeredScore_apply (φ : ℕ → Ω → ℝ) (θ0 : ℝ) (t : ℕ) (ω : Ω) :
    centeredScore φ θ0 t ω = φ t ω - θ0 := by rfl

/-- Score partial sum `S_𝒯 = ∑_{t ∈ 𝒯} ξ_t`. -/
def scoreSum (Tset : Finset ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ t ∈ Tset, ξ t ω

theorem scoreSum_def (Tset : Finset ℕ) (ξ : ℕ → Ω → ℝ) :
    scoreSum Tset ξ = fun ω ↦ ∑ t ∈ Tset, ξ t ω := by rfl

@[simp, grind =]
theorem scoreSum_apply (Tset : Finset ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    scoreSum Tset ξ ω = ∑ t ∈ Tset, ξ t ω := by rfl

/-- Realized quadratic variation `Q_𝒯 = ∑_{t ∈ 𝒯} ξ_t^2`. -/
def realizedQuadVar (Tset : Finset ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ t ∈ Tset, ξ t ω ^ 2

theorem realizedQuadVar_def (Tset : Finset ℕ) (ξ : ℕ → Ω → ℝ) :
    realizedQuadVar Tset ξ = fun ω ↦ ∑ t ∈ Tset, ξ t ω ^ 2 := by rfl

@[simp, grind =]
theorem realizedQuadVar_apply (Tset : Finset ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    realizedQuadVar Tset ξ ω = ∑ t ∈ Tset, ξ t ω ^ 2 := by rfl

/-- Predictable quadratic variation `V_𝒯^2 = ∑_{t ∈ 𝒯} E[ξ_t^2 | ℱ_{t-1}]`. -/
noncomputable def predQuadVar (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Tset : Finset ℕ)
    (ξ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ t ∈ Tset, (P[fun ω' ↦ ξ t ω' ^ 2 | ℱ (t - 1)]) ω

theorem predQuadVar_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Tset : Finset ℕ)
    (ξ : ℕ → Ω → ℝ) :
    predQuadVar ℱ P Tset ξ = fun ω ↦
      ∑ t ∈ Tset, (P[fun ω' ↦ ξ t ω' ^ 2 | ℱ (t - 1)]) ω := by rfl

@[simp, grind =]
theorem predQuadVar_apply (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Tset : Finset ℕ)
    (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    predQuadVar ℱ P Tset ξ ω =
      ∑ t ∈ Tset, (P[fun ω' ↦ ξ t ω' ^ 2 | ℱ (t - 1)]) ω := by rfl

/-- Wald standard error `SÊ = √(V̂ / |𝒯|)`. -/
noncomputable def waldSE (Tset : Finset ℕ) (Vhat : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (Vhat ω / (Tset.card : ℝ))

theorem waldSE_def (Tset : Finset ℕ) (Vhat : Ω → ℝ) :
    waldSE Tset Vhat = fun ω ↦ Real.sqrt (Vhat ω / (Tset.card : ℝ)) := by rfl

@[simp, grind =]
theorem waldSE_apply (Tset : Finset ℕ) (Vhat : Ω → ℝ) (ω : Ω) :
    waldSE Tset Vhat ω = Real.sqrt (Vhat ω / (Tset.card : ℝ)) := by rfl

/-- Membership of `θ_0` in the Wald confidence interval `[θ̂ ± z · SÊ]`. -/
def inWaldCI (Tset : Finset ℕ) (θhat Vhat : Ω → ℝ) (z θ0 : ℝ) (ω : Ω) : Prop :=
  |θhat ω - θ0| ≤ z * waldSE Tset Vhat ω

theorem inWaldCI_def (Tset : Finset ℕ) (θhat Vhat : Ω → ℝ) (z θ0 : ℝ) :
    inWaldCI Tset θhat Vhat z θ0 = fun ω ↦
      |θhat ω - θ0| ≤ z * waldSE Tset Vhat ω := by rfl

@[simp, grind =]
theorem inWaldCI_iff (Tset : Finset ℕ) (θhat Vhat : Ω → ℝ) (z θ0 : ℝ) (ω : Ω) :
    inWaldCI Tset θhat Vhat z θ0 ω ↔ |θhat ω - θ0| ≤ z * waldSE Tset Vhat ω := by rfl

end Estimators

/-! ### Superpopulation Target Parameter, Regressions, and Conditional Variances -/

section Superpopulation

variable {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- Superpopulation target ATE `θ_0 = E[Y_1(1) - Y_1(0)]` using the generic superpopulation draw.
-/
noncomputable def targetATE (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω) : ℝ :=
  avgTreatmentEffect (Ypot 1) P

theorem targetATE_def (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω) :
    targetATE Ypot P = avgTreatmentEffect (Ypot 1) P := by rfl

/-- True arm-specific regression `m_a^\star : 𝒳 → ℝ` satisfying
`m_a^\star(X_1(ω)) = E[Y_1(a) | σ(X_1)](ω)`. -/
noncomputable def oracleReg (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (a : Bool) : 𝒳 → ℝ :=
  (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap (X 1) inferInstance)
      (f := Ypot 1 a) (μ := P))).choose

theorem stronglyMeasurable_oracleReg (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (a : Bool) :
    StronglyMeasurable (oracleReg X Ypot P a) :=
  (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap (X 1) inferInstance)
      (f := Ypot 1 a) (μ := P))).choose_spec.1

theorem measurable_oracleReg (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (a : Bool) :
    Measurable (oracleReg X Ypot P a) :=
  (stronglyMeasurable_oracleReg X Ypot P a).measurable

theorem oracleReg_comp_eq (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (a : Bool) :
    P[Ypot 1 a | MeasurableSpace.comap (X 1) inferInstance] =
      fun ω ↦ oracleReg X Ypot P a (X 1 ω) :=
  (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap (X 1) inferInstance)
      (f := Ypot 1 a) (μ := P))).choose_spec.2

/-- Superpopulation CATE `τ(x) = m_1^\star(x) - m_0^\star(x)`. -/
noncomputable def oracleCate (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (x : 𝒳) : ℝ :=
  oracleReg X Ypot P true x - oracleReg X Ypot P false x

theorem oracleCate_def (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω) :
    oracleCate X Ypot P = fun x ↦
      oracleReg X Ypot P true x - oracleReg X Ypot P false x := by rfl

@[simp, grind =]
theorem oracleCate_apply (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (x : 𝒳) :
    oracleCate X Ypot P x = oracleReg X Ypot P true x - oracleReg X Ypot P false x := by rfl

theorem stronglyMeasurable_oracleCate (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) :
    StronglyMeasurable (oracleCate X Ypot P) :=
  (stronglyMeasurable_oracleReg X Ypot P true).sub (stronglyMeasurable_oracleReg X Ypot P false)

/-- Superpopulation conditional arm variance `σ_a^2(x) = Var(Y(a) | X = x)`. -/
noncomputable def condOutcomeVar (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (a : Bool) : 𝒳 → ℝ :=
  (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap (X 1) inferInstance)
      (f := fun ω ↦ (Ypot 1 a ω - oracleReg X Ypot P a (X 1 ω)) ^ 2) (μ := P))).choose

theorem stronglyMeasurable_condOutcomeVar (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (a : Bool) :
    StronglyMeasurable (condOutcomeVar X Ypot P a) :=
  (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap (X 1) inferInstance)
      (f := fun ω ↦ (Ypot 1 a ω - oracleReg X Ypot P a (X 1 ω)) ^ 2) (μ := P))).choose_spec.1

theorem condOutcomeVar_comp_eq (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (a : Bool) :
    P[fun ω ↦ (Ypot 1 a ω - oracleReg X Ypot P a (X 1 ω)) ^ 2 |
        MeasurableSpace.comap (X 1) inferInstance] =
      fun ω ↦ condOutcomeVar X Ypot P a (X 1 ω) :=
  (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap (X 1) inferInstance)
      (f := fun ω ↦ (Ypot 1 a ω - oracleReg X Ypot P a (X 1 ω)) ^ 2) (μ := P))).choose_spec.2

theorem condOutcomeVar_comp_ae_nonneg (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (a : Bool) :
    ∀ᵐ ω ∂P, 0 ≤ condOutcomeVar X Ypot P a (X 1 ω) := by
  have hnn : ∀ᵐ ω ∂P, 0 ≤ P[fun ω' ↦ (Ypot 1 a ω' - oracleReg X Ypot P a (X 1 ω')) ^ 2 |
      MeasurableSpace.comap (X 1) inferInstance] ω :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  simpa only [condOutcomeVar_comp_eq] using hnn

end Superpopulation

/-! ### Assumptions and Diagnostic Audit Quantities -/

section Assumptions

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳]

/-- **Assumption (Logging integrity)**: for each scored `t`, `π_t` is `𝒢_t`-measurable, takes
values in `(0, 1)` a.s., and equals `P(A_t = 1 | 𝒢_t)` a.s. -/
def IsLoggingIntegrity (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool)
    (pi : ℕ → Ω → ℝ) (P : Measure Ω) (Tset : Finset ℕ) : Prop :=
  ∀ t ∈ Tset,
    Measurable[preTreatSigma ℱ X pi t] (pi t) ∧
    (∀ᵐ ω ∂P, 0 < pi t ω ∧ pi t ω < 1) ∧
    propensityScore (A t) (preTreatSigma ℱ X pi t) P =ᵐ[P] pi t

theorem isLoggingIntegrity_def (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool)
    (pi : ℕ → Ω → ℝ) (P : Measure Ω) (Tset : Finset ℕ) :
    IsLoggingIntegrity ℱ X A pi P Tset =
      (∀ t ∈ Tset,
        Measurable[preTreatSigma ℱ X pi t] (pi t) ∧
        (∀ᵐ ω ∂P, 0 < pi t ω ∧ pi t ω < 1) ∧
        propensityScore (A t) (preTreatSigma ℱ X pi t) P =ᵐ[P] pi t) := by rfl

@[simp, grind =]
theorem isLoggingIntegrity_iff (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳) (A : ℕ → Ω → Bool)
    (pi : ℕ → Ω → ℝ) (P : Measure Ω) (Tset : Finset ℕ) :
    IsLoggingIntegrity ℱ X A pi P Tset ↔
      ∀ t ∈ Tset,
        Measurable[preTreatSigma ℱ X pi t] (pi t) ∧
        (∀ᵐ ω ∂P, 0 < pi t ω ∧ pi t ω < 1) ∧
        propensityScore (A t) (preTreatSigma ℱ X pi t) P =ᵐ[P] pi t := by rfl

/-- **Assumption (SUTVA / consistency)**: `Y_t = Y_t(A_t)` a.s. for each scored unit `t`. -/
def IsSUTVA (A : ℕ → Ω → Bool) (Y : ℕ → Ω → ℝ) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (Tset : Finset ℕ) : Prop :=
  ∀ t ∈ Tset, Y t =ᵐ[P] realizedOutcome (A t) (Ypot t)

theorem isSUTVA_def (A : ℕ → Ω → Bool) (Y : ℕ → Ω → ℝ) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (Tset : Finset ℕ) :
    IsSUTVA A Y Ypot P Tset =
      (∀ t ∈ Tset, Y t =ᵐ[P] realizedOutcome (A t) (Ypot t)) := by rfl

@[simp, grind =]
theorem isSUTVA_iff (A : ℕ → Ω → Bool) (Y : ℕ → Ω → ℝ) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (Tset : Finset ℕ) :
    IsSUTVA A Y Ypot P Tset ↔ ∀ t ∈ Tset, Y t =ᵐ[P] realizedOutcome (A t) (Ypot t) := by rfl

/-- **Assumption (Superpopulation arrivals; no selection)**: each `(X_t, Y_t(0), Y_t(1))` is
identically distributed with `(X_1, Y_1(0), Y_1(1))` and independent of past history `ℱ_{t-1}`. -/
def IsIIDArrivals (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (Tset : Finset ℕ) : Prop :=
  ∀ t ∈ Tset,
    IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P ∧
    Indep (MeasurableSpace.comap (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω)) inferInstance)
      (ℱ (t - 1)) P

theorem isIIDArrivals_def (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (Tset : Finset ℕ) :
    IsIIDArrivals ℱ X Ypot P Tset =
      (∀ t ∈ Tset,
        IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
          (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P ∧
        Indep
          (MeasurableSpace.comap (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω)) inferInstance)
          (ℱ (t - 1)) P) := by rfl

@[simp, grind =]
theorem isIIDArrivals_iff (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (Tset : Finset ℕ) :
    IsIIDArrivals ℱ X Ypot P Tset ↔
      ∀ t ∈ Tset,
        IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
          (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P ∧
        Indep
          (MeasurableSpace.comap (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω)) inferInstance)
          (ℱ (t - 1)) P := by rfl

/-- **Exogenous pre-treatment propensity randomization** (Definition `def:propensity`):
conditional on `X_t`, `(Y_t(0), Y_t(1))` is independent of `𝒢_t = σ(ℱ_{t-1}, X_t, π_t)`. -/
def IsExogenousPropensity [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳)
    (Ypot : ℕ → Bool → Ω → ℝ) (pi : ℕ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (Tset : Finset ℕ) : Prop :=
  ∀ t ∈ Tset,
    CondIndep (MeasurableSpace.comap (X t) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance)
      (preTreatSigma ℱ X pi t) (hX t).comap_le P

theorem isExogenousPropensity_def [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (pi : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (hX : ∀ t, Measurable (X t)) (Tset : Finset ℕ) :
    IsExogenousPropensity ℱ X Ypot pi P hX Tset =
      (∀ t ∈ Tset,
        CondIndep (MeasurableSpace.comap (X t) inferInstance)
          (MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance)
          (preTreatSigma ℱ X pi t) (hX t).comap_le P) := by rfl

@[simp, grind =]
theorem isExogenousPropensity_iff [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (pi : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (hX : ∀ t, Measurable (X t)) (Tset : Finset ℕ) :
    IsExogenousPropensity ℱ X Ypot pi P hX Tset ↔
      ∀ t ∈ Tset,
        CondIndep (MeasurableSpace.comap (X t) inferInstance)
          (MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance)
          (preTreatSigma ℱ X pi t) (hX t).comap_le P := by rfl

/-- **Assumption (Sequential randomization / no anticipation)**: `A_t ⟂ᵢ (Y_t(0), Y_t(1)) | 𝒢_t`.
-/
def IsSeqRandomized [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳)
    (A : ℕ → Ω → Bool) (Ypot : ℕ → Bool → Ω → ℝ) (pi : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (hG : ∀ t, preTreatSigma ℱ X pi t ≤ mΩ) (Tset : Finset ℕ) : Prop :=
  ∀ t ∈ Tset,
    IsUnconfounded (A t) (Ypot t false) (Ypot t true) (preTreatSigma ℱ X pi t) (hG t) P

theorem isSeqRandomized_def [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳)
    (A : ℕ → Ω → Bool) (Ypot : ℕ → Bool → Ω → ℝ) (pi : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (hG : ∀ t, preTreatSigma ℱ X pi t ≤ mΩ) (Tset : Finset ℕ) :
    IsSeqRandomized ℱ X A Ypot pi P hG Tset =
      (∀ t ∈ Tset, IsUnconfounded (A t) (Ypot t false) (Ypot t true)
        (preTreatSigma ℱ X pi t) (hG t) P) := by rfl

@[simp, grind =]
theorem isSeqRandomized_iff [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳)
    (A : ℕ → Ω → Bool) (Ypot : ℕ → Bool → Ω → ℝ) (pi : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (hG : ∀ t, preTreatSigma ℱ X pi t ≤ mΩ) (Tset : Finset ℕ) :
    IsSeqRandomized ℱ X A Ypot pi P hG Tset ↔
      ∀ t ∈ Tset, IsUnconfounded (A t) (Ypot t false) (Ypot t true)
        (preTreatSigma ℱ X pi t) (hG t) P := by rfl

/-- **Assumption (Executed overlap on scored units)**: `ε ≤ π_t ≤ 1 - ε` a.s. for `t ∈ 𝒯`. -/
def HasOverlap (pi : ℕ → Ω → ℝ) (P : Measure Ω) (Tset : Finset ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ t ∈ Tset, ∀ᵐ ω ∂P, ε ≤ pi t ω ∧ pi t ω ≤ 1 - ε

theorem hasOverlap_def (pi : ℕ → Ω → ℝ) (P : Measure Ω) (Tset : Finset ℕ) (ε : ℝ) :
    HasOverlap pi P Tset ε =
      (0 < ε ∧ ∀ t ∈ Tset, ∀ᵐ ω ∂P, ε ≤ pi t ω ∧ pi t ω ≤ 1 - ε) := by rfl

@[simp, grind =]
theorem hasOverlap_iff (pi : ℕ → Ω → ℝ) (P : Measure Ω) (Tset : Finset ℕ) (ε : ℝ) :
    HasOverlap pi P Tset ε ↔
      0 < ε ∧ ∀ t ∈ Tset, ∀ᵐ ω ∂P, ε ≤ pi t ω ∧ pi t ω ≤ 1 - ε := by rfl

/-- **Assumption (Moment conditions)**: finite fourth moments `Y(0), Y(1) ∈ L⁴(P)`. -/
def HasOutcomeMoments (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ a : Bool, MemLp (Ypot 1 a) 4 P

theorem hasOutcomeMoments_def (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω) :
    HasOutcomeMoments Ypot P = (∀ a : Bool, MemLp (Ypot 1 a) 4 P) := by rfl

@[simp, grind =]
theorem hasOutcomeMoments_iff (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω) :
    HasOutcomeMoments Ypot P ↔ ∀ a : Bool, MemLp (Ypot 1 a) 4 P := by rfl

/-- **Assumption (Predictable nuisance construction)**: for each `t ∈ 𝒯`, `m_a(t)` is jointly
strongly measurable wrt `(ℱ (t - 1)).prod m𝒳`. -/
def IsPredictableNuis (ℱ : Filtration ℕ mΩ) (m0 m1 : ℕ → Ω → 𝒳 → ℝ) (Tset : Finset ℕ) : Prop :=
  ∀ t ∈ Tset,
    StronglyMeasurable[(ℱ (t - 1)).prod inferInstance] (Function.uncurry (m0 t)) ∧
    StronglyMeasurable[(ℱ (t - 1)).prod inferInstance] (Function.uncurry (m1 t))

theorem isPredictableNuis_def (ℱ : Filtration ℕ mΩ) (m0 m1 : ℕ → Ω → 𝒳 → ℝ)
    (Tset : Finset ℕ) :
    IsPredictableNuis ℱ m0 m1 Tset =
      (∀ t ∈ Tset,
        StronglyMeasurable[(ℱ (t - 1)).prod inferInstance] (Function.uncurry (m0 t)) ∧
        StronglyMeasurable[(ℱ (t - 1)).prod inferInstance] (Function.uncurry (m1 t))) := by rfl

@[simp, grind =]
theorem isPredictableNuis_iff (ℱ : Filtration ℕ mΩ) (m0 m1 : ℕ → Ω → 𝒳 → ℝ)
    (Tset : Finset ℕ) :
    IsPredictableNuis ℱ m0 m1 Tset ↔
      ∀ t ∈ Tset,
        StronglyMeasurable[(ℱ (t - 1)).prod inferInstance] (Function.uncurry (m0 t)) ∧
        StronglyMeasurable[(ℱ (t - 1)).prod inferInstance] (Function.uncurry (m1 t)) := by rfl

/-- **Assumption (Nuisance stability)**: uniform `L⁴` bound
`sup_{n, t ∈ 𝒯_n} E[|m̂_{t-1,a}(X_t)|^4] ≤ C` along a triangular array of horizons `n`. -/
def HasNuisStability {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (Xn : (n : ℕ) → ℕ → Ωs n → 𝒳) (m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ)
    (Pn : (n : ℕ) → Measure (Ωs n)) (Tn : ℕ → Finset ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ n, ∀ t ∈ Tn n,
    (MemLp (fun ω ↦ m0n n t ω (Xn n t ω)) 4 (Pn n) ∧
      ∫ ω, |m0n n t ω (Xn n t ω)| ^ (4 : ℕ) ∂Pn n ≤ C) ∧
    (MemLp (fun ω ↦ m1n n t ω (Xn n t ω)) 4 (Pn n) ∧
      ∫ ω, |m1n n t ω (Xn n t ω)| ^ (4 : ℕ) ∂Pn n ≤ C)

omit [MeasurableSpace 𝒳] in
theorem hasNuisStability_def {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (Xn : (n : ℕ) → ℕ → Ωs n → 𝒳) (m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ)
    (Pn : (n : ℕ) → Measure (Ωs n)) (Tn : ℕ → Finset ℕ) (C : ℝ) :
    HasNuisStability Xn m0n m1n Pn Tn C =
      (0 ≤ C ∧ ∀ n, ∀ t ∈ Tn n,
        (MemLp (fun ω ↦ m0n n t ω (Xn n t ω)) 4 (Pn n) ∧
          ∫ ω, |m0n n t ω (Xn n t ω)| ^ (4 : ℕ) ∂Pn n ≤ C) ∧
        (MemLp (fun ω ↦ m1n n t ω (Xn n t ω)) 4 (Pn n) ∧
          ∫ ω, |m1n n t ω (Xn n t ω)| ^ (4 : ℕ) ∂Pn n ≤ C)) := by rfl

omit [MeasurableSpace 𝒳] in
@[simp, grind =]
theorem hasNuisStability_iff {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (Xn : (n : ℕ) → ℕ → Ωs n → 𝒳) (m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ)
    (Pn : (n : ℕ) → Measure (Ωs n)) (Tn : ℕ → Finset ℕ) (C : ℝ) :
    HasNuisStability Xn m0n m1n Pn Tn C ↔
      0 ≤ C ∧ ∀ n, ∀ t ∈ Tn n,
        (MemLp (fun ω ↦ m0n n t ω (Xn n t ω)) 4 (Pn n) ∧
          ∫ ω, |m0n n t ω (Xn n t ω)| ^ (4 : ℕ) ∂Pn n ≤ C) ∧
        (MemLp (fun ω ↦ m1n n t ω (Xn n t ω)) 4 (Pn n) ∧
          ∫ ω, |m1n n t ω (Xn n t ω)| ^ (4 : ℕ) ∂Pn n ≤ C) := by rfl

/-- **Assumption (Deterministic scored set)**: `𝒯 ⊆ {1, ..., n}` is deterministic. -/
def IsDeterministicScoredSet (Tn : ℕ → Finset ℕ) (hn : ℕ → ℕ) : Prop :=
  ∀ n, Tn n ⊆ Finset.Icc 1 (hn n)

theorem isDeterministicScoredSet_def (Tn : ℕ → Finset ℕ) (hn : ℕ → ℕ) :
    IsDeterministicScoredSet Tn hn = (∀ n, Tn n ⊆ Finset.Icc 1 (hn n)) := by rfl

@[simp, grind =]
theorem isDeterministicScoredSet_iff (Tn : ℕ → Finset ℕ) (hn : ℕ → ℕ) :
    IsDeterministicScoredSet Tn hn ↔ ∀ n, Tn n ⊆ Finset.Icc 1 (hn n) := by rfl

/-- **Assumption (Variance growth / nondegeneracy)**: `|𝒯_n| → ∞` and `P(V_𝒯^2 ≥ v_- |𝒯_n|) → 1`.
-/
def HasVarGrowth {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    (ℱn : (n : ℕ) → Filtration ℕ (mΩs n)) (Pn : (n : ℕ) → Measure (Ωs n))
    (Tn : ℕ → Finset ℕ) (ξn : (n : ℕ) → ℕ → Ωs n → ℝ) (vLow : ℝ) : Prop :=
  0 < vLow ∧ Tendsto (fun n ↦ (Tn n).card) atTop atTop ∧
    Tendsto (fun n ↦ (Pn n).real
      {ω | vLow * ((Tn n).card : ℝ) ≤ predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω}) atTop (𝓝 1)

theorem hasVarGrowth_def {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    (ℱn : (n : ℕ) → Filtration ℕ (mΩs n)) (Pn : (n : ℕ) → Measure (Ωs n))
    (Tn : ℕ → Finset ℕ) (ξn : (n : ℕ) → ℕ → Ωs n → ℝ) (vLow : ℝ) :
    HasVarGrowth ℱn Pn Tn ξn vLow =
      (0 < vLow ∧ Tendsto (fun n ↦ (Tn n).card) atTop atTop ∧
        Tendsto (fun n ↦ (Pn n).real
          {ω | vLow * ((Tn n).card : ℝ) ≤ predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω})
          atTop (𝓝 1)) := by rfl

@[simp, grind =]
theorem hasVarGrowth_iff {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    (ℱn : (n : ℕ) → Filtration ℕ (mΩs n)) (Pn : (n : ℕ) → Measure (Ωs n))
    (Tn : ℕ → Finset ℕ) (ξn : (n : ℕ) → ℕ → Ωs n → ℝ) (vLow : ℝ) :
    HasVarGrowth ℱn Pn Tn ξn vLow ↔
      0 < vLow ∧ Tendsto (fun n ↦ (Tn n).card) atTop atTop ∧
        Tendsto (fun n ↦ (Pn n).real
          {ω | vLow * ((Tn n).card : ℝ) ≤ predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω})
          atTop (𝓝 1) := by rfl

/-- **Assumption (Variance stabilization)**: deterministic limit `V_𝒯^2 / |𝒯_n| →^P V > 0`. -/
def IsVarStabilized {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    (ℱn : (n : ℕ) → Filtration ℕ (mΩs n)) (Pn : (n : ℕ) → Measure (Ωs n))
    (Tn : ℕ → Finset ℕ) (ξn : (n : ℕ) → ℕ → Ωs n → ℝ) (V : ℝ) : Prop :=
  0 < V ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ (Pn n).real
      {ω | ε ≤ |predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω / ((Tn n).card : ℝ) - V|})
      atTop (𝓝 0)

theorem isVarStabilized_def {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    (ℱn : (n : ℕ) → Filtration ℕ (mΩs n)) (Pn : (n : ℕ) → Measure (Ωs n))
    (Tn : ℕ → Finset ℕ) (ξn : (n : ℕ) → ℕ → Ωs n → ℝ) (V : ℝ) :
    IsVarStabilized ℱn Pn Tn ξn V =
      (0 < V ∧ ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (Pn n).real
          {ω | ε ≤ |predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω / ((Tn n).card : ℝ) - V|})
          atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isVarStabilized_iff {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    (ℱn : (n : ℕ) → Filtration ℕ (mΩs n)) (Pn : (n : ℕ) → Measure (Ωs n))
    (Tn : ℕ → Finset ℕ) (ξn : (n : ℕ) → ℕ → Ωs n → ℝ) (V : ℝ) :
    IsVarStabilized ℱn Pn Tn ξn V ↔
      0 < V ∧ ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (Pn n).real
          {ω | ε ≤ |predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω / ((Tn n).card : ℝ) - V|})
          atTop (𝓝 0) := by rfl

/-- **Assumption (`L²` nuisance consistency)**: average MSE of `(m̂_{t-1,a} - m_a^\star)(X_t)`
converges to `0`. -/
def HasL2NuisConsistency {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (Xn : (n : ℕ) → ℕ → Ωs n → 𝒳) (Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ)
    (m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ) (Pn : (n : ℕ) → Measure (Ωs n))
    (Tn : ℕ → Finset ℕ) : Prop :=
  Tendsto (fun n ↦ ((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n,
    ∫ ω, (m0n n t ω (Xn n t ω) - oracleReg (Xn n) (Ypotn n) (Pn n) false (Xn n t ω)) ^ 2
      ∂Pn n) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ ((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n,
    ∫ ω, (m1n n t ω (Xn n t ω) - oracleReg (Xn n) (Ypotn n) (Pn n) true (Xn n t ω)) ^ 2
      ∂Pn n) atTop (𝓝 0)

theorem hasL2NuisConsistency_def {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (Xn : (n : ℕ) → ℕ → Ωs n → 𝒳) (Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ)
    (m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ) (Pn : (n : ℕ) → Measure (Ωs n))
    (Tn : ℕ → Finset ℕ) :
    HasL2NuisConsistency Xn Ypotn m0n m1n Pn Tn =
      (Tendsto (fun n ↦ ((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n,
        ∫ ω, (m0n n t ω (Xn n t ω) - oracleReg (Xn n) (Ypotn n) (Pn n) false (Xn n t ω)) ^ 2
          ∂Pn n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n,
        ∫ ω, (m1n n t ω (Xn n t ω) - oracleReg (Xn n) (Ypotn n) (Pn n) true (Xn n t ω)) ^ 2
          ∂Pn n) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem hasL2NuisConsistency_iff {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (Xn : (n : ℕ) → ℕ → Ωs n → 𝒳) (Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ)
    (m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ) (Pn : (n : ℕ) → Measure (Ωs n))
    (Tn : ℕ → Finset ℕ) :
    HasL2NuisConsistency Xn Ypotn m0n m1n Pn Tn ↔
      Tendsto (fun n ↦ ((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n,
        ∫ ω, (m0n n t ω (Xn n t ω) - oracleReg (Xn n) (Ypotn n) (Pn n) false (Xn n t ω)) ^ 2
          ∂Pn n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n,
        ∫ ω, (m1n n t ω (Xn n t ω) - oracleReg (Xn n) (Ypotn n) (Pn n) true (Xn n t ω)) ^ 2
          ∂Pn n) atTop (𝓝 0) := by rfl

/-- **Assumption (Nontrivial noise)**: `E[σ_1^2(X_1) + σ_0^2(X_1)] ≥ σ_low^2 > 0`. -/
def HasNontrivialNoise (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (sigmaSqLow : ℝ) : Prop :=
  0 < sigmaSqLow ∧
    sigmaSqLow ≤ ∫ ω, (condOutcomeVar X Ypot P true (X 1 ω) +
      condOutcomeVar X Ypot P false (X 1 ω)) ∂P

theorem hasNontrivialNoise_def (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (sigmaSqLow : ℝ) :
    HasNontrivialNoise X Ypot P sigmaSqLow =
      (0 < sigmaSqLow ∧
        sigmaSqLow ≤ ∫ ω, (condOutcomeVar X Ypot P true (X 1 ω) +
          condOutcomeVar X Ypot P false (X 1 ω)) ∂P) := by rfl

@[simp, grind =]
theorem hasNontrivialNoise_iff (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (sigmaSqLow : ℝ) :
    HasNontrivialNoise X Ypot P sigmaSqLow ↔
      0 < sigmaSqLow ∧
        sigmaSqLow ≤ ∫ ω, (condOutcomeVar X Ypot P true (X 1 ω) +
          condOutcomeVar X Ypot P false (X 1 ω)) ∂P := by rfl

/-- Number of observations in propensity bin `B ⊆ ℝ`. -/
noncomputable def binCount (pi : ℕ → Ω → ℝ) (B : Set ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  (@Finset.filter ℕ (fun t ↦ pi t ω ∈ B) (Classical.decPred _) (Finset.Icc 1 n)).card

/-- Empirical treated fraction in propensity bin `B`. -/
noncomputable def binAvgTreat (A : ℕ → Ω → Bool) (pi : ℕ → Ω → ℝ) (B : Set ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ((binCount pi B n ω : ℝ)⁻¹) *
    ∑ t ∈ @Finset.filter ℕ (fun t ↦ pi t ω ∈ B) (Classical.decPred _) (Finset.Icc 1 n),
      trtIndReal (A t) ω

/-- Empirical mean logged propensity in bin `B`. -/
noncomputable def binAvgPropensity (pi : ℕ → Ω → ℝ) (B : Set ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((binCount pi B n ω : ℝ)⁻¹) *
    ∑ t ∈ @Finset.filter ℕ (fun t ↦ pi t ω ∈ B) (Classical.decPred _) (Finset.Icc 1 n),
      pi t ω

/-- Calibration difference `Ā_B - π̄_B` equals the bin average of the MDS `(A_t - π_t)`. -/
theorem binAvgTreat_sub_binAvgPropensity_eq (A : ℕ → Ω → Bool) (pi : ℕ → Ω → ℝ)
    (B : Set ℝ) (n : ℕ) (ω : Ω) :
    binAvgTreat A pi B n ω - binAvgPropensity pi B n ω =
      ((binCount pi B n ω : ℝ)⁻¹) *
        ∑ t ∈ @Finset.filter ℕ (fun t ↦ pi t ω ∈ B) (Classical.decPred _) (Finset.Icc 1 n),
          (trtIndReal (A t) ω - pi t ω) := by
  simp only [binAvgTreat, binAvgPropensity, ← mul_sub, ← Finset.sum_sub_distrib]

end Assumptions

end Papers.arxiv_2602_15559

end
