module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Mendo, "Efficient estimation of
   relative risk, odds ratio and their logarithms for rare events", arXiv:2604.04278 (v2),
   https://arxiv.org/abs/2604.04278, DOI: https://doi.org/10.1007/s44199-026-00191-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04278.OuterEstimator
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.LiminfLimsup
import Papers.arxiv_2604_04278.OuterJointPMF

/-!
# Cramér–Rao Estimation Efficiency Bounds and Rare-Event Limits

For the sequential relative-risk (`rr`), log-relative-risk (`lrr`), odds-ratio (`oddsRat`), and
log-odds-ratio (`lor`) estimators on two independent Bernoulli populations with success
probabilities `p₁, p₂ ∈ (0, 1)`, this module formalizes under standard Lean axioms
(`arXiv:2604.04278v2`):

* strict positivity of the Cramér–Rao pair-sampling efficiency `estimationEfficiency k r p₁ p₂`;
* Theorem 2 (`\label{theo: effic RR LRR OR LOR}`): strict lower bounds on `estimationEfficiency`
  in both `(p₁, p₂)` coordinates and geometric-mean / relative-risk `(φ, θ)` coordinates for all
  four estimator modes, together with invariance with respect to `φ` at equal probabilities
  `p₁ = p₂` (`θ = 1`) for odds ratio and log odds ratio (`Mendo4.tex`, Section 4) and symmetry
  under interchanging `p₁` and `p₂` (`θ ↦ 1 / θ`) for log relative risk and log odds ratio
  (`Mendo4.tex`, Section 4);
* Theorem 3 (`\label{theo: effic RR LRR, indep of RR}`): the `θ`-independent efficiency lower bound
  `rrIndepEffBound k r φ < estimationEfficiency k r p₁ p₂` for `rr` and `lrr`, its rare-event
  limit inferior `(r - μ) / (r + α) ≤ liminf_{φ → 0⁺} η`, and the target-accuracy bound
  `1 / (1 + A (μ + α))` at `r = targetSuccesses k A`;
* Theorem 4 (`\label{theo: effic OR LOR, indep of RR}`): the `θ`-independent efficiency lower bound
  `orIndepEffBound k r ρ < estimationEfficiency k r p₁ p₂` for `oddsRat` and `lor`, its rare-event
  limit inferior `(r - μ) / (r + α) ≤ liminf_{ρ → 0⁺} η`, and the target-accuracy bound
  `1 / (1 + A (μ + α))` at `r = targetSuccesses k A`;
* concrete rare-event non-vacuity witnesses inhabiting all hypotheses simultaneously.

## Main declarations

* `Papers.«arxiv-2604.04278».estimationEfficiency_pos`,
  `Papers.«arxiv-2604.04278».estimationEfficiency_self_eq`,
  `Papers.«arxiv-2604.04278».estimationEfficiency_swap_eq`.
* `Papers.«arxiv-2604.04278».estimationEfficiency_gt_rr`,
  `Papers.«arxiv-2604.04278».estimationEfficiency_gt_rr_reparam`,
  `Papers.«arxiv-2604.04278».estimationEfficiency_gt_or`,
  `Papers.«arxiv-2604.04278».estimationEfficiency_gt_or_reparam`.
* `Papers.«arxiv-2604.04278».estimationEfficiency_gt_rrIndepEffBound`,
  `Papers.«arxiv-2604.04278».liminf_estimationEfficiency_ge_rrIndep`,
  `Papers.«arxiv-2604.04278».liminf_estimationEfficiency_targetSuccesses_ge_rrIndep`.
* `Papers.«arxiv-2604.04278».estimationEfficiency_gt_orIndepEffBound`,
  `Papers.«arxiv-2604.04278».neBot_comap_maxProb_nhdsWithin_zero`,
  `Papers.«arxiv-2604.04278».liminf_estimationEfficiency_ge_orIndep`,
  `Papers.«arxiv-2604.04278».liminf_estimationEfficiency_targetSuccesses_ge_orIndep`.
* `Papers.«arxiv-2604.04278».exists_rareEvent_efficiency_witness`.

## Source correspondence

* `\label{theo: effic RR LRR OR LOR}`, `\label{eq: efic RR LRR}`, `\label{eq: efic OR LOR}`,
  `\label{eq: efic RR}`, `\label{eq: efic RR bis}`, `\label{eq: efic OR}`,
  `\label{eq: efic OR bis}` —
  `Papers.«arxiv-2604.04278».estimationEfficiency_pos`,
  `Papers.«arxiv-2604.04278».estimationEfficiency_gt_rr`,
  `Papers.«arxiv-2604.04278».estimationEfficiency_gt_rr_reparam`,
  `Papers.«arxiv-2604.04278».estimationEfficiency_gt_or`,
  `Papers.«arxiv-2604.04278».estimationEfficiency_gt_or_reparam`.
* `Mendo4.tex`, Section 4 —
  `Papers.arxiv_2604_04278.estimationEfficiency_swap_eq`,
  `Papers.arxiv_2604_04278.estimationEfficiency_self_eq`.
* `\label{theo: effic RR LRR, indep of RR}`, `\label{eq: efic RR LRR, indep of RR}`,
  `\label{eq: efic RR LRR, indep of RR, lim}` —
  `Papers.«arxiv-2604.04278».estimationEfficiency_gt_rrIndepEffBound`,
  `Papers.«arxiv-2604.04278».liminf_estimationEfficiency_ge_rrIndep`,
  `Papers.«arxiv-2604.04278».liminf_estimationEfficiency_targetSuccesses_ge_rrIndep`.
* `\label{theo: effic OR LOR, indep of RR}`, `\label{eq: efic OR LOR, indep of RR}`,
  `\label{eq: efic OR LOR, indep of RR, lim}` —
  `Papers.«arxiv-2604.04278».estimationEfficiency_gt_orIndepEffBound`,
  `Papers.«arxiv-2604.04278».neBot_comap_maxProb_nhdsWithin_zero`,
  `Papers.«arxiv-2604.04278».liminf_estimationEfficiency_ge_orIndep`,
  `Papers.«arxiv-2604.04278».liminf_estimationEfficiency_targetSuccesses_ge_orIndep`.

## Formalization notes

* Although the proof of Theorem 4 in `Mendo4.tex:903` and `Mendo4.tex:930-934`
  (`\label{eq: inf efficm, RR large, OR LOR}`) contains two intermediate-step notes
  (addressed and sharply repaired in `EfficiencyAnalysis.lean` via
  `Papers.arxiv_2604_04278.orMainFactor_one_lt_inv_sub`,
  `Papers.arxiv_2604_04278.exists_orMainFactor_large_lt_inv_sub`,
  `Papers.arxiv_2604_04278.isGLB_orMainFactor_Ici_one`, and
  `Papers.arxiv_2604_04278.orMainFactorSmall_deriv_num_pos_witness`), the theorem statement
  `\label{theo: effic OR LOR, indep of RR}` formalized here holds unconditionally via
  `Papers.arxiv_2604_04278.orMainFactor_ge`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04278

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Positivity and Theorem 2 efficiency lower bounds -/

/-- For `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`, `estimationEfficiency k r p₁ p₂` is strictly positive for
all four estimator modes. -/
theorem estimationEfficiency_pos (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 < estimationEfficiency k r p₁ p₂ := by
  rw [estimationEfficiency_def]
  exact div_pos (cramerRaoPairNumerator_pos k hp₁ hp₂)
    (mul_pos (integral_outerPairs_pos k hr hp₁ hp₂)
      (variance_outerEstimator_pos k hr hp₁ hp₂))

private theorem integral_outerPairs_eq_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
      (((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ + ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁) /
        (p₁ * p₂ * samplingEffFactor k r p₁ p₂) := by
  have hα : k.adjSuccesses ≤ r := k.adjSuccesses_le_one.trans (by omega)
  have hσ_pos : 0 < samplingEffFactor k r p₁ p₂ :=
    lt_of_lt_of_le (by norm_num) (samplingEffFactor_mem_Icc k hr hp₁ hp₂).1
  have hU_pos : 0 < ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) :=
    integral_outerPairs_pos k hr hp₁ hp₂
  have hsum :
      ∫ ω, ((outerU₁ r k.adjSuccesses ω : ℝ) + (outerU₂ r k.adjSuccesses ω : ℝ))
          ∂(outerMeasure k p₁ p₂) =
        2 * (((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ + ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁) /
          (p₁ * p₂) := by
    rw [integral_add ((memLp_outerU₁ k hr hp₁ hp₂).integrable one_le_two)
        ((memLp_outerU₂ k hr hp₁ hp₂).integrable one_le_two),
      integral_outerU₁_rr hk hr hp₁ hp₂, integral_outerU₂_rr hk hr hp₁ hp₂,
      Nat.cast_add, Nat.cast_sub hα]
    field_simp [hp₁.1.ne', hp₂.1.ne']
    ring
  have hsef := samplingEffFactor_def k r p₁ p₂
  rw [hsum] at hsef
  have hmul :
      samplingEffFactor k r p₁ p₂ *
          (2 * ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂)) =
        2 * (((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ + ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁) /
          (p₁ * p₂) := by
    rw [hsef]
    exact div_mul_cancel₀ _ (mul_pos two_pos hU_pos).ne'
  have hmul' :
      (∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂)) *
        (p₁ * p₂) * samplingEffFactor k r p₁ p₂ =
      ((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ + ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁ := by
    have hp12 : p₁ * p₂ ≠ 0 := mul_ne_zero hp₁.1.ne' hp₂.1.ne'
    have hmul2 :
        2 * ((∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂)) *
          (p₁ * p₂) * samplingEffFactor k r p₁ p₂) =
        2 * (((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ + ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁) := by
      calc 2 * ((∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂)) *
            (p₁ * p₂) * samplingEffFactor k r p₁ p₂)
          = (samplingEffFactor k r p₁ p₂ *
              (2 * ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂))) *
              (p₁ * p₂) := by ring
        _ = (2 * (((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ +
              ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁) / (p₁ * p₂)) * (p₁ * p₂) := by rw [hmul]
        _ = 2 * (((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ +
              ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁) := div_mul_cancel₀ _ hp12
    linarith
  field_simp [hp₁.1.ne', hp₂.1.ne', hσ_pos.ne']
  linarith

/-- Theorem 2 (`\label{theo: effic RR LRR OR LOR}`, `\label{eq: efic RR LRR}`) in `(p₁, p₂)`
coordinates: strict lower bound on `estimationEfficiency` for relative-risk and
log-relative-risk estimation. -/
theorem estimationEfficiency_gt_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ((p₂ * (1 - p₁) + p₁ * (1 - p₂)) * ((r : ℝ) - k.mseConst) /
        (((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ + ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁)) *
      (samplingEffFactor k r p₁ p₂ / varianceEffFactor k r (transProb k p₁ p₂)) <
      estimationEfficiency k r p₁ p₂ := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα₀ : (0 : ℝ) ≤ (k.adjSuccesses : ℝ) := Nat.cast_nonneg _
  have hα₁ : (k.adjSuccesses : ℝ) ≤ 1 := by exact_mod_cast k.adjSuccesses_le_one
  have hμ : k.mseConst ≤ 5 / 4 := by cases k <;> norm_num
  have hrm : 0 < (r : ℝ) - k.mseConst := by linarith
  have hrsub : 0 < (r : ℝ) - (k.adjSuccesses : ℝ) := by linarith
  have hradd : 0 < (r : ℝ) + (k.adjSuccesses : ℝ) := by linarith
  have hp₁₀ : 0 < p₁ := hp₁.1
  have hp₂₀ : 0 < p₂ := hp₂.1
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁.2
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂.2
  have hnum_pos : 0 < p₂ * (1 - p₁) + p₁ * (1 - p₂) := by positivity
  have hden_pos :
      0 < ((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ + ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁ := by
    positivity
  have hσ_pos : 0 < samplingEffFactor k r p₁ p₂ :=
    lt_of_lt_of_le (by norm_num) (samplingEffFactor_mem_Icc k hr hp₁ hp₂).1
  have hτ_pos : 0 < varianceEffFactor k r (transProb k p₁ p₂) :=
    varianceEffFactor_pos k hr (transProb_mem_Ioo k hp₁ hp₂)
  have hU_eq := integral_outerPairs_eq_rr hk hr hp₁ hp₂
  have hvar_pos : 0 < variance (outerEstimator k r) (outerMeasure k p₁ p₂) :=
    variance_outerEstimator_pos k hr hp₁ hp₂
  rcases hk with rfl | rfl
  · have hvar_lt :=
      variance_outerEstimator_lt_varianceEffFactor_ratio (Or.inl rfl) hr hp₁ hp₂
    have hζ_pos : 0 < assocParam EstimatorKind.rr p₁ p₂ := by
      rw [assocParam_rr]; exact relativeRisk_pos hp₁ hp₂
    have hζ_sq : 0 < (assocParam EstimatorKind.rr p₁ p₂) ^ 2 := sq_pos_of_pos hζ_pos
    have hcr : cramerRaoPairNumerator EstimatorKind.rr p₁ p₂ =
        (p₂ * (1 - p₁) + p₁ * (1 - p₂)) / (p₁ * p₂) * (assocParam EstimatorKind.rr p₁ p₂) ^ 2 := by
      rw [cramerRaoPairNumerator_rr hp₁ hp₂, assocParam_rr]
      field_simp [hp₁.1.ne', hp₂.1.ne']
      ring
    have hlhs :
        ((p₂ * (1 - p₁) + p₁ * (1 - p₂)) * ((r : ℝ) - EstimatorKind.rr.mseConst) /
            (((r : ℝ) + (EstimatorKind.rr.adjSuccesses : ℝ)) * p₂ +
              ((r : ℝ) - (EstimatorKind.rr.adjSuccesses : ℝ)) * p₁)) *
          (samplingEffFactor EstimatorKind.rr r p₁ p₂ /
            varianceEffFactor EstimatorKind.rr r (transProb EstimatorKind.rr p₁ p₂)) =
        cramerRaoPairNumerator EstimatorKind.rr p₁ p₂ /
          ((∫ ω, (outerPairs r EstimatorKind.rr.adjSuccesses ω : ℝ)
              ∂(outerMeasure EstimatorKind.rr p₁ p₂)) *
            ((assocParam EstimatorKind.rr p₁ p₂) ^ 2 *
              varianceEffFactor EstimatorKind.rr r (transProb EstimatorKind.rr p₁ p₂) /
              ((r : ℝ) - EstimatorKind.rr.mseConst))) := by
      rw [hcr, hU_eq]
      field_simp [hp₁.1.ne', hp₂.1.ne', hden_pos.ne', hσ_pos.ne', hτ_pos.ne', hrm.ne', hζ_sq.ne']
    rw [hlhs, estimationEfficiency_def]
    refine div_lt_div_of_pos_left (cramerRaoPairNumerator_pos EstimatorKind.rr hp₁ hp₂)
      (mul_pos (integral_outerPairs_pos EstimatorKind.rr hr hp₁ hp₂) hvar_pos) ?_
    exact mul_lt_mul_of_pos_left hvar_lt (integral_outerPairs_pos EstimatorKind.rr hr hp₁ hp₂)
  · have hvar_lt :=
      variance_outerEstimator_lt_varianceEffFactor_log (Or.inl rfl) hr hp₁ hp₂
    have hcr : cramerRaoPairNumerator EstimatorKind.lrr p₁ p₂ =
        (p₂ * (1 - p₁) + p₁ * (1 - p₂)) / (p₁ * p₂) := by
      rw [cramerRaoPairNumerator_lrr hp₁ hp₂]
      field_simp [hp₁.1.ne', hp₂.1.ne']
      ring
    have hlhs :
        ((p₂ * (1 - p₁) + p₁ * (1 - p₂)) * ((r : ℝ) - EstimatorKind.lrr.mseConst) /
            (((r : ℝ) + (EstimatorKind.lrr.adjSuccesses : ℝ)) * p₂ +
              ((r : ℝ) - (EstimatorKind.lrr.adjSuccesses : ℝ)) * p₁)) *
          (samplingEffFactor EstimatorKind.lrr r p₁ p₂ /
            varianceEffFactor EstimatorKind.lrr r (transProb EstimatorKind.lrr p₁ p₂)) =
        cramerRaoPairNumerator EstimatorKind.lrr p₁ p₂ /
          ((∫ ω, (outerPairs r EstimatorKind.lrr.adjSuccesses ω : ℝ)
              ∂(outerMeasure EstimatorKind.lrr p₁ p₂)) *
            (varianceEffFactor EstimatorKind.lrr r (transProb EstimatorKind.lrr p₁ p₂) /
              ((r : ℝ) - EstimatorKind.lrr.mseConst))) := by
      rw [hcr, hU_eq]
      field_simp [hp₁.1.ne', hp₂.1.ne', hden_pos.ne', hσ_pos.ne', hτ_pos.ne', hrm.ne']
    rw [hlhs, estimationEfficiency_def]
    refine div_lt_div_of_pos_left (cramerRaoPairNumerator_pos EstimatorKind.lrr hp₁ hp₂)
      (mul_pos (integral_outerPairs_pos EstimatorKind.lrr hr hp₁ hp₂) hvar_pos) ?_
    exact mul_lt_mul_of_pos_left hvar_lt (integral_outerPairs_pos EstimatorKind.lrr hr hp₁ hp₂)

/-- Theorem 2 (`\label{theo: effic RR LRR OR LOR}`, `\label{eq: efic RR LRR}`) in `(φ, θ)`
coordinates: strict lower bound on `estimationEfficiency` for relative-risk and
log-relative-risk estimation. -/
theorem estimationEfficiency_gt_rr_reparam {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ((1 / Real.sqrt (relativeRisk p₁ p₂) + Real.sqrt (relativeRisk p₁ p₂) -
          2 * geomMeanProb p₁ p₂) * ((r : ℝ) - k.mseConst) /
        (((r : ℝ) + (k.adjSuccesses : ℝ)) / Real.sqrt (relativeRisk p₁ p₂) +
          ((r : ℝ) - (k.adjSuccesses : ℝ)) * Real.sqrt (relativeRisk p₁ p₂))) *
      (samplingEffFactor k r p₁ p₂ / varianceEffFactor k r (transProb k p₁ p₂)) <
      estimationEfficiency k r p₁ p₂ := by
  rw [← rrEffBoundFactor_reparam hp₁ hp₂ r (k.adjSuccesses : ℝ) k.mseConst]
  exact estimationEfficiency_gt_rr hk hr hp₁ hp₂

/-- Theorem 2 (`\label{theo: effic RR LRR OR LOR}`, `\label{eq: efic OR LOR}`) in `(p₁, p₂)`
coordinates: strict lower bound on `estimationEfficiency` for odds-ratio and
log-odds-ratio estimation. -/
theorem estimationEfficiency_gt_or {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ((p₁ * (1 - p₁) + p₂ * (1 - p₂)) * ((r : ℝ) - k.mseConst) /
        (((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ * (1 - p₁) +
          ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁ * (1 - p₂))) *
      (1 / varianceEffFactor k r (transProb k p₁ p₂)) <
      estimationEfficiency k r p₁ p₂ := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα₀ : (0 : ℝ) ≤ (k.adjSuccesses : ℝ) := Nat.cast_nonneg _
  have hα₁ : (k.adjSuccesses : ℝ) ≤ 1 := by exact_mod_cast k.adjSuccesses_le_one
  have hα_le : k.adjSuccesses ≤ r := k.adjSuccesses_le_one.trans (by omega)
  have hμ : k.mseConst ≤ 5 / 4 := by cases k <;> norm_num
  have hrm : 0 < (r : ℝ) - k.mseConst := by linarith
  have hrsub : 0 < (r : ℝ) - (k.adjSuccesses : ℝ) := by linarith
  have hradd : 0 < (r : ℝ) + (k.adjSuccesses : ℝ) := by linarith
  have hp₁₀ : 0 < p₁ := hp₁.1
  have hp₂₀ : 0 < p₂ := hp₂.1
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁.2
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂.2
  have hden_pos :
      0 < ((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ * (1 - p₁) +
        ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁ * (1 - p₂) := by
    positivity
  have hτ_pos : 0 < varianceEffFactor k r (transProb k p₁ p₂) :=
    varianceEffFactor_pos k hr (transProb_mem_Ioo k hp₁ hp₂)
  have hU_eq :
      ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
        (((r : ℝ) + (k.adjSuccesses : ℝ)) * p₂ * (1 - p₁) +
          ((r : ℝ) - (k.adjSuccesses : ℝ)) * p₁ * (1 - p₂)) /
          (p₁ * (1 - p₂) * (p₂ * (1 - p₁))) := by
    rw [integral_outerPairs_or hk hr hp₁ hp₂, Nat.cast_add, Nat.cast_sub hα_le]
    field_simp [hp₁.1.ne', hp₂.1.ne', h1p₁.ne', h1p₂.ne']
  have hvar_pos : 0 < variance (outerEstimator k r) (outerMeasure k p₁ p₂) :=
    variance_outerEstimator_pos k hr hp₁ hp₂
  rcases hk with rfl | rfl
  · have hvar_lt :=
      variance_outerEstimator_lt_varianceEffFactor_ratio (Or.inr rfl) hr hp₁ hp₂
    have hζ_pos : 0 < assocParam EstimatorKind.oddsRat p₁ p₂ := by
      rw [assocParam_oddsRat]; exact oddsRatio_pos hp₁ hp₂
    have hζ_sq : 0 < (assocParam EstimatorKind.oddsRat p₁ p₂) ^ 2 := sq_pos_of_pos hζ_pos
    have hcr : cramerRaoPairNumerator EstimatorKind.oddsRat p₁ p₂ =
        (p₁ * (1 - p₁) + p₂ * (1 - p₂)) / (p₁ * (1 - p₂) * (p₂ * (1 - p₁))) *
          (assocParam EstimatorKind.oddsRat p₁ p₂) ^ 2 := by
      rw [cramerRaoPairNumerator_oddsRat hp₁ hp₂, assocParam_oddsRat]
      field_simp [hp₁.1.ne', hp₂.1.ne', h1p₁.ne', h1p₂.ne']
      ring
    have hlhs :
        ((p₁ * (1 - p₁) + p₂ * (1 - p₂)) * ((r : ℝ) - EstimatorKind.oddsRat.mseConst) /
            (((r : ℝ) + (EstimatorKind.oddsRat.adjSuccesses : ℝ)) * p₂ * (1 - p₁) +
              ((r : ℝ) - (EstimatorKind.oddsRat.adjSuccesses : ℝ)) * p₁ * (1 - p₂))) *
          (1 / varianceEffFactor EstimatorKind.oddsRat r
            (transProb EstimatorKind.oddsRat p₁ p₂)) =
        cramerRaoPairNumerator EstimatorKind.oddsRat p₁ p₂ /
          ((∫ ω, (outerPairs r EstimatorKind.oddsRat.adjSuccesses ω : ℝ)
              ∂(outerMeasure EstimatorKind.oddsRat p₁ p₂)) *
            ((assocParam EstimatorKind.oddsRat p₁ p₂) ^ 2 *
              varianceEffFactor EstimatorKind.oddsRat r
                (transProb EstimatorKind.oddsRat p₁ p₂) /
              ((r : ℝ) - EstimatorKind.oddsRat.mseConst))) := by
      rw [hcr, hU_eq]
      field_simp [hp₁.1.ne', hp₂.1.ne', h1p₁.ne', h1p₂.ne', hden_pos.ne', hτ_pos.ne', hrm.ne',
        hζ_sq.ne']
    rw [hlhs, estimationEfficiency_def]
    refine div_lt_div_of_pos_left (cramerRaoPairNumerator_pos EstimatorKind.oddsRat hp₁ hp₂)
      (mul_pos (integral_outerPairs_pos EstimatorKind.oddsRat hr hp₁ hp₂) hvar_pos) ?_
    exact mul_lt_mul_of_pos_left hvar_lt
      (integral_outerPairs_pos EstimatorKind.oddsRat hr hp₁ hp₂)
  · have hvar_lt :=
      variance_outerEstimator_lt_varianceEffFactor_log (Or.inr rfl) hr hp₁ hp₂
    have hcr : cramerRaoPairNumerator EstimatorKind.lor p₁ p₂ =
        (p₁ * (1 - p₁) + p₂ * (1 - p₂)) / (p₁ * (1 - p₂) * (p₂ * (1 - p₁))) := by
      rw [cramerRaoPairNumerator_lor hp₁ hp₂]
      field_simp [hp₁.1.ne', hp₂.1.ne', h1p₁.ne', h1p₂.ne']
      ring
    have hlhs :
        ((p₁ * (1 - p₁) + p₂ * (1 - p₂)) * ((r : ℝ) - EstimatorKind.lor.mseConst) /
            (((r : ℝ) + (EstimatorKind.lor.adjSuccesses : ℝ)) * p₂ * (1 - p₁) +
              ((r : ℝ) - (EstimatorKind.lor.adjSuccesses : ℝ)) * p₁ * (1 - p₂))) *
          (1 / varianceEffFactor EstimatorKind.lor r (transProb EstimatorKind.lor p₁ p₂)) =
        cramerRaoPairNumerator EstimatorKind.lor p₁ p₂ /
          ((∫ ω, (outerPairs r EstimatorKind.lor.adjSuccesses ω : ℝ)
              ∂(outerMeasure EstimatorKind.lor p₁ p₂)) *
            (varianceEffFactor EstimatorKind.lor r (transProb EstimatorKind.lor p₁ p₂) /
              ((r : ℝ) - EstimatorKind.lor.mseConst))) := by
      rw [hcr, hU_eq]
      field_simp [hp₁.1.ne', hp₂.1.ne', h1p₁.ne', h1p₂.ne', hden_pos.ne', hτ_pos.ne', hrm.ne']
    rw [hlhs, estimationEfficiency_def]
    refine div_lt_div_of_pos_left (cramerRaoPairNumerator_pos EstimatorKind.lor hp₁ hp₂)
      (mul_pos (integral_outerPairs_pos EstimatorKind.lor hr hp₁ hp₂) hvar_pos) ?_
    exact mul_lt_mul_of_pos_left hvar_lt (integral_outerPairs_pos EstimatorKind.lor hr hp₁ hp₂)

/-- Theorem 2 (`\label{theo: effic RR LRR OR LOR}`, `\label{eq: efic OR LOR}`) in `(φ, θ)`
coordinates: strict lower bound on `estimationEfficiency` for odds-ratio and
log-odds-ratio estimation. -/
theorem estimationEfficiency_gt_or_reparam {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ((1 / Real.sqrt (relativeRisk p₁ p₂) + Real.sqrt (relativeRisk p₁ p₂) -
          geomMeanProb p₁ p₂ * (1 / relativeRisk p₁ p₂ + relativeRisk p₁ p₂)) *
        ((r : ℝ) - k.mseConst) /
        (((r : ℝ) + (k.adjSuccesses : ℝ)) *
            (1 / Real.sqrt (relativeRisk p₁ p₂) - geomMeanProb p₁ p₂) +
          ((r : ℝ) - (k.adjSuccesses : ℝ)) *
            (Real.sqrt (relativeRisk p₁ p₂) - geomMeanProb p₁ p₂))) *
      (1 / varianceEffFactor k r (transProb k p₁ p₂)) <
      estimationEfficiency k r p₁ p₂ := by
  rw [← orEffBoundFactor_reparam hp₁ hp₂ r (k.adjSuccesses : ℝ) k.mseConst]
  exact estimationEfficiency_gt_or hk hr hp₁ hp₂

private lemma cramerRaoPairNumerator_self_le_integral_outerPairs_rr {k : EstimatorKind}
    (hk : k = .rr ∨ k = .lrr) {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    cramerRaoPairNumerator k x x ≤
      ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα_le : k.adjSuccesses ≤ r := k.adjSuccesses_le_one.trans (by omega)
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hcr : cramerRaoPairNumerator k x x ≤ 2 / x := by
    rcases hk with rfl | rfl
    · rw [cramerRaoPairNumerator_rr hx hx, relativeRisk_apply, div_self hx0.ne', one_pow,
        mul_one]
      linarith [show 1 / x + 1 / x = 2 / x by ring]
    · rw [cramerRaoPairNumerator_lrr hx hx]
      linarith [show 1 / x + 1 / x = 2 / x by ring]
  have hsum_le :
      ∫ ω, ((outerU₁ r k.adjSuccesses ω : ℝ) + (outerU₂ r k.adjSuccesses ω : ℝ))
        ∂(outerMeasure k x x) ≤
      2 * ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x) := by
    rw [← integral_const_mul]
    refine integral_mono
      (((memLp_outerU₁ k hr hx hx).integrable one_le_two).add
        ((memLp_outerU₂ k hr hx hx).integrable one_le_two))
      (((memLp_outerPairs k hr hx hx).integrable one_le_two).const_mul 2) fun ω ↦ ?_
    rw [outerPairs_def, Nat.cast_max]
    linarith [le_max_left (outerU₁ r k.adjSuccesses ω : ℝ) (outerU₂ r k.adjSuccesses ω : ℝ),
      le_max_right (outerU₁ r k.adjSuccesses ω : ℝ) (outerU₂ r k.adjSuccesses ω : ℝ)]
  have hsum_eq :
      ∫ ω, ((outerU₁ r k.adjSuccesses ω : ℝ) + (outerU₂ r k.adjSuccesses ω : ℝ))
        ∂(outerMeasure k x x) = 4 * (r : ℝ) / x := by
    rw [integral_add ((memLp_outerU₁ k hr hx hx).integrable one_le_two)
        ((memLp_outerU₂ k hr hx hx).integrable one_le_two),
      integral_outerU₁_rr hk hr hx hx, integral_outerU₂_rr hk hr hx hx,
      Nat.cast_add, Nat.cast_sub hα_le]
    field_simp [hx0.ne']
    ring
  rw [hsum_eq] at hsum_le
  have hU_ge : 2 * (r : ℝ) / x ≤
      ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x) := by
    linarith [show 4 * (r : ℝ) / x = 2 * (2 * (r : ℝ) / x) by ring]
  have h2_le : 2 / x ≤ 2 * (r : ℝ) / x := div_le_div_of_nonneg_right (by linarith) hx0.le
  exact hcr.trans (h2_le.trans hU_ge)

private lemma cramerRaoPairNumerator_self_le_integral_outerPairs_or {k : EstimatorKind}
    (hk : k = .oddsRat ∨ k = .lor) {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    cramerRaoPairNumerator k x x ≤
      ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα_le : k.adjSuccesses ≤ r := k.adjSuccesses_le_one.trans (by omega)
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hcr : cramerRaoPairNumerator k x x = 2 / (x * (1 - x)) := by
    rcases hk with rfl | rfl
    · rw [cramerRaoPairNumerator_oddsRat hx hx, oddsRatio_apply,
        div_self (mul_pos hx0 hx1).ne', one_pow, mul_one]
      field_simp [hx0.ne', hx1.ne']; ring
    · rw [cramerRaoPairNumerator_lor hx hx]
      field_simp [hx0.ne', hx1.ne']; ring
  have hU_eq :
      ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x) =
        2 * (r : ℝ) / (x * (1 - x)) := by
    rw [integral_outerPairs_or hk hr hx hx, Nat.cast_add, Nat.cast_sub hα_le]
    field_simp [hx0.ne', hx1.ne']; ring
  rw [hcr, hU_eq]
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hx0 hx1).le

private lemma estimationEfficiency_self_le (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    estimationEfficiency k r x x ≤ (r : ℝ) + 1 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hU_pos : 0 < ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x) :=
    integral_outerPairs_pos k hr hx hx
  have hvar_pos : 0 < variance (outerEstimator k r) (outerMeasure k x x) :=
    variance_outerEstimator_pos k hr hx hx
  have hvar_ge : 1 / ((r : ℝ) + 1) ≤ variance (outerEstimator k r) (outerMeasure k x x) := by
    cases k with
    | rr =>
      have h := variance_outerEstimator_ge_ratio (Or.inl rfl) hr hx hx
      have hζ : assocParam EstimatorKind.rr x x = 1 := by
        rw [assocParam_rr, relativeRisk_apply, div_self hx0.ne']
      rwa [hζ, one_pow] at h
    | oddsRat =>
      have h := variance_outerEstimator_ge_ratio (Or.inr rfl) hr hx hx
      have hζ : assocParam EstimatorKind.oddsRat x x = 1 := by
        rw [assocParam_oddsRat, oddsRatio_apply, div_self (mul_pos hx0 hx1).ne']
      rwa [hζ, one_pow] at h
    | lrr =>
      exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans
        (variance_outerEstimator_ge_log (Or.inl rfl) hr hx hx)
    | lor =>
      exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans
        (variance_outerEstimator_ge_log (Or.inr rfl) hr hx hx)
  have hcr_le_U : cramerRaoPairNumerator k x x ≤
      ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x) := by
    cases k with
    | rr => exact cramerRaoPairNumerator_self_le_integral_outerPairs_rr (Or.inl rfl) hr hx
    | lrr => exact cramerRaoPairNumerator_self_le_integral_outerPairs_rr (Or.inr rfl) hr hx
    | oddsRat => exact cramerRaoPairNumerator_self_le_integral_outerPairs_or (Or.inl rfl) hr hx
    | lor => exact cramerRaoPairNumerator_self_le_integral_outerPairs_or (Or.inr rfl) hr hx
  have hprod : cramerRaoPairNumerator k x x / ((r : ℝ) + 1) ≤
      (∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x)) *
        variance (outerEstimator k r) (outerMeasure k x x) := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul hcr_le_U hvar_ge (by positivity) hU_pos.le
  rw [estimationEfficiency_def, div_le_iff₀ (mul_pos hU_pos hvar_pos)]
  rwa [div_le_iff₀' (by linarith : (0 : ℝ) < (r : ℝ) + 1)] at hprod

private lemma isCoboundedUnder_ge_estimationEfficiency {L : Filter (ℝ × ℝ)}
    (hL : Filter.map (fun x : ℝ ↦ (x, x)) (𝓝[Ioo (0 : ℝ) 1] 0) ≤ L)
    (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) :
    Filter.IsCoboundedUnder (fun x1 x2 ↦ x2 ≤ x1) L
      (fun p : ℝ × ℝ ↦ estimationEfficiency k r p.1 p.2) := by
  refine ⟨(r : ℝ) + 1, fun a ha ↦ ?_⟩
  have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ioo (zero_ne_one' ℝ)]; exact ⟨le_rfl, zero_le_one⟩
  have ha' : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] 0, a ≤ estimationEfficiency k r x x :=
    Filter.eventually_map.mp (ha.filter_mono hL)
  rcases (ha'.and self_mem_nhdsWithin).exists with ⟨x, hax, hx⟩
  exact hax.trans (estimationEfficiency_self_le k hr hx)

private lemma map_diag_le_comap_geomMeanProb :
    Filter.map (fun x : ℝ ↦ (x, x)) (𝓝[Ioo (0 : ℝ) 1] 0) ≤
      Filter.comap (fun p : ℝ × ℝ ↦ geomMeanProb p.1 p.2) (𝓝[>] 0) ⊓
        𝓟 (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rw [le_inf_iff, Filter.map_le_iff_le_comap, Filter.comap_comap, Filter.map_le_iff_le_comap,
    Filter.comap_principal, Filter.le_principal_iff, ← Filter.tendsto_iff_comap]
  refine ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ ⟨hx, hx⟩⟩
  change Filter.Tendsto (fun x : ℝ ↦ geomMeanProb x x) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[>] 0)
  have hid : Filter.Tendsto (id : ℝ → ℝ) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_mono_right (fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1) tendsto_id
  refine hid.congr' (eventuallyEq_nhdsWithin_of_eqOn fun x hx ↦ ?_)
  dsimp; rw [geomMeanProb_apply, ← sq, Real.sqrt_sq hx.1.le]

private lemma map_diag_le_comap_maxProb :
    Filter.map (fun x : ℝ ↦ (x, x)) (𝓝[Ioo (0 : ℝ) 1] 0) ≤
      Filter.comap (fun p : ℝ × ℝ ↦ maxProb p.1 p.2) (𝓝[>] 0) ⊓
        𝓟 (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rw [le_inf_iff, Filter.map_le_iff_le_comap, Filter.comap_comap, Filter.map_le_iff_le_comap,
    Filter.comap_principal, Filter.le_principal_iff, ← Filter.tendsto_iff_comap]
  refine ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ ⟨hx, hx⟩⟩
  change Filter.Tendsto (fun x : ℝ ↦ maxProb x x) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[>] 0)
  have hid : Filter.Tendsto (id : ℝ → ℝ) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_mono_right (fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1) tendsto_id
  refine hid.congr' (eventuallyEq_nhdsWithin_of_eqOn fun x _ ↦ ?_)
  dsimp; rw [maxProb_apply, max_self]

/-! ### Theorem 3: `θ`-independent efficiency bound and `φ → 0⁺` limit for RR and LRR -/

/-- Theorem 3 (`\label{theo: effic RR LRR, indep of RR}`, `\label{eq: efic RR LRR, indep of RR}`):
for `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`, the relative-risk and log-relative-risk estimation efficiency
strictly exceeds `rrIndepEffBound k r (geomMeanProb p₁ p₂)` independently of `θ = p₁ / p₂`. -/
theorem estimationEfficiency_gt_rrIndepEffBound {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    rrIndepEffBound k r (geomMeanProb p₁ p₂) < estimationEfficiency k r p₁ p₂ := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hμ : k.mseConst ≤ 5 / 4 := by cases k <;> norm_num
  have hrm : 0 < (r : ℝ) - k.mseConst := by linarith
  have hm_pos : 0 < rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂)
      (relativeRisk p₁ p₂) := by
    have hα₀ : (0 : ℝ) ≤ (k.adjSuccesses : ℝ) := Nat.cast_nonneg _
    have hα₁ : (k.adjSuccesses : ℝ) ≤ 1 := by exact_mod_cast k.adjSuccesses_le_one
    have hrdiff : 0 < (r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2 := by nlinarith
    have hD_lt : Real.sqrt ((k.adjSuccesses : ℝ) ^ 2 +
        (geomMeanProb p₁ p₂) ^ 2 * ((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2)) < (r : ℝ) := by
      have hφ := geomMeanProb_mem_Ioo hp₁ hp₂
      have hsq_lt : (geomMeanProb p₁ p₂) ^ 2 < 1 := by nlinarith [hφ.1, hφ.2]
      exact (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq
        (Real.sqrt_sq (by linarith))
    exact lt_of_lt_of_le (div_pos (sub_pos.mpr hD_lt) hrdiff)
      (rrMainFactor_ge hr hα₀ hα₁ (geomMeanProb_mem_Ioo hp₁ hp₂) (relativeRisk_pos hp₁ hp₂))
  have hfac_pos :
      0 < ((r : ℝ) - k.mseConst) *
        rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) :=
    mul_pos hrm hm_pos
  have hsef_lt := samplingEffFactor_gt_rr_reparam hk hr hp₁ hp₂
  have hτ_pos := varianceEffFactor_pos k hr (transProb_mem_Ioo k hp₁ hp₂)
  have hτ_lt := varianceEffFactor_lt_one k hr (transProb_mem_Ioo k hp₁ hp₂)
  have hinv_gt : 1 < 1 / varianceEffFactor k r (transProb k p₁ p₂) :=
    (one_lt_div hτ_pos).mpr hτ_lt
  have hσ_pos : 0 < samplingEffFactor k r p₁ p₂ :=
    lt_of_lt_of_le (by norm_num) (samplingEffFactor_mem_Icc k hr hp₁ hp₂).1
  have hstep1 :
      ((r : ℝ) - k.mseConst) *
          rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
          rrSefFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) <
        ((r : ℝ) - k.mseConst) *
          rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
          samplingEffFactor k r p₁ p₂ := by
    rw [Nat.cast_add, Nat.cast_sub (k.adjSuccesses_le_one.trans (by omega)),
      ← rrSefFactor_apply] at hsef_lt
    exact mul_lt_mul_of_pos_left hsef_lt hfac_pos
  have hstep2 :
      ((r : ℝ) - k.mseConst) *
          rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
          samplingEffFactor k r p₁ p₂ <
        ((r : ℝ) - k.mseConst) *
          rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
          (samplingEffFactor k r p₁ p₂ / varianceEffFactor k r (transProb k p₁ p₂)) := by
    have hmul : samplingEffFactor k r p₁ p₂ <
        samplingEffFactor k r p₁ p₂ / varianceEffFactor k r (transProb k p₁ p₂) := by
      simpa [div_eq_mul_inv, one_div] using mul_lt_mul_of_pos_left hinv_gt hσ_pos
    exact mul_lt_mul_of_pos_left hmul hfac_pos
  have hrew :
      ((r : ℝ) - k.mseConst) *
          rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
          (samplingEffFactor k r p₁ p₂ / varianceEffFactor k r (transProb k p₁ p₂)) =
        ((1 / Real.sqrt (relativeRisk p₁ p₂) + Real.sqrt (relativeRisk p₁ p₂) -
              2 * geomMeanProb p₁ p₂) * ((r : ℝ) - k.mseConst) /
            (((r : ℝ) + (k.adjSuccesses : ℝ)) / Real.sqrt (relativeRisk p₁ p₂) +
              ((r : ℝ) - (k.adjSuccesses : ℝ)) * Real.sqrt (relativeRisk p₁ p₂))) *
          (samplingEffFactor k r p₁ p₂ / varianceEffFactor k r (transProb k p₁ p₂)) := by
    rw [rrMainFactor_apply]
    ring
  calc rrIndepEffBound k r (geomMeanProb p₁ p₂)
      ≤ ((r : ℝ) - k.mseConst) *
          rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
          rrSefFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) :=
        rrIndepEffBound_le_mul_factors_probs k hr hp₁ hp₂
    _ < ((r : ℝ) - k.mseConst) *
          rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
          (samplingEffFactor k r p₁ p₂ / varianceEffFactor k r (transProb k p₁ p₂)) :=
        hstep1.trans hstep2
    _ < estimationEfficiency k r p₁ p₂ := by
        rw [hrew]; exact estimationEfficiency_gt_rr_reparam hk hr hp₁ hp₂

/-- Theorem 3 rare-event limit (`\label{eq: efic RR LRR, indep of RR, lim}`, first inequality):
`(r - μ) / (r + α) ≤ liminf_{φ → 0⁺} η` on `(0, 1) × (0, 1)` for `rr` and `lrr`. -/
theorem liminf_estimationEfficiency_ge_rrIndep {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ)) ≤
      Filter.liminf (fun p : ℝ × ℝ ↦ estimationEfficiency k r p.1 p.2)
        (Filter.comap (fun p : ℝ × ℝ ↦ geomMeanProb p.1 p.2) (𝓝[>] 0) ⊓
          𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)) := by
  let L := Filter.comap (fun p : ℝ × ℝ ↦ geomMeanProb p.1 p.2) (𝓝[>] 0) ⊓ 𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)
  have : Filter.NeBot L := neBot_comap_geomMeanProb_nhdsWithin_zero
  have hmem : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ L :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have htend : Filter.Tendsto (fun p : ℝ × ℝ ↦ rrIndepEffBound k r (geomMeanProb p.1 p.2))
      L (𝓝 (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ)))) :=
    ((tendsto_rrIndepEffBound_nhdsWithin_zero k hr).comp Filter.tendsto_comap).mono_left
      inf_le_left
  rw [← htend.liminf_eq]
  exact Filter.liminf_le_liminf
    (Filter.mem_of_superset hmem fun p hp ↦
      (estimationEfficiency_gt_rrIndepEffBound hk hr hp.1 hp.2).le)
    htend.isBoundedUnder_ge
    (isCoboundedUnder_ge_estimationEfficiency map_diag_le_comap_geomMeanProb k hr)

/-- Theorem 3 rare-event target-accuracy limit (`\label{eq: efic RR LRR, indep of RR, lim}`,
second inequality): `1 / (1 + A (μ + α)) ≤ liminf_{φ → 0⁺} η` at `r = targetSuccesses k A` for
`A > 0`. -/
theorem liminf_estimationEfficiency_targetSuccesses_ge_rrIndep {k : EstimatorKind}
    (hk : k = .rr ∨ k = .lrr) {A : ℝ} (hA : 0 < A) :
    1 / (1 + A * (k.mseConst + (k.adjSuccesses : ℝ))) ≤
      Filter.liminf (fun p : ℝ × ℝ ↦ estimationEfficiency k (targetSuccesses k A) p.1 p.2)
        (Filter.comap (fun p : ℝ × ℝ ↦ geomMeanProb p.1 p.2) (𝓝[>] 0) ⊓
          𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)) :=
  (mseConst_sub_div_add_adjSuccesses_ge k hA).trans
    (liminf_estimationEfficiency_ge_rrIndep hk (two_le_targetSuccesses k hA))

/-! ### Theorem 4: `θ`-independent efficiency bound and `ρ → 0⁺` limit for OR and LOR -/

/-- Theorem 4 (`\label{theo: effic OR LOR, indep of RR}`, `\label{eq: efic OR LOR, indep of RR}`):
for `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`, the odds-ratio and log-odds-ratio estimation efficiency
strictly exceeds `orIndepEffBound k r (maxProb p₁ p₂)` independently of `θ = p₁ / p₂`. -/
theorem estimationEfficiency_gt_orIndepEffBound {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    orIndepEffBound k r (maxProb p₁ p₂) < estimationEfficiency k r p₁ p₂ := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hμ : k.mseConst ≤ 5 / 4 := by cases k <;> norm_num
  have hrm : 0 < (r : ℝ) - k.mseConst := by linarith
  have hfac_pos :
      0 < ((r : ℝ) - k.mseConst) *
        orMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) := by
    have hα₀ : (0 : ℝ) ≤ (k.adjSuccesses : ℝ) := Nat.cast_nonneg _
    have hα₁ : (k.adjSuccesses : ℝ) ≤ 1 := by exact_mod_cast k.adjSuccesses_le_one
    have hm_ge := orMainFactor_ge hr hα₀ hα₁ hp₁ hp₂
    have hm_pos : 0 < (1 - maxProb p₁ p₂) / ((r : ℝ) + (k.adjSuccesses : ℝ)) :=
      div_pos (sub_pos.mpr (maxProb_lt_one hp₁ hp₂)) (by linarith)
    exact mul_pos hrm (lt_of_lt_of_le hm_pos hm_ge)
  have hτ_pos := varianceEffFactor_pos k hr (transProb_mem_Ioo k hp₁ hp₂)
  have hτ_lt := varianceEffFactor_lt_one k hr (transProb_mem_Ioo k hp₁ hp₂)
  have hinv_gt : 1 < 1 / varianceEffFactor k r (transProb k p₁ p₂) :=
    (one_lt_div hτ_pos).mpr hτ_lt
  have hrew :
      ((r : ℝ) - k.mseConst) *
          orMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
          (1 / varianceEffFactor k r (transProb k p₁ p₂)) =
        ((1 / Real.sqrt (relativeRisk p₁ p₂) + Real.sqrt (relativeRisk p₁ p₂) -
              geomMeanProb p₁ p₂ * (1 / relativeRisk p₁ p₂ + relativeRisk p₁ p₂)) *
            ((r : ℝ) - k.mseConst) /
            (((r : ℝ) + (k.adjSuccesses : ℝ)) *
                (1 / Real.sqrt (relativeRisk p₁ p₂) - geomMeanProb p₁ p₂) +
              ((r : ℝ) - (k.adjSuccesses : ℝ)) *
                (Real.sqrt (relativeRisk p₁ p₂) - geomMeanProb p₁ p₂))) *
          (1 / varianceEffFactor k r (transProb k p₁ p₂)) := by
    rw [orMainFactor_apply]
    ring
  calc orIndepEffBound k r (maxProb p₁ p₂)
      ≤ ((r : ℝ) - k.mseConst) *
          orMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) :=
        orIndepEffBound_le_mul_orMainFactor k hr hp₁ hp₂
    _ < ((r : ℝ) - k.mseConst) *
          orMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
          (1 / varianceEffFactor k r (transProb k p₁ p₂)) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hinv_gt hfac_pos
    _ < estimationEfficiency k r p₁ p₂ := by
        rw [hrew]; exact estimationEfficiency_gt_or_reparam hk hr hp₁ hp₂

/-- Non-emptiness (`Filter.NeBot`) of the rare-event filter on `(0, 1) × (0, 1)` along which
`ρ = maxProb p₁ p₂ → 0⁺`. -/
theorem neBot_comap_maxProb_nhdsWithin_zero :
    Filter.NeBot
      (Filter.comap (fun p : ℝ × ℝ ↦ maxProb p.1 p.2) (𝓝[>] 0) ⊓
        𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)) := by
  have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ioo (zero_ne_one' ℝ)]; exact ⟨le_rfl, zero_le_one⟩
  have hmap : Filter.NeBot (Filter.map (fun x : ℝ ↦ (x, x)) (𝓝[Ioo (0 : ℝ) 1] 0)) :=
    Filter.map_neBot
  exact Filter.neBot_of_le map_diag_le_comap_maxProb

/-- Theorem 4 rare-event limit (`\label{eq: efic OR LOR, indep of RR, lim}`, first inequality):
`(r - μ) / (r + α) ≤ liminf_{ρ → 0⁺} η` on `(0, 1) × (0, 1)` for `oddsRat` and `lor`. -/
theorem liminf_estimationEfficiency_ge_orIndep {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor)
    {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ)) ≤
      Filter.liminf (fun p : ℝ × ℝ ↦ estimationEfficiency k r p.1 p.2)
        (Filter.comap (fun p : ℝ × ℝ ↦ maxProb p.1 p.2) (𝓝[>] 0) ⊓
          𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)) := by
  let L := Filter.comap (fun p : ℝ × ℝ ↦ maxProb p.1 p.2) (𝓝[>] 0) ⊓ 𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)
  have : Filter.NeBot L := neBot_comap_maxProb_nhdsWithin_zero
  have hmem : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ L :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have htend : Filter.Tendsto (fun p : ℝ × ℝ ↦ orIndepEffBound k r (maxProb p.1 p.2))
      L (𝓝 (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ)))) :=
    ((tendsto_orIndepEffBound_nhdsWithin_zero k r).comp Filter.tendsto_comap).mono_left
      inf_le_left
  rw [← htend.liminf_eq]
  exact Filter.liminf_le_liminf
    (Filter.mem_of_superset hmem fun p hp ↦
      (estimationEfficiency_gt_orIndepEffBound hk hr hp.1 hp.2).le)
    htend.isBoundedUnder_ge
    (isCoboundedUnder_ge_estimationEfficiency map_diag_le_comap_maxProb k hr)

/-- Theorem 4 rare-event target-accuracy limit (`\label{eq: efic OR LOR, indep of RR, lim}`,
second inequality): `1 / (1 + A (μ + α)) ≤ liminf_{ρ → 0⁺} η` at `r = targetSuccesses k A` for
`A > 0`. -/
theorem liminf_estimationEfficiency_targetSuccesses_ge_orIndep {k : EstimatorKind}
    (hk : k = .oddsRat ∨ k = .lor) {A : ℝ} (hA : 0 < A) :
    1 / (1 + A * (k.mseConst + (k.adjSuccesses : ℝ))) ≤
      Filter.liminf (fun p : ℝ × ℝ ↦ estimationEfficiency k (targetSuccesses k A) p.1 p.2)
        (Filter.comap (fun p : ℝ × ℝ ↦ maxProb p.1 p.2) (𝓝[>] 0) ⊓
          𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)) :=
  (mseConst_sub_div_add_adjSuccesses_ge k hA).trans
    (liminf_estimationEfficiency_ge_orIndep hk (two_le_targetSuccesses k hA))

/-! ### Non-vacuity witness for rare-event estimation -/

/-- Non-vacuity witness on a genuine rare-event parameter pair (`p₁ = 1 / 100`, `p₂ = 1 / 10000`,
target accuracy `A = 1 / 25`): all standing hypotheses hold simultaneously and the sequential
estimator achieves strictly positive efficiency bounded below by `rrIndepEffBound` (for `rr`,
`lrr`) and `orIndepEffBound` (for `oddsRat`, `lor`). -/
theorem exists_rareEvent_efficiency_witness (k : EstimatorKind) :
    ∃ (A p₁ p₂ : ℝ), 0 < A ∧ p₁ ∈ Ioo 0 1 ∧ p₂ ∈ Ioo 0 1 ∧
      2 ≤ targetSuccesses k A ∧
      0 < estimationEfficiency k (targetSuccesses k A) p₁ p₂ ∧
      ((k = .rr ∨ k = .lrr) →
        0 < rrIndepEffBound k (targetSuccesses k A) (geomMeanProb p₁ p₂) ∧
          rrIndepEffBound k (targetSuccesses k A) (geomMeanProb p₁ p₂) <
            estimationEfficiency k (targetSuccesses k A) p₁ p₂) ∧
      ((k = .oddsRat ∨ k = .lor) →
        0 < orIndepEffBound k (targetSuccesses k A) (maxProb p₁ p₂) ∧
          orIndepEffBound k (targetSuccesses k A) (maxProb p₁ p₂) <
            estimationEfficiency k (targetSuccesses k A) p₁ p₂) := by
  refine ⟨1 / 25, 1 / 100, 1 / 10000, by norm_num, by constructor <;> norm_num,
    by constructor <;> norm_num, ?_, ?_, ?_, ?_⟩
  · exact two_le_targetSuccesses k (by norm_num)
  · exact estimationEfficiency_pos k (two_le_targetSuccesses k (by norm_num))
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  · intro hk
    have hr := two_le_targetSuccesses k (by norm_num : (0 : ℝ) < 1 / 25)
    have hp₁ : (1 / 100 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hp₂ : (1 / 10000 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    exact ⟨rrIndepEffBound_pos k hr (geomMeanProb_mem_Ioo hp₁ hp₂),
      estimationEfficiency_gt_rrIndepEffBound hk hr hp₁ hp₂⟩
  · intro hk
    have hr := two_le_targetSuccesses k (by norm_num : (0 : ℝ) < 1 / 25)
    have hp₁ : (1 / 100 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hp₂ : (1 / 10000 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    exact ⟨orIndepEffBound_pos k hr (maxProb_mem_Ioo hp₁ hp₂),
      estimationEfficiency_gt_orIndepEffBound hk hr hp₁ hp₂⟩

/-! ### Invariance at `θ = 1` and swap symmetry `θ ↦ 1 / θ` -/

private lemma hasLaw_variance_fun_comp' {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} {μ : Measure 𝓧} {X : Ω → 𝓧} (hX : HasLaw X μ P) {f : 𝓧 → ℝ}
    (hf : Measurable f) :
    variance (fun ω ↦ f (X ω)) P = variance f μ := by
  have h := hX.covariance_fun_comp hf.aemeasurable hf.aemeasurable
  have hcomp : (fun ω ↦ f (X ω)) = f ∘ X := rfl
  rwa [hcomp, covariance_self (hf.comp_aemeasurable hX.aemeasurable),
    covariance_self hf.aemeasurable] at h

/-- Invariance of estimation efficiency with respect to `p₁ = p₂` (`θ = 1`, hence independent of
`φ`) for odds-ratio and log-odds-ratio estimation (`Mendo4.tex`, Section 4). -/
theorem estimationEfficiency_self_eq {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor)
    {r : ℕ} (hr : 2 ≤ r) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1) :
    estimationEfficiency k r x₁ x₁ = estimationEfficiency k r x₂ x₂ := by
  have hratio : ∀ {x : ℝ}, x ∈ Ioo 0 1 →
      cramerRaoPairNumerator k x x /
          ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x) =
        1 / (r : ℝ) := fun {x} hx ↦ by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hα_le : k.adjSuccesses ≤ r := k.adjSuccesses_le_one.trans (by omega)
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hcr : cramerRaoPairNumerator k x x = 2 / (x * (1 - x)) := by
      rcases hk with rfl | rfl
      · rw [cramerRaoPairNumerator_oddsRat hx hx, oddsRatio_apply,
          div_self (mul_pos hx0 hx1).ne', one_pow, mul_one]
        field_simp [hx0.ne', hx1.ne']; ring
      · rw [cramerRaoPairNumerator_lor hx hx]
        field_simp [hx0.ne', hx1.ne']; ring
    have hU_eq :
        ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k x x) =
          2 * (r : ℝ) / (x * (1 - x)) := by
      rw [integral_outerPairs_or hk hr hx hx, Nat.cast_add, Nat.cast_sub hα_le]
      field_simp [hx0.ne', hx1.ne']; ring
    rw [hcr, hU_eq]
    field_simp [hx0.ne', hx1.ne', (by linarith : (r : ℝ) ≠ 0)]
  have htrans : ∀ {x : ℝ}, x ∈ Ioo 0 1 → transProb k x x = 1 / 2 := fun {x} hx ↦ by
    have hx01 : x * (1 - x) ≠ 0 := (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
    rcases hk with rfl | rfl <;>
      simp only [transProb_oddsRat, transProb_lor, orTransProb_apply] <;>
      rw [← two_mul, mul_comm 2, ← div_div, div_self hx01, one_div]
  let μ₀ : Measure (ℕ × ℕ) :=
    (TauCeti.Probability.negativeBinomialMeasure ((r + k.adjSuccesses : ℕ) : ℝ) (1 / 2)).prod
      (TauCeti.Probability.negativeBinomialMeasure ((r - k.adjSuccesses : ℕ) : ℝ)
        (1 - (1 / 2 : ℝ)))
  let F : ℕ × ℕ → ℝ := fun q ↦ match k with
    | .oddsRat => ProbabilityTheory.ibsOddsEstimator r q.1 q.2
    | .lor => ProbabilityTheory.ibsLogOddsEstimator r q.1 q.2
    | .rr | .lrr => 0
  have hvar : ∀ {x : ℝ}, x ∈ Ioo 0 1 →
      variance (outerEstimator k r) (outerMeasure k x x) = variance F μ₀ := fun {x} hx ↦ by
    have hlaw := hasLaw_outerIBSCounts k hr hx hx
    rw [htrans hx] at hlaw
    have hfun : outerEstimator k r =
        fun ω ↦ F (outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses),
          outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses)) := by
      funext ω
      rcases hk with rfl | rfl
      · exact outerEstimator_eq_ibsOddsEstimator (Or.inr rfl) (by omega) ω
      · exact outerEstimator_eq_ibsLogOddsEstimator (Or.inr rfl) (by omega) ω
    rw [hfun]
    exact hasLaw_variance_fun_comp' hlaw Measurable.of_discrete
  rw [estimationEfficiency_def, estimationEfficiency_def, ← div_div, ← div_div,
    hratio hx₁, hratio hx₂, hvar hx₁, hvar hx₂]

private lemma multinomial_swap01 (A B C : ℕ) :
    Nat.multinomial Finset.univ ![A, B, C] = Nat.multinomial Finset.univ ![B, A, C] := by
  have heval : ∀ X Y : ℕ,
      Nat.multinomial Finset.univ ![X, Y, C] =
        Nat.choose (C + (X + Y)) C * Nat.choose (X + Y) X := fun X Y ↦ by
    have huniv : (Finset.univ : Finset (Fin 3)) = insert 2 {0, 1} := by
      ext i; fin_cases i <;> decide
    rw [huniv, Nat.multinomial_insert (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
        ![X, Y, C],
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Nat.binomial_eq_choose (by decide : (0 : Fin 3) ≠ 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [heval A B, heval B A, add_comm B A]
  exact congrArg ((C + (A + B)).choose C * ·) (Nat.choose_symm_add (a := A) (b := B))

private lemma summable_tsum_outerPairs_lrr {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    Summable (fun i : ℕ × ℕ ↦
      (max (r + i.1) (r + i.2) : ℝ) *
        (outerMeasure .lrr p₁ p₂).real
          {ω | outerU₁ r 0 ω = r + i.1 ∧ outerU₂ r 0 ω = r + i.2}) := by
  let μ := outerMeasure .lrr p₁ p₂
  let E : ℕ × ℕ → Set OuterSample :=
    fun i ↦ {ω | outerU₁ r 0 ω = r + i.1 ∧ outerU₂ r 0 ω = r + i.2}
  have hr1 : 1 ≤ r + 0 := by omega
  have hr2 : 1 ≤ r - 0 := by omega
  have hmE : ∀ i : ℕ × ℕ, MeasurableSet (E i) := fun i ↦
    (measurable_outerU₁ hr1 hr2 (MeasurableSet.singleton _)).inter
      (measurable_outerU₂ hr1 hr2 (MeasurableSet.singleton _))
  have hdE : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hne; rw [Set.disjoint_left]
    rintro ω ⟨h1a, h2a⟩ ⟨h1b, h2b⟩; exact hne (Prod.ext (by omega) (by omega))
  have hint : Integrable (fun ω ↦ (outerPairs r 0 ω : ℝ)) μ := by
    simpa only [EstimatorKind.adjSuccesses_lrr] using
      (memLp_outerPairs .lrr hr hp₁ hp₂).integrable one_le_two
  have hlt : (∫⁻ ω, ENNReal.ofReal (outerPairs r 0 ω : ℝ) ∂μ) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
      Nat.cast_nonneg _)).mp hint.hasFiniteIntegral
  have hsum_enn :
      (∑' i : ℕ × ℕ, ENNReal.ofReal ((max (r + i.1) (r + i.2) : ℝ) * μ.real (E i))) < ⊤ := by
    have hterm : ∀ i : ℕ × ℕ,
        ENNReal.ofReal ((max (r + i.1) (r + i.2) : ℝ) * μ.real (E i)) =
          ∫⁻ ω in E i, ENNReal.ofReal (outerPairs r 0 ω : ℝ) ∂μ := fun i ↦ by
      rw [setLIntegral_congr_fun (hmE i) fun ω hω ↦ by
        rw [outerPairs_def, hω.1, hω.2, Nat.cast_max, Nat.cast_add, Nat.cast_add],
        setLIntegral_const, ENNReal.ofReal_mul (le_max_of_le_left (by positivity)),
        ofReal_measureReal (measure_ne_top _ _)]
    simp_rw [hterm]
    rw [← lintegral_iUnion hmE hdE]
    exact (setLIntegral_le_lintegral _ _).trans_lt hlt
  let F : ℕ × ℕ → NNReal := fun i ↦
    ⟨(max (r + i.1) (r + i.2) : ℝ) * μ.real (E i),
      mul_nonneg (le_max_of_le_left (by positivity)) measureReal_nonneg⟩
  change Summable (fun i : ℕ × ℕ ↦ (F i : ℝ))
  rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe,
    show (∑' i : ℕ × ℕ, (F i : ENNReal)) =
      ∑' i : ℕ × ℕ, ENNReal.ofReal ((max (r + i.1) (r + i.2) : ℝ) * μ.real (E i)) from
      tsum_congr fun i ↦ (ENNReal.ofReal_eq_coe_nnreal (F i).2).symm]
  exact hsum_enn.ne

private lemma integral_outerPairs_swap_lrr {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerPairs r 0 ω : ℝ) ∂(outerMeasure .lrr p₂ p₁) =
      ∫ ω, (outerPairs r 0 ω : ℝ) ∂(outerMeasure .lrr p₁ p₂) := by
  have hw : ∀ i₁ i₂ : ℕ,
      (outerMeasure .lrr p₂ p₁).real
          {ω | outerU₁ r 0 ω = r + i₁ ∧ outerU₂ r 0 ω = r + i₂} =
        (outerMeasure .lrr p₁ p₂).real
          {ω | outerU₁ r 0 ω = r + i₂ ∧ outerU₂ r 0 ω = r + i₁} := fun i₁ i₂ ↦ by
    have hL := outerMeasure_real_u₁_u₂_rr_of_le (k := .lrr) (Or.inr rfl) hr hp₂ hp₁
      (u₁ := r + i₁) (u₂ := r + i₂)
      (by rw [EstimatorKind.adjSuccesses_lrr]; exact Nat.le_add_right r i₁)
      (by rw [EstimatorKind.adjSuccesses_lrr]; exact Nat.le_add_right r i₂)
    have hR := outerMeasure_real_u₁_u₂_rr_of_le (k := .lrr) (Or.inr rfl) hr hp₁ hp₂
      (u₁ := r + i₂) (u₂ := r + i₁)
      (by rw [EstimatorKind.adjSuccesses_lrr]; exact Nat.le_add_right r i₂)
      (by rw [EstimatorKind.adjSuccesses_lrr]; exact Nat.le_add_right r i₁)
    simp only [EstimatorKind.adjSuccesses_lrr, Nat.add_zero, Nat.mul_zero, tsub_zero] at hL hR
    rw [hL, hR, Finset.sum_comm (s := Finset.Icc r (r + i₂)) (t := Finset.Icc r (r + i₁))]
    rw [show (1 - p₂) ^ (r + i₁) * (1 - p₁) ^ (r + i₂) / 2 ^ (r + i₁ + (r + i₂)) =
        (1 - p₁) ^ (r + i₂) * (1 - p₂) ^ (r + i₁) / 2 ^ (r + i₂ + (r + i₁)) by ring_nf]
    congr 1
    refine Finset.sum_congr rfl fun v₂ _ ↦ Finset.sum_congr rfl fun v₁ _ ↦ ?_
    rw [multinomial_swap01 (r + i₁ - v₂) (r + i₂ - v₁) (v₁ + v₂ - 1), add_comm v₁ v₂]
    ring
  have hI₂₁ := integral_outerPairs_eq_tsum_rr (k := .lrr) (Or.inr rfl) hr hp₂ hp₁
  have hI₁₂ := integral_outerPairs_eq_tsum_rr (k := .lrr) (Or.inr rfl) hr hp₁ hp₂
  simp only [EstimatorKind.adjSuccesses_lrr, Nat.sub_zero, Nat.cast_zero,
    add_zero, sub_zero] at hI₂₁ hI₁₂
  have htsum_comm :
      (∑' i₁ : ℕ, ∑' i₂ : ℕ, (max (r + i₁) (r + i₂) : ℝ) *
        (outerMeasure .lrr p₂ p₁).real
          {ω | outerU₁ r 0 ω = r + i₁ ∧ outerU₂ r 0 ω = r + i₂}) =
      (∑' i₂ : ℕ, ∑' i₁ : ℕ, (max (r + i₁) (r + i₂) : ℝ) *
        (outerMeasure .lrr p₂ p₁).real
          {ω | outerU₁ r 0 ω = r + i₁ ∧ outerU₂ r 0 ω = r + i₂}) :=
    ((summable_tsum_outerPairs_lrr hr hp₂ hp₁).tsum_comm).symm
  rw [hI₂₁, hI₁₂, htsum_comm]
  refine tsum_congr fun i₂ ↦ tsum_congr fun i₁ ↦ ?_
  rw [hw i₁ i₂, max_comm]

/-- Symmetry of estimation efficiency under interchanging `p₁` and `p₂` (`θ ↦ 1 / θ`) for
log-relative-risk and log-odds-ratio estimation (`Mendo4.tex`, Section 4). -/
theorem estimationEfficiency_swap_eq {k : EstimatorKind} (hk : k = .lrr ∨ k = .lor) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    estimationEfficiency k r p₂ p₁ = estimationEfficiency k r p₁ p₂ := by
  have hcr : cramerRaoPairNumerator k p₂ p₁ = cramerRaoPairNumerator k p₁ p₂ := by
    rcases hk with rfl | rfl
    · rw [cramerRaoPairNumerator_lrr hp₂ hp₁, cramerRaoPairNumerator_lrr hp₁ hp₂]
      ring
    · rw [cramerRaoPairNumerator_lor hp₂ hp₁, cramerRaoPairNumerator_lor hp₁ hp₂, add_comm]
  have hU :
      ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₂ p₁) =
        ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) := by
    rcases hk with rfl | rfl
    · simpa only [EstimatorKind.adjSuccesses_lrr] using
        integral_outerPairs_swap_lrr hr hp₁ hp₂
    · rw [integral_outerPairs_or (Or.inr rfl) hr hp₂ hp₁,
        integral_outerPairs_or (Or.inr rfl) hr hp₁ hp₂]
      simp only [EstimatorKind.adjSuccesses_lor, Nat.add_zero, Nat.sub_zero]
      rw [add_comm]
  have htrans : transProb k p₂ p₁ = 1 - transProb k p₁ p₂ := by
    rcases hk with rfl | rfl
    · rw [transProb_lrr, transProb_lrr, one_sub_rrTransProb hp₁ hp₂, rrTransProb_apply,
        add_comm p₂ p₁]
    · rw [transProb_lor, transProb_lor, one_sub_orTransProb hp₁ hp₂, orTransProb_apply,
        add_comm (p₂ * (1 - p₁)) (p₁ * (1 - p₂))]
  have hα : k.adjSuccesses = 0 := by
    rcases hk with rfl | rfl
    · exact EstimatorKind.adjSuccesses_lrr
    · exact EstimatorKind.adjSuccesses_lor
  have hlaw₁₂ := hasLaw_outerIBSCounts k hr hp₁ hp₂
  have hlaw₂₁ := hasLaw_outerIBSCounts k hr hp₂ hp₁
  rw [hα, Nat.add_zero, Nat.sub_zero] at hlaw₁₂ hlaw₂₁
  rw [htrans, sub_sub_cancel] at hlaw₂₁
  let F : ℕ × ℕ → ℝ := fun q ↦ ProbabilityTheory.ibsLogOddsEstimator r q.1 q.2
  have hswap_law :=
    (MeasureTheory.Measure.measurePreserving_swap).fun_comp_hasLaw hlaw₁₂
  have hfun : ∀ a b : ℝ, outerEstimator k r =
      fun ω ↦ F (outerV₁ r 0 ω - r, outerV₂ r 0 ω - r) := fun _ _ ↦ by
    funext ω
    simpa only [hα, Nat.add_zero, Nat.sub_zero] using
      outerEstimator_eq_ibsLogOddsEstimator hk (by omega) ω
  have hF_swap : ∀ q : ℕ × ℕ, F q.swap = -F q := fun q ↦ by
    dsimp [F]
    rw [ProbabilityTheory.ibsLogOddsEstimator_apply,
      ProbabilityTheory.ibsLogOddsEstimator_apply]
    ring
  have hvar :
      variance (outerEstimator k r) (outerMeasure k p₂ p₁) =
        variance (outerEstimator k r) (outerMeasure k p₁ p₂) := by
    calc variance (outerEstimator k r) (outerMeasure k p₂ p₁)
        = variance (fun ω ↦ F (outerV₁ r 0 ω - r, outerV₂ r 0 ω - r))
            (outerMeasure k p₂ p₁) := by rw [hfun p₂ p₁]
      _ = variance F _ := hasLaw_variance_fun_comp' hlaw₂₁ Measurable.of_discrete
      _ = variance (fun ω ↦ F (Prod.swap (outerV₁ r 0 ω - r, outerV₂ r 0 ω - r)))
            (outerMeasure k p₁ p₂) :=
          (hasLaw_variance_fun_comp' hswap_law Measurable.of_discrete).symm
      _ = variance (fun ω ↦ -outerEstimator k r ω) (outerMeasure k p₁ p₂) := by
          simp_rw [hF_swap, hfun p₁ p₂]
      _ = variance (outerEstimator k r) (outerMeasure k p₁ p₂) :=
          variance_fun_neg (X := outerEstimator k r) (μ := outerMeasure k p₁ p₂)
  rw [estimationEfficiency_def, estimationEfficiency_def, hcr, hU, hvar]

end Papers.arxiv_2604_04278

end
