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

public import PaperLib.Statistics.Sequential.InverseBinomialOdds
public import Papers.arxiv_2604_04278.OuterPairBounds

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.Binomial

/-!
# Outer Estimator Unbiasedness, Variance Bounds, and Target Accuracy

For all four association parameters (`EstimatorKind.rr`, `.lrr`, `.oddsRat`, `.lor`) under
`outerMeasure k p₁ p₂` with `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`, this module formalizes under standard
Lean axioms (`arXiv:2604.04278v2`):

* pointwise bridges equating `outerEstimator k r` to `ProbabilityTheory.ibsOddsEstimator r`
  (for `rr` and `oddsRat`) and `ProbabilityTheory.ibsLogOddsEstimator r` (for `lrr` and `lor`)
  applied to the shifted outer stopping counts `outerV₁ - (r + α)` and `outerV₂ - (r - α)`;
* `L²` integrability, unbiasedness `E[outerEstimator k r] = assocParam k p₁ p₂`, and strict
  positivity of variance across all four estimator modes;
* Theorem 1 sharp and uniform relative-MSE upper bounds for `rr` and `oddsRat` and sharp and
  uniform MSE upper bounds for `lrr` and `lor`, together with their `varianceEffFactor` forms
  and `< A` target-accuracy guarantees at `r = targetSuccesses k A`;
* Cauchy–Schwarz uniform positive variance lower bounds `ζ² / (r + 1) ≤ Var[outerEstimator]`
  (for `rr` and `oddsRat`) and `1 / r ≤ Var[outerEstimator]` (for `lrr` and `lor`).

## Main declarations

* `Papers.«arxiv-2604.04278».outerEstimator_eq_ibsOddsEstimator`,
  `Papers.«arxiv-2604.04278».outerEstimator_eq_ibsLogOddsEstimator`.
* `Papers.«arxiv-2604.04278».memLp_outerEstimator`,
  `Papers.«arxiv-2604.04278».integral_outerEstimator`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_pos`.
* `Papers.«arxiv-2604.04278».variance_outerEstimator_div_sq_lt`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_div_sq_le`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_div_sq_lt_inv_sub_one`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_lt_log`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_lt_inv_sub_log`.
* `Papers.«arxiv-2604.04278».variance_outerEstimator_lt_varianceEffFactor_ratio`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_lt_varianceEffFactor_log`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_targetSuccesses_div_sq_lt`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_targetSuccesses_lt`.
* `Papers.«arxiv-2604.04278».variance_outerEstimator_ge_ratio`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_ge_log`.

## Source correspondence

* `\label{eq: vahparg RR OR}`, `\label{eq: vahparg LRR LOR}` —
  `Papers.«arxiv-2604.04278».outerEstimator_eq_ibsOddsEstimator`,
  `Papers.«arxiv-2604.04278».outerEstimator_eq_ibsLogOddsEstimator`.
* `\label{theo: MSE}`, `\label{eq: rel MSE < RR OR}`, `\label{eq: rel MSE < const RR OR}`,
  `\label{eq: MSE < LRR LOR}`, `\label{eq: MSE < const LRR LOR}` —
  `Papers.«arxiv-2604.04278».memLp_outerEstimator`,
  `Papers.«arxiv-2604.04278».integral_outerEstimator`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_pos`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_div_sq_lt`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_div_sq_le`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_div_sq_lt_inv_sub_one`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_lt_log`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_lt_inv_sub_log`.
* `\label{eq: vef}` —
  `Papers.«arxiv-2604.04278».variance_outerEstimator_lt_varianceEffFactor_ratio`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_lt_varianceEffFactor_log`.
* `\label{eq: suc tarvar}` —
  `Papers.«arxiv-2604.04278».variance_outerEstimator_targetSuccesses_div_sq_lt`,
  `Papers.«arxiv-2604.04278».variance_outerEstimator_targetSuccesses_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04278

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Pointwise bridges to `ibsOddsEstimator` and `ibsLogOddsEstimator` -/

/-- Pointwise identification of `outerEstimator` for `rr` and `oddsRat` with
`ProbabilityTheory.ibsOddsEstimator` on shifted outer IBS counts. -/
theorem outerEstimator_eq_ibsOddsEstimator {k : EstimatorKind} (hk : k = .rr ∨ k = .oddsRat)
    {r : ℕ} (hr : 1 ≤ r) (ω : OuterSample) :
    outerEstimator k r ω =
      ProbabilityTheory.ibsOddsEstimator r
        (outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses))
        (outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses)) := by
  rcases hk with rfl | rfl
  · have hv₁ := le_outerV₁ r 1 ω
    have hv₂ := le_outerV₂ r 1 ω
    rw [outerEstimator_def, ProbabilityTheory.ibsOddsEstimator_apply,
      EstimatorKind.adjSuccesses_rr]
    have h₁ : r + (outerV₁ r 1 ω - (r + 1)) = outerV₁ r 1 ω - 1 := by omega
    have h₂ : r - 1 + (outerV₂ r 1 ω - (r - 1)) = outerV₂ r 1 ω := by omega
    rw [h₁, h₂]
  · have hv₁ := le_outerV₁ r 1 ω
    have hv₂ := le_outerV₂ r 1 ω
    rw [outerEstimator_def, ProbabilityTheory.ibsOddsEstimator_apply,
      EstimatorKind.adjSuccesses_oddsRat]
    have h₁ : r + (outerV₁ r 1 ω - (r + 1)) = outerV₁ r 1 ω - 1 := by omega
    have h₂ : r - 1 + (outerV₂ r 1 ω - (r - 1)) = outerV₂ r 1 ω := by omega
    rw [h₁, h₂]

/-- Pointwise identification of `outerEstimator` for `lrr` and `lor` with
`ProbabilityTheory.ibsLogOddsEstimator` on shifted outer IBS counts. -/
theorem outerEstimator_eq_ibsLogOddsEstimator {k : EstimatorKind} (hk : k = .lrr ∨ k = .lor)
    {r : ℕ} (hr : 1 ≤ r) (ω : OuterSample) :
    outerEstimator k r ω =
      ProbabilityTheory.ibsLogOddsEstimator r
        (outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses))
        (outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses)) := by
  rcases hk with rfl | rfl
  · have hv₁ := le_outerV₁ r 0 ω
    have hv₂ := le_outerV₂ r 0 ω
    rw [outerEstimator_def, ProbabilityTheory.ibsLogOddsEstimator_apply,
      EstimatorKind.adjSuccesses_lrr]
    have h₁ : r - 1 + (outerV₁ r 0 ω - (r + 0)) = outerV₁ r 0 ω - 1 := by omega
    have h₂ : r - 1 + (outerV₂ r 0 ω - (r - 0)) = outerV₂ r 0 ω - 1 := by omega
    rw [h₁, h₂]
  · have hv₁ := le_outerV₁ r 0 ω
    have hv₂ := le_outerV₂ r 0 ω
    rw [outerEstimator_def, ProbabilityTheory.ibsLogOddsEstimator_apply,
      EstimatorKind.adjSuccesses_lor]
    have h₁ : r - 1 + (outerV₁ r 0 ω - (r + 0)) = outerV₁ r 0 ω - 1 := by omega
    have h₂ : r - 1 + (outerV₂ r 0 ω - (r - 0)) = outerV₂ r 0 ω - 1 := by omega
    rw [h₁, h₂]

private lemma odds_transProb_eq_assocParam {k : EstimatorKind} (hk : k = .rr ∨ k = .oddsRat)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    transProb k p₁ p₂ / (1 - transProb k p₁ p₂) = assocParam k p₁ p₂ := by
  rcases hk with rfl | rfl
  · rw [transProb_rr, assocParam_rr]; exact odds_rrTransProb_eq_relativeRisk hp₁ hp₂
  · rw [transProb_oddsRat, assocParam_oddsRat]; exact odds_orTransProb_eq_oddsRatio hp₁ hp₂

private lemma log_odds_transProb_eq_assocParam {k : EstimatorKind} (hk : k = .lrr ∨ k = .lor)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    Real.log (transProb k p₁ p₂ / (1 - transProb k p₁ p₂)) = assocParam k p₁ p₂ := by
  rcases hk with rfl | rfl
  · rw [transProb_lrr, assocParam_lrr]; exact log_odds_rrTransProb_eq_logRelativeRisk hp₁ hp₂
  · rw [transProb_lor, assocParam_lor]; exact log_odds_orTransProb_eq_logOddsRatio hp₁ hp₂

private lemma assocParam_pos {k : EstimatorKind} (hk : k = .rr ∨ k = .oddsRat) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) : 0 < assocParam k p₁ p₂ := by
  rcases hk with rfl | rfl
  · rw [assocParam_rr]; exact relativeRisk_pos hp₁ hp₂
  · rw [assocParam_oddsRat]; exact oddsRatio_pos hp₁ hp₂

private lemma outerEstimator_ratio_fun_eq {k : EstimatorKind} (hk : k = .rr ∨ k = .oddsRat)
    {r : ℕ} (hr : 2 ≤ r) :
    outerEstimator k r =
      fun ω ↦ ProbabilityTheory.ibsOddsEstimator r
        (outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses))
        (outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses)) :=
  funext (outerEstimator_eq_ibsOddsEstimator hk (by omega))

private lemma outerEstimator_log_fun_eq {k : EstimatorKind} (hk : k = .lrr ∨ k = .lor)
    {r : ℕ} (hr : 2 ≤ r) :
    outerEstimator k r =
      fun ω ↦ ProbabilityTheory.ibsLogOddsEstimator r
        (outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses))
        (outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses)) :=
  funext (outerEstimator_eq_ibsLogOddsEstimator hk (by omega))

private lemma hasLaw_outerV₁_sub_ratio {k : EstimatorKind} (hk : k = .rr ∨ k = .oddsRat)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasLaw (fun ω ↦ outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses))
      (TauCeti.Probability.negativeBinomialMeasure ((r + 1 : ℕ) : ℝ) (transProb k p₁ p₂))
      (outerMeasure k p₁ p₂) := by
  have hlaw := hasLaw_outerV₁_sub k hr hp₁ hp₂
  rcases hk with rfl | rfl
  · simpa only [EstimatorKind.adjSuccesses_rr] using hlaw
  · simpa only [EstimatorKind.adjSuccesses_oddsRat] using hlaw

private lemma hasLaw_outerV₂_sub_ratio {k : EstimatorKind} (hk : k = .rr ∨ k = .oddsRat)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasLaw (fun ω ↦ outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses))
      (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - transProb k p₁ p₂))
      (outerMeasure k p₁ p₂) := by
  have hlaw := hasLaw_outerV₂_sub k hr hp₁ hp₂
  rcases hk with rfl | rfl
  · simpa only [EstimatorKind.adjSuccesses_rr] using hlaw
  · simpa only [EstimatorKind.adjSuccesses_oddsRat] using hlaw

private lemma hasLaw_outerV₁_sub_log {k : EstimatorKind} (hk : k = .lrr ∨ k = .lor)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasLaw (fun ω ↦ outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses))
      (TauCeti.Probability.negativeBinomialMeasure r (transProb k p₁ p₂))
      (outerMeasure k p₁ p₂) := by
  have hlaw := hasLaw_outerV₁_sub k hr hp₁ hp₂
  rcases hk with rfl | rfl
  · simpa only [EstimatorKind.adjSuccesses_lrr, Nat.add_zero] using hlaw
  · simpa only [EstimatorKind.adjSuccesses_lor, Nat.add_zero] using hlaw

private lemma hasLaw_outerV₂_sub_log {k : EstimatorKind} (hk : k = .lrr ∨ k = .lor)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasLaw (fun ω ↦ outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses))
      (TauCeti.Probability.negativeBinomialMeasure r (1 - transProb k p₁ p₂))
      (outerMeasure k p₁ p₂) := by
  have hlaw := hasLaw_outerV₂_sub k hr hp₁ hp₂
  rcases hk with rfl | rfl
  · simpa only [EstimatorKind.adjSuccesses_lrr, Nat.sub_zero] using hlaw
  · simpa only [EstimatorKind.adjSuccesses_lor, Nat.sub_zero] using hlaw

/-! ### `L²` integrability, unbiasedness, and variance positivity -/

/-- `L²` integrability of `outerEstimator k r` under `outerMeasure k p₁ p₂` for `r ≥ 2` and
`p₁, p₂ ∈ (0, 1)`. -/
theorem memLp_outerEstimator (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp (outerEstimator k r) 2 (outerMeasure k p₁ p₂) := by
  cases k
  case rr | oddsRat =>
    have hmem : ∀ {m : EstimatorKind}, m = .rr ∨ m = .oddsRat →
        MemLp (outerEstimator m r) 2 (outerMeasure m p₁ p₂) := fun hm ↦ by
      rw [outerEstimator_ratio_fun_eq hm hr]
      exact ProbabilityTheory.memLp_ibsOddsEstimator hr (transProb_mem_Ioo _ hp₁ hp₂)
        (hasLaw_outerV₁_sub_ratio hm hr hp₁ hp₂) (hasLaw_outerV₂_sub_ratio hm hr hp₁ hp₂)
    exact hmem (by first | exact Or.inl rfl | exact Or.inr rfl)
  case lrr | lor =>
    have hmem : ∀ {m : EstimatorKind}, m = .lrr ∨ m = .lor →
        MemLp (outerEstimator m r) 2 (outerMeasure m p₁ p₂) := fun hm ↦ by
      rw [outerEstimator_log_fun_eq hm hr]
      exact ProbabilityTheory.memLp_ibsLogOddsEstimator (transProb_mem_Ioo _ hp₁ hp₂)
        (hasLaw_outerV₁_sub_log hm hr hp₁ hp₂) (hasLaw_outerV₂_sub_log hm hr hp₁ hp₂)
    exact hmem (by first | exact Or.inl rfl | exact Or.inr rfl)

/-- Unbiasedness of `outerEstimator k r`: `E[outerEstimator k r] = assocParam k p₁ p₂` for all
four estimator modes when `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`. -/
theorem integral_outerEstimator (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, outerEstimator k r ω ∂(outerMeasure k p₁ p₂) = assocParam k p₁ p₂ := by
  have hr1 : 1 ≤ r := by omega
  cases k
  case rr | oddsRat =>
    have hint : ∀ {m : EstimatorKind}, m = .rr ∨ m = .oddsRat →
        ∫ ω, outerEstimator m r ω ∂(outerMeasure m p₁ p₂) = assocParam m p₁ p₂ := fun hm ↦ by
      simp_rw [outerEstimator_eq_ibsOddsEstimator hm hr1]
      rw [ProbabilityTheory.integral_ibsOddsEstimator hr (transProb_mem_Ioo _ hp₁ hp₂)
          (hasLaw_outerV₁_sub_ratio hm hr hp₁ hp₂) (hasLaw_outerV₂_sub_ratio hm hr hp₁ hp₂)
          (indepFun_outerV₁_sub_outerV₂_sub _ hr hp₁ hp₂),
        odds_transProb_eq_assocParam hm hp₁ hp₂]
    exact hint (by first | exact Or.inl rfl | exact Or.inr rfl)
  case lrr | lor =>
    have hint : ∀ {m : EstimatorKind}, m = .lrr ∨ m = .lor →
        ∫ ω, outerEstimator m r ω ∂(outerMeasure m p₁ p₂) = assocParam m p₁ p₂ := fun hm ↦ by
      simp_rw [outerEstimator_eq_ibsLogOddsEstimator hm hr1]
      rw [ProbabilityTheory.integral_ibsLogOddsEstimator hr (transProb_mem_Ioo _ hp₁ hp₂)
          (hasLaw_outerV₁_sub_log hm hr hp₁ hp₂) (hasLaw_outerV₂_sub_log hm hr hp₁ hp₂),
        log_odds_transProb_eq_assocParam hm hp₁ hp₂]
    exact hint (by first | exact Or.inl rfl | exact Or.inr rfl)

/-- Strict positivity of variance `0 < Var[outerEstimator k r]` across all four estimator modes
when `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`. -/
theorem variance_outerEstimator_pos (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 < variance (outerEstimator k r) (outerMeasure k p₁ p₂) := by
  cases k
  case rr | oddsRat =>
    have hpos : ∀ {m : EstimatorKind}, m = .rr ∨ m = .oddsRat →
        0 < variance (outerEstimator m r) (outerMeasure m p₁ p₂) := fun hm ↦ by
      rw [outerEstimator_ratio_fun_eq hm hr]
      exact ProbabilityTheory.variance_ibsOddsEstimator_pos hr (transProb_mem_Ioo _ hp₁ hp₂)
        (hasLaw_outerV₁_sub_ratio hm hr hp₁ hp₂) (hasLaw_outerV₂_sub_ratio hm hr hp₁ hp₂)
        (indepFun_outerV₁_sub_outerV₂_sub _ hr hp₁ hp₂)
    exact hpos (by first | exact Or.inl rfl | exact Or.inr rfl)
  case lrr | lor =>
    have hpos : ∀ {m : EstimatorKind}, m = .lrr ∨ m = .lor →
        0 < variance (outerEstimator m r) (outerMeasure m p₁ p₂) := fun hm ↦ by
      rw [outerEstimator_log_fun_eq hm hr]
      exact ProbabilityTheory.variance_ibsLogOddsEstimator_pos hr (transProb_mem_Ioo _ hp₁ hp₂)
        (hasLaw_outerV₁_sub_log hm hr hp₁ hp₂) (hasLaw_outerV₂_sub_log hm hr hp₁ hp₂)
        (indepFun_outerV₁_sub_outerV₂_sub _ hr hp₁ hp₂)
    exact hpos (by first | exact Or.inl rfl | exact Or.inr rfl)

/-! ### Theorem 1 variance bounds, `varianceEffFactor` bridges, and target accuracy -/

/-- Tight relative-MSE bound for `rr` and `oddsRat` (`\label{eq: rel MSE < RR OR}`):
`Var[ζ̂] / ζ² < (1 / (r - 1)) * (1 - p(1 - p) / (r - 1 + 2p))`. -/
theorem variance_outerEstimator_div_sq_lt {k : EstimatorKind} (hk : k = .rr ∨ k = .oddsRat)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (outerEstimator k r) (outerMeasure k p₁ p₂) / (assocParam k p₁ p₂) ^ 2 <
      1 / ((r : ℝ) - 1) *
        (1 - transProb k p₁ p₂ * (1 - transProb k p₁ p₂) /
          ((r : ℝ) - 1 + 2 * transProb k p₁ p₂)) := by
  rw [outerEstimator_ratio_fun_eq hk hr, ← odds_transProb_eq_assocParam hk hp₁ hp₂]
  exact ProbabilityTheory.variance_ibsOddsEstimator_div_sq_lt hr (transProb_mem_Ioo k hp₁ hp₂)
    (hasLaw_outerV₁_sub_ratio hk hr hp₁ hp₂) (hasLaw_outerV₂_sub_ratio hk hr hp₁ hp₂)
    (indepFun_outerV₁_sub_outerV₂_sub k hr hp₁ hp₂)

/-- Non-strict relative-MSE bound matching eq. (11) (`\label{eq: rel MSE < RR OR}`) for `rr` and
`oddsRat`. -/
theorem variance_outerEstimator_div_sq_le {k : EstimatorKind} (hk : k = .rr ∨ k = .oddsRat)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (outerEstimator k r) (outerMeasure k p₁ p₂) / (assocParam k p₁ p₂) ^ 2 ≤
      1 / ((r : ℝ) - 1) *
        (1 - transProb k p₁ p₂ * (1 - transProb k p₁ p₂) /
          ((r : ℝ) - 1 + 2 * transProb k p₁ p₂)) :=
  (variance_outerEstimator_div_sq_lt hk hr hp₁ hp₂).le

/-- Uniform (`p`-independent) relative-MSE bound for `rr` and `oddsRat`
(`\label{eq: rel MSE < const RR OR}`): `Var[ζ̂] / ζ² < 1 / (r - 1)`. -/
theorem variance_outerEstimator_div_sq_lt_inv_sub_one {k : EstimatorKind}
    (hk : k = .rr ∨ k = .oddsRat) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (outerEstimator k r) (outerMeasure k p₁ p₂) / (assocParam k p₁ p₂) ^ 2 <
      1 / ((r : ℝ) - 1) := by
  rw [outerEstimator_ratio_fun_eq hk hr, ← odds_transProb_eq_assocParam hk hp₁ hp₂]
  exact ProbabilityTheory.variance_ibsOddsEstimator_div_sq_lt_inv_sub_one hr
    (transProb_mem_Ioo k hp₁ hp₂) (hasLaw_outerV₁_sub_ratio hk hr hp₁ hp₂)
    (hasLaw_outerV₂_sub_ratio hk hr hp₁ hp₂) (indepFun_outerV₁_sub_outerV₂_sub k hr hp₁ hp₂)

/-- Tight MSE bound for `lrr` and `lor` (`\label{eq: MSE < LRR LOR}`). -/
theorem variance_outerEstimator_lt_log {k : EstimatorKind} (hk : k = .lrr ∨ k = .lor) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (outerEstimator k r) (outerMeasure k p₁ p₂) <
      (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) /
          (((r : ℝ) - 1 + transProb k p₁ p₂) * ((r : ℝ) - transProb k p₁ p₂) *
            ((r : ℝ) - 1 / 2)) -
        transProb k p₁ p₂ * (1 - transProb k p₁ p₂) / ((r : ℝ) - 1 / 2) ^ 2 *
          (1 - 1 / (2 * (r : ℝ) - 3))) := by
  rw [outerEstimator_log_fun_eq hk hr, ← ProbabilityTheory.ibsLogOddsVarBound_apply]
  exact ProbabilityTheory.variance_ibsLogOddsEstimator_lt hr (transProb_mem_Ioo k hp₁ hp₂)
    (hasLaw_outerV₁_sub_log hk hr hp₁ hp₂) (hasLaw_outerV₂_sub_log hk hr hp₁ hp₂)
    (indepFun_outerV₁_sub_outerV₂_sub k hr hp₁ hp₂)

/-- Uniform (`p`-independent) MSE bound for `lrr` and `lor`
(`\label{eq: MSE < const LRR LOR}`): `Var[ζ̂] < 1 / (r - 5 / 4)`. -/
theorem variance_outerEstimator_lt_inv_sub_log {k : EstimatorKind} (hk : k = .lrr ∨ k = .lor)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (outerEstimator k r) (outerMeasure k p₁ p₂) < 1 / ((r : ℝ) - 5 / 4) := by
  rw [outerEstimator_log_fun_eq hk hr]
  exact ProbabilityTheory.variance_ibsLogOddsEstimator_lt_inv_sub hr (transProb_mem_Ioo k hp₁ hp₂)
    (hasLaw_outerV₁_sub_log hk hr hp₁ hp₂) (hasLaw_outerV₂_sub_log hk hr hp₁ hp₂)
    (indepFun_outerV₁_sub_outerV₂_sub k hr hp₁ hp₂)

/-- Variance efficiency factor bridge for `rr` and `oddsRat`:
`Var[ζ̂] < ζ² * varianceEffFactor k r p / (r - k.mseConst)`. -/
theorem variance_outerEstimator_lt_varianceEffFactor_ratio {k : EstimatorKind}
    (hk : k = .rr ∨ k = .oddsRat) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (outerEstimator k r) (outerMeasure k p₁ p₂) <
      (assocParam k p₁ p₂) ^ 2 * varianceEffFactor k r (transProb k p₁ p₂) /
        ((r : ℝ) - k.mseConst) := by
  have hlt := variance_outerEstimator_div_sq_lt hk hr hp₁ hp₂
  have hsq : 0 < (assocParam k p₁ p₂) ^ 2 := sq_pos_of_pos (assocParam_pos hk hp₁ hp₂)
  have hrhs : (1 / ((r : ℝ) - 1) *
        (1 - transProb k p₁ p₂ * (1 - transProb k p₁ p₂) /
          ((r : ℝ) - 1 + 2 * transProb k p₁ p₂))) * (assocParam k p₁ p₂) ^ 2 =
      (assocParam k p₁ p₂) ^ 2 * varianceEffFactor k r (transProb k p₁ p₂) /
        ((r : ℝ) - k.mseConst) := by
    rcases hk with rfl | rfl
    · rw [EstimatorKind.mseConst_rr, varianceEffFactor_rr]; ring
    · rw [EstimatorKind.mseConst_oddsRat, varianceEffFactor_oddsRat]; ring
  rw [← hrhs]
  exact (div_lt_iff₀ hsq).mp hlt

/-- Variance efficiency factor bridge for `lrr` and `lor`:
`Var[ζ̂] < varianceEffFactor k r p / (r - k.mseConst)`. -/
theorem variance_outerEstimator_lt_varianceEffFactor_log {k : EstimatorKind}
    (hk : k = .lrr ∨ k = .lor) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (outerEstimator k r) (outerMeasure k p₁ p₂) <
      varianceEffFactor k r (transProb k p₁ p₂) / ((r : ℝ) - k.mseConst) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc : (r : ℝ) - 5 / 4 ≠ 0 := by linarith
  have h2 : (r : ℝ) - 1 / 2 ≠ 0 := by linarith
  have h3 : (r : ℝ) - 3 / 2 ≠ 0 := by linarith
  have h23 : 2 * (r : ℝ) - 3 ≠ 0 := by linarith
  have hp := transProb_mem_Ioo k hp₁ hp₂
  have hp1 : (r : ℝ) - 1 + transProb k p₁ p₂ ≠ 0 := by linarith [hp.1]
  have hp2 : (r : ℝ) - transProb k p₁ p₂ ≠ 0 := by linarith [hp.2]
  have hvef : ∀ p : ℝ, (r : ℝ) - 1 + p ≠ 0 → (r : ℝ) - p ≠ 0 →
      (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
        p * (1 - p) / ((r : ℝ) - 1 / 2) ^ 2 * (1 - 1 / (2 * (r : ℝ) - 3))) =
      ((((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
        (p * (1 - p) * ((r : ℝ) - 2) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 / 2) ^ 2 * ((r : ℝ) - 3 / 2))) / ((r : ℝ) - 5 / 4) := by
    intro p hq1 hq2
    have hmul : (1 - 1 / (2 * (r : ℝ) - 3)) = (2 * ((r : ℝ) - 2)) / (2 * ((r : ℝ) - 3 / 2)) := by
      field_simp [h23, h3]; ring
    have ht1 : ((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) =
        (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) / ((r : ℝ) - 5 / 4) := by
      rw [div_right_comm, mul_div_cancel_right₀ _ hc]
    have ht2 : p * (1 - p) / ((r : ℝ) - 1 / 2) ^ 2 * (1 - 1 / (2 * (r : ℝ) - 3)) =
        (p * (1 - p) * ((r : ℝ) - 2) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 / 2) ^ 2 * ((r : ℝ) - 3 / 2)) / ((r : ℝ) - 5 / 4) := by
      rw [hmul, div_right_comm, mul_div_cancel_right₀ _ hc]
      have hsub : (2 * ((r : ℝ) - 2)) / (2 * ((r : ℝ) - 3 / 2)) =
          ((r : ℝ) - 2) / ((r : ℝ) - 3 / 2) :=
        mul_div_mul_left _ _ two_ne_zero
      rw [hsub, div_mul_div_comm, mul_assoc]
    rw [ht1, ht2, sub_div]
  have hid : (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) /
          (((r : ℝ) - 1 + transProb k p₁ p₂) * ((r : ℝ) - transProb k p₁ p₂) *
            ((r : ℝ) - 1 / 2)) -
        transProb k p₁ p₂ * (1 - transProb k p₁ p₂) / ((r : ℝ) - 1 / 2) ^ 2 *
          (1 - 1 / (2 * (r : ℝ) - 3))) =
      varianceEffFactor k r (transProb k p₁ p₂) / ((r : ℝ) - k.mseConst) := by
    rcases hk with rfl | rfl
    · rw [EstimatorKind.mseConst_lrr, varianceEffFactor_lrr]
      exact hvef _ hp1 hp2
    · rw [EstimatorKind.mseConst_lor, varianceEffFactor_lor]
      exact hvef _ hp1 hp2
  rw [← hid]
  exact variance_outerEstimator_lt_log hk hr hp₁ hp₂

/-- Guaranteed target relative MSE `< A` for `rr` and `oddsRat` at `r = targetSuccesses k A`. -/
theorem variance_outerEstimator_targetSuccesses_div_sq_lt {k : EstimatorKind}
    (hk : k = .rr ∨ k = .oddsRat) {A : ℝ} (hA : 0 < A) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (outerEstimator k (targetSuccesses k A)) (outerMeasure k p₁ p₂) /
        (assocParam k p₁ p₂) ^ 2 < A := by
  have hr := two_le_targetSuccesses k hA
  have hlt := variance_outerEstimator_div_sq_lt_inv_sub_one hk hr hp₁ hp₂
  have hceil := one_div_add_mseConst_le_targetSuccesses k A
  have hμ : k.mseConst = 1 := by rcases hk with rfl | rfl <;> simp
  rw [hμ] at hceil
  have hle : 1 / ((targetSuccesses k A : ℝ) - 1) ≤ A := by
    calc 1 / ((targetSuccesses k A : ℝ) - 1) ≤ 1 / (1 / A) :=
          one_div_le_one_div_of_le (one_div_pos.mpr hA) (by linarith)
      _ = A := one_div_one_div A
  exact hlt.trans_le hle

/-- Guaranteed target MSE `< A` for `lrr` and `lor` at `r = targetSuccesses k A`. -/
theorem variance_outerEstimator_targetSuccesses_lt {k : EstimatorKind}
    (hk : k = .lrr ∨ k = .lor) {A : ℝ} (hA : 0 < A) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (outerEstimator k (targetSuccesses k A)) (outerMeasure k p₁ p₂) < A := by
  have hr := two_le_targetSuccesses k hA
  have hlt := variance_outerEstimator_lt_inv_sub_log hk hr hp₁ hp₂
  have hceil := one_div_add_mseConst_le_targetSuccesses k A
  have hμ : k.mseConst = 5 / 4 := by rcases hk with rfl | rfl <;> simp
  rw [hμ] at hceil
  have hle : 1 / ((targetSuccesses k A : ℝ) - 5 / 4) ≤ A := by
    calc 1 / ((targetSuccesses k A : ℝ) - 5 / 4) ≤ 1 / (1 / A) :=
          one_div_le_one_div_of_le (one_div_pos.mpr hA) (by linarith)
      _ = A := one_div_one_div A
  exact hlt.trans_le hle

/-! ### Uniform positive variance lower bounds via Cauchy–Schwarz -/

private lemma hasLaw_natCast_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : Ω → ℕ} {r p : ℝ}
    (hK : HasLaw K (TauCeti.Probability.negativeBinomialMeasure r p) P) :
    HasLaw (fun ω ↦ (K ω : ℝ))
      ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P :=
  (hasLaw_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).fun_comp hK

private lemma integrable_mul_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * g x) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hdom : Integrable (fun x ↦ (f x) ^ 2 + (g x) ^ 2) μ :=
    hf.integrable_sq.add hg.integrable_sq
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

private lemma variance_ibsOddsEstimator_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure ((r + 1 : ℕ) : ℝ) p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    (p / (1 - p)) ^ 2 / ((r : ℝ) + 1) ≤
      variance (fun ω ↦ ProbabilityTheory.ibsOddsEstimator r (K₁ ω) (K₂ ω)) P := by
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_succ_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  let X : Ω → ℝ := fun ω ↦ (((r + K₁ ω : ℕ) : ℝ))⁻¹
  let Y : Ω → ℝ := fun ω ↦ ((r - 1 + K₂ ω : ℕ) : ℝ)
  let c : ℝ := (r : ℝ) / ((r - 1 : ℕ) : ℝ)
  have hX_aesm : AEStronglyMeasurable X P :=
    ((measurable_of_countable (fun k : ℕ ↦ (((r + k : ℕ) : ℝ))⁻¹)).comp_aemeasurable
      hK₁.aemeasurable).aestronglyMeasurable
  have hX_mem : MemLp X 2 P :=
    MemLp.of_bound hX_aesm 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ r + K₁ ω by omega)))
  have hK₁_real := hasLaw_natCast_of_hasLaw hK₁
  have hK₂_real := hasLaw_natCast_of_hasLaw hK₂
  have hK₁_mem : MemLp (fun ω ↦ (K₁ ω : ℝ)) 2 P :=
    hK₁_real.memLp (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2)
  have hK₂_mem : MemLp (fun ω ↦ (K₂ ω : ℝ)) 2 P :=
    hK₂_real.memLp (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2)
  have hY_eq : Y = fun ω ↦ ((r - 1 : ℕ) : ℝ) + (K₂ ω : ℝ) := by
    ext ω; dsimp [Y]; push_cast; ring
  have hY_mem : MemLp Y 2 P := by
    rw [hY_eq]; exact (memLp_const _).add hK₂_mem
  have hXY_eq : (fun ω ↦ ProbabilityTheory.ibsOddsEstimator r (K₁ ω) (K₂ ω)) =
      fun ω ↦ c * (X ω * Y ω) := by
    ext ω; rw [ProbabilityTheory.ibsOddsEstimator_apply]; dsimp [c, X, Y]; ring
  have hEst_mem := ProbabilityTheory.memLp_ibsOddsEstimator hr hp hK₁ hK₂
  have hXY_mem : MemLp (fun ω ↦ X ω * Y ω) 2 P :=
    (hEst_mem.const_mul c⁻¹).ae_eq (Filter.Eventually.of_forall fun ω ↦ by
      change c⁻¹ * (fun ω ↦ ProbabilityTheory.ibsOddsEstimator r (K₁ ω) (K₂ ω)) ω = X ω * Y ω
      rw [hXY_eq]; field_simp [c, hr_pos.ne', hr1_pos.ne'])
  have hindXY : IndepFun X Y P :=
    hind.comp (measurable_of_countable (fun k : ℕ ↦ (((r + k : ℕ) : ℝ))⁻¹))
      (measurable_of_countable (fun k : ℕ ↦ ((r - 1 + k : ℕ) : ℝ)))
  have hindXY_sq : IndepFun (fun ω ↦ (X ω) ^ 2) (fun ω ↦ (Y ω) ^ 2) P :=
    hindXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hX_sq_aesm : AEStronglyMeasurable (fun ω ↦ (X ω) ^ 2) P :=
    (continuous_pow 2).comp_aestronglyMeasurable hX_mem.aestronglyMeasurable
  have hY_sq_aesm : AEStronglyMeasurable (fun ω ↦ (Y ω) ^ 2) P :=
    (continuous_pow 2).comp_aestronglyMeasurable hY_mem.aestronglyMeasurable
  have hvar_prod :
      variance X P * (∫ ω, Y ω ∂P) ^ 2 + (∫ ω, X ω ∂P) ^ 2 * variance Y P ≤
        variance (fun ω ↦ X ω * Y ω) P := by
    have hvXY := variance_eq_sub hXY_mem
    have hvX := variance_eq_sub hX_mem
    have hvY := variance_eq_sub hY_mem
    have hint1 := hindXY.integral_mul_eq_mul_integral hX_mem.aestronglyMeasurable
      hY_mem.aestronglyMeasurable
    have hint2 := hindXY_sq.integral_mul_eq_mul_integral hX_sq_aesm hY_sq_aesm
    change variance (fun ω ↦ X ω * Y ω) P =
        (∫ ω, (X ω * Y ω) ^ 2 ∂P) - (∫ ω, X ω * Y ω ∂P) ^ 2 at hvXY
    change variance X P = (∫ ω, (X ω) ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 at hvX
    change variance Y P = (∫ ω, (Y ω) ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2 at hvY
    have hsq : (fun ω ↦ (X ω * Y ω) ^ 2) = fun ω ↦ (X ω) ^ 2 * (Y ω) ^ 2 := by
      ext ω; ring
    rw [hsq] at hvXY
    change ∫ ω, X ω * Y ω ∂P = (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) at hint1
    change ∫ ω, (X ω) ^ 2 * (Y ω) ^ 2 ∂P = (∫ ω, (X ω) ^ 2 ∂P) * (∫ ω, (Y ω) ^ 2 ∂P) at hint2
    rw [hvXY, hint1, hint2,
      show ∫ ω, (X ω) ^ 2 ∂P = variance X P + (∫ ω, X ω ∂P) ^ 2 by linarith,
      show ∫ ω, (Y ω) ^ 2 ∂P = variance Y P + (∫ ω, Y ω ∂P) ^ 2 by linarith]
    nlinarith [variance_nonneg X P, variance_nonneg Y P]
  have hEX : ∫ ω, X ω ∂P = p / (r : ℝ) := by
    rw [show X = (fun k : ℕ ↦ (((r + k : ℕ) : ℝ))⁻¹) ∘ K₁ from rfl,
      hK₁.integral_comp (measurable_of_countable _).aestronglyMeasurable,
      Nat.cast_add, Nat.cast_one,
      ProbabilityTheory.integral_inv_add_negativeBinomialMeasure hr1 hp]
  have hEK₁ : ∫ ω, (K₁ ω : ℝ) ∂P = ((r + 1 : ℕ) : ℝ) * (1 - p) / p :=
    TauCeti.Probability.integral_of_hasLaw_map_cast_negativeBinomialMeasure hK₁_real
      (Nat.cast_nonneg _) hp.1 hp.2.le
  have hVarK₁ : variance (fun ω ↦ (K₁ ω : ℝ)) P = ((r + 1 : ℕ) : ℝ) * (1 - p) / p ^ 2 :=
    TauCeti.Probability.variance_of_hasLaw_map_cast_negativeBinomialMeasure hK₁_real
      (Nat.cast_nonneg _) hp.1 hp.2.le
  have hEK₂ : ∫ ω, (K₂ ω : ℝ) ∂P = ((r - 1 : ℕ) : ℝ) * p / (1 - p) := by
    simpa [show 1 - (1 - p) = p by ring] using
      TauCeti.Probability.integral_of_hasLaw_map_cast_negativeBinomialMeasure hK₂_real
        (Nat.cast_nonneg _) hq.1 hq.2.le
  have hEY : ∫ ω, Y ω ∂P = ((r - 1 : ℕ) : ℝ) / (1 - p) := by
    rw [hY_eq, integral_add (integrable_const _) (hK₂_mem.integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hEK₂]
    field_simp [hq.1.ne']; ring
  have hVarY : variance Y P = ((r - 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 := by
    rw [hY_eq, variance_const_add hK₂_mem.aestronglyMeasurable]
    simpa [show 1 - (1 - p) = p by ring] using
      TauCeti.Probability.variance_of_hasLaw_map_cast_negativeBinomialMeasure hK₂_real
        (Nat.cast_nonneg _) hq.1 hq.2.le
  have hVarX_ge : (1 - p) * p ^ 2 / ((r : ℝ) ^ 2 * ((r : ℝ) + 1)) ≤ variance X P := by
    let μ₁ : ℝ := ((r + 1 : ℕ) : ℝ) * (1 - p) / p
    let β : ℝ := p ^ 2 / ((r : ℝ) * ((r : ℝ) + 1))
    let D : Ω → ℝ := fun ω ↦ X ω - p / (r : ℝ)
    let U : Ω → ℝ := fun ω ↦ (K₁ ω : ℝ) - μ₁
    have hD_mem : MemLp D 2 P := hX_mem.sub (memLp_const _)
    have hU_mem : MemLp U 2 P := hK₁_mem.sub (memLp_const _)
    have hD_sq : ∫ ω, (D ω) ^ 2 ∂P = variance X P := by
      rw [variance_eq_integral hX_mem.aestronglyMeasurable.aemeasurable, hEX]
    have hU_sq : ∫ ω, (U ω) ^ 2 ∂P = ((r + 1 : ℕ) : ℝ) * (1 - p) / p ^ 2 := by
      rw [← hVarK₁, variance_eq_integral hK₁_mem.aestronglyMeasurable.aemeasurable, hEK₁]
    have hDU_prod : ∀ ω, X ω * (K₁ ω : ℝ) = 1 - (r : ℝ) * X ω := fun ω ↦ by
      have hne : ((r + K₁ ω : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [X]
      rw [show (K₁ ω : ℝ) = ((r + K₁ ω : ℕ) : ℝ) - (r : ℝ) by push_cast; ring]
      field_simp [hne]
    have hDU_int : ∫ ω, D ω * U ω ∂P = -(1 - p) / (r : ℝ) := by
      have hiX := hX_mem.integrable one_le_two
      have hiK := hK₁_mem.integrable one_le_two
      let f₁ : Ω → ℝ := fun _ ↦ 1
      let f₂ : Ω → ℝ := fun ω ↦ ((r : ℝ) + μ₁) * X ω
      let f₃ : Ω → ℝ := fun ω ↦ (p / (r : ℝ)) * (K₁ ω : ℝ)
      let f₄ : Ω → ℝ := fun _ ↦ (p / (r : ℝ)) * μ₁
      have hf₁ : Integrable f₁ P := integrable_const _
      have hf₂ : Integrable f₂ P := hiX.const_mul _
      have hf₃ : Integrable f₃ P := hiK.const_mul _
      have hf₄ : Integrable f₄ P := integrable_const _
      calc ∫ ω, D ω * U ω ∂P
          = ∫ ω, (f₁ ω - f₂ ω - f₃ ω) + f₄ ω ∂P := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            dsimp [D, U, f₁, f₂, f₃, f₄]
            have hmul : X ω * (K₁ ω : ℝ) = 1 - (r : ℝ) * X ω := hDU_prod ω
            linarith
        _ = (∫ ω, f₁ ω - f₂ ω - f₃ ω ∂P) + ∫ ω, f₄ ω ∂P :=
            integral_add (f := fun ω ↦ f₁ ω - f₂ ω - f₃ ω) (g := f₄) ((hf₁.sub hf₂).sub hf₃) hf₄
        _ = ((∫ ω, f₁ ω - f₂ ω ∂P) - ∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P := by
            rw [integral_sub (f := fun ω ↦ f₁ ω - f₂ ω) (g := f₃) (hf₁.sub hf₂) hf₃]
        _ = (((∫ ω, f₁ ω ∂P) - ∫ ω, f₂ ω ∂P) - ∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P := by
            rw [integral_sub (f := f₁) (g := f₂) hf₁ hf₂]
        _ = -(1 - p) / (r : ℝ) := by
            dsimp only [f₁, f₂, f₃, f₄]
            rw [integral_const_mul, integral_const_mul, integral_const, integral_const,
              probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul, hEX, hEK₁]
            dsimp [μ₁]; rw [Nat.cast_add, Nat.cast_one]
            field_simp [hp.1.ne', hr_pos.ne']; ring
    have h_sq_nonneg : 0 ≤ ∫ ω, (D ω + β * U ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hi_prod : Integrable (fun ω ↦ D ω * U ω) P := integrable_mul_of_memLp_two hD_mem hU_mem
    have h_expand : (∫ ω, (D ω + β * U ω) ^ 2 ∂P) =
        (∫ ω, (D ω) ^ 2 ∂P) + 2 * β * (∫ ω, D ω * U ω ∂P) +
          β ^ 2 * (∫ ω, (U ω) ^ 2 ∂P) := by
      let g₁ : Ω → ℝ := fun ω ↦ (D ω) ^ 2
      let g₂ : Ω → ℝ := fun ω ↦ (2 * β) * (D ω * U ω)
      let g₃ : Ω → ℝ := fun ω ↦ β ^ 2 * (U ω) ^ 2
      have hg₁ : Integrable g₁ P := hD_mem.integrable_sq
      have hg₂ : Integrable g₂ P := hi_prod.const_mul _
      have hg₃ : Integrable g₃ P := hU_mem.integrable_sq.const_mul _
      calc ∫ ω, (D ω + β * U ω) ^ 2 ∂P
          = ∫ ω, (g₁ ω + g₂ ω) + g₃ ω ∂P := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            dsimp [g₁, g₂, g₃]; ring
        _ = (∫ ω, g₁ ω + g₂ ω ∂P) + ∫ ω, g₃ ω ∂P :=
            integral_add (f := fun ω ↦ g₁ ω + g₂ ω) (g := g₃) (hg₁.add hg₂) hg₃
        _ = (∫ ω, g₁ ω ∂P) + (∫ ω, g₂ ω ∂P) + ∫ ω, g₃ ω ∂P := by
            rw [integral_add (f := g₁) (g := g₂) hg₁ hg₂]
        _ = (∫ ω, (D ω) ^ 2 ∂P) + 2 * β * (∫ ω, D ω * U ω ∂P) +
              β ^ 2 * (∫ ω, (U ω) ^ 2 ∂P) := by
            dsimp only [g₁, g₂, g₃]; rw [integral_const_mul, integral_const_mul]
    rw [h_expand, hD_sq, hDU_int, hU_sq, Nat.cast_add, Nat.cast_one] at h_sq_nonneg
    have hsimp : 2 * β * (-(1 - p) / (r : ℝ)) +
          β ^ 2 * (((r : ℝ) + 1) * (1 - p) / p ^ 2) =
        -((1 - p) * p ^ 2 / ((r : ℝ) ^ 2 * ((r : ℝ) + 1))) := by
      dsimp [β]
      field_simp [hr_pos.ne', hp.1.ne', (by linarith : (r : ℝ) + 1 ≠ 0)]
      ring
    linarith
  have hcomb :
      c ^ 2 * (((1 - p) * p ^ 2 / ((r : ℝ) ^ 2 * ((r : ℝ) + 1))) *
          (((r - 1 : ℕ) : ℝ) / (1 - p)) ^ 2 +
        (p / (r : ℝ)) ^ 2 * (((r - 1 : ℕ) : ℝ) * p / (1 - p) ^ 2)) ≤
      variance (fun ω ↦ ProbabilityTheory.ibsOddsEstimator r (K₁ ω) (K₂ ω)) P := by
    rw [hXY_eq, ProbabilityTheory.variance_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    rw [hEY, hEX, hVarY] at hvar_prod
    have hadd := add_le_add
      (mul_le_mul_of_nonneg_right hVarX_ge (sq_nonneg (((r - 1 : ℕ) : ℝ) / (1 - p))))
      (le_refl ((p / (r : ℝ)) ^ 2 * (((r - 1 : ℕ) : ℝ) * p / (1 - p) ^ 2)))
    exact hadd.trans hvar_prod
  have hlow : (p / (1 - p)) ^ 2 / ((r : ℝ) + 1) ≤
      c ^ 2 * (((1 - p) * p ^ 2 / ((r : ℝ) ^ 2 * ((r : ℝ) + 1))) *
          (((r - 1 : ℕ) : ℝ) / (1 - p)) ^ 2 +
        (p / (r : ℝ)) ^ 2 * (((r - 1 : ℕ) : ℝ) * p / (1 - p) ^ 2)) := by
    have hsplit : c ^ 2 * (((1 - p) * p ^ 2 / ((r : ℝ) ^ 2 * ((r : ℝ) + 1))) *
          (((r - 1 : ℕ) : ℝ) / (1 - p)) ^ 2 +
        (p / (r : ℝ)) ^ 2 * (((r - 1 : ℕ) : ℝ) * p / (1 - p) ^ 2)) =
        (p / (1 - p)) ^ 2 * ((1 - p) / ((r : ℝ) + 1) + p / ((r : ℝ) - 1)) := by
      dsimp [c]; rw [hr1_cast]
      have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
      field_simp [hr_pos.ne', hr1_ne, hq.1.ne', (by linarith : (r : ℝ) + 1 ≠ 0)]
    have hcmp : p / ((r : ℝ) + 1) ≤ p / ((r : ℝ) - 1) :=
      div_le_div_of_nonneg_left hp.1.le
        (by linarith [show (2 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]) (by linarith)
    have hsum : (p / (1 - p)) ^ 2 / ((r : ℝ) + 1) =
        (p / (1 - p)) ^ 2 * ((1 - p) / ((r : ℝ) + 1) + p / ((r : ℝ) + 1)) := by
      field_simp [hq.1.ne', (by linarith : (r : ℝ) + 1 ≠ 0)]; ring
    rw [hsplit, hsum]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hcmp) (sq_nonneg _)
  exact hlow.trans hcomb

/-- Uniform positive variance lower bound for `rr` and `oddsRat`:
`ζ² / (r + 1) ≤ Var[outerEstimator k r]` for `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`. -/
theorem variance_outerEstimator_ge_ratio {k : EstimatorKind} (hk : k = .rr ∨ k = .oddsRat)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (assocParam k p₁ p₂) ^ 2 / ((r : ℝ) + 1) ≤
      variance (outerEstimator k r) (outerMeasure k p₁ p₂) := by
  rw [outerEstimator_ratio_fun_eq hk hr, ← odds_transProb_eq_assocParam hk hp₁ hp₂]
  exact variance_ibsOddsEstimator_ge hr (transProb_mem_Ioo k hp₁ hp₂)
    (hasLaw_outerV₁_sub_ratio hk hr hp₁ hp₂) (hasLaw_outerV₂_sub_ratio hk hr hp₁ hp₂)
    (indepFun_outerV₁_sub_outerV₂_sub k hr hp₁ hp₂)

private lemma harmonic_cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]; push_cast
    linarith [show (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ by positivity]

private lemma harmonic_add_le (m k : ℕ) :
    (harmonic (m + k) : ℝ) ≤ (harmonic m : ℝ) + (k : ℝ) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, harmonic_succ]; push_cast
    have hge : (1 : ℝ) ≤ (m : ℝ) + (j : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
    have h1 : (((m : ℝ) + (j : ℝ) + 1)⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ hge
    linarith

private lemma memLp_natCast_negBin (r : ℝ) (_hr : 0 ≤ r) {p : ℝ} (_hp : p ∈ Ioo 0 1)
    (q : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) q (TauCeti.Probability.negativeBinomialMeasure r p) := by
  have hid : MemLp id (q : ℝ≥0)
      (Measure.map (Nat.cast : ℕ → ℝ) (TauCeti.Probability.negativeBinomialMeasure r p)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure q
  exact (memLp_map_measure_iff hid.aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mp hid

private lemma memLp_harmonic_add_negBin (m : ℕ) {r p : ℝ} (hr : 0 ≤ r) (hp : p ∈ Ioo 0 1)
    (q : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (harmonic (m + k) : ℝ)) q
      (TauCeti.Probability.negativeBinomialMeasure r p) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp.1 hp.2.le
  refine MemLp.mono ((memLp_const (harmonic m : ℝ)).add (memLp_natCast_negBin r hr hp q))
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun k ↦ ?_)
  change |(harmonic (m + k) : ℝ)| ≤ |(harmonic m : ℝ) + (k : ℝ)|
  rw [abs_of_nonneg (harmonic_cast_nonneg _),
    abs_of_nonneg (add_nonneg (harmonic_cast_nonneg _) (Nat.cast_nonneg k))]
  exact harmonic_add_le m k

private lemma integral_negBin_eq_tsum {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    (f : ℕ → ℝ) :
    ∫ k, f k ∂(TauCeti.Probability.negativeBinomialMeasure r p) =
      ∑' k : ℕ, TauCeti.Probability.negativeBinomialWeightReal r p k * f k := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  have hc : ∀ k, TauCeti.Probability.negativeBinomialWeight r p k ≠ ∞ := fun k ↦
    TauCeti.Probability.negativeBinomialMeasure_singleton hr hp hp1 k ▸ measure_ne_top _ _
  rw [TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac hr hp hp1, integral_sum_dirac hc]
  simp_rw [TauCeti.Probability.negativeBinomialWeight_toReal hr hp.le hp1, smul_eq_mul]

private lemma multichoose_nat_eq_choose {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (Ring.multichoose (r : ℝ) k : ℝ) = (Nat.choose (r - 1 + k) (r - 1) : ℝ) := by
  rw [Ring.multichoose_eq, show (r : ℝ) + (k : ℝ) - 1 = ((r - 1 + k : ℕ) : ℝ) by
    linarith [show ((r - 1 + k : ℕ) : ℝ) + 1 = (r : ℝ) + (k : ℝ) by
      exact_mod_cast (show r - 1 + k + 1 = r + k by omega)],
    Ring.choose_natCast, Nat.choose_symm_add]

private lemma negBinWeightReal_mul_add {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p) (k : ℕ) :
    TauCeti.Probability.negativeBinomialWeightReal (r : ℝ) p k * ((r + k : ℕ) : ℝ) =
      ((r : ℝ) / p) *
        TauCeti.Probability.negativeBinomialWeightReal ((r : ℝ) + 1) p k := by
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr0.le k,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by linarith) k,
    show Real.rpow p ((r : ℝ) + 1) = Real.rpow p (r : ℝ) * p by
      change p ^ ((r : ℝ) + 1) = p ^ (r : ℝ) * p
      rw [Real.rpow_add hp, Real.rpow_one],
    multichoose_nat_eq_choose hr k,
    show (Ring.multichoose ((r : ℝ) + 1) k : ℝ) = (Nat.choose (r + k) r : ℝ) by
      simpa [Nat.cast_add, Nat.cast_one] using multichoose_nat_eq_choose (r := r + 1) (by omega) k]
  have hcomb : (Nat.choose (r - 1 + k) (r - 1) : ℝ) * ((r + k : ℕ) : ℝ) =
      (r : ℝ) * (Nat.choose (r + k) r : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (r - 1 + k) (r - 1)
    rw [show r - 1 + k + 1 = r + k by omega, show r - 1 + 1 = r by omega] at h
    exact_mod_cast (by linarith :
      Nat.choose (r - 1 + k) (r - 1) * (r + k) = r * Nat.choose (r + k) r)
  calc (Nat.choose (r - 1 + k) (r - 1) : ℝ) * Real.rpow p (r : ℝ) * (1 - p) ^ k *
        ((r + k : ℕ) : ℝ)
      = ((Nat.choose (r - 1 + k) (r - 1) : ℝ) * ((r + k : ℕ) : ℝ)) *
          (Real.rpow p (r : ℝ) * (1 - p) ^ k) := by ring
    _ = ((r : ℝ) * (Nat.choose (r + k) r : ℝ)) * (Real.rpow p (r : ℝ) * (1 - p) ^ k) := by
        rw [hcomb]
    _ = ((r : ℝ) / p) * ((Nat.choose (r + k) r : ℝ) * (Real.rpow p (r : ℝ) * p) *
          (1 - p) ^ k) := by
        field_simp [hp.ne']

private lemma variance_harmonic_add_negativeBinomialMeasure_ge {r : ℕ} (hr : 1 ≤ r) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    (1 - p) / (r : ℝ) ≤
      variance (fun k : ℕ ↦ (harmonic (r - 1 + k) : ℝ))
        (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let ν := TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p
  let ν1 := TauCeti.Probability.negativeBinomialMeasure ((r : ℝ) + 1) p
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr0 hp.1 hp.2.le
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by linarith :
    (0 : ℝ) ≤ (r : ℝ) + 1) hp.1 hp.2.le
  let H : ℕ → ℝ := fun k ↦ (harmonic (r - 1 + k) : ℝ)
  let T : ℕ → ℝ := fun k ↦ ((r + k : ℕ) : ℝ)
  let μH : ℝ := (harmonic (r - 1) : ℝ) - Real.log p
  let μT : ℝ := (r : ℝ) / p
  have hH_mem : MemLp H 2 ν := memLp_harmonic_add_negBin (r - 1) hr0 hp 2
  have hT_eq : T = fun k : ℕ ↦ (r : ℝ) + (k : ℝ) := by ext k; dsimp [T]; push_cast; ring
  have hT_mem : MemLp T 2 ν := by
    rw [hT_eq]; exact (memLp_const _).add (memLp_natCast_negBin (r : ℝ) hr0 hp 2)
  have hK_int : ∫ k : ℕ, (k : ℝ) ∂ν = (r : ℝ) * (1 - p) / p :=
    (integral_map (measurable_of_countable _).aemeasurable
      measurable_id.aestronglyMeasurable).symm.trans
      (TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr0 hp.1 hp.2.le)
  have hK_var : variance (fun k : ℕ ↦ (k : ℝ)) ν = (r : ℝ) * (1 - p) / p ^ 2 := by
    have hlaw : HasLaw (Nat.cast : ℕ → ℝ) (ν.map (Nat.cast : ℕ → ℝ)) ν :=
      hasLaw_map (measurable_of_countable _).aemeasurable
    rw [hlaw.variance_eq]
    exact TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr0 hp.1 hp.2.le
  have hET : ∫ k, T k ∂ν = μT := by
    rw [hT_eq, integral_add (integrable_const _) ((memLp_natCast_negBin (r : ℝ) hr0 hp 1).integrable
        le_rfl), integral_const, probReal_univ, smul_eq_mul, one_mul, hK_int]
    dsimp [μT]; field_simp [hp.1.ne']; ring
  have hVarT : variance T ν = (r : ℝ) * (1 - p) / p ^ 2 := by
    rw [hT_eq, variance_const_add (memLp_natCast_negBin (r : ℝ) hr0 hp 2).aestronglyMeasurable,
      hK_var]
  have hEH : ∫ k, H k ∂ν = μH :=
    ProbabilityTheory.integral_harmonic_add_negativeBinomialMeasure hr hp
  have hTH_int : ∫ k, T k * H k ∂ν = μT * μH + (1 - p) / p := by
    have hH1 : ∫ k, H k ∂ν1 = μH + (1 - p) / (r : ℝ) := by
      have hsucc : H = fun k ↦ (harmonic (r + k) : ℝ) - (((r + k : ℕ) : ℝ))⁻¹ := by
        ext k; dsimp [H]
        have heq : r + k = (r - 1 + k) + 1 := by omega
        rw [heq, harmonic_succ]; push_cast
        have hrc : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hr
        linarith
      have hi_harm : Integrable (fun k : ℕ ↦ (harmonic (r + k) : ℝ)) ν1 :=
        (memLp_harmonic_add_negBin r (by linarith) hp 1).integrable le_rfl
      have hi_inv : Integrable (fun k : ℕ ↦ (((r + k : ℕ) : ℝ))⁻¹) ν1 := by
        refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun k ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ r + k by omega))
      have hint_harm : ∫ k, (harmonic (r + k) : ℝ) ∂ν1 = (harmonic r : ℝ) - Real.log p := by
        have h := ProbabilityTheory.integral_harmonic_add_negativeBinomialMeasure
          (r := r + 1) (by omega) hp
        simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using h
      have hint_inv : ∫ k, (((r + k : ℕ) : ℝ))⁻¹ ∂ν1 = p / (r : ℝ) := by
        have h := ProbabilityTheory.integral_inv_add_negativeBinomialMeasure hr hp
        simpa only [Nat.cast_add, Nat.cast_one] using h
      have hharm_r : (harmonic r : ℝ) = (harmonic (r - 1) : ℝ) + (r : ℝ)⁻¹ := by
        have heq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
        conv_lhs => rw [heq, harmonic_succ]
        push_cast
        rw [show ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) by exact_mod_cast Nat.sub_add_cancel hr]
      rw [hsucc, integral_sub hi_harm hi_inv, hint_harm, hint_inv, hharm_r]
      dsimp [μH]; ring
    rw [integral_negBin_eq_tsum hr0 hp.1 hp.2.le,
      show (fun k : ℕ ↦ TauCeti.Probability.negativeBinomialWeightReal (r : ℝ) p k *
          (T k * H k)) =
        fun k : ℕ ↦ ((r : ℝ) / p) *
          (TauCeti.Probability.negativeBinomialWeightReal ((r : ℝ) + 1) p k * H k) from
        funext fun k ↦ by
          rw [← mul_assoc, negBinWeightReal_mul_add hr hp.1 k, mul_assoc],
      tsum_mul_left, ← integral_negBin_eq_tsum (by linarith) hp.1 hp.2.le, hH1]
    dsimp [μT]; field_simp [hp.1.ne', hr_pos.ne']
  let D : ℕ → ℝ := fun k ↦ H k - μH
  let U : ℕ → ℝ := fun k ↦ T k - μT
  let β : ℝ := p / (r : ℝ)
  have hD_mem : MemLp D 2 ν := hH_mem.sub (memLp_const _)
  have hU_mem : MemLp U 2 ν := hT_mem.sub (memLp_const _)
  have hD_sq : ∫ k, (D k) ^ 2 ∂ν = variance H ν := by
    rw [variance_eq_integral hH_mem.aestronglyMeasurable.aemeasurable, hEH]
  have hU_sq : ∫ k, (U k) ^ 2 ∂ν = (r : ℝ) * (1 - p) / p ^ 2 := by
    rw [← hVarT, variance_eq_integral hT_mem.aestronglyMeasurable.aemeasurable, hET]
  have hi_TH : Integrable (fun k ↦ T k * H k) ν := integrable_mul_of_memLp_two hT_mem hH_mem
  have hi_DU : Integrable (fun k ↦ D k * U k) ν := integrable_mul_of_memLp_two hD_mem hU_mem
  have hDU_int : ∫ k, D k * U k ∂ν = (1 - p) / p := by
    have hiT := hT_mem.integrable one_le_two
    have hiH := hH_mem.integrable one_le_two
    let f₁ : ℕ → ℝ := fun k ↦ T k * H k
    let f₂ : ℕ → ℝ := fun k ↦ μH * T k
    let f₃ : ℕ → ℝ := fun k ↦ μT * H k
    let f₄ : ℕ → ℝ := fun _ ↦ μH * μT
    have hf₂ : Integrable f₂ ν := hiT.const_mul _
    have hf₃ : Integrable f₃ ν := hiH.const_mul _
    have hf₄ : Integrable f₄ ν := integrable_const _
    calc ∫ k, D k * U k ∂ν
        = ∫ k, (f₁ k - f₂ k - f₃ k) + f₄ k ∂ν := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
          dsimp [D, U, f₁, f₂, f₃, f₄]; ring
      _ = (∫ k, f₁ k - f₂ k - f₃ k ∂ν) + ∫ k, f₄ k ∂ν :=
          integral_add (f := fun k ↦ f₁ k - f₂ k - f₃ k) (g := f₄) ((hi_TH.sub hf₂).sub hf₃) hf₄
      _ = ((∫ k, f₁ k - f₂ k ∂ν) - ∫ k, f₃ k ∂ν) + ∫ k, f₄ k ∂ν := by
          rw [integral_sub (f := fun k ↦ f₁ k - f₂ k) (g := f₃) (hi_TH.sub hf₂) hf₃]
      _ = (((∫ k, f₁ k ∂ν) - ∫ k, f₂ k ∂ν) - ∫ k, f₃ k ∂ν) + ∫ k, f₄ k ∂ν := by
          rw [integral_sub (f := f₁) (g := f₂) hi_TH hf₂]
      _ = (1 - p) / p := by
          dsimp only [f₁, f₂, f₃, f₄]
          rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
            one_mul, hTH_int, hET, hEH]
          ring
  have h_sq_nonneg : 0 ≤ ∫ k, (D k - β * U k) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have h_expand : (∫ k, (D k - β * U k) ^ 2 ∂ν) =
      (∫ k, (D k) ^ 2 ∂ν) - 2 * β * (∫ k, D k * U k ∂ν) + β ^ 2 * (∫ k, (U k) ^ 2 ∂ν) := by
    let g₁ : ℕ → ℝ := fun k ↦ (D k) ^ 2
    let g₂ : ℕ → ℝ := fun k ↦ (2 * β) * (D k * U k)
    let g₃ : ℕ → ℝ := fun k ↦ β ^ 2 * (U k) ^ 2
    have hg₁ : Integrable g₁ ν := hD_mem.integrable_sq
    have hg₂ : Integrable g₂ ν := hi_DU.const_mul _
    have hg₃ : Integrable g₃ ν := hU_mem.integrable_sq.const_mul _
    calc ∫ k, (D k - β * U k) ^ 2 ∂ν
        = ∫ k, (g₁ k - g₂ k) + g₃ k ∂ν := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
          dsimp [g₁, g₂, g₃]; ring
      _ = (∫ k, g₁ k - g₂ k ∂ν) + ∫ k, g₃ k ∂ν :=
          integral_add (f := fun k ↦ g₁ k - g₂ k) (g := g₃) (hg₁.sub hg₂) hg₃
      _ = ((∫ k, g₁ k ∂ν) - ∫ k, g₂ k ∂ν) + ∫ k, g₃ k ∂ν := by
          rw [integral_sub (f := g₁) (g := g₂) hg₁ hg₂]
      _ = (∫ k, (D k) ^ 2 ∂ν) - 2 * β * (∫ k, D k * U k ∂ν) + β ^ 2 * (∫ k, (U k) ^ 2 ∂ν) := by
          dsimp only [g₁, g₂, g₃]; rw [integral_const_mul, integral_const_mul]
  rw [h_expand, hD_sq, hDU_int, hU_sq] at h_sq_nonneg
  have hsimp : -(2 * β * ((1 - p) / p)) + β ^ 2 * ((r : ℝ) * (1 - p) / p ^ 2) =
      -((1 - p) / (r : ℝ)) := by
    dsimp [β]; field_simp [hp.1.ne', hr_pos.ne']; ring
  linarith

private lemma hasLaw_variance_fun_comp {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} {μ : Measure 𝓧} {X : Ω → 𝓧} (hX : HasLaw X μ P) {f : 𝓧 → ℝ}
    (hf : Measurable f) :
    variance (fun ω ↦ f (X ω)) P = variance f μ := by
  have h := hX.covariance_fun_comp hf.aemeasurable hf.aemeasurable
  have hcomp : (fun ω ↦ f (X ω)) = f ∘ X := rfl
  rwa [hcomp, covariance_self (hf.comp_aemeasurable hX.aemeasurable),
    covariance_self hf.aemeasurable] at h

private lemma variance_ibsLogOddsEstimator_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    1 / (r : ℝ) ≤
      variance (fun ω ↦ ProbabilityTheory.ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) P := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  let h : ℕ → ℝ := fun k ↦ (harmonic (r - 1 + k) : ℝ)
  let h₁ : ℕ → ℝ := fun k ↦ -h k
  have hindH : IndepFun (h₁ ∘ K₁) (h ∘ K₂) P :=
    hind.comp (measurable_of_countable h₁) (measurable_of_countable h)
  have h1 : MemLp (h₁ ∘ K₁) 2 P :=
    (hK₁.memLp_comp (memLp_harmonic_add_negBin (r - 1) hr0 hp 2)).neg
  have h2 : MemLp (h ∘ K₂) 2 P :=
    hK₂.memLp_comp (memLp_harmonic_add_negBin (r - 1) hr0 hq 2)
  have hneg : variance (h₁ ∘ K₁) P = variance (fun ω ↦ h (K₁ ω)) P :=
    variance_fun_neg (X := fun ω ↦ h (K₁ ω)) (μ := P)
  have hvar_eq : variance (fun ω ↦ ProbabilityTheory.ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) P =
      variance h (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p) +
        variance h (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) (1 - p)) := by
    rw [show (fun ω ↦ ProbabilityTheory.ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) =
        fun ω ↦ (h₁ ∘ K₁) ω + (h ∘ K₂) ω from
        funext fun ω ↦ ProbabilityTheory.ibsLogOddsEstimator_apply r (K₁ ω) (K₂ ω),
      hindH.variance_fun_add h1 h2, hneg,
      hasLaw_variance_fun_comp hK₁ (measurable_of_countable h),
      show (h ∘ K₂) = fun ω ↦ h (K₂ ω) from rfl,
      hasLaw_variance_fun_comp hK₂ (measurable_of_countable h)]
  have h1_ge := variance_harmonic_add_negativeBinomialMeasure_ge hr hp
  have h2_ge := variance_harmonic_add_negativeBinomialMeasure_ge hr hq
  rw [hvar_eq]
  linarith [show (1 - p) / (r : ℝ) + (1 - (1 - p)) / (r : ℝ) = 1 / (r : ℝ) by ring]

/-- Uniform positive variance lower bound for `lrr` and `lor`:
`1 / r ≤ Var[outerEstimator k r]` for `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`. -/
theorem variance_outerEstimator_ge_log {k : EstimatorKind} (hk : k = .lrr ∨ k = .lor)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    1 / (r : ℝ) ≤ variance (outerEstimator k r) (outerMeasure k p₁ p₂) := by
  rw [outerEstimator_log_fun_eq hk hr]
  exact variance_ibsLogOddsEstimator_ge (by omega) (transProb_mem_Ioo k hp₁ hp₂)
    (hasLaw_outerV₁_sub_log hk hr hp₁ hp₂) (hasLaw_outerV₂_sub_log hk hr hp₁ hp₂)
    (indepFun_outerV₁_sub_outerV₂_sub k hr hp₁ hp₂)

end Papers.arxiv_2604_04278

end
