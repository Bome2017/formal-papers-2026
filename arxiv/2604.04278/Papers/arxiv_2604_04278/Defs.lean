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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Analytic.Binomial

/-!
# Association Parameters, Probability Reparameterizations, and Estimator Constants

Given two independent Bernoulli populations with success probabilities `p₁, p₂ ∈ (0, 1)`, this
module formalizes under standard Lean axioms (`arXiv:2604.04278v2`):

* the four association parameters: relative risk `θ = p₁ / p₂`, log relative risk
  `Θ = log (p₁ / p₂)`, odds ratio `ψ = p₁(1 - p₂) / (p₂(1 - p₁))`, and log odds ratio
  `Ψ = log (p₁(1 - p₂) / (p₂(1 - p₁)))`;
* the transformed Bernoulli parameters `p = p₁ / (p₁ + p₂)` and
  `p = p₁(1 - p₂) / (p₁(1 - p₂) + p₂(1 - p₁))` whose odds and log odds recover those four
  parameters;
* the geometric-mean `φ = √(p₁ p₂)` and maximum `ρ = max p₁ p₂` reparameterizations together
  with the range constraint on `φ` and `θ` when `ρ < ρ₀ ≤ 1`;
* the twice-differentiated geometric series `∑' k : ℕ, (k + 2)(k + 1) s ^ k = 2 / (1 - s) ^ 3`;
* the four estimator modes (`EstimatorKind`) with adjustment count `α`, accuracy constant `μ`,
  target success parameter `r = ⌈1 / A + μ⌉₊`, and variance efficiency factor `τ ∈ (0, 1)`.

## Main declarations

* `Papers.«arxiv-2604.04278».relativeRisk`, `Papers.«arxiv-2604.04278».logRelativeRisk`,
  `Papers.«arxiv-2604.04278».oddsRatio`, `Papers.«arxiv-2604.04278».logOddsRatio`.
* `Papers.«arxiv-2604.04278».rrTransProb`, `Papers.«arxiv-2604.04278».orTransProb`.
* `Papers.«arxiv-2604.04278».geomMeanProb`, `Papers.«arxiv-2604.04278».maxProb`,
  `Papers.«arxiv-2604.04278».geomMeanProb_lt_and_relativeRisk_mem_Ioo_of_maxProb_lt`.
* `Papers.«arxiv-2604.04278».hasSum_mul_sub_one_geom_pow`,
  `Papers.«arxiv-2604.04278».tsum_mul_sub_one_geom_pow`.
* `Papers.«arxiv-2604.04278».EstimatorKind`, `Papers.«arxiv-2604.04278».targetSuccesses`,
  `Papers.«arxiv-2604.04278».varianceEffFactor`.

## Source correspondence

* `\label{part: intro}` — `Papers.«arxiv-2604.04278».relativeRisk`,
  `Papers.«arxiv-2604.04278».logRelativeRisk`, `Papers.«arxiv-2604.04278».oddsRatio`,
  `Papers.«arxiv-2604.04278».logOddsRatio`.
* `\label{eq: geom series diff diff}` —
  `Papers.«arxiv-2604.04278».hasSum_mul_sub_one_geom_pow`,
  `Papers.«arxiv-2604.04278».tsum_mul_sub_one_geom_pow`.
* `\label{eq: p RR LRR}`, `\label{eq: p OR LOR}` —
  `Papers.«arxiv-2604.04278».rrTransProb`,
  `Papers.«arxiv-2604.04278».odds_rrTransProb_eq_relativeRisk`,
  `Papers.«arxiv-2604.04278».log_odds_rrTransProb_eq_logRelativeRisk`,
  `Papers.«arxiv-2604.04278».orTransProb`,
  `Papers.«arxiv-2604.04278».odds_orTransProb_eq_oddsRatio`,
  `Papers.«arxiv-2604.04278».log_odds_orTransProb_eq_logOddsRatio`.
* `\label{eq: adjsuc}`, `\label{eq: cerr}`, `\label{eq: suc tarvar}`, `\label{eq: vef}` —
  `Papers.«arxiv-2604.04278».EstimatorKind.adjSuccesses`,
  `Papers.«arxiv-2604.04278».EstimatorKind.mseConst`,
  `Papers.«arxiv-2604.04278».targetSuccesses`,
  `Papers.«arxiv-2604.04278».varianceEffFactor`,
  `Papers.«arxiv-2604.04278».varianceEffFactor_lt_one`.
* `\label{eq: roprpr}`, `\label{eq: RR}`, `\label{eq: prmax}`, `\label{eq: roprpr prmax}`,
  `\label{prop: RR roprpr prmaxsup}` —
  `Papers.«arxiv-2604.04278».geomMeanProb`, `Papers.«arxiv-2604.04278».maxProb`,
  `Papers.«arxiv-2604.04278».maxProb_eq_geomMeanProb_mul_max`,
  `Papers.«arxiv-2604.04278».geomMeanProb_eq_maxProb_mul_min`,
  `Papers.«arxiv-2604.04278».relativeRisk_mem_Ioo_of_geomMeanProb_lt`,
  `Papers.«arxiv-2604.04278».geomMeanProb_lt_and_relativeRisk_mem_Ioo_of_maxProb_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04278

open Real Set

/-! ### Association parameters and transformed probabilities -/

/-- The relative risk (or risk ratio) `θ = p₁ / p₂` of two Bernoulli populations. -/
def relativeRisk (p₁ p₂ : ℝ) : ℝ := p₁ / p₂

theorem relativeRisk_def : relativeRisk = fun p₁ p₂ ↦ p₁ / p₂ := by rfl

@[simp, grind =]
theorem relativeRisk_apply (p₁ p₂ : ℝ) : relativeRisk p₁ p₂ = p₁ / p₂ := by rfl

/-- The log relative risk `Θ = log (p₁ / p₂)` of two Bernoulli populations. -/
def logRelativeRisk (p₁ p₂ : ℝ) : ℝ := Real.log (p₁ / p₂)

theorem logRelativeRisk_def : logRelativeRisk = fun p₁ p₂ ↦ Real.log (p₁ / p₂) := by rfl

@[simp, grind =]
theorem logRelativeRisk_apply (p₁ p₂ : ℝ) : logRelativeRisk p₁ p₂ = Real.log (p₁ / p₂) := by rfl

theorem logRelativeRisk_eq_log_relativeRisk (p₁ p₂ : ℝ) :
    logRelativeRisk p₁ p₂ = Real.log (relativeRisk p₁ p₂) := by rfl

/-- The odds ratio `ψ = p₁(1 - p₂) / (p₂(1 - p₁))` of two Bernoulli populations. -/
def oddsRatio (p₁ p₂ : ℝ) : ℝ := p₁ * (1 - p₂) / (p₂ * (1 - p₁))

theorem oddsRatio_def : oddsRatio = fun p₁ p₂ ↦ p₁ * (1 - p₂) / (p₂ * (1 - p₁)) := by rfl

@[simp, grind =]
theorem oddsRatio_apply (p₁ p₂ : ℝ) : oddsRatio p₁ p₂ = p₁ * (1 - p₂) / (p₂ * (1 - p₁)) := by
  rfl

/-- The log odds ratio `Ψ = log (p₁(1 - p₂) / (p₂(1 - p₁)))` of two Bernoulli populations. -/
def logOddsRatio (p₁ p₂ : ℝ) : ℝ := Real.log (p₁ * (1 - p₂) / (p₂ * (1 - p₁)))

theorem logOddsRatio_def :
    logOddsRatio = fun p₁ p₂ ↦ Real.log (p₁ * (1 - p₂) / (p₂ * (1 - p₁))) := by rfl

@[simp, grind =]
theorem logOddsRatio_apply (p₁ p₂ : ℝ) :
    logOddsRatio p₁ p₂ = Real.log (p₁ * (1 - p₂) / (p₂ * (1 - p₁))) := by rfl

theorem logOddsRatio_eq_log_oddsRatio (p₁ p₂ : ℝ) :
    logOddsRatio p₁ p₂ = Real.log (oddsRatio p₁ p₂) := by rfl

/-- The transformed Bernoulli parameter `p = p₁ / (p₁ + p₂)` whose odds equal `relativeRisk`. -/
def rrTransProb (p₁ p₂ : ℝ) : ℝ := p₁ / (p₁ + p₂)

theorem rrTransProb_def : rrTransProb = fun p₁ p₂ ↦ p₁ / (p₁ + p₂) := by rfl

@[simp, grind =]
theorem rrTransProb_apply (p₁ p₂ : ℝ) : rrTransProb p₁ p₂ = p₁ / (p₁ + p₂) := by rfl

/-- The transformed Bernoulli parameter `p = p₁(1 - p₂) / (p₁(1 - p₂) + p₂(1 - p₁))` whose odds
equal `oddsRatio`. -/
def orTransProb (p₁ p₂ : ℝ) : ℝ := p₁ * (1 - p₂) / (p₁ * (1 - p₂) + p₂ * (1 - p₁))

theorem orTransProb_def :
    orTransProb = fun p₁ p₂ ↦ p₁ * (1 - p₂) / (p₁ * (1 - p₂) + p₂ * (1 - p₁)) := by rfl

@[simp, grind =]
theorem orTransProb_apply (p₁ p₂ : ℝ) :
    orTransProb p₁ p₂ = p₁ * (1 - p₂) / (p₁ * (1 - p₂) + p₂ * (1 - p₁)) := by rfl

/-- The geometric mean `φ = √(p₁ p₂)` of the two population occurrence probabilities. -/
def geomMeanProb (p₁ p₂ : ℝ) : ℝ := Real.sqrt (p₁ * p₂)

theorem geomMeanProb_def : geomMeanProb = fun p₁ p₂ ↦ Real.sqrt (p₁ * p₂) := by rfl

@[simp, grind =]
theorem geomMeanProb_apply (p₁ p₂ : ℝ) : geomMeanProb p₁ p₂ = Real.sqrt (p₁ * p₂) := by rfl

/-- The maximum `ρ = max p₁ p₂` of the two population occurrence probabilities. -/
def maxProb (p₁ p₂ : ℝ) : ℝ := max p₁ p₂

theorem maxProb_def : maxProb = fun p₁ p₂ ↦ max p₁ p₂ := by rfl

@[simp, grind =]
theorem maxProb_apply (p₁ p₂ : ℝ) : maxProb p₁ p₂ = max p₁ p₂ := by rfl

/-- For `p₁, p₂ ∈ (0, 1)`, the relative risk `p₁ / p₂` is strictly positive. -/
theorem relativeRisk_pos {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 < relativeRisk p₁ p₂ := div_pos hp₁.1 hp₂.1

/-- For `p₁, p₂ ∈ (0, 1)`, the odds ratio `p₁(1 - p₂) / (p₂(1 - p₁))` is strictly positive. -/
theorem oddsRatio_pos {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 < oddsRatio p₁ p₂ :=
  div_pos (mul_pos hp₁.1 (sub_pos.mpr hp₂.2)) (mul_pos hp₂.1 (sub_pos.mpr hp₁.2))

/-- For `p₁, p₂ ∈ (0, 1)`, the geometric mean `√(p₁ p₂)` is strictly positive. -/
theorem geomMeanProb_pos {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 < geomMeanProb p₁ p₂ := Real.sqrt_pos.mpr (mul_pos hp₁.1 hp₂.1)

/-- For `p₁, p₂ ∈ (0, 1)`, the geometric mean `√(p₁ p₂)` is strictly less than `1`. -/
theorem geomMeanProb_lt_one {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    geomMeanProb p₁ p₂ < 1 := by
  have hlt : p₁ * p₂ < 1 := by simpa using mul_lt_mul'' hp₁.2 hp₂.2 hp₁.1.le hp₂.1.le
  rw [geomMeanProb_apply, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (mul_nonneg hp₁.1.le hp₂.1.le) hlt

/-- For `p₁, p₂ ∈ (0, 1)`, the geometric mean `√(p₁ p₂)` lies in `(0, 1)`. -/
theorem geomMeanProb_mem_Ioo {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    geomMeanProb p₁ p₂ ∈ Ioo 0 1 := ⟨geomMeanProb_pos hp₁ hp₂, geomMeanProb_lt_one hp₁ hp₂⟩

/-- For `p₁, p₂ ∈ (0, 1)`, the maximum probability `max p₁ p₂` is strictly positive. -/
theorem maxProb_pos {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) : 0 < maxProb p₁ p₂ :=
  lt_max_of_lt_left hp₁.1

/-- For `p₁, p₂ ∈ (0, 1)`, the maximum probability `max p₁ p₂` is strictly less than `1`. -/
theorem maxProb_lt_one {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    maxProb p₁ p₂ < 1 := max_lt hp₁.2 hp₂.2

/-- For `p₁, p₂ ∈ (0, 1)`, the maximum probability `max p₁ p₂` lies in `(0, 1)`. -/
theorem maxProb_mem_Ioo {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    maxProb p₁ p₂ ∈ Ioo 0 1 := ⟨maxProb_pos hp₁, maxProb_lt_one hp₁ hp₂⟩

/-- For `p₁, p₂ ∈ (0, 1)`, `rrTransProb p₁ p₂ = p₁ / (p₁ + p₂)` is strictly positive. -/
theorem rrTransProb_pos {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 < rrTransProb p₁ p₂ := div_pos hp₁.1 (add_pos hp₁.1 hp₂.1)

/-- For `p₁, p₂ ∈ (0, 1)`, `rrTransProb p₁ p₂ = p₁ / (p₁ + p₂)` is strictly less than `1`. -/
theorem rrTransProb_lt_one {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    rrTransProb p₁ p₂ < 1 :=
  (div_lt_one (add_pos hp₁.1 hp₂.1)).mpr (lt_add_of_pos_right p₁ hp₂.1)

/-- For `p₁, p₂ ∈ (0, 1)`, `rrTransProb p₁ p₂ = p₁ / (p₁ + p₂)` lies in `(0, 1)`. -/
theorem rrTransProb_mem_Ioo {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    rrTransProb p₁ p₂ ∈ Ioo 0 1 := ⟨rrTransProb_pos hp₁ hp₂, rrTransProb_lt_one hp₁ hp₂⟩

/-- For `p₁, p₂ ∈ (0, 1)`, `1 - rrTransProb p₁ p₂ = p₂ / (p₁ + p₂)`. -/
theorem one_sub_rrTransProb {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    1 - rrTransProb p₁ p₂ = p₂ / (p₁ + p₂) := by
  have hsum : p₁ + p₂ ≠ 0 := (add_pos hp₁.1 hp₂.1).ne'
  rw [rrTransProb_apply]; field_simp [hsum]; ring

/-- For `p₁, p₂ ∈ (0, 1)`, the odds of `rrTransProb p₁ p₂` equal `relativeRisk p₁ p₂`. -/
theorem odds_rrTransProb_eq_relativeRisk {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    rrTransProb p₁ p₂ / (1 - rrTransProb p₁ p₂) = relativeRisk p₁ p₂ := by
  have hsum : p₁ + p₂ ≠ 0 := (add_pos hp₁.1 hp₂.1).ne'
  rw [one_sub_rrTransProb hp₁ hp₂, rrTransProb_apply, relativeRisk_apply]
  field_simp [hsum, hp₂.1.ne']

/-- For `p₁, p₂ ∈ (0, 1)`, the log odds of `rrTransProb p₁ p₂` equal `logRelativeRisk p₁ p₂`. -/
theorem log_odds_rrTransProb_eq_logRelativeRisk {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    Real.log (rrTransProb p₁ p₂ / (1 - rrTransProb p₁ p₂)) = logRelativeRisk p₁ p₂ := by
  rw [odds_rrTransProb_eq_relativeRisk hp₁ hp₂, logRelativeRisk_eq_log_relativeRisk]

/-- Positivity and complement identity for the odds-ratio inner stopping probability
`p₁(1 - p₂) + p₂(1 - p₁)`. -/
theorem or_geom_params {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 ≤ 1 - p₁ * (1 - p₂) - p₂ * (1 - p₁) ∧
      0 < p₁ * (1 - p₂) + p₂ * (1 - p₁) ∧
      (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) + (p₁ * (1 - p₂) + p₂ * (1 - p₁)) = 1 := by
  have h1 : 0 < p₁ * (1 - p₂) := mul_pos hp₁.1 (sub_pos.mpr hp₂.2)
  have h2 : 0 < p₂ * (1 - p₁) := mul_pos hp₂.1 (sub_pos.mpr hp₁.2)
  have hrem : 1 - p₁ * (1 - p₂) - p₂ * (1 - p₁) = p₁ * p₂ + (1 - p₁) * (1 - p₂) := by ring
  have hrem_pos : 0 < 1 - p₁ * (1 - p₂) - p₂ * (1 - p₁) := by
    rw [hrem]
    exact add_pos (mul_pos hp₁.1 hp₂.1) (mul_pos (sub_pos.mpr hp₁.2) (sub_pos.mpr hp₂.2))
  exact ⟨hrem_pos.le, add_pos h1 h2, by ring⟩

/-- For `p₁, p₂ ∈ (0, 1)`, `orTransProb p₁ p₂` is strictly positive. -/
theorem orTransProb_pos {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 < orTransProb p₁ p₂ :=
  div_pos (mul_pos hp₁.1 (sub_pos.mpr hp₂.2)) (or_geom_params hp₁ hp₂).2.1

/-- For `p₁, p₂ ∈ (0, 1)`, `orTransProb p₁ p₂` is strictly less than `1`. -/
theorem orTransProb_lt_one {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    orTransProb p₁ p₂ < 1 :=
  (div_lt_one (or_geom_params hp₁ hp₂).2.1).mpr
    (lt_add_of_pos_right _ (mul_pos hp₂.1 (sub_pos.mpr hp₁.2)))

/-- For `p₁, p₂ ∈ (0, 1)`, `orTransProb p₁ p₂` lies in `(0, 1)`. -/
theorem orTransProb_mem_Ioo {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    orTransProb p₁ p₂ ∈ Ioo 0 1 := ⟨orTransProb_pos hp₁ hp₂, orTransProb_lt_one hp₁ hp₂⟩

/-- For `p₁, p₂ ∈ (0, 1)`, `1 - orTransProb p₁ p₂ = p₂(1 - p₁) / (p₁(1 - p₂) + p₂(1 - p₁))`. -/
theorem one_sub_orTransProb {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    1 - orTransProb p₁ p₂ = p₂ * (1 - p₁) / (p₁ * (1 - p₂) + p₂ * (1 - p₁)) := by
  have hsum : p₁ * (1 - p₂) + p₂ * (1 - p₁) ≠ 0 := (or_geom_params hp₁ hp₂).2.1.ne'
  rw [orTransProb_apply]; field_simp [hsum]; ring

/-- For `p₁, p₂ ∈ (0, 1)`, the odds of `orTransProb p₁ p₂` equal `oddsRatio p₁ p₂`. -/
theorem odds_orTransProb_eq_oddsRatio {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    orTransProb p₁ p₂ / (1 - orTransProb p₁ p₂) = oddsRatio p₁ p₂ := by
  have h2 : p₂ * (1 - p₁) ≠ 0 := (mul_pos hp₂.1 (sub_pos.mpr hp₁.2)).ne'
  have hsum : p₁ * (1 - p₂) + p₂ * (1 - p₁) ≠ 0 := (or_geom_params hp₁ hp₂).2.1.ne'
  rw [one_sub_orTransProb hp₁ hp₂, orTransProb_apply, oddsRatio_apply]
  field_simp [hsum, h2]

/-- For `p₁, p₂ ∈ (0, 1)`, the log odds of `orTransProb p₁ p₂` equal `logOddsRatio p₁ p₂`. -/
theorem log_odds_orTransProb_eq_logOddsRatio {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    Real.log (orTransProb p₁ p₂ / (1 - orTransProb p₁ p₂)) = logOddsRatio p₁ p₂ := by
  rw [odds_orTransProb_eq_oddsRatio hp₁ hp₂, logOddsRatio_eq_log_oddsRatio]

/-! ### Reparameterization in terms of geometric mean, relative risk, and maximum probability -/

/-- For `p₁, p₂ ∈ (0, 1)`, `p₁ = geomMeanProb p₁ p₂ * √(relativeRisk p₁ p₂)`. -/
theorem p₁_eq_geomMeanProb_mul_sqrt_relativeRisk {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) : p₁ = geomMeanProb p₁ p₂ * Real.sqrt (relativeRisk p₁ p₂) := by
  rw [geomMeanProb_apply, relativeRisk_apply, ← Real.sqrt_mul (mul_nonneg hp₁.1.le hp₂.1.le)]
  have hprod : p₁ * p₂ * (p₁ / p₂) = p₁ ^ 2 := by field_simp [hp₂.1.ne']
  rw [hprod, Real.sqrt_sq hp₁.1.le]

/-- For `p₁, p₂ ∈ (0, 1)`, `p₂ = geomMeanProb p₁ p₂ / √(relativeRisk p₁ p₂)`. -/
theorem p₂_eq_geomMeanProb_div_sqrt_relativeRisk {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) : p₂ = geomMeanProb p₁ p₂ / Real.sqrt (relativeRisk p₁ p₂) := by
  rw [geomMeanProb_apply, relativeRisk_apply, ← Real.sqrt_div (mul_nonneg hp₁.1.le hp₂.1.le)]
  have hquot : p₁ * p₂ / (p₁ / p₂) = p₂ ^ 2 := by field_simp [hp₁.1.ne', hp₂.1.ne']
  rw [hquot, Real.sqrt_sq hp₂.1.le]

/-- For `p₁, p₂ ∈ (0, 1)`, `maxProb p₁ p₂ = geomMeanProb p₁ p₂ * max √θ (1 / √θ)`. -/
theorem maxProb_eq_geomMeanProb_mul_max {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    maxProb p₁ p₂ =
      geomMeanProb p₁ p₂ *
        max (Real.sqrt (relativeRisk p₁ p₂)) (1 / Real.sqrt (relativeRisk p₁ p₂)) := by
  rw [maxProb_apply, mul_max_of_nonneg _ _ (geomMeanProb_pos hp₁ hp₂).le,
    ← p₁_eq_geomMeanProb_mul_sqrt_relativeRisk hp₁ hp₂, mul_one_div,
    ← p₂_eq_geomMeanProb_div_sqrt_relativeRisk hp₁ hp₂]

/-- For `p₁, p₂ ∈ (0, 1)`, `geomMeanProb p₁ p₂ = maxProb p₁ p₂ * min √θ (1 / √θ)`. -/
theorem geomMeanProb_eq_maxProb_mul_min {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    geomMeanProb p₁ p₂ =
      maxProb p₁ p₂ *
        min (Real.sqrt (relativeRisk p₁ p₂)) (1 / Real.sqrt (relativeRisk p₁ p₂)) := by
  set r := Real.sqrt (relativeRisk p₁ p₂)
  have hr : 0 < r := Real.sqrt_pos.mpr (relativeRisk_pos hp₁ hp₂)
  have hmaxmin : max r (1 / r) * min r (1 / r) = 1 := by
    rcases le_total r (1 / r) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, one_div_mul_cancel hr.ne']
    · rw [max_eq_left hle, min_eq_right hle, mul_one_div_cancel hr.ne']
  rw [maxProb_eq_geomMeanProb_mul_max hp₁ hp₂, mul_assoc, hmaxmin, mul_one]

/-- For positive `θ`, `ρ₀`, `φ`, if `φ < ρ₀ * min √θ (1 / √θ)` then
`θ ∈ (φ ^ 2 / ρ₀ ^ 2, ρ₀ ^ 2 / φ ^ 2)`. -/
theorem relativeRisk_mem_Ioo_of_geomMeanProb_lt {θ ρ₀ φ : ℝ} (hθ : 0 < θ) (hρ₀ : 0 < ρ₀)
    (hφ : 0 < φ) (h : φ < ρ₀ * min (Real.sqrt θ) (1 / Real.sqrt θ)) :
    θ ∈ Ioo (φ ^ 2 / ρ₀ ^ 2) (ρ₀ ^ 2 / φ ^ 2) := by
  have hsqrt : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  rw [mul_min_of_nonneg _ _ hρ₀.le, lt_min_iff] at h
  rcases h with ⟨hleft, hright⟩
  have hφρ : 0 < φ / ρ₀ := div_pos hφ hρ₀
  constructor
  · have hleft' : φ / ρ₀ < Real.sqrt θ := (div_lt_iff₀ hρ₀).mpr (by linarith)
    have hsq : (φ / ρ₀) ^ 2 < (Real.sqrt θ) ^ 2 := pow_lt_pow_left₀ hleft' hφρ.le two_ne_zero
    rwa [div_pow, Real.sq_sqrt hθ.le] at hsq
  · rw [mul_one_div] at hright
    have h1 : φ * Real.sqrt θ < ρ₀ := (lt_div_iff₀ hsqrt).mp hright
    have hmul : Real.sqrt θ < ρ₀ / φ := (lt_div_iff₀ hφ).mpr (by linarith)
    have hsq : (Real.sqrt θ) ^ 2 < (ρ₀ / φ) ^ 2 := pow_lt_pow_left₀ hmul hsqrt.le two_ne_zero
    rwa [div_pow, Real.sq_sqrt hθ.le] at hsq

/-- If `p₁, p₂ ∈ (0, 1)` and `maxProb p₁ p₂ < ρ₀` for `ρ₀ ≤ 1`, then `φ = geomMeanProb p₁ p₂` and
`θ = relativeRisk p₁ p₂` satisfy `φ < ρ₀ * min √θ (1 / √θ)` and
`θ ∈ (φ ^ 2 / ρ₀ ^ 2, ρ₀ ^ 2 / φ ^ 2)`. -/
theorem geomMeanProb_lt_and_relativeRisk_mem_Ioo_of_maxProb_lt {p₁ p₂ ρ₀ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (hρ₀ : ρ₀ ≤ 1) (hmax : maxProb p₁ p₂ < ρ₀) :
    geomMeanProb p₁ p₂ <
        ρ₀ * min (Real.sqrt (relativeRisk p₁ p₂)) (1 / Real.sqrt (relativeRisk p₁ p₂)) ∧
      relativeRisk p₁ p₂ ∈
        Ioo ((geomMeanProb p₁ p₂) ^ 2 / ρ₀ ^ 2) (ρ₀ ^ 2 / (geomMeanProb p₁ p₂) ^ 2) := by
  have hθ : 0 < relativeRisk p₁ p₂ := relativeRisk_pos hp₁ hp₂
  have hsqrt : 0 < Real.sqrt (relativeRisk p₁ p₂) := Real.sqrt_pos.mpr hθ
  have hmin : 0 < min (Real.sqrt (relativeRisk p₁ p₂)) (1 / Real.sqrt (relativeRisk p₁ p₂)) :=
    lt_min hsqrt (one_div_pos.mpr hsqrt)
  have hφ_lt : geomMeanProb p₁ p₂ <
      ρ₀ * min (Real.sqrt (relativeRisk p₁ p₂)) (1 / Real.sqrt (relativeRisk p₁ p₂)) := by
    rw [geomMeanProb_eq_maxProb_mul_min hp₁ hp₂]
    exact mul_lt_mul_of_pos_right hmax hmin
  have hmp : 0 < maxProb p₁ p₂ := maxProb_pos (p₂ := p₂) hp₁
  have hρ₀_pos : 0 < ρ₀ := (mul_pos hmp hmp).trans
    (by simpa only [one_mul] using mul_lt_mul' (hmax.le.trans hρ₀) hmax hmp.le zero_lt_one)
  exact ⟨hφ_lt, relativeRisk_mem_Ioo_of_geomMeanProb_lt hθ hρ₀_pos
    (geomMeanProb_pos hp₁ hp₂) hφ_lt⟩

/-! ### Twice-differentiated geometric series -/

private theorem two_mul_multichoose_three (k : ℕ) :
    2 * (Ring.multichoose (3 : ℝ) k : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : (3 : ℝ) = (2 : ℝ) + 1 := by ring
    rw [h3, Ring.multichoose_succ_succ, Ring.multichoose_two, ← h3, mul_add, ih]
    push_cast; ring

/-- For `|s| < 1`, `∑' k : ℕ, (k + 2) * (k + 1) * s ^ k` converges to `2 / (1 - s) ^ 3`. -/
theorem hasSum_mul_sub_one_geom_pow {s : ℝ} (hs : |s| < 1) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * s ^ k) (2 / (1 - s) ^ 3) := by
  have h := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (3 : ℝ)) hs).mul_left 2
  have hrpow : (1 - s) ^ (3 : ℝ) = (1 - s) ^ (3 : ℕ) := Real.rpow_natCast (1 - s) 3
  rw [hrpow, mul_one_div] at h
  exact h.congr_fun fun k ↦ by rw [← mul_assoc, two_mul_multichoose_three]

/-- Closed form of the twice-differentiated geometric series for `|s| < 1`. -/
theorem tsum_mul_sub_one_geom_pow {s : ℝ} (hs : |s| < 1) :
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * s ^ k) = 2 / (1 - s) ^ 3 :=
  (hasSum_mul_sub_one_geom_pow hs).tsum_eq

/-! ### Estimator modes, accuracy parameters, and variance efficiency factor -/

/-- The four association parameters estimated by the sequential procedure: relative risk (`rr`),
log relative risk (`lrr`), odds ratio (`oddsRat`), and log odds ratio (`lor`). -/
inductive EstimatorKind : Type
  /-- Relative risk `θ = p₁ / p₂`. -/
  | rr
  /-- Log relative risk `Θ = log (p₁ / p₂)`. -/
  | lrr
  /-- Odds ratio `ψ = p₁(1 - p₂) / (p₂(1 - p₁))`. -/
  | oddsRat
  /-- Log odds ratio `Ψ = log (p₁(1 - p₂) / (p₂(1 - p₁)))`. -/
  | lor
  deriving DecidableEq, Repr

/-- The target-success adjustment `α ∈ {0, 1}`: `1` for `rr` and `oddsRat`, `0` for `lrr` and
`lor`. -/
def EstimatorKind.adjSuccesses : EstimatorKind → ℕ
  | .rr | .oddsRat => 1
  | .lrr | .lor => 0

theorem EstimatorKind.adjSuccesses_def (k : EstimatorKind) :
    k.adjSuccesses = match k with | .rr | .oddsRat => 1 | .lrr | .lor => 0 := by
  cases k <;> rfl

@[simp, grind =]
theorem EstimatorKind.adjSuccesses_rr : EstimatorKind.rr.adjSuccesses = 1 := by rfl
@[simp, grind =]
theorem EstimatorKind.adjSuccesses_lrr : EstimatorKind.lrr.adjSuccesses = 0 := by rfl
@[simp, grind =]
theorem EstimatorKind.adjSuccesses_oddsRat : EstimatorKind.oddsRat.adjSuccesses = 1 := by rfl
@[simp, grind =]
theorem EstimatorKind.adjSuccesses_lor : EstimatorKind.lor.adjSuccesses = 0 := by rfl

theorem EstimatorKind.adjSuccesses_le_one (k : EstimatorKind) : k.adjSuccesses ≤ 1 := by
  cases k <;> decide

/-- The error-bound constant `μ`: `1` for `rr` and `oddsRat`, `5 / 4` for `lrr` and `lor`. -/
def EstimatorKind.mseConst : EstimatorKind → ℝ
  | .rr | .oddsRat => 1
  | .lrr | .lor => 5 / 4

theorem EstimatorKind.mseConst_def (k : EstimatorKind) :
    k.mseConst = match k with | .rr | .oddsRat => 1 | .lrr | .lor => 5 / 4 := by
  cases k <;> rfl

@[simp, grind =]
theorem EstimatorKind.mseConst_rr : EstimatorKind.rr.mseConst = 1 := by rfl
@[simp, grind =]
theorem EstimatorKind.mseConst_lrr : EstimatorKind.lrr.mseConst = 5 / 4 := by rfl
@[simp, grind =]
theorem EstimatorKind.mseConst_oddsRat : EstimatorKind.oddsRat.mseConst = 1 := by rfl
@[simp, grind =]
theorem EstimatorKind.mseConst_lor : EstimatorKind.lor.mseConst = 5 / 4 := by rfl

theorem EstimatorKind.one_le_mseConst (k : EstimatorKind) : 1 ≤ k.mseConst := by
  cases k <;> norm_num

/-- The true association parameter `ζ(p₁, p₂)` corresponding to `k : EstimatorKind`. -/
def assocParam : EstimatorKind → ℝ → ℝ → ℝ
  | .rr => relativeRisk
  | .lrr => logRelativeRisk
  | .oddsRat => oddsRatio
  | .lor => logOddsRatio

theorem assocParam_def (k : EstimatorKind) (p₁ p₂ : ℝ) :
    assocParam k p₁ p₂ = match k with
      | .rr => relativeRisk p₁ p₂
      | .lrr => logRelativeRisk p₁ p₂
      | .oddsRat => oddsRatio p₁ p₂
      | .lor => logOddsRatio p₁ p₂ := by cases k <;> rfl

@[simp, grind =]
theorem assocParam_rr (p₁ p₂ : ℝ) : assocParam .rr p₁ p₂ = relativeRisk p₁ p₂ := by rfl
@[simp, grind =]
theorem assocParam_lrr (p₁ p₂ : ℝ) : assocParam .lrr p₁ p₂ = logRelativeRisk p₁ p₂ := by rfl
@[simp, grind =]
theorem assocParam_oddsRat (p₁ p₂ : ℝ) : assocParam .oddsRat p₁ p₂ = oddsRatio p₁ p₂ := by rfl
@[simp, grind =]
theorem assocParam_lor (p₁ p₂ : ℝ) : assocParam .lor p₁ p₂ = logOddsRatio p₁ p₂ := by rfl

/-- The transformed Bernoulli parameter `p(p₁, p₂)` used by the inner loop for `k`. -/
def transProb : EstimatorKind → ℝ → ℝ → ℝ
  | .rr | .lrr => rrTransProb
  | .oddsRat | .lor => orTransProb

theorem transProb_def (k : EstimatorKind) (p₁ p₂ : ℝ) :
    transProb k p₁ p₂ = match k with
      | .rr | .lrr => rrTransProb p₁ p₂
      | .oddsRat | .lor => orTransProb p₁ p₂ := by cases k <;> rfl

@[simp, grind =]
theorem transProb_rr (p₁ p₂ : ℝ) : transProb .rr p₁ p₂ = rrTransProb p₁ p₂ := by rfl
@[simp, grind =]
theorem transProb_lrr (p₁ p₂ : ℝ) : transProb .lrr p₁ p₂ = rrTransProb p₁ p₂ := by rfl
@[simp, grind =]
theorem transProb_oddsRat (p₁ p₂ : ℝ) : transProb .oddsRat p₁ p₂ = orTransProb p₁ p₂ := by rfl
@[simp, grind =]
theorem transProb_lor (p₁ p₂ : ℝ) : transProb .lor p₁ p₂ = orTransProb p₁ p₂ := by rfl

/-- For `p₁, p₂ ∈ (0, 1)`, `transProb k p₁ p₂` lies in `(0, 1)`. -/
theorem transProb_mem_Ioo (k : EstimatorKind) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) : transProb k p₁ p₂ ∈ Ioo 0 1 := by
  cases k
  · exact rrTransProb_mem_Ioo hp₁ hp₂
  · exact rrTransProb_mem_Ioo hp₁ hp₂
  · exact orTransProb_mem_Ioo hp₁ hp₂
  · exact orTransProb_mem_Ioo hp₁ hp₂

/-- The target success parameter `r = ⌈1 / A + μ⌉₊` chosen for target accuracy `A`. -/
def targetSuccesses (k : EstimatorKind) (A : ℝ) : ℕ := ⌈1 / A + k.mseConst⌉₊

theorem targetSuccesses_def :
    targetSuccesses = fun k A ↦ ⌈1 / A + k.mseConst⌉₊ := by rfl

@[simp, grind =]
theorem targetSuccesses_apply (k : EstimatorKind) (A : ℝ) :
    targetSuccesses k A = ⌈1 / A + k.mseConst⌉₊ := by rfl

/-- For any positive target accuracy `A > 0`, `targetSuccesses k A ≥ 2`. -/
theorem two_le_targetSuccesses (k : EstimatorKind) {A : ℝ} (hA : 0 < A) :
    2 ≤ targetSuccesses k A := by
  rw [targetSuccesses_apply]
  have h1 : 1 < 1 / A + k.mseConst := by
    linarith [one_div_pos.mpr hA, k.one_le_mseConst]
  exact Nat.lt_ceil.mpr (by exact_mod_cast h1)

/-- `1 / A + k.mseConst ≤ targetSuccesses k A` for any `A : ℝ`. -/
theorem one_div_add_mseConst_le_targetSuccesses (k : EstimatorKind) (A : ℝ) :
    1 / A + k.mseConst ≤ (targetSuccesses k A : ℝ) := by
  rw [targetSuccesses_apply]
  exact Nat.le_ceil _

/-- For `A > 0`, `((targetSuccesses k A : ℝ) - k.mseConst) / ((targetSuccesses k A : ℝ) + α) ≥
1 / (1 + A * (k.mseConst + α))`. -/
theorem mseConst_sub_div_add_adjSuccesses_ge (k : EstimatorKind) {A : ℝ} (hA : 0 < A) :
    1 / (1 + A * (k.mseConst + (k.adjSuccesses : ℝ))) ≤
      ((targetSuccesses k A : ℝ) - k.mseConst) /
        ((targetSuccesses k A : ℝ) + (k.adjSuccesses : ℝ)) := by
  set r : ℝ := (targetSuccesses k A : ℝ)
  have hr2 : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr (two_le_targetSuccesses k hA)
  have hrc : 1 / A + k.mseConst ≤ r := one_div_add_mseConst_le_targetSuccesses k A
  have h1 : 1 ≤ A * (r - k.mseConst) := (div_le_iff₀' hA).mp (by linarith)
  have hα0 : (0 : ℝ) ≤ (k.adjSuccesses : ℝ) := Nat.cast_nonneg _
  have hμ0 : 1 ≤ k.mseConst := k.one_le_mseConst
  have hden1 : 0 < 1 + A * (k.mseConst + (k.adjSuccesses : ℝ)) := by positivity
  have hden2 : 0 < r + (k.adjSuccesses : ℝ) := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- The variance efficiency factor `τ` comparing the tight and `p`-independent variance bounds. -/
def varianceEffFactor (k : EstimatorKind) (r : ℕ) (p : ℝ) : ℝ :=
  match k with
  | .rr | .oddsRat => 1 - p * (1 - p) / ((r : ℝ) - 1 + 2 * p)
  | .lrr | .lor =>
      (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
        (p * (1 - p) * ((r : ℝ) - 2) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 / 2) ^ 2 * ((r : ℝ) - 3 / 2))

theorem varianceEffFactor_def (k : EstimatorKind) (r : ℕ) (p : ℝ) :
    varianceEffFactor k r p = match k with
      | .rr | .oddsRat => 1 - p * (1 - p) / ((r : ℝ) - 1 + 2 * p)
      | .lrr | .lor =>
          (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) * ((r : ℝ) - 5 / 4)) /
              (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
            (p * (1 - p) * ((r : ℝ) - 2) * ((r : ℝ) - 5 / 4)) /
              (((r : ℝ) - 1 / 2) ^ 2 * ((r : ℝ) - 3 / 2)) := by
  cases k <;> rfl

@[simp, grind =]
theorem varianceEffFactor_rr (r : ℕ) (p : ℝ) :
    varianceEffFactor .rr r p = 1 - p * (1 - p) / ((r : ℝ) - 1 + 2 * p) := by rfl

@[simp, grind =]
theorem varianceEffFactor_oddsRat (r : ℕ) (p : ℝ) :
    varianceEffFactor .oddsRat r p = 1 - p * (1 - p) / ((r : ℝ) - 1 + 2 * p) := by rfl

@[simp, grind =]
theorem varianceEffFactor_lrr (r : ℕ) (p : ℝ) :
    varianceEffFactor .lrr r p =
      (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
        (p * (1 - p) * ((r : ℝ) - 2) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 / 2) ^ 2 * ((r : ℝ) - 3 / 2)) := by rfl

@[simp, grind =]
theorem varianceEffFactor_lor (r : ℕ) (p : ℝ) :
    varianceEffFactor .lor r p =
      (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
        (p * (1 - p) * ((r : ℝ) - 2) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 / 2) ^ 2 * ((r : ℝ) - 3 / 2)) := by rfl

private theorem varianceEffFactor_log_bounds {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 < (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
        (p * (1 - p) * ((r : ℝ) - 2) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 / 2) ^ 2 * ((r : ℝ) - 3 / 2)) ∧
      (((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
        (p * (1 - p) * ((r : ℝ) - 2) * ((r : ℝ) - 5 / 4)) /
          (((r : ℝ) - 1 / 2) ^ 2 * ((r : ℝ) - 3 / 2)) < 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  set u := p * (1 - p)
  have hu0 : 0 < u := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hu4 : u ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hprod : ((n : ℝ) + 2 - 1 + p) * ((n : ℝ) + 2 - p) =
      (n : ℝ) ^ 2 + 3 * (n : ℝ) + 2 + u := by
    dsimp [u]; ring
  rw [hprod]
  set t := 4 * u
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hu_eq : u = t / 4 := by dsimp [t]; ring
  have hd1a : 0 < (n : ℝ) ^ 2 + 3 * (n : ℝ) + 2 + u := by positivity
  have hd1b : 0 < (n : ℝ) + 2 - 1 / 2 := by linarith
  have hd2b : 0 < (n : ℝ) + 2 - 3 / 2 := by linarith
  have hd1 : 0 < ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2 + u) * ((n : ℝ) + 2 - 1 / 2) :=
    mul_pos hd1a hd1b
  have hd2 : 0 < ((n : ℝ) + 2 - 1 / 2) ^ 2 * ((n : ℝ) + 2 - 3 / 2) :=
    mul_pos (sq_pos_of_pos hd1b) hd2b
  constructor
  · rw [sub_pos, div_lt_div_iff₀ hd2 hd1]
    have hpos :
        0 < (((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 2) / 4 - 1 / 4) *
              ((n : ℝ) + 2 - 5 / 4) * (((n : ℝ) + 2 - 1 / 2) ^ 2 * ((n : ℝ) + 2 - 3 / 2)) -
            u * ((n : ℝ) + 2 - 2) * ((n : ℝ) + 2 - 5 / 4) *
              (((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2 + u) * ((n : ℝ) + 2 - 1 / 2)) := by
      have hpoly :
          (((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 2) / 4 - 1 / 4) *
              ((n : ℝ) + 2 - 5 / 4) * (((n : ℝ) + 2 - 1 / 2) ^ 2 * ((n : ℝ) + 2 - 3 / 2)) -
            u * ((n : ℝ) + 2 - 2) * ((n : ℝ) + 2 - 5 / 4) *
              (((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2 + u) * ((n : ℝ) + 2 - 1 / 2)) =
            351 / 128 + (n : ℝ) * (2043 / 128 - 9 * u / 4 - 9 * u ^ 2 / 8) +
              (n : ℝ) ^ 2 * (2325 / 64 - 63 * u / 8 - 9 * u ^ 2 / 4) +
              (n : ℝ) ^ 3 * (1333 / 32 - 79 * u / 8 - u ^ 2) +
              (n : ℝ) ^ 4 * (409 / 16 - 21 * u / 4) +
              (n : ℝ) ^ 5 * (8 - u) + (n : ℝ) ^ 6 := by ring
      rw [hpoly]
      have hc5 : 0 ≤ 8 - u := by linarith
      have hc4 : 0 ≤ 409 / 16 - 21 * u / 4 := by linarith
      have hc3 : 0 ≤ 1333 / 32 - 79 * u / 8 - u ^ 2 := by nlinarith
      have hc2 : 0 ≤ 2325 / 64 - 63 * u / 8 - 9 * u ^ 2 / 4 := by nlinarith
      have hc1 : 0 ≤ 2043 / 128 - 9 * u / 4 - 9 * u ^ 2 / 8 := by nlinarith
      positivity
    linarith
  · rw [sub_lt_iff_lt_add, add_div' _ _ _ hd2.ne', div_lt_div_iff₀ hd1 hd2, ← sub_pos]
    have hid :
        (1 * (((n : ℝ) + 2 - 1 / 2) ^ 2 * ((n : ℝ) + 2 - 3 / 2)) +
              u * ((n : ℝ) + 2 - 2) * ((n : ℝ) + 2 - 5 / 4)) *
            (((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2 + u) * ((n : ℝ) + 2 - 1 / 2)) -
          ((((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 2) / 4 - 1 / 4) * ((n : ℝ) + 2 - 5 / 4)) *
            (((n : ℝ) + 2 - 1 / 2) ^ 2 * ((n : ℝ) + 2 - 3 / 2)) =
          81 / 128 + (n : ℝ) * (333 / 128) + (n : ℝ) * t * (9 / 4) +
            (n : ℝ) * t ^ 2 * (9 / 128) + (n : ℝ) ^ 2 * (231 / 64) +
            (n : ℝ) ^ 2 * t * (135 / 32) + (n : ℝ) ^ 2 * t ^ 2 * (9 / 64) +
            (n : ℝ) ^ 3 * (67 / 32) + (n : ℝ) ^ 3 * t * (119 / 32) +
            (n : ℝ) ^ 3 * t ^ 2 * (1 / 16) + (n : ℝ) ^ 4 * (7 / 16) +
            (n : ℝ) ^ 4 * t * (25 / 16) + (n : ℝ) ^ 5 * t * (1 / 4) +
            t * (27 / 64) := by
      rw [hu_eq]; ring
    rw [hid]
    positivity

/-- For `r ≥ 2` and `p ∈ (0, 1)`, `0 < varianceEffFactor k r p`. -/
theorem varianceEffFactor_pos (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p : ℝ}
    (hp : p ∈ Ioo 0 1) : 0 < varianceEffFactor k r p := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  cases k
  · rw [varianceEffFactor_rr, sub_pos, div_lt_one (by linarith [hp.1])]
    nlinarith [hp.1, hp.2]
  · exact (varianceEffFactor_log_bounds hr hp).1
  · rw [varianceEffFactor_oddsRat, sub_pos, div_lt_one (by linarith [hp.1])]
    nlinarith [hp.1, hp.2]
  · exact (varianceEffFactor_log_bounds hr hp).1

/-- For `r ≥ 2` and `p ∈ (0, 1)`, `varianceEffFactor k r p < 1`. -/
theorem varianceEffFactor_lt_one (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p : ℝ}
    (hp : p ∈ Ioo 0 1) : varianceEffFactor k r p < 1 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpq : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  cases k
  · rw [varianceEffFactor_rr, sub_lt_self_iff]
    exact div_pos hpq (by linarith [hp.1])
  · exact (varianceEffFactor_log_bounds hr hp).2
  · rw [varianceEffFactor_oddsRat, sub_lt_self_iff]
    exact div_pos hpq (by linarith [hp.1])
  · exact (varianceEffFactor_log_bounds hr hp).2

end Papers.arxiv_2604_04278

end
