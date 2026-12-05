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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2604_04278.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cramér–Rao Efficiency Numerators, Reparameterizations, and Worst-Case Bounds

Given two independent Bernoulli populations with success probabilities `p₁, p₂ ∈ (0, 1)`, this
module formalizes under standard Lean axioms (`arXiv:2604.04278v2`):

* the pair-sampling Cramér–Rao variance-bound numerator
  `(∂ζ/∂p₁)² p₁(1 - p₁) + (∂ζ/∂p₂)² p₂(1 - p₂)` defined via `deriv`, together with exact
  partial-derivative evaluations and closed forms for relative risk, log relative risk, odds
  ratio, and log odds ratio;
* the `(φ, θ)` reparameterization identities (`φ = √(p₁ p₂)`, `θ = p₁ / p₂`) for the
  sampling-efficiency lower bound and the relative-risk and odds-ratio efficiency factors;
* the calculus and algebraic minimization over `θ > 0`, strict monotonicity on `(0, 1)`, and
  right-hand limit as `φ → 0⁺` for the `θ`-independent relative-risk and log-relative-risk
  efficiency lower bound `rrIndepEffBound`;
* the rational reduction on `θ ∈ (0, 1]`, derivative evaluation and nonnegativity, `θ ↦ 1 / θ`
  and `α ↦ -α` inversion symmetry, worst-case lower bound over `θ > 0`, strict monotonicity on
  `(0, 1)`, and right-hand limit as `ρ → 0⁺` for the `θ`-independent odds-ratio and
  log-odds-ratio efficiency lower bound `orIndepEffBound`;
* intermediate-step formalization notes, counterexamples, and sharp repairs for
  `\label{eq: inf efficm, RR large, OR LOR}` (`Mendo4.tex:930-934`) and the Descartes' rule
  remark at `Mendo4.tex:903`.

## Main declarations

* `Papers.«arxiv-2604.04278».cramerRaoPairNumerator`,
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator_rr`,
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator_lrr`,
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator_oddsRat`,
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator_lor`,
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator_pos`.
* `Papers.«arxiv-2604.04278».samplingEffBound_reparam`,
  `Papers.«arxiv-2604.04278».rrEffBoundFactor_reparam`,
  `Papers.«arxiv-2604.04278».orEffBoundFactor_reparam`.
* `Papers.«arxiv-2604.04278».rrMainFactor`, `Papers.«arxiv-2604.04278».rrSefFactor`,
  `Papers.«arxiv-2604.04278».rrIndepEffBound`,
  `Papers.«arxiv-2604.04278».rrMainFactor_ge`, `Papers.«arxiv-2604.04278».rrSefFactor_ge`,
  `Papers.«arxiv-2604.04278».strictAntiOn_rrIndepEffBound`,
  `Papers.«arxiv-2604.04278».tendsto_rrIndepEffBound_nhdsWithin_zero`.
* `Papers.«arxiv-2604.04278».orMainFactor`, `Papers.«arxiv-2604.04278».orMainFactorSmall`,
  `Papers.«arxiv-2604.04278».orIndepEffBound`,
  `Papers.«arxiv-2604.04278».orMainFactor_ge`,
  `Papers.«arxiv-2604.04278».strictAntiOn_orIndepEffBound`,
  `Papers.«arxiv-2604.04278».tendsto_orIndepEffBound_nhdsWithin_zero`.
* `Papers.«arxiv-2604.04278».orMainFactor_one_lt_inv_sub`,
  `Papers.«arxiv-2604.04278».exists_orMainFactor_large_lt_inv_sub`,
  `Papers.«arxiv-2604.04278».orMainFactor_large_ge`,
  `Papers.«arxiv-2604.04278».isGLB_orMainFactor_Ici_one`,
  `Papers.«arxiv-2604.04278».orMainFactorSmall_deriv_num_pos_witness`.

## Source correspondence

* `\label{eq: efic gen}`, `\label{eq: efic RR}`, `\label{eq: efic OR}` —
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator`,
  `Papers.«arxiv-2604.04278».deriv_relativeRisk_fst`,
  `Papers.«arxiv-2604.04278».deriv_relativeRisk_snd`,
  `Papers.«arxiv-2604.04278».deriv_logRelativeRisk_fst`,
  `Papers.«arxiv-2604.04278».deriv_logRelativeRisk_snd`,
  `Papers.«arxiv-2604.04278».deriv_oddsRatio_fst`,
  `Papers.«arxiv-2604.04278».deriv_oddsRatio_snd`,
  `Papers.«arxiv-2604.04278».deriv_logOddsRatio_fst`,
  `Papers.«arxiv-2604.04278».deriv_logOddsRatio_snd`,
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator_rr`,
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator_lrr`,
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator_oddsRat`,
  `Papers.«arxiv-2604.04278».cramerRaoPairNumerator_lor`.
* `\label{eq: sef >}`, `\label{eq: efic RR LRR}`, `\label{eq: efic OR LOR}` —
  `Papers.«arxiv-2604.04278».samplingEffBound_reparam`,
  `Papers.«arxiv-2604.04278».rrEffBoundFactor_reparam`,
  `Papers.«arxiv-2604.04278».orEffBoundFactor_reparam`.
* `\label{theo: effic RR LRR, indep of RR}`, `\label{eq: efic RR LRR, indep of RR}`,
  `\label{eq: efic RR LRR, indep of RR, lim}`, `\label{eq: efficm RR LRR}`,
  `\label{eq: sefm RR LRR}`, `\label{eq: partial efficm partial sqrt RR}`,
  `\label{eq: sqrt RR arginf}`, `\label{eq: 1 / sqrt RR arginf}`,
  `\label{eq: efficm RR LRR 2}`, `\label{eq: RR arginf}`, `\label{eq: secm RR LRR 2}` —
  `Papers.«arxiv-2604.04278».rrIndepEffBound`, `Papers.«arxiv-2604.04278».rrMainFactor`,
  `Papers.«arxiv-2604.04278».rrSefFactor`,
  `Papers.«arxiv-2604.04278».deriv_rrMainFactor_sqrt`,
  `Papers.«arxiv-2604.04278».rrMainFactor_ge`, `Papers.«arxiv-2604.04278».rrSefFactor_ge`,
  `Papers.«arxiv-2604.04278».rrIndepEffBound_le_mul_factors`,
  `Papers.«arxiv-2604.04278».strictAntiOn_rrIndepEffBound`,
  `Papers.«arxiv-2604.04278».tendsto_rrIndepEffBound_nhdsWithin_zero`.
* `\label{theo: effic OR LOR, indep of RR}`, `\label{eq: efic OR LOR, indep of RR}`,
  `\label{eq: efic OR LOR, indep of RR, lim}`, `\label{eq: efficm OR LOR}`,
  `\label{eq: efficm get OR LOR}`, `\label{eq: efficm OR LOR 2}`,
  `\label{eq: der efficm OR LOR}`, `\label{eq: der efficm OR LOR at 1}`,
  `\label{eq: der efficm OR LOR non-neg}`, `\label{eq: inf efficm, RR small, OR LOR}`,
  `\label{eq: inf efficm, RR large, OR LOR}` —
  `Papers.«arxiv-2604.04278».orIndepEffBound`, `Papers.«arxiv-2604.04278».orMainFactor`,
  `Papers.«arxiv-2604.04278».orMainFactorSmall`,
  `Papers.«arxiv-2604.04278».orMainFactor_eq_orMainFactorSmall`,
  `Papers.«arxiv-2604.04278».deriv_orMainFactorSmall`,
  `Papers.«arxiv-2604.04278».deriv_orMainFactorSmall_one`,
  `Papers.«arxiv-2604.04278».deriv_orMainFactorSmall_nonneg`,
  `Papers.«arxiv-2604.04278».monotoneOn_orMainFactorSmall`,
  `Papers.«arxiv-2604.04278».orMainFactor_inv`,
  `Papers.«arxiv-2604.04278».orMainFactor_large_ge`,
  `Papers.«arxiv-2604.04278».isGLB_orMainFactor_Ici_one`,
  `Papers.«arxiv-2604.04278».orMainFactor_ge`,
  `Papers.«arxiv-2604.04278».orIndepEffBound_le_mul_orMainFactor`,
  `Papers.«arxiv-2604.04278».strictAntiOn_orIndepEffBound`,
  `Papers.«arxiv-2604.04278».tendsto_orIndepEffBound_nhdsWithin_zero`.

## Formalization notes

* Intermediate-step note in `Mendo4.tex:930-934` (`\label{eq: inf efficm, RR large, OR LOR}`,
  `arXiv:2604.04278v2`): the paper claims `inf_{θ ∈ [1, ∞)} ω = (1 - ρ) / (r - α)` by replacing
  `θ` with `1 / θ` and `α` with `-α` in `\label{eq: inf efficm, RR small, OR LOR}`, overlooking
  that `deriv_orMainFactorSmall_nonneg` requires `0 ≤ α`. Counterexamples:
  `Papers.arxiv_2604_04278.orMainFactor_one_lt_inv_sub` and
  `Papers.arxiv_2604_04278.exists_orMainFactor_large_lt_inv_sub`. Sharp repair:
  `Papers.arxiv_2604_04278.isGLB_orMainFactor_Ici_one` establishes the true infimum
  `min (1 / r) ((1 - ρ) / (r - α))`, which still lies above `(1 - ρ) / (r + α)`
  (`Papers.arxiv_2604_04278.orMainFactor_inv_div_add_le_min`), leaving Theorem 4 intact.
* Proof-prose note in `Mendo4.tex:903` (`arXiv:2604.04278v2`): for `ρ > (r - α) / (2 * r)`,
  Descartes' rule of signs yields two or zero positive roots rather than necessarily two;
  `Papers.arxiv_2604_04278.orMainFactorSmall_deriv_num_pos_witness` exhibits `r = 2`, `α = 1`,
  `ρ = 9 / 10` where the numerator is strictly positive on `ℝ` (while `0 ≤ deriv` still holds).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04278

open Filter Real Set
open scoped Topology

/-! ### Cramér–Rao pair-sampling numerator and partial derivatives -/

/-- The pair-sampling Cramér–Rao variance-bound numerator
`(∂ζ/∂p₁)² p₁(1 - p₁) + (∂ζ/∂p₂)² p₂(1 - p₂)` for the association parameter `ζ = assocParam k`. -/
def cramerRaoPairNumerator (k : EstimatorKind) (p₁ p₂ : ℝ) : ℝ :=
  (deriv (fun x ↦ assocParam k x p₂) p₁) ^ 2 * p₁ * (1 - p₁) +
    (deriv (fun y ↦ assocParam k p₁ y) p₂) ^ 2 * p₂ * (1 - p₂)

theorem cramerRaoPairNumerator_def :
    cramerRaoPairNumerator = fun k p₁ p₂ ↦
      (deriv (fun x ↦ assocParam k x p₂) p₁) ^ 2 * p₁ * (1 - p₁) +
        (deriv (fun y ↦ assocParam k p₁ y) p₂) ^ 2 * p₂ * (1 - p₂) := by rfl

@[simp, grind =]
theorem cramerRaoPairNumerator_apply (k : EstimatorKind) (p₁ p₂ : ℝ) :
    cramerRaoPairNumerator k p₁ p₂ =
      (deriv (fun x ↦ assocParam k x p₂) p₁) ^ 2 * p₁ * (1 - p₁) +
        (deriv (fun y ↦ assocParam k p₁ y) p₂) ^ 2 * p₂ * (1 - p₂) := by rfl

private theorem hasDerivAt_relativeRisk_fst (p₁ p₂ : ℝ) :
    HasDerivAt (fun x ↦ relativeRisk x p₂) (1 / p₂) p₁ := by
  have hfun : (fun x ↦ relativeRisk x p₂) = fun x ↦ x / p₂ := by
    funext x; exact relativeRisk_apply x p₂
  rw [hfun]
  exact (hasDerivAt_id p₁).div_const p₂

private theorem hasDerivAt_relativeRisk_snd (p₁ : ℝ) {p₂ : ℝ} (hp₂ : p₂ ≠ 0) :
    HasDerivAt (fun y ↦ relativeRisk p₁ y) (-p₁ / p₂ ^ 2) p₂ := by
  have hfun : (fun y ↦ relativeRisk p₁ y) = fun y ↦ p₁ / y := by
    funext y; exact relativeRisk_apply p₁ y
  rw [hfun]
  exact ((hasDerivAt_const p₂ p₁).div (hasDerivAt_id p₂) hp₂).congr_deriv (by simp)

private theorem hasDerivAt_oddsRatio_fst {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    HasDerivAt (fun x ↦ oddsRatio x p₂) (oddsRatio p₁ p₂ / (p₁ * (1 - p₁))) p₁ := by
  have hfun : (fun x ↦ oddsRatio x p₂) = fun x ↦ x * (1 - p₂) / (p₂ * (1 - x)) := by
    funext x; exact oddsRatio_apply x p₂
  rw [hfun]
  have hnum : HasDerivAt (fun x ↦ x * (1 - p₂)) (1 * (1 - p₂)) p₁ :=
    (hasDerivAt_id p₁).mul_const (1 - p₂)
  have hden : HasDerivAt (fun x ↦ p₂ * (1 - x)) (p₂ * -1) p₁ :=
    (((hasDerivAt_const p₁ (1 : ℝ)).sub (hasDerivAt_id p₁)).const_mul p₂).congr_deriv (by ring)
  have h1p₁ : 1 - p₁ ≠ 0 := (sub_pos.mpr hp₁.2).ne'
  exact (hnum.div hden (mul_ne_zero hp₂.1.ne' h1p₁)).congr_deriv (by
    rw [oddsRatio_apply]
    field_simp [hp₁.1.ne', hp₂.1.ne', h1p₁]
    ring)

private theorem hasDerivAt_oddsRatio_snd {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    HasDerivAt (fun y ↦ oddsRatio p₁ y) (-oddsRatio p₁ p₂ / (p₂ * (1 - p₂))) p₂ := by
  have hfun : (fun y ↦ oddsRatio p₁ y) = fun y ↦ p₁ * (1 - y) / (y * (1 - p₁)) := by
    funext y; exact oddsRatio_apply p₁ y
  rw [hfun]
  have hnum : HasDerivAt (fun y ↦ p₁ * (1 - y)) (p₁ * -1) p₂ :=
    (((hasDerivAt_const p₂ (1 : ℝ)).sub (hasDerivAt_id p₂)).const_mul p₁).congr_deriv (by ring)
  have hden : HasDerivAt (fun y ↦ y * (1 - p₁)) (1 * (1 - p₁)) p₂ :=
    (hasDerivAt_id p₂).mul_const (1 - p₁)
  have h1p₁ : 1 - p₁ ≠ 0 := (sub_pos.mpr hp₁.2).ne'
  have h1p₂ : 1 - p₂ ≠ 0 := (sub_pos.mpr hp₂.2).ne'
  exact (hnum.div hden (mul_ne_zero hp₂.1.ne' h1p₁)).congr_deriv (by
    rw [oddsRatio_apply]
    field_simp [hp₂.1.ne', h1p₁, h1p₂]
    ring)

/-- Partial derivative of `relativeRisk` with respect to `p₁` for `p₁ ∈ (0, 1)`. -/
theorem deriv_relativeRisk_fst {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) :
    deriv (fun x ↦ relativeRisk x p₂) p₁ = relativeRisk p₁ p₂ / p₁ := by
  rw [(hasDerivAt_relativeRisk_fst p₁ p₂).deriv, relativeRisk_apply]
  field_simp [hp₁.1.ne']

/-- Partial derivative of `relativeRisk` with respect to `p₂` for `p₂ ∈ (0, 1)`. -/
theorem deriv_relativeRisk_snd {p₁ p₂ : ℝ} (hp₂ : p₂ ∈ Ioo 0 1) :
    deriv (fun y ↦ relativeRisk p₁ y) p₂ = -relativeRisk p₁ p₂ / p₂ := by
  rw [(hasDerivAt_relativeRisk_snd p₁ hp₂.1.ne').deriv, relativeRisk_apply]
  field_simp [hp₂.1.ne']

/-- Partial derivative of `logRelativeRisk` with respect to `p₁` for `p₁, p₂ ∈ (0, 1)`. -/
theorem deriv_logRelativeRisk_fst {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    deriv (fun x ↦ logRelativeRisk x p₂) p₁ = 1 / p₁ := by
  have hfun : (fun x ↦ logRelativeRisk x p₂) = fun x ↦ Real.log (relativeRisk x p₂) := by
    funext x; exact logRelativeRisk_eq_log_relativeRisk x p₂
  rw [hfun]
  have hd := (hasDerivAt_relativeRisk_fst p₁ p₂).log (relativeRisk_pos hp₁ hp₂).ne'
  rw [hd.deriv, relativeRisk_apply]
  field_simp [hp₁.1.ne', hp₂.1.ne']

/-- Partial derivative of `logRelativeRisk` with respect to `p₂` for `p₁, p₂ ∈ (0, 1)`. -/
theorem deriv_logRelativeRisk_snd {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    deriv (fun y ↦ logRelativeRisk p₁ y) p₂ = -1 / p₂ := by
  have hfun : (fun y ↦ logRelativeRisk p₁ y) = fun y ↦ Real.log (relativeRisk p₁ y) := by
    funext y; exact logRelativeRisk_eq_log_relativeRisk p₁ y
  rw [hfun]
  have hd := (hasDerivAt_relativeRisk_snd p₁ hp₂.1.ne').log (relativeRisk_pos hp₁ hp₂).ne'
  rw [hd.deriv, relativeRisk_apply]
  field_simp [hp₁.1.ne', hp₂.1.ne']

/-- Partial derivative of `oddsRatio` with respect to `p₁` for `p₁, p₂ ∈ (0, 1)`. -/
theorem deriv_oddsRatio_fst {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    deriv (fun x ↦ oddsRatio x p₂) p₁ = oddsRatio p₁ p₂ / (p₁ * (1 - p₁)) :=
  (hasDerivAt_oddsRatio_fst hp₁ hp₂).deriv

/-- Partial derivative of `oddsRatio` with respect to `p₂` for `p₁, p₂ ∈ (0, 1)`. -/
theorem deriv_oddsRatio_snd {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    deriv (fun y ↦ oddsRatio p₁ y) p₂ = -oddsRatio p₁ p₂ / (p₂ * (1 - p₂)) :=
  (hasDerivAt_oddsRatio_snd hp₁ hp₂).deriv

/-- Partial derivative of `logOddsRatio` with respect to `p₁` for `p₁, p₂ ∈ (0, 1)`. -/
theorem deriv_logOddsRatio_fst {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    deriv (fun x ↦ logOddsRatio x p₂) p₁ = 1 / (p₁ * (1 - p₁)) := by
  have hfun : (fun x ↦ logOddsRatio x p₂) = fun x ↦ Real.log (oddsRatio x p₂) := by
    funext x; exact logOddsRatio_eq_log_oddsRatio x p₂
  rw [hfun]
  have hd := (hasDerivAt_oddsRatio_fst hp₁ hp₂).log (oddsRatio_pos hp₁ hp₂).ne'
  rw [hd.deriv]
  have hψ : oddsRatio p₁ p₂ ≠ 0 := (oddsRatio_pos hp₁ hp₂).ne'
  have hp : p₁ * (1 - p₁) ≠ 0 := mul_ne_zero hp₁.1.ne' (sub_pos.mpr hp₁.2).ne'
  field_simp [hψ, hp]

/-- Partial derivative of `logOddsRatio` with respect to `p₂` for `p₁, p₂ ∈ (0, 1)`. -/
theorem deriv_logOddsRatio_snd {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    deriv (fun y ↦ logOddsRatio p₁ y) p₂ = -1 / (p₂ * (1 - p₂)) := by
  have hfun : (fun y ↦ logOddsRatio p₁ y) = fun y ↦ Real.log (oddsRatio p₁ y) := by
    funext y; exact logOddsRatio_eq_log_oddsRatio p₁ y
  rw [hfun]
  have hd := (hasDerivAt_oddsRatio_snd hp₁ hp₂).log (oddsRatio_pos hp₁ hp₂).ne'
  rw [hd.deriv]
  have hψ : oddsRatio p₁ p₂ ≠ 0 := (oddsRatio_pos hp₁ hp₂).ne'
  have hp : p₂ * (1 - p₂) ≠ 0 := mul_ne_zero hp₂.1.ne' (sub_pos.mpr hp₂.2).ne'
  field_simp [hψ, hp]

/-- Closed form of `cramerRaoPairNumerator` for relative risk (`EstimatorKind.rr`). -/
theorem cramerRaoPairNumerator_rr {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    cramerRaoPairNumerator .rr p₁ p₂ =
      (1 / p₁ + 1 / p₂ - 2) * (relativeRisk p₁ p₂) ^ 2 := by
  simp only [cramerRaoPairNumerator_apply, assocParam_rr,
    deriv_relativeRisk_fst hp₁, deriv_relativeRisk_snd hp₂]
  field_simp [hp₁.1.ne', hp₂.1.ne']
  ring

/-- Closed form of `cramerRaoPairNumerator` for log relative risk (`EstimatorKind.lrr`). -/
theorem cramerRaoPairNumerator_lrr {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    cramerRaoPairNumerator .lrr p₁ p₂ = 1 / p₁ + 1 / p₂ - 2 := by
  simp only [cramerRaoPairNumerator_apply, assocParam_lrr,
    deriv_logRelativeRisk_fst hp₁ hp₂, deriv_logRelativeRisk_snd hp₁ hp₂]
  field_simp [hp₁.1.ne', hp₂.1.ne']
  ring

/-- Closed form of `cramerRaoPairNumerator` for odds ratio (`EstimatorKind.oddsRat`). -/
theorem cramerRaoPairNumerator_oddsRat {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    cramerRaoPairNumerator .oddsRat p₁ p₂ =
      (1 / (p₁ * (1 - p₁)) + 1 / (p₂ * (1 - p₂))) * (oddsRatio p₁ p₂) ^ 2 := by
  simp only [cramerRaoPairNumerator_apply, assocParam_oddsRat,
    deriv_oddsRatio_fst hp₁ hp₂, deriv_oddsRatio_snd hp₁ hp₂]
  have h1 : p₁ * (1 - p₁) ≠ 0 := mul_ne_zero hp₁.1.ne' (sub_pos.mpr hp₁.2).ne'
  have h2 : p₂ * (1 - p₂) ≠ 0 := mul_ne_zero hp₂.1.ne' (sub_pos.mpr hp₂.2).ne'
  field_simp [h1, h2]

/-- Closed form of `cramerRaoPairNumerator` for log odds ratio (`EstimatorKind.lor`). -/
theorem cramerRaoPairNumerator_lor {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    cramerRaoPairNumerator .lor p₁ p₂ =
      1 / (p₁ * (1 - p₁)) + 1 / (p₂ * (1 - p₂)) := by
  simp only [cramerRaoPairNumerator_apply, assocParam_lor,
    deriv_logOddsRatio_fst hp₁ hp₂, deriv_logOddsRatio_snd hp₁ hp₂]
  have h1 : p₁ * (1 - p₁) ≠ 0 := mul_ne_zero hp₁.1.ne' (sub_pos.mpr hp₁.2).ne'
  have h2 : p₂ * (1 - p₂) ≠ 0 := mul_ne_zero hp₂.1.ne' (sub_pos.mpr hp₂.2).ne'
  field_simp [h1, h2]

/-- For `p₁, p₂ ∈ (0, 1)`, the Cramér–Rao pair-sampling numerator is strictly positive for all
four estimator modes. -/
theorem cramerRaoPairNumerator_pos (k : EstimatorKind) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) : 0 < cramerRaoPairNumerator k p₁ p₂ := by
  have hinv₁ : 1 < 1 / p₁ := (one_lt_div hp₁.1).mpr hp₁.2
  have hinv₂ : 1 < 1 / p₂ := (one_lt_div hp₂.1).mpr hp₂.2
  have hrr : 0 < 1 / p₁ + 1 / p₂ - 2 := by linarith
  have hor : 0 < 1 / (p₁ * (1 - p₁)) + 1 / (p₂ * (1 - p₂)) :=
    add_pos (one_div_pos.mpr (mul_pos hp₁.1 (sub_pos.mpr hp₁.2)))
      (one_div_pos.mpr (mul_pos hp₂.1 (sub_pos.mpr hp₂.2)))
  cases k
  · rw [cramerRaoPairNumerator_rr hp₁ hp₂]
    exact mul_pos hrr (sq_pos_of_pos (relativeRisk_pos hp₁ hp₂))
  · rw [cramerRaoPairNumerator_lrr hp₁ hp₂]
    exact hrr
  · rw [cramerRaoPairNumerator_oddsRat hp₁ hp₂]
    exact mul_pos hor (sq_pos_of_pos (oddsRatio_pos hp₁ hp₂))
  · rw [cramerRaoPairNumerator_lor hp₁ hp₂]
    exact hor

/-! ### Reparameterization identities for efficiency lower bounds -/

/-- Reparameterization of the pair-sampling efficiency lower bound from `(p₁, p₂)` to
`φ = geomMeanProb p₁ p₂` and `θ = relativeRisk p₁ p₂`. -/
theorem samplingEffBound_reparam {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (r : ℕ) (α : ℝ) :
    1 / (1 + Real.sqrt (p₁ * p₂ / (2 * (((r : ℝ) + α) * p₂ + ((r : ℝ) - α) * p₁)))) =
      1 / (1 + Real.sqrt (geomMeanProb p₁ p₂ /
        (2 * (((r : ℝ) + α) / Real.sqrt (relativeRisk p₁ p₂) +
          ((r : ℝ) - α) * Real.sqrt (relativeRisk p₁ p₂))))) := by
  set φ := geomMeanProb p₁ p₂
  set s := Real.sqrt (relativeRisk p₁ p₂)
  have hφ : φ ≠ 0 := (geomMeanProb_pos hp₁ hp₂).ne'
  have hp₁_eq : p₁ = φ * s := p₁_eq_geomMeanProb_mul_sqrt_relativeRisk hp₁ hp₂
  have hp₂_eq : p₂ = φ / s := p₂_eq_geomMeanProb_div_sqrt_relativeRisk hp₁ hp₂
  have hprod : p₁ * p₂ = φ * φ := by
    have hsq : φ ^ 2 = p₁ * p₂ := by
      dsimp [φ]; rw [geomMeanProb_apply, Real.sq_sqrt (mul_nonneg hp₁.1.le hp₂.1.le)]
    linarith [sq φ]
  have hden :
      2 * (((r : ℝ) + α) * p₂ + ((r : ℝ) - α) * p₁) =
        φ * (2 * (((r : ℝ) + α) / s + ((r : ℝ) - α) * s)) := by
    rw [hp₁_eq, hp₂_eq]; ring
  rw [hprod, hden, mul_div_mul_left _ _ hφ]

/-- Reparameterization of the relative-risk and log-relative-risk efficiency bound factor from
`(p₁, p₂)` to `φ = geomMeanProb p₁ p₂` and `θ = relativeRisk p₁ p₂`. -/
theorem rrEffBoundFactor_reparam {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (r : ℕ) (α μ : ℝ) :
    (p₂ * (1 - p₁) + p₁ * (1 - p₂)) * ((r : ℝ) - μ) /
        (((r : ℝ) + α) * p₂ + ((r : ℝ) - α) * p₁) =
      (1 / Real.sqrt (relativeRisk p₁ p₂) + Real.sqrt (relativeRisk p₁ p₂) -
          2 * geomMeanProb p₁ p₂) * ((r : ℝ) - μ) /
        (((r : ℝ) + α) / Real.sqrt (relativeRisk p₁ p₂) +
          ((r : ℝ) - α) * Real.sqrt (relativeRisk p₁ p₂)) := by
  set φ := geomMeanProb p₁ p₂
  set s := Real.sqrt (relativeRisk p₁ p₂)
  have hφ : φ ≠ 0 := (geomMeanProb_pos hp₁ hp₂).ne'
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (relativeRisk_pos hp₁ hp₂)).ne'
  have hp₁_eq : p₁ = φ * s := p₁_eq_geomMeanProb_mul_sqrt_relativeRisk hp₁ hp₂
  have hp₂_eq : p₂ = φ / s := p₂_eq_geomMeanProb_div_sqrt_relativeRisk hp₁ hp₂
  have hnum :
      (p₂ * (1 - p₁) + p₁ * (1 - p₂)) * ((r : ℝ) - μ) =
        φ * ((1 / s + s - 2 * φ) * ((r : ℝ) - μ)) := by
    rw [hp₁_eq, hp₂_eq]; field_simp [hs]; ring
  have hden :
      ((r : ℝ) + α) * p₂ + ((r : ℝ) - α) * p₁ =
        φ * (((r : ℝ) + α) / s + ((r : ℝ) - α) * s) := by
    rw [hp₁_eq, hp₂_eq]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hφ]

/-- Reparameterization of the odds-ratio and log-odds-ratio efficiency bound factor from
`(p₁, p₂)` to `φ = geomMeanProb p₁ p₂` and `θ = relativeRisk p₁ p₂`. -/
theorem orEffBoundFactor_reparam {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (r : ℕ) (α μ : ℝ) :
    (p₁ * (1 - p₁) + p₂ * (1 - p₂)) * ((r : ℝ) - μ) /
        (((r : ℝ) + α) * p₂ * (1 - p₁) + ((r : ℝ) - α) * p₁ * (1 - p₂)) =
      (1 / Real.sqrt (relativeRisk p₁ p₂) + Real.sqrt (relativeRisk p₁ p₂) -
          geomMeanProb p₁ p₂ * (1 / relativeRisk p₁ p₂ + relativeRisk p₁ p₂)) *
        ((r : ℝ) - μ) /
        (((r : ℝ) + α) * (1 / Real.sqrt (relativeRisk p₁ p₂) - geomMeanProb p₁ p₂) +
          ((r : ℝ) - α) * (Real.sqrt (relativeRisk p₁ p₂) - geomMeanProb p₁ p₂)) := by
  set φ := geomMeanProb p₁ p₂
  set θ := relativeRisk p₁ p₂
  set s := Real.sqrt θ
  have hφ : φ ≠ 0 := (geomMeanProb_pos hp₁ hp₂).ne'
  have hθ : 0 < θ := relativeRisk_pos hp₁ hp₂
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  have hs_sq : s ^ 2 = θ := Real.sq_sqrt hθ.le
  have hp₁_eq : p₁ = φ * s := p₁_eq_geomMeanProb_mul_sqrt_relativeRisk hp₁ hp₂
  have hp₂_eq : p₂ = φ / s := p₂_eq_geomMeanProb_div_sqrt_relativeRisk hp₁ hp₂
  have hnum :
      (p₁ * (1 - p₁) + p₂ * (1 - p₂)) * ((r : ℝ) - μ) =
        φ * ((1 / s + s - φ * (1 / θ + θ)) * ((r : ℝ) - μ)) := by
    rw [hp₁_eq, hp₂_eq, ← hs_sq]
    field_simp [hs]
    ring
  have hden :
      ((r : ℝ) + α) * p₂ * (1 - p₁) + ((r : ℝ) - α) * p₁ * (1 - p₂) =
        φ * (((r : ℝ) + α) * (1 / s - φ) + ((r : ℝ) - α) * (s - φ)) := by
    rw [hp₁_eq, hp₂_eq]
    field_simp [hs]
  rw [hnum, hden, mul_div_mul_left _ _ hφ]

/-! ### Worst-case bound and monotonicity for relative risk and log relative risk -/

/-- The `θ`-independent efficiency lower bound for the relative-risk and log-relative-risk
estimators as a function of `φ = √(p₁ p₂)`. -/
def rrIndepEffBound (k : EstimatorKind) (r : ℕ) (φ : ℝ) : ℝ :=
  (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ))) *
    (((r : ℝ) - Real.sqrt ((k.adjSuccesses : ℝ) ^ 2 +
        φ ^ 2 * ((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2))) /
      ((r : ℝ) - (k.adjSuccesses : ℝ))) *
    (2 * (((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) /
      (2 * (((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) + Real.sqrt φ))

theorem rrIndepEffBound_def :
    rrIndepEffBound = fun (k : EstimatorKind) (r : ℕ) φ ↦
      (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ))) *
        (((r : ℝ) - Real.sqrt ((k.adjSuccesses : ℝ) ^ 2 +
            φ ^ 2 * ((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2))) /
          ((r : ℝ) - (k.adjSuccesses : ℝ))) *
        (2 * (((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) /
          (2 * (((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) + Real.sqrt φ)) := by
  rfl

@[simp, grind =]
theorem rrIndepEffBound_apply (k : EstimatorKind) (r : ℕ) (φ : ℝ) :
    rrIndepEffBound k r φ =
      (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ))) *
        (((r : ℝ) - Real.sqrt ((k.adjSuccesses : ℝ) ^ 2 +
            φ ^ 2 * ((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2))) /
          ((r : ℝ) - (k.adjSuccesses : ℝ))) *
        (2 * (((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) /
          (2 * (((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) + Real.sqrt φ)) := by
  rfl

/-- The main `(φ, θ)` factor `ω` in the relative-risk and log-relative-risk efficiency bound. -/
def rrMainFactor (r : ℕ) (α φ θ : ℝ) : ℝ :=
  (1 / Real.sqrt θ + Real.sqrt θ - 2 * φ) /
    (((r : ℝ) + α) / Real.sqrt θ + ((r : ℝ) - α) * Real.sqrt θ)

theorem rrMainFactor_def :
    rrMainFactor = fun (r : ℕ) α φ θ ↦
      (1 / Real.sqrt θ + Real.sqrt θ - 2 * φ) /
        (((r : ℝ) + α) / Real.sqrt θ + ((r : ℝ) - α) * Real.sqrt θ) := by rfl

@[simp, grind =]
theorem rrMainFactor_apply (r : ℕ) (α φ θ : ℝ) :
    rrMainFactor r α φ θ =
      (1 / Real.sqrt θ + Real.sqrt θ - 2 * φ) /
        (((r : ℝ) + α) / Real.sqrt θ + ((r : ℝ) - α) * Real.sqrt θ) := by rfl

/-- The sampling-efficiency `(φ, θ)` factor `ω_σ` in the relative-risk and log-relative-risk
efficiency bound. -/
def rrSefFactor (r : ℕ) (α φ θ : ℝ) : ℝ :=
  1 / (1 + Real.sqrt (φ /
    (2 * (((r : ℝ) + α) / Real.sqrt θ + ((r : ℝ) - α) * Real.sqrt θ))))

theorem rrSefFactor_def :
    rrSefFactor = fun (r : ℕ) α φ θ ↦
      1 / (1 + Real.sqrt (φ /
        (2 * (((r : ℝ) + α) / Real.sqrt θ + ((r : ℝ) - α) * Real.sqrt θ)))) := by rfl

@[simp, grind =]
theorem rrSefFactor_apply (r : ℕ) (α φ θ : ℝ) :
    rrSefFactor r α φ θ =
      1 / (1 + Real.sqrt (φ /
        (2 * (((r : ℝ) + α) / Real.sqrt θ + ((r : ℝ) - α) * Real.sqrt θ)))) := by rfl

private theorem rrMainFactor_sq_eq {r : ℕ} {α φ s : ℝ} (hs : 0 < s) :
    rrMainFactor r α φ (s ^ 2) =
      (1 + s ^ 2 - 2 * φ * s) / (((r : ℝ) + α) + ((r : ℝ) - α) * s ^ 2) := by
  rw [rrMainFactor_apply, Real.sqrt_sq hs.le]
  have hnum : 1 / s + s - 2 * φ = (1 + s ^ 2 - 2 * φ * s) / s := by
    field_simp [hs.ne']
  have hden : ((r : ℝ) + α) / s + ((r : ℝ) - α) * s =
      (((r : ℝ) + α) + ((r : ℝ) - α) * s ^ 2) / s := by
    field_simp [hs.ne']
  rw [hnum, hden, div_div_div_cancel_right₀ hs.ne']

/-- Derivative of `s ↦ rrMainFactor r α φ (s ^ 2)` with respect to `s = √θ` on `(0, ∞)`. -/
theorem deriv_rrMainFactor_sqrt {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (φ : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun u ↦ rrMainFactor r α φ (u ^ 2)) s =
      (2 * φ * ((r : ℝ) - α) * s ^ 2 + 4 * α * s - 2 * φ * ((r : ℝ) + α)) /
        (((r : ℝ) + α) + ((r : ℝ) - α) * s ^ 2) ^ 2 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden_pos : 0 < ((r : ℝ) + α) + ((r : ℝ) - α) * s ^ 2 := by
    have : 0 < (r : ℝ) - α := by linarith
    have : 0 < (r : ℝ) + α := by linarith
    positivity
  have hnum : HasDerivAt (fun u ↦ 1 + u ^ 2 - 2 * φ * u) (2 * s - 2 * φ) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (0 + 2 * s ^ (2 - 1) * 1) s :=
      (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).pow 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * φ * u) (2 * φ * 1) s :=
      (hasDerivAt_id s).const_mul (2 * φ)
    exact (h1.sub h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun u ↦ ((r : ℝ) + α) + ((r : ℝ) - α) * u ^ 2)
      (2 * ((r : ℝ) - α) * s) s := by
    have hsq : HasDerivAt (fun u : ℝ ↦ ((r : ℝ) - α) * u ^ 2)
        (((r : ℝ) - α) * (2 * s ^ (2 - 1) * 1)) s :=
      ((hasDerivAt_id s).pow 2).const_mul ((r : ℝ) - α)
    exact ((hasDerivAt_const s ((r : ℝ) + α)).add hsq).congr_deriv (by ring)
  have hrat := hnum.div hden hden_pos.ne'
  have hev : (fun u ↦ rrMainFactor r α φ (u ^ 2)) =ᶠ[𝓝 s]
      fun u ↦ (1 + u ^ 2 - 2 * φ * u) / (((r : ℝ) + α) + ((r : ℝ) - α) * u ^ 2) := by
    filter_upwards [lt_mem_nhds hs] with u hu
    exact rrMainFactor_sq_eq hu
  exact (hrat.congr_of_eventuallyEq hev).deriv.trans (by ring)

/-- Reciprocal identity relating the positive critical point `s₀` of
`s ↦ rrMainFactor r α φ (s ^ 2)` to `1 / s₀`. -/
theorem inv_rrMainFactor_argmin_sqrt {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {φ : ℝ} (hφ : 0 < φ) :
    1 / ((-α + Real.sqrt (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))) / (φ * ((r : ℝ) - α))) =
      (α + Real.sqrt (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))) / (φ * ((r : ℝ) + α)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrsub : 0 < (r : ℝ) - α := by linarith
  have hradd : 0 < (r : ℝ) + α := by linarith
  have hrdiff : 0 < (r : ℝ) ^ 2 - α ^ 2 := by nlinarith
  set D := Real.sqrt (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))
  have hD_sq : D ^ 2 = α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hD_gt : α < D := by
    rw [← Real.sqrt_sq hα₀]
    exact Real.sqrt_lt_sqrt (sq_nonneg α) (by nlinarith [sq_pos_of_pos hφ])
  have hsub_ne : -α + D ≠ 0 := by linarith
  field_simp [hφ.ne', hrsub.ne', hradd.ne', hsub_ne]
  nlinarith [hD_sq]

/-- Sharp lower bound on `rrMainFactor r α φ θ` for all `θ > 0` when `r ≥ 2`, `α ∈ [0, 1]`, and
`φ ∈ (0, 1)`. -/
theorem rrMainFactor_ge {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {φ : ℝ} (hφ : φ ∈ Ioo 0 1) {θ : ℝ} (hθ : 0 < θ) :
    ((r : ℝ) - Real.sqrt (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))) / ((r : ℝ) ^ 2 - α ^ 2) ≤
      rrMainFactor r α φ θ := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrsub : 0 < (r : ℝ) - α := by linarith
  have hradd : 0 < (r : ℝ) + α := by linarith
  have hrdiff : 0 < (r : ℝ) ^ 2 - α ^ 2 := by nlinarith
  set s := Real.sqrt θ
  have hs : 0 < s := Real.sqrt_pos.mpr hθ
  have hs_sq : s ^ 2 = θ := Real.sq_sqrt hθ.le
  rw [← hs_sq, rrMainFactor_sq_eq hs]
  have hden : 0 < ((r : ℝ) + α) + ((r : ℝ) - α) * s ^ 2 := by positivity
  set D := Real.sqrt (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hφ.1])
  have hD_sq : D ^ 2 = α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hDa : 0 < D + α := by linarith
  rw [div_le_div_iff₀ hrdiff hden]
  suffices h :
      0 ≤ (D + α) *
        ((1 + s ^ 2 - 2 * φ * s) * ((r : ℝ) ^ 2 - α ^ 2) -
          ((r : ℝ) - D) * (((r : ℝ) + α) + ((r : ℝ) - α) * s ^ 2)) by
    nlinarith
  have hid :
      (D + α) *
          ((1 + s ^ 2 - 2 * φ * s) * ((r : ℝ) ^ 2 - α ^ 2) -
            ((r : ℝ) - D) * (((r : ℝ) + α) + ((r : ℝ) - α) * s ^ 2)) =
        ((r : ℝ) - α) * ((D + α) * s - φ * ((r : ℝ) + α)) ^ 2 +
          ((r : ℝ) + α) * (D ^ 2 - (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))) := by
    ring
  rw [hid, hD_sq, sub_self, mul_zero, add_zero]
  exact mul_nonneg hrsub.le (sq_nonneg _)

private theorem sqrt_four_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (4 * Real.sqrt x) = 2 * x ^ ((1 : ℝ) / 4) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx]
  norm_num

/-- Sharp lower bound on `rrSefFactor r α φ θ` for all `θ > 0` when `r ≥ 2`, `α ∈ [0, 1]`, and
`φ ∈ (0, 1)`, attained at `θ = (r + α) / (r - α)`. -/
theorem rrSefFactor_ge {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {φ : ℝ} (hφ : φ ∈ Ioo 0 1) {θ : ℝ} (hθ : 0 < θ) :
    2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4)) /
        (2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4)) + Real.sqrt φ) ≤
      rrSefFactor r α φ θ := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrsub : 0 < (r : ℝ) - α := by linarith
  have hradd : 0 < (r : ℝ) + α := by linarith
  have hrdiff : 0 < (r : ℝ) ^ 2 - α ^ 2 := by nlinarith
  set s := Real.sqrt θ
  have hs : 0 < s := Real.sqrt_pos.mpr hθ
  have hamgm :
      2 * Real.sqrt ((r : ℝ) ^ 2 - α ^ 2) ≤ ((r : ℝ) + α) / s + ((r : ℝ) - α) * s := by
    set a := Real.sqrt ((r : ℝ) + α)
    set b := Real.sqrt ((r : ℝ) - α)
    have ha_sq : a ^ 2 = (r : ℝ) + α := Real.sq_sqrt hradd.le
    have hb_sq : b ^ 2 = (r : ℝ) - α := Real.sq_sqrt hrsub.le
    have hab : Real.sqrt ((r : ℝ) ^ 2 - α ^ 2) = a * b := by
      have hfac : (r : ℝ) ^ 2 - α ^ 2 = ((r : ℝ) + α) * ((r : ℝ) - α) := by ring
      rw [hfac, Real.sqrt_mul hradd.le]
    rw [hab]
    have hdiff : ((r : ℝ) + α) / s + ((r : ℝ) - α) * s - 2 * (a * b) =
        (a - b * s) ^ 2 / s := by
      field_simp [hs.ne']
      nlinarith [ha_sq, hb_sq]
    linarith [div_nonneg (sq_nonneg (a - b * s)) hs.le]
  have hsqrt_pos : 0 < Real.sqrt ((r : ℝ) ^ 2 - α ^ 2) := Real.sqrt_pos.mpr hrdiff
  have hquot :
      φ / (2 * (((r : ℝ) + α) / s + ((r : ℝ) - α) * s)) ≤
        φ / (4 * Real.sqrt ((r : ℝ) ^ 2 - α ^ 2)) :=
    div_le_div_of_nonneg_left hφ.1.le (by positivity) (by linarith)
  have hrad :
      Real.sqrt (φ / (2 * (((r : ℝ) + α) / s + ((r : ℝ) - α) * s))) ≤
        Real.sqrt φ / (2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4))) := by
    calc Real.sqrt (φ / (2 * (((r : ℝ) + α) / s + ((r : ℝ) - α) * s)))
        ≤ Real.sqrt (φ / (4 * Real.sqrt ((r : ℝ) ^ 2 - α ^ 2))) := Real.sqrt_le_sqrt hquot
      _ = Real.sqrt φ / Real.sqrt (4 * Real.sqrt ((r : ℝ) ^ 2 - α ^ 2)) :=
          Real.sqrt_div hφ.1.le _
      _ = Real.sqrt φ / (2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4))) := by
          rw [sqrt_four_mul_sqrt hrdiff.le]
  set C := 2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4))
  have hC : 0 < C := mul_pos two_pos (Real.rpow_pos_of_pos hrdiff _)
  have hmid : C / (C + Real.sqrt φ) = 1 / (1 + Real.sqrt φ / C) := by
    field_simp [hC.ne', (add_pos hC (Real.sqrt_pos.mpr hφ.1)).ne']
  rw [rrSefFactor_apply, hmid]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem estimatorKind_param_bounds (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) :
    0 ≤ (k.adjSuccesses : ℝ) ∧ (k.adjSuccesses : ℝ) ≤ 1 ∧
      0 < (r : ℝ) - k.mseConst ∧ 0 < (r : ℝ) - (k.adjSuccesses : ℝ) ∧
      0 < (r : ℝ) + (k.adjSuccesses : ℝ) ∧
      0 < (r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2 := by
  have hα₀ : (0 : ℝ) ≤ (k.adjSuccesses : ℝ) := Nat.cast_nonneg _
  have hα₁ : (k.adjSuccesses : ℝ) ≤ 1 := by exact_mod_cast k.adjSuccesses_le_one
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hμ : k.mseConst ≤ 5 / 4 := by cases k <;> norm_num
  exact ⟨hα₀, hα₁, by linarith, by linarith, by linarith, by nlinarith⟩

private theorem sqrt_adj_sq_add_lt {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {φ : ℝ} (hφ : φ ∈ Ioo 0 1) :
    Real.sqrt (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2)) < (r : ℝ) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrdiff : 0 < (r : ℝ) ^ 2 - α ^ 2 := by nlinarith
  have hsq_lt : φ ^ 2 < 1 := by nlinarith [hφ.1, hφ.2]
  have hrad_lt : α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2) < (r : ℝ) ^ 2 := by nlinarith
  exact (Real.sqrt_lt_sqrt (by positivity) hrad_lt).trans_eq (Real.sqrt_sq (by linarith))

/-- Combined `θ`-independent lower bound on `((r : ℝ) - k.mseConst) * rrMainFactor * rrSefFactor`
for `r ≥ 2`, `φ ∈ (0, 1)`, and `θ > 0`. -/
theorem rrIndepEffBound_le_mul_factors (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {φ : ℝ} (hφ : φ ∈ Ioo 0 1) {θ : ℝ} (hθ : 0 < θ) :
    rrIndepEffBound k r φ ≤
      ((r : ℝ) - k.mseConst) * rrMainFactor r (k.adjSuccesses : ℝ) φ θ *
        rrSefFactor r (k.adjSuccesses : ℝ) φ θ := by
  obtain ⟨hα₀, hα₁, hrm, hrsub, hradd, hrdiff⟩ := estimatorKind_param_bounds k hr
  set α : ℝ := (k.adjSuccesses : ℝ)
  set D := Real.sqrt (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))
  have hD_lt : D < (r : ℝ) := sqrt_adj_sq_add_lt hr hα₀ hα₁ hφ
  have hm := rrMainFactor_ge hr hα₀ hα₁ hφ hθ
  have hs := rrSefFactor_ge hr hα₀ hα₁ hφ hθ
  have hm_pos : 0 < ((r : ℝ) - D) / ((r : ℝ) ^ 2 - α ^ 2) :=
    div_pos (sub_pos.mpr hD_lt) hrdiff
  have hs_pos :
      0 < 2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4)) /
        (2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4)) + Real.sqrt φ) := by
    have hC : 0 < ((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hrdiff _
    exact div_pos (mul_pos two_pos hC) (add_pos (mul_pos two_pos hC) (Real.sqrt_pos.mpr hφ.1))
  have hprod := mul_le_mul hm hs hs_pos.le (hm_pos.le.trans hm)
  have hrew :
      rrIndepEffBound k r φ =
        ((r : ℝ) - k.mseConst) *
          ((((r : ℝ) - D) / ((r : ℝ) ^ 2 - α ^ 2)) *
            (2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4)) /
              (2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4)) + Real.sqrt φ))) := by
    rw [rrIndepEffBound_apply]
    change (((r : ℝ) - k.mseConst) / ((r : ℝ) + α)) * (((r : ℝ) - D) / ((r : ℝ) - α)) *
        (2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4)) /
          (2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4)) + Real.sqrt φ)) = _
    field_simp [hradd.ne', hrsub.ne', hrdiff.ne']
    ring
  rw [hrew, mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod hrm.le

/-- Specialization of `rrIndepEffBound_le_mul_factors` to `φ = geomMeanProb p₁ p₂` and
`θ = relativeRisk p₁ p₂` for `p₁, p₂ ∈ (0, 1)`. -/
theorem rrIndepEffBound_le_mul_factors_probs (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    rrIndepEffBound k r (geomMeanProb p₁ p₂) ≤
      ((r : ℝ) - k.mseConst) *
        rrMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) *
        rrSefFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) :=
  rrIndepEffBound_le_mul_factors k hr (geomMeanProb_mem_Ioo hp₁ hp₂) (relativeRisk_pos hp₁ hp₂)

/-- For `r ≥ 2` and `φ ∈ (0, 1)`, `rrIndepEffBound k r φ` is strictly positive. -/
theorem rrIndepEffBound_pos (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {φ : ℝ}
    (hφ : φ ∈ Ioo 0 1) : 0 < rrIndepEffBound k r φ := by
  obtain ⟨hα₀, hα₁, hrm, hrsub, hradd, hrdiff⟩ := estimatorKind_param_bounds k hr
  have hD_lt := sqrt_adj_sq_add_lt hr hα₀ hα₁ hφ
  have hC : 0 < ((r : ℝ) ^ 2 - (k.adjSuccesses : ℝ) ^ 2) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hrdiff _
  rw [rrIndepEffBound_apply]
  exact mul_pos (mul_pos (div_pos hrm hradd) (div_pos (sub_pos.mpr hD_lt) hrsub))
    (div_pos (mul_pos two_pos hC) (add_pos (mul_pos two_pos hC) (Real.sqrt_pos.mpr hφ.1)))

/-- For `r ≥ 2`, `rrIndepEffBound k r` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_rrIndepEffBound (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) :
    StrictAntiOn (rrIndepEffBound k r) (Ioo 0 1) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  obtain ⟨hα₀, hα₁, hrm, hrsub, hradd, hrdiff⟩ := estimatorKind_param_bounds k hr
  set α : ℝ := (k.adjSuccesses : ℝ)
  have hc₁ : 0 < ((r : ℝ) - k.mseConst) / ((r : ℝ) + α) := div_pos hrm hradd
  have hsq : φ₁ ^ 2 < φ₂ ^ 2 := pow_lt_pow_left₀ hlt hφ₁.1.le two_ne_zero
  set D₁ := Real.sqrt (α ^ 2 + φ₁ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))
  set D₂ := Real.sqrt (α ^ 2 + φ₂ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))
  have hD_lt : D₁ < D₂ := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hD₂_r : D₂ < (r : ℝ) := sqrt_adj_sq_add_lt hr hα₀ hα₁ hφ₂
  have hf₂_lt : ((r : ℝ) - D₂) / ((r : ℝ) - α) < ((r : ℝ) - D₁) / ((r : ℝ) - α) :=
    div_lt_div_of_pos_right (by linarith) hrsub
  have hf₂_pos : 0 < ((r : ℝ) - D₂) / ((r : ℝ) - α) := div_pos (sub_pos.mpr hD₂_r) hrsub
  set C := 2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4))
  have hC : 0 < C := mul_pos two_pos (Real.rpow_pos_of_pos hrdiff _)
  have hsqrt_lt : Real.sqrt φ₁ < Real.sqrt φ₂ := Real.sqrt_lt_sqrt hφ₁.1.le hlt
  have hf₃_lt : C / (C + Real.sqrt φ₂) < C / (C + Real.sqrt φ₁) :=
    div_lt_div_of_pos_left hC (add_pos hC (Real.sqrt_pos.mpr hφ₁.1)) (by linarith)
  have hf₃_pos : 0 < C / (C + Real.sqrt φ₂) :=
    div_pos hC (add_pos hC (Real.sqrt_pos.mpr hφ₂.1))
  rw [rrIndepEffBound_apply, rrIndepEffBound_apply, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left (mul_lt_mul'' hf₂_lt hf₃_lt hf₂_pos.le hf₃_pos.le) hc₁

/-- As `φ → 0⁺`, `rrIndepEffBound k r φ` converges to
`(r - k.mseConst) / (r + k.adjSuccesses)`. -/
theorem tendsto_rrIndepEffBound_nhdsWithin_zero (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (rrIndepEffBound k r) (𝓝[>] 0)
      (𝓝 (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ)))) := by
  obtain ⟨hα₀, _, _, hrsub, _, hrdiff⟩ := estimatorKind_param_bounds k hr
  set α : ℝ := (k.adjSuccesses : ℝ)
  set C := 2 * (((r : ℝ) ^ 2 - α ^ 2) ^ ((1 : ℝ) / 4))
  have hC : 0 < C := mul_pos two_pos (Real.rpow_pos_of_pos hrdiff _)
  have hval : rrIndepEffBound k r 0 = ((r : ℝ) - k.mseConst) / ((r : ℝ) + α) := by
    rw [rrIndepEffBound_apply]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
      Real.sqrt_zero]
    rw [Real.sqrt_sq hα₀, div_self hrsub.ne', div_self hC.ne', mul_one, mul_one]
  have hcont : ContinuousAt (rrIndepEffBound k r) 0 := by
    rw [rrIndepEffBound_def]
    have hrad : ContinuousAt (fun φ : ℝ ↦
        Real.sqrt (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))) 0 :=
      Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
    have hf₂ : ContinuousAt (fun φ : ℝ ↦
        ((r : ℝ) - Real.sqrt (α ^ 2 + φ ^ 2 * ((r : ℝ) ^ 2 - α ^ 2))) / ((r : ℝ) - α)) 0 :=
      (continuousAt_const.sub hrad).div_const _
    have hf₃ : ContinuousAt (fun φ : ℝ ↦ C / (C + Real.sqrt φ)) 0 :=
      continuousAt_const.div (continuousAt_const.add Real.continuous_sqrt.continuousAt)
        (by simp [hC.ne'])
    exact (continuousAt_const.mul hf₂).mul hf₃
  rw [← hval]
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-! ### Worst-case bound and monotonicity for odds ratio and log odds ratio -/

/-- The `θ`-independent efficiency lower bound for the odds-ratio and log-odds-ratio estimators
as a function of `ρ = max p₁ p₂`. -/
def orIndepEffBound (k : EstimatorKind) (r : ℕ) (ρ : ℝ) : ℝ :=
  (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ))) * (1 - ρ)

theorem orIndepEffBound_def :
    orIndepEffBound = fun (k : EstimatorKind) (r : ℕ) ρ ↦
      (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ))) * (1 - ρ) := by rfl

@[simp, grind =]
theorem orIndepEffBound_apply (k : EstimatorKind) (r : ℕ) (ρ : ℝ) :
    orIndepEffBound k r ρ =
      (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ))) * (1 - ρ) := by rfl

/-- The `(φ, θ)` factor `ω` in the odds-ratio and log-odds-ratio efficiency bound. -/
def orMainFactor (r : ℕ) (α φ θ : ℝ) : ℝ :=
  (1 / Real.sqrt θ + Real.sqrt θ - φ * (1 / θ + θ)) /
    (((r : ℝ) + α) * (1 / Real.sqrt θ - φ) + ((r : ℝ) - α) * (Real.sqrt θ - φ))

theorem orMainFactor_def :
    orMainFactor = fun (r : ℕ) α φ θ ↦
      (1 / Real.sqrt θ + Real.sqrt θ - φ * (1 / θ + θ)) /
        (((r : ℝ) + α) * (1 / Real.sqrt θ - φ) + ((r : ℝ) - α) * (Real.sqrt θ - φ)) := by rfl

@[simp, grind =]
theorem orMainFactor_apply (r : ℕ) (α φ θ : ℝ) :
    orMainFactor r α φ θ =
      (1 / Real.sqrt θ + Real.sqrt θ - φ * (1 / θ + θ)) /
        (((r : ℝ) + α) * (1 / Real.sqrt θ - φ) + ((r : ℝ) - α) * (Real.sqrt θ - φ)) := by rfl

/-- Rational form of `orMainFactor` in terms of `ρ = max p₁ p₂` and `θ` on the regime `θ ∈ (0, 1]`
where `φ = ρ √θ`. -/
def orMainFactorSmall (r : ℕ) (α ρ θ : ℝ) : ℝ :=
  (1 - ρ + θ - ρ * θ ^ 2) / (((1 - 2 * ρ) * (r : ℝ) - α) * θ + (r : ℝ) + α)

theorem orMainFactorSmall_def :
    orMainFactorSmall = fun (r : ℕ) α ρ θ ↦
      (1 - ρ + θ - ρ * θ ^ 2) / (((1 - 2 * ρ) * (r : ℝ) - α) * θ + (r : ℝ) + α) := by rfl

@[simp, grind =]
theorem orMainFactorSmall_apply (r : ℕ) (α ρ θ : ℝ) :
    orMainFactorSmall r α ρ θ =
      (1 - ρ + θ - ρ * θ ^ 2) / (((1 - 2 * ρ) * (r : ℝ) - α) * θ + (r : ℝ) + α) := by rfl

private theorem orMainFactorSmall_den_pos {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    0 < ((1 - 2 * ρ) * (r : ℝ) - α) * θ + (r : ℝ) + α := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlin :
      ((1 - 2 * ρ) * (r : ℝ) - α) * θ + (r : ℝ) + α =
        ((r : ℝ) + α) * (1 - θ) + 2 * (r : ℝ) * (1 - ρ) * θ := by ring
  rw [hlin]
  rcases eq_or_lt_of_le hθ₁ with rfl | hlt
  · simp only [sub_self, mul_zero, zero_add, mul_one]
    exact mul_pos (by linarith) (sub_pos.mpr hρ.2)
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sub_pos.mpr hlt))
      (mul_nonneg (mul_nonneg (by linarith) (sub_pos.mpr hρ.2).le) hθ₀)

/-- On `θ ∈ (0, 1]` where `φ = ρ √θ`, `orMainFactor r α (ρ * √θ) θ` reduces to
`orMainFactorSmall r α ρ θ`. -/
theorem orMainFactor_eq_orMainFactorSmall (r : ℕ) (α ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    orMainFactor r α (ρ * Real.sqrt θ) θ = orMainFactorSmall r α ρ θ := by
  set s := Real.sqrt θ
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  have hs_sq : s ^ 2 = θ := Real.sq_sqrt hθ.le
  rw [orMainFactor_apply, orMainFactorSmall_apply]
  have hnum : 1 / s + s - ρ * s * (1 / θ + θ) = (1 - ρ + θ - ρ * θ ^ 2) / s := by
    rw [← hs_sq]; field_simp [hs]; ring
  have hden :
      ((r : ℝ) + α) * (1 / s - ρ * s) + ((r : ℝ) - α) * (s - ρ * s) =
        (((1 - 2 * ρ) * (r : ℝ) - α) * θ + (r : ℝ) + α) / s := by
    rw [← hs_sq]; field_simp [hs]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hs]

private theorem hasDerivAt_orMainFactorSmall {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    HasDerivAt (orMainFactorSmall r α ρ)
      (((-ρ * ((1 - 2 * ρ) * (r : ℝ) - α) * θ ^ 2 - 2 * ρ * ((r : ℝ) + α) * θ +
            ρ * (3 - 2 * ρ) * (r : ℝ) + (2 - ρ) * α) /
          (((1 - 2 * ρ) * (r : ℝ) - α) * θ + (r : ℝ) + α) ^ 2)) θ := by
  rw [orMainFactorSmall_def]
  have hden_pos := orMainFactorSmall_den_pos hr hα₀ hρ hθ.1 hθ.2
  have hnum : HasDerivAt (fun x ↦ 1 - ρ + x - ρ * x ^ 2) (1 - 2 * ρ * θ) θ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - ρ + x) (0 + 1) θ :=
      (hasDerivAt_const θ (1 - ρ)).add (hasDerivAt_id θ)
    have h2 : HasDerivAt (fun x : ℝ ↦ ρ * x ^ 2) (ρ * (2 * θ ^ (2 - 1) * 1)) θ :=
      ((hasDerivAt_id θ).pow 2).const_mul ρ
    exact (h1.sub h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun x ↦ ((1 - 2 * ρ) * (r : ℝ) - α) * x + (r : ℝ) + α)
      ((1 - 2 * ρ) * (r : ℝ) - α) θ := by
    have hlin : (fun x : ℝ ↦ ((1 - 2 * ρ) * (r : ℝ) - α) * x + (r : ℝ) + α) =
        fun x ↦ ((1 - 2 * ρ) * (r : ℝ) - α) * x + ((r : ℝ) + α) := by
      funext x; ring
    rw [hlin]
    exact (((hasDerivAt_id θ).const_mul ((1 - 2 * ρ) * (r : ℝ) - α)).add
      (hasDerivAt_const θ ((r : ℝ) + α))).congr_deriv (by ring)
  exact (hnum.div hden hden_pos.ne').congr_deriv (by ring)

/-- Derivative of `θ ↦ orMainFactorSmall r α ρ θ` on `[0, 1]`. -/
theorem deriv_orMainFactorSmall {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    deriv (orMainFactorSmall r α ρ) θ =
      (-ρ * ((1 - 2 * ρ) * (r : ℝ) - α) * θ ^ 2 - 2 * ρ * ((r : ℝ) + α) * θ +
          ρ * (3 - 2 * ρ) * (r : ℝ) + (2 - ρ) * α) /
        (((1 - 2 * ρ) * (r : ℝ) - α) * θ + (r : ℝ) + α) ^ 2 :=
  (hasDerivAt_orMainFactorSmall hr hα₀ hρ hθ).deriv

/-- Evaluation of `deriv (orMainFactorSmall r α ρ)` at `θ = 1`. -/
theorem deriv_orMainFactorSmall_one {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    deriv (orMainFactorSmall r α ρ) 1 = α / (2 * (r : ℝ) ^ 2 * (1 - ρ)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ.2).ne'
  rw [deriv_orMainFactorSmall hr hα₀ hρ ⟨zero_le_one, le_rfl⟩]
  have hden : ((1 - 2 * ρ) * (r : ℝ) - α) * 1 + (r : ℝ) + α = 2 * (r : ℝ) * (1 - ρ) := by ring
  rw [hden]
  field_simp [hr_ne, h1ρ]
  ring

/-- Nonnegativity of `deriv (orMainFactorSmall r α ρ) θ` for all `θ ∈ (0, 1]` when `r ≥ 2`,
`α ≥ 0`, and `ρ ∈ (0, 1)`. -/
theorem deriv_orMainFactorSmall_nonneg {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {θ : ℝ} (hθ : θ ∈ Ioc 0 1) :
    0 ≤ deriv (orMainFactorSmall r α ρ) θ := by
  rw [deriv_orMainFactorSmall hr hα₀ hρ ⟨hθ.1.le, hθ.2⟩]
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hρ₀ : 0 < ρ := hρ.1
  have hθ₀ : 0 < θ := hθ.1
  have hnum_eq :
      -ρ * ((1 - 2 * ρ) * (r : ℝ) - α) * θ ^ 2 - 2 * ρ * ((r : ℝ) + α) * θ +
          ρ * (3 - 2 * ρ) * (r : ℝ) + (2 - ρ) * α =
        2 * α * (1 - ρ) + ρ * (1 - θ) ^ 2 * ((3 - 2 * ρ) * (r : ℝ) + α) +
          4 * ρ * (r : ℝ) * (1 - ρ) * θ * (1 - θ) := by ring
  rw [hnum_eq]
  have h1ρ : 0 ≤ 1 - ρ := (sub_pos.mpr hρ.2).le
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have h32ρ : 0 ≤ 3 - 2 * ρ := by linarith [hρ.2]
  exact div_nonneg (by positivity) (sq_nonneg _)

/-- `orMainFactorSmall r α ρ` is monotone nondecreasing on `[0, 1]`, attaining its minimum
`(1 - ρ) / (r + α)` at `θ = 0`. -/
theorem monotoneOn_orMainFactorSmall {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    MonotoneOn (orMainFactorSmall r α ρ) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro θ hθ
    exact (hasDerivAt_orMainFactorSmall hr hα₀ hρ hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    exact (hasDerivAt_orMainFactorSmall hr hα₀ hρ
      ⟨hθ.1.le, hθ.2.le⟩).differentiableAt.differentiableWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    exact deriv_orMainFactorSmall_nonneg hr hα₀ hρ ⟨hθ.1, hθ.2.le⟩

/-- Symmetry of `orMainFactor` under replacing `θ` by `1 / θ` and `α` by `-α` for `θ > 0`. -/
theorem orMainFactor_inv (r : ℕ) (α φ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    orMainFactor r α φ (1 / θ) = orMainFactor r (-α) φ θ := by
  simp only [orMainFactor_apply, one_div, Real.sqrt_inv, inv_inv]
  have hs : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  congr 1 <;> field_simp [hs] <;> ring

/-- Lower bound `(1 - maxProb p₁ p₂) / (r + α)` on the odds-ratio efficiency factor in `(p₁, p₂)`
coordinates for `r ≥ 2`, `α ∈ [0, 1]`, and `p₁, p₂ ∈ (0, 1)`. -/
theorem orMainFactor_ge_probs {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (1 - maxProb p₁ p₂) / ((r : ℝ) + α) ≤
      (p₁ * (1 - p₁) + p₂ * (1 - p₂)) /
        (((r : ℝ) + α) * p₂ * (1 - p₁) + ((r : ℝ) - α) * p₁ * (1 - p₂)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hradd : 0 < (r : ℝ) + α := by linarith
  have hrsub : 0 < (r : ℝ) - α := by linarith
  have hp₁₀ : 0 < p₁ := hp₁.1
  have hp₂₀ : 0 < p₂ := hp₂.1
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁.2
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂.2
  have hden : 0 < ((r : ℝ) + α) * p₂ * (1 - p₁) + ((r : ℝ) - α) * p₁ * (1 - p₂) := by
    positivity
  rw [maxProb_apply, div_le_div_iff₀ hradd hden]
  rcases le_total p₁ p₂ with hle | hle
  · rw [max_eq_right hle]
    have hsub12 : 0 ≤ (1 - p₁) - (1 - p₂) := by linarith
    have hdiff :
        (p₁ * (1 - p₁) + p₂ * (1 - p₂)) * ((r : ℝ) + α) -
            (1 - p₂) * (((r : ℝ) + α) * p₂ * (1 - p₁) + ((r : ℝ) - α) * p₁ * (1 - p₂)) =
          2 * α * p₁ * ((1 - p₁) + p₂ * (1 - p₂)) +
            ((r : ℝ) - α) * p₁ * (((1 - p₁) - (1 - p₂)) + 2 * p₂ * (1 - p₂)) := by ring
    linarith [show 0 ≤ 2 * α * p₁ * ((1 - p₁) + p₂ * (1 - p₂)) +
        ((r : ℝ) - α) * p₁ * (((1 - p₁) - (1 - p₂)) + 2 * p₂ * (1 - p₂)) by positivity]
  · rw [max_eq_left hle]
    have hsub21 : 0 ≤ (1 - p₂) - (1 - p₁) := by linarith
    have hdiff :
        (p₁ * (1 - p₁) + p₂ * (1 - p₂)) * ((r : ℝ) + α) -
            (1 - p₁) * (((r : ℝ) + α) * p₂ * (1 - p₁) + ((r : ℝ) - α) * p₁ * (1 - p₂)) =
          ((r : ℝ) + α) * p₂ * (((1 - p₂) - (1 - p₁)) + p₁ * (1 - p₁)) +
            p₁ * (1 - p₁) * (2 * α + ((r : ℝ) - α) * p₂) := by ring
    linarith [show 0 ≤ ((r : ℝ) + α) * p₂ * (((1 - p₂) - (1 - p₁)) + p₁ * (1 - p₁)) +
        p₁ * (1 - p₁) * (2 * α + ((r : ℝ) - α) * p₂) by positivity]

/-- Sharp `θ`-independent lower bound `(1 - maxProb p₁ p₂) / (r + α)` on
`orMainFactor r α (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂)` for `r ≥ 2`, `α ∈ [0, 1]`, and
`p₁, p₂ ∈ (0, 1)`. -/
theorem orMainFactor_ge {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (1 - maxProb p₁ p₂) / ((r : ℝ) + α) ≤
      orMainFactor r α (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) := by
  have hrep := orEffBoundFactor_reparam hp₁ hp₂ r α ((r : ℝ) - 1)
  have h1 : (r : ℝ) - ((r : ℝ) - 1) = 1 := by ring
  rw [h1, mul_one, mul_one] at hrep
  rw [orMainFactor_apply, ← hrep]
  exact orMainFactor_ge_probs hr hα₀ hα₁ hp₁ hp₂

/-- Combined `θ`-independent lower bound on `((r : ℝ) - k.mseConst) * orMainFactor` for `r ≥ 2`
and `p₁, p₂ ∈ (0, 1)`. -/
theorem orIndepEffBound_le_mul_orMainFactor (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    orIndepEffBound k r (maxProb p₁ p₂) ≤
      ((r : ℝ) - k.mseConst) *
        orMainFactor r (k.adjSuccesses : ℝ) (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) := by
  obtain ⟨hα₀, hα₁, hrm, _, _, _⟩ := estimatorKind_param_bounds k hr
  have hm := orMainFactor_ge hr hα₀ hα₁ hp₁ hp₂
  have hrew :
      orIndepEffBound k r (maxProb p₁ p₂) =
        ((r : ℝ) - k.mseConst) * ((1 - maxProb p₁ p₂) / ((r : ℝ) + (k.adjSuccesses : ℝ))) := by
    rw [orIndepEffBound_apply, mul_div_assoc', mul_div_right_comm]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hm hrm.le

/-- For `r ≥ 2` and `ρ ∈ (0, 1)`, `orIndepEffBound k r ρ` is strictly positive. -/
theorem orIndepEffBound_pos (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 1) : 0 < orIndepEffBound k r ρ := by
  obtain ⟨_, _, hrm, _, hradd, _⟩ := estimatorKind_param_bounds k hr
  rw [orIndepEffBound_apply]
  exact mul_pos (div_pos hrm hradd) (sub_pos.mpr hρ.2)

/-- For `r ≥ 2`, `orIndepEffBound k r` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_orIndepEffBound (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) :
    StrictAntiOn (orIndepEffBound k r) (Ioo 0 1) := by
  intro ρ₁ _ ρ₂ _ hlt
  obtain ⟨_, _, hrm, _, hradd, _⟩ := estimatorKind_param_bounds k hr
  rw [orIndepEffBound_apply, orIndepEffBound_apply]
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos hrm hradd)

/-- As `ρ → 0⁺`, `orIndepEffBound k r ρ` converges to
`(r - k.mseConst) / (r + k.adjSuccesses)`. -/
theorem tendsto_orIndepEffBound_nhdsWithin_zero (k : EstimatorKind) (r : ℕ) :
    Tendsto (orIndepEffBound k r) (𝓝[>] 0)
      (𝓝 (((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ)))) := by
  have hval : orIndepEffBound k r 0 =
      ((r : ℝ) - k.mseConst) / ((r : ℝ) + (k.adjSuccesses : ℝ)) := by
    rw [orIndepEffBound_apply, sub_zero, mul_one]
  have hcont : ContinuousAt (orIndepEffBound k r) 0 := by
    rw [orIndepEffBound_def]
    exact continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  rw [← hval]
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-! ### Intermediate-step formalization notes: `[1, ∞)` infimum and Descartes' rule remark -/

private theorem orMainFactorSmall_neg_den_pos {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₁ : α ≤ 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    0 < ((1 - 2 * ρ) * (r : ℝ) - (-α)) * u + (r : ℝ) + (-α) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlin :
      ((1 - 2 * ρ) * (r : ℝ) - (-α)) * u + (r : ℝ) + (-α) =
        ((r : ℝ) - α) * (1 - u) + 2 * (r : ℝ) * (1 - ρ) * u := by ring
  rw [hlin]
  rcases eq_or_lt_of_le hu₁ with rfl | hlt
  · simp only [sub_self, mul_zero, zero_add, mul_one]
    exact mul_pos (by linarith) (sub_pos.mpr hρ.2)
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sub_pos.mpr hlt))
      (mul_nonneg (mul_nonneg (by linarith) (sub_pos.mpr hρ.2).le) hu₀)

private theorem orMainFactor_large_eq (r : ℕ) (α ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    orMainFactor r α (ρ / Real.sqrt θ) θ = orMainFactorSmall r (-α) ρ (1 / θ) := by
  have h1θ : 0 < 1 / θ := one_div_pos.mpr hθ
  have hinv := orMainFactor_inv r α (ρ / Real.sqrt θ) h1θ
  rw [one_div_one_div] at hinv
  rw [hinv, show ρ / Real.sqrt θ = ρ * Real.sqrt (1 / θ) by
    rw [one_div, Real.sqrt_inv, div_eq_mul_inv]]
  exact orMainFactor_eq_orMainFactorSmall r (-α) ρ h1θ

/-- Evaluation of `orMainFactor` at `θ = 1`: `orMainFactor r α ρ 1 = 1 / r`. -/
theorem orMainFactor_one_eq_inv {r : ℕ} (hr : 2 ≤ r) (α : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    orMainFactor r α ρ 1 = 1 / (r : ℝ) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ.2).ne'
  rw [orMainFactor_apply, Real.sqrt_one]
  have hnum : 1 / 1 + 1 - ρ * (1 / 1 + 1) = 2 * (1 - ρ) := by ring
  have hden : ((r : ℝ) + α) * (1 / 1 - ρ) + ((r : ℝ) - α) * (1 - ρ) =
      2 * (r : ℝ) * (1 - ρ) := by ring
  rw [hnum, hden]
  field_simp [h1ρ, (by linarith : (r : ℝ) ≠ 0)]

/-- Counterexample to `\label{eq: inf efficm, RR large, OR LOR}` (`Mendo4.tex:930-934`):
at `θ = 1 ∈ [1, ∞)`, `orMainFactor r α (ρ / √1) 1 = 1 / r < (1 - ρ) / (r - α)` whenever
`r * ρ < α`. -/
theorem orMainFactor_one_lt_inv_sub {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₁ : α ≤ 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) (hsmall : (r : ℝ) * ρ < α) :
    orMainFactor r α (ρ / Real.sqrt 1) 1 < (1 - ρ) / ((r : ℝ) - α) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [Real.sqrt_one, div_one, orMainFactor_one_eq_inv hr α hρ,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Genuine `(p₁, p₂) ∈ (0, 1)²` counterexample to `\label{eq: inf efficm, RR large, OR LOR}`
(`Mendo4.tex:930-934`) for `k = .oddsRat` (`r = 2`, `p₁ = 1 / 5`, `p₂ = 1 / 10`, where
`θ = 2 > 1`). -/
theorem exists_orMainFactor_large_lt_inv_sub :
    ∃ (r : ℕ) (p₁ p₂ : ℝ), 2 ≤ r ∧ p₁ ∈ Ioo 0 1 ∧ p₂ ∈ Ioo 0 1 ∧
      1 < relativeRisk p₁ p₂ ∧
      orMainFactor r (EstimatorKind.oddsRat.adjSuccesses : ℝ)
          (geomMeanProb p₁ p₂) (relativeRisk p₁ p₂) <
        (1 - maxProb p₁ p₂) / ((r : ℝ) - (EstimatorKind.oddsRat.adjSuccesses : ℝ)) := by
  refine ⟨2, 1 / 5, 1 / 10, le_rfl, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by rw [relativeRisk_apply]; norm_num, ?_⟩
  have hp₁ : (1 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hp₂ : (1 / 10 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hθ : relativeRisk (1 / 5) (1 / 10) = 2 := by rw [relativeRisk_apply]; norm_num
  have hmax : maxProb (1 / 5) (1 / 10) = 1 / 5 := by rw [maxProb_apply]; norm_num
  have hφ : geomMeanProb (1 / 5) (1 / 10) = (1 / 5 : ℝ) / Real.sqrt 2 := by
    have hgm := geomMeanProb_eq_maxProb_mul_min hp₁ hp₂
    rw [hθ, hmax] at hgm
    have hmin : min (Real.sqrt 2) (1 / Real.sqrt 2) = 1 / Real.sqrt 2 :=
      min_eq_right ((div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
        (by rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num))
    rw [hgm, hmin, mul_one_div]
  rw [EstimatorKind.adjSuccesses_oddsRat, Nat.cast_one, hθ, hmax, hφ,
    orMainFactor_large_eq 2 1 (1 / 5) (by norm_num), orMainFactorSmall_apply]
  norm_num

/-- Sharp lower bound on `θ ↦ orMainFactor r α (ρ / √θ) θ` for `θ ∈ [1, ∞)`, repairing
`\label{eq: inf efficm, RR large, OR LOR}` (`Mendo4.tex:930-934`). -/
theorem orMainFactor_large_ge {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₁ : α ≤ 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {θ : ℝ} (hθ : 1 ≤ θ) :
    min (1 / (r : ℝ)) ((1 - ρ) / ((r : ℝ) - α)) ≤ orMainFactor r α (ρ / Real.sqrt θ) θ := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : 0 < (r : ℝ) := by linarith
  have hrsub : 0 < (r : ℝ) - α := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  set u := 1 / θ
  have hu0 : 0 < u := one_div_pos.mpr hθ0
  have hu1 : u ≤ 1 := div_le_one_of_le₀ hθ hθ0.le
  rw [orMainFactor_large_eq r α ρ hθ0, orMainFactorSmall_apply]
  have hden := orMainFactorSmall_neg_den_pos hr hα₁ hρ hu0.le hu1
  rcases le_or_gt ((r : ℝ) * ρ) α with h_le | h_gt
  · refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ hrpos hden, ← sub_nonneg]
    have hid :
        (1 - ρ + u - ρ * u ^ 2) * (r : ℝ) -
            1 * (((1 - 2 * ρ) * (r : ℝ) - (-α)) * u + (r : ℝ) + (-α)) =
          (1 - u) * (α - (r : ℝ) * ρ * (1 - u)) := by ring
    rw [hid]
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have h1u_le : 1 - u ≤ 1 := sub_le_self 1 hu0.le
    have hmul : (r : ℝ) * ρ * (1 - u) ≤ (r : ℝ) * ρ * 1 :=
      mul_le_mul_of_nonneg_left h1u_le (mul_nonneg hrpos.le hρ.1.le)
    exact mul_nonneg h1u (by linarith)
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ hrsub hden, ← sub_nonneg]
    have hid :
        (1 - ρ + u - ρ * u ^ 2) * ((r : ℝ) - α) -
            (1 - ρ) * (((1 - 2 * ρ) * (r : ℝ) - (-α)) * u + (r : ℝ) + (-α)) =
          u * (2 * (1 - ρ) * ((r : ℝ) * ρ - α) + ρ * ((r : ℝ) - α) * (1 - u)) := by ring
    rw [hid]
    have h1ρ : 0 ≤ 1 - ρ := (sub_pos.mpr hρ.2).le
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hdiff : 0 ≤ (r : ℝ) * ρ - α := sub_nonneg.mpr h_gt.le
    have hρ0 : 0 ≤ ρ := hρ.1.le
    positivity

/-- Asymptotic limit of `θ ↦ orMainFactor r α (ρ / √θ) θ` as `θ → +∞`. -/
theorem tendsto_orMainFactor_atTop {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₁ : α ≤ 1) (ρ : ℝ) :
    Tendsto (fun θ ↦ orMainFactor r α (ρ / Real.sqrt θ) θ) atTop
      (𝓝 ((1 - ρ) / ((r : ℝ) - α))) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrsub : (r : ℝ) - α ≠ 0 := by linarith
  have hval : orMainFactorSmall r (-α) ρ 0 = (1 - ρ) / ((r : ℝ) - α) := by
    rw [orMainFactorSmall_apply]
    have hz : ((1 - 2 * ρ) * (r : ℝ) - (-α)) * 0 + (r : ℝ) + (-α) = (r : ℝ) - α := by ring
    rw [hz]; ring
  have hcont : ContinuousAt (orMainFactorSmall r (-α) ρ) 0 := by
    rw [orMainFactorSmall_def]
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((continuousAt_const.add continuousAt_id).sub
        (continuousAt_const.mul (continuousAt_id.pow 2)))
    · exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).add
        continuousAt_const
    · simp only [mul_zero, zero_add]
      linarith
  have hcomp : Tendsto (fun θ : ℝ ↦ orMainFactorSmall r (-α) ρ (1 / θ)) atTop
      (𝓝 ((1 - ρ) / ((r : ℝ) - α))) := by
    rw [← hval]
    exact hcont.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id)
  refine hcomp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun θ hθ ↦ ?_)
  exact (orMainFactor_large_eq r α ρ hθ).symm

/-- Sharp greatest lower bound on `[1, ∞)` repairing `\label{eq: inf efficm, RR large, OR LOR}`
(`Mendo4.tex:930-934`): `IsGLB` of `θ ↦ orMainFactor r α (ρ / √θ) θ` on `Ici 1` equals
`min (1 / r) ((1 - ρ) / (r - α))`. -/
theorem isGLB_orMainFactor_Ici_one {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₁ : α ≤ 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    IsGLB ((fun θ ↦ orMainFactor r α (ρ / Real.sqrt θ) θ) '' Ici 1)
      (min (1 / (r : ℝ)) ((1 - ρ) / ((r : ℝ) - α))) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact orMainFactor_large_ge hr hα₁ hρ hθ
  · intro b hb
    have hb₁ : b ≤ 1 / (r : ℝ) := by
      have hmem : orMainFactor r α (ρ / Real.sqrt 1) 1 ∈
          (fun θ ↦ orMainFactor r α (ρ / Real.sqrt θ) θ) '' Ici 1 := ⟨1, le_rfl, rfl⟩
      have hb' := hb hmem
      rwa [Real.sqrt_one, div_one, orMainFactor_one_eq_inv hr α hρ] at hb'
    have hb₂ : b ≤ (1 - ρ) / ((r : ℝ) - α) := by
      have hev : ∀ᶠ θ : ℝ in atTop, b ≤ orMainFactor r α (ρ / Real.sqrt θ) θ :=
        (eventually_ge_atTop (1 : ℝ)).mono fun θ hθ ↦ hb ⟨θ, hθ, rfl⟩
      exact ge_of_tendsto (tendsto_orMainFactor_atTop hr hα₁ ρ) hev
    exact le_min hb₁ hb₂

/-- Confirmation that `(1 - ρ) / (r + α)` remains bounded above by the repaired `[1, ∞)`
infimum `min (1 / r) ((1 - ρ) / (r - α))`, so Theorem 4 still holds unconditionally. -/
theorem orMainFactor_inv_div_add_le_min {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    (1 - ρ) / ((r : ℝ) + α) ≤ min (1 / (r : ℝ)) ((1 - ρ) / ((r : ℝ) - α)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  refine le_min ?_ ?_
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hρ.1, hρ.2]
  · exact div_le_div_of_nonneg_left (sub_pos.mpr hρ.2).le (by linarith) (by linarith)

/-- Counterexample to the Descartes' rule remark at `Mendo4.tex:903`: for `r = 2`, `α = 1`,
and `ρ = 9 / 10` (`> (r - α) / (2 * r) = 1 / 4`), the quadratic derivative numerator is strictly
positive on all of `ℝ` and thus has zero real roots rather than two positive roots. -/
theorem orMainFactorSmall_deriv_num_pos_witness :
    let r : ℕ := 2
    let α : ℝ := 1
    let ρ : ℝ := 9 / 10
    ρ ∈ Ioo 0 1 ∧ ((r : ℝ) - α) / (2 * (r : ℝ)) < ρ ∧
      ∀ θ : ℝ, 0 < -ρ * ((1 - 2 * ρ) * (r : ℝ) - α) * θ ^ 2 -
        2 * ρ * ((r : ℝ) + α) * θ + ρ * (3 - 2 * ρ) * (r : ℝ) + (2 - ρ) * α := by
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, fun θ ↦ ?_⟩
  have hid :
      -(9 / 10 : ℝ) * ((1 - 2 * (9 / 10)) * ((2 : ℕ) : ℝ) - 1) * θ ^ 2 -
          2 * (9 / 10) * (((2 : ℕ) : ℝ) + 1) * θ +
          (9 / 10) * (3 - 2 * (9 / 10)) * ((2 : ℕ) : ℝ) + (2 - 9 / 10) * 1 =
        (117 / 50) * (θ - 15 / 13) ^ 2 + 47 / 325 := by norm_num; ring
  rw [hid]
  have hsq : 0 ≤ (θ - 15 / 13) ^ 2 := sq_nonneg _
  linarith

end Papers.arxiv_2604_04278

end
