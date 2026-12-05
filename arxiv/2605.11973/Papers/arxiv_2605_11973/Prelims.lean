module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Derbazi, "Stochastic Ordering under
   Weaker Likelihood-Ratio Shape Conditions", arXiv:2605.11973,
   https://arxiv.org/abs/2605.11973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Monotone.UnimodalOn
public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Statistics.Survival.Orderings
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Convex.Deriv

/-!
# Preliminaries: Likelihood Ratios, Unimodality, Log-Concavity, and Stochastic Orders

Formalizes Section 1, Equations `\eqref{def.ell}` and `(140)`--`(144)`, and
Figure 1 of Z. Derbazi, *Stochastic Ordering under Weaker
Likelihood-Ratio Shape Conditions* (`arXiv:2605.11973`):

* **Likelihood ratio (`\eqref{def.ell}`)**: `densityRatio fP fQ x := (fP x : ℝ≥0∞) / (fQ x : ℝ≥0∞)`,
  incorporating `a / 0 = ⊤` for `0 < a` and `0 / 0 = 0`, Radon--Nikodym bridge `rnDerivRatio`, and
  sign-equivalence `1 ≤ densityRatio fP fQ x ↔ fQ x ≤ fP x` on `supportUnion fP fQ`.
* **Forward differences**: `fwdDiff` and `fwdDiff2` on `ℤ`.
* **Unimodality and log-concavity**: `IsUnimodalOn` on intervals of `ℝ`
  and `ℤ`, `IsLogConcaveRealOn`, and `IsLogConcaveIntOn` with its second-difference and
  antitone-first-difference characterizations.
* **Stochastic orders**: upper-tail survival `upperTail`, usual stochastic
  order `StochLe` (with expectation and `ProbabilityTheory.IsStochasticallyDominated` /
  `ProbabilityTheory.StochOrderLe` bridges), hazard-rate order `HazardRateOrderLe` (with
  cross-multiplication characterization, `ProbabilityTheory.HazardRateLe` bridge, and
  `P ≤_hr Q → P ≤_st Q`), likelihood-ratio order `LikelihoodRatioOrderLe`, and relative
  log-concavity `RelativeLogConcaveRealLe` / `RelativeLogConcaveIntLe` (with derivative and
  difference tests).
* **Pairwise shape hierarchy**: implications among log-concavity,
  unimodality, two-root log-likelihood-ratio condition, at-most-two-sign-change condition, and
  superlevel-set interval condition, together with a witness that unimodality does not imply the
  two-root condition.

## Main declarations

* `Papers.arxiv_2605_11973.densityRatio`, `Papers.arxiv_2605_11973.rnDerivRatio`,
  `Papers.arxiv_2605_11973.supportUnion`, `Papers.arxiv_2605_11973.one_le_densityRatio_iff`
* `Papers.arxiv_2605_11973.fwdDiff`, `Papers.arxiv_2605_11973.fwdDiff2`
* `Papers.arxiv_2605_11973.IsLogConcaveRealOn`, `Papers.arxiv_2605_11973.IsLogConcaveIntOn`,
  `Papers.arxiv_2605_11973.isLogConcaveIntOn_iff_fwdDiff2_log`
* `Papers.arxiv_2605_11973.upperTail`, `Papers.arxiv_2605_11973.StochLe`,
  `Papers.arxiv_2605_11973.HazardRateOrderLe`, `Papers.arxiv_2605_11973.LikelihoodRatioOrderLe`,
  `Papers.arxiv_2605_11973.RelativeLogConcaveRealLe`,
  `Papers.arxiv_2605_11973.RelativeLogConcaveIntLe`
* `Papers.arxiv_2605_11973.stochLe_iff_forall_integral_le_real`,
  `Papers.arxiv_2605_11973.stochLe_iff_isStochasticallyDominated`,
  `Papers.arxiv_2605_11973.HazardRateOrderLe.stochLe_real`,
  `Papers.arxiv_2605_11973.HazardRateOrderLe.stochLe_int`
* `Papers.arxiv_2605_11973.shapeChain_twoRoots_imp_twoSignChanges`,
  `Papers.arxiv_2605_11973.shapeChain_unimodal_imp_superlevel_interval`,
  `Papers.arxiv_2605_11973.shapeChain_unimodal_not_imp_twoRoots`

## Source correspondence

* `\eqref{def.ell}` in `stoch_order_lr_shape.tex`: `densityRatio`, `rnDerivRatio`,
  `densityRatio_of_pos`, `densityRatio_pos_zero`, `densityRatio_zero_zero`,
  `one_le_densityRatio_iff`, `densityRatio_lt_one_iff`, `rnDerivRatio_ae_eq_densityRatio`,
  `rnDerivRatio_ae_eq_densityRatio_add`.
* `\label{def:unimodal}` in `stoch_order_lr_shape.tex`: `IsUnimodalOn` (re-exported from
  `PaperLib.Order.Monotone.UnimodalOn`).
* Definition 1.2 (Log-concavity) in `stoch_order_lr_shape.tex`: `IsLogConcaveRealOn`,
  `IsLogConcaveIntOn`, `isLogConcaveIntOn_iff_fwdDiff2_log`,
  `isLogConcaveIntOn_iff_antitoneOn_fwdDiff_log`.
* `\label{def:orders}` in `stoch_order_lr_shape.tex`: `upperTail`, `StochLe`,
  `stochLe_iff_forall_integral_le_real`, `stochLe_iff_isStochasticallyDominated`,
  `stochLe_iff_stochOrderLe`, `HazardRateOrderLe`, `HazardRateOrderLe.mul_le`,
  `hazardRateOrderLe_imp_hazardRateLe`, `HazardRateOrderLe.stochLe_real`,
  `HazardRateOrderLe.stochLe_int`, `LikelihoodRatioOrderLe`, `RelativeLogConcaveRealLe`,
  `RelativeLogConcaveIntLe`.
* Equations `(140)`--`(144)` in `stoch_order_lr_shape.tex`:
  `likelihoodRatioOrderLe_iff_antitoneOn_log_real`,
  `likelihoodRatioOrderLe_of_deriv_log_nonpos`,
  `likelihoodRatioOrderLe_iff_fwdDiff_log_nonpos`,
  `relativeLogConcaveRealLe_of_deriv2_log_nonpos`,
  `relativeLogConcaveIntLe_iff_fwdDiff2_log_nonpos`.
* `\label{fig:shape-chain}` in `stoch_order_lr_shape.tex`: `HasTwoRootsNegTail`,
  `HasTwoSignChangesNonposTail`, `shapeChain_lc_imp_twoSignChanges`,
  `shapeChain_twoRoots_imp_twoSignChanges`, `shapeChain_unimodal_imp_superlevel_interval`,
  `shapeChain_unimodal_not_imp_twoRoots`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.Order Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11973

/-! ### Likelihood ratio `\eqref{def.ell}` and support union -/

section LikelihoodRatio

variable {E : Type*}

/-- The support union `S = {x : E | 0 < fP x ∨ 0 < fQ x}` of two nonnegative densities `fP, fQ`. -/
def supportUnion (fP fQ : E → ℝ≥0) : Set E :=
  {x : E | 0 < fP x ∨ 0 < fQ x}

/-- Definitional characterization of `supportUnion`. -/
@[simp, grind =]
theorem mem_supportUnion_iff {fP fQ : E → ℝ≥0} {x : E} :
    x ∈ supportUnion fP fQ ↔ 0 < fP x ∨ 0 < fQ x :=
  Iff.rfl

/-- Pointwise likelihood ratio `ℓ(x) := (fP x : ℝ≥0∞) / (fQ x : ℝ≥0∞)` in `[0, ∞]`,
implementing `a / 0 = ∞` for `a > 0` and `0 / 0 = 0`. -/
noncomputable def densityRatio (fP fQ : E → ℝ≥0) (x : E) : ℝ≥0∞ :=
  (fP x : ℝ≥0∞) / (fQ x : ℝ≥0∞)

/-- Definitional unfolding of `densityRatio`. -/
theorem densityRatio_def (fP fQ : E → ℝ≥0) (x : E) :
    densityRatio fP fQ x = (fP x : ℝ≥0∞) / (fQ x : ℝ≥0∞) := by
  unfold densityRatio
  rfl

/-- Where `fQ x > 0`, `densityRatio fP fQ x` coincides with `ENNReal.ofReal ((fP x : ℝ) / fQ x)`. -/
theorem densityRatio_of_pos {fP fQ : E → ℝ≥0} {x : E} (hq : 0 < fQ x) :
    densityRatio fP fQ x = ENNReal.ofReal ((fP x : ℝ) / (fQ x : ℝ)) := by
  rw [densityRatio_def, ENNReal.ofReal_div_of_pos (NNReal.coe_pos.mpr hq),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- When `0 < fP x` and `fQ x = 0`, `densityRatio fP fQ x = ⊤`. -/
@[simp]
theorem densityRatio_pos_zero {fP fQ : E → ℝ≥0} {x : E} (hp : 0 < fP x) (hq : fQ x = 0) :
    densityRatio fP fQ x = ⊤ := by
  rw [densityRatio_def, hq, ENNReal.coe_zero, ENNReal.div_zero (ENNReal.coe_ne_zero.mpr hp.ne')]

/-- When `fP x = 0` and `fQ x = 0`, `densityRatio fP fQ x = 0`. -/
@[simp]
theorem densityRatio_zero_zero {fP fQ : E → ℝ≥0} {x : E} (hp : fP x = 0) (hq : fQ x = 0) :
    densityRatio fP fQ x = 0 := by
  simp [densityRatio_def, hp, hq]

/-- On `supportUnion fP fQ`, `1 ≤ densityRatio fP fQ x` holds if and only if `fQ x ≤ fP x`. -/
theorem one_le_densityRatio_iff {fP fQ : E → ℝ≥0} {x : E} (hx : x ∈ supportUnion fP fQ) :
    1 ≤ densityRatio fP fQ x ↔ fQ x ≤ fP x := by
  rcases eq_or_ne (fQ x) 0 with hq | hq
  · rcases hx with hp | hqpos
    · rw [densityRatio_pos_zero hp hq, hq]
      simp
    · exact absurd hq hqpos.ne'
  · have hq0 : (fQ x : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hq
    rw [densityRatio_def, ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl ENNReal.coe_ne_top),
      one_mul, ENNReal.coe_le_coe]

/-- On `supportUnion fP fQ`, `densityRatio fP fQ x < 1` holds if and only if `fP x < fQ x`. -/
theorem densityRatio_lt_one_iff {fP fQ : E → ℝ≥0} {x : E} (hx : x ∈ supportUnion fP fQ) :
    densityRatio fP fQ x < 1 ↔ fP x < fQ x := by
  rw [← not_le, one_le_densityRatio_iff hx, not_le]

/-- On `supportUnion fP fQ`, `densityRatio fP fQ x = 1` holds if and only if `fP x = fQ x`. -/
theorem densityRatio_eq_one_iff {fP fQ : E → ℝ≥0} {x : E} (hx : x ∈ supportUnion fP fQ) :
    densityRatio fP fQ x = 1 ↔ fP x = fQ x := by
  rcases eq_or_ne (fQ x) 0 with hq | hq
  · rcases hx with hp | hqpos
    · rw [densityRatio_pos_zero hp hq, hq]
      simp [hp.ne']
    · exact absurd hq hqpos.ne'
  · rw [densityRatio_def,
      ENNReal.div_eq_one_iff (ENNReal.coe_ne_zero.mpr hq) ENNReal.coe_ne_top,
      ENNReal.coe_inj]

/-- Measure-theoretic Radon--Nikodym likelihood ratio `(dP / d(P + Q)) / (dQ / d(P + Q))`. -/
noncomputable def rnDerivRatio [MeasurableSpace E] (P Q : Measure E) (x : E) : ℝ≥0∞ :=
  P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x

/-- When `P` and `Q` have measurable densities `fP` and `fQ` with respect to a `σ`-finite measure
`μ`, `rnDerivRatio P Q` agrees `μ`-almost everywhere on `supportUnion fP fQ` with
`densityRatio fP fQ`. -/
theorem rnDerivRatio_ae_eq_densityRatio [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {fP fQ : E → ℝ≥0} (hfP : Measurable fP) (hfQ : Measurable fQ) :
    ∀ᵐ x ∂μ, x ∈ supportUnion fP fQ →
      rnDerivRatio (μ.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)) x = densityRatio fP fQ x := by
  set P := μ.withDensity fun x ↦ (fP x : ℝ≥0∞)
  set Q := μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)
  have hsum : P + Q = μ.withDensity fun x ↦ ((fP x : ℝ≥0∞) + (fQ x : ℝ≥0∞)) := by
    rw [← withDensity_add_left hfP.coe_nnreal_ennreal]
    rfl
  have hP_rn : P.rnDeriv μ =ᵐ[μ] fun x ↦ (fP x : ℝ≥0∞) :=
    Measure.rnDeriv_withDensity μ hfP.coe_nnreal_ennreal
  have hQ_rn : Q.rnDeriv μ =ᵐ[μ] fun x ↦ (fQ x : ℝ≥0∞) :=
    Measure.rnDeriv_withDensity μ hfQ.coe_nnreal_ennreal
  have hPQ_rn : (P + Q).rnDeriv μ =ᵐ[μ] fun x ↦ (fP x : ℝ≥0∞) + (fQ x : ℝ≥0∞) := by
    rw [hsum]
    exact Measure.rnDeriv_withDensity μ (hfP.coe_nnreal_ennreal.add hfQ.coe_nnreal_ennreal)
  have hP_ac : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ_ac : Q ≪ P + Q := by
    rw [add_comm]
    exact Measure.AbsolutelyContinuous.rfl.add_right P
  have hP_chain : P.rnDeriv (P + Q) * (P + Q).rnDeriv μ =ᵐ[μ] P.rnDeriv μ :=
    Measure.rnDeriv_mul_rnDeriv hP_ac
  have hQ_chain : Q.rnDeriv (P + Q) * (P + Q).rnDeriv μ =ᵐ[μ] Q.rnDeriv μ :=
    Measure.rnDeriv_mul_rnDeriv hQ_ac
  filter_upwards [hP_rn, hQ_rn, hPQ_rn, hP_chain, hQ_chain] with x hxP hxQ hxPQ hcxP hcxQ hxS
  simp only [rnDerivRatio, densityRatio_def]
  set s : ℝ≥0∞ := (fP x : ℝ≥0∞) + (fQ x : ℝ≥0∞)
  have hs0 : s ≠ 0 := by
    rcases hxS with hp | hq
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (ENNReal.coe_pos.mpr hp) zero_le)
    · dsimp only [s]
      rw [add_comm]
      exact ne_of_gt (add_pos_of_pos_of_nonneg (ENNReal.coe_pos.mpr hq) zero_le)
  have hs_top : s ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩
  have hP_eq : P.rnDeriv (P + Q) x = (fP x : ℝ≥0∞) / s := by
    have hmul : s * P.rnDeriv (P + Q) x = (fP x : ℝ≥0∞) := by
      have h1 : P.rnDeriv (P + Q) x * (P + Q).rnDeriv μ x = P.rnDeriv μ x := hcxP
      rw [hxPQ, hxP, mul_comm] at h1
      exact h1
    calc P.rnDeriv (P + Q) x = s⁻¹ * (s * P.rnDeriv (P + Q) x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hs0 hs_top, one_mul]
      _ = s⁻¹ * (fP x : ℝ≥0∞) := by rw [hmul]
      _ = (fP x : ℝ≥0∞) / s := ENNReal.div_eq_inv_mul.symm
  have hQ_eq : Q.rnDeriv (P + Q) x = (fQ x : ℝ≥0∞) / s := by
    have hmul : s * Q.rnDeriv (P + Q) x = (fQ x : ℝ≥0∞) := by
      have h1 : Q.rnDeriv (P + Q) x * (P + Q).rnDeriv μ x = Q.rnDeriv μ x := hcxQ
      rw [hxPQ, hxQ, mul_comm] at h1
      exact h1
    calc Q.rnDeriv (P + Q) x = s⁻¹ * (s * Q.rnDeriv (P + Q) x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hs0 hs_top, one_mul]
      _ = s⁻¹ * (fQ x : ℝ≥0∞) := by rw [hmul]
      _ = (fQ x : ℝ≥0∞) / s := ENNReal.div_eq_inv_mul.symm
  rw [hP_eq, hQ_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hs_top))
      (Or.inl (ENNReal.inv_ne_top.mpr hs0)),
    inv_inv]
  calc s * (fQ x : ℝ≥0∞)⁻¹ * (s⁻¹ * (fP x : ℝ≥0∞))
      = (s * s⁻¹) * ((fQ x : ℝ≥0∞)⁻¹ * (fP x : ℝ≥0∞)) := by ring
    _ = (fP x : ℝ≥0∞) / (fQ x : ℝ≥0∞) := by
          rw [ENNReal.mul_inv_cancel hs0 hs_top, one_mul, ← ENNReal.div_eq_inv_mul]

/-- When `P` and `Q` have measurable densities `fP` and `fQ` with respect to `μ`, `rnDerivRatio P Q`
agrees `(P + Q)`-almost everywhere with `densityRatio fP fQ`. -/
theorem rnDerivRatio_ae_eq_densityRatio_add [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {fP fQ : E → ℝ≥0} (hfP : Measurable fP) (hfQ : Measurable fQ) :
    rnDerivRatio (μ.withDensity fun x ↦ (fP x : ℝ≥0∞))
      (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)) =ᵐ[
        (μ.withDensity fun x ↦ (fP x : ℝ≥0∞)) + (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
      densityRatio fP fQ := by
  set P := μ.withDensity fun x ↦ (fP x : ℝ≥0∞)
  set Q := μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)
  have hsum : P + Q = μ.withDensity fun x ↦ ((fP x : ℝ≥0∞) + (fQ x : ℝ≥0∞)) := by
    rw [← withDensity_add_left hfP.coe_nnreal_ennreal]
    rfl
  rw [hsum]
  refine (ae_withDensity_iff (hfP.coe_nnreal_ennreal.add hfQ.coe_nnreal_ennreal)).mpr ?_
  filter_upwards [rnDerivRatio_ae_eq_densityRatio hfP hfQ] with x hx hs
  refine hx ?_
  by_contra hnot
  simp only [mem_supportUnion_iff, not_or, not_lt, nonpos_iff_eq_zero] at hnot
  simp [hnot.1, hnot.2] at hs

end LikelihoodRatio

/-! ### Forward differences on `ℤ` -/

section ForwardDifferences

/-- First forward difference `Δ h(k) := h(k + 1) - h(k)` on `ℤ`. -/
def fwdDiff (h : ℤ → ℝ) (k : ℤ) : ℝ :=
  h (k + 1) - h k

/-- Second forward difference `Δ² h(k) := h(k + 2) - 2 h(k + 1) + h(k)` on `ℤ`. -/
def fwdDiff2 (h : ℤ → ℝ) (k : ℤ) : ℝ :=
  h (k + 2) - 2 * h (k + 1) + h k

/-- Definitional unfolding of `fwdDiff`. -/
theorem fwdDiff_def (h : ℤ → ℝ) (k : ℤ) : fwdDiff h k = h (k + 1) - h k := by
  unfold fwdDiff
  rfl

/-- Definitional unfolding of `fwdDiff2`. -/
theorem fwdDiff2_def (h : ℤ → ℝ) (k : ℤ) :
    fwdDiff2 h k = h (k + 2) - 2 * h (k + 1) + h k := by
  unfold fwdDiff2
  rfl

/-- Second forward difference equals the forward difference of the first forward difference. -/
theorem fwdDiff2_eq_fwdDiff_sub (h : ℤ → ℝ) (k : ℤ) :
    fwdDiff2 h k = fwdDiff h (k + 1) - fwdDiff h k := by
  simp only [fwdDiff2, fwdDiff]
  have h11 : k + 1 + 1 = k + 2 := by ring
  rw [h11]
  ring

end ForwardDifferences

/-! ### Log-concavity on real and integer intervals (Definition 1.2) -/

section LogConcavity

/-- A positive function `a : ℝ → ℝ` is log-concave on `J : Set ℝ` if `Real.log ∘ a` is concave
on `J`. -/
def IsLogConcaveRealOn (a : ℝ → ℝ) (J : Set ℝ) : Prop :=
  (∀ x ∈ J, 0 < a x) ∧ ConcaveOn ℝ J (fun x ↦ Real.log (a x))

/-- A positive sequence `a : ℤ → ℝ` is log-concave on `J : Set ℤ` if `a(k) * a(k + 2) ≤ a(k + 1)^2`
for every admissible `k` with `k, k + 1, k + 2 ∈ J`. -/
def IsLogConcaveIntOn (a : ℤ → ℝ) (J : Set ℤ) : Prop :=
  (∀ k ∈ J, 0 < a k) ∧
    ∀ k : ℤ, k ∈ J → k + 1 ∈ J → k + 2 ∈ J → a k * a (k + 2) ≤ a (k + 1) ^ 2

/-- Discrete log-concavity on `J : Set ℤ` is equivalent to `Δ² log a(k) ≤ 0` for all admissible
`k`. -/
theorem isLogConcaveIntOn_iff_fwdDiff2_log {a : ℤ → ℝ} {J : Set ℤ} :
    IsLogConcaveIntOn a J ↔
      (∀ k ∈ J, 0 < a k) ∧
        ∀ k : ℤ, k ∈ J → k + 1 ∈ J → k + 2 ∈ J → fwdDiff2 (fun n ↦ Real.log (a n)) k ≤ 0 := by
  refine and_congr_right fun hpos ↦ ⟨fun h k hk0 hk1 hk2 ↦ ?_, fun h k hk0 hk1 hk2 ↦ ?_⟩
  · have h0 := hpos k hk0
    have h1 := hpos (k + 1) hk1
    have h2 := hpos (k + 2) hk2
    have hlog := Real.log_le_log (mul_pos h0 h2) (h k hk0 hk1 hk2)
    rw [Real.log_mul h0.ne' h2.ne', Real.log_pow] at hlog
    simp only [fwdDiff2_def, Nat.cast_ofNat] at hlog ⊢
    linarith
  · have h0 := hpos k hk0
    have h1 := hpos (k + 1) hk1
    have h2 := hpos (k + 2) hk2
    have hdiff := h k hk0 hk1 hk2
    simp only [fwdDiff2_def] at hdiff
    have hlog : Real.log (a k * a (k + 2)) ≤ Real.log (a (k + 1) ^ 2) := by
      rw [Real.log_mul h0.ne' h2.ne', Real.log_pow]
      push_cast
      linarith
    exact (Real.log_le_log_iff (mul_pos h0 h2) (sq_pos_of_pos h1)).mp hlog

/-- On an order-connected integer set `J : Set ℤ`, discrete log-concavity is equivalent to
antitonicity of `Δ log a(k)` on admissible indices `{k | k ∈ J ∧ k + 1 ∈ J}`. -/
theorem isLogConcaveIntOn_iff_antitoneOn_fwdDiff_log {a : ℤ → ℝ} {J : Set ℤ} [J.OrdConnected] :
    IsLogConcaveIntOn a J ↔
      (∀ k ∈ J, 0 < a k) ∧
        AntitoneOn (fwdDiff (fun n ↦ Real.log (a n))) {k : ℤ | k ∈ J ∧ k + 1 ∈ J} := by
  rw [isLogConcaveIntOn_iff_fwdDiff2_log]
  refine and_congr_right fun _ ↦ ⟨fun h k₁ hk₁ k₂ hk₂ hle ↦ ?_, fun h k hk0 hk1 hk2 ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Int.exists_add_of_le hle
    induction n with
    | zero => simp
    | succ n ih =>
      have hk_le : k₁ ≤ k₁ + (n : ℤ) := by omega
      have hkn_le : k₁ + (n : ℤ) + 1 ≤ k₁ + ((n + 1 : ℕ) : ℤ) + 1 := by omega
      have hkn0 : k₁ + (n : ℤ) ∈ J := ‹J.OrdConnected›.out hk₁.1 hk₂.2 ⟨hk_le, by omega⟩
      have hkn1 : k₁ + (n : ℤ) + 1 ∈ J := ‹J.OrdConnected›.out hk₁.1 hk₂.2 ⟨by omega, hkn_le⟩
      have hkn2 : k₁ + (n : ℤ) + 2 ∈ J := by
        have heq : k₁ + (n : ℤ) + 2 = k₁ + ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [heq]
        exact hk₂.2
      have hstep : fwdDiff (fun m ↦ Real.log (a m)) (k₁ + ((n + 1 : ℕ) : ℤ)) ≤
          fwdDiff (fun m ↦ Real.log (a m)) (k₁ + (n : ℤ)) := by
        have heq : k₁ + ((n + 1 : ℕ) : ℤ) = k₁ + (n : ℤ) + 1 := by push_cast; ring
        rw [heq]
        have h2 := h (k₁ + (n : ℤ)) hkn0 hkn1 hkn2
        rw [fwdDiff2_eq_fwdDiff_sub] at h2
        linarith
      exact hstep.trans (ih ⟨hkn0, hkn1⟩ hk_le)
  · have h2 : k + 1 + 1 ∈ J := by
      have heq : k + 1 + 1 = k + 2 := by ring
      rw [heq]
      exact hk2
    have hstep := h ⟨hk0, hk1⟩ ⟨hk1, h2⟩ (by omega : k ≤ k + 1)
    rw [fwdDiff2_eq_fwdDiff_sub]
    linarith

/-- Any real log-concave function on a subset `J : Set ℝ` that attains its maximum on `J` is
unimodal on `J`. -/
theorem IsLogConcaveRealOn.isUnimodalOn_of_exists_max {a : ℝ → ℝ} {J : Set ℝ}
    (hlc : IsLogConcaveRealOn a J)
    (hmax : ∃ x₀ ∈ J, ∀ x ∈ J, a x ≤ a x₀) :
    IsUnimodalOn a J := by
  obtain ⟨hpos, hconc⟩ := hlc
  obtain ⟨x₀, hx₀, hle⟩ := hmax
  have hconc_uni : IsUnimodalOn (fun x ↦ Real.log (a x)) J :=
    isUnimodalOn_of_concaveOn_of_exists_max hconc hx₀
      (fun x hx ↦ Real.log_le_log (hpos x hx) (hle x hx))
  rw [isUnimodalOn_iff] at hconc_uni ⊢
  obtain ⟨m, hm, hmono, hanti⟩ := hconc_uni
  refine ⟨m, hm, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (Real.log_le_log_iff (hpos x hx.1) (hpos y hy.1)).mp (hmono hx hy hxy)
  · intro x hx y hy hxy
    exact (Real.log_le_log_iff (hpos y hy.1) (hpos x hx.1)).mp (hanti hx hy hxy)

end LogConcavity

/-! ### Stochastic orders (Definition 1.3) and bridges to `PaperLib` -/

section StochasticOrders

/-- Upper-tail survival function `F̄_P(x) := P([x, ∞))`. -/
noncomputable def upperTail {E : Type*} [MeasurableSpace E] [Preorder E]
    (P : Measure E) (x : E) : ℝ :=
  P.real (Set.Ici x)

/-- Definitional unfolding of `upperTail`. -/
theorem upperTail_def {E : Type*} [MeasurableSpace E] [Preorder E]
    (P : Measure E) (x : E) :
    upperTail P x = P.real (Set.Ici x) := rfl

/-- `upperTail` is nonnegative. -/
theorem upperTail_nonneg {E : Type*} [MeasurableSpace E] [Preorder E]
    (P : Measure E) (x : E) : 0 ≤ upperTail P x :=
  measureReal_nonneg

/-- `upperTail` is antitone in `x`. -/
theorem antitone_upperTail {E : Type*} [MeasurableSpace E] [Preorder E]
    (P : Measure E) [IsFiniteMeasure P] : Antitone (upperTail P) := by
  intro x y hxy
  exact measureReal_mono (Set.Ici_subset_Ici.mpr hxy)

/-- Usual stochastic order `P ≤_st Q`: `F̄_P(x) ≤ F̄_Q(x)` for all `x ∈ E`. -/
def StochLe {E : Type*} [MeasurableSpace E] [Preorder E] (P Q : Measure E) : Prop :=
  ∀ x : E, upperTail P x ≤ upperTail Q x

/-- Definitional unfolding of `StochLe`. -/
theorem stochLe_def {E : Type*} [MeasurableSpace E] [Preorder E] (P Q : Measure E) :
    StochLe P Q = ∀ x : E, upperTail P x ≤ upperTail Q x := by
  unfold StochLe
  rfl

/-- Characterization of `StochLe`. -/
theorem stochLe_iff {E : Type*} [MeasurableSpace E] [Preorder E] {P Q : Measure E} :
    StochLe P Q ↔ ∀ x : E, upperTail P x ≤ upperTail Q x :=
  Iff.rfl

/-- Reflexivity of `StochLe`. -/
theorem stochLe_refl {E : Type*} [MeasurableSpace E] [Preorder E] (P : Measure E) :
    StochLe P P :=
  fun _ ↦ le_rfl

/-- Transitivity of `StochLe`. -/
theorem stochLe_trans {E : Type*} [MeasurableSpace E] [Preorder E] {P Q R : Measure E}
    (h1 : StochLe P Q) (h2 : StochLe Q R) : StochLe P R :=
  fun x ↦ (h1 x).trans (h2 x)

/-- On `ℝ`, `StochLe P Q` coincides with `ProbabilityTheory.IsStochasticallyDominated P Q`. -/
theorem stochLe_iff_isStochasticallyDominated (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    StochLe P Q ↔ ProbabilityTheory.IsStochasticallyDominated P Q := by
  rw [ProbabilityTheory.isStochasticallyDominated_iff_Ici_le]
  refine forall_congr' fun x ↦ ?_
  simp only [upperTail, measureReal_def]
  exact ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top Q _)

private theorem upperTail_eq_survivalFun_of_nullSingleton (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (x : ℝ) :
    upperTail μ x = ProbabilityTheory.survivalFun μ x := by
  have hIoi : μ.real (Set.Ioi x) = 1 - (ProbabilityTheory.cdf μ x : ℝ) := by
    rw [ProbabilityTheory.cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
      probReal_univ]
  simp only [upperTail, ProbabilityTheory.survivalFun_def, ← hIoi, measureReal_def]
  congr 1
  rw [← Set.Ioi_union_left,
    measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl))
      (measurableSet_singleton x),
    measure_singleton, add_zero]

/-- On `ℝ` for atomless (`NullSingletonClass`) probability measures, `StochLe P Q` coincides with
`ProbabilityTheory.StochOrderLe P Q`. -/
theorem stochLe_iff_stochOrderLe (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] :
    StochLe P Q ↔ ProbabilityTheory.StochOrderLe P Q := by
  rw [ProbabilityTheory.stochOrderLe_iff]
  refine forall_congr' fun x ↦ ?_
  rw [upperTail_eq_survivalFun_of_nullSingleton P x, upperTail_eq_survivalFun_of_nullSingleton Q x]

/-- Expectation characterization of `StochLe` on `ℝ` via monotone test functions. -/
theorem stochLe_iff_forall_integral_le_real (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    StochLe P Q ↔
      ∀ φ : ℝ → ℝ, Monotone φ → Integrable φ P → Integrable φ Q → ∫ x, φ x ∂P ≤ ∫ x, φ x ∂Q := by
  rw [stochLe_iff_isStochasticallyDominated,
    ProbabilityTheory.isStochasticallyDominated_iff_forall_integral_le_of_isFiniteMeasure]
  simp only [measure_univ, true_and]
  refine ⟨fun h φ hmono hP hQ ↦ h hmono hmono.measurable hP hQ,
    fun h φ hmono _ hP hQ ↦ h φ hmono hP hQ⟩

/-- Hazard-rate order `P ≤_hr Q`: `F̄_Q(x) = 0 → F̄_P(x) = 0` and the survival ratio
`x ↦ F̄_P(x) / F̄_Q(x)` is antitone on `{x | 0 < F̄_Q(x)}`. -/
def HazardRateOrderLe {E : Type*} [MeasurableSpace E] [Preorder E] (P Q : Measure E) : Prop :=
  (∀ x : E, upperTail Q x = 0 → upperTail P x = 0) ∧
    AntitoneOn (fun x ↦ upperTail P x / upperTail Q x) {x : E | 0 < upperTail Q x}

/-- Definitional unfolding of `HazardRateOrderLe`. -/
theorem hazardRateOrderLe_def {E : Type*} [MeasurableSpace E] [Preorder E] (P Q : Measure E) :
    HazardRateOrderLe P Q =
      ((∀ x : E, upperTail Q x = 0 → upperTail P x = 0) ∧
        AntitoneOn (fun x ↦ upperTail P x / upperTail Q x) {x : E | 0 < upperTail Q x}) := rfl

/-- Reflexivity of `HazardRateOrderLe`. -/
theorem hazardRateOrderLe_refl {E : Type*} [MeasurableSpace E] [Preorder E] (P : Measure E) :
    HazardRateOrderLe P P := by
  refine ⟨fun _ h ↦ h, fun x hx y hy _ ↦ ?_⟩
  have hx' : 0 < upperTail P x := hx
  have hy' : 0 < upperTail P y := hy
  dsimp only
  rw [div_self hx'.ne', div_self hy'.ne']

/-- Cross-multiplication inequality implied by `HazardRateOrderLe`. -/
theorem HazardRateOrderLe.mul_le {E : Type*} [MeasurableSpace E] [Preorder E]
    {P Q : Measure E} [IsFiniteMeasure Q]
    (h : HazardRateOrderLe P Q) {x y : E} (hxy : x ≤ y) :
    upperTail P y * upperTail Q x ≤ upperTail P x * upperTail Q y := by
  rcases eq_or_lt_of_le (upperTail_nonneg Q x) with hQx0 | hQxpos
  · have hQy0 : upperTail Q y = 0 :=
      le_antisymm ((antitone_upperTail Q hxy).trans hQx0.symm.le) (upperTail_nonneg Q y)
    rw [h.1 x hQx0.symm, h.1 y hQy0]
    simp
  · rcases eq_or_lt_of_le (upperTail_nonneg Q y) with hQy0 | hQypos
    · rw [h.1 y hQy0.symm, ← hQy0]
      simp
    · exact (div_le_div_iff₀ hQypos hQxpos).mp (h.2 hQxpos hQypos hxy)

/-- On `ℝ`, `HazardRateOrderLe P Q` implies `ProbabilityTheory.HazardRateLe P Q` for atomless
(`NullSingletonClass`) probability measures. -/
theorem hazardRateOrderLe_imp_hazardRateLe {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q]
    (h : HazardRateOrderLe P Q) :
    ProbabilityTheory.HazardRateLe P Q := by
  rw [ProbabilityTheory.hazardRateLe_iff]
  intro s t _ hst
  rw [← upperTail_eq_survivalFun_of_nullSingleton P t,
    ← upperTail_eq_survivalFun_of_nullSingleton Q s,
    ← upperTail_eq_survivalFun_of_nullSingleton P s,
    ← upperTail_eq_survivalFun_of_nullSingleton Q t]
  exact h.mul_le hst

/-- On `ℝ`, the hazard-rate order implies the usual stochastic order (`P ≤_hr Q → P ≤_st Q`). -/
theorem HazardRateOrderLe.stochLe_real {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : HazardRateOrderLe P Q) : StochLe P Q := by
  intro y
  have htend : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Tendsto (fun n : ℕ ↦ upperTail μ (min y (-(n : ℝ)))) atTop (𝓝 1) := by
    intro μ _
    have hunion : (⋃ n : ℕ, Set.Ici (min y (-(n : ℝ)))) = Set.univ := by
      rw [eq_univ_iff_forall]
      intro x
      simp only [mem_iUnion, mem_Ici, min_le_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge (-x)
      refine ⟨n, Or.inr ?_⟩
      linarith
    have hmono : Monotone (fun n : ℕ ↦ Set.Ici (min y (-(n : ℝ)))) := by
      intro m n hmn z hz
      simp only [mem_Ici, min_le_iff] at hz ⊢
      have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      rcases hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
    have hlim' : Tendsto (fun n : ℕ ↦ μ (Set.Ici (min y (-(n : ℝ))))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, hunion, measure_univ] using hlim
    have hreal : Tendsto (fun n : ℕ ↦ (μ (Set.Ici (min y (-(n : ℝ))))).toReal) atTop
        (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim'
    simpa only [upperTail, measureReal_def, ENNReal.toReal_one] using hreal
  have hle_seq : ∀ n : ℕ,
      upperTail P y * upperTail Q (min y (-(n : ℝ))) ≤
        upperTail P (min y (-(n : ℝ))) * upperTail Q y := fun n ↦
    h.mul_le (min_le_left y _)
  have hlim_l : Tendsto (fun n : ℕ ↦ upperTail P y * upperTail Q (min y (-(n : ℝ)))) atTop
      (𝓝 (upperTail P y * 1)) :=
    tendsto_const_nhds.mul (htend Q)
  have hlim_r : Tendsto (fun n : ℕ ↦ upperTail P (min y (-(n : ℝ))) * upperTail Q y) atTop
      (𝓝 (1 * upperTail Q y)) :=
    (htend P).mul tendsto_const_nhds
  have hfin := le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall hle_seq)
  linarith

/-- On `ℤ`, the hazard-rate order implies the usual stochastic order (`P ≤_hr Q → P ≤_st Q`). -/
theorem HazardRateOrderLe.stochLe_int {P Q : Measure ℤ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : HazardRateOrderLe P Q) : StochLe P Q := by
  intro y
  have htend : ∀ (μ : Measure ℤ) [IsProbabilityMeasure μ],
      Tendsto (fun n : ℕ ↦ upperTail μ (min y (-(n : ℤ)))) atTop (𝓝 1) := by
    intro μ _
    have hunion : (⋃ n : ℕ, Set.Ici (min y (-(n : ℤ)))) = Set.univ := by
      rw [eq_univ_iff_forall]
      intro x
      simp only [mem_iUnion, mem_Ici, min_le_iff]
      refine ⟨(-x).toNat, Or.inr ?_⟩
      omega
    have hmono : Monotone (fun n : ℕ ↦ Set.Ici (min y (-(n : ℤ)))) := by
      intro m n hmn z hz
      simp only [mem_Ici, min_le_iff] at hz ⊢
      have hcast : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
      rcases hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega)
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
    have hlim' : Tendsto (fun n : ℕ ↦ μ (Set.Ici (min y (-(n : ℤ))))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, hunion, measure_univ] using hlim
    have hreal : Tendsto (fun n : ℕ ↦ (μ (Set.Ici (min y (-(n : ℤ))))).toReal) atTop
        (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim'
    simpa only [upperTail, measureReal_def, ENNReal.toReal_one] using hreal
  have hle_seq : ∀ n : ℕ,
      upperTail P y * upperTail Q (min y (-(n : ℤ))) ≤
        upperTail P (min y (-(n : ℤ))) * upperTail Q y := fun n ↦
    h.mul_le (min_le_left y _)
  have hlim_l : Tendsto (fun n : ℕ ↦ upperTail P y * upperTail Q (min y (-(n : ℤ)))) atTop
      (𝓝 (upperTail P y * 1)) :=
    tendsto_const_nhds.mul (htend Q)
  have hlim_r : Tendsto (fun n : ℕ ↦ upperTail P (min y (-(n : ℤ))) * upperTail Q y) atTop
      (𝓝 (1 * upperTail Q y)) :=
    (htend P).mul tendsto_const_nhds
  have hfin := le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall hle_seq)
  linarith

/-- Likelihood-ratio order `P ≤_lr Q`: `densityRatio fP fQ` is antitone on `supportUnion fP fQ`. -/
def LikelihoodRatioOrderLe {E : Type*} [Preorder E] (fP fQ : E → ℝ≥0) : Prop :=
  AntitoneOn (densityRatio fP fQ) (supportUnion fP fQ)

/-- Definitional unfolding of `LikelihoodRatioOrderLe`. -/
theorem likelihoodRatioOrderLe_def {E : Type*} [Preorder E] (fP fQ : E → ℝ≥0) :
    LikelihoodRatioOrderLe fP fQ = AntitoneOn (densityRatio fP fQ) (supportUnion fP fQ) := rfl

/-- Bridge between `LikelihoodRatioOrderLe fP fQ` and
`ProbabilityTheory.IsLikelihoodRatioDominated` on positive densities. -/
theorem likelihoodRatioOrderLe_iff_isLikelihoodRatioDominated {E : Type*} [LinearOrder E]
    {fP fQ : E → ℝ≥0} (hsupp : ∀ x : E, 0 < fP x ∨ 0 < fQ x) :
    LikelihoodRatioOrderLe fP fQ ↔
      ProbabilityTheory.IsLikelihoodRatioDominated (fun x ↦ (fP x : ℝ)) (fun x ↦ (fQ x : ℝ)) := by
  rw [ProbabilityTheory.isLikelihoodRatioDominated_iff]
  refine ⟨fun hanti ↦ ?_, fun hlr ↦ ?_⟩
  · refine ⟨fun _ ↦ NNReal.coe_nonneg _, fun _ ↦ NNReal.coe_nonneg _, fun x y hxy ↦ ?_⟩
    have h := hanti (hsupp x) (hsupp y) hxy
    simp only [densityRatio_def] at h
    rcases eq_or_ne (fQ x) 0 with hQx | hQx
    · rw [hQx]
      simp only [NNReal.coe_zero, mul_zero]
      positivity
    · rcases eq_or_ne (fQ y) 0 with hQy | hQy
      · have hQx0 : (fQ x : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hQx
        have hPy0 : fP y = 0 := by
          by_contra hPy_ne
          have htop : (fP y : ℝ≥0∞) / (fQ y : ℝ≥0∞) = ⊤ := by
            rw [hQy, ENNReal.coe_zero, ENNReal.div_zero (ENNReal.coe_ne_zero.mpr hPy_ne)]
          rw [htop] at h
          exact ENNReal.div_ne_top ENNReal.coe_ne_top hQx0 (top_le_iff.mp h)
        simp [hPy0, hQy]
      · have hQx0 : (fQ x : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hQx
        have hQy0 : (fQ y : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hQy
        have h1 : (fP y : ℝ≥0∞) ≤ (fP x : ℝ≥0∞) / (fQ x : ℝ≥0∞) * (fQ y : ℝ≥0∞) :=
          (ENNReal.div_le_iff_le_mul (Or.inl hQy0) (Or.inl ENNReal.coe_ne_top)).mp h
        have h2 : (fP y : ℝ≥0∞) * (fQ x : ℝ≥0∞) ≤ (fP x : ℝ≥0∞) * (fQ y : ℝ≥0∞) := by
          calc (fP y : ℝ≥0∞) * (fQ x : ℝ≥0∞)
              ≤ ((fP x : ℝ≥0∞) / (fQ x : ℝ≥0∞) * (fQ y : ℝ≥0∞)) * (fQ x : ℝ≥0∞) :=
                mul_le_mul_of_nonneg_right h1 zero_le
            _ = ((fP x : ℝ≥0∞) / (fQ x : ℝ≥0∞) * (fQ x : ℝ≥0∞)) * (fQ y : ℝ≥0∞) := by ring
            _ = (fP x : ℝ≥0∞) * (fQ y : ℝ≥0∞) := by
                rw [ENNReal.div_mul_cancel hQx0 ENNReal.coe_ne_top]
        exact_mod_cast h2
  · rcases hlr with ⟨_, _, hmul_lr⟩
    intro x hx y hy hxy
    simp only [densityRatio_def]
    rcases eq_or_ne (fQ x) 0 with hQx | hQx
    · have hPx : 0 < fP x := hx.resolve_right (by simp [hQx])
      rw [hQx, ENNReal.coe_zero, ENNReal.div_zero (ENNReal.coe_ne_zero.mpr hPx.ne')]
      exact le_top
    · rcases eq_or_ne (fQ y) 0 with hQy | hQy
      · have hmul := hmul_lr hxy
        simp only [hQy, NNReal.coe_zero, mul_zero] at hmul
        have hQx_pos : (0 : ℝ) < fQ x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hQx)
        have hPy0_real : (fP y : ℝ) = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_left hmul hQx_pos) (NNReal.coe_nonneg _)
        have hPy0 : fP y = 0 := NNReal.coe_eq_zero.mp hPy0_real
        simp [hPy0, hQy]
      · have hQx0 : (fQ x : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hQx
        have hQy0 : (fQ y : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hQy
        have hmul_enn : (fP y : ℝ≥0∞) * (fQ x : ℝ≥0∞) ≤ (fP x : ℝ≥0∞) * (fQ y : ℝ≥0∞) := by
          exact_mod_cast hmul_lr hxy
        refine (ENNReal.div_le_iff_le_mul (Or.inl hQy0) (Or.inl ENNReal.coe_ne_top)).mpr ?_
        calc (fP y : ℝ≥0∞) = ((fP y : ℝ≥0∞) * (fQ x : ℝ≥0∞)) / (fQ x : ℝ≥0∞) := by
              rw [ENNReal.mul_div_cancel_right hQx0 ENNReal.coe_ne_top]
          _ ≤ ((fP x : ℝ≥0∞) * (fQ y : ℝ≥0∞)) / (fQ x : ℝ≥0∞) :=
              ENNReal.div_le_div_right hmul_enn _
          _ = (fP x : ℝ≥0∞) / (fQ x : ℝ≥0∞) * (fQ y : ℝ≥0∞) :=
              ENNReal.mul_div_right_comm

/-- Relative log-concavity `P ≤_lc Q` on a real support interval `J : Set ℝ`: positivity of `fP`
and `fQ` on `J` together with concavity of `x ↦ Real.log (fP x / fQ x)` on `J`. -/
def RelativeLogConcaveRealLe (fP fQ : ℝ → ℝ≥0) (J : Set ℝ) : Prop :=
  (∀ x ∈ J, 0 < fP x ∧ 0 < fQ x) ∧
    ConcaveOn ℝ J (fun x ↦ Real.log ((fP x : ℝ) / (fQ x : ℝ)))

/-- Definitional unfolding of `RelativeLogConcaveRealLe`. -/
theorem relativeLogConcaveRealLe_def (fP fQ : ℝ → ℝ≥0) (J : Set ℝ) :
    RelativeLogConcaveRealLe fP fQ J =
      ((∀ x ∈ J, 0 < fP x ∧ 0 < fQ x) ∧
        ConcaveOn ℝ J (fun x ↦ Real.log ((fP x : ℝ) / (fQ x : ℝ)))) := rfl

/-- Relative log-concavity `P ≤_lc Q` on a discrete support interval `J : Set ℤ`: positivity of
`fP` and `fQ` on `J` together with nonpositive second forward differences of
`k ↦ Real.log (fP k / fQ k)`. -/
def RelativeLogConcaveIntLe (fP fQ : ℤ → ℝ≥0) (J : Set ℤ) : Prop :=
  (∀ k ∈ J, 0 < fP k ∧ 0 < fQ k) ∧
    ∀ k : ℤ, k ∈ J → k + 1 ∈ J → k + 2 ∈ J →
      fwdDiff2 (fun n ↦ Real.log ((fP n : ℝ) / (fQ n : ℝ))) k ≤ 0

/-- Definitional unfolding of `RelativeLogConcaveIntLe`. -/
theorem relativeLogConcaveIntLe_def (fP fQ : ℤ → ℝ≥0) (J : Set ℤ) :
    RelativeLogConcaveIntLe fP fQ J =
      ((∀ k ∈ J, 0 < fP k ∧ 0 < fQ k) ∧
        ∀ k : ℤ, k ∈ J → k + 1 ∈ J → k + 2 ∈ J →
          fwdDiff2 (fun n ↦ Real.log ((fP n : ℝ) / (fQ n : ℝ))) k ≤ 0) := rfl

end StochasticOrders

/-! ### Derivative and forward-difference characterizations (Equations `(140)`--`(144)`) -/

section DerivativeAndDifferenceCriteria

/-- On a subset `J : Set ℝ` where `fP, fQ > 0` and both vanish outside `J`,
`LikelihoodRatioOrderLe fP fQ` holds iff `x ↦ log (fP x / fQ x)` is antitone on `J`. -/
theorem likelihoodRatioOrderLe_iff_antitoneOn_log_real {fP fQ : ℝ → ℝ≥0} {J : Set ℝ}
    (hpos : ∀ x ∈ J, 0 < fP x ∧ 0 < fQ x)
    (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0) :
    LikelihoodRatioOrderLe fP fQ ↔
      AntitoneOn (fun x ↦ Real.log ((fP x : ℝ) / (fQ x : ℝ))) J := by
  have hsupp : supportUnion fP fQ = J := by
    ext x
    simp only [mem_supportUnion_iff]
    refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl (hpos x hx).1⟩
    by_contra hxJ
    have hz := hzero x hxJ
    simp [hz.1, hz.2] at h
  rw [LikelihoodRatioOrderLe, hsupp]
  refine ⟨fun h x hx y hy hxy ↦ ?_, fun h x hx y hy hxy ↦ ?_⟩
  · have h1 := h hx hy hxy
    rw [densityRatio_of_pos (hpos x hx).2, densityRatio_of_pos (hpos y hy).2] at h1
    have hp_x : 0 < (fP x : ℝ) / (fQ x : ℝ) :=
      div_pos (NNReal.coe_pos.mpr (hpos x hx).1) (NNReal.coe_pos.mpr (hpos x hx).2)
    have hp_y : 0 < (fP y : ℝ) / (fQ y : ℝ) :=
      div_pos (NNReal.coe_pos.mpr (hpos y hy).1) (NNReal.coe_pos.mpr (hpos y hy).2)
    have hdiv : (fP y : ℝ) / (fQ y : ℝ) ≤ (fP x : ℝ) / (fQ x : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff hp_x.le).mp h1
    exact Real.log_le_log hp_y hdiv
  · have h1 := h hx hy hxy
    have hp_x : 0 < (fP x : ℝ) / (fQ x : ℝ) :=
      div_pos (NNReal.coe_pos.mpr (hpos x hx).1) (NNReal.coe_pos.mpr (hpos x hx).2)
    have hp_y : 0 < (fP y : ℝ) / (fQ y : ℝ) :=
      div_pos (NNReal.coe_pos.mpr (hpos y hy).1) (NNReal.coe_pos.mpr (hpos y hy).2)
    rw [densityRatio_of_pos (hpos x hx).2, densityRatio_of_pos (hpos y hy).2]
    exact ENNReal.ofReal_le_ofReal ((Real.log_le_log_iff hp_y hp_x).mp h1)

/-- First-derivative test for likelihood-ratio ordering: if `J` is convex and
`∂_x log (fP x / fQ x) ≤ 0` on `J`, then `LikelihoodRatioOrderLe fP fQ`. -/
theorem likelihoodRatioOrderLe_of_deriv_log_nonpos {fP fQ : ℝ → ℝ≥0} {J : Set ℝ}
    (hJ : Convex ℝ J) (hpos : ∀ x ∈ J, 0 < fP x ∧ 0 < fQ x)
    (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0)
    {d : ℝ → ℝ}
    (hderiv : ∀ x ∈ J, HasDerivWithinAt (fun t ↦ Real.log ((fP t : ℝ) / (fQ t : ℝ))) (d x) J x)
    (hnonpos : ∀ x ∈ J, d x ≤ 0) :
    LikelihoodRatioOrderLe fP fQ := by
  rw [likelihoodRatioOrderLe_iff_antitoneOn_log_real hpos hzero]
  exact antitoneOn_of_deriv_nonpos hJ
    (fun x hx ↦ (hderiv x hx).continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableWithinAt.mono interior_subset)
    (fun x hx ↦ by
      have hmem : J ∈ 𝓝 x := mem_nhds_iff.mpr ⟨interior J, interior_subset, isOpen_interior, hx⟩
      have hd_at : HasDerivAt (fun t ↦ Real.log ((fP t : ℝ) / (fQ t : ℝ))) (d x) x :=
        (hderiv x (interior_subset hx)).hasDerivAt hmem
      rw [hd_at.deriv]
      exact hnonpos x (interior_subset hx))

/-- Discrete first-difference test for likelihood-ratio ordering: on an order-connected integer
support `J`, `LikelihoodRatioOrderLe fP fQ` holds iff `Δ log (fP k / fQ k) ≤ 0` for all admissible
`k`. -/
theorem likelihoodRatioOrderLe_iff_fwdDiff_log_nonpos {fP fQ : ℤ → ℝ≥0} {J : Set ℤ}
    [J.OrdConnected] (hpos : ∀ k ∈ J, 0 < fP k ∧ 0 < fQ k)
    (hzero : ∀ k ∉ J, fP k = 0 ∧ fQ k = 0) :
    LikelihoodRatioOrderLe fP fQ ↔
      ∀ k : ℤ, k ∈ J → k + 1 ∈ J →
        fwdDiff (fun n ↦ Real.log ((fP n : ℝ) / (fQ n : ℝ))) k ≤ 0 := by
  have hsupp : supportUnion fP fQ = J := by
    ext k
    simp only [mem_supportUnion_iff]
    refine ⟨fun h ↦ ?_, fun hk ↦ Or.inl (hpos k hk).1⟩
    by_contra hkJ
    have hz := hzero k hkJ
    simp [hz.1, hz.2] at h
  rw [LikelihoodRatioOrderLe, hsupp]
  refine ⟨fun h k hk0 hk1 ↦ ?_, fun h k₁ hk₁ k₂ hk₂ hle ↦ ?_⟩
  · have h1 := h hk0 hk1 (by omega : k ≤ k + 1)
    rw [densityRatio_of_pos (hpos k hk0).2, densityRatio_of_pos (hpos (k + 1) hk1).2] at h1
    have hp0 : 0 < (fP k : ℝ) / (fQ k : ℝ) :=
      div_pos (NNReal.coe_pos.mpr (hpos k hk0).1) (NNReal.coe_pos.mpr (hpos k hk0).2)
    have hp1 : 0 < (fP (k + 1) : ℝ) / (fQ (k + 1) : ℝ) :=
      div_pos (NNReal.coe_pos.mpr (hpos (k + 1) hk1).1) (NNReal.coe_pos.mpr (hpos (k + 1) hk1).2)
    have hlog := Real.log_le_log hp1 ((ENNReal.ofReal_le_ofReal_iff hp0.le).mp h1)
    simp only [fwdDiff_def]
    linarith
  · obtain ⟨n, rfl⟩ := Int.exists_add_of_le hle
    induction n with
    | zero => simp
    | succ n ih =>
      have hk_le : k₁ ≤ k₁ + (n : ℤ) := by omega
      have hkn0 : k₁ + (n : ℤ) ∈ J := ‹J.OrdConnected›.out hk₁ hk₂ ⟨hk_le, by omega⟩
      have hkn1 : k₁ + ((n + 1 : ℕ) : ℤ) ∈ J := hk₂
      have hkn0_succ : k₁ + (n : ℤ) + 1 ∈ J := by
        have heq : k₁ + (n : ℤ) + 1 = k₁ + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [heq]
        exact hkn1
      have hdiff := h (k₁ + (n : ℤ)) hkn0 hkn0_succ
      simp only [fwdDiff_def] at hdiff
      have hp0 : 0 < (fP (k₁ + (n : ℤ)) : ℝ) / (fQ (k₁ + (n : ℤ)) : ℝ) :=
        div_pos (NNReal.coe_pos.mpr (hpos _ hkn0).1) (NNReal.coe_pos.mpr (hpos _ hkn0).2)
      have hp1 : 0 < (fP (k₁ + (n : ℤ) + 1) : ℝ) / (fQ (k₁ + (n : ℤ) + 1) : ℝ) :=
        div_pos (NNReal.coe_pos.mpr (hpos _ hkn0_succ).1) (NNReal.coe_pos.mpr (hpos _ hkn0_succ).2)
      have hdiv : (fP (k₁ + (n : ℤ) + 1) : ℝ) / (fQ (k₁ + (n : ℤ) + 1) : ℝ) ≤
          (fP (k₁ + (n : ℤ)) : ℝ) / (fQ (k₁ + (n : ℤ)) : ℝ) :=
        (Real.log_le_log_iff hp1 hp0).mp (by linarith)
      have hstep : densityRatio fP fQ (k₁ + ((n + 1 : ℕ) : ℤ)) ≤
          densityRatio fP fQ (k₁ + (n : ℤ)) := by
        have heq : k₁ + ((n + 1 : ℕ) : ℤ) = k₁ + (n : ℤ) + 1 := by push_cast; ring
        rw [heq, densityRatio_of_pos (hpos _ hkn0_succ).2, densityRatio_of_pos (hpos _ hkn0).2]
        exact ENNReal.ofReal_le_ofReal hdiv
      exact hstep.trans (ih hkn0 hk_le)

/-- Second-derivative test for relative log-concavity: if `J` is convex and
`∂_x² log (fP x / fQ x) ≤ 0` on `interior J`, then `RelativeLogConcaveRealLe fP fQ J`. -/
theorem relativeLogConcaveRealLe_of_deriv2_log_nonpos {fP fQ : ℝ → ℝ≥0} {J : Set ℝ}
    (hJ : Convex ℝ J) (hpos : ∀ x ∈ J, 0 < fP x ∧ 0 < fQ x)
    {g' g'' : ℝ → ℝ}
    (hcont : ContinuousOn (fun x ↦ Real.log ((fP x : ℝ) / (fQ x : ℝ))) J)
    (hd1 : ∀ x ∈ interior J, HasDerivAt (fun t ↦ Real.log ((fP t : ℝ) / (fQ t : ℝ))) (g' x) x)
    (hd2 : ∀ x ∈ interior J, HasDerivAt g' (g'' x) x)
    (hnonpos : ∀ x ∈ interior J, g'' x ≤ 0) :
    RelativeLogConcaveRealLe fP fQ J := by
  refine ⟨hpos, concaveOn_of_deriv2_nonpos hJ hcont ?_ ?_ ?_⟩
  · intro x hx
    exact (hd1 x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    have hcongr : Set.EqOn (deriv (fun t ↦ Real.log ((fP t : ℝ) / (fQ t : ℝ)))) g' (interior J) :=
      fun y hy ↦ (hd1 y hy).deriv
    exact ((hd2 x hx).congr_of_eventuallyEq
      (hcongr.eventuallyEq_of_mem
        (isOpen_interior.mem_nhds hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hcongr : Set.EqOn (deriv (fun t ↦ Real.log ((fP t : ℝ) / (fQ t : ℝ)))) g' (interior J) :=
      fun y hy ↦ (hd1 y hy).deriv
    have hd2' := (hd2 x hx).congr_of_eventuallyEq
      (hcongr.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx))
    change deriv (deriv (fun t ↦ Real.log ((fP t : ℝ) / (fQ t : ℝ)))) x ≤ 0
    rw [hd2'.deriv]
    exact hnonpos x hx

/-- Discrete second-difference characterization of relative log-concavity on `ℤ`. -/
theorem relativeLogConcaveIntLe_iff_fwdDiff2_log_nonpos {fP fQ : ℤ → ℝ≥0} {J : Set ℤ} :
    RelativeLogConcaveIntLe fP fQ J ↔
      (∀ k ∈ J, 0 < fP k ∧ 0 < fQ k) ∧
        ∀ k : ℤ, k ∈ J → k + 1 ∈ J → k + 2 ∈ J →
          fwdDiff2 (fun n ↦ Real.log ((fP n : ℝ) / (fQ n : ℝ))) k ≤ 0 :=
  Iff.rfl

end DerivativeAndDifferenceCriteria

/-! ### Pairwise shape hierarchy (Figure 1) -/

section ShapeChain

/-- Two-root / negative-tail shape hypothesis on `ℓ : ℝ → ℝ≥0∞` over `J : Set ℝ`: there exist
`r₁ ≤ r₂` such that `ℓ < 1` on `J ∩ (-∞, r₁)` and `J ∩ (r₂, ∞)`, and `1 < ℓ` on `J ∩ (r₁, r₂)`. -/
def HasTwoRootsNegTail (ℓ : ℝ → ℝ≥0∞) (J : Set ℝ) : Prop :=
  ∃ r₁ r₂ : ℝ, r₁ ≤ r₂ ∧
    (∀ x ∈ J, x < r₁ → ℓ x < 1) ∧
    (∀ x ∈ J, r₂ < x → ℓ x < 1) ∧
    (∀ x ∈ J, r₁ < x → x < r₂ → 1 < ℓ x)

/-- At-most-two-sign-changes / nonpositive-right-tail condition on `φ : E → ℝ` over `J : Set E`:
there exist `b₁ ≤ b₂` partitioning `J` into a nonpositive left piece, a nonnegative middle piece,
and a nonpositive right tail. -/
def HasTwoSignChangesNonposTail {E : Type*} [Preorder E] (φ : E → ℝ) (J : Set E) : Prop :=
  ∃ b₁ b₂ : E, b₁ ≤ b₂ ∧
    (∀ x ∈ J, x < b₁ → φ x ≤ 0) ∧
    (∀ x ∈ J, b₁ < x → x < b₂ → 0 ≤ φ x) ∧
    (∀ x ∈ J, b₂ < x → φ x ≤ 0)

/-- If `ℓ : ℝ → ℝ` is log-concave on a lower-bounded set `J : Set ℝ` and eventually `≤ 1` on
the right tail (`∃ y : ℝ, ∀ x ∈ J, y ≤ x → ℓ x ≤ 1`), then `x ↦ ℓ x - 1` satisfies
`HasTwoSignChangesNonposTail` on `J`. -/
theorem shapeChain_lc_imp_twoSignChanges {ℓ : ℝ → ℝ} {J : Set ℝ}
    {x₀ : ℝ} (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hright : ∃ y : ℝ, ∀ x ∈ J, y ≤ x → ℓ x ≤ 1)
    (hlc : IsLogConcaveRealOn ℓ J) :
    HasTwoSignChangesNonposTail (fun x ↦ ℓ x - 1) J := by
  obtain ⟨y, hy⟩ := hright
  let A' := {x ∈ J | 1 ≤ ℓ x ∧ x ≤ y}
  rcases A'.eq_empty_or_nonempty with hA_empty | hA_ne
  · refine ⟨y, y, le_rfl, ?_, fun _ _ h1 h2 ↦ by linarith, ?_⟩
    · intro x hx hxlt
      have hxA : x ∉ A' := by simp [hA_empty]
      by_cases h1 : 1 ≤ ℓ x
      · exact False.elim (hxA ⟨hx, h1, hxlt.le⟩)
      · linarith
    · intro x hx hxgt
      linarith [hy x hx hxgt.le]
  · have hA'_conv : Convex ℝ A' := by
      have hlogA : A' = {x ∈ J | 0 ≤ Real.log (ℓ x)} ∩ Set.Iic y := by
        ext x
        simp only [A', mem_ofPred_eq, mem_inter_iff, mem_Iic]
        refine ⟨fun ⟨hx, h1, hxy⟩ ↦ ⟨⟨hx, (Real.log_nonneg_iff (hlc.1 x hx)).mpr h1⟩, hxy⟩,
          fun ⟨⟨hx, h1⟩, hxy⟩ ↦ ⟨hx, (Real.log_nonneg_iff (hlc.1 x hx)).mp h1, hxy⟩⟩
      rw [hlogA]
      exact (hlc.2.convex_ge (0 : ℝ)).inter (convex_Iic y)
    have hA'_ord : A'.OrdConnected := hA'_conv.ordConnected
    have hbdd_below : BddBelow A' := ⟨x₀, fun x hx ↦ hbot x hx.1⟩
    have hbdd_above : BddAbove A' := ⟨y, fun _ hx ↦ hx.2.2⟩
    refine ⟨sInf A', sSup A', csInf_le_csSup hA_ne hbdd_below hbdd_above, ?_, ?_, ?_⟩
    · intro x hx hxlt
      have hxA : x ∉ A' := fun hmem ↦ not_lt_of_ge (csInf_le hbdd_below hmem) hxlt
      by_cases hxy : x ≤ y
      · by_cases h1 : 1 ≤ ℓ x
        · exact False.elim (hxA ⟨hx, h1, hxy⟩)
        · linarith
      · linarith [hy x hx (le_of_not_ge hxy)]
    · intro x _ h1 h2
      obtain ⟨a₁, ha₁, ha₁_lt⟩ := exists_lt_of_csInf_lt hA_ne h1
      obtain ⟨a₂, ha₂, ha₂_gt⟩ := exists_lt_of_lt_csSup hA_ne h2
      have hxA : x ∈ A' := hA'_ord.out ha₁ ha₂ ⟨ha₁_lt.le, ha₂_gt.le⟩
      linarith [hxA.2.1]
    · intro x hx hxgt
      have hxA : x ∉ A' := fun hmem ↦ not_lt_of_ge (le_csSup hbdd_above hmem) hxgt
      by_cases hxy : x ≤ y
      · by_cases h1 : 1 ≤ ℓ x
        · exact False.elim (hxA ⟨hx, h1, hxy⟩)
        · linarith
      · linarith [hy x hx (le_of_not_ge hxy)]

/-- If `ℓ : ℝ → ℝ≥0∞` is finite on `J` and satisfies `HasTwoRootsNegTail ℓ J`, then
`x ↦ (ℓ x).toReal - 1` satisfies `HasTwoSignChangesNonposTail` on `J`. -/
theorem shapeChain_twoRoots_imp_twoSignChanges {ℓ : ℝ → ℝ≥0∞} {J : Set ℝ}
    (hfin : ∀ x ∈ J, ℓ x ≠ ⊤) (h2r : HasTwoRootsNegTail ℓ J) :
    HasTwoSignChangesNonposTail (fun x ↦ (ℓ x).toReal - 1) J := by
  obtain ⟨r₁, r₂, hr12, hleft, hright, hmid⟩ := h2r
  refine ⟨r₁, r₂, hr12, ?_, ?_, ?_⟩
  · intro x hx hxlt
    have hlt := hleft x hx hxlt
    have hreal : (ℓ x).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal (hfin x hx) ENNReal.one_ne_top).mpr hlt
    linarith
  · intro x hx h1 h2
    have hgt := hmid x hx h1 h2
    have hreal : 1 < (ℓ x).toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (hfin x hx)).mpr hgt
    linarith
  · intro x hx hxgt
    have hlt := hright x hx hxgt
    have hreal : (ℓ x).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal (hfin x hx) ENNReal.one_ne_top).mpr hlt
    linarith

/-- If `HasTwoRootsNegTail ℓ J` holds on an order-connected set `J` and `1 ≤ ℓ r₁`, `1 ≤ ℓ r₂`
at any root endpoints lying in `J`, then `{x ∈ J | 1 ≤ ℓ x}` is order-connected. -/
theorem shapeChain_twoRoots_imp_superlevel_interval {ℓ : ℝ → ℝ≥0∞} {J : Set ℝ} [J.OrdConnected]
    (h2r : HasTwoRootsNegTail ℓ J)
    (hr1 : ∀ r₁ ∈ J, (∀ x ∈ J, x < r₁ → ℓ x < 1) → 1 ≤ ℓ r₁)
    (hr2 : ∀ r₂ ∈ J, (∀ x ∈ J, r₂ < x → ℓ x < 1) → 1 ≤ ℓ r₂) :
    ({x ∈ J | 1 ≤ ℓ x}).OrdConnected := by
  obtain ⟨r₁, r₂, _, hleft, hright, hmid⟩ := h2r
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  have hx_ge : r₁ ≤ x := by
    by_contra hlt
    exact not_lt_of_ge hx.2 (hleft x hx.1 (lt_of_not_ge hlt))
  have hy_le : y ≤ r₂ := by
    by_contra hgt
    exact not_lt_of_ge hy.2 (hright y hy.1 (lt_of_not_ge hgt))
  have hz1 : r₁ ≤ z := hx_ge.trans hz.1
  have hz2 : z ≤ r₂ := hz.2.trans hy_le
  have hzJ : z ∈ J := ‹J.OrdConnected›.out hx.1 hy.1 hz
  refine ⟨hzJ, ?_⟩
  rcases eq_or_lt_of_le hz1 with hz1_eq | hz1'
  · rw [← hz1_eq]
    exact hr1 r₁ (hz1_eq ▸ hzJ) (fun w hw hwlt ↦ hleft w hw hwlt)
  · rcases eq_or_lt_of_le hz2 with hz2_eq | hz2'
    · rw [hz2_eq]
      exact hr2 r₂ (hz2_eq ▸ hzJ) (fun w hw hwgt ↦ hright w hw hwgt)
    · exact (hmid z hzJ hz1' hz2').le

/-- Unimodality of `ℓ` on an order-connected set `J` implies that `{x ∈ J | 1 ≤ ℓ x}` is
order-connected. -/
theorem shapeChain_unimodal_imp_superlevel_interval {E : Type*} [LinearOrder E]
    {ℓ : E → ℝ≥0∞} {J : Set E} [J.OrdConnected] (huni : IsUnimodalOn ℓ J) :
    ({x ∈ J | 1 ≤ ℓ x}).OrdConnected :=
  huni.ordConnected_preimage_Ici 1

/-- Unimodality of `ℓ` on `[0, ∞)` does not imply `HasTwoRootsNegTail ℓ (Set.Ici 0)`, as
witnessed by `ℓ(x) = 1` on `[0, 1]` and `exp (-(x - 1))` on `(1, ∞)`. -/
theorem shapeChain_unimodal_not_imp_twoRoots :
    ∃ ℓ : ℝ → ℝ≥0∞,
      IsUnimodalOn ℓ (Set.Ici (0 : ℝ)) ∧ ¬ HasTwoRootsNegTail ℓ (Set.Ici (0 : ℝ)) := by
  let ℓ : ℝ → ℝ≥0∞ := fun x ↦ if x ≤ 1 then 1 else ENNReal.ofReal (Real.exp (-(x - 1)))
  refine ⟨ℓ, ?_, ?_⟩
  · rw [isUnimodalOn_iff]
    refine ⟨0, Set.self_mem_Ici, ?_, ?_⟩
    · intro x hx y hy _
      have hx1 : x ≤ 1 := hx.2.trans zero_le_one
      have hy1 : y ≤ 1 := hy.2.trans zero_le_one
      simp [ℓ, hx1, hy1]
    · intro x hx y hy hxy
      dsimp only [ℓ]
      split_ifs with hy1 hx1 hx1'
      · exact le_rfl
      · exfalso
        exact hx1 (hxy.trans hy1)
      · exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith))
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · rintro ⟨r₁, r₂, _, hleft, hright, hmid⟩
    by_cases hr1_pos : 0 < r₁
    · set x := min (r₁ / 2) 1
      have hx_mem : x ∈ Set.Ici (0 : ℝ) := le_min (by linarith) zero_le_one
      have hx_lt : x < r₁ := (min_le_left _ _).trans_lt (by linarith)
      have hx_le1 : x ≤ 1 := min_le_right _ _
      have h1 := hleft x hx_mem hx_lt
      simp [ℓ, hx_le1] at h1
    · push Not at hr1_pos
      by_cases hr2_gt : 0 < r₂
      · set x := min (r₂ / 2) 1
        have hx_mem : x ∈ Set.Ici (0 : ℝ) := le_min (by linarith) zero_le_one
        have hx_gt : r₁ < x := hr1_pos.trans_lt (lt_min (by linarith) zero_lt_one)
        have hx_lt : x < r₂ := (min_le_left _ _).trans_lt (by linarith)
        have hx_le1 : x ≤ 1 := min_le_right _ _
        have h1 := hmid x hx_mem hx_gt hx_lt
        simp [ℓ, hx_le1] at h1
      · push Not at hr2_gt
        have h1 := hright (1 / 2) (by norm_num) (by linarith)
        simp [ℓ] at h1
        norm_num at h1

end ShapeChain

end Papers.arxiv_2605_11973
