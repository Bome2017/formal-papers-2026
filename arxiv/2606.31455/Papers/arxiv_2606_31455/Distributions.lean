module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bivariate Discrete Weibull and Survival-Based Discrete Models (`arXiv:2606.31455`)

Formalizes Appendix A.2 (`\label{subsec:DISC}`) of Leonidas Kordalis and Samis Trevezas,
*"Discrete time-multidimensional renewal theory and applications"* (`arXiv:2606.31455`), together
with the bivariate discrete Weibull (BDW) parameter realizations used in Sections 6.2--6.3.
Appendix A.1 (Continuous models) is covered separately in `ContinuousDistributions.lean`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`.

- `bivariateSurvival`, `pmf_eq_survival_diff`: joint survival function
  $S(k_1, k_2) = \mathbb{P}(X_1 \ge k_1, X_2 \ge k_2)$ and mixed finite-difference recovery of a
  bivariate `PMF` (`\label{rem:survival-to-pmf}`, `\eqref{eq:pmf-from-survival}`).
- `bdwSurvival`, `bdwPMFCandidate`, `bdwPMF`, `bivariateSurvival_bdwPMF`: bivariate discrete
  Weibull survival function and certified `PMF (Fin 2 → ℕ)` (`\label{def:bdw}`), together with
  survival consistency `bivariateSurvival (bdwPMF ...) k₁ k₂ = bdwSurvival ... k₁ k₂`.
- `discreteWeibullPMF`, `discreteWeibullPMF_apply`, `discreteWeibullPMF_toReal`,
  `discreteWeibullPMF_survival`, `map_fst_bdwPMF`, `map_snd_bdwPMF`: univariate Nakagawa--Osaki
  discrete Weibull distribution on `ℕ`, its survival tail, and exact marginal identification for
  `bdwPMF` (`\label{def:bdw}`).
- `bdwSurvival_theta_one`, `bdwPMFCandidate_theta_one`, `bdwPMFCandidate_nonneg_of_theta_one`,
  `bdwPMF_theta_one_apply`, `bdwPMF_theta_one_eq_prod`: $\theta = 1$ independence (product
  survival and product `PMF` factorization, `\label{def:bdw}`).
- `bdwPMFCandidate_zero_zero_nonneg_iff`, `bdwPMFCandidate_nonneg_of_beta_one`,
  `bdwPMFCandidate_nonneg_of_sum_le_one`: necessary admissibility threshold
  $\theta \ge (q_1 + q_2 - 1)/(q_1 q_2)$ (`\label{rem:bdw-admissibility}`) and sufficient
  nonnegativity criteria for $\beta = (1, 1)$ and $q_1 + q_2 \le 1$, $\beta_u \ge 1$.
- `warrantyBDWPMF`, `altRenewalUpBDWPMF`, `altRenewalDownBDWPMF`: Section 6.2--6.3 numerical
  BDW parameter realizations.

## Source correspondence

- `\label{rem:survival-to-pmf}`, `\eqref{eq:pmf-from-survival}`: `bivariateSurvival`,
  `pmf_eq_survival_diff`.
- `\label{def:bdw}`: `bdwSurvival`, `bdwPMFCandidate`, `hasSum_bdwPMFCandidate`, `bdwPMF`,
  `bivariateSurvival_bdwPMF`, `discreteWeibullPMF`, `discreteWeibullPMF_apply`,
  `discreteWeibullPMF_toReal`, `discreteWeibullPMF_survival`, `map_fst_bdwPMF`, `map_snd_bdwPMF`,
  `bdwSurvival_theta_one`, `bdwPMFCandidate_theta_one`, `bdwPMFCandidate_nonneg_of_theta_one`,
  `bdwPMF_theta_one_apply`, `bdwPMF_theta_one_eq_prod`.
- `\label{rem:bdw-admissibility}`: `bdwPMFCandidate_zero_zero`,
  `bdwPMFCandidate_zero_zero_nonneg_iff`, `bdwPMFCandidate_nonneg_of_beta_one`,
  `bdwPMFCandidate_nonneg_of_sum_le_one`.
- Sections 6.2--6.3 (`\label{subsec:warranty}`, `\label{subsec:alt-renewal}`): `warrantyBDWPMF`,
  `altRenewalUpBDWPMF`, `altRenewalDownBDWPMF`.
-/

@[expose] public section

namespace Papers.arxiv_2606_31455

open Filter Topology
open scoped ENNReal NNReal BigOperators

section DiscreteModels

/-- Joint survival function $S(k_1, k_2) = \mathbb{P}(X_1 \ge k_1, X_2 \ge k_2)$ of a bivariate
discrete `PMF (Fin 2 → ℕ)` (`\label{rem:survival-to-pmf}`). -/
noncomputable def bivariateSurvival (p : PMF (Fin 2 → ℕ)) (k₁ k₂ : ℕ) : ℝ :=
  ∑' m : Fin 2 → ℕ, if k₁ ≤ m 0 ∧ k₂ ≤ m 1 then (p m).toReal else 0

theorem bivariateSurvival_def (p : PMF (Fin 2 → ℕ)) (k₁ k₂ : ℕ) :
    bivariateSurvival p k₁ k₂ =
      ∑' m : Fin 2 → ℕ, if k₁ ≤ m 0 ∧ k₂ ≤ m 1 then (p m).toReal else 0 := rfl

private lemma summable_pmf_toReal_local (p : PMF (Fin 2 → ℕ)) :
    Summable (fun m : Fin 2 → ℕ ↦ (p m).toReal) := by
  have h1 : HasSum (fun m : Fin 2 → ℕ ↦ (p m).toNNReal) 1 := by
    rw [← ENNReal.hasSum_coe]
    simpa [ENNReal.coe_toNNReal (p.apply_ne_top _)] using p.hasSum_coe_one
  exact (NNReal.hasSum_coe.mpr h1).summable

private lemma summable_bivariateSurvival_term (p : PMF (Fin 2 → ℕ)) (a b : ℕ) :
    Summable (fun m : Fin 2 → ℕ ↦ if a ≤ m 0 ∧ b ≤ m 1 then (p m).toReal else 0) :=
  (summable_pmf_toReal_local p).of_nonneg_of_le
    (fun m ↦ by split_ifs <;> positivity)
    (fun m ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])

/-- Remark `\label{rem:survival-to-pmf}` (`\eqref{eq:pmf-from-survival}`):
for any `p : PMF (Fin 2 → ℕ)`, the joint pmf is recovered from the joint survival function via
the mixed finite difference
$p(k_1, k_2) = S(k_1, k_2) - S(k_1 + 1, k_2) - S(k_1, k_2 + 1) + S(k_1 + 1, k_2 + 1)$. -/
theorem pmf_eq_survival_diff (p : PMF (Fin 2 → ℕ)) (k₁ k₂ : ℕ) :
    (p ![k₁, k₂]).toReal =
      bivariateSurvival p k₁ k₂ - bivariateSurvival p (k₁ + 1) k₂ -
        bivariateSurvival p k₁ (k₂ + 1) + bivariateSurvival p (k₁ + 1) (k₂ + 1) := by
  let hs := summable_bivariateSurvival_term p
  rw [bivariateSurvival_def, bivariateSurvival_def, bivariateSurvival_def, bivariateSurvival_def,
    ← (hs k₁ k₂).tsum_sub (hs (k₁ + 1) k₂),
    ← ((hs k₁ k₂).sub (hs (k₁ + 1) k₂)).tsum_sub (hs k₁ (k₂ + 1)),
    ← (((hs k₁ k₂).sub (hs (k₁ + 1) k₂)).sub (hs k₁ (k₂ + 1))).tsum_add (hs (k₁ + 1) (k₂ + 1))]
  have hsingle : ∀ m : Fin 2 → ℕ,
      (if k₁ ≤ m 0 ∧ k₂ ≤ m 1 then (p m).toReal else 0) -
        (if k₁ + 1 ≤ m 0 ∧ k₂ ≤ m 1 then (p m).toReal else 0) -
        (if k₁ ≤ m 0 ∧ k₂ + 1 ≤ m 1 then (p m).toReal else 0) +
        (if k₁ + 1 ≤ m 0 ∧ k₂ + 1 ≤ m 1 then (p m).toReal else 0) =
      if m = ![k₁, k₂] then (p m).toReal else 0 := by
    intro m
    by_cases hm : m = ![k₁, k₂]
    · subst hm; simp
    · have hneq : ¬ (m 0 = k₁ ∧ m 1 = k₂) := by
        intro ⟨h0, h1⟩
        exact hm (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      rw [ite_eq_right hm]
      by_cases h0 : k₁ ≤ m 0 <;> by_cases h1 : k₂ ≤ m 1
      · have hor : k₁ + 1 ≤ m 0 ∨ k₂ + 1 ≤ m 1 := by omega
        rcases hor with h0' | h1'
        · by_cases h1'' : k₂ + 1 ≤ m 1
          · simp [h0, h1, h0', h1'']
          · simp [h0, h1, h0', h1'']
        · by_cases h0'' : k₁ + 1 ≤ m 0
          · simp [h0, h1, h0'', h1']
          · simp [h0, h1, h0'', h1']
      · simp [h0, h1, show ¬ (k₂ + 1 ≤ m 1) by omega]
      · simp [h0, h1, show ¬ (k₁ + 1 ≤ m 0) by omega]
      · simp [h0, h1, show ¬ (k₁ + 1 ≤ m 0) by omega, show ¬ (k₂ + 1 ≤ m 1) by omega]
  simp_rw [hsingle, tsum_ite_eq]

/-- Bivariate discrete Weibull joint survival function (`\label{def:bdw}`):
$S(k_1, k_2) = q_1^{k_1^{\beta_1}} q_2^{k_2^{\beta_2}} \theta^{k_1^{\beta_1} k_2^{\beta_2}}$
for $q_1, q_2 \in (0, 1)$, $\beta_1, \beta_2 > 0$, $\theta \in (0, 1]$. -/
noncomputable def bdwSurvival (q₁ q₂ beta₁ beta₂ theta : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  q₁ ^ ((k₁ : ℝ) ^ beta₁) * q₂ ^ ((k₂ : ℝ) ^ beta₂) *
    theta ^ ((k₁ : ℝ) ^ beta₁ * (k₂ : ℝ) ^ beta₂)

theorem bdwSurvival_def (q₁ q₂ beta₁ beta₂ theta : ℝ) (k₁ k₂ : ℕ) :
    bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ k₂ =
      q₁ ^ ((k₁ : ℝ) ^ beta₁) * q₂ ^ ((k₂ : ℝ) ^ beta₂) *
        theta ^ ((k₁ : ℝ) ^ beta₁ * (k₂ : ℝ) ^ beta₂) := rfl

theorem bdwSurvival_zero_zero (q₁ q₂ : ℝ) {beta₁ beta₂ : ℝ} (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂)
    (theta : ℝ) :
    bdwSurvival q₁ q₂ beta₁ beta₂ theta 0 0 = 1 := by
  simp [bdwSurvival_def, Real.zero_rpow hb₁.ne', Real.zero_rpow hb₂.ne']

@[simp]
theorem bdwSurvival_right_zero (q₁ q₂ : ℝ) {beta₁ beta₂ : ℝ} (hb₂ : 0 < beta₂)
    (theta : ℝ) (k₁ : ℕ) :
    bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ 0 = q₁ ^ ((k₁ : ℝ) ^ beta₁) := by
  simp [bdwSurvival_def, Real.zero_rpow hb₂.ne']

@[simp]
theorem bdwSurvival_left_zero (q₁ q₂ : ℝ) {beta₁ beta₂ : ℝ} (hb₁ : 0 < beta₁)
    (theta : ℝ) (k₂ : ℕ) :
    bdwSurvival q₁ q₂ beta₁ beta₂ theta 0 k₂ = q₂ ^ ((k₂ : ℝ) ^ beta₂) := by
  simp [bdwSurvival_def, Real.zero_rpow hb₁.ne']

/-- Mixed-difference bivariate discrete Weibull pmf formula (`\label{def:bdw}`,
`\eqref{eq:pmf-from-survival}`). -/
noncomputable def bdwPMFCandidate (q₁ q₂ beta₁ beta₂ theta : ℝ) (k : Fin 2 → ℕ) : ℝ :=
  bdwSurvival q₁ q₂ beta₁ beta₂ theta (k 0) (k 1) -
    bdwSurvival q₁ q₂ beta₁ beta₂ theta (k 0 + 1) (k 1) -
    bdwSurvival q₁ q₂ beta₁ beta₂ theta (k 0) (k 1 + 1) +
    bdwSurvival q₁ q₂ beta₁ beta₂ theta (k 0 + 1) (k 1 + 1)

theorem bdwPMFCandidate_zero_zero (q₁ q₂ : ℝ) {beta₁ beta₂ : ℝ} (hb₁ : 0 < beta₁)
    (hb₂ : 0 < beta₂) (theta : ℝ) :
    bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![0, 0] =
      1 - q₁ - q₂ + q₁ * q₂ * theta := by
  simp [bdwPMFCandidate, bdwSurvival_def, Real.zero_rpow hb₁.ne', Real.zero_rpow hb₂.ne']

/-- Remark `\label{rem:bdw-admissibility}`:
`bdwPMFCandidate` at `(0, 0)` is nonnegative iff $\theta \ge (q_1 + q_2 - 1)/(q_1 q_2)$. -/
theorem bdwPMFCandidate_zero_zero_nonneg_iff {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    {beta₁ beta₂ : ℝ} (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (theta : ℝ) :
    0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![0, 0] ↔
      (q₁ + q₂ - 1) / (q₁ * q₂) ≤ theta := by
  rw [bdwPMFCandidate_zero_zero q₁ q₂ hb₁ hb₂ theta]
  have hq : 0 < q₁ * q₂ := mul_pos hq₁ hq₂
  rw [div_le_iff₀ hq]
  constructor <;> intro h <;> linarith

/-- When $\beta_1 = \beta_2 = 1$, `p(0, 0) ≥ 0` implies `bdwPMFCandidate` is nonnegative
at every multi-index `k : Fin 2 → ℕ` (covering the alternating-renewal numerical models in
Section `\label{subsec:alt-renewal}`). -/
theorem bdwPMFCandidate_nonneg_of_beta_one {q₁ q₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (hadm : (q₁ + q₂ - 1) / (q₁ * q₂) ≤ theta) (k : Fin 2 → ℕ) :
    0 ≤ bdwPMFCandidate q₁ q₂ 1 1 theta k := by
  unfold bdwPMFCandidate bdwSurvival
  simp only [Real.rpow_one]
  set k₁ := k 0
  set k₂ := k 1
  have h1 : q₁ ^ ((k₁ + 1 : ℕ) : ℝ) = q₁ ^ (k₁ : ℝ) * q₁ := by
    push_cast; rw [Real.rpow_add hq₁0, Real.rpow_one]
  have h2 : q₂ ^ ((k₂ + 1 : ℕ) : ℝ) = q₂ ^ (k₂ : ℝ) * q₂ := by
    push_cast; rw [Real.rpow_add hq₂0, Real.rpow_one]
  have h3 : theta ^ (((k₁ + 1 : ℕ) : ℝ) * (k₂ : ℝ)) =
      theta ^ ((k₁ : ℝ) * (k₂ : ℝ)) * theta ^ (k₂ : ℝ) := by
    push_cast; rw [add_mul, one_mul, Real.rpow_add ht0]
  have h4 : theta ^ ((k₁ : ℝ) * ((k₂ + 1 : ℕ) : ℝ)) =
      theta ^ ((k₁ : ℝ) * (k₂ : ℝ)) * theta ^ (k₁ : ℝ) := by
    push_cast; rw [mul_add, mul_one, Real.rpow_add ht0]
  have h5 : theta ^ (((k₁ + 1 : ℕ) : ℝ) * ((k₂ + 1 : ℕ) : ℝ)) =
      theta ^ ((k₁ : ℝ) * (k₂ : ℝ)) * theta ^ (k₁ : ℝ) * theta ^ (k₂ : ℝ) * theta := by
    push_cast
    have hexp : (k₁ + 1 : ℝ) * (k₂ + 1 : ℝ) =
        (k₁ : ℝ) * (k₂ : ℝ) + (k₁ : ℝ) + (k₂ : ℝ) + 1 := by ring
    rw [hexp, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one]
  rw [h1, h2, h3, h4, h5]
  have hfac :
      q₁ ^ (k₁ : ℝ) * q₂ ^ (k₂ : ℝ) * theta ^ ((k₁ : ℝ) * (k₂ : ℝ)) -
        q₁ ^ (k₁ : ℝ) * q₁ * q₂ ^ (k₂ : ℝ) * (theta ^ ((k₁ : ℝ) * (k₂ : ℝ)) * theta ^ (k₂ : ℝ)) -
        q₁ ^ (k₁ : ℝ) * (q₂ ^ (k₂ : ℝ) * q₂) * (theta ^ ((k₁ : ℝ) * (k₂ : ℝ)) * theta ^ (k₁ : ℝ)) +
        q₁ ^ (k₁ : ℝ) * q₁ * (q₂ ^ (k₂ : ℝ) * q₂) *
          (theta ^ ((k₁ : ℝ) * (k₂ : ℝ)) * theta ^ (k₁ : ℝ) * theta ^ (k₂ : ℝ) * theta) =
      (q₁ ^ (k₁ : ℝ) * q₂ ^ (k₂ : ℝ) * theta ^ ((k₁ : ℝ) * (k₂ : ℝ))) *
        (1 - q₁ * theta ^ (k₂ : ℝ) - q₂ * theta ^ (k₁ : ℝ) +
          (q₁ * theta ^ (k₂ : ℝ)) * (q₂ * theta ^ (k₁ : ℝ)) * theta) := by ring
  rw [hfac]
  refine mul_nonneg (by positivity) ?_
  set a := q₁ * theta ^ (k₂ : ℝ)
  set b := q₂ * theta ^ (k₁ : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha_le : a ≤ q₁ :=
    mul_le_of_le_one_right hq₁0.le (Real.rpow_le_one ht0.le ht1 (Nat.cast_nonneg _))
  have hb_le : b ≤ q₂ :=
    mul_le_of_le_one_right hq₂0.le (Real.rpow_le_one ht0.le ht1 (Nat.cast_nonneg _))
  have hadm' : 0 ≤ 1 - q₁ - q₂ + q₁ * q₂ * theta := by
    rw [div_le_iff₀ (mul_pos hq₁0 hq₂0)] at hadm
    linarith
  have hdiff : (1 - a - b + a * b * theta) - (1 - q₁ - q₂ + q₁ * q₂ * theta) =
      (q₁ - a) * (1 - b * theta) + (q₂ - b) * (1 - q₁ * theta) := by ring
  have h1bt : 0 ≤ 1 - b * theta := by nlinarith [mul_le_mul_of_nonneg_right hb_le ht0.le]
  have h1qt : 0 ≤ 1 - q₁ * theta := by nlinarith
  have hdiff_nn : 0 ≤ (q₁ - a) * (1 - b * theta) + (q₂ - b) * (1 - q₁ * theta) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ha_le) h1bt) (mul_nonneg (sub_nonneg.mpr hb_le) h1qt)
  linarith

private lemma one_le_succ_rpow_sub {beta : ℝ} (hb : 1 ≤ beta) (k : ℕ) :
    1 ≤ ((k + 1 : ℕ) : ℝ) ^ beta - (k : ℝ) ^ beta := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp [Real.zero_rpow (by linarith : beta ≠ 0)]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    have hk0 : (0 : ℝ) < k := by linarith
    have hpow_ge : (1 : ℝ) ≤ (k : ℝ) ^ (beta - 1) := Real.one_le_rpow hk1 (by linarith)
    have hpow_le : (k : ℝ) ^ (beta - 1) ≤ ((k : ℝ) + 1) ^ (beta - 1) :=
      Real.rpow_le_rpow hk0.le (by linarith) (by linarith)
    have hmul : ((k : ℝ) + 1) * (k : ℝ) ^ (beta - 1) ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (beta - 1) :=
      mul_le_mul_of_nonneg_left hpow_le (by linarith)
    have hLHS : ((k : ℝ) + 1) * (k : ℝ) ^ (beta - 1) = (k : ℝ) ^ beta + (k : ℝ) ^ (beta - 1) := by
      have hkpow : (k : ℝ) * (k : ℝ) ^ (beta - 1) = (k : ℝ) ^ beta := by
        calc (k : ℝ) * (k : ℝ) ^ (beta - 1)
            = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (beta - 1) := by rw [Real.rpow_one]
          _ = (k : ℝ) ^ (1 + (beta - 1)) := (Real.rpow_add hk0 1 (beta - 1)).symm
          _ = (k : ℝ) ^ beta := by ring_nf
      linarith [show ((k : ℝ) + 1) * (k : ℝ) ^ (beta - 1) =
        (k : ℝ) * (k : ℝ) ^ (beta - 1) + (k : ℝ) ^ (beta - 1) by ring]
    have hRHS : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (beta - 1) = ((k + 1 : ℕ) : ℝ) ^ beta := by
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      calc ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (beta - 1)
          = ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (beta - 1) := by rw [Real.rpow_one]
        _ = ((k : ℝ) + 1) ^ (1 + (beta - 1)) := (Real.rpow_add hk1pos 1 (beta - 1)).symm
        _ = ((k + 1 : ℕ) : ℝ) ^ beta := by push_cast; ring_nf
    linarith

/-- Whenever `q₁ + q₂ ≤ 1`, `beta₁, beta₂ ≥ 1`, and `theta ∈ (0, 1]`, `bdwPMFCandidate` is
nonnegative everywhere (covering the warranty parameters `q₁ = 0.2, q₂ = 0.3, θ = 0.7, β = (1, 2)`
of Section `\label{subsec:warranty}`). -/
theorem bdwPMFCandidate_nonneg_of_sum_le_one {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hsum : q₁ + q₂ ≤ 1) (hb₁ : 1 ≤ beta₁) (hb₂ : 1 ≤ beta₂)
    (ht0 : 0 < theta) (ht1 : theta ≤ 1) (k : Fin 2 → ℕ) :
    0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k := by
  unfold bdwPMFCandidate bdwSurvival
  set x₁ : ℝ := (k 0 : ℝ) ^ beta₁
  set y₁ : ℝ := ((k 0 + 1 : ℕ) : ℝ) ^ beta₁
  set x₂ : ℝ := (k 1 : ℝ) ^ beta₂
  set y₂ : ℝ := ((k 1 + 1 : ℕ) : ℝ) ^ beta₂
  have hxy₁ : x₁ ≤ y₁ := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
    exact_mod_cast Nat.le_succ (k 0)
  have hxy₂ : x₂ ≤ y₂ := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
    exact_mod_cast Nat.le_succ (k 1)
  have hx₁0 : 0 ≤ x₁ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx₂0 : 0 ≤ x₂ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA : q₁ ^ y₁ * theta ^ (y₁ * x₂) ≤ q₁ ^ x₁ * theta ^ (x₁ * x₂) * q₁ := by
    have hdx₁ : 1 ≤ y₁ - x₁ := one_le_succ_rpow_sub hb₁ (k 0)
    have hqpow : q₁ ^ y₁ ≤ q₁ ^ x₁ * q₁ := by
      have h1x : x₁ + 1 ≤ y₁ := by linarith
      calc q₁ ^ y₁ ≤ q₁ ^ (x₁ + 1) := Real.rpow_le_rpow_of_exponent_ge hq₁0 hq₁1.le h1x
        _ = q₁ ^ x₁ * q₁ := by rw [Real.rpow_add hq₁0, Real.rpow_one]
    have htpow : theta ^ (y₁ * x₂) ≤ theta ^ (x₁ * x₂) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (mul_le_mul_of_nonneg_right hxy₁ hx₂0)
    calc q₁ ^ y₁ * theta ^ (y₁ * x₂)
        ≤ (q₁ ^ x₁ * q₁) * theta ^ (x₁ * x₂) :=
          mul_le_mul hqpow htpow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = q₁ ^ x₁ * theta ^ (x₁ * x₂) * q₁ := by ring
  have hB : q₂ ^ y₂ * theta ^ (x₁ * y₂) ≤ q₂ ^ x₂ * theta ^ (x₁ * x₂) * q₂ := by
    have hdx₂ : 1 ≤ y₂ - x₂ := one_le_succ_rpow_sub hb₂ (k 1)
    have hqpow : q₂ ^ y₂ ≤ q₂ ^ x₂ * q₂ := by
      have h1x : x₂ + 1 ≤ y₂ := by linarith
      calc q₂ ^ y₂ ≤ q₂ ^ (x₂ + 1) := Real.rpow_le_rpow_of_exponent_ge hq₂0 hq₂1.le h1x
        _ = q₂ ^ x₂ * q₂ := by rw [Real.rpow_add hq₂0, Real.rpow_one]
    have htpow : theta ^ (x₁ * y₂) ≤ theta ^ (x₁ * x₂) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (mul_le_mul_of_nonneg_left hxy₂ hx₁0)
    calc q₂ ^ y₂ * theta ^ (x₁ * y₂)
        ≤ (q₂ ^ x₂ * q₂) * theta ^ (x₁ * x₂) :=
          mul_le_mul hqpow htpow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = q₂ ^ x₂ * theta ^ (x₁ * x₂) * q₂ := by ring
  have hS11 : 0 ≤ q₁ ^ y₁ * q₂ ^ y₂ * theta ^ (y₁ * y₂) := by positivity
  have hS10_le : q₁ ^ y₁ * q₂ ^ x₂ * theta ^ (y₁ * x₂) ≤
      (q₁ ^ x₁ * q₂ ^ x₂ * theta ^ (x₁ * x₂)) * q₁ := by
    calc q₁ ^ y₁ * q₂ ^ x₂ * theta ^ (y₁ * x₂)
        = q₂ ^ x₂ * (q₁ ^ y₁ * theta ^ (y₁ * x₂)) := by ring
      _ ≤ q₂ ^ x₂ * (q₁ ^ x₁ * theta ^ (x₁ * x₂) * q₁) :=
          mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hq₂0.le _)
      _ = (q₁ ^ x₁ * q₂ ^ x₂ * theta ^ (x₁ * x₂)) * q₁ := by ring
  have hS01_le : q₁ ^ x₁ * q₂ ^ y₂ * theta ^ (x₁ * y₂) ≤
      (q₁ ^ x₁ * q₂ ^ x₂ * theta ^ (x₁ * x₂)) * q₂ := by
    calc q₁ ^ x₁ * q₂ ^ y₂ * theta ^ (x₁ * y₂)
        = q₁ ^ x₁ * (q₂ ^ y₂ * theta ^ (x₁ * y₂)) := by ring
      _ ≤ q₁ ^ x₁ * (q₂ ^ x₂ * theta ^ (x₁ * x₂) * q₂) :=
          mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hq₁0.le _)
      _ = (q₁ ^ x₁ * q₂ ^ x₂ * theta ^ (x₁ * x₂)) * q₂ := by ring
  have hbase : 0 ≤ (q₁ ^ x₁ * q₂ ^ x₂ * theta ^ (x₁ * x₂)) * (1 - q₁ - q₂) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

private lemma tendsto_bdwSurvival_row_zero {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (_hb₂ : 0 < beta₂) (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (k₂ : ℕ) :
    Tendsto (fun K₁ : ℕ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta K₁ k₂) atTop (𝓝 0) := by
  have hle : ∀ K₁ : ℕ, 0 ≤ bdwSurvival q₁ q₂ beta₁ beta₂ theta K₁ k₂ ∧
      bdwSurvival q₁ q₂ beta₁ beta₂ theta K₁ k₂ ≤ q₁ ^ ((K₁ : ℝ) ^ beta₁) := fun K₁ ↦ by
    unfold bdwSurvival
    refine ⟨by positivity, ?_⟩
    have hq2 : q₂ ^ ((k₂ : ℝ) ^ beta₂) ≤ 1 :=
      Real.rpow_le_one hq₂0.le hq₂1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hth : theta ^ ((K₁ : ℝ) ^ beta₁ * (k₂ : ℝ) ^ beta₂) ≤ 1 :=
      Real.rpow_le_one ht0.le ht1 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    calc q₁ ^ ((K₁ : ℝ) ^ beta₁) * q₂ ^ ((k₂ : ℝ) ^ beta₂) *
          theta ^ ((K₁ : ℝ) ^ beta₁ * (k₂ : ℝ) ^ beta₂)
        ≤ q₁ ^ ((K₁ : ℝ) ^ beta₁) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq2 (Real.rpow_nonneg hq₁0.le _)) hth
            (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = q₁ ^ ((K₁ : ℝ) ^ beta₁) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun K₁ ↦ (hle K₁).1) (fun K₁ ↦ (hle K₁).2)
  have hexp : Tendsto (fun K₁ : ℕ ↦ (K₁ : ℝ) ^ beta₁) atTop atTop :=
    (tendsto_rpow_atTop hb₁).comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun t : ℝ ↦ q₁ ^ t) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one q₁ (by linarith) hq₁1
  exact hpow.comp hexp

private lemma tendsto_bdwSurvival_col_zero {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (_hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (k₁ : ℕ) :
    Tendsto (fun K₂ : ℕ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ K₂) atTop (𝓝 0) := by
  have hle : ∀ K₂ : ℕ, 0 ≤ bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ K₂ ∧
      bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ K₂ ≤ q₂ ^ ((K₂ : ℝ) ^ beta₂) := fun K₂ ↦ by
    unfold bdwSurvival
    refine ⟨by positivity, ?_⟩
    have hq1 : q₁ ^ ((k₁ : ℝ) ^ beta₁) ≤ 1 :=
      Real.rpow_le_one hq₁0.le hq₁1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hth : theta ^ ((k₁ : ℝ) ^ beta₁ * (K₂ : ℝ) ^ beta₂) ≤ 1 :=
      Real.rpow_le_one ht0.le ht1 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    calc q₁ ^ ((k₁ : ℝ) ^ beta₁) * q₂ ^ ((K₂ : ℝ) ^ beta₂) *
          theta ^ ((k₁ : ℝ) ^ beta₁ * (K₂ : ℝ) ^ beta₂)
        ≤ 1 * q₂ ^ ((K₂ : ℝ) ^ beta₂) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hq1 (Real.rpow_nonneg hq₂0.le _)) hth
            (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = q₂ ^ ((K₂ : ℝ) ^ beta₂) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun K₂ ↦ (hle K₂).1) (fun K₂ ↦ (hle K₂).2)
  have hexp : Tendsto (fun K₂ : ℕ ↦ (K₂ : ℝ) ^ beta₂) atTop atTop :=
    (tendsto_rpow_atTop hb₂).comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun t : ℝ ↦ q₂ ^ t) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one q₂ (by linarith) hq₂1
  exact hpow.comp hexp

private lemma sum_Ico_sub' (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := Finset.sum_range_sub' (fun k ↦ f (a + k)) (b - a)
  simpa [Nat.add_assoc, Nat.add_sub_of_le hab] using h

private lemma sum_bdwPMFCandidate_Ico (q₁ q₂ beta₁ beta₂ theta : ℝ)
    {k₁ K₁ k₂ K₂ : ℕ} (hk₁ : k₁ ≤ K₁) (hk₂ : k₂ ≤ K₂) :
    ∑ m₁ ∈ Finset.Ico k₁ K₁, ∑ m₂ ∈ Finset.Ico k₂ K₂,
        bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![m₁, m₂] =
      bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ k₂ -
        bdwSurvival q₁ q₂ beta₁ beta₂ theta K₁ k₂ -
        bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ K₂ +
        bdwSurvival q₁ q₂ beta₁ beta₂ theta K₁ K₂ := by
  have hinner : ∀ m₁ : ℕ,
      ∑ m₂ ∈ Finset.Ico k₂ K₂, bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![m₁, m₂] =
        (bdwSurvival q₁ q₂ beta₁ beta₂ theta m₁ k₂ -
          bdwSurvival q₁ q₂ beta₁ beta₂ theta (m₁ + 1) k₂) -
        (bdwSurvival q₁ q₂ beta₁ beta₂ theta m₁ K₂ -
          bdwSurvival q₁ q₂ beta₁ beta₂ theta (m₁ + 1) K₂) := fun m₁ ↦ by
    have hterm : ∀ m₂ : ℕ, bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![m₁, m₂] =
        (bdwSurvival q₁ q₂ beta₁ beta₂ theta m₁ m₂ -
          bdwSurvival q₁ q₂ beta₁ beta₂ theta m₁ (m₂ + 1)) -
        (bdwSurvival q₁ q₂ beta₁ beta₂ theta (m₁ + 1) m₂ -
          bdwSurvival q₁ q₂ beta₁ beta₂ theta (m₁ + 1) (m₂ + 1)) := fun m₂ ↦ by
      simp only [bdwPMFCandidate, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib,
      sum_Ico_sub' (fun m₂ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta m₁ m₂) hk₂,
      sum_Ico_sub' (fun m₂ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta (m₁ + 1) m₂) hk₂]
    ring
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib,
    sum_Ico_sub' (fun m₁ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta m₁ k₂) hk₁,
    sum_Ico_sub' (fun m₁ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta m₁ K₂) hk₁]
  ring

private lemma sum_bdwPMFCandidate_rect (q₁ q₂ : ℝ) {beta₁ beta₂ : ℝ}
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (theta : ℝ) (K₁ K₂ : ℕ) :
    ∑ k₁ ∈ Finset.range K₁, ∑ k₂ ∈ Finset.range K₂,
        bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![k₁, k₂] =
      1 - bdwSurvival q₁ q₂ beta₁ beta₂ theta K₁ 0 -
        bdwSurvival q₁ q₂ beta₁ beta₂ theta 0 K₂ +
        bdwSurvival q₁ q₂ beta₁ beta₂ theta K₁ K₂ := by
  simp only [← Nat.Ico_zero_eq_range]
  rw [sum_bdwPMFCandidate_Ico q₁ q₂ beta₁ beta₂ theta (Nat.zero_le K₁) (Nat.zero_le K₂),
    bdwSurvival_zero_zero q₁ q₂ hb₁ hb₂ theta]


/-- Whenever `bdwPMFCandidate` is nonnegative everywhere and $q_1, q_2 \in (0, 1)$, $\beta_u > 0$,
$\theta \in (0, 1]$, it sums unconditionally to `1` over $\mathbb{N}^2$ (`\label{def:bdw}`). -/
theorem hasSum_bdwPMFCandidate {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (hnn : ∀ k : Fin 2 → ℕ, 0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k) :
    HasSum (bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta) 1 := by
  let e : (ℕ × ℕ) ≃ (Fin 2 → ℕ) :=
    ⟨fun p ↦ ![p.1, p.2], fun k ↦ (k 0, k 1),
      fun ⟨_, _⟩ ↦ rfl, fun k ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [← e.hasSum_iff]
  have hdiag : Tendsto (fun K : ℕ ↦ ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
      bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![k₁, k₂]) atTop (𝓝 1) := by
    have hform : ∀ K : ℕ, (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
        bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![k₁, k₂]) =
        1 - bdwSurvival q₁ q₂ beta₁ beta₂ theta K 0 -
          bdwSurvival q₁ q₂ beta₁ beta₂ theta 0 K +
          bdwSurvival q₁ q₂ beta₁ beta₂ theta K K := fun K ↦
      sum_bdwPMFCandidate_rect q₁ q₂ hb₁ hb₂ theta K K
    simp_rw [hform]
    have h1 : Tendsto (fun K : ℕ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta K 0) atTop (𝓝 0) :=
      tendsto_bdwSurvival_row_zero hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 0
    have h2 : Tendsto (fun K : ℕ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta 0 K) atTop (𝓝 0) :=
      tendsto_bdwSurvival_col_zero hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 0
    have h3 : Tendsto (fun K : ℕ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta K K) atTop (𝓝 0) := by
      have hle : ∀ K : ℕ, 0 ≤ bdwSurvival q₁ q₂ beta₁ beta₂ theta K K ∧
          bdwSurvival q₁ q₂ beta₁ beta₂ theta K K ≤
            bdwSurvival q₁ q₂ beta₁ beta₂ theta K 0 := fun K ↦ by
        refine ⟨by unfold bdwSurvival; positivity, ?_⟩
        rw [bdwSurvival_right_zero q₁ q₂ hb₂]
        unfold bdwSurvival
        have hq2 : q₂ ^ ((K : ℝ) ^ beta₂) ≤ 1 :=
          Real.rpow_le_one hq₂0.le hq₂1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hth : theta ^ ((K : ℝ) ^ beta₁ * (K : ℝ) ^ beta₂) ≤ 1 :=
          Real.rpow_le_one ht0.le ht1 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        calc q₁ ^ ((K : ℝ) ^ beta₁) * q₂ ^ ((K : ℝ) ^ beta₂) *
              theta ^ ((K : ℝ) ^ beta₁ * (K : ℝ) ^ beta₂)
            ≤ q₁ ^ ((K : ℝ) ^ beta₁) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hq2 (Real.rpow_nonneg hq₁0.le _)) hth
                (Real.rpow_nonneg ht0.le _) (by positivity)
          _ = q₁ ^ ((K : ℝ) ^ beta₁) := by ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun K ↦ (hle K).1) (fun K ↦ (hle K).2)
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2).add h3
  have hprod_eq : ∀ K : ℕ,
      (∑ p ∈ Finset.range K ×ˢ Finset.range K,
          bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p)) =
        ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![k₁, k₂] := fun K ↦
    Finset.sum_product (Finset.range K) (Finset.range K)
      (fun p ↦ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p))
  have hnonneg : ∀ p : ℕ × ℕ, 0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p) := fun p ↦ hnn (e p)
  have hsum_le_one : ∀ s : Finset (ℕ × ℕ),
      ∑ p ∈ s, bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p) ≤ 1 := by
    intro s
    let K := s.sup (fun p ↦ max p.1 p.2) + 1
    have hsub : s ⊆ Finset.range K ×ˢ Finset.range K := fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hle := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hp
      omega
    calc ∑ p ∈ s, bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p)
        ≤ ∑ p ∈ Finset.range K ×ˢ Finset.range K,
            bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hnonneg p
      _ = ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
            bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![k₁, k₂] := hprod_eq K
      _ = 1 - bdwSurvival q₁ q₂ beta₁ beta₂ theta K 0 -
            bdwSurvival q₁ q₂ beta₁ beta₂ theta 0 K +
            bdwSurvival q₁ q₂ beta₁ beta₂ theta K K :=
          sum_bdwPMFCandidate_rect q₁ q₂ hb₁ hb₂ theta K K
      _ ≤ 1 := by
          have hrow_ge : bdwSurvival q₁ q₂ beta₁ beta₂ theta K K ≤
              bdwSurvival q₁ q₂ beta₁ beta₂ theta K 0 := by
            rw [bdwSurvival_right_zero q₁ q₂ hb₂]
            unfold bdwSurvival
            have hq2 : q₂ ^ ((K : ℝ) ^ beta₂) ≤ 1 :=
              Real.rpow_le_one hq₂0.le hq₂1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            have hth : theta ^ ((K : ℝ) ^ beta₁ * (K : ℝ) ^ beta₂) ≤ 1 :=
              Real.rpow_le_one ht0.le ht1 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            calc q₁ ^ ((K : ℝ) ^ beta₁) * q₂ ^ ((K : ℝ) ^ beta₂) *
                  theta ^ ((K : ℝ) ^ beta₁ * (K : ℝ) ^ beta₂)
                ≤ q₁ ^ ((K : ℝ) ^ beta₁) * 1 * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hq2 (Real.rpow_nonneg hq₁0.le _)) hth
                    (Real.rpow_nonneg ht0.le _) (by positivity)
              _ = q₁ ^ ((K : ℝ) ^ beta₁) := by ring
          have h0K_nn : 0 ≤ bdwSurvival q₁ q₂ beta₁ beta₂ theta 0 K := by
            unfold bdwSurvival; positivity
          linarith
  have hs_sum : Summable (fun p : ℕ × ℕ ↦ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p)) :=
    summable_of_sum_le hnonneg hsum_le_one
  have htsum_le : ∑' p : ℕ × ℕ, bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p) ≤ 1 :=
    hs_sum.tsum_le_of_sum_le hsum_le_one
  have hle_tsum : ∀ K : ℕ,
      (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
        bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![k₁, k₂]) ≤
      ∑' p : ℕ × ℕ, bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p) := fun K ↦ by
    rw [← hprod_eq K]
    exact hs_sum.sum_le_tsum (Finset.range K ×ˢ Finset.range K) fun p _ ↦ hnonneg p
  have hone_le : 1 ≤ ∑' p : ℕ × ℕ, bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p) :=
    le_of_tendsto_of_tendsto hdiag tendsto_const_nhds (Eventually.of_forall hle_tsum)
  have hlim_eq : ∑' p : ℕ × ℕ, bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta (e p) = 1 :=
    le_antisymm htsum_le hone_le
  exact hlim_eq ▸ hs_sum.hasSum

/-- Certified `PMF (Fin 2 → ℕ)` for the bivariate discrete Weibull distribution (`\label{def:bdw}`)
given any admissible parameter tuple with pointwise nonnegative pmf. -/
noncomputable def bdwPMF {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (hnn : ∀ k : Fin 2 → ℕ, 0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k) :
    PMF (Fin 2 → ℕ) :=
  ⟨fun k ↦ ENNReal.ofReal (bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k), by
    have hsum := hasSum_bdwPMFCandidate hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn
    have hnn_sum : HasSum (fun k ↦ (⟨bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k, hnn k⟩ : ℝ≥0))
        1 := NNReal.hasSum_coe.mp hsum
    have henn := ENNReal.hasSum_coe.mpr hnn_sum
    refine henn.congr_fun fun k ↦ ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (hnn k)]
    rfl⟩

@[simp]
theorem bdwPMF_apply {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (hnn : ∀ k : Fin 2 → ℕ, 0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k)
    (k : Fin 2 → ℕ) :
    bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn k =
      ENNReal.ofReal (bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k) := rfl

theorem bdwPMF_toReal {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (hnn : ∀ k : Fin 2 → ℕ, 0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k)
    (k : Fin 2 → ℕ) :
    (bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn k).toReal =
      bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k :=
  ENNReal.toReal_ofReal (hnn k)

/-- Joint survival consistency of `bdwPMF` (`\label{def:bdw}`):
`bivariateSurvival (bdwPMF ...) k₁ k₂ = bdwSurvival ... k₁ k₂`. -/
theorem bivariateSurvival_bdwPMF {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (hnn : ∀ k : Fin 2 → ℕ, 0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k)
    (k₁ k₂ : ℕ) :
    bivariateSurvival (bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn) k₁ k₂ =
      bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ k₂ := by
  let e : (ℕ × ℕ) ≃ (Fin 2 → ℕ) :=
    ⟨fun p ↦ ![p.1, p.2], fun k ↦ (k 0, k 1),
      fun ⟨_, _⟩ ↦ rfl, fun k ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  let f : (Fin 2 → ℕ) → ℝ := fun m ↦
    if k₁ ≤ m 0 ∧ k₂ ≤ m 1 then bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta m else 0
  have hf_nn : ∀ m : Fin 2 → ℕ, 0 ≤ f m := fun m ↦ by
    dsimp [f]; split_ifs <;> [exact hnn m; exact le_rfl]
  rw [bivariateSurvival_def]
  have htsum_eq :
      (∑' m : Fin 2 → ℕ, if k₁ ≤ m 0 ∧ k₂ ≤ m 1 then
          (bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn m).toReal else 0) =
        ∑' p : ℕ × ℕ, f (e p) := by
    have hcongr :
        (∑' m : Fin 2 → ℕ, if k₁ ≤ m 0 ∧ k₂ ≤ m 1 then
            (bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn m).toReal else 0) =
          ∑' m : Fin 2 → ℕ, f m :=
      tsum_congr fun m ↦ by simp [f, ENNReal.toReal_ofReal (hnn m)]
    rw [hcongr, ← e.tsum_eq f]
  rw [htsum_eq]
  have hs_cand : Summable (bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta) :=
    (hasSum_bdwPMFCandidate hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn).summable
  have hs_f : Summable (fun p : ℕ × ℕ ↦ f (e p)) :=
    (e.summable_iff.mpr hs_cand).of_nonneg_of_le (fun p ↦ hf_nn (e p)) fun p ↦ by
      dsimp [f]; split_ifs <;> [exact le_rfl; exact hnn (e p)]
  have hrect : ∀ N : ℕ,
      (∑ p ∈ Finset.Ico k₁ (N + k₁) ×ˢ Finset.Ico k₂ (N + k₂), f (e p)) =
        bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ k₂ -
          bdwSurvival q₁ q₂ beta₁ beta₂ theta (N + k₁) k₂ -
          bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ (N + k₂) +
          bdwSurvival q₁ q₂ beta₁ beta₂ theta (N + k₁) (N + k₂) := fun N ↦ by
    rw [Finset.sum_product]
    have hcongr : ∑ m₁ ∈ Finset.Ico k₁ (N + k₁), ∑ m₂ ∈ Finset.Ico k₂ (N + k₂),
          f (e (m₁, m₂)) =
        ∑ m₁ ∈ Finset.Ico k₁ (N + k₁), ∑ m₂ ∈ Finset.Ico k₂ (N + k₂),
          bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta ![m₁, m₂] := by
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
      rw [Finset.mem_Ico] at hm₁ hm₂
      simp [f, e, hm₁.1, hm₂.1]
    rw [hcongr]
    exact sum_bdwPMFCandidate_Ico q₁ q₂ beta₁ beta₂ theta
      (Nat.le_add_left k₁ N) (Nat.le_add_left k₂ N)
  have h1 : Tendsto (fun N : ℕ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta (N + k₁) k₂)
      atTop (𝓝 0) :=
    (tendsto_bdwSurvival_row_zero hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 k₂).comp
      (tendsto_add_atTop_nat k₁)
  have h2 : Tendsto (fun N : ℕ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ (N + k₂))
      atTop (𝓝 0) :=
    (tendsto_bdwSurvival_col_zero hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 k₁).comp
      (tendsto_add_atTop_nat k₂)
  have h3 : Tendsto (fun N : ℕ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta (N + k₁) (N + k₂))
      atTop (𝓝 0) := by
    have h0_lim : Tendsto (fun N : ℕ ↦ bdwSurvival q₁ q₂ beta₁ beta₂ theta (N + k₁) 0)
        atTop (𝓝 0) :=
      (tendsto_bdwSurvival_row_zero hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 0).comp
        (tendsto_add_atTop_nat k₁)
    have hle : ∀ N : ℕ, 0 ≤ bdwSurvival q₁ q₂ beta₁ beta₂ theta (N + k₁) (N + k₂) ∧
        bdwSurvival q₁ q₂ beta₁ beta₂ theta (N + k₁) (N + k₂) ≤
          bdwSurvival q₁ q₂ beta₁ beta₂ theta (N + k₁) 0 := fun N ↦ by
      refine ⟨by unfold bdwSurvival; positivity, ?_⟩
      rw [bdwSurvival_right_zero q₁ q₂ hb₂]
      unfold bdwSurvival
      have hq2 : q₂ ^ (((N + k₂ : ℕ) : ℝ) ^ beta₂) ≤ 1 :=
        Real.rpow_le_one hq₂0.le hq₂1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hth : theta ^ (((N + k₁ : ℕ) : ℝ) ^ beta₁ * ((N + k₂ : ℕ) : ℝ) ^ beta₂) ≤ 1 :=
        Real.rpow_le_one ht0.le ht1 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      calc q₁ ^ (((N + k₁ : ℕ) : ℝ) ^ beta₁) * q₂ ^ (((N + k₂ : ℕ) : ℝ) ^ beta₂) *
            theta ^ (((N + k₁ : ℕ) : ℝ) ^ beta₁ * ((N + k₂ : ℕ) : ℝ) ^ beta₂)
          ≤ q₁ ^ (((N + k₁ : ℕ) : ℝ) ^ beta₁) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq2 (Real.rpow_nonneg hq₁0.le _)) hth
              (Real.rpow_nonneg ht0.le _) (by positivity)
        _ = q₁ ^ (((N + k₁ : ℕ) : ℝ) ^ beta₁) := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0_lim
      (fun N ↦ (hle N).1) (fun N ↦ (hle N).2)
  have hrect_lim : Tendsto
      (fun N : ℕ ↦ ∑ p ∈ Finset.Ico k₁ (N + k₁) ×ˢ Finset.Ico k₂ (N + k₂), f (e p))
      atTop (𝓝 (bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ k₂)) := by
    simp_rw [hrect]
    simpa using
      (((tendsto_const_nhds (x := bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ k₂)).sub h1).sub h2).add
        h3
  have hle_tsum : bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ k₂ ≤ ∑' p : ℕ × ℕ, f (e p) :=
    le_of_tendsto_of_tendsto hrect_lim tendsto_const_nhds
      (Eventually.of_forall fun N ↦ hs_f.sum_le_tsum _ fun p _ ↦ hf_nn (e p))
  have htsum_le : ∑' p : ℕ × ℕ, f (e p) ≤ bdwSurvival q₁ q₂ beta₁ beta₂ theta k₁ k₂ := by
    refine hs_f.tsum_le_of_sum_le fun s ↦ ?_
    let s' := s.filter (fun p : ℕ × ℕ ↦ k₁ ≤ p.1 ∧ k₂ ≤ p.2)
    let N₀ := s'.sup (fun p ↦ max (p.1 - k₁) (p.2 - k₂)) + 1
    have hsplit : ∑ p ∈ s, f (e p) = ∑ p ∈ s', f (e p) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun p : ℕ × ℕ ↦ k₁ ≤ p.1 ∧ k₂ ≤ p.2)]
      have hzero : ∑ p ∈ s.filter (fun p : ℕ × ℕ ↦ ¬ (k₁ ≤ p.1 ∧ k₂ ≤ p.2)), f (e p) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          simp [f, e, hp.2]
      rw [hzero, add_zero]
    have hev : ∀ᶠ N in atTop,
        ∑ p ∈ s, f (e p) ≤
          ∑ p ∈ Finset.Ico k₁ (N + k₁) ×ˢ Finset.Ico k₂ (N + k₂), f (e p) := by
      refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      have hsub : s' ⊆ Finset.Ico k₁ (N + k₁) ×ˢ Finset.Ico k₂ (N + k₂) := fun p hp ↦ by
        have hp' := Finset.mem_filter.mp hp
        have hsup := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max (p.1 - k₁) (p.2 - k₂)) hp
        rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
        omega
      rw [hsplit]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hf_nn (e p)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hrect_lim hev
  exact le_antisymm htsum_le hle_tsum

private lemma discreteWeibull_cand_nonneg {q beta : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < beta) (k : ℕ) :
    0 ≤ q ^ ((k : ℝ) ^ beta) - q ^ (((k + 1 : ℕ) : ℝ) ^ beta) := by
  have hexp : (k : ℝ) ^ beta ≤ ((k + 1 : ℕ) : ℝ) ^ beta :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ k) hb.le
  exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hexp)

private lemma hasSum_discreteWeibull_cand {q beta : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < beta) :
    HasSum (fun k : ℕ ↦ q ^ ((k : ℝ) ^ beta) - q ^ (((k + 1 : ℕ) : ℝ) ^ beta)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (discreteWeibull_cand_nonneg hq0 hq1 hb)]
  have hpart : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (q ^ ((k : ℝ) ^ beta) - q ^ (((k + 1 : ℕ) : ℝ) ^ beta))) =
        1 - q ^ ((n : ℝ) ^ beta) := fun n ↦ by
    rw [Finset.sum_range_sub' (fun k : ℕ ↦ q ^ ((k : ℝ) ^ beta)) n]
    simp [Real.zero_rpow hb.ne']
  simp_rw [hpart]
  have hlim : Tendsto (fun n : ℕ ↦ q ^ ((n : ℝ) ^ beta)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1).comp
      ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

/-- Univariate Nakagawa--Osaki discrete Weibull distribution on `ℕ` (`\label{def:bdw}`):
$p(k) = q^{k^\beta} - q^{(k+1)^\beta}$ for $q \in (0, 1)$, $\beta > 0$. -/
noncomputable def discreteWeibullPMF {q beta : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < beta) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (q ^ ((k : ℝ) ^ beta) - q ^ (((k + 1 : ℕ) : ℝ) ^ beta)), by
    have hnn := discreteWeibull_cand_nonneg hq0 hq1 hb
    have hsum : HasSum (fun k : ℕ ↦
        (⟨q ^ ((k : ℝ) ^ beta) - q ^ (((k + 1 : ℕ) : ℝ) ^ beta), hnn k⟩ : ℝ≥0)) 1 :=
      NNReal.hasSum_coe.mp (hasSum_discreteWeibull_cand hq0 hq1 hb)
    refine (ENNReal.hasSum_coe.mpr hsum).congr_fun fun k ↦ ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (hnn k)]
    rfl⟩

@[simp]
theorem discreteWeibullPMF_apply {q beta : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < beta) (k : ℕ) :
    discreteWeibullPMF hq0 hq1 hb k =
      ENNReal.ofReal (q ^ ((k : ℝ) ^ beta) - q ^ (((k + 1 : ℕ) : ℝ) ^ beta)) := rfl

theorem discreteWeibullPMF_toReal {q beta : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < beta) (k : ℕ) :
    (discreteWeibullPMF hq0 hq1 hb k).toReal =
      q ^ ((k : ℝ) ^ beta) - q ^ (((k + 1 : ℕ) : ℝ) ^ beta) :=
  ENNReal.toReal_ofReal (discreteWeibull_cand_nonneg hq0 hq1 hb k)

/-- Survival tail of the univariate discrete Weibull distribution (`\label{def:bdw}`):
$\mathbb{P}(X \ge k) = q^{k^\beta}$. -/
theorem discreteWeibullPMF_survival {q beta : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < beta) (k : ℕ) :
    ∑' m : ℕ, (if k ≤ m then (discreteWeibullPMF hq0 hq1 hb m).toReal else 0) =
      q ^ ((k : ℝ) ^ beta) := by
  have hnn : ∀ m : ℕ, 0 ≤ if k ≤ m then (discreteWeibullPMF hq0 hq1 hb m).toReal else 0 :=
    fun m ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  refine HasSum.tsum_eq ?_
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn, ← tendsto_add_atTop_iff_nat k]
  have hpart : ∀ n : ℕ,
      (∑ m ∈ Finset.range (n + k),
          if k ≤ m then (discreteWeibullPMF hq0 hq1 hb m).toReal else 0) =
        q ^ ((k : ℝ) ^ beta) - q ^ (((n + k : ℕ) : ℝ) ^ beta) := fun n ↦ by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left k n)]
    have hpre : ∑ m ∈ Finset.range k,
        (if k ≤ m then (discreteWeibullPMF hq0 hq1 hb m).toReal else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm
        simp [show ¬ (k ≤ m) by omega]
    have hpost : ∑ m ∈ Finset.Ico k (n + k),
          (if k ≤ m then (discreteWeibullPMF hq0 hq1 hb m).toReal else 0) =
        ∑ m ∈ Finset.Ico k (n + k),
          (q ^ ((m : ℝ) ^ beta) - q ^ (((m + 1 : ℕ) : ℝ) ^ beta)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      split_ifs with hkm
      · exact discreteWeibullPMF_toReal hq0 hq1 hb m
      · exact absurd hm.1 hkm
    rw [hpre, zero_add, hpost]
    exact sum_Ico_sub' (fun m : ℕ ↦ q ^ ((m : ℝ) ^ beta)) (Nat.le_add_left k n)
  simp_rw [hpart]
  have hlim : Tendsto (fun n : ℕ ↦ q ^ (((n + k : ℕ) : ℝ) ^ beta)) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1).comp
      ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)).comp
      (tendsto_add_atTop_nat k)
  simpa using (tendsto_const_nhds (x := q ^ ((k : ℝ) ^ beta))).sub hlim

/-- First marginal of `bdwPMF` is univariate discrete Weibull `(q₁, β₁)` (`\label{def:bdw}`). -/
theorem map_fst_bdwPMF {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (hnn : ∀ k : Fin 2 → ℕ, 0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k) :
    (bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn).map (· 0) =
      discreteWeibullPMF hq₁0 hq₁1 hb₁ := by
  let p := bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn
  let hs := summable_bivariateSurvival_term p
  ext k₁
  change (p.map (· 0)) k₁ = discreteWeibullPMF hq₁0 hq₁1 hb₁ k₁
  rw [PMF.map_apply, discreteWeibullPMF_apply]
  have hslice_nn : ∀ m : Fin 2 → ℕ, 0 ≤ if k₁ = m 0 then (p m).toReal else 0 := fun m ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hslice_sum : Summable (fun m : Fin 2 → ℕ ↦ if k₁ = m 0 then (p m).toReal else 0) :=
    (summable_pmf_toReal_local p).of_nonneg_of_le hslice_nn fun m ↦ by
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  trans ENNReal.ofReal (∑' m : Fin 2 → ℕ, if k₁ = m 0 then (p m).toReal else 0)
  · rw [ENNReal.ofReal_tsum_of_nonneg hslice_nn hslice_sum]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : k₁ = m 0
    · simp [hm, ENNReal.ofReal_toReal (p.apply_ne_top m)]
    · simp [hm]
  · congr 1
    have hdiff : (∑' m : Fin 2 → ℕ, if k₁ = m 0 then (p m).toReal else 0) =
        bivariateSurvival p k₁ 0 - bivariateSurvival p (k₁ + 1) 0 := by
      rw [bivariateSurvival_def, bivariateSurvival_def, ← (hs k₁ 0).tsum_sub (hs (k₁ + 1) 0)]
      refine tsum_congr fun m ↦ ?_
      by_cases hm0 : k₁ = m 0
      · simp [← hm0]
      · by_cases hle : k₁ ≤ m 0
        · have hle1 : k₁ + 1 ≤ m 0 := by omega
          simp [hm0, hle, hle1]
        · have hle1 : ¬ (k₁ + 1 ≤ m 0) := by omega
          simp [hm0, hle, hle1]
    rw [hdiff, bivariateSurvival_bdwPMF, bivariateSurvival_bdwPMF,
      bdwSurvival_right_zero q₁ q₂ hb₂, bdwSurvival_right_zero q₁ q₂ hb₂]

/-- Second marginal of `bdwPMF` is univariate discrete Weibull `(q₂, β₂)` (`\label{def:bdw}`). -/
theorem map_snd_bdwPMF {q₁ q₂ beta₁ beta₂ theta : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (ht0 : 0 < theta) (ht1 : theta ≤ 1)
    (hnn : ∀ k : Fin 2 → ℕ, 0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ theta k) :
    (bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn).map (· 1) =
      discreteWeibullPMF hq₂0 hq₂1 hb₂ := by
  let p := bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ ht0 ht1 hnn
  let hs := summable_bivariateSurvival_term p
  ext k₂
  change (p.map (· 1)) k₂ = discreteWeibullPMF hq₂0 hq₂1 hb₂ k₂
  rw [PMF.map_apply, discreteWeibullPMF_apply]
  have hslice_nn : ∀ m : Fin 2 → ℕ, 0 ≤ if k₂ = m 1 then (p m).toReal else 0 := fun m ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hslice_sum : Summable (fun m : Fin 2 → ℕ ↦ if k₂ = m 1 then (p m).toReal else 0) :=
    (summable_pmf_toReal_local p).of_nonneg_of_le hslice_nn fun m ↦ by
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  trans ENNReal.ofReal (∑' m : Fin 2 → ℕ, if k₂ = m 1 then (p m).toReal else 0)
  · rw [ENNReal.ofReal_tsum_of_nonneg hslice_nn hslice_sum]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : k₂ = m 1
    · simp [hm, ENNReal.ofReal_toReal (p.apply_ne_top m)]
    · simp [hm]
  · congr 1
    have hdiff : (∑' m : Fin 2 → ℕ, if k₂ = m 1 then (p m).toReal else 0) =
        bivariateSurvival p 0 k₂ - bivariateSurvival p 0 (k₂ + 1) := by
      rw [bivariateSurvival_def, bivariateSurvival_def, ← (hs 0 k₂).tsum_sub (hs 0 (k₂ + 1))]
      refine tsum_congr fun m ↦ ?_
      by_cases hm1 : k₂ = m 1
      · simp [← hm1]
      · by_cases hle : k₂ ≤ m 1
        · have hle1 : k₂ + 1 ≤ m 1 := by omega
          simp [hm1, hle, hle1]
        · have hle1 : ¬ (k₂ + 1 ≤ m 1) := by omega
          simp [hm1, hle, hle1]
    rw [hdiff, bivariateSurvival_bdwPMF, bivariateSurvival_bdwPMF,
      bdwSurvival_left_zero q₁ q₂ hb₁, bdwSurvival_left_zero q₁ q₂ hb₁]

/-- At $\theta = 1$, the BDW joint survival function factors as the product of the marginal
survival functions (`\label{def:bdw}`). -/
@[simp]
theorem bdwSurvival_theta_one (q₁ q₂ beta₁ beta₂ : ℝ) (k₁ k₂ : ℕ) :
    bdwSurvival q₁ q₂ beta₁ beta₂ 1 k₁ k₂ =
      q₁ ^ ((k₁ : ℝ) ^ beta₁) * q₂ ^ ((k₂ : ℝ) ^ beta₂) := by
  simp [bdwSurvival_def]

/-- At $\theta = 1$, `bdwPMFCandidate` factors into the product of the univariate discrete Weibull
marginal probabilities (`\label{def:bdw}`). -/
theorem bdwPMFCandidate_theta_one (q₁ q₂ beta₁ beta₂ : ℝ) (k : Fin 2 → ℕ) :
    bdwPMFCandidate q₁ q₂ beta₁ beta₂ 1 k =
      (q₁ ^ ((k 0 : ℝ) ^ beta₁) - q₁ ^ (((k 0 + 1 : ℕ) : ℝ) ^ beta₁)) *
        (q₂ ^ ((k 1 : ℝ) ^ beta₂) - q₂ ^ (((k 1 + 1 : ℕ) : ℝ) ^ beta₂)) := by
  simp only [bdwPMFCandidate, bdwSurvival_theta_one]
  ring

/-- When $\theta = 1$, `bdwPMFCandidate` is nonnegative for all $q_1, q_2 \in (0, 1)$ and
$\beta_1, \beta_2 > 0$ (`\label{def:bdw}`). -/
theorem bdwPMFCandidate_nonneg_of_theta_one {q₁ q₂ beta₁ beta₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (k : Fin 2 → ℕ) :
    0 ≤ bdwPMFCandidate q₁ q₂ beta₁ beta₂ 1 k := by
  rw [bdwPMFCandidate_theta_one]
  exact mul_nonneg (discreteWeibull_cand_nonneg hq₁0 hq₁1 hb₁ (k 0))
    (discreteWeibull_cand_nonneg hq₂0 hq₂1 hb₂ (k 1))

/-- At $\theta = 1$, `bdwPMF` at `![k₁, k₂]` equals the product of the univariate discrete Weibull
marginal probabilities (`\label{def:bdw}`). -/
theorem bdwPMF_theta_one_apply {q₁ q₂ beta₁ beta₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) (k₁ k₂ : ℕ) :
    bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ zero_lt_one le_rfl
        (bdwPMFCandidate_nonneg_of_theta_one hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂) ![k₁, k₂] =
      discreteWeibullPMF hq₁0 hq₁1 hb₁ k₁ * discreteWeibullPMF hq₂0 hq₂1 hb₂ k₂ := by
  rw [bdwPMF_apply, bdwPMFCandidate_theta_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ENNReal.ofReal_mul (discreteWeibull_cand_nonneg hq₁0 hq₁1 hb₁ k₁)]
  rfl

/-- At $\theta = 1$, `bdwPMF` pushes forward under `(k ↦ (k 0, k 1))` to the independent product
`PMF.prod` of its univariate discrete Weibull marginals (`\label{def:bdw}`). -/
theorem bdwPMF_theta_one_eq_prod {q₁ q₂ beta₁ beta₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hb₁ : 0 < beta₁) (hb₂ : 0 < beta₂) :
    (bdwPMF hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ zero_lt_one le_rfl
        (bdwPMFCandidate_nonneg_of_theta_one hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂)).map
        (fun k ↦ (k 0, k 1)) =
      PMF.prod (discreteWeibullPMF hq₁0 hq₁1 hb₁) (discreteWeibullPMF hq₂0 hq₂1 hb₂) := by
  ext ⟨k₁, k₂⟩
  rw [PMF.map_apply, PMF.prod_apply, tsum_eq_single ![k₁, k₂]]
  · simpa using bdwPMF_theta_one_apply hq₁0 hq₁1 hq₂0 hq₂1 hb₁ hb₂ k₁ k₂
  · intro a ha
    have hne : (k₁, k₂) ≠ (a 0, a 1) := fun h ↦ ha <| by
      ext i
      fin_cases i
      · exact (Prod.ext_iff.mp h).1.symm
      · exact (Prod.ext_iff.mp h).2.symm
    simp [hne]

/-- Warranty numerical illustration parameters (`q₁ = 0.2, q₂ = 0.3, β = (1, 2), θ = 0.7`,
Section `\label{subsec:warranty}`) satisfy all hypotheses of `bdwPMFCandidate_nonneg_of_sum_le_one`
and yield a genuine `PMF (Fin 2 → ℕ)`. -/
noncomputable def warrantyBDWPMF : PMF (Fin 2 → ℕ) :=
  bdwPMF (by norm_num : (0 : ℝ) < 0.2) (by norm_num) (by norm_num : (0 : ℝ) < 0.3) (by norm_num)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 0.7)
    (by norm_num)
    (bdwPMFCandidate_nonneg_of_sum_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- Alternating renewal numerical illustration parameters (Section `\label{subsec:alt-renewal}`)
for both $U$ and $D$ satisfy `bdwPMFCandidate_nonneg_of_beta_one` and yield genuine `PMF`s. -/
noncomputable def altRenewalUpBDWPMF : PMF (Fin 2 → ℕ) :=
  bdwPMF (by norm_num : (0 : ℝ) < 0.8) (by norm_num) (by norm_num : (0 : ℝ) < 0.75) (by norm_num)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 0.95)
    (by norm_num)
    (bdwPMFCandidate_nonneg_of_beta_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))

/-- Alternating renewal numerical illustration down-time parameters
(Section `\label{subsec:alt-renewal}`) satisfy `bdwPMFCandidate_nonneg_of_beta_one`. -/
noncomputable def altRenewalDownBDWPMF : PMF (Fin 2 → ℕ) :=
  bdwPMF (by norm_num : (0 : ℝ) < 0.7) (by norm_num) (by norm_num : (0 : ℝ) < 0.6) (by norm_num)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 0.8)
    (by norm_num)
    (bdwPMFCandidate_nonneg_of_beta_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))

end DiscreteModels

end Papers.arxiv_2606_31455
