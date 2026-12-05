module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2609_40077.Bellman

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

/-!
# Leaf-Count Total Variation Calibration and Sub-Gaussian Concentration

This module formalizes Section 5 (stepwise leaf-count total variation calibration and expected
leaf count recurrence, together with computable rational counterparts and `ℚ → ℝ` cast bridges)
and the variance and exponential concentration bounds of Section 6.1 from Gałązka and Wdowicka,
*Robust and Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`).

## Main declarations

* `Papers.arxiv_2609_40077.tvDist_mixtureLaw_parentProb`: exact formula expressing the one-step
  conditional `ProbabilityTheory.finTvDist` between two uniform--preferential attachment mixture
  laws in terms of the current leaf count `L_t`.
* `Papers.arxiv_2609_40077.two_mul_tvDist_mixtureLaw_parentProb_le_div`,
  `Papers.arxiv_2609_40077.two_mul_tvDist_mixtureLaw_parentProb_le`: uniform pathwise upper
  bounds on twice the one-step conditional total variation distance in the mixture family.
* `Papers.arxiv_2609_40077.leafAttachProb`, `Papers.arxiv_2609_40077.expectedLeafCount`:
  degree-one parent attachment probability `\alpha_t(\theta)` and deterministic expected leaf
  count `\ell_t(\theta)`.
* `Papers.arxiv_2609_40077.leafAttachProbRat`, `Papers.arxiv_2609_40077.expectedLeafCountRat`,
  `Papers.arxiv_2609_40077.leafAttachProbRat_cast`,
  `Papers.arxiv_2609_40077.expectedLeafCountRat_cast`: computable rational versions of
  `\alpha_t(\theta)` and `\ell_t(\theta)` and exact `ℚ → ℝ` cast bridges.
* `Papers.arxiv_2609_40077.expect_leafCount`:
  identity `\mathbb{E}_\theta[L_t] = \ell_t(\theta)`.
* `Papers.arxiv_2609_40077.expectedLeafCount_ge_half`,
  `Papers.arxiv_2609_40077.expectedLeafCount_le`: upper and lower bounds on `\ell_t(\theta)`.
* `Papers.arxiv_2609_40077.expect_sq_leafCount_sub_le`: leaf-count variance upper bound
  `\mathrm{Var}_\theta(L_k) \le (k - 2) / 4`.
* `Papers.arxiv_2609_40077.bernoulli_hoeffding_exp_le`,
  `Papers.arxiv_2609_40077.expect_exp_mul_leafCount_sub_le`,
  `Papers.arxiv_2609_40077.prob_abs_leafCount_sub_ge_le`: Hoeffding's lemma, exponential moment
  bound, and two-sided sub-Gaussian tail bound for `L_k - \ell_k(\theta)` via `GrowthLaw.prob`.

## Source correspondence

* `\label{sec:calibration}` (Section 5):
  `leafAttachProb`, `expectedLeafCount`, `expect_leafCount`.
* `\label{prop:tv}`, `\label{eq:tv-leaves}` (Proposition 5.1, first part):
  `tvDist_mixtureLaw_parentProb`, `two_mul_tvDist_mixtureLaw_parentProb_le_div`,
  `two_mul_tvDist_mixtureLaw_parentProb_le`.
* `\label{eq:leaf-mean}`: `leafAttachProb`, `expectedLeafCount`, `expectedLeafCount_two`,
  `expectedLeafCount_succ`, `expect_leafCount`.
* `\label{lem:leaves}` (Lemma 6.1, variance and concentration parts),
  `\label{eq:tail}`: `expect_sq_leafCount_sub_le`, `prob_abs_leafCount_sub_ge_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Stepwise leaf-count total variation identity in the uniform--preferential family -/

/-- Sum over all vertices `v : Fin t` of the degree-one indicator `(if deg h v = 1 then 1 else 0)`
equals the real-cast leaf count `(leafCount h : ℝ)`. -/
theorem sum_ite_deg_eq_one {t : ℕ} (h : TreeHistory t) :
    ∑ v : Fin t, (if deg h v = 1 then (1 : ℝ) else 0) = (leafCount h : ℝ) := by
  rw [leafCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  split_ifs <;> simp

/-- For every tree history `h : TreeHistory t` at vertex count `t ≥ 2` and any mixture parameters
`θ, θhat ∈ [0, 1]`, the one-step conditional total variation distance between `P_θ` and `P_{θhat}`
satisfies `\mathrm{TV}(P_θ(\cdot \mid T_t), P_{θhat}(\cdot \mid T_t)) =
|\theta - \widehat{\theta}| \frac{L_t (t - 2)}{2 t (t - 1)}`. -/
theorem tvDist_mixtureLaw_parentProb {t : ℕ} (ht2 : 2 ≤ t) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) (h : TreeHistory t) :
    ProbabilityTheory.finTvDist ((mixtureLaw θ hθ0 hθ1).parentProb t h)
        ((mixtureLaw θhat hθhat0 hθhat1).parentProb t h) =
      |θ - θhat| *
        ((leafCount h : ℝ) * ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1))) := by
  have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hden : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) - 1) := by positivity
  let δ : Fin t → ℝ := fun v ↦ (deg h v : ℝ) / (2 * ((t : ℝ) - 1)) - 1 / (t : ℝ)
  have hdiff : ∀ v : Fin t,
      |(mixtureLaw θ hθ0 hθ1).parentProb t h v -
          (mixtureLaw θhat hθhat0 hθhat1).parentProb t h v| =
        |θ - θhat| * |δ v| := by
    intro v
    have heq :
        (mixtureLaw θ hθ0 hθ1).parentProb t h v -
            (mixtureLaw θhat hθhat0 hθhat1).parentProb t h v =
          (θ - θhat) * δ v := by
      simp only [mixtureLaw_parentProb, δ]
      ring
    rw [heq, abs_mul]
  have hsum_δ : ∑ v : Fin t, δ v = 0 := by
    simp only [δ, div_eq_mul_inv, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Nat.cast_sum, sum_deg ht2 h]
    have hcast : ((2 * (t - 1) : ℕ) : ℝ) = 2 * ((t : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_two, Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [hcast, mul_inv_cancel₀ (by linarith), mul_one, mul_inv_cancel₀ (by linarith), sub_self]
  have habs_δ : ∀ v : Fin t,
      |δ v| = δ v + (if deg h v = 1 then (1 : ℝ) else 0) *
        (2 * (((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)))) := by
    intro v
    by_cases hdeg : deg h v = 1
    · have hδv : δ v = - (((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1))) := by
        simp only [δ, hdeg, Nat.cast_one]
        field_simp
        ring
      have hnonpos : δ v ≤ 0 := by
        rw [hδv, neg_nonpos]
        exact div_nonneg (by linarith) (le_of_lt hden)
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hdeg).elim), abs_of_nonpos hnonpos, hδv]
      ring
    · have hdeg2 : 2 ≤ deg h v := by
        have hpos := deg_pos ht2 h v
        omega
      have hdeg2' : (2 : ℝ) ≤ (deg h v : ℝ) := by exact_mod_cast hdeg2
      have hnonneg : 0 ≤ δ v := by
        simp only [δ, sub_nonneg]
        rw [div_le_div_iff₀ ht0 (by linarith)]
        nlinarith
      rw [ite_eq_right_iff.mpr (fun hmem ↦ (hdeg hmem).elim), abs_of_nonneg hnonneg]
      ring
  rw [ProbabilityTheory.finTvDist_apply]
  simp_rw [hdiff, ← Finset.mul_sum, habs_δ, Finset.sum_add_distrib, ← Finset.sum_mul,
    hsum_δ, zero_add, sum_ite_deg_eq_one]
  ring

/-- For every tree history `h : TreeHistory t` at vertex count `t ≥ 2` and any `θ, θhat ∈ [0, 1]`,
twice the conditional total variation distance between `P_θ` and `P_{θhat}` is at most
`|\theta - \widehat{\theta}| (t - 2) / t`. -/
theorem two_mul_tvDist_mixtureLaw_parentProb_le_div {t : ℕ} (ht2 : 2 ≤ t) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) (h : TreeHistory t) :
    2 * ProbabilityTheory.finTvDist ((mixtureLaw θ hθ0 hθ1).parentProb t h)
        ((mixtureLaw θhat hθhat0 hθhat1).parentProb t h) ≤
      |θ - θhat| * (((t : ℝ) - 2) / (t : ℝ)) := by
  rw [tvDist_mixtureLaw_parentProb ht2 θ θhat hθ0 hθ1 hθhat0 hθhat1 h]
  rcases eq_or_lt_of_le ht2 with rfl | ht3
  · norm_num
  · have ht : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
    have hL : (leafCount h : ℝ) ≤ (t : ℝ) - 1 := by
      have hnat := leafCount_le ht3 h
      have hcast : (leafCount h : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    have hfrac :
        2 * ((leafCount h : ℝ) * ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1))) ≤
          ((t : ℝ) - 2) / (t : ℝ) := by
      have h1 :
          2 * ((leafCount h : ℝ) * ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1))) =
            ((leafCount h : ℝ) / ((t : ℝ) - 1)) * (((t : ℝ) - 2) / (t : ℝ)) := by
        field_simp
      rw [h1]
      have hdiv : (leafCount h : ℝ) / ((t : ℝ) - 1) ≤ 1 :=
        (div_le_one (by linarith)).mpr hL
      exact mul_le_of_le_one_left (div_nonneg (by linarith) (by linarith)) hdiv
    have habs : 0 ≤ |θ - θhat| := abs_nonneg _
    nlinarith

/-- For every tree history `h : TreeHistory t` at vertex count `t ≥ 2` and any `θ, θhat ∈ [0, 1]`,
twice the conditional total variation distance between `P_θ` and `P_{θhat}` is at most
`|\theta - \widehat{\theta}|`. -/
theorem two_mul_tvDist_mixtureLaw_parentProb_le {t : ℕ} (ht2 : 2 ≤ t) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) (h : TreeHistory t) :
    2 * ProbabilityTheory.finTvDist ((mixtureLaw θ hθ0 hθ1).parentProb t h)
        ((mixtureLaw θhat hθhat0 hθhat1).parentProb t h) ≤
      |θ - θhat| := by
  refine le_trans
    (two_mul_tvDist_mixtureLaw_parentProb_le_div ht2 θ θhat hθ0 hθ1 hθhat0 hθhat1 h) ?_
  have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hdiv : ((t : ℝ) - 2) / (t : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  nlinarith [abs_nonneg (θ - θhat)]

/-! ### 2. Leaf attachment probability, expected leaf-count recurrence, and rational bridges -/

/-- Conditional probability `\alpha_t(\theta) = \frac{1 - \theta}{t} + \frac{\theta}{2(t - 1)}`
that vertex `t + 1` attaches to a specific degree-one vertex under parameter `θ`. -/
noncomputable def leafAttachProb (t : ℕ) (θ : ℝ) : ℝ :=
  (1 - θ) / (t : ℝ) + θ / (2 * ((t : ℝ) - 1))

/-- Definitional expansion of `leafAttachProb`. -/
theorem leafAttachProb_def (t : ℕ) (θ : ℝ) :
    leafAttachProb t θ = (1 - θ) / (t : ℝ) + θ / (2 * ((t : ℝ) - 1)) := by rfl

/-- Computable rational degree-one vertex attachment probability `\alpha_t(\theta)` for
`θ : ℚ`. -/
def leafAttachProbRat (t : ℕ) (θ : ℚ) : ℚ :=
  (1 - θ) / (t : ℚ) + θ / (2 * ((t : ℚ) - 1))

/-- Definitional expansion of `leafAttachProbRat`. -/
theorem leafAttachProbRat_def (t : ℕ) (θ : ℚ) :
    leafAttachProbRat t θ = (1 - θ) / (t : ℚ) + θ / (2 * ((t : ℚ) - 1)) := by rfl

/-- Exact `ℚ → ℝ` cast bridge for `leafAttachProbRat`. -/
theorem leafAttachProbRat_cast {t : ℕ} (_ht2 : 2 ≤ t) (θ : ℚ) :
    (leafAttachProbRat t θ : ℝ) = leafAttachProb t (θ : ℝ) := by
  rw [leafAttachProbRat_def, leafAttachProb_def]
  push_cast
  rfl

/-- For `t ≥ 2` and `θ ∈ [0, 1]`, the leaf attachment probability `leafAttachProb t θ` is
nonnegative. -/
theorem leafAttachProb_nonneg {t : ℕ} (ht2 : 2 ≤ t) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ leafAttachProb t θ := by
  rw [leafAttachProb_def]
  have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  exact add_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg hθ0 (by linarith))

/-- For `t ≥ 2` and `θ ≥ 0`, the leaf attachment probability satisfies
`leafAttachProb t θ ≤ 1 / t`. -/
theorem leafAttachProb_le_inv {t : ℕ} (ht2 : 2 ≤ t) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    leafAttachProb t θ ≤ 1 / (t : ℝ) := by
  rw [leafAttachProb_def]
  have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have h1 : θ / (2 * ((t : ℝ) - 1)) ≤ θ / (t : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : (1 - θ) / (t : ℝ) + θ / (t : ℝ) = 1 / (t : ℝ) := by ring
  linarith

/-- For `t ≥ 2` and `θ ≥ 0`, the leaf attachment probability is at most `1`. -/
theorem leafAttachProb_le_one {t : ℕ} (ht2 : 2 ≤ t) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    leafAttachProb t θ ≤ 1 := by
  refine le_trans (leafAttachProb_le_inv ht2 hθ0) ?_
  have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  rw [div_le_one (by linarith)]
  linarith

/-- Deterministic expected leaf count `\ell_t(\theta)` defined by `\ell_2(\theta) = 2` and
`\ell_{t+1}(\theta) = (1 - \alpha_t(\theta)) \ell_t(\theta) + 1` for `t ≥ 2`. -/
noncomputable def expectedLeafCount : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 2
  | s + 3, θ => (1 - leafAttachProb (s + 2) θ) * expectedLeafCount (s + 2) θ + 1

/-- At time `0`, `expectedLeafCount 0 θ` is `0`. -/
@[simp]
theorem expectedLeafCount_zero (θ : ℝ) : expectedLeafCount 0 θ = 0 := by rfl

/-- At time `1`, `expectedLeafCount 1 θ` is `0`. -/
@[simp]
theorem expectedLeafCount_one (θ : ℝ) : expectedLeafCount 1 θ = 0 := by rfl

/-- At time `2`, the expected leaf count `\ell_2(\theta)` is `2`. -/
@[simp]
theorem expectedLeafCount_two (θ : ℝ) : expectedLeafCount 2 θ = 2 := by rfl

/-- For `t ≥ 2`, the expected leaf count satisfies the linear recurrence
`\ell_{t+1}(\theta) = (1 - \alpha_t(\theta)) \ell_t(\theta) + 1`. -/
theorem expectedLeafCount_succ {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ) :
    expectedLeafCount (t + 1) θ = (1 - leafAttachProb t θ) * expectedLeafCount t θ + 1 := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht2).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht2)).elim
    | succ s => rfl

/-- Computable rational expected leaf count `\ell_t(\theta)` for `θ : ℚ`. -/
def expectedLeafCountRat : ℕ → ℚ → ℚ
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 2
  | s + 3, θ => (1 - leafAttachProbRat (s + 2) θ) * expectedLeafCountRat (s + 2) θ + 1

/-- At time `0`, `expectedLeafCountRat 0 θ` is `0`. -/
@[simp]
theorem expectedLeafCountRat_zero (θ : ℚ) : expectedLeafCountRat 0 θ = 0 := by rfl

/-- At time `1`, `expectedLeafCountRat 1 θ` is `0`. -/
@[simp]
theorem expectedLeafCountRat_one (θ : ℚ) : expectedLeafCountRat 1 θ = 0 := by rfl

/-- At time `2`, `expectedLeafCountRat 2 θ` is `2`. -/
@[simp]
theorem expectedLeafCountRat_two (θ : ℚ) : expectedLeafCountRat 2 θ = 2 := by rfl

/-- For `t ≥ 2`, `expectedLeafCountRat` satisfies the rational linear recurrence. -/
theorem expectedLeafCountRat_succ {t : ℕ} (ht2 : 2 ≤ t) (θ : ℚ) :
    expectedLeafCountRat (t + 1) θ =
      (1 - leafAttachProbRat t θ) * expectedLeafCountRat t θ + 1 := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht2).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht2)).elim
    | succ s => rfl

/-- Exact `ℚ → ℝ` cast bridge for `expectedLeafCountRat`. -/
theorem expectedLeafCountRat_cast (t : ℕ) (θ : ℚ) :
    (expectedLeafCountRat t θ : ℝ) = expectedLeafCount t (θ : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih => cases t with
    | zero => simp
    | succ t => cases t with
      | zero => simp
      | succ s =>
        have ht2 : 2 ≤ s + 2 := by omega
        rw [expectedLeafCountRat_succ ht2, expectedLeafCount_succ ht2]
        push_cast
        rw [leafAttachProbRat_cast ht2, ih]

/-- Under `mixtureLaw θ hθ0 hθ1`, the conditional probability that arrival `t + 1` attaches to a
leaf of `h : TreeHistory t` is `leafAttachProb t θ * (leafCount h : ℝ)`. -/
theorem sum_parentProb_deg_eq_one {t : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : TreeHistory t) :
    ∑ p : Fin t,
        (mixtureLaw θ hθ0 hθ1).parentProb t h p * (if deg h p = 1 then (1 : ℝ) else 0) =
      leafAttachProb t θ * (leafCount h : ℝ) := by
  have hpoint : ∀ p : Fin t,
      (mixtureLaw θ hθ0 hθ1).parentProb t h p * (if deg h p = 1 then (1 : ℝ) else 0) =
        leafAttachProb t θ * (if deg h p = 1 then (1 : ℝ) else 0) := by
    intro p
    by_cases hdeg : deg h p = 1
    · simp only [mixtureLaw_parentProb, leafAttachProb_def, hdeg, Nat.cast_one, mul_one]
    · simp [hdeg]
  simp_rw [hpoint, ← Finset.mul_sum, sum_ite_deg_eq_one]

/-- One-step conditional expectation of `leafCount (extendHistory h p)` given `h : TreeHistory t`
under `mixtureLaw θ hθ0 hθ1`. -/
theorem sum_parentProb_leafCount_extendHistory {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : TreeHistory t) :
    ∑ p : Fin t, (mixtureLaw θ hθ0 hθ1).parentProb t h p * (leafCount (extendHistory h p) : ℝ) =
      (1 - leafAttachProb t θ) * (leafCount h : ℝ) + 1 := by
  simp_rw [leafCount_extendHistory ht2 h, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, (mixtureLaw θ hθ0 hθ1).sum_parentProb ht2 h,
    one_mul, sum_parentProb_deg_eq_one θ hθ0 hθ1 h]
  ring

/-- For every `t ≥ 2` and `θ ∈ [0, 1]`, the expected number of leaves under `mixtureLaw θ hθ0 hθ1`
coincides with `expectedLeafCount t θ`. -/
theorem expect_leafCount {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (mixtureLaw θ hθ0 hθ1).expect (fun h : TreeHistory t ↦ (leafCount h : ℝ)) =
      expectedLeafCount t θ := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le ht2 with hEq | hlt
    · have ht1 : t = 1 := by omega
      subst ht1
      rw [expect_two, leafCount_init, expectedLeafCount_two]
      norm_num
    · have ht2' : 2 ≤ t := Nat.le_of_lt_succ hlt
      rw [expect_succ ht2', expectedLeafCount_succ ht2']
      simp_rw [sum_parentProb_leafCount_extendHistory ht2' θ hθ0 hθ1]
      rw [expect_add, expect_const_mul, expect_const, ih ht2']

/-- For every `t ≥ 2` and `θ ≥ 0`, the expected leaf count satisfies
`(t : ℝ) / 2 ≤ expectedLeafCount t θ`. -/
theorem expectedLeafCount_ge_half {t : ℕ} (ht2 : 2 ≤ t) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    (t : ℝ) / 2 ≤ expectedLeafCount t θ := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le ht2 with hEq | hlt
    · have ht1 : t = 1 := by omega
      subst ht1
      norm_num
    · have ht2' : 2 ≤ t := Nat.le_of_lt_succ hlt
      have hih := ih ht2'
      have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2'
      have hα := leafAttachProb_le_inv ht2' hθ0
      have h1α : 1 - 1 / (t : ℝ) ≤ 1 - leafAttachProb t θ := by linarith
      have h1α_nonneg : 0 ≤ 1 - 1 / (t : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]
        linarith
      rw [expectedLeafCount_succ ht2']
      have hmul :
          (1 - 1 / (t : ℝ)) * ((t : ℝ) / 2) ≤
            (1 - leafAttachProb t θ) * expectedLeafCount t θ :=
        mul_le_mul h1α hih (by linarith) (by linarith)
      have hid : (1 - 1 / (t : ℝ)) * ((t : ℝ) / 2) + 1 = ((t + 1 : ℕ) : ℝ) / 2 := by
        have hne : (t : ℝ) ≠ 0 := by linarith
        push_cast
        field_simp
        ring
      linarith

/-- For every `t ≥ 3` and `θ ∈ [0, 1]`, the expected leaf count satisfies
`expectedLeafCount t θ ≤ (t : ℝ) - 1`. -/
theorem expectedLeafCount_le {t : ℕ} (ht3 : 3 ≤ t) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    expectedLeafCount t θ ≤ (t : ℝ) - 1 := by
  rw [← expect_leafCount (by omega) θ hθ0 hθ1]
  refine le_trans (expect_mono (mixtureLaw θ hθ0 hθ1) (g := fun _ ↦ (t : ℝ) - 1) (fun h ↦ ?_)) ?_
  · have hnat := leafCount_le ht3 h
    have hcast : (leafCount h : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  · simp

/-! ### 3. Leaf-count variance bound and exponential tail concentration -/

/-- Under `mixtureLaw θ hθ0 hθ1` at time `t ≥ 2`, the conditional probability
`leafAttachProb t θ * (leafCount h : ℝ)` of attaching to a leaf lies in `[0, 1]`. -/
theorem leafAttachProb_mul_leafCount_mem_Icc {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : TreeHistory t) :
    leafAttachProb t θ * (leafCount h : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← sum_parentProb_deg_eq_one θ hθ0 hθ1 h]
  constructor
  · refine Finset.sum_nonneg
      (fun p _ ↦ mul_nonneg ((mixtureLaw θ hθ0 hθ1).parentProb_nonneg ht2 h p) ?_)
    split_ifs <;> norm_num
  · refine le_trans (Finset.sum_le_sum (fun p _ ↦ ?_))
      (le_of_eq ((mixtureLaw θ hθ0 hθ1).sum_parentProb ht2 h))
    have hp := (mixtureLaw θ hθ0 hθ1).parentProb_nonneg ht2 h p
    split_ifs <;> linarith

/-- Pathwise centered leaf-count deviation identity at step `t → t + 1`. -/
theorem leafCount_extendHistory_sub_expectedLeafCount {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ)
    (h : TreeHistory t) (p : Fin t) :
    (leafCount (extendHistory h p) : ℝ) - expectedLeafCount (t + 1) θ =
      (1 - leafAttachProb t θ) * ((leafCount h : ℝ) - expectedLeafCount t θ) +
        (leafAttachProb t θ * (leafCount h : ℝ) - if deg h p = 1 then 1 else 0) := by
  rw [leafCount_extendHistory ht2 h p, expectedLeafCount_succ ht2 θ]
  ring

/-- For every `k ≥ 2` and `θ ∈ [0, 1]`, the variance of the leaf count `L_k` under
`mixtureLaw θ hθ0 hθ1` is at most `(k - 2) / 4`. -/
theorem expect_sq_leafCount_sub_le {k : ℕ} (hk2 : 2 ≤ k) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (mixtureLaw θ hθ0 hθ1).expect
        (fun h : TreeHistory k ↦ ((leafCount h : ℝ) - expectedLeafCount k θ) ^ 2) ≤
      ((k : ℝ) - 2) / 4 := by
  induction k with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le hk2 with hEq | hlt
    · have ht1 : t = 1 := by omega
      subst ht1
      simp
    · have ht2 : 2 ≤ t := Nat.le_of_lt_succ hlt
      let P := mixtureLaw θ hθ0 hθ1
      rw [expect_succ ht2 P]
      have hstep : ∀ h : TreeHistory t,
          (∑ p : Fin t,
            P.parentProb t h p *
              ((leafCount (extendHistory h p) : ℝ) - expectedLeafCount (t + 1) θ) ^ 2) ≤
            ((leafCount h : ℝ) - expectedLeafCount t θ) ^ 2 + 1 / 4 := by
        intro h
        let A := (1 - leafAttachProb t θ) * ((leafCount h : ℝ) - expectedLeafCount t θ)
        let μ := leafAttachProb t θ * (leafCount h : ℝ)
        let Y : Fin t → ℝ := fun p ↦ if deg h p = 1 then 1 else 0
        have hY_sq : ∀ p : Fin t, (Y p) ^ 2 = Y p := by
          intro p; dsimp [Y]; split_ifs <;> norm_num
        have hsum_Y : ∑ p : Fin t, P.parentProb t h p * Y p = μ :=
          sum_parentProb_deg_eq_one θ hθ0 hθ1 h
        have hsum_P : ∑ p : Fin t, P.parentProb t h p = 1 :=
          P.sum_parentProb ht2 h
        have hexpand :
            (∑ p : Fin t,
              P.parentProb t h p *
                ((leafCount (extendHistory h p) : ℝ) - expectedLeafCount (t + 1) θ) ^ 2) =
              A ^ 2 + μ * (1 - μ) := by
          have hpoint : ∀ p : Fin t,
              P.parentProb t h p *
                  ((leafCount (extendHistory h p) : ℝ) - expectedLeafCount (t + 1) θ) ^ 2 =
                P.parentProb t h p * (A ^ 2 + 2 * A * μ + μ ^ 2) -
                  (2 * A + 2 * μ - 1) * (P.parentProb t h p * Y p) := by
            intro p
            rw [leafCount_extendHistory_sub_expectedLeafCount ht2 θ h p]
            change P.parentProb t h p * (A + (μ - Y p)) ^ 2 = _
            have hYp := hY_sq p
            linear_combination P.parentProb t h p * hYp
          simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            hsum_P, hsum_Y]
          ring
        rw [hexpand]
        have hα0 : 0 ≤ leafAttachProb t θ := leafAttachProb_nonneg ht2 hθ0 hθ1
        have hα1 : leafAttachProb t θ ≤ 1 := leafAttachProb_le_one ht2 hθ0
        have h1α_sq : (1 - leafAttachProb t θ) ^ 2 ≤ 1 := by nlinarith
        have hA_le : A ^ 2 ≤ ((leafCount h : ℝ) - expectedLeafCount t θ) ^ 2 := by
          dsimp [A]
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) h1α_sq
        have hμ_le : μ * (1 - μ) ≤ 1 / 4 := by
          have : 0 ≤ (μ - 1 / 2) ^ 2 := sq_nonneg _
          linarith
        linarith
      refine le_trans (expect_mono P hstep) ?_
      rw [expect_add, expect_const]
      have hih :
          P.expect (fun h : TreeHistory t ↦ ((leafCount h : ℝ) - expectedLeafCount t θ) ^ 2) ≤
            ((t : ℝ) - 2) / 4 := ih ht2
      push_cast
      linarith

/-- Hoeffding's inequality for a centered Bernoulli random variable: for `p ∈ [0, 1]` and `c : ℝ`,
`p \exp(c (p - 1)) + (1 - p) \exp(c p) \le \exp(c^2 / 8)`. -/
theorem bernoulli_hoeffding_exp_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) :
    p * Real.exp (c * (p - 1)) + (1 - p) * Real.exp (c * p) ≤ Real.exp (c ^ 2 / 8) := by
  let a : ℝ → ℝ := fun x ↦ p * Real.exp (-x) + (1 - p)
  have ha_pos : ∀ x : ℝ, 0 < a x := by
    intro x
    dsimp [a]
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · exact add_pos_of_pos_of_nonneg (mul_pos hp_pos (Real.exp_pos _)) (by linarith)
  have ha_deriv : ∀ x : ℝ, HasDerivAt a (- (p * Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x := h1.exp
    have h3 : HasDerivAt (fun y : ℝ ↦ p * Real.exp (-y)) (p * (Real.exp (-x) * (-1))) x :=
      h2.const_mul p
    convert h3.add_const (1 - p) using 1
    ring
  let φ : ℝ → ℝ := fun x ↦ Real.log (a x) + x * p - x ^ 2 / 8
  let φ' : ℝ → ℝ := fun x ↦ (1 - p) * (a x)⁻¹ - 1 + p - x / 4
  let φ'' : ℝ → ℝ := fun x ↦ (1 - p) * (p * Real.exp (-x) / (a x) ^ 2) - 1 / 4
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
    intro x
    have hlog : HasDerivAt (fun y ↦ Real.log (a y)) ((- (p * Real.exp (-x))) / a x) x :=
      (ha_deriv x).log (ne_of_gt (ha_pos x))
    have hxp : HasDerivAt (fun y ↦ y * p) (1 * p) x := (hasDerivAt_id x).mul_const p
    have hx2 : HasDerivAt (fun y ↦ y ^ 2 / 8) ((2 * x ^ (2 - 1) * 1) / 8) x :=
      ((hasDerivAt_id x).pow 2).div_const 8
    have hsum := (hlog.add hxp).sub hx2
    convert hsum using 1
    dsimp [φ']
    have hane : a x ≠ 0 := ne_of_gt (ha_pos x)
    have hax : p * Real.exp (-x) = a x - (1 - p) := by dsimp [a]; ring
    rw [hax]
    field_simp
    ring
  have hφ'_deriv : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x := by
    intro x
    have hinv : HasDerivAt (fun y ↦ (a y)⁻¹) (- (- (p * Real.exp (-x))) / (a x) ^ 2) x :=
      (ha_deriv x).inv (ne_of_gt (ha_pos x))
    have h1 : HasDerivAt (fun y ↦ (1 - p) * (a y)⁻¹ - 1 + p)
        ((1 - p) * (- (- (p * Real.exp (-x))) / (a x) ^ 2)) x :=
      ((hinv.const_mul (1 - p)).sub_const 1).add_const p
    have h2 : HasDerivAt (fun y : ℝ ↦ y / 4) (1 / 4) x := (hasDerivAt_id x).div_const 4
    convert h1.sub h2 using 1
    dsimp [φ'']
    ring
  have hφ''_nonpos : ∀ x : ℝ, φ'' x ≤ 0 := by
    intro x
    dsimp [φ'']
    have hane : (0 : ℝ) < (a x) ^ 2 := sq_pos_of_pos (ha_pos x)
    rw [sub_nonpos, mul_div_assoc', div_le_div_iff₀ hane (by norm_num)]
    have hsq : 0 ≤ (p * Real.exp (-x) - (1 - p)) ^ 2 := sq_nonneg _
    dsimp [a]
    linarith
  have hφ'_anti : Antitone φ' :=
    antitone_of_deriv_nonpos (fun x ↦ (hφ'_deriv x).differentiableAt)
      (fun x ↦ by rw [(hφ'_deriv x).deriv]; exact hφ''_nonpos x)
  have ha0 : a 0 = 1 := by dsimp [a]; simp
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [ha0]; simp
  have hφ'0 : φ' 0 = 0 := by dsimp [φ']; rw [ha0]; ring
  have hφc : φ c ≤ 0 := by
    rcases le_total 0 c with hc | hc
    · have hanti : AntitoneOn φ (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hφ_deriv x).deriv, ← hφ'0]
            exact hφ'_anti (Set.mem_Ici.mp (interior_subset hx)))
      simpa [hφ0] using hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc) hc
    · have hmono : MonotoneOn φ (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hφ_deriv x).deriv, ← hφ'0]
            exact hφ'_anti (Set.mem_Iic.mp (interior_subset hx)))
      simpa [hφ0] using hmono (Set.mem_Iic.mpr hc) (Set.mem_Iic.mpr le_rfl) hc
  have hlog_le : Real.log (a c) ≤ c ^ 2 / 8 - c * p := by
    dsimp [φ] at hφc
    linarith
  have hac_le : a c ≤ Real.exp (c ^ 2 / 8 - c * p) := by
    rw [← Real.exp_log (ha_pos c)]
    exact Real.exp_le_exp.mpr hlog_le
  have hmul := mul_le_mul_of_nonneg_right hac_le (le_of_lt (Real.exp_pos (c * p)))
  have hrew_lhs :
      a c * Real.exp (c * p) = p * Real.exp (c * (p - 1)) + (1 - p) * Real.exp (c * p) := by
    dsimp [a]
    rw [add_mul, mul_assoc, ← Real.exp_add]
    have hexp_arg : -c + c * p = c * (p - 1) := by ring
    rw [hexp_arg]
  have hrew_rhs : Real.exp (c ^ 2 / 8 - c * p) * Real.exp (c * p) = Real.exp (c ^ 2 / 8) := by
    rw [← Real.exp_add, sub_add_cancel]
  linarith

/-- Sub-Gaussian exponential moment bound for the centered leaf count `L_k - \ell_k(\theta)` under
`mixtureLaw θ hθ0 hθ1`. -/
theorem expect_exp_mul_leafCount_sub_le {k : ℕ} (hk2 : 2 ≤ k) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (c : ℝ) :
    (mixtureLaw θ hθ0 hθ1).expect
        (fun h : TreeHistory k ↦ Real.exp (c * ((leafCount h : ℝ) - expectedLeafCount k θ))) ≤
      Real.exp (c ^ 2 * ((k : ℝ) - 2) / 8) := by
  induction k generalizing c with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le hk2 with hEq | hlt
    · have ht1 : t = 1 := by omega
      subst ht1
      rw [expect_two, leafCount_init, expectedLeafCount_two]
      norm_num
    · have ht2 : 2 ≤ t := Nat.le_of_lt_succ hlt
      let P := mixtureLaw θ hθ0 hθ1
      rw [expect_succ ht2 P]
      let α := leafAttachProb t θ
      have hstep : ∀ h : TreeHistory t,
          (∑ p : Fin t,
            P.parentProb t h p *
              Real.exp (c * ((leafCount (extendHistory h p) : ℝ) -
                expectedLeafCount (t + 1) θ))) ≤
            Real.exp ((c * (1 - α)) * ((leafCount h : ℝ) - expectedLeafCount t θ)) *
              Real.exp (c ^ 2 / 8) := by
        intro h
        let μ := α * (leafCount h : ℝ)
        let Y : Fin t → ℝ := fun p ↦ if deg h p = 1 then 1 else 0
        have hμ_mem := leafAttachProb_mul_leafCount_mem_Icc ht2 θ hθ0 hθ1 h
        have hpoint : ∀ p : Fin t,
            P.parentProb t h p *
                Real.exp (c * ((leafCount (extendHistory h p) : ℝ) -
                  expectedLeafCount (t + 1) θ)) =
              Real.exp ((c * (1 - α)) * ((leafCount h : ℝ) - expectedLeafCount t θ)) *
                (P.parentProb t h p * Y p * Real.exp (c * (μ - 1)) +
                  (P.parentProb t h p - P.parentProb t h p * Y p) *
                    Real.exp (c * μ)) := by
          intro p
          rw [leafCount_extendHistory_sub_expectedLeafCount ht2 θ h p]
          change P.parentProb t h p *
            Real.exp (c * ((1 - α) * ((leafCount h : ℝ) - expectedLeafCount t θ) +
              (μ - Y p))) = _
          rw [mul_add, Real.exp_add]
          have hYp : Real.exp (c * (μ - Y p)) =
              Y p * Real.exp (c * (μ - 1)) + (1 - Y p) * Real.exp (c * μ) := by
            dsimp [Y]
            by_cases hdeg : deg h p = 1 <;> simp [hdeg]
          rw [hYp, ← mul_assoc (c : ℝ) (1 - α)]
          ring
        have hsum_Y : ∑ p : Fin t, P.parentProb t h p * Y p = μ :=
          sum_parentProb_deg_eq_one θ hθ0 hθ1 h
        simp_rw [hpoint, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
          Finset.sum_sub_distrib, hsum_Y, P.sum_parentProb ht2 h]
        exact mul_le_mul_of_nonneg_left
          (bernoulli_hoeffding_exp_le hμ_mem.1 hμ_mem.2 c) (le_of_lt (Real.exp_pos _))
      refine le_trans (expect_mono P hstep) ?_
      rw [expect_mul_const]
      have hih :
          P.expect
              (fun h : TreeHistory t ↦
                Real.exp ((c * (1 - α)) * ((leafCount h : ℝ) - expectedLeafCount t θ))) ≤
            Real.exp ((c * (1 - α)) ^ 2 * ((t : ℝ) - 2) / 8) :=
        ih ht2 (c * (1 - α))
      refine le_trans (mul_le_mul_of_nonneg_right hih (le_of_lt (Real.exp_pos _))) ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hα0 : 0 ≤ α := leafAttachProb_nonneg ht2 hθ0 hθ1
      have hα1 : α ≤ 1 := leafAttachProb_le_one ht2 hθ0
      have h1α_sq : (1 - α) ^ 2 ≤ 1 := by nlinarith
      have hks : (0 : ℝ) ≤ (t : ℝ) - 2 := by
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
        linarith
      have hcsq : (c * (1 - α)) ^ 2 * ((t : ℝ) - 2) ≤ c ^ 2 * ((t : ℝ) - 2) := by
        rw [mul_pow]
        have hc1 : c ^ 2 * (1 - α) ^ 2 ≤ c ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg c) h1α_sq
        exact mul_le_mul_of_nonneg_right hc1 hks
      push_cast
      linarith

/-- Two-sided sub-Gaussian concentration inequality for the leaf count `L_k`: for `k ≥ 4`,
`θ ∈ [0, 1]`, and `u ≥ 0`,
`\Pr_\theta(|L_k - \ell_k(\theta)| \ge u) \le 2 \exp(- 2 u^2 / (k - 2))`. -/
theorem prob_abs_leafCount_sub_ge_le {k : ℕ} (hk4 : 4 ≤ k) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    (mixtureLaw θ hθ0 hθ1).prob
        {h : TreeHistory k | u ≤ |(leafCount h : ℝ) - expectedLeafCount k θ|} ≤
      2 * Real.exp (- 2 * u ^ 2 / ((k : ℝ) - 2)) := by
  have hk2 : 2 ≤ k := by omega
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  let P := mixtureLaw θ hθ0 hθ1
  let X : TreeHistory k → ℝ := fun h ↦ (leafCount h : ℝ) - expectedLeafCount k θ
  let E : Set (TreeHistory k) := {h : TreeHistory k | u ≤ |X h|}
  let c : ℝ := 4 * u / ((k : ℝ) - 2)
  have hc_nonneg : 0 ≤ c := div_nonneg (by linarith) (le_of_lt hk_sub_pos)
  have hpoint : ∀ h : TreeHistory k,
      (by classical exact if h ∈ E then (1 : ℝ) else 0) ≤
        Real.exp (- (c * u)) * (Real.exp (c * X h) + Real.exp ((-c) * X h)) := by
    intro h
    by_cases hcond : h ∈ E
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hcond).elim)]
      have hcond' : u ≤ |X h| := by simpa [E, Set.mem_ofPred_eq] using hcond
      rcases le_abs.mp hcond' with hpos | hneg
      · have h1 : 1 ≤ Real.exp (- (c * u)) * Real.exp (c * X h) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith
        have h2 : 0 ≤ Real.exp (- (c * u)) * Real.exp ((-c) * X h) := by positivity
        linarith
      · have h1 : 1 ≤ Real.exp (- (c * u)) * Real.exp ((-c) * X h) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith
        have h2 : 0 ≤ Real.exp (- (c * u)) * Real.exp (c * X h) := by positivity
        linarith
    · rw [ite_eq_right_iff.mpr (fun hmem ↦ (hcond hmem).elim)]
      positivity
  rw [GrowthLaw.prob_eq_expect]
  refine le_trans (expect_mono P hpoint) ?_
  rw [expect_const_mul, expect_add]
  have hpos_c : P.expect (fun h ↦ Real.exp (c * X h)) ≤ Real.exp (c ^ 2 * ((k : ℝ) - 2) / 8) :=
    expect_exp_mul_leafCount_sub_le hk2 θ hθ0 hθ1 c
  have hneg_c : P.expect (fun h ↦ Real.exp ((-c) * X h)) ≤
      Real.exp ((-c) ^ 2 * ((k : ℝ) - 2) / 8) :=
    expect_exp_mul_leafCount_sub_le hk2 θ hθ0 hθ1 (-c)
  rw [neg_sq] at hneg_c
  have hsum :
      P.expect (fun h ↦ Real.exp (c * X h)) + P.expect (fun h ↦ Real.exp ((-c) * X h)) ≤
        2 * Real.exp (c ^ 2 * ((k : ℝ) - 2) / 8) := by
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left hsum (le_of_lt (Real.exp_pos _))) ?_
  have hexp_eq :
      Real.exp (- (c * u)) * (2 * Real.exp (c ^ 2 * ((k : ℝ) - 2) / 8)) =
        2 * Real.exp (- 2 * u ^ 2 / ((k : ℝ) - 2)) := by
    rw [← mul_left_comm, ← Real.exp_add]
    congr 2
    dsimp [c]
    have hne : (k : ℝ) - 2 ≠ 0 := ne_of_gt hk_sub_pos
    field_simp
    ring
  linarith

end Papers.arxiv_2609_40077

end
