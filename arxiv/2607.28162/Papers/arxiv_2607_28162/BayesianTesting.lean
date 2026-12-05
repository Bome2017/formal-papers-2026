module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.CorrelatedSources.Basic
public import PaperLib.InformationTheory.KullbackLeibler.MaxCorrDiff
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Bayesian Distributed Hypothesis Testing and Maximal Correlation Difference

Formalization of Section 5 (`\section{Bayesian Hypothesis Testing}`) and Section 5.1
(`\subsection{Maximal Correlation Difference}`) of Jun Chen, Shun Watanabe, and Lei Yu,
*On The Most Discriminative Boolean Functions for Correlated Sources* (`arXiv:2607.28162v1`),
on the canonical `BooleanFunction` and `InformationTheory` carriers:
(1) `BayesHypothesis`, `bayesCorrectProb`, and four-corner expansions via `realOutputJointMeasure`,
`marginalPos`, `marginalNeg`, and `crossCorrCoeff`; (2) four-case partition analysis, optimality of
`optDecisionRule`, and exact optimal probability formulas; (3) sharp upper bound
$\frac{1}{2} + \frac{1}{4}\sup_{1 \le k \le n} |\rho_0^k - \rho_1^k|$ and level-$k^\star$ equality
attainment; and (4) `InformationTheory.maxCorrDiff` bound, Hadamard decomposition of
`binarySemigroupMatrix`, Walsh orthogonal diagonalization of `InformationTheory.corrDiffMatrix`,
exact `maxCorrDiff` evaluation, and level-$k^\star$ sharpness.

## Main declarations

- `BayesHypothesis`, `bayesCorrectProb`, `bayesCorrectProb_eq_sum_realOutputJointMeasure`,
  `bayesCorrectProb_eq_sum_marginal_crossCorrCoeff`, `bayesCorrectProb_eq_half_add_crossCorrCoeff`,
  `prob_pos_pos_sub_eq`.
- `optDecisionRule`, `bayesCorrectProb_of_diag_pos`, `bayesCorrectProb_of_diag_neg`,
  `bayesCorrectProb_of_fst_eq`, `bayesCorrectProb_of_snd_eq`, `bayesCorrectProb_of_corner`,
  `bayesCorrectProb_of_compl_corner`, `bayesCorrectProb_of_const_H0`,
  `bayesCorrectProb_of_const_H1`, `bayesCorrectProb_le_optDecisionRule`,
  `bayesCorrectProb_optDecisionRule_eq_prob_sub`, `bayesCorrectProb_optDecisionRule_eq`.
- `bayesCorrectProb_le_max_pow_sub`, `bayesCorrectProb_eq_of_isLevelK`,
  `exists_isLevelK_bayesCorrectProb_eq_max_pow_sub`.
- `abs_crossExpect_sub_le_maxCorrDiff`, `binarySemigroupMatrix`, `hadamardTwo`,
  `binarySemigroupMatrix_eq_hadamard_mul`, `corrDiffMatrix_correlatedSourcePMF_eq`,
  `walshNormalizedMatrix`, `walshNormalizedMatrix_transpose_mul_self`,
  `walshNormalizedMatrix_mul_transpose_self`, `corrDiffMatrix_eq_walshNormalizedMatrix_mul`,
  `walshNormalizedMatrix_transpose_mul_corrDiffMatrix_mul`, `card_finset_card_eq_choose`,
  `maxCorrDiff_correlatedSourcePMF_eq`, `abs_crossExpect_sub_eq_maxCorrDiff_of_isLevelK`.

## Source correspondence

- `Most-Discriminative-Function.tex`, Section 5: `\eqref{eq:correct-probability-Bayesian}`,
  Proposition
  `\label{prop:decisionrule}` (`\eqref{eq:Bayesian-decision-OPT1}`,
  `\eqref{eq:Bayesian-decision-OPT2}`, `\eqref{eq:Pc-OPT}`), Theorem
  `\label{theorem:Bayesian-Boolean}` (`\eqref{eq:Bayesian-boolean-cube}`,
  `\eqref{eq:Bayesian-decision-1}`, `\eqref{eq:Bayesian-decision-2}`), and Section 5.1
  (`\label{subsec:MCD}`, Proposition `\label{prop:mcd}`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_28162

open MeasureTheory
open scoped BigOperators BooleanFunction ENNReal Matrix

open BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" n "]" => (Fin n → Bool)

private lemma sum_fintype_eq {α M : Type*} [AddCommMonoid M]
    {inst₁ inst₂ : Fintype α} (g : α → M) :
    (@Finset.univ α inst₁).sum g = (@Finset.univ α inst₂).sum g :=
  Finset.sum_bij (fun p _ ↦ p) (fun p _ ↦ @Finset.mem_univ _ inst₂ p)
    (fun _ _ _ _ h ↦ h) (fun b _ ↦ ⟨b, @Finset.mem_univ _ inst₁ b, rfl⟩) (fun _ _ ↦ rfl)

/-! ### Testing Scheme and Four-Corner Probability Expansions -/

/-- Binary hypothesis alphabet $\{\mathtt{H}_0, \mathtt{H}_1\}$ for distributed Bayesian
hypothesis testing between $\rho_0$-correlated and $\rho_1$-correlated sources. -/
inductive BayesHypothesis
  /-- Null hypothesis $\mathtt{H}_0$ corresponding to correlation parameter $\rho_0$. -/
  | H0
  /-- Alternative hypothesis $\mathtt{H}_1$ corresponding to correlation parameter $\rho_1$. -/
  | H1
  deriving DecidableEq

/-- Finite-type instance on `BayesHypothesis` enumerating $\{\mathtt{H}_0, \mathtt{H}_1\}$. -/
instance instFintypeBayesHypothesis : Fintype BayesHypothesis where
  elems := {.H0, .H1}
  complete x := by cases x <;> simp

/-- Uniform-prior Bayesian correct decision probability
$\frac{1}{2}\Pr_{\rho_0}[\phi(f(X^n), g(Y^n)) = \mathtt{H}_0] +
\frac{1}{2}\Pr_{\rho_1}[\phi(f(X^n), g(Y^n)) = \mathtt{H}_1]$ for one-bit encoders $f, g$ and
decision rule $\phi$. -/
def bayesCorrectProb (n : ℕ) (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) (f g : Ω[n] → ℝ) (ϕ : ℝ × ℝ → BayesHypothesis) : ℝ :=
  (1 / 2 : ℝ) * (correlatedSourceMeasure (Fin n) ρ₀ hρ₀).real {p | ϕ (f p.1, g p.2) = .H0} +
    (1 / 2 : ℝ) * (correlatedSourceMeasure (Fin n) ρ₁ hρ₁).real {p | ϕ (f p.1, g p.2) = .H1}

lemma bayesCorrectProb_def (n : ℕ) (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) (f g : Ω[n] → ℝ) (ϕ : ℝ × ℝ → BayesHypothesis) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ =
      (1 / 2 : ℝ) * (correlatedSourceMeasure (Fin n) ρ₀ hρ₀).real {p | ϕ (f p.1, g p.2) = .H0} +
        (1 / 2 : ℝ) *
          (correlatedSourceMeasure (Fin n) ρ₁ hρ₁).real {p | ϕ (f p.1, g p.2) = .H1} := rfl

private lemma decision_event_real_eq_sum {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (ϕ : ℝ × ℝ → BayesHypothesis) (c : BayesHypothesis) :
    (correlatedSourceMeasure (Fin n) ρ hρ).real {p | ϕ (f p.1, g p.2) = c} =
      ∑ u : Bool, ∑ v : Bool,
        if ϕ (σ u, σ v) = c then (realOutputJointMeasure f g ρ hρ).real {(σ u, σ v)} else 0 := by
  rw [correlatedSourceMeasure_real_eq_sum]
  have hite : ∀ u v : Bool,
      (if ϕ (σ u, σ v) = c then (realOutputJointMeasure f g ρ hρ).real {(σ u, σ v)} else 0) =
        ∑ p : Ω[n] × Ω[n], if ϕ (σ u, σ v) = c ∧ f p.1 = σ u ∧ g p.2 = σ v then
          ((2 : ℝ) ^ Fintype.card (Fin n))⁻¹ * noiseKernel ρ p.1 p.2 else 0 := fun u v ↦ by
    rw [realOutputJointMeasure_real_singleton, Fintype.card_fin]
    by_cases hc : ϕ (σ u, σ v) = c
    · simp only [hc, true_and, ↓reduceIte]; exact sum_fintype_eq _
    · simp [hc]
  simp only [Fintype.sum_bool]; simp_rw [hite, ← Finset.sum_add_distrib]
  refine (sum_fintype_eq _).trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [Set.indicator_apply, correlatedSourceMeasure_real_singleton, Fintype.card_fin]
  simp only [Set.mem_ofPred_eq]
  have h1m1 : (1 : ℝ) ≠ -1 := by norm_num
  have hm11 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hf p.1 with hx | hx <;> rcases hg p.2 with hy | hy <;>
    simp [boolSign_false, boolSign_true, hx, hy, h1m1, hm11]

/-- Four-corner representation of `bayesCorrectProb` on $\{\pm 1\}^2$ in terms of
`BooleanFunction.realOutputJointMeasure` for Boolean-valued functions $f, g$. -/
theorem bayesCorrectProb_eq_sum_realOutputJointMeasure {n : ℕ} (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (ϕ : ℝ × ℝ → BayesHypothesis) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ =
      (1 / 2 : ℝ) * ∑ u : Bool, ∑ v : Bool,
        if ϕ (σ u, σ v) = .H0 then (realOutputJointMeasure f g ρ₀ hρ₀).real {(σ u, σ v)}
        else (realOutputJointMeasure f g ρ₁ hρ₁).real {(σ u, σ v)} := by
  rw [bayesCorrectProb_def, decision_event_real_eq_sum ρ₀ hρ₀ hf hg ϕ .H0,
    decision_event_real_eq_sum ρ₁ hρ₁ hf hg ϕ .H1, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases hϕ : ϕ (σ u, σ v) <;> simp

/-- Exact expansion of `bayesCorrectProb` on $\{\pm 1\}^2$ for arbitrary Boolean-valued functions
$f, g$ via `BooleanFunction.marginalPos`, `BooleanFunction.marginalNeg`, and
`BooleanFunction.crossCorrCoeff`. -/
theorem bayesCorrectProb_eq_sum_marginal_crossCorrCoeff {n : ℕ} (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (ϕ : ℝ × ℝ → BayesHypothesis) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ =
      (1 / 2 : ℝ) * ∑ u : Bool, ∑ v : Bool,
        ((if u then marginalNeg f else marginalPos f) *
          (if v then marginalNeg g else marginalPos g) +
          σ u * σ v *
            if ϕ (σ u, σ v) = .H0 then crossCorrCoeff f g ρ₀ else crossCorrCoeff f g ρ₁) := by
  rw [bayesCorrectProb_eq_sum_realOutputJointMeasure ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]; congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hϕ : ϕ (σ u, σ v) = .H0 <;> simp only [hϕ, ↓reduceIte]
  · exact realOutputJointMeasure_real_singleton_boolSign hf hg ρ₀ hρ₀ u v
  · exact realOutputJointMeasure_real_singleton_boolSign hf hg ρ₁ hρ₁ u v

/-- Marginal-cancellation identity expressing `bayesCorrectProb` as $1/2$ plus a four-corner
signed sum of `BooleanFunction.crossCorrCoeff` for arbitrary Boolean-valued functions $f, g$. -/
theorem bayesCorrectProb_eq_half_add_crossCorrCoeff {n : ℕ} (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (ϕ : ℝ × ℝ → BayesHypothesis) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ =
      1 / 2 + (1 / 2 : ℝ) * ∑ u : Bool, ∑ v : Bool,
        σ u * σ v *
          (if ϕ (σ u, σ v) = .H0 then crossCorrCoeff f g ρ₀ else crossCorrCoeff f g ρ₁) := by
  rw [bayesCorrectProb_eq_sum_marginal_crossCorrCoeff ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  have hmarg : (∑ u : Bool, ∑ v : Bool,
      (if u then marginalNeg f else marginalPos f) *
        (if v then marginalNeg g else marginalPos g)) = 1 := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, marginalPos_def, marginalNeg_def]
    ring
  simp_rw [Finset.sum_add_distrib, mul_add, hmarg]; ring

/-- Difference of covariance parameters equals one quarter of the product-expectation difference:
$\theta_{\rho_0}(f, g) - \theta_{\rho_1}(f, g) =
\frac{1}{4}(\langle f, T_{\rho_0} g \rangle - \langle f, T_{\rho_1} g \rangle)$. -/
theorem crossCorrCoeff_sub_eq {n : ℕ} (f g : Ω[n] → ℝ) (ρ₀ ρ₁ : ℝ) :
    crossCorrCoeff f g ρ₀ - crossCorrCoeff f g ρ₁ =
      (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)) / 4 := by
  rw [crossCorrCoeff_def, crossCorrCoeff_def]; ring

/-- Difference of $(+1, +1)$-corner probabilities equals one quarter of the product-expectation
difference for arbitrary Boolean-valued functions $f, g$. -/
theorem prob_pos_pos_sub_eq {n : ℕ} (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g) :
    (realOutputJointMeasure f g ρ₀ hρ₀).real {(1, 1)} -
      (realOutputJointMeasure f g ρ₁ hρ₁).real {(1, 1)} =
      (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)) / 4 := by
  have h0 := realOutputJointMeasure_real_singleton_boolSign hf hg ρ₀ hρ₀ false false
  have h1 := realOutputJointMeasure_real_singleton_boolSign hf hg ρ₁ hρ₁ false false
  simp only [boolSign_false, Bool.false_eq_true, ↓reduceIte, one_mul] at h0 h1
  rw [h0, h1, ← crossCorrCoeff_sub_eq]; ring

private lemma bayesCorrectProb_eq_half_add_delta_sum {n : ℕ} (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (ϕ : ℝ × ℝ → BayesHypothesis) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ =
      1 / 2 + ((cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)) / 8) *
        ∑ u : Bool, ∑ v : Bool, if ϕ (σ u, σ v) = .H0 then σ u * σ v else 0 := by
  rw [bayesCorrectProb_eq_half_add_crossCorrCoeff ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  have hrew : ∀ u v : Bool,
      σ u * σ v * (if ϕ (σ u, σ v) = .H0 then crossCorrCoeff f g ρ₀ else crossCorrCoeff f g ρ₁) =
        σ u * σ v * crossCorrCoeff f g ρ₁ +
          (crossCorrCoeff f g ρ₀ - crossCorrCoeff f g ρ₁) *
            (if ϕ (σ u, σ v) = .H0 then σ u * σ v else 0) := fun u v ↦ by split_ifs <;> ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hzero : (∑ u : Bool, ∑ v : Bool, σ u * σ v * crossCorrCoeff f g ρ₁) = 0 := by
    simp only [Fintype.sum_bool, boolSign_false, boolSign_true]; ring
  rw [hzero, zero_add, crossCorrCoeff_sub_eq]; ring

/-! ### Optimal Decision Rule and Four-Case Partition Analysis -/

/-- Optimal Bayesian decision rule $\phi_\Delta^*(u, v)$: selects $\mathtt{H}_0$ iff $u v \ge 0$
when $\Delta \ge 0$, and selects $\mathtt{H}_1$ iff $u v \ge 0$ when $\Delta < 0$. -/
def optDecisionRule (Δ : ℝ) (q : ℝ × ℝ) : BayesHypothesis :=
  if 0 ≤ Δ then (if 0 ≤ q.1 * q.2 then .H0 else .H1) else (if 0 ≤ q.1 * q.2 then .H1 else .H0)

lemma optDecisionRule_def (Δ : ℝ) (q : ℝ × ℝ) : optDecisionRule Δ q =
    if 0 ≤ Δ then (if 0 ≤ q.1 * q.2 then .H0 else .H1)
    else (if 0 ≤ q.1 * q.2 then .H1 else .H0) := rfl

lemma optDecisionRule_of_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (q : ℝ × ℝ) :
    optDecisionRule Δ q = if 0 ≤ q.1 * q.2 then .H0 else .H1 := by
  rw [optDecisionRule_def, ite_eq_left hΔ]

lemma optDecisionRule_of_lt_zero {Δ : ℝ} (hΔ : Δ < 0) (q : ℝ × ℝ) :
    optDecisionRule Δ q = if 0 ≤ q.1 * q.2 then .H1 else .H0 := by
  rw [optDecisionRule_def, ite_eq_right (not_le.mpr hΔ)]

/-- **Diagonal Partition ($u v = 1$)**: outputting $\mathtt{H}_0$ on $\{\pm 1\}^2$ iff $u v = 1$
achieves correct probability $\frac{1}{2} + \frac{\Delta}{4}$. -/
theorem bayesCorrectProb_of_diag_pos {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ϕ : ℝ × ℝ → BayesHypothesis} (hϕ : ∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ σ u * σ v = 1) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ =
      1 / 2 + (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)) / 4 := by
  rw [bayesCorrectProb_eq_half_add_delta_sum ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  simp only [hϕ, Fintype.sum_bool, boolSign_false, boolSign_true]; norm_num; ring

/-- **Diagonal Partition ($u v = -1$)**: outputting $\mathtt{H}_0$ on $\{\pm 1\}^2$ iff $u v = -1$
achieves correct probability $\frac{1}{2} - \frac{\Delta}{4}$. -/
theorem bayesCorrectProb_of_diag_neg {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ϕ : ℝ × ℝ → BayesHypothesis} (hϕ : ∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ σ u * σ v = -1) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ =
      1 / 2 - (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)) / 4 := by
  rw [bayesCorrectProb_eq_half_add_delta_sum ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  simp only [hϕ, Fintype.sum_bool, boolSign_false, boolSign_true]; norm_num; ring

/-- **Vertical Partition**: outputting $\mathtt{H}_0$ on $\{\pm 1\}^2$ iff $u = s$
($s \in \{\pm 1\}$) achieves correct probability $1/2$. -/
theorem bayesCorrectProb_of_fst_eq {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {ϕ : ℝ × ℝ → BayesHypothesis}
    (hϕ : ∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ σ u = s) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ = 1 / 2 := by
  rw [bayesCorrectProb_eq_half_add_delta_sum ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  rcases hs with rfl | rfl <;>
    simp only [hϕ, Fintype.sum_bool, boolSign_false, boolSign_true] <;> norm_num

/-- **Horizontal Partition**: outputting $\mathtt{H}_0$ on $\{\pm 1\}^2$ iff $v = t$
($t \in \{\pm 1\}$) achieves correct probability $1/2$. -/
theorem bayesCorrectProb_of_snd_eq {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {t : ℝ} (ht : t = 1 ∨ t = -1) {ϕ : ℝ × ℝ → BayesHypothesis}
    (hϕ : ∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ σ v = t) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ = 1 / 2 := by
  rw [bayesCorrectProb_eq_half_add_delta_sum ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  rcases ht with rfl | rfl <;>
    simp only [hϕ, Fintype.sum_bool, boolSign_false, boolSign_true] <;> norm_num

/-- **Corner Partition (single corner)**: for $s, t \in \{\pm 1\}$, outputting $\mathtt{H}_0$ on
$\{\pm 1\}^2$ iff $s u = 1$ and $t v = 1$ achieves $\frac{1}{2} + \frac{s t \Delta}{8}$. -/
theorem bayesCorrectProb_of_corner {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {ϕ : ℝ × ℝ → BayesHypothesis}
    (hϕ : ∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ s * σ u = 1 ∧ t * σ v = 1) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ =
      1 / 2 + s * t * (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)) / 8 := by
  rw [bayesCorrectProb_eq_half_add_delta_sum ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp only [hϕ, Fintype.sum_bool, boolSign_false, boolSign_true] <;> norm_num <;> ring

/-- **Corner Partition (three-corner complement)**: for $s, t \in \{\pm 1\}$, outputting
$\mathtt{H}_1$ on $\{\pm 1\}^2$ iff $s u = 1$ and $t v = 1$ achieves
$\frac{1}{2} - \frac{s t \Delta}{8}$. -/
theorem bayesCorrectProb_of_compl_corner {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {ϕ : ℝ × ℝ → BayesHypothesis}
    (hϕ : ∀ u v : Bool, ϕ (σ u, σ v) = .H1 ↔ s * σ u = 1 ∧ t * σ v = 1) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ =
      1 / 2 - s * t * (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)) / 8 := by
  have hH0 : ∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ ¬(s * σ u = 1 ∧ t * σ v = 1) := fun u v ↦ by
    rw [← hϕ u v]; cases ϕ (σ u, σ v) <;> simp
  rw [bayesCorrectProb_eq_half_add_delta_sum ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp only [hH0, Fintype.sum_bool, boolSign_false, boolSign_true] <;> norm_num <;> ring

/-- **Trivial Partition (constant $\mathtt{H}_0$)**: constantly outputting $\mathtt{H}_0$ on
$\{\pm 1\}^2$ achieves correct probability $1/2$. -/
theorem bayesCorrectProb_of_const_H0 {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ϕ : ℝ × ℝ → BayesHypothesis} (hϕ : ∀ u v : Bool, ϕ (σ u, σ v) = .H0) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ = 1 / 2 := by
  rw [bayesCorrectProb_eq_half_add_delta_sum ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  simp only [hϕ, ↓reduceIte, Fintype.sum_bool, boolSign_false, boolSign_true]; ring

/-- **Trivial Partition (constant $\mathtt{H}_1$)**: constantly outputting $\mathtt{H}_1$ on
$\{\pm 1\}^2$ achieves correct probability $1/2$. -/
theorem bayesCorrectProb_of_const_H1 {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ϕ : ℝ × ℝ → BayesHypothesis} (hϕ : ∀ u v : Bool, ϕ (σ u, σ v) = .H1) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ = 1 / 2 := by
  have hne : ∀ u v : Bool, ¬(ϕ (σ u, σ v) = .H0) := fun u v ↦ by rw [hϕ u v]; decide
  rw [bayesCorrectProb_eq_half_add_delta_sum ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ]
  simp only [hne, ↓reduceIte, Fintype.sum_bool, add_zero, mul_zero]

private lemma bayesCorrectProb_optDecisionRule_apply {n : ℕ} (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g) (δ : ℝ) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g (optDecisionRule δ) =
      if 0 ≤ δ then 1 / 2 + (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)) / 4
      else 1 / 2 - (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)) / 4 := by
  split_ifs with hδ
  · refine bayesCorrectProb_of_diag_pos ρ₀ ρ₁ hρ₀ hρ₁ hf hg fun u v ↦ ?_
    rw [optDecisionRule_of_nonneg hδ]
    cases u <;> cases v <;> simp [boolSign_false, boolSign_true] <;> norm_num
  · refine bayesCorrectProb_of_diag_neg ρ₀ ρ₁ hρ₀ hρ₁ hf hg fun u v ↦ ?_
    rw [optDecisionRule_of_lt_zero (not_le.mp hδ)]
    cases u <;> cases v <;> simp [boolSign_false, boolSign_true] <;> norm_num

/-- Exact evaluation of `bayesCorrectProb` under `optDecisionRule` in terms of the expectation
difference $\langle f, T_{\rho_0} g \rangle - \langle f, T_{\rho_1} g \rangle$. -/
theorem bayesCorrectProb_optDecisionRule_eq {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g
        (optDecisionRule (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g))) =
      1 / 2 + (1 / 4 : ℝ) * |cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)| := by
  set Δ := cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)
  rw [bayesCorrectProb_optDecisionRule_apply ρ₀ ρ₁ hρ₀ hρ₁ hf hg Δ]
  split_ifs with hΔ <;> [rw [abs_of_nonneg hΔ]; rw [abs_of_neg (not_le.mp hΔ)]] <;> ring

/-- Exact evaluation of `bayesCorrectProb` under `optDecisionRule` in terms of the
$(+1, +1)$-corner probability difference $|p_0 - p_1|$. -/
theorem bayesCorrectProb_optDecisionRule_eq_prob_sub {n : ℕ} (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g
        (optDecisionRule (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g))) =
      1 / 2 + |(realOutputJointMeasure f g ρ₀ hρ₀).real {(1, 1)} -
        (realOutputJointMeasure f g ρ₁ hρ₁).real {(1, 1)}| := by
  rw [bayesCorrectProb_optDecisionRule_eq ρ₀ ρ₁ hρ₀ hρ₁ hf hg,
    prob_pos_pos_sub_eq ρ₀ ρ₁ hρ₀ hρ₁ hf hg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

private lemma decisionRule_four_cases (ϕ : ℝ × ℝ → BayesHypothesis) :
    (∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ σ u * σ v = 1) ∨
    (∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ σ u * σ v = -1) ∨
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ σ u = s) ∨
    (∃ t : ℝ, (t = 1 ∨ t = -1) ∧ ∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ σ v = t) ∨
    (∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      ∀ u v : Bool, ϕ (σ u, σ v) = .H0 ↔ s * σ u = 1 ∧ t * σ v = 1) ∨
    (∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      ∀ u v : Bool, ϕ (σ u, σ v) = .H1 ↔ s * σ u = 1 ∧ t * σ v = 1) ∨
    (∀ u v : Bool, ϕ (σ u, σ v) = .H0) ∨ (∀ u v : Bool, ϕ (σ u, σ v) = .H1) := by
  have hc0 : ∀ {c : BayesHypothesis} {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1),
      (∀ u v : Bool, ϕ (σ u, σ v) = c ↔ s * σ u = 1 ∧ t * σ v = 1) →
      ∃ s' t' : ℝ, (s' = 1 ∨ s' = -1) ∧ (t' = 1 ∨ t' = -1) ∧
        ∀ u v : Bool, ϕ (σ u, σ v) = c ↔ s' * σ u = 1 ∧ t' * σ v = 1 :=
    fun hs ht h ↦ ⟨_, _, hs, ht, h⟩
  cases h00 : ϕ (1, 1) <;> cases h01 : ϕ (1, -1) <;>
    cases h10 : ϕ (-1, 1) <;> cases h11 : ϕ (-1, -1)
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl fun u v ↦ by
      cases u <;> cases v <;> simpa [boolSign_false, boolSign_true] using ‹_›
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl <| hc0 (.inr rfl) (.inr rfl) fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl <| hc0 (.inr rfl) (.inl rfl) fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inr <| .inl ⟨1, .inl rfl, fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl <| hc0 (.inl rfl) (.inr rfl) fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inr <| .inr <| .inl ⟨1, .inl rfl, fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num⟩
  · exact .inl fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inr <| .inr <| .inr <| .inl <| hc0 (.inl rfl) (.inl rfl) fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl <| hc0 (.inl rfl) (.inl rfl) fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inl fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inr <| .inr <| .inl ⟨-1, .inr rfl, fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inl <| hc0 (.inl rfl) (.inr rfl) fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inr <| .inl ⟨-1, .inr rfl, fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inl <| hc0 (.inr rfl) (.inl rfl) fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inr <| .inr <| .inr <| .inl <| hc0 (.inr rfl) (.inr rfl) fun u v ↦ by
      cases u <;> cases v <;> simp [boolSign_false, boolSign_true, h00, h01, h10, h11] <;> norm_num
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr fun u v ↦ by
      cases u <;> cases v <;> simpa [boolSign_false, boolSign_true] using ‹_›

/-- **Optimality of `optDecisionRule`**: for any Boolean-valued functions $f, g$ and any decision
rule $\phi : \mathbb{R} \times \mathbb{R} \to \mathrm{BayesHypothesis}$, `optDecisionRule`
maximizes `bayesCorrectProb`. -/
theorem bayesCorrectProb_le_optDecisionRule {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (ϕ : ℝ × ℝ → BayesHypothesis) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ ≤
      bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g
        (optDecisionRule (cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g))) := by
  rw [bayesCorrectProb_optDecisionRule_eq ρ₀ ρ₁ hρ₀ hρ₁ hf hg]
  set Δ := cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)
  have hle := le_abs_self Δ; have hneg := neg_le_abs Δ; have hnn := abs_nonneg Δ
  rcases decisionRule_four_cases ϕ with hdiag1 | hdiag2 | ⟨s, hs, hfst⟩ | ⟨t, ht, hsnd⟩ |
    ⟨s, t, hs, ht, hcor⟩ | ⟨s, t, hs, ht, hccor⟩ | hc0 | hc1
  · rw [bayesCorrectProb_of_diag_pos ρ₀ ρ₁ hρ₀ hρ₁ hf hg hdiag1]; linarith
  · rw [bayesCorrectProb_of_diag_neg ρ₀ ρ₁ hρ₀ hρ₁ hf hg hdiag2]; linarith
  · rw [bayesCorrectProb_of_fst_eq ρ₀ ρ₁ hρ₀ hρ₁ hf hg hs hfst]; linarith
  · rw [bayesCorrectProb_of_snd_eq ρ₀ ρ₁ hρ₀ hρ₁ hf hg ht hsnd]; linarith
  · rw [bayesCorrectProb_of_corner ρ₀ ρ₁ hρ₀ hρ₁ hf hg hs ht hcor]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith
  · rw [bayesCorrectProb_of_compl_corner ρ₀ ρ₁ hρ₀ hρ₁ hf hg hs ht hccor]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith
  · rw [bayesCorrectProb_of_const_H0 ρ₀ ρ₁ hρ₀ hρ₁ hf hg hc0]; linarith
  · rw [bayesCorrectProb_of_const_H1 ρ₀ ρ₁ hρ₀ hρ₁ hf hg hc1]; linarith

/-! ### Optimal Boolean Encoders for Distributed Bayesian Hypothesis Testing -/

/-- Upper bound `bayesCorrectProb ≤ 1/2 + |crossCorrCoeff f g ρ₀ - crossCorrCoeff f g ρ₁|` for
arbitrary Boolean-valued encoders $f, g$ and decision rule $\phi$. -/
theorem bayesCorrectProb_le_half_add_abs_crossCorrCoeff_sub {n : ℕ} (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) (ϕ : ℝ × ℝ → BayesHypothesis) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ ≤
      1 / 2 + |crossCorrCoeff f g ρ₀ - crossCorrCoeff f g ρ₁| := by
  refine (bayesCorrectProb_le_optDecisionRule ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ).trans_eq ?_
  rw [bayesCorrectProb_optDecisionRule_eq ρ₀ ρ₁ hρ₀ hρ₁ hf hg, crossCorrCoeff_sub_eq, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring

/-- Walsh–Fourier triangle inequality for $|\theta_{\rho_0}(f, g) - \theta_{\rho_1}(f, g)|$. -/
theorem abs_crossCorrCoeff_sub_le_sum_fourierCoeff {n : ℕ} (f g : Ω[n] → ℝ) (ρ₀ ρ₁ : ℝ) :
    |crossCorrCoeff f g ρ₀ - crossCorrCoeff f g ρ₁| ≤
      (1 / 4 : ℝ) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
        |fourierCoeff f S * fourierCoeff g S| * |ρ₀ ^ S.card - ρ₁ ^ S.card| := by
  rw [crossCorrCoeff_eq_sum, crossCorrCoeff_eq_sum, ← sub_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), ← Finset.sum_sub_distrib, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun S _ ↦ ?_)) (by norm_num)
  rw [show ρ₀ ^ S.card * fourierCoeff f S * fourierCoeff g S -
      ρ₁ ^ S.card * fourierCoeff f S * fourierCoeff g S =
      (fourierCoeff f S * fourierCoeff g S) * (ρ₀ ^ S.card - ρ₁ ^ S.card) by ring, abs_mul]

private lemma sum_nonempty_abs_fourierCoeff_mul_le_one {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
      |fourierCoeff f S * fourierCoeff g S|) ≤ 1 := by
  simp_rw [abs_mul]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans ?_
  exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun S ↦ |fourierCoeff f S|) (fun S ↦ |fourierCoeff g S|)).trans_eq
    (by simp_rw [sq_abs, ← parseval, hf.cubeExpect_sq, hg.cubeExpect_sq, Real.sqrt_one, mul_one])

/-- Cauchy–Schwarz and Parseval upper bound on the Walsh–Fourier weighted power-difference sum. -/
theorem sum_abs_fourierCoeff_mul_pow_sub_le {n : ℕ} (ρ₀ ρ₁ : ℝ) {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
      |fourierCoeff f S * fourierCoeff g S| * |ρ₀ ^ S.card - ρ₁ ^ S.card|) ≤
      sSup ((fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) '' Set.Icc 1 n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs : (Finset.univ.filter (fun S : Finset (Fin 0) ↦ S.Nonempty)) = ∅ := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro ⟨i, -⟩; exact Fin.elim0 i
    rw [hs, Finset.sum_empty, Set.Icc_eq_empty (by omega), Set.image_empty, Real.sSup_empty]
  · let s := Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty)
    set M := sSup ((fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) '' Set.Icc 1 n)
    have hM_nn : 0 ≤ M := (abs_nonneg (ρ₀ ^ 1 - ρ₁ ^ 1)).trans
      (le_csSup ((Set.finite_Icc 1 n).image _).bddAbove ⟨1, ⟨le_rfl, hn⟩, rfl⟩)
    calc (∑ S ∈ s, |fourierCoeff f S * fourierCoeff g S| * |ρ₀ ^ S.card - ρ₁ ^ S.card|)
        ≤ ∑ S ∈ s, |fourierCoeff f S * fourierCoeff g S| * M :=
          Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
            (le_csSup ((Set.finite_Icc 1 n).image _).bddAbove
              ⟨S.card, ⟨(Finset.mem_filter.mp hS).2.card_pos, by simpa using S.card_le_univ⟩, rfl⟩)
            (abs_nonneg _)
      _ = (∑ S ∈ s, |fourierCoeff f S * fourierCoeff g S|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (sum_nonempty_abs_fourierCoeff_mul_le_one hf hg) hM_nn
      _ = M := one_mul M

/-- **Bayesian Hypothesis Testing Upper Bound**: for $\rho_0, \rho_1 \in [-1, 1]$, any
Boolean-valued encoders $f, g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{\pm 1\}$, and any
decision rule $\phi$,
$\mathrm{Pc}(f, g, \phi) \le \frac{1}{2} + \frac{1}{4}\sup_{1 \le k \le n} |\rho_0^k - \rho_1^k|$.
-/
theorem bayesCorrectProb_le_max_pow_sub (n : ℕ) (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (ϕ : ℝ × ℝ → BayesHypothesis) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f g ϕ ≤
      1 / 2 + (1 / 4 : ℝ) * sSup ((fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) '' Set.Icc 1 n) := by
  linarith [bayesCorrectProb_le_half_add_abs_crossCorrCoeff_sub ρ₀ ρ₁ hρ₀ hρ₁ hf hg ϕ,
    abs_crossCorrCoeff_sub_le_sum_fourierCoeff f g ρ₀ ρ₁,
    sum_abs_fourierCoeff_mul_pow_sub_le ρ₀ ρ₁ hf hg]

private lemma sSup_pow_sub_eq_of_isMaxOn {n kStar : ℕ} (ρ₀ ρ₁ : ℝ) (hkStar : kStar ∈ Set.Icc 1 n)
    (hmax : ∀ k ∈ Set.Icc 1 n, |ρ₀ ^ k - ρ₁ ^ k| ≤ |ρ₀ ^ kStar - ρ₁ ^ kStar|) :
    sSup ((fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) '' Set.Icc 1 n) = |ρ₀ ^ kStar - ρ₁ ^ kStar| :=
  le_antisymm (csSup_le ⟨_, ⟨kStar, hkStar, rfl⟩⟩ fun _ ⟨k, hk, hr⟩ ↦ hr ▸ hmax k hk)
    (le_csSup ((Set.finite_Icc 1 n).image _).bddAbove ⟨kStar, hkStar, rfl⟩)

/-- For a Boolean-valued level-$k$ function $f$ ($k > 0$),
$\theta_\rho(f, f) = \frac{1}{4}\rho^k$. -/
theorem crossCorrCoeff_self_of_isLevelK {n k : ℕ} (hk : 0 < k) {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hfk : IsLevelK k f) (ρ : ℝ) :
    crossCorrCoeff f f ρ = (1 / 4 : ℝ) * ρ ^ k := by
  rw [crossCorrCoeff_def, hfk.fourierCoeff_empty_of_pos hk, ← noiseStab_def,
    hfk.noiseStab_eq_of_isBoolValued hk hf ρ]; ring

/-- When $\rho_1^{k^\star} \le \rho_0^{k^\star}$, `optDecisionRule (ρ₀ ^ kStar - ρ₁ ^ kStar)`
outputs $\mathtt{H}_0$ on $\{\pm 1\}^2$ when $u v = 1$ and $\mathtt{H}_1$ when $u v = -1$. -/
theorem optDecisionRule_pow_sub_of_ge {kStar : ℕ} {ρ₀ ρ₁ : ℝ} (hge : ρ₁ ^ kStar ≤ ρ₀ ^ kStar)
    (u v : Bool) : optDecisionRule (ρ₀ ^ kStar - ρ₁ ^ kStar) (σ u, σ v) =
      if σ u * σ v = 1 then .H0 else .H1 := by
  rw [optDecisionRule_of_nonneg (sub_nonneg.mpr hge)]
  cases u <;> cases v <;> simp [boolSign_false, boolSign_true] <;> norm_num

/-- When $\rho_0^{k^\star} < \rho_1^{k^\star}$, `optDecisionRule (ρ₀ ^ kStar - ρ₁ ^ kStar)`
outputs $\mathtt{H}_1$ on $\{\pm 1\}^2$ when $u v = 1$ and $\mathtt{H}_0$ when $u v = -1$. -/
theorem optDecisionRule_pow_sub_of_lt {kStar : ℕ} {ρ₀ ρ₁ : ℝ} (hlt : ρ₀ ^ kStar < ρ₁ ^ kStar)
    (u v : Bool) : optDecisionRule (ρ₀ ^ kStar - ρ₁ ^ kStar) (σ u, σ v) =
      if σ u * σ v = 1 then .H1 else .H0 := by
  rw [optDecisionRule_of_lt_zero (sub_neg.mpr hlt)]
  cases u <;> cases v <;> simp [boolSign_false, boolSign_true] <;> norm_num

/-- **Equality Attainment by Level-$k^\star$ Boolean Functions**: when $k^\star \in [1, n]$
maximizes $|\rho_0^k - \rho_1^k|$ over $1 \le k \le n$ and $f = g$ is any level-$k^\star$
Boolean-valued function paired with `optDecisionRule (ρ₀ ^ kStar - ρ₁ ^ kStar)`,
`bayesCorrectProb` attains $\frac{1}{2} + \frac{1}{4}\sup_{1 \le k \le n} |\rho_0^k - \rho_1^k|$. -/
theorem bayesCorrectProb_eq_of_isLevelK {n kStar : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) (hkStar : kStar ∈ Set.Icc 1 n)
    (hmax : ∀ k ∈ Set.Icc 1 n, |ρ₀ ^ k - ρ₁ ^ k| ≤ |ρ₀ ^ kStar - ρ₁ ^ kStar|)
    {f : Ω[n] → ℝ} (hf : IsBoolValued f) (hfk : IsLevelK kStar f) :
    bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f f (optDecisionRule (ρ₀ ^ kStar - ρ₁ ^ kStar)) =
      1 / 2 + (1 / 4 : ℝ) * sSup ((fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) '' Set.Icc 1 n) := by
  have hstab0 : cubeInner f (noiseOp ρ₀ f) = ρ₀ ^ kStar := by
    rw [← noiseStab_def]; exact hfk.noiseStab_eq_of_isBoolValued hkStar.1 hf ρ₀
  have hstab1 : cubeInner f (noiseOp ρ₁ f) = ρ₁ ^ kStar := by
    rw [← noiseStab_def]; exact hfk.noiseStab_eq_of_isBoolValued hkStar.1 hf ρ₁
  rw [← hstab0, ← hstab1, bayesCorrectProb_optDecisionRule_eq ρ₀ ρ₁ hρ₀ hρ₁ hf hf,
    hstab0, hstab1, sSup_pow_sub_eq_of_isMaxOn ρ₀ ρ₁ hkStar hmax]

/-- Unconditional existence of a level-$k^\star$ Boolean testing scheme attaining the optimal
Bayesian correct decision probability whenever $1 \le n$. -/
theorem exists_isLevelK_bayesCorrectProb_eq_max_pow_sub {n : ℕ} (hn : 1 ≤ n) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ (kStar : ℕ) (f : Ω[n] → ℝ) (ϕ : ℝ × ℝ → BayesHypothesis),
      kStar ∈ Set.Icc 1 n ∧ IsBoolValued f ∧ IsLevelK kStar f ∧
      bayesCorrectProb n ρ₀ ρ₁ hρ₀ hρ₁ f f ϕ =
        1 / 2 + (1 / 4 : ℝ) * sSup ((fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) '' Set.Icc 1 n) := by
  obtain ⟨kStar, hkStar_mem, hmax_mem⟩ := (Finset.Icc 1 n).exists_max_image
    (fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hkStar : kStar ∈ Set.Icc 1 n := Finset.mem_Icc.mp hkStar_mem
  have hmax : ∀ k ∈ Set.Icc 1 n, |ρ₀ ^ k - ρ₁ ^ k| ≤ |ρ₀ ^ kStar - ρ₁ ^ kStar| :=
    fun k hk ↦ hmax_mem k (Finset.mem_Icc.mpr hk)
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
    (show kStar ≤ (Finset.univ : Finset (Fin n)).card by simpa using hkStar.2)
  have hf_bool : IsBoolValued (walshChar S) := fun x ↦ walshChar_eq_one_or_neg_one S x
  have hf_lvl : IsLevelK kStar (walshChar S) := hScard ▸ isLevelK_walshChar S
  exact ⟨kStar, walshChar S, optDecisionRule (ρ₀ ^ kStar - ρ₁ ^ kStar), hkStar, hf_bool, hf_lvl,
    bayesCorrectProb_eq_of_isLevelK ρ₀ ρ₁ hρ₀ hρ₁ hkStar hmax hf_bool hf_lvl⟩

/-! ### Maximal Correlation Difference and Walsh Spectral Diagonalization -/

private lemma expect_mul_correlatedSourcePMF {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f g : Ω[n] → ℝ) :
    (∑ p : Ω[n] × Ω[n], (correlatedSourcePMF (Fin n) ρ hρ p).toReal * f p.1 * g p.2) =
      cubeInner f (noiseOp ρ g) := by
  rw [Fintype.sum_prod_type]
  have htoReal : ∀ x y : Ω[n], (correlatedSourcePMF (Fin n) ρ hρ (x, y)).toReal =
      ((2 : ℝ) ^ n)⁻¹ * noiseKernel ρ x y := fun x y ↦ by
    rw [correlatedSourcePMF_apply, Fintype.card_fin,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (noiseKernel_nonneg (abs_le.mpr hρ) x y))]
  simp_rw [htoReal]; rw [cubeInner_def, cubeExpect_def, Fintype.card_fin, div_eq_inv_mul,
    Finset.mul_sum]
  refine (sum_fintype_eq _).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [noiseOp_eq_sum_noiseKernel, Finset.mul_sum, Finset.mul_sum]
  exact (sum_fintype_eq _).trans (Finset.sum_congr rfl fun y _ ↦ by ring)

/-- **Maximal Correlation Difference Bound for Boolean Functions**: for $\rho_0, \rho_1 \in [-1, 1]$
and Boolean-valued $f, g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{\pm 1\}$,
$|\langle f, T_{\rho_0} g \rangle - \langle f, T_{\rho_1} g \rangle| \le
\mathrm{maxCorrDiff}(P_{\rho_0}, P_{\rho_1})$. -/
theorem abs_crossExpect_sub_le_maxCorrDiff {n : ℕ} (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g) :
    |cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g)| ≤
      InformationTheory.maxCorrDiff
        (correlatedSourcePMF (Fin n) ρ₀ hρ₀) (correlatedSourcePMF (Fin n) ρ₁ hρ₁) := by
  have hfst : (correlatedSourcePMF (Fin n) ρ₀ hρ₀).map Prod.fst =
      (correlatedSourcePMF (Fin n) ρ₁ hρ₁).map Prod.fst := by
    rw [correlatedSourcePMF_fst, correlatedSourcePMF_fst]
  have hsnd : (correlatedSourcePMF (Fin n) ρ₀ hρ₀).map Prod.snd =
      (correlatedSourcePMF (Fin n) ρ₁ hρ₁).map Prod.snd := by
    rw [correlatedSourcePMF_snd, correlatedSourcePMF_snd]
  have hfb : ∀ x : Ω[n], |f x| ≤ 1 := fun x ↦ by rcases hf x with h | h <;> simp [h]
  have hgb : ∀ y : Ω[n], |g y| ≤ 1 := fun y ↦ by rcases hg y with h | h <;> simp [h]
  rw [← expect_mul_correlatedSourcePMF ρ₀ hρ₀ f g, ← expect_mul_correlatedSourcePMF ρ₁ hρ₁ f g,
    ← Finset.sum_sub_distrib, show (∑ p : Ω[n] × Ω[n],
      ((correlatedSourcePMF (Fin n) ρ₀ hρ₀ p).toReal * f p.1 * g p.2 -
        (correlatedSourcePMF (Fin n) ρ₁ hρ₁ p).toReal * f p.1 * g p.2)) =
      ∑ p : Ω[n] × Ω[n], ((correlatedSourcePMF (Fin n) ρ₀ hρ₀ p).toReal -
        (correlatedSourcePMF (Fin n) ρ₁ hρ₁ p).toReal) * f p.1 * g p.2 from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact InformationTheory.abs_expect_mul_sub_expect_mul_le_maxCorrDiff hfst hsnd f g hfb hgb

/-- Binary noise-semigroup transition matrix
$\mathbf{T}_\rho = \begin{bmatrix} \frac{1+\rho}{2} & \frac{1-\rho}{2} \\
\frac{1-\rho}{2} & \frac{1+\rho}{2} \end{bmatrix}$ indexed by $\mathrm{Bool}$. -/
def binarySemigroupMatrix (ρ : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a b ↦ if a = b then (1 + ρ) / 2 else (1 - ρ) / 2

lemma binarySemigroupMatrix_def (ρ : ℝ) : binarySemigroupMatrix ρ =
    Matrix.of fun a b : Bool ↦ if a = b then (1 + ρ) / 2 else (1 - ρ) / 2 := rfl

@[simp] lemma binarySemigroupMatrix_apply (ρ : ℝ) (a b : Bool) :
    binarySemigroupMatrix ρ a b = if a = b then (1 + ρ) / 2 else (1 - ρ) / 2 := rfl

/-- Normalized $2 \times 2$ Hadamard matrix
$\mathbf{U} = \frac{1}{\sqrt{2}} \begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$ indexed by
$\mathrm{Bool}$ (`false` $= 0$, `true` $= 1$). -/
def hadamardTwo : Matrix Bool Bool ℝ :=
  Matrix.of fun a b ↦ (1 / Real.sqrt 2) * if a && b then -1 else 1

lemma hadamardTwo_def :
    hadamardTwo = Matrix.of fun a b : Bool ↦ (1 / Real.sqrt 2) * if a && b then -1 else 1 := rfl

@[simp] lemma hadamardTwo_apply (a b : Bool) :
    hadamardTwo a b = (1 / Real.sqrt 2) * if a && b then -1 else 1 := rfl

/-- `hadamardTwo` is symmetric: $\mathbf{U}^\top = \mathbf{U}$. -/
@[simp] theorem hadamardTwo_transpose : hadamardTwoᵀ = hadamardTwo := by
  ext a b; simp [Bool.and_comm]

private lemma hadamardTwo_mem_orthogonalGroup : hadamardTwo ∈ Matrix.orthogonalGroup Bool ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext a c
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases c <;> simp <;> field_simp [hne] <;> linarith [hsq]

/-- Orthogonality identity $\mathbf{U}\mathbf{U}^\top = I_2$ for `hadamardTwo`. -/
theorem hadamardTwo_mul_transpose_self : hadamardTwo * hadamardTwoᵀ = 1 := by
  have h := hadamardTwo_mem_orthogonalGroup; rw [Matrix.mem_orthogonalGroup_iff] at h
  simpa [Matrix.star_eq_conjTranspose] using h

/-- Orthogonality identity $\mathbf{U}^\top \mathbf{U} = I_2$ for `hadamardTwo`. -/
theorem hadamardTwo_transpose_mul_self : hadamardTwoᵀ * hadamardTwo = 1 := by
  simpa only [hadamardTwo_transpose] using hadamardTwo_mul_transpose_self

/-- **Spectral Decomposition of `binarySemigroupMatrix`**:
$\mathbf{T}_\rho = \mathbf{U}\,\mathrm{diag}(1, \rho)\,\mathbf{U}^\top$. -/
theorem binarySemigroupMatrix_eq_hadamard_mul (ρ : ℝ) : binarySemigroupMatrix ρ =
    hadamardTwo * Matrix.diagonal (fun b : Bool ↦ if b then ρ else 1) * hadamardTwoᵀ := by
  ext a c
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.mul_diagonal, hadamardTwo_apply, Matrix.transpose_apply,
    binarySemigroupMatrix_apply]
  cases a <;> cases c <;> simp <;> field_simp [hne] <;> rw [hsq] <;> ring

private lemma noiseKernel_eq_prod_binarySemigroupMatrix :
    ∀ {n : ℕ} (ρ : ℝ) (x y : Ω[n]),
      noiseKernel ρ x y = ∏ i : Fin n, binarySemigroupMatrix ρ (x i) (y i)
  | 0, ρ, _, _ => by simp [noiseKernel_def]
  | n + 1, ρ, x, y => by
      let x' : Ω[n] := fun i ↦ x i.succ; let y' : Ω[n] := fun i ↦ y i.succ
      have hkron : Matrix.kroneckerMap (· * ·) (binarySemigroupMatrix ρ)
            (Matrix.of fun u v : Ω[n] ↦ noiseKernel ρ u v) (x 0, x') (y 0, y') =
          binarySemigroupMatrix ρ (x 0) (y 0) * noiseKernel ρ x' y' := by
        rw [Matrix.kroneckerMap_apply, Matrix.of_apply]
      have hhead : (1 + ρ * σ (x 0) * σ (y 0)) / 2 = binarySemigroupMatrix ρ (x 0) (y 0) := by
        cases x 0 <;> cases y 0 <;> simp [boolSign_false, boolSign_true] <;> ring
      rw [noiseKernel_def, Fin.prod_univ_succ, hhead, show (∏ i : Fin n,
          (1 + ρ * σ (x i.succ) * σ (y i.succ)) / 2) = noiseKernel ρ x' y' from rfl,
        ← hkron, Matrix.kroneckerMap_apply, Matrix.of_apply,
        noiseKernel_eq_prod_binarySemigroupMatrix ρ x' y', Fin.prod_univ_succ]

/-- Exact evaluation of `InformationTheory.corrDiffMatrix` on correlated Boolean sources:
$\mathbf{D}(x, y) = K_{\rho_0}(x, y) - K_{\rho_1}(x, y)$. -/
theorem corrDiffMatrix_correlatedSourcePMF_eq (n : ℕ) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    InformationTheory.corrDiffMatrix
        (correlatedSourcePMF (Fin n) ρ₀ hρ₀) (correlatedSourcePMF (Fin n) ρ₁ hρ₁) =
      Matrix.of fun x y : Ω[n] ↦ noiseKernel ρ₀ x y - noiseKernel ρ₁ x y := by
  ext x y
  rw [InformationTheory.corrDiffMatrix_apply, Matrix.of_apply, correlatedSourcePMF_apply,
    correlatedSourcePMF_apply, correlatedSourcePMF_fst_apply, correlatedSourcePMF_snd_apply,
    Fintype.card_fin,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (noiseKernel_nonneg (abs_le.mpr hρ₀) x y)),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (noiseKernel_nonneg (abs_le.mpr hρ₁) x y)),
    ENNReal.toReal_ofReal (by positivity), ← sq, Real.sqrt_sq (by positivity)]
  field_simp [show ((2 : ℝ) ^ n)⁻¹ ≠ 0 by positivity]

/-- Tensor-product representation of `InformationTheory.corrDiffMatrix` via coordinatewise products
of `binarySemigroupMatrix`. -/
theorem corrDiffMatrix_correlatedSourcePMF_eq_prod_binarySemigroupMatrix (n : ℕ) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    InformationTheory.corrDiffMatrix
        (correlatedSourcePMF (Fin n) ρ₀ hρ₀) (correlatedSourcePMF (Fin n) ρ₁ hρ₁) =
      Matrix.of fun x y : Ω[n] ↦ (∏ i : Fin n, binarySemigroupMatrix ρ₀ (x i) (y i)) -
        (∏ i : Fin n, binarySemigroupMatrix ρ₁ (x i) (y i)) := by
  rw [corrDiffMatrix_correlatedSourcePMF_eq]; ext x y
  simp [noiseKernel_eq_prod_binarySemigroupMatrix]

/-- Normalized Walsh character matrix $\mathbf{U}_n(x, S) := 2^{-n/2}\chi_S(x)$ indexed by
$(\mathrm{Fin}\,n \to \mathrm{Bool}) \times \mathrm{Finset}(\mathrm{Fin}\,n)$. -/
def walshNormalizedMatrix (n : ℕ) : Matrix Ω[n] (Finset (Fin n)) ℝ :=
  Matrix.of fun x S ↦ (2 : ℝ) ^ (-(n : ℝ) / 2) * walshChar S x

lemma walshNormalizedMatrix_def (n : ℕ) : walshNormalizedMatrix n =
    Matrix.of fun x (S : Finset (Fin n)) ↦ (2 : ℝ) ^ (-(n : ℝ) / 2) * walshChar S x := rfl

@[simp] lemma walshNormalizedMatrix_apply (n : ℕ) (x : Ω[n]) (S : Finset (Fin n)) :
    walshNormalizedMatrix n x S = (2 : ℝ) ^ (-(n : ℝ) / 2) * walshChar S x := rfl

private lemma rpow_neg_half_mul_self (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by
    ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- Coordinatewise Hadamard product representation of `walshNormalizedMatrix`:
$\mathbf{U}_n(x, S) = \prod_{i : \mathrm{Fin}\,n} \mathbf{U}(x_i, \mathbf{1}_{i \in S})$. -/
theorem walshNormalizedMatrix_apply_eq_prod_hadamardTwo (n : ℕ) (x : Ω[n]) (S : Finset (Fin n)) :
    walshNormalizedMatrix n x S = ∏ i : Fin n, hadamardTwo (x i) (decide (i ∈ S)) := by
  simp_rw [hadamardTwo_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    walshNormalizedMatrix_apply]
  have hscale : (1 / Real.sqrt 2) ^ n = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    have h1 : 1 / Real.sqrt 2 = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_div]
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hchar : (∏ i : Fin n, if x i && decide (i ∈ S) then (-1 : ℝ) else 1) = walshChar S x := by
    rw [walshChar_def, ← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      cases x i <;> simp [hi, boolSign_false, boolSign_true]
    · intro i _ hi; simp [hi]
  rw [hscale, hchar]

/-- Column-orthogonality $\mathbf{U}_n^\top \mathbf{U}_n = I$ of `walshNormalizedMatrix`. -/
theorem walshNormalizedMatrix_transpose_mul_self (n : ℕ) :
    (walshNormalizedMatrix n)ᵀ * walshNormalizedMatrix n = 1 := by
  ext S T; rw [Matrix.mul_apply]
  have hterm : ∀ x : Ω[n], (walshNormalizedMatrix n)ᵀ S x * walshNormalizedMatrix n x T =
      ((2 : ℝ) ^ n)⁻¹ * (walshChar S x * walshChar T x) := fun x ↦ by
    simp only [Matrix.transpose_apply, walshNormalizedMatrix_apply]
    linear_combination (walshChar S x * walshChar T x) * rpow_neg_half_mul_self n
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_walshChar_mul_walshChar S T, Fintype.card_fin, Matrix.one_apply]
  split_ifs <;> [exact inv_mul_cancel₀ (by positivity); exact mul_zero _]

/-- Row-orthogonality $\mathbf{U}_n \mathbf{U}_n^\top = I$ of `walshNormalizedMatrix`. -/
theorem walshNormalizedMatrix_mul_transpose_self (n : ℕ) :
    walshNormalizedMatrix n * (walshNormalizedMatrix n)ᵀ = 1 := by
  ext x y; rw [Matrix.mul_apply]
  have hterm : ∀ S : Finset (Fin n), walshNormalizedMatrix n x S * (walshNormalizedMatrix n)ᵀ S y =
      ((2 : ℝ) ^ n)⁻¹ * (walshChar S x * walshChar S y) := fun S ↦ by
    simp only [Matrix.transpose_apply, walshNormalizedMatrix_apply]
    linear_combination (walshChar S x * walshChar S y) * rpow_neg_half_mul_self n
  simp_rw [hterm, ← Finset.mul_sum, walshChar_def, ← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add, Matrix.one_apply]
  split_ifs with hxy
  · subst hxy
    have hsq : ∀ i : Fin n, 1 + σ (x i) * σ (x i) = (2 : ℝ) := fun i ↦ by
      cases x i <;> norm_num [boolSign_false, boolSign_true]
    simp_rw [hsq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact inv_mul_cancel₀ (by positivity)
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by by_contra! hall; exact hxy (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    cases hxi : x i <;> cases hyi : y i <;>
      first | exact absurd (hxi.trans hyi.symm) hi | norm_num [boolSign_false, boolSign_true]

/-- **Walsh Spectral Decomposition of `corrDiffMatrix`**:
$\mathbf{D} = \mathbf{U}_n\,\mathrm{diag}(\rho_0^{|S|} - \rho_1^{|S|})\,\mathbf{U}_n^\top$. -/
theorem corrDiffMatrix_eq_walshNormalizedMatrix_mul (n : ℕ) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    InformationTheory.corrDiffMatrix
        (correlatedSourcePMF (Fin n) ρ₀ hρ₀) (correlatedSourcePMF (Fin n) ρ₁ hρ₁) =
      walshNormalizedMatrix n *
        Matrix.diagonal (fun S : Finset (Fin n) ↦ ρ₀ ^ S.card - ρ₁ ^ S.card) *
        (walshNormalizedMatrix n)ᵀ := by
  rw [corrDiffMatrix_correlatedSourcePMF_eq]; ext x y
  rw [Matrix.of_apply, noiseKernel_eq_sum_walshChar, noiseKernel_eq_sum_walshChar,
    Fintype.card_fin, ← sub_div, ← Finset.sum_sub_distrib, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, walshNormalizedMatrix_apply]
  rw [div_eq_inv_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  linear_combination
    -((ρ₀ ^ S.card - ρ₁ ^ S.card) * walshChar S x * walshChar S y) * rpow_neg_half_mul_self n

/-- **Walsh Orthogonal Diagonalization of `corrDiffMatrix`**:
$\mathbf{U}_n^\top \mathbf{D} \mathbf{U}_n = \mathrm{diag}(\rho_0^{|S|} - \rho_1^{|S|})$. -/
theorem walshNormalizedMatrix_transpose_mul_corrDiffMatrix_mul (n : ℕ) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    (walshNormalizedMatrix n)ᵀ * InformationTheory.corrDiffMatrix
        (correlatedSourcePMF (Fin n) ρ₀ hρ₀) (correlatedSourcePMF (Fin n) ρ₁ hρ₁) *
      walshNormalizedMatrix n =
      Matrix.diagonal (fun S : Finset (Fin n) ↦ ρ₀ ^ S.card - ρ₁ ^ S.card) := by
  rw [corrDiffMatrix_eq_walshNormalizedMatrix_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    walshNormalizedMatrix_transpose_mul_self, one_mul, Matrix.mul_assoc,
    walshNormalizedMatrix_transpose_mul_self, mul_one]

/-- Multiplicity of Walsh eigenvalue $\rho_0^k - \rho_1^k$: the number of subsets
$S \subseteq \mathrm{Fin}\,n$ of cardinality $k$ equals $\binom{n}{k}$. -/
theorem card_finset_card_eq_choose (n k : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k)).card = Nat.choose n k := by
  rw [Finset.univ_filter_card_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma cubeExpect_sq_of_uniformSum {n : ℕ} {h : Ω[n] → ℝ} {μ : PMF Ω[n]}
    (hμ : ∀ x : Ω[n], μ x = ENNReal.ofReal ((2 : ℝ) ^ Fintype.card (Fin n))⁻¹)
    (hh2 : ∑ x : Ω[n], (μ x).toReal * h x ^ 2 = 1) : cubeExpect (fun x ↦ h x ^ 2) = 1 := by
  rw [cubeExpect_def, Fintype.card_fin, div_eq_inv_mul, Finset.mul_sum,
    sum_fintype_eq (inst₁ := instFintypeBoolCube) (inst₂ := Pi.instFintype)]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hh2
  rw [hμ x, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]

/-- **Exact Maximal Correlation Difference of Correlated Boolean Sources**:
$\mathrm{maxCorrDiff}(P_{\rho_0}, P_{\rho_1}) = \sup_{1 \le k \le n} |\rho_0^k - \rho_1^k|$. -/
theorem maxCorrDiff_correlatedSourcePMF_eq (n : ℕ) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    InformationTheory.maxCorrDiff
        (correlatedSourcePMF (Fin n) ρ₀ hρ₀) (correlatedSourcePMF (Fin n) ρ₁ hρ₁) =
      sSup ((fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) '' Set.Icc 1 n) := by
  set P₀ := correlatedSourcePMF (Fin n) ρ₀ hρ₀; set P₁ := correlatedSourcePMF (Fin n) ρ₁ hρ₁
  set M := sSup ((fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) '' Set.Icc 1 n)
  refine le_antisymm ?_ ?_
  · have hM_nn : 0 ≤ M := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    rw [InformationTheory.maxCorrDiff_def]
    refine Real.sSup_le (fun r ⟨f, g, _, _, hf2, hg2, hr⟩ ↦ ?_) hM_nn
    have hf2' := cubeExpect_sq_of_uniformSum (correlatedSourcePMF_fst_apply (Fin n) ρ₀ hρ₀) hf2
    have hg2' := cubeExpect_sq_of_uniformSum (correlatedSourcePMF_snd_apply (Fin n) ρ₀ hρ₀) hg2
    have hbilin : (∑ p : Ω[n] × Ω[n], ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2) =
        ∑ S : Finset (Fin n), ((walshNormalizedMatrix n)ᵀ * InformationTheory.corrDiffMatrix P₀ P₁ *
          walshNormalizedMatrix n) S S * fourierCoeff f S * fourierCoeff g S := by
      have hsub : (∑ p : Ω[n] × Ω[n], ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2) =
          cubeInner f (noiseOp ρ₀ g) - cubeInner f (noiseOp ρ₁ g) := by
        rw [← expect_mul_correlatedSourcePMF ρ₀ hρ₀ f g,
          ← expect_mul_correlatedSourcePMF ρ₁ hρ₁ f g, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub, walshNormalizedMatrix_transpose_mul_corrDiffMatrix_mul, plancherel, plancherel,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Matrix.diagonal_apply_eq, fourierCoeff_noiseOp, fourierCoeff_noiseOp]; ring
    rw [hr, hbilin, walshNormalizedMatrix_transpose_mul_corrDiffMatrix_mul]
    have hcs : (∑ S : Finset (Fin n), |fourierCoeff f S| * |fourierCoeff g S|) ≤ 1 :=
      (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun S ↦ |fourierCoeff f S|)
        (fun S ↦ |fourierCoeff g S|)).trans_eq
        (by simp_rw [sq_abs, ← parseval, hf2', hg2', Real.sqrt_one, mul_one])
    calc |∑ S : Finset (Fin n),
          Matrix.diagonal (fun T : Finset (Fin n) ↦ ρ₀ ^ T.card - ρ₁ ^ T.card) S S *
            fourierCoeff f S * fourierCoeff g S|
        ≤ ∑ S : Finset (Fin n),
            |(ρ₀ ^ S.card - ρ₁ ^ S.card) * fourierCoeff f S * fourierCoeff g S| := by
          simp_rw [Matrix.diagonal_apply_eq]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : Finset (Fin n), M * (|fourierCoeff f S| * |fourierCoeff g S|) := by
          refine Finset.sum_le_sum fun S _ ↦ ?_; rw [abs_mul, abs_mul, mul_assoc]
          by_cases hS : S.Nonempty
          · exact mul_le_mul_of_nonneg_right (le_csSup ((Set.finite_Icc 1 n).image _).bddAbove
              ⟨S.card, ⟨hS.card_pos, by simpa using S.card_le_univ⟩, rfl⟩) (by positivity)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
            simp only [Finset.card_empty, pow_zero, sub_self, abs_zero, zero_mul]; positivity
      _ = M * ∑ S : Finset (Fin n), |fourierCoeff f S| * |fourierCoeff g S| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hcs hM_nn
      _ = M := mul_one M
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [M, Set.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Set.image_empty, Real.sSup_empty]
      exact InformationTheory.maxCorrDiff_nonneg P₀ P₁
    · refine csSup_le ⟨_, ⟨1, ⟨le_rfl, hn⟩, rfl⟩⟩ fun _ ⟨k, hk, hr⟩ ↦ hr ▸ ?_
      obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
        (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using hk.2)
      have hf_bool : IsBoolValued (walshChar S) := fun x ↦ walshChar_eq_one_or_neg_one S x
      have hf_lvl : IsLevelK k (walshChar S) := hScard ▸ isLevelK_walshChar S
      have hbound := abs_crossExpect_sub_le_maxCorrDiff ρ₀ ρ₁ hρ₀ hρ₁ hf_bool hf_bool
      rwa [← noiseStab_def, ← noiseStab_def, hf_lvl.noiseStab_eq_of_isBoolValued hk.1 hf_bool ρ₀,
        hf_lvl.noiseStab_eq_of_isBoolValued hk.1 hf_bool ρ₁] at hbound

/-- Largest singular value $\sigma_1(\mathbf{D})$ of `InformationTheory.corrDiffMatrix` for
correlated Boolean sources equals $\sup_{1 \le k \le n} |\rho_0^k - \rho_1^k|$. -/
theorem singularValues_zero_corrDiffMatrix_correlatedSourcePMF (n : ℕ) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    (Matrix.toEuclideanLin (InformationTheory.corrDiffMatrix
      (correlatedSourcePMF (Fin n) ρ₀ hρ₀)
      (correlatedSourcePMF (Fin n) ρ₁ hρ₁))).singularValues 0 =
      sSup ((fun k : ℕ ↦ |ρ₀ ^ k - ρ₁ ^ k|) '' Set.Icc 1 n) := by
  have hfst : (correlatedSourcePMF (Fin n) ρ₀ hρ₀).map Prod.fst =
      (correlatedSourcePMF (Fin n) ρ₁ hρ₁).map Prod.fst := by simp [correlatedSourcePMF_fst]
  have hsnd : (correlatedSourcePMF (Fin n) ρ₀ hρ₀).map Prod.snd =
      (correlatedSourcePMF (Fin n) ρ₁ hρ₁).map Prod.snd := by simp [correlatedSourcePMF_snd]
  rw [← InformationTheory.maxCorrDiff_eq_singularValue hfst hsnd,
    maxCorrDiff_correlatedSourcePMF_eq]

/-- **Sharpness of the Maximal Correlation Difference Bound**: when $k^\star \in [1, n]$ maximizes
$|\rho_0^k - \rho_1^k|$ over $1 \le k \le n$, any level-$k^\star$ Boolean-valued function $f = g$
attains $\mathrm{maxCorrDiff}(P_{\rho_0}, P_{\rho_1})$. -/
theorem abs_crossExpect_sub_eq_maxCorrDiff_of_isLevelK {n kStar : ℕ} (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) (hkStar : kStar ∈ Set.Icc 1 n)
    (hmax : ∀ k ∈ Set.Icc 1 n, |ρ₀ ^ k - ρ₁ ^ k| ≤ |ρ₀ ^ kStar - ρ₁ ^ kStar|)
    {f : Ω[n] → ℝ} (hf : IsBoolValued f) (hfk : IsLevelK kStar f) :
    |cubeInner f (noiseOp ρ₀ f) - cubeInner f (noiseOp ρ₁ f)| =
      InformationTheory.maxCorrDiff
        (correlatedSourcePMF (Fin n) ρ₀ hρ₀) (correlatedSourcePMF (Fin n) ρ₁ hρ₁) := by
  rw [← noiseStab_def, ← noiseStab_def, hfk.noiseStab_eq_of_isBoolValued hkStar.1 hf ρ₀,
    hfk.noiseStab_eq_of_isBoolValued hkStar.1 hf ρ₁, maxCorrDiff_correlatedSourcePMF_eq,
    sSup_pow_sub_eq_of_isMaxOn ρ₀ ρ₁ hkStar hmax]

end Papers.arxiv_2607_28162
