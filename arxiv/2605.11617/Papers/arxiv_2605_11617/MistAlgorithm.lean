module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phu-Hoa Pham, Chi-Nguyen Tran, Nguyen Lam
   Phu Quy, Dao Sy Duy Minh, Huynh Trung Kiet, Long Tran-Thanh, "MIST: Reliable Streaming
   Decision Trees for Online Class-Incremental Learning via McDiarmid Bound", arXiv:2605.11617
   (v3), https://arxiv.org/abs/2605.11617. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2605_11617.BayesianInheritance
public import Papers.arxiv_2605_11617.SplitCriterion
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MIST Algorithms, MIST-K Leaf Likelihoods, and Sketch Memory Scaling

Formalizes the operational MIST leaf update, split operator, MIST-K likelihood estimators, and
sketch memory scaling guarantees for `arXiv:2605.11617v3` under standard Lean axioms.

## Main declarations

- MIST-K leaf prior, categorical/continuous likelihoods, inter-quantile spacing, and log-scores:
  `mistkDirichletPrior`, `log_mistkDirichletPrior`, `mistkCatLikelihood`, `mistkIQS`,
  `mistkContLikelihood`, `log_mistkContLikelihood`, `mistkScore`, `mistkLogScore`,
  `exp_mistkLogScore_eq_mistkScore`, `mistkLogScore_lt_iff_mistkScore_lt`.
- Online Welford accumulators and continuous split child parameter operators:
  `welfordUpdateMean`, `welfordUpdateM2`, `welfordUpdateMean_eq`, `welfordUpdateM2_eq`,
  `splitMeanLeft`, `splitMeanRight`, `splitVarLeft`, `splitVarRight`,
  `splitMean_law_of_total_expectation`.
- GapTest sketch threshold guarantee and sketch memory sparsity bounds:
  `mistGapTest_sketch_guarantee`, `sketchMemory_le_worstCase`,
  `sketchMemory_lt_worstCase_of_purified`.
- Joint non-vacuity witness: `mistAlgorithm_nonvacuous`.

## Source correspondence

`arXiv:2605.11617v3`:
- `sections/framework.tex:82-115, 196-222` and
  `sections/appendix.tex:12-61`: online Welford updates, continuous split
  moments, and GapTest integration with candidate midpoint thresholds.
- `sections/framework.tex:143-150` and `sections/appendix.tex:539-562`: per-leaf active-class
  sketch memory complexity and sketch memory
  sparsity bounds; as noted in `sections/framework.tex:146-150` and
  `sections/appendix.tex:549-558`, local class sparsity can reduce storage relative to the worst
  case when useful partitions form, while neither sparsity nor decreasing total memory is
  guaranteed.
- `sections/framework.tex:170-181` and
  `sections/appendix.tex:63-103`: MIST-K Dirichlet class prior,
  categorical Laplace likelihood, local inter-quantile spacing, continuous CDF finite-difference
  likelihood, log-space prior/likelihood decompositions, and Naive Bayes log-score equivalence.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_11617

/-! ### MIST-K leaf prior, likelihoods, and Naive Bayes log-scores -/

section MistKLikelihood

/-- Smoothed Dirichlet class prior `(counts c + eps) / ∑ c', (counts c' + eps)`. -/
def mistkDirichletPrior {C : Type*} [Fintype C] (counts : C → ℝ) (eps : ℝ) (c : C) : ℝ :=
  (counts c + eps) / ∑ c', (counts c' + eps)

/-- Definitional unfolding of `mistkDirichletPrior`. -/
theorem mistkDirichletPrior_def {C : Type*} [Fintype C] (counts : C → ℝ) (eps : ℝ) (c : C) :
    mistkDirichletPrior counts eps c = (counts c + eps) / ∑ c', (counts c' + eps) := by rfl

/-- The smoothed Dirichlet class prior is strictly positive when `0 < eps` and counts are
nonnegative. -/
theorem mistkDirichletPrior_pos {C : Type*} [Fintype C] (counts : C → ℝ) {eps : ℝ}
    (heps : 0 < eps) (hcounts : ∀ c', 0 ≤ counts c') (c : C) :
    0 < mistkDirichletPrior counts eps c := by
  rw [mistkDirichletPrior_def]
  have hnum : 0 < counts c + eps := add_pos_of_nonneg_of_pos (hcounts c) heps
  have hden : 0 < ∑ c' : C, (counts c' + eps) :=
    Finset.sum_pos (fun c' _ ↦ add_pos_of_nonneg_of_pos (hcounts c') heps) ⟨c, Finset.mem_univ c⟩
  exact div_pos hnum hden

/-- The smoothed Dirichlet class prior is at most `1` when `0 < eps` and counts are
nonnegative. -/
theorem mistkDirichletPrior_le_one {C : Type*} [Fintype C] (counts : C → ℝ) {eps : ℝ}
    (heps : 0 < eps) (hcounts : ∀ c', 0 ≤ counts c') (c : C) :
    mistkDirichletPrior counts eps c ≤ 1 := by
  rw [mistkDirichletPrior_def]
  have hden : 0 < ∑ c' : C, (counts c' + eps) :=
    Finset.sum_pos (fun c' _ ↦ add_pos_of_nonneg_of_pos (hcounts c') heps) ⟨c, Finset.mem_univ c⟩
  refine (div_le_one hden).mpr ?_
  exact Finset.single_le_sum (f := fun c' ↦ counts c' + eps)
    (fun c' _ ↦ (add_pos_of_nonneg_of_pos (hcounts c') heps).le) (Finset.mem_univ c)

/-- The smoothed Dirichlet class priors sum to `1` over all classes in a nonempty finite type. -/
theorem sum_mistkDirichletPrior_eq_one {C : Type*} [Fintype C] [Nonempty C]
    (counts : C → ℝ) {eps : ℝ} (heps : 0 < eps) (hcounts : ∀ c', 0 ≤ counts c') :
    ∑ c : C, mistkDirichletPrior counts eps c = 1 := by
  simp only [mistkDirichletPrior_def, ← Finset.sum_div]
  have hden : 0 < ∑ c' : C, (counts c' + eps) :=
    Finset.sum_pos (fun c' _ ↦ add_pos_of_nonneg_of_pos (hcounts c') heps) Finset.univ_nonempty
  exact div_self hden.ne'

/-- Log-space smoothed Dirichlet class prior decomposition:
`Real.log (mistkDirichletPrior counts eps c) =`
`Real.log (counts c + eps) - Real.log (∑ c', (counts c' + eps))`. -/
theorem log_mistkDirichletPrior {C : Type*} [Fintype C] (counts : C → ℝ) {eps : ℝ}
    (heps : 0 < eps) (hcounts : ∀ c', 0 ≤ counts c') (c : C) :
    Real.log (mistkDirichletPrior counts eps c) =
      Real.log (counts c + eps) - Real.log (∑ c', (counts c' + eps)) := by
  rw [mistkDirichletPrior_def]
  have hnum : 0 < counts c + eps := add_pos_of_nonneg_of_pos (hcounts c) heps
  have hden : 0 < ∑ c' : C, (counts c' + eps) :=
    Finset.sum_pos (fun c' _ ↦ add_pos_of_nonneg_of_pos (hcounts c') heps) ⟨c, Finset.mem_univ c⟩
  exact Real.log_div hnum.ne' hden.ne'

/-- Smoothed categorical Bernoulli feature likelihood
`(matchCount + eps) / (totalCount + 2 * eps)`. -/
def mistkCatLikelihood (matchCount totalCount eps : ℝ) : ℝ :=
  (matchCount + eps) / (totalCount + 2 * eps)

/-- Definitional unfolding of `mistkCatLikelihood`. -/
theorem mistkCatLikelihood_def (matchCount totalCount eps : ℝ) :
    mistkCatLikelihood matchCount totalCount eps =
      (matchCount + eps) / (totalCount + 2 * eps) := by rfl

/-- The smoothed categorical feature likelihood is strictly positive for nonnegative counts and
strictly positive smoothing `eps`. -/
theorem mistkCatLikelihood_pos {matchCount totalCount eps : ℝ} (heps : 0 < eps)
    (hm : 0 ≤ matchCount) (htot : 0 ≤ totalCount) :
    0 < mistkCatLikelihood matchCount totalCount eps := by
  rw [mistkCatLikelihood_def]
  exact div_pos (by linarith) (by linarith)

/-- The smoothed categorical feature likelihood is strictly less than `1` when `0 < eps` and
`0 ≤ matchCount ≤ totalCount`. -/
theorem mistkCatLikelihood_lt_one {matchCount totalCount eps : ℝ} (heps : 0 < eps)
    (hm : 0 ≤ matchCount) (hle : matchCount ≤ totalCount) :
    mistkCatLikelihood matchCount totalCount eps < 1 := by
  rw [mistkCatLikelihood_def]
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Complementary categorical counts yield smoothed Bernoulli likelihoods summing to `1`. -/
theorem mistkCatLikelihood_add_complement {m₀ m₁ totalCount eps : ℝ} (heps : 0 < eps)
    (htot : 0 ≤ totalCount) (hsum : m₀ + m₁ = totalCount) :
    mistkCatLikelihood m₀ totalCount eps + mistkCatLikelihood m₁ totalCount eps = 1 := by
  rw [mistkCatLikelihood_def, mistkCatLikelihood_def, ← add_div]
  have hden : totalCount + 2 * eps ≠ 0 := by linarith
  field_simp [hden]
  linarith

/-- Local inter-quantile spacing `qFn (min (cdfVal x + h₀) 1) - qFn (max (cdfVal x - h₀) 0)`. -/
def mistkIQS (qFn : ℝ → ℝ) (cdfVal : ℝ → ℝ) (h₀ x : ℝ) : ℝ :=
  qFn (min (cdfVal x + h₀) 1) - qFn (max (cdfVal x - h₀) 0)

/-- Definitional unfolding of `mistkIQS`. -/
theorem mistkIQS_def (qFn : ℝ → ℝ) (cdfVal : ℝ → ℝ) (h₀ x : ℝ) :
    mistkIQS qFn cdfVal h₀ x =
      qFn (min (cdfVal x + h₀) 1) - qFn (max (cdfVal x - h₀) 0) := by rfl

/-- The local inter-quantile spacing is nonnegative whenever the quantile function is monotone on
`[0, 1]`, the CDF value lies in `[0, 1]`, and `0 ≤ h₀`. -/
theorem mistkIQS_nonneg {qFn cdfVal : ℝ → ℝ} {h₀ x : ℝ}
    (hq : MonotoneOn qFn (Set.Icc 0 1)) (hcdf0 : 0 ≤ cdfVal x) (hcdf1 : cdfVal x ≤ 1)
    (hh₀ : 0 ≤ h₀) :
    0 ≤ mistkIQS qFn cdfVal h₀ x := by
  rw [mistkIQS_def, sub_nonneg]
  have hlo : max (cdfVal x - h₀) 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  have hhi : min (cdfVal x + h₀) 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩
  have hle : max (cdfVal x - h₀) 0 ≤ min (cdfVal x + h₀) 1 :=
    max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num))
  exact hq hlo hhi hle

/-- Smoothed continuous feature likelihood from finite-difference CDF evaluations:
`(cdfFn (x + h) - cdfFn (x - h) + eps) / (2 * h + eps)`. -/
def mistkContLikelihood (cdfFn : ℝ → ℝ) (x h eps : ℝ) : ℝ :=
  (cdfFn (x + h) - cdfFn (x - h) + eps) / (2 * h + eps)

/-- Definitional unfolding of `mistkContLikelihood`. -/
theorem mistkContLikelihood_def (cdfFn : ℝ → ℝ) (x h eps : ℝ) :
    mistkContLikelihood cdfFn x h eps =
      (cdfFn (x + h) - cdfFn (x - h) + eps) / (2 * h + eps) := by rfl

/-- The smoothed continuous feature likelihood is strictly positive for any monotone CDF,
nonnegative bandwidth `h`, and positive smoothing `eps`. -/
theorem mistkContLikelihood_pos {cdfFn : ℝ → ℝ} (hcdf : Monotone cdfFn) (x : ℝ) {h eps : ℝ}
    (hh : 0 ≤ h) (heps : 0 < eps) :
    0 < mistkContLikelihood cdfFn x h eps := by
  rw [mistkContLikelihood_def]
  have hmono : cdfFn (x - h) ≤ cdfFn (x + h) := hcdf (by linarith)
  exact div_pos (by linarith) (by linarith)

/-- At zero local bandwidth, smoothing regularizes the continuous likelihood to `1`. -/
theorem mistkContLikelihood_zero_bandwidth (cdfFn : ℝ → ℝ) (x : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    mistkContLikelihood cdfFn x 0 eps = 1 := by
  rw [mistkContLikelihood_def]
  simp only [add_zero, sub_zero, sub_self, zero_add, mul_zero]
  exact div_self heps

/-- Any `[0, 1]`-valued CDF produces a continuous likelihood bounded above by
`(1 + eps) / (2 * h + eps)`. -/
theorem mistkContLikelihood_le_one_div {cdfFn : ℝ → ℝ}
    (hcdf : ∀ y, 0 ≤ cdfFn y ∧ cdfFn y ≤ 1) (x : ℝ) {h eps : ℝ}
    (hh : 0 ≤ h) (heps : 0 < eps) :
    mistkContLikelihood cdfFn x h eps ≤ (1 + eps) / (2 * h + eps) := by
  rw [mistkContLikelihood_def]
  have hlo : 0 ≤ cdfFn (x - h) := (hcdf (x - h)).1
  have hhi : cdfFn (x + h) ≤ 1 := (hcdf (x + h)).2
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Whenever the CDF increment across `[x - h, x + h]` is at most `2 * h`, the smoothed
continuous likelihood is at most `1`. -/
theorem mistkContLikelihood_le_one_of_sub_le {cdfFn : ℝ → ℝ} {x h eps : ℝ}
    (hsub : cdfFn (x + h) - cdfFn (x - h) ≤ 2 * h) (hh : 0 ≤ h) (heps : 0 < eps) :
    mistkContLikelihood cdfFn x h eps ≤ 1 := by
  rw [mistkContLikelihood_def]
  exact (div_le_one (by linarith)).mpr (by linarith)

/-- Uniform CDF sketch approximation error `ε_sk` propagates to the continuous likelihood with
Lipschitz factor `2 / (2 * h + eps)`. -/
theorem abs_mistkContLikelihood_sub_le {cdfHat cdfTrue : ℝ → ℝ} {ε_sk : ℝ}
    (herr : ∀ y, |cdfHat y - cdfTrue y| ≤ ε_sk) (x : ℝ) {h eps : ℝ}
    (hh : 0 ≤ h) (heps : 0 < eps) :
    |mistkContLikelihood cdfHat x h eps - mistkContLikelihood cdfTrue x h eps| ≤
      2 * ε_sk / (2 * h + eps) := by
  have hden : 0 < 2 * h + eps := by linarith
  have hdiff : mistkContLikelihood cdfHat x h eps - mistkContLikelihood cdfTrue x h eps =
      ((cdfHat (x + h) - cdfTrue (x + h)) - (cdfHat (x - h) - cdfTrue (x - h))) /
        (2 * h + eps) := by
    rw [mistkContLikelihood_def, mistkContLikelihood_def]
    field_simp [hden.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hden]
  refine div_le_div_of_nonneg_right ?_ hden.le
  calc |(cdfHat (x + h) - cdfTrue (x + h)) - (cdfHat (x - h) - cdfTrue (x - h))|
      ≤ |cdfHat (x + h) - cdfTrue (x + h)| + |cdfHat (x - h) - cdfTrue (x - h)| := abs_sub _ _
    _ ≤ ε_sk + ε_sk := add_le_add (herr (x + h)) (herr (x - h))
    _ = 2 * ε_sk := by ring

/-- Log-space smoothed continuous feature likelihood decomposition:
`Real.log (mistkContLikelihood cdfFn x h eps) =`
`Real.log (cdfFn (x + h) - cdfFn (x - h) + eps) - Real.log (2 * h + eps)`. -/
theorem log_mistkContLikelihood {cdfFn : ℝ → ℝ} (hcdf : Monotone cdfFn) (x : ℝ) {h eps : ℝ}
    (hh : 0 ≤ h) (heps : 0 < eps) :
    Real.log (mistkContLikelihood cdfFn x h eps) =
      Real.log (cdfFn (x + h) - cdfFn (x - h) + eps) - Real.log (2 * h + eps) := by
  rw [mistkContLikelihood_def]
  have hmono : cdfFn (x - h) ≤ cdfFn (x + h) := hcdf (by linarith)
  exact Real.log_div (by linarith) (by linarith)

/-- Multiplicative Naive Bayes posterior score
`mistkDirichletPrior counts eps c * ∏ j, featLik c j`. -/
def mistkScore {C J : Type*} [Fintype C] [Fintype J]
    (counts : C → ℝ) (featLik : C → J → ℝ) (eps : ℝ) (c : C) : ℝ :=
  mistkDirichletPrior counts eps c * ∏ j : J, featLik c j

/-- Definitional unfolding of `mistkScore`. -/
theorem mistkScore_def {C J : Type*} [Fintype C] [Fintype J]
    (counts : C → ℝ) (featLik : C → J → ℝ) (eps : ℝ) (c : C) :
    mistkScore counts featLik eps c =
      mistkDirichletPrior counts eps c * ∏ j : J, featLik c j := by rfl

/-- Additive Naive Bayes log-posterior score
`log (mistkDirichletPrior counts eps c) + ∑ j, log (featLik c j)`. -/
def mistkLogScore {C J : Type*} [Fintype C] [Fintype J]
    (counts : C → ℝ) (featLik : C → J → ℝ) (eps : ℝ) (c : C) : ℝ :=
  Real.log (mistkDirichletPrior counts eps c) + ∑ j : J, Real.log (featLik c j)

/-- Definitional unfolding of `mistkLogScore`. -/
theorem mistkLogScore_def {C J : Type*} [Fintype C] [Fintype J]
    (counts : C → ℝ) (featLik : C → J → ℝ) (eps : ℝ) (c : C) :
    mistkLogScore counts featLik eps c =
      Real.log (mistkDirichletPrior counts eps c) + ∑ j : J, Real.log (featLik c j) := by rfl

/-- Positivity of `mistkScore` under positive smoothing, nonnegative counts, and strictly positive
feature likelihoods. -/
theorem mistkScore_pos {C J : Type*} [Fintype C] [Fintype J]
    (counts : C → ℝ) (featLik : C → J → ℝ) {eps : ℝ} (heps : 0 < eps)
    (hcounts : ∀ c', 0 ≤ counts c') {c : C} (hfeat : ∀ j, 0 < featLik c j) :
    0 < mistkScore counts featLik eps c := by
  rw [mistkScore_def]
  exact mul_pos (mistkDirichletPrior_pos counts heps hcounts c)
    (Finset.prod_pos fun j _ ↦ hfeat j)

/-- Exponentiating `mistkLogScore` recovers `mistkScore` exactly whenever all feature likelihoods
are strictly positive. -/
theorem exp_mistkLogScore_eq_mistkScore {C J : Type*} [Fintype C] [Fintype J]
    (counts : C → ℝ) (featLik : C → J → ℝ) {eps : ℝ} (heps : 0 < eps)
    (hcounts : ∀ c', 0 ≤ counts c') {c : C} (hfeat : ∀ j, 0 < featLik c j) :
    Real.exp (mistkLogScore counts featLik eps c) = mistkScore counts featLik eps c := by
  rw [mistkLogScore_def, mistkScore_def, Real.exp_add,
    Real.exp_log (mistkDirichletPrior_pos counts heps hcounts c), Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log (hfeat j)

/-- Log-score comparison preserves exact strict ordering of multiplicative Naive Bayes scores. -/
theorem mistkLogScore_lt_iff_mistkScore_lt {C J : Type*} [Fintype C] [Fintype J]
    (counts : C → ℝ) (featLik : C → J → ℝ) {eps : ℝ} (heps : 0 < eps)
    (hcounts : ∀ c', 0 ≤ counts c') {c₁ c₂ : C}
    (hfeat₁ : ∀ j, 0 < featLik c₁ j) (hfeat₂ : ∀ j, 0 < featLik c₂ j) :
    mistkLogScore counts featLik eps c₁ < mistkLogScore counts featLik eps c₂ ↔
      mistkScore counts featLik eps c₁ < mistkScore counts featLik eps c₂ := by
  rw [← Real.exp_lt_exp, exp_mistkLogScore_eq_mistkScore counts featLik heps hcounts hfeat₁,
    exp_mistkLogScore_eq_mistkScore counts featLik heps hcounts hfeat₂]

end MistKLikelihood

/-! ### Online Welford accumulators and continuous split inheritance operators -/

section WelfordAndSplit

/-- Online Welford update for the empirical mean after `n` prior observations. -/
def welfordUpdateMean (n : ℕ) (μ x : ℝ) : ℝ :=
  μ + (x - μ) / (n + 1 : ℝ)

/-- Definitional unfolding of `welfordUpdateMean`. -/
theorem welfordUpdateMean_def (n : ℕ) (μ x : ℝ) :
    welfordUpdateMean n μ x = μ + (x - μ) / (n + 1 : ℝ) := by rfl

/-- Online Welford update for the sum of squared deviations `M2` after `n` prior observations. -/
def welfordUpdateM2 (n : ℕ) (μ m2 x : ℝ) : ℝ :=
  m2 + (x - μ) * (x - welfordUpdateMean n μ x)

/-- Definitional unfolding of `welfordUpdateM2`. -/
theorem welfordUpdateM2_def (n : ℕ) (μ m2 x : ℝ) :
    welfordUpdateM2 n μ m2 x = m2 + (x - μ) * (x - welfordUpdateMean n μ x) := by rfl

/-- First-observation Welford mean update from `(n, μ) = (0, 0)` equals `x`. -/
theorem welfordUpdateMean_zero (x : ℝ) : welfordUpdateMean 0 0 x = x := by
  rw [welfordUpdateMean_def]
  norm_num

/-- First-observation Welford `M2` update from `(n, μ, m2) = (0, 0, 0)` equals `0`. -/
theorem welfordUpdateM2_zero (x : ℝ) : welfordUpdateM2 0 0 0 x = 0 := by
  rw [welfordUpdateM2_def, welfordUpdateMean_zero]
  ring

/-- First-observation Welford mean update from `(n, μ) = (0, 0)` matches the empirical mean of
`Fin.snoc a x` for `a : Fin 0 → ℝ`. -/
theorem welfordUpdateMean_zero_eq (a : Fin 0 → ℝ) (x : ℝ) :
    welfordUpdateMean 0 0 x =
      (∑ i : Fin 1, Fin.snoc (α := fun _ ↦ ℝ) a x i) / (0 + 1 : ℝ) := by
  rw [welfordUpdateMean_zero, Fin.sum_univ_one]
  change x = Fin.snoc (α := fun _ ↦ ℝ) a x (Fin.last 0) / (0 + 1 : ℝ)
  rw [Fin.snoc_last]
  ring

/-- First-observation Welford `M2` update from `(n, μ, m2) = (0, 0, 0)` matches the sum of
squared deviations of `Fin.snoc a x` for `a : Fin 0 → ℝ`. -/
theorem welfordUpdateM2_zero_eq (a : Fin 0 → ℝ) (x : ℝ) :
    welfordUpdateM2 0 0 0 x =
      ∑ i : Fin 1, (Fin.snoc (α := fun _ ↦ ℝ) a x i -
        (∑ j : Fin 1, Fin.snoc (α := fun _ ↦ ℝ) a x j) / (0 + 1 : ℝ)) ^ 2 := by
  rw [welfordUpdateM2_zero]
  simp only [Fin.sum_univ_one]
  change 0 = (Fin.snoc (α := fun _ ↦ ℝ) a x (Fin.last 0) -
    Fin.snoc (α := fun _ ↦ ℝ) a x (Fin.last 0) / (0 + 1 : ℝ)) ^ 2
  rw [Fin.snoc_last]
  ring

/-- For any nonempty prefix `a : Fin n → ℝ` (`1 ≤ n`), Welford's mean update computes the exact
empirical mean of `Fin.snoc a x`. -/
theorem welfordUpdateMean_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (x : ℝ) :
    welfordUpdateMean n ((∑ i : Fin n, a i) / (n : ℝ)) x =
      (∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ ℝ) a x i) / (n + 1 : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [welfordUpdateMean_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  field_simp [hn0, hn1]
  ring

/-- For any nonempty prefix `a : Fin n → ℝ` (`1 ≤ n`), Welford's `M2` update computes the exact
sum of squared deviations of `Fin.snoc a x` around its updated empirical mean. -/
theorem welfordUpdateM2_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (x : ℝ) :
    welfordUpdateM2 n ((∑ i : Fin n, a i) / (n : ℝ))
      (∑ i : Fin n, (a i - (∑ j : Fin n, a j) / (n : ℝ)) ^ 2) x =
      ∑ i : Fin (n + 1),
        (Fin.snoc (α := fun _ ↦ ℝ) a x i -
          (∑ j : Fin (n + 1), Fin.snoc (α := fun _ ↦ ℝ) a x j) / (n + 1 : ℝ)) ^ 2 := by
  set S : ℝ := ∑ i : Fin n, a i
  set μ : ℝ := S / (n : ℝ)
  set m2 : ℝ := ∑ i : Fin n, (a i - μ) ^ 2
  set μ' : ℝ := welfordUpdateMean n μ x
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hmean : (∑ j : Fin (n + 1), Fin.snoc (α := fun _ ↦ ℝ) a x j) / (n + 1 : ℝ) = μ' :=
    (welfordUpdateMean_eq hn a x).symm
  have hsum_dev : ∑ i : Fin n, (a i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hnμ : (n : ℝ) * μ = S := by dsimp [μ]; field_simp [hn0]
    linarith
  have hpref : ∑ i : Fin n, (a i - μ') ^ 2 = m2 + (n : ℝ) * (μ' - μ) ^ 2 := by
    calc ∑ i : Fin n, (a i - μ') ^ 2
        = ∑ i : Fin n, ((a i - μ) ^ 2 - 2 * (μ' - μ) * (a i - μ) + (μ' - μ) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin n, ((a i - μ) ^ 2 - 2 * (μ' - μ) * (a i - μ))) +
          ∑ _i : Fin n, (μ' - μ) ^ 2 := Finset.sum_add_distrib
      _ = m2 - 2 * (μ' - μ) * (∑ i : Fin n, (a i - μ)) + (n : ℝ) * (μ' - μ) ^ 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
      _ = m2 + (n : ℝ) * (μ' - μ) ^ 2 := by rw [hsum_dev, mul_zero, sub_zero]
  have hstep : (n : ℝ) * (μ' - μ) ^ 2 + (x - μ') ^ 2 = (x - μ) * (x - μ') := by
    dsimp [μ', welfordUpdateMean]
    field_simp [hn1]
    ring
  rw [hmean, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hpref, welfordUpdateM2_def]
  change m2 + (x - μ) * (x - μ') = m2 + (n : ℝ) * (μ' - μ) ^ 2 + (x - μ') ^ 2
  linarith

/-- Left-child truncated-Gaussian mean update formula. -/
def splitMeanLeft (μ σ v : ℝ) : ℝ :=
  μ - σ * (gaussianPDFReal 0 1 ((v - μ) / σ) / cdf (gaussianReal 0 1) ((v - μ) / σ))

/-- Definitional unfolding of `splitMeanLeft`. -/
theorem splitMeanLeft_def (μ σ v : ℝ) :
    splitMeanLeft μ σ v =
      μ - σ * (gaussianPDFReal 0 1 ((v - μ) / σ) / cdf (gaussianReal 0 1) ((v - μ) / σ)) := by
  rfl

/-- Right-child truncated-Gaussian mean update formula. -/
def splitMeanRight (μ σ v : ℝ) : ℝ :=
  μ + σ * (gaussianPDFReal 0 1 ((v - μ) / σ) / (1 - cdf (gaussianReal 0 1) ((v - μ) / σ)))

/-- Definitional unfolding of `splitMeanRight`. -/
theorem splitMeanRight_def (μ σ v : ℝ) :
    splitMeanRight μ σ v =
      μ + σ * (gaussianPDFReal 0 1 ((v - μ) / σ) /
        (1 - cdf (gaussianReal 0 1) ((v - μ) / σ))) := by rfl

/-- Left-child truncated-Gaussian variance update formula. -/
def splitVarLeft (μ σ v : ℝ) : ℝ :=
  σ ^ 2 * (1 - ((v - μ) / σ) * gaussianPDFReal 0 1 ((v - μ) / σ) /
      cdf (gaussianReal 0 1) ((v - μ) / σ) -
    (gaussianPDFReal 0 1 ((v - μ) / σ) / cdf (gaussianReal 0 1) ((v - μ) / σ)) ^ 2)

/-- Definitional unfolding of `splitVarLeft`. -/
theorem splitVarLeft_def (μ σ v : ℝ) :
    splitVarLeft μ σ v =
      σ ^ 2 * (1 - ((v - μ) / σ) * gaussianPDFReal 0 1 ((v - μ) / σ) /
          cdf (gaussianReal 0 1) ((v - μ) / σ) -
        (gaussianPDFReal 0 1 ((v - μ) / σ) / cdf (gaussianReal 0 1) ((v - μ) / σ)) ^ 2) := by
  rfl

/-- Right-child truncated-Gaussian variance update formula. -/
def splitVarRight (μ σ v : ℝ) : ℝ :=
  σ ^ 2 * (1 + ((v - μ) / σ) * gaussianPDFReal 0 1 ((v - μ) / σ) /
      (1 - cdf (gaussianReal 0 1) ((v - μ) / σ)) -
    (gaussianPDFReal 0 1 ((v - μ) / σ) / (1 - cdf (gaussianReal 0 1) ((v - μ) / σ))) ^ 2)

/-- Definitional unfolding of `splitVarRight`. -/
theorem splitVarRight_def (μ σ v : ℝ) :
    splitVarRight μ σ v =
      σ ^ 2 * (1 + ((v - μ) / σ) * gaussianPDFReal 0 1 ((v - μ) / σ) /
          (1 - cdf (gaussianReal 0 1) ((v - μ) / σ)) -
        (gaussianPDFReal 0 1 ((v - μ) / σ) /
          (1 - cdf (gaussianReal 0 1) ((v - μ) / σ))) ^ 2) := by rfl

/-- `splitMeanLeft` matches the exact conditional expectation `E[X | X ≤ v]` for `0 < σ`. -/
theorem splitMeanLeft_eq_condSetMean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    splitMeanLeft μ σ v =
      condSetMean (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v) :=
  (condSetMean_gaussianReal_Iic μ hσ v).symm

/-- `splitMeanRight` matches the exact conditional expectation `E[X | X ≥ v]` for `0 < σ`. -/
theorem splitMeanRight_eq_condSetMean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    splitMeanRight μ σ v =
      condSetMean (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v) :=
  (condSetMean_gaussianReal_Ici μ hσ v).symm

/-- `splitVarLeft` matches the exact conditional variance `Var(X | X ≤ v)` for `0 < σ`. -/
theorem splitVarLeft_eq_variance (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    splitVarLeft μ σ v =
      variance id (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v)) :=
  (variance_id_cond_gaussianReal_Iic μ hσ v).symm

/-- `splitVarRight` matches the exact conditional variance `Var(X | X ≥ v)` for `0 < σ`. -/
theorem splitVarRight_eq_variance (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    splitVarRight μ σ v =
      variance id (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v)) :=
  (variance_id_cond_gaussianReal_Ici μ hσ v).symm

/-- `splitVarLeft` is strictly positive for `0 < σ`. -/
theorem splitVarLeft_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    0 < splitVarLeft μ σ v := by
  rw [splitVarLeft_eq_variance μ hσ v]
  exact variance_id_cond_gaussianReal_Iic_pos μ hσ v

/-- `splitVarLeft` strictly improves on the parent variance `σ ^ 2` for `0 < σ`. -/
theorem splitVarLeft_lt (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    splitVarLeft μ σ v < σ ^ 2 := by
  rw [splitVarLeft_eq_variance μ hσ v]
  exact variance_id_cond_gaussianReal_Iic_lt μ hσ v

/-- `splitVarRight` is strictly positive for `0 < σ`. -/
theorem splitVarRight_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    0 < splitVarRight μ σ v := by
  rw [splitVarRight_eq_variance μ hσ v]
  exact variance_id_cond_gaussianReal_Ici_pos μ hσ v

/-- `splitVarRight` strictly improves on the parent variance `σ ^ 2` for `0 < σ`. -/
theorem splitVarRight_lt (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    splitVarRight μ σ v < σ ^ 2 := by
  rw [splitVarRight_eq_variance μ hσ v]
  exact variance_id_cond_gaussianReal_Ici_lt μ hσ v

/-- Law of total expectation for the truncated-Gaussian split mean updates: weighting
`splitMeanLeft` and `splitMeanRight` by `Φ((v - μ)/σ)` and `1 - Φ((v - μ)/σ)` recovers `μ`. -/
theorem splitMean_law_of_total_expectation (μ σ v : ℝ) :
    cdf (gaussianReal 0 1) ((v - μ) / σ) * splitMeanLeft μ σ v +
      (1 - cdf (gaussianReal 0 1) ((v - μ) / σ)) * splitMeanRight μ σ v = μ := by
  have h1 : cdf (gaussianReal 0 1) ((v - μ) / σ) ≠ 0 :=
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ((v - μ) / σ)).ne'
  have h2 : 1 - cdf (gaussianReal 0 1) ((v - μ) / σ) ≠ 0 :=
    sub_ne_zero.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero ((v - μ) / σ)).ne'
  rw [splitMeanLeft_def, splitMeanRight_def]
  field_simp [h1, h2]
  ring

end WelfordAndSplit

/-! ### Sketch memory sparsity bounds and GapTest threshold guarantee -/

section SketchMemoryAndGapTest

/-- Total active-class sketch memory `d * k * ∑ ℓ ∈ leaves, (activeClasses ℓ).card` is bounded by
the worst-case allocation `d * k * leaves.card * globalClasses.card`. -/
theorem sketchMemory_le_worstCase {Λ C : Type*} (leaves : Finset Λ)
    (activeClasses : Λ → Finset C) (globalClasses : Finset C)
    (hsub : ∀ ℓ ∈ leaves, activeClasses ℓ ⊆ globalClasses) (d k : ℕ) :
    d * k * ∑ ℓ ∈ leaves, (activeClasses ℓ).card ≤ d * k * leaves.card * globalClasses.card := by
  have hsum : ∑ ℓ ∈ leaves, (activeClasses ℓ).card ≤ leaves.card * globalClasses.card := by
    calc ∑ ℓ ∈ leaves, (activeClasses ℓ).card
        ≤ ∑ _ℓ ∈ leaves, globalClasses.card :=
          Finset.sum_le_sum fun ℓ hℓ ↦ Finset.card_le_card (hsub ℓ hℓ)
      _ = leaves.card * globalClasses.card := by rw [Finset.sum_const, smul_eq_mul]
  simpa only [mul_assoc] using Nat.mul_le_mul_left (d * k) hsum

/-- Local class-sparsity strict memory improvement: whenever `0 < d`, `0 < k`, and at least one
active leaf contains strictly fewer classes than `globalClasses`, total sketch memory is strictly
smaller than the worst-case bound. -/
theorem sketchMemory_lt_worstCase_of_purified {Λ C : Type*} (leaves : Finset Λ)
    (activeClasses : Λ → Finset C) (globalClasses : Finset C)
    (hsub : ∀ ℓ ∈ leaves, activeClasses ℓ ⊆ globalClasses) (d k : ℕ)
    (hd : 0 < d) (hk : 0 < k)
    (hpur : ∃ ℓ ∈ leaves, (activeClasses ℓ).card < globalClasses.card) :
    d * k * ∑ ℓ ∈ leaves, (activeClasses ℓ).card < d * k * leaves.card * globalClasses.card := by
  have hsum : ∑ ℓ ∈ leaves, (activeClasses ℓ).card < leaves.card * globalClasses.card := by
    calc ∑ ℓ ∈ leaves, (activeClasses ℓ).card
        < ∑ _ℓ ∈ leaves, globalClasses.card :=
          Finset.sum_lt_sum (fun ℓ hℓ ↦ Finset.card_le_card (hsub ℓ hℓ)) hpur
      _ = leaves.card * globalClasses.card := by rw [Finset.sum_const, smul_eq_mul]
  simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_left hsum (Nat.mul_pos hd hk)

/-- GapTest guarantee specialized to sketch candidate midpoint thresholds with
`m = active.card - 1` active-class candidate thresholds per feature. -/
theorem mistGapTest_sketch_guarantee
    {n d : ℕ} {δ : ℝ} {X C : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    (feat : Fin d → X → ℝ) (hfeat : ∀ j, Measurable (feat j))
    (active : Finset C) (med : Fin d → C → ℝ)
    (hn : 0 < n) (hd : 1 ≤ d) (hactive : 2 ≤ active.card) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let m := active.card - 1
    let cands : Finset (Σ _ : Fin d, ℝ) :=
      Finset.univ.sigma fun j ↦ (sketchCandidateThresholds active (med j)).toFinset
    let pred : (Σ _ : Fin d, ℝ) → X → Bool := fun p ↦ thresholdPred (feat p.1) p.2
    1 - δ ≤ (Measure.pi μ).real
      {S : Fin n → X × C | ∀ p₁ ∈ cands, ∀ p₂ ∈ cands,
        gapTestRadius n d m δ < giniSplitGain (pred p₁) S - giniSplitGain (pred p₂) S →
          (∫ S', giniSplitGain (pred p₂) S' ∂Measure.pi μ) <
            (∫ S', giniSplitGain (pred p₁) S' ∂Measure.pi μ)} :=
  cor_radius_threshold_family μ feat hfeat
    (fun j ↦ (sketchCandidateThresholds active (med j)).toFinset)
    (fun j ↦ card_sketchCandidateThresholds_toFinset_le active (med j))
    hn hd (by omega) hδ0 hδ1

end SketchMemoryAndGapTest

/-! ### Joint non-vacuity witness -/

section NonVacuity

/-- Joint non-vacuity witness on `C = Fin 2`, `J = Fin 2` simultaneously inhabiting MIST-K priors
and likelihoods, log-score correspondence, Welford online updates, continuous truncated-Gaussian
split operator bounds, and purified sketch memory improvement. -/
theorem mistAlgorithm_nonvacuous :
    ∃ (counts : Fin 2 → ℝ) (featLik : Fin 2 → Fin 2 → ℝ) (eps matchCount totalCount h : ℝ)
      (cdfFn : ℝ → ℝ) (a : Fin 2 → ℝ) (x μ σ v : ℝ)
      (leaves : Finset (Fin 2)) (activeClasses : Fin 2 → Finset (Fin 2))
      (globalClasses : Finset (Fin 2)),
      0 < eps ∧ (∀ c, 0 ≤ counts c) ∧
      0 ≤ matchCount ∧ matchCount ≤ totalCount ∧ 0 ≤ h ∧ Monotone cdfFn ∧
      (∀ y, 0 ≤ cdfFn y ∧ cdfFn y ≤ 1) ∧ (∀ c j, 0 < featLik c j) ∧ 0 < σ ∧
      (∀ c, 0 < mistkDirichletPrior counts eps c) ∧
      ∑ c : Fin 2, mistkDirichletPrior counts eps c = 1 ∧
      0 < mistkCatLikelihood matchCount totalCount eps ∧
      mistkCatLikelihood matchCount totalCount eps < 1 ∧
      0 ≤ mistkIQS id cdfFn (1 / 4) 0 ∧
      0 < mistkContLikelihood cdfFn 0 h eps ∧
      mistkContLikelihood cdfFn 0 h eps ≤ (1 + eps) / (2 * h + eps) ∧
      (∀ c, Real.exp (mistkLogScore counts featLik eps c) = mistkScore counts featLik eps c) ∧
      welfordUpdateMean 2 ((∑ i : Fin 2, a i) / 2) x =
        (∑ i : Fin 3, Fin.snoc (α := fun _ ↦ ℝ) a x i) / 3 ∧
      welfordUpdateM2 2 ((∑ i : Fin 2, a i) / 2)
        (∑ i : Fin 2, (a i - (∑ j : Fin 2, a j) / 2) ^ 2) x =
        ∑ i : Fin 3, (Fin.snoc (α := fun _ ↦ ℝ) a x i -
          (∑ j : Fin 3, Fin.snoc (α := fun _ ↦ ℝ) a x j) / 3) ^ 2 ∧
      0 < splitVarLeft μ σ v ∧ splitVarLeft μ σ v < σ ^ 2 ∧
      0 < splitVarRight μ σ v ∧ splitVarRight μ σ v < σ ^ 2 ∧
      cdf (gaussianReal 0 1) ((v - μ) / σ) * splitMeanLeft μ σ v +
        (1 - cdf (gaussianReal 0 1) ((v - μ) / σ)) * splitMeanRight μ σ v = μ ∧
      (∀ ℓ ∈ leaves, activeClasses ℓ ⊆ globalClasses) ∧
      (∃ ℓ ∈ leaves, (activeClasses ℓ).card < globalClasses.card) ∧
      2 * 4 * ∑ ℓ ∈ leaves, (activeClasses ℓ).card <
        2 * 4 * leaves.card * globalClasses.card := by
  let counts : Fin 2 → ℝ := ![3, 1]
  let cdfFn : ℝ → ℝ := cdf (gaussianReal 0 1)
  let eps : ℝ := 1
  let h : ℝ := 1 / 2
  let featLik : Fin 2 → Fin 2 → ℝ := fun c j ↦
    if j = 0 then mistkCatLikelihood (if c = 0 then 2 else 1) (counts c) eps
    else mistkContLikelihood cdfFn 0 h eps
  let a : Fin 2 → ℝ := ![1, 3]
  let leaves : Finset (Fin 2) := Finset.univ
  let activeClasses : Fin 2 → Finset (Fin 2) := fun ℓ ↦ if ℓ = 0 then {0} else Finset.univ
  let globalClasses : Finset (Fin 2) := Finset.univ
  have heps : 0 < eps := zero_lt_one
  have hcounts : ∀ c : Fin 2, 0 ≤ counts c := fun c ↦ by fin_cases c <;> norm_num [counts]
  have hh : 0 ≤ h := by norm_num [h]
  have hcdf_mono : Monotone cdfFn := ProbabilityTheory.monotone_cdf (gaussianReal 0 1)
  have hcdf_bounds : ∀ y, 0 ≤ cdfFn y ∧ cdfFn y ≤ 1 := fun y ↦
    ⟨ProbabilityTheory.cdf_nonneg _ y, ProbabilityTheory.cdf_le_one _ y⟩
  have hfeat : ∀ c j : Fin 2, 0 < featLik c j := fun c j ↦ by
    dsimp only [featLik]
    split_ifs <;>
      first
      | exact mistkCatLikelihood_pos heps (by norm_num) (hcounts c)
      | exact mistkContLikelihood_pos hcdf_mono 0 hh heps
  have hsub : ∀ ℓ ∈ leaves, activeClasses ℓ ⊆ globalClasses := fun _ _ ↦ Finset.subset_univ _
  have hpur : ∃ ℓ ∈ leaves, (activeClasses ℓ).card < globalClasses.card :=
    ⟨0, Finset.mem_univ 0, by decide⟩
  refine ⟨counts, featLik, eps, 2, 3, h, cdfFn, a, 5, 0, 1, 0, leaves, activeClasses,
    globalClasses, heps, hcounts, by norm_num, by norm_num, hh, hcdf_mono, hcdf_bounds, hfeat,
    zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsub, hpur, ?_⟩
  · exact fun c ↦ mistkDirichletPrior_pos counts heps hcounts c
  · exact sum_mistkDirichletPrior_eq_one counts heps hcounts
  · exact mistkCatLikelihood_pos heps (by norm_num) (by norm_num)
  · exact mistkCatLikelihood_lt_one heps (by norm_num) (by norm_num)
  · exact mistkIQS_nonneg (monotone_id.monotoneOn _) (hcdf_bounds 0).1 (hcdf_bounds 0).2
      (by norm_num)
  · exact mistkContLikelihood_pos hcdf_mono 0 hh heps
  · exact mistkContLikelihood_le_one_div hcdf_bounds 0 hh heps
  · exact fun c ↦ exp_mistkLogScore_eq_mistkScore counts featLik heps hcounts (hfeat c)
  · convert welfordUpdateMean_eq (n := 2) (by decide) a 5 using 2; norm_num
  · convert welfordUpdateM2_eq (n := 2) (by decide) a 5 using 2; norm_num
  · exact splitVarLeft_pos 0 zero_lt_one 0
  · exact splitVarLeft_lt 0 zero_lt_one 0
  · exact splitVarRight_pos 0 zero_lt_one 0
  · exact splitVarRight_lt 0 zero_lt_one 0
  · exact splitMean_law_of_total_expectation 0 1 0
  · exact sketchMemory_lt_worstCase_of_purified leaves activeClasses globalClasses hsub 2 4
      (by decide) (by decide) hpur

end NonVacuity

end Papers.arxiv_2605_11617

end
