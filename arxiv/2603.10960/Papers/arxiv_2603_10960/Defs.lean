module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Hariri, Michael Hinczewski, Jing Ma,
   Vipin Chaudhary, "Ranking Reasoning LLMs under Test-Time Scaling", arXiv:2603.10960 (v1),
   https://arxiv.org/abs/2603.10960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Concordance.KendallTauB
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

/-!
# Core Definitions for Test-Time Scaling LLM Ranking

This module defines the response-tensor representation and all metric, pointwise, pairwise,
setwise, Bayesian, voting, graph/spectral, and rank-correlation quantities formalized from
`arXiv:2603.10960v1` (*Ranking Reasoning LLMs under Test-Time Scaling*)
under standard Lean axioms.

## Main declarations

- Tensors: `ResponseTensor`, `CatTensor`.
- Pointwise quantities: `solveCount`, `totalSolveCount`, `solveRate`, `meanAccuracy`,
  `itemGlobalSolveRate`, `clipUnit`, `invDiffWeight`, `invDiffScore`.
- Pairwise and graph/spectral quantities: `winCount`, `winCountReal`, `tieCount`,
  `tiedSplitWinProb`, `serialRankMatrix`, `hodgeFlow`, `nashPayoff`.
- Setwise quantities: `winnerSet`, `loserSet`, `btlEventProb`.
- Evaluation-metric `Pass@k` family (using `TauCeti.Probability.hypergeometricWeight` and
  `TauCeti.Probability.hypergeometricMeasure`): `passAtK`, `passHatK`, `gPassAtK`, `mgPassAtK`,
  `passAtKScore`, `passHatKScore`, `gPassAtKScore`, `mgPassAtKScore`.
- Bayesian metric estimators: `catCount`, `priorPseudoCount`, `bayesNu`,
  `bayesTotalConcentration`, `bayesMean`, `bayesStd`, `bayesLCB`, `bayesUniformBinary`,
  `bayesUniformBinaryScore`, `bayesGreedyBinary`, `bayesGreedyBinaryScore`.
- Voting-based quantities: `questionPrefCount`, `questionPrefTied`, `questionMargin`,
  `copelandScore`, `winRateScore`, `minimaxScore`.
- Unordered pair counts for Kendall's $\tau_b$ (companion to `ProbabilityTheory.kendallTauB`):
  `concordantPairs`, `discordantPairs`, `tiedPairsLeft`, `tiedPairsRight`, `kendallTauBCounts`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_10960

/-! ### Response tensors -/

/-- Binary response tensor `R ∈ {0, 1}^{L × M × N}` recording whether model `l` solves question
`m` on trial `n`. -/
abbrev ResponseTensor (L M N : ℕ) : Type :=
  Fin L → Fin M → Fin N → Bool

/-- Categorical response tensor `R ∈ {0, ..., C}^{L × M × N}` mapping each model-question-trial
completion to one of `C + 1` categories. -/
abbrev CatTensor (L M N C : ℕ) : Type :=
  Fin L → Fin M → Fin N → Fin (C + 1)

/-! ### Pointwise counts, solve rates, and inverse-difficulty weighting -/

/-- Per-question success count `k_{lm} = ∑_n R_{lmn}` for model `l` on question `m`. -/
def solveCount {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) (m : Fin M) : ℕ :=
  ∑ n : Fin N, if R l m n then 1 else 0

theorem solveCount_def {L M N : ℕ} (R : ResponseTensor L M N) :
    solveCount R = fun l m ↦ ∑ n : Fin N, if R l m n then 1 else 0 := by rfl

@[simp]
theorem solveCount_apply {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) (m : Fin M) :
    solveCount R l m = ∑ n : Fin N, if R l m n then 1 else 0 := by rfl

theorem solveCount_le {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) (m : Fin M) :
    solveCount R l m ≤ N := by
  rw [solveCount_apply]
  calc
    (∑ n : Fin N, if R l m n then 1 else 0) ≤ ∑ _n : Fin N, 1 :=
      Finset.sum_le_sum fun n _ ↦ by split_ifs <;> omega
    _ = N := by simp

/-- Total success count `S_l = ∑_m k_{lm}` for model `l` across all questions and trials. -/
def totalSolveCount {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) : ℕ :=
  ∑ m : Fin M, solveCount R l m

theorem totalSolveCount_def {L M N : ℕ} (R : ResponseTensor L M N) :
    totalSolveCount R = fun l ↦ ∑ m : Fin M, solveCount R l m := by rfl

@[simp]
theorem totalSolveCount_apply {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) :
    totalSolveCount R l = ∑ m : Fin M, solveCount R l m := by rfl

/-- Per-question empirical solve rate `p̂_{lm} = k_{lm} / N`. Evaluates to `0` when `N = 0`. -/
noncomputable def solveRate {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L)
    (m : Fin M) : ℝ :=
  (solveCount R l m : ℝ) / (N : ℝ)

theorem solveRate_def {L M N : ℕ} (R : ResponseTensor L M N) :
    solveRate R = fun l m ↦ (solveCount R l m : ℝ) / (N : ℝ) := by rfl

@[simp]
theorem solveRate_apply {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) (m : Fin M) :
    solveRate R l m = (solveCount R l m : ℝ) / (N : ℝ) := by rfl

/-- Overall mean accuracy `p̂_l = (1 / M) ∑_m p̂_{lm}` (`avg@N`). Evaluates to `0` when
`M = 0` or `N = 0`. -/
noncomputable def meanAccuracy {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) : ℝ :=
  (∑ m : Fin M, solveRate R l m) / (M : ℝ)

theorem meanAccuracy_def {L M N : ℕ} (R : ResponseTensor L M N) :
    meanAccuracy R = fun l ↦ (∑ m : Fin M, solveRate R l m) / (M : ℝ) := by rfl

@[simp]
theorem meanAccuracy_apply {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) :
    meanAccuracy R l = (∑ m : Fin M, solveRate R l m) / (M : ℝ) := by rfl

/-- Global item solve rate `p_m = (1 / (L N)) ∑_{l, n} R_{lmn}` for question `m`. Evaluates to
`0` when `L = 0` or `N = 0`. -/
noncomputable def itemGlobalSolveRate {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M) : ℝ :=
  (∑ l : Fin L, (solveCount R l m : ℝ)) / ((L : ℝ) * (N : ℝ))

theorem itemGlobalSolveRate_def {L M N : ℕ} (R : ResponseTensor L M N) :
    itemGlobalSolveRate R =
      fun m ↦ (∑ l : Fin L, (solveCount R l m : ℝ)) / ((L : ℝ) * (N : ℝ)) := by rfl

@[simp]
theorem itemGlobalSolveRate_apply {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M) :
    itemGlobalSolveRate R m =
      (∑ l : Fin L, (solveCount R l m : ℝ)) / ((L : ℝ) * (N : ℝ)) := by rfl

/-- Clamps `p` to `[ε, 1 - ε]` whenever `ε ≤ 1 - ε`, defined as `max ε (min p (1 - ε))` so that
`ε ≤ clipUnit p ε` holds unconditionally. -/
noncomputable def clipUnit (p ε : ℝ) : ℝ :=
  max ε (min p (1 - ε))

theorem clipUnit_def (p : ℝ) : clipUnit p = fun ε ↦ max ε (min p (1 - ε)) := by rfl

@[simp]
theorem clipUnit_apply (p ε : ℝ) : clipUnit p ε = max ε (min p (1 - ε)) := by rfl

theorem le_clipUnit (p ε : ℝ) : ε ≤ clipUnit p ε := by
  rw [clipUnit_apply]
  exact le_max_left _ _

theorem clipUnit_pos (p : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < clipUnit p ε :=
  lt_of_lt_of_le hε (le_clipUnit p ε)

/-- Normalized inverse-difficulty weight `w_m ∝ 1 / clip(p_m, ε, 1 - ε)` with `∑_m w_m = 1`
(for `0 < ε` and `0 < M`). Evaluates to `0` when denominators vanish. -/
noncomputable def invDiffWeight {L M N : ℕ} (R : ResponseTensor L M N) (ε : ℝ)
    (m : Fin M) : ℝ :=
  (1 / clipUnit (itemGlobalSolveRate R m) ε) /
    ∑ m' : Fin M, 1 / clipUnit (itemGlobalSolveRate R m') ε

theorem invDiffWeight_def {L M N : ℕ} (R : ResponseTensor L M N) (ε : ℝ) :
    invDiffWeight R ε = fun m ↦
      (1 / clipUnit (itemGlobalSolveRate R m) ε) /
        ∑ m' : Fin M, 1 / clipUnit (itemGlobalSolveRate R m') ε := by rfl

@[simp]
theorem invDiffWeight_apply {L M N : ℕ} (R : ResponseTensor L M N) (ε : ℝ) (m : Fin M) :
    invDiffWeight R ε m =
      (1 / clipUnit (itemGlobalSolveRate R m) ε) /
        ∑ m' : Fin M, 1 / clipUnit (itemGlobalSolveRate R m') ε := by rfl

/-- Inverse-difficulty weighted accuracy score `∑_m w_m p̂_{lm}` for model `l`. -/
noncomputable def invDiffScore {L M N : ℕ} (R : ResponseTensor L M N) (ε : ℝ)
    (l : Fin L) : ℝ :=
  ∑ m : Fin M, invDiffWeight R ε m * solveRate R l m

theorem invDiffScore_def {L M N : ℕ} (R : ResponseTensor L M N) (ε : ℝ) :
    invDiffScore R ε = fun l ↦ ∑ m : Fin M, invDiffWeight R ε m * solveRate R l m := by rfl

@[simp]
theorem invDiffScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (ε : ℝ) (l : Fin L) :
    invDiffScore R ε l = ∑ m : Fin M, invDiffWeight R ε m * solveRate R l m := by rfl

/-! ### Pairwise win/tie counts and graph/spectral matrices -/

/-- Decisive pairwise win count `W_{ij} = ∑_{m,n} 1{R_{imn} = 1, R_{jmn} = 0}`. -/
def winCount {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℕ :=
  ∑ m : Fin M, ∑ n : Fin N, if R i m n = true ∧ R j m n = false then 1 else 0

theorem winCount_def {L M N : ℕ} (R : ResponseTensor L M N) :
    winCount R =
      fun i j ↦ ∑ m : Fin M, ∑ n : Fin N, if R i m n = true ∧ R j m n = false then 1 else 0 :=
  by rfl

@[simp]
theorem winCount_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    winCount R i j =
      ∑ m : Fin M, ∑ n : Fin N, if R i m n = true ∧ R j m n = false then 1 else 0 := by rfl

/-- Real-valued decisive pairwise win count matrix `W_{ij}` for Bradley–Terry likelihoods. -/
def winCountReal {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℝ :=
  (winCount R i j : ℝ)

theorem winCountReal_def {L M N : ℕ} (R : ResponseTensor L M N) :
    winCountReal R = fun i j ↦ (winCount R i j : ℝ) := by rfl

@[simp]
theorem winCountReal_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    winCountReal R i j = (winCount R i j : ℝ) := by rfl

/-- Pairwise tie count `T_{ij} = ∑_{m,n} 1{R_{imn} = R_{jmn}}`. -/
def tieCount {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℕ :=
  ∑ m : Fin M, ∑ n : Fin N, if R i m n = R j m n then 1 else 0

theorem tieCount_def {L M N : ℕ} (R : ResponseTensor L M N) :
    tieCount R = fun i j ↦ ∑ m : Fin M, ∑ n : Fin N, if R i m n = R j m n then 1 else 0 := by
  rfl

@[simp]
theorem tieCount_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    tieCount R i j = ∑ m : Fin M, ∑ n : Fin N, if R i m n = R j m n then 1 else 0 := by rfl

/-- Empirical tied-split win probability `P̂_{i ≻ j} = (W_{ij} + T_{ij}/2) / (W_{ij} + W_{ji} +
T_{ij})` for `i ≠ j`, and `1 / 2` on the diagonal `i = j`. Evaluates to `0` off-diagonal when
`M = 0` or `N = 0`. -/
noncomputable def tiedSplitWinProb {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℝ :=
  if i = j then (1 / 2 : ℝ)
  else ((winCount R i j : ℝ) + (1 / 2 : ℝ) * (tieCount R i j : ℝ)) /
    ((winCount R i j : ℝ) + (winCount R j i : ℝ) + (tieCount R i j : ℝ))

theorem tiedSplitWinProb_def {L M N : ℕ} (R : ResponseTensor L M N) :
    tiedSplitWinProb R = fun i j ↦
      if i = j then (1 / 2 : ℝ)
      else ((winCount R i j : ℝ) + (1 / 2 : ℝ) * (tieCount R i j : ℝ)) /
        ((winCount R i j : ℝ) + (winCount R j i : ℝ) + (tieCount R i j : ℝ)) := by rfl

@[simp]
theorem tiedSplitWinProb_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    tiedSplitWinProb R i j =
      if i = j then (1 / 2 : ℝ)
      else ((winCount R i j : ℝ) + (1 / 2 : ℝ) * (tieCount R i j : ℝ)) /
        ((winCount R i j : ℝ) + (winCount R j i : ℝ) + (tieCount R i j : ℝ)) := by rfl

/-- SerialRank skew-symmetric comparison matrix
`C_{ij} = (W_{ij} - W_{ji}) / (W_{ij} + W_{ji} + T_{ij})`. Evaluates to `0` on the diagonal
(and when `M = 0` or `N = 0`). -/
noncomputable def serialRankMatrix {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℝ :=
  ((winCount R i j : ℝ) - (winCount R j i : ℝ)) /
    ((winCount R i j : ℝ) + (winCount R j i : ℝ) + (tieCount R i j : ℝ))

theorem serialRankMatrix_def {L M N : ℕ} (R : ResponseTensor L M N) :
    serialRankMatrix R = fun i j ↦
      ((winCount R i j : ℝ) - (winCount R j i : ℝ)) /
        ((winCount R i j : ℝ) + (winCount R j i : ℝ) + (tieCount R i j : ℝ)) := by rfl

@[simp]
theorem serialRankMatrix_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    serialRankMatrix R i j =
      ((winCount R i j : ℝ) - (winCount R j i : ℝ)) /
        ((winCount R i j : ℝ) + (winCount R j i : ℝ) + (tieCount R i j : ℝ)) := by rfl

/-- HodgeRank skew-symmetric edge flow `Ȳ_{ij} = P̂_{j ≻ i} - P̂_{i ≻ j}` (vanishing on the
diagonal). -/
noncomputable def hodgeFlow {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℝ :=
  tiedSplitWinProb R j i - tiedSplitWinProb R i j

theorem hodgeFlow_def {L M N : ℕ} (R : ResponseTensor L M N) :
    hodgeFlow R = fun i j ↦ tiedSplitWinProb R j i - tiedSplitWinProb R i j := by rfl

@[simp]
theorem hodgeFlow_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    hodgeFlow R i j = tiedSplitWinProb R j i - tiedSplitWinProb R i j := by rfl

/-- Zero-sum Nash meta-game payoff matrix `A_{ij} = 2 P̂_{i ≻ j} - 1` (vanishing on the
diagonal since `P̂_{i ≻ i} = 1 / 2`). -/
noncomputable def nashPayoff {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℝ :=
  2 * tiedSplitWinProb R i j - 1

theorem nashPayoff_def {L M N : ℕ} (R : ResponseTensor L M N) :
    nashPayoff R = fun i j ↦ 2 * tiedSplitWinProb R i j - 1 := by rfl

@[simp]
theorem nashPayoff_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    nashPayoff R i j = 2 * tiedSplitWinProb R i j - 1 := by rfl

/-! ### Listwise / setwise representations -/

/-- Winner set `U_{mn} = {l ∈ Fin L | R_{lmn} = true}` on question `m`, trial `n`. -/
def winnerSet {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M) (n : Fin N) :
    Finset (Fin L) :=
  Finset.univ.filter fun l ↦ R l m n = true

theorem winnerSet_def {L M N : ℕ} (R : ResponseTensor L M N) :
    winnerSet R = fun m n ↦ Finset.univ.filter fun l ↦ R l m n = true := by rfl

@[simp]
theorem winnerSet_apply {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M) (n : Fin N) :
    winnerSet R m n = Finset.univ.filter fun l ↦ R l m n = true := by rfl

theorem mem_winnerSet {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M) (n : Fin N)
    (l : Fin L) : l ∈ winnerSet R m n ↔ R l m n = true := by
  simp

/-- Loser set `V_{mn} = {l ∈ Fin L | R_{lmn} = false}` on question `m`, trial `n`. -/
def loserSet {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M) (n : Fin N) :
    Finset (Fin L) :=
  Finset.univ.filter fun l ↦ R l m n = false

theorem loserSet_def {L M N : ℕ} (R : ResponseTensor L M N) :
    loserSet R = fun m n ↦ Finset.univ.filter fun l ↦ R l m n = false := by rfl

@[simp]
theorem loserSet_apply {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M) (n : Fin N) :
    loserSet R m n = Finset.univ.filter fun l ↦ R l m n = false := by rfl

theorem mem_loserSet {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M) (n : Fin N)
    (l : Fin L) : l ∈ loserSet R m n ↔ R l m n = false := by
  simp

/-- Bradley–Terry–Luce setwise-choice event probability
`∏ i ∈ U, π i / (π i + ∑ j ∈ V, π j)`. -/
noncomputable def btlEventProb {L : ℕ} (U V : Finset (Fin L)) (π : Fin L → ℝ) : ℝ :=
  ∏ i ∈ U, π i / (π i + ∑ j ∈ V, π j)

theorem btlEventProb_def {L : ℕ} (U V : Finset (Fin L)) :
    btlEventProb U V = fun π ↦ ∏ i ∈ U, π i / (π i + ∑ j ∈ V, π j) := by rfl

@[simp]
theorem btlEventProb_apply {L : ℕ} (U V : Finset (Fin L)) (π : Fin L → ℝ) :
    btlEventProb U V π = ∏ i ∈ U, π i / (π i + ∑ j ∈ V, π j) := by rfl

/-! ### Evaluation-metric Pass@k family -/

/-- Unbiased `Pass@k` estimator `1 - choose (N - ν) k / choose N k` for `ν` successes out of
`N` trials. Evaluates to `1` when `N < k` by totalized division by `0`. -/
noncomputable def passAtK (N ν k : ℕ) : ℝ :=
  1 - ((N - ν).choose k : ℝ) / (N.choose k : ℝ)

theorem passAtK_def (N ν : ℕ) :
    passAtK N ν = fun k ↦ 1 - ((N - ν).choose k : ℝ) / (N.choose k : ℝ) := by rfl

@[simp]
theorem passAtK_apply (N ν k : ℕ) :
    passAtK N ν k = 1 - ((N - ν).choose k : ℝ) / (N.choose k : ℝ) := by rfl

/-- `Pass-hat@k` (`all-k` success probability) `choose ν k / choose N k`. Evaluates to `0` when
`N < k`. -/
noncomputable def passHatK (N ν k : ℕ) : ℝ :=
  (ν.choose k : ℝ) / (N.choose k : ℝ)

theorem passHatK_def (N ν : ℕ) :
    passHatK N ν = fun k ↦ (ν.choose k : ℝ) / (N.choose k : ℝ) := by rfl

@[simp]
theorem passHatK_apply (N ν k : ℕ) :
    passHatK N ν k = (ν.choose k : ℝ) / (N.choose k : ℝ) := by rfl

/-- Thresholded hypergeometric `G-Pass@k_τ`: probability of at least `⌈τ k⌉` successes among
`k` draws without replacement from `(N, ν)`, with endpoint convention returning `passAtK N ν k`
whenever `τ ≤ 0`. -/
noncomputable def gPassAtK (N ν k : ℕ) (τ : ℝ) : ℝ :=
  if τ ≤ 0 then passAtK N ν k
  else ∑ j ∈ Finset.Icc ⌈τ * (k : ℝ)⌉₊ k,
    (TauCeti.Probability.hypergeometricWeight N ν k j).toReal

theorem gPassAtK_def (N ν k : ℕ) :
    gPassAtK N ν k = fun τ ↦
      if τ ≤ 0 then passAtK N ν k
      else ∑ j ∈ Finset.Icc ⌈τ * (k : ℝ)⌉₊ k,
        (TauCeti.Probability.hypergeometricWeight N ν k j).toReal := by rfl

@[simp]
theorem gPassAtK_apply (N ν k : ℕ) (τ : ℝ) :
    gPassAtK N ν k τ =
      if τ ≤ 0 then passAtK N ν k
      else ∑ j ∈ Finset.Icc ⌈τ * (k : ℝ)⌉₊ k,
        (TauCeti.Probability.hypergeometricWeight N ν k j).toReal := by rfl

/-- Mean thresholded `mG-Pass@k`: `(2 / k) * E[(X - ⌈k / 2⌉)_+]` where
`X ~ Hypergeom(N, ν, k)`. Evaluates to `0` when `k = 0`, `ν > N`, or `k > N`. -/
noncomputable def mgPassAtK (N ν k : ℕ) : ℝ :=
  (2 / (k : ℝ)) *
    ∫ x : ℝ, max (x - (⌈(k : ℝ) / 2⌉₊ : ℝ)) 0
      ∂((TauCeti.Probability.hypergeometricMeasure N ν k).map (Nat.cast : ℕ → ℝ))

theorem mgPassAtK_def (N ν : ℕ) :
    mgPassAtK N ν = fun (k : ℕ) ↦
      (2 / (k : ℝ)) *
        ∫ x : ℝ, max (x - (⌈(k : ℝ) / 2⌉₊ : ℝ)) 0
          ∂((TauCeti.Probability.hypergeometricMeasure N ν k).map (Nat.cast : ℕ → ℝ)) := by
  rfl

@[simp]
theorem mgPassAtK_apply (N ν k : ℕ) :
    mgPassAtK N ν k =
      (2 / (k : ℝ)) *
        ∫ x : ℝ, max (x - (⌈(k : ℝ) / 2⌉₊ : ℝ)) 0
          ∂((TauCeti.Probability.hypergeometricMeasure N ν k).map (Nat.cast : ℕ → ℝ)) := by
  rfl

/-- Model-level `Pass@k` score averaged across questions `m ∈ Fin M`. Evaluates to `0` when
`M = 0`. -/
noncomputable def passAtKScore {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ)
    (l : Fin L) : ℝ :=
  (∑ m : Fin M, passAtK N (solveCount R l m) k) / (M : ℝ)

theorem passAtKScore_def {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ) :
    passAtKScore R k = fun l ↦ (∑ m : Fin M, passAtK N (solveCount R l m) k) / (M : ℝ) := by rfl

@[simp]
theorem passAtKScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ) (l : Fin L) :
    passAtKScore R k l = (∑ m : Fin M, passAtK N (solveCount R l m) k) / (M : ℝ) := by rfl

/-- Model-level `Pass-hat@k` score averaged across questions `m ∈ Fin M`. Evaluates to `0` when
`M = 0`. -/
noncomputable def passHatKScore {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ)
    (l : Fin L) : ℝ :=
  (∑ m : Fin M, passHatK N (solveCount R l m) k) / (M : ℝ)

theorem passHatKScore_def {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ) :
    passHatKScore R k = fun l ↦ (∑ m : Fin M, passHatK N (solveCount R l m) k) / (M : ℝ) := by
  rfl

@[simp]
theorem passHatKScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ) (l : Fin L) :
    passHatKScore R k l = (∑ m : Fin M, passHatK N (solveCount R l m) k) / (M : ℝ) := by rfl

/-- Model-level `G-Pass@k_τ` score averaged across questions `m ∈ Fin M`. Evaluates to `0` when
`M = 0`. -/
noncomputable def gPassAtKScore {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ) (τ : ℝ)
    (l : Fin L) : ℝ :=
  (∑ m : Fin M, gPassAtK N (solveCount R l m) k τ) / (M : ℝ)

theorem gPassAtKScore_def {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ) (τ : ℝ) :
    gPassAtKScore R k τ =
      fun l ↦ (∑ m : Fin M, gPassAtK N (solveCount R l m) k τ) / (M : ℝ) := by rfl

@[simp]
theorem gPassAtKScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ) (τ : ℝ)
    (l : Fin L) :
    gPassAtKScore R k τ l = (∑ m : Fin M, gPassAtK N (solveCount R l m) k τ) / (M : ℝ) := by rfl

/-- Model-level `mG-Pass@k` score averaged across questions `m ∈ Fin M`. Evaluates to `0` when
`M = 0`. -/
noncomputable def mgPassAtKScore {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ)
    (l : Fin L) : ℝ :=
  (∑ m : Fin M, mgPassAtK N (solveCount R l m) k) / (M : ℝ)

theorem mgPassAtKScore_def {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ) :
    mgPassAtKScore R k = fun l ↦ (∑ m : Fin M, mgPassAtK N (solveCount R l m) k) / (M : ℝ) := by
  rfl

@[simp]
theorem mgPassAtKScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (k : ℕ) (l : Fin L) :
    mgPassAtKScore R k l = (∑ m : Fin M, mgPassAtK N (solveCount R l m) k) / (M : ℝ) := by rfl

/-! ### Categorical and binary Bayes@N estimators -/

/-- Categorical observation count `n_{mk} = ∑_n 1{R_{lmn} = k}` for model `l`, question `m`, and
category `k`. -/
def catCount {L M N C : ℕ} (R : CatTensor L M N C) (l : Fin L) (m : Fin M)
    (k : Fin (C + 1)) : ℕ :=
  ∑ n : Fin N, if R l m n = k then 1 else 0

theorem catCount_def {L M N C : ℕ} (R : CatTensor L M N C) (l : Fin L) (m : Fin M) :
    catCount R l m = fun k ↦ ∑ n : Fin N, if R l m n = k then 1 else 0 := by rfl

@[simp]
theorem catCount_apply {L M N C : ℕ} (R : CatTensor L M N C) (l : Fin L) (m : Fin M)
    (k : Fin (C + 1)) :
    catCount R l m k = ∑ n : Fin N, if R l m n = k then 1 else 0 := by rfl

/-- Dirichlet`(1, ..., 1)` plus auxiliary-data prior pseudo-count
`n^0_{mk} = 1 + ∑_d 1{(R_0)_{md} = k}`. -/
def priorPseudoCount {M D C : ℕ} (R₀ : Fin M → Fin D → Fin (C + 1)) (m : Fin M)
    (k : Fin (C + 1)) : ℕ :=
  1 + ∑ d : Fin D, if R₀ m d = k then 1 else 0

theorem priorPseudoCount_def {M D C : ℕ} (R₀ : Fin M → Fin D → Fin (C + 1)) (m : Fin M) :
    priorPseudoCount R₀ m = fun k ↦ 1 + ∑ d : Fin D, if R₀ m d = k then 1 else 0 := by rfl

@[simp]
theorem priorPseudoCount_apply {M D C : ℕ} (R₀ : Fin M → Fin D → Fin (C + 1)) (m : Fin M)
    (k : Fin (C + 1)) :
    priorPseudoCount R₀ m k = 1 + ∑ d : Fin D, if R₀ m d = k then 1 else 0 := by rfl

/-- Posterior Dirichlet concentration count `ν_{mk} = n_{mk} + n^0_{mk}` for model `l`. -/
def bayesNu {L M N C D : ℕ} (R : CatTensor L M N C) (R₀ : Fin M → Fin D → Fin (C + 1))
    (l : Fin L) (m : Fin M) (k : Fin (C + 1)) : ℕ :=
  catCount R l m k + priorPseudoCount R₀ m k

theorem bayesNu_def {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (l : Fin L) (m : Fin M) :
    bayesNu R R₀ l m = fun k ↦ catCount R l m k + priorPseudoCount R₀ m k := by rfl

@[simp]
theorem bayesNu_apply {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (l : Fin L) (m : Fin M) (k : Fin (C + 1)) :
    bayesNu R R₀ l m k = catCount R l m k + priorPseudoCount R₀ m k := by rfl

/-- Total Dirichlet posterior concentration `T = 1 + C + D + N` per question (always `≥ 1`). -/
def bayesTotalConcentration (C D N : ℕ) : ℕ :=
  1 + C + D + N

theorem bayesTotalConcentration_def (C D : ℕ) :
    bayesTotalConcentration C D = fun N ↦ 1 + C + D + N := by rfl

@[simp]
theorem bayesTotalConcentration_apply (C D N : ℕ) :
    bayesTotalConcentration C D N = 1 + C + D + N := by rfl

theorem bayesTotalConcentration_pos (C D N : ℕ) : 0 < bayesTotalConcentration C D N := by
  rw [bayesTotalConcentration_apply]
  omega

/-- Posterior mean `μ_l = w_0 + (1 / (M T)) ∑_{m,k} ν_{mk} (w_k - w_0)` of the weighted
Dirichlet–multinomial `Bayes@N` score. Evaluates to `w 0` when `M = 0`. -/
noncomputable def bayesMean {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (w : Fin (C + 1) → ℝ) (l : Fin L) : ℝ :=
  w 0 + (∑ m : Fin M, ∑ k : Fin (C + 1), (bayesNu R R₀ l m k : ℝ) * (w k - w 0)) /
    ((M : ℝ) * (bayesTotalConcentration C D N : ℝ))

theorem bayesMean_def {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (w : Fin (C + 1) → ℝ) :
    bayesMean R R₀ w = fun l ↦
      w 0 + (∑ m : Fin M, ∑ k : Fin (C + 1), (bayesNu R R₀ l m k : ℝ) * (w k - w 0)) /
        ((M : ℝ) * (bayesTotalConcentration C D N : ℝ)) := by rfl

@[simp]
theorem bayesMean_apply {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (w : Fin (C + 1) → ℝ) (l : Fin L) :
    bayesMean R R₀ w l =
      w 0 + (∑ m : Fin M, ∑ k : Fin (C + 1), (bayesNu R R₀ l m k : ℝ) * (w k - w 0)) /
        ((M : ℝ) * (bayesTotalConcentration C D N : ℝ)) := by rfl

/-- Posterior standard deviation `σ_l` of the weighted Dirichlet–multinomial `Bayes@N` score.
Evaluates to `0` when `M = 0`. -/
noncomputable def bayesStd {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (w : Fin (C + 1) → ℝ) (l : Fin L) : ℝ :=
  Real.sqrt
    ((∑ m : Fin M,
      ((∑ k : Fin (C + 1),
          ((bayesNu R R₀ l m k : ℝ) / (bayesTotalConcentration C D N : ℝ)) * (w k - w 0) ^ 2) -
        (∑ k : Fin (C + 1),
          ((bayesNu R R₀ l m k : ℝ) / (bayesTotalConcentration C D N : ℝ)) * (w k - w 0)) ^ 2)) /
      ((M : ℝ) ^ 2 * ((bayesTotalConcentration C D N : ℝ) + 1)))

theorem bayesStd_def {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (w : Fin (C + 1) → ℝ) :
    bayesStd R R₀ w = fun l ↦
      Real.sqrt
        ((∑ m : Fin M,
          ((∑ k : Fin (C + 1),
              ((bayesNu R R₀ l m k : ℝ) / (bayesTotalConcentration C D N : ℝ)) *
                (w k - w 0) ^ 2) -
            (∑ k : Fin (C + 1),
              ((bayesNu R R₀ l m k : ℝ) / (bayesTotalConcentration C D N : ℝ)) *
                (w k - w 0)) ^ 2)) /
          ((M : ℝ) ^ 2 * ((bayesTotalConcentration C D N : ℝ) + 1))) := by rfl

@[simp]
theorem bayesStd_apply {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (w : Fin (C + 1) → ℝ) (l : Fin L) :
    bayesStd R R₀ w l =
      Real.sqrt
        ((∑ m : Fin M,
          ((∑ k : Fin (C + 1),
              ((bayesNu R R₀ l m k : ℝ) / (bayesTotalConcentration C D N : ℝ)) *
                (w k - w 0) ^ 2) -
            (∑ k : Fin (C + 1),
              ((bayesNu R R₀ l m k : ℝ) / (bayesTotalConcentration C D N : ℝ)) *
                (w k - w 0)) ^ 2)) /
          ((M : ℝ) ^ 2 * ((bayesTotalConcentration C D N : ℝ) + 1))) := by rfl

/-- Normal-quantile conservative `Bayes@N` score `μ_l + Φ⁻¹(q) σ_l`, using the standard normal
quantile `(ProbabilityTheory.gaussianReal 0 1).quantile q`. -/
noncomputable def bayesLCB {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (w : Fin (C + 1) → ℝ) (q : ℝ) (l : Fin L) : ℝ :=
  bayesMean R R₀ w l + (ProbabilityTheory.gaussianReal 0 1).quantile q * bayesStd R R₀ w l

theorem bayesLCB_def {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (w : Fin (C + 1) → ℝ) (q : ℝ) :
    bayesLCB R R₀ w q = fun l ↦
      bayesMean R R₀ w l + (ProbabilityTheory.gaussianReal 0 1).quantile q * bayesStd R R₀ w l :=
  by rfl

@[simp]
theorem bayesLCB_apply {L M N C D : ℕ} (R : CatTensor L M N C)
    (R₀ : Fin M → Fin D → Fin (C + 1)) (w : Fin (C + 1) → ℝ) (q : ℝ) (l : Fin L) :
    bayesLCB R R₀ w q l =
      bayesMean R R₀ w l + (ProbabilityTheory.gaussianReal 0 1).quantile q * bayesStd R R₀ w l :=
  by rfl

/-- Uniform-prior binary posterior mean `Bayes_U@N` (`C = 1`, `D = 0`, `w = ![0, 1]`). -/
noncomputable def bayesUniformBinary {L M N : ℕ} (R : ResponseTensor L M N)
    (l : Fin L) : ℝ :=
  bayesMean (fun l' m n ↦ if R l' m n then (1 : Fin 2) else 0)
    (fun (_ : Fin M) ↦ Fin.elim0) (![0, 1] : Fin 2 → ℝ) l

theorem bayesUniformBinary_def {L M N : ℕ} (R : ResponseTensor L M N) :
    bayesUniformBinary R = fun l ↦
      bayesMean (fun l' m n ↦ if R l' m n then (1 : Fin 2) else 0)
        (fun (_ : Fin M) ↦ Fin.elim0) (![0, 1] : Fin 2 → ℝ) l := by rfl

@[simp]
theorem bayesUniformBinary_apply {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) :
    bayesUniformBinary R l =
      bayesMean (fun l' m n ↦ if R l' m n then (1 : Fin 2) else 0)
        (fun (_ : Fin M) ↦ Fin.elim0) (![0, 1] : Fin 2 → ℝ) l := by rfl

/-- Closed-form binary `Bayes_U@N` score `(S_l + M) / (M (N + 2))`. Evaluates to `0` when
`M = 0`. -/
noncomputable def bayesUniformBinaryScore {L M N : ℕ} (R : ResponseTensor L M N)
    (l : Fin L) : ℝ :=
  ((totalSolveCount R l : ℝ) + (M : ℝ)) / ((M : ℝ) * ((N : ℝ) + 2))

theorem bayesUniformBinaryScore_def {L M N : ℕ} (R : ResponseTensor L M N) :
    bayesUniformBinaryScore R =
      fun l ↦ ((totalSolveCount R l : ℝ) + (M : ℝ)) / ((M : ℝ) * ((N : ℝ) + 2)) := by rfl

@[simp]
theorem bayesUniformBinaryScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) :
    bayesUniformBinaryScore R l =
      ((totalSolveCount R l : ℝ) + (M : ℝ)) / ((M : ℝ) * ((N : ℝ) + 2)) := by rfl

/-- Empirical-prior binary posterior mean `Bayes_{R_0}@N` with `C = 1`, `w = ![0, 1]`, and
model-specific prior tensor `R₀ : Fin L → Fin M → Fin D → Bool`. -/
noncomputable def bayesGreedyBinary {L M N D : ℕ} (R : ResponseTensor L M N)
    (R₀ : Fin L → Fin M → Fin D → Bool) (l : Fin L) : ℝ :=
  bayesMean (fun l' m n ↦ if R l' m n then (1 : Fin 2) else 0)
    (fun m d ↦ if R₀ l m d then (1 : Fin 2) else 0) (![0, 1] : Fin 2 → ℝ) l

theorem bayesGreedyBinary_def {L M N D : ℕ} (R : ResponseTensor L M N)
    (R₀ : Fin L → Fin M → Fin D → Bool) :
    bayesGreedyBinary R R₀ = fun l ↦
      bayesMean (fun l' m n ↦ if R l' m n then (1 : Fin 2) else 0)
        (fun m d ↦ if R₀ l m d then (1 : Fin 2) else 0) (![0, 1] : Fin 2 → ℝ) l := by rfl

@[simp]
theorem bayesGreedyBinary_apply {L M N D : ℕ} (R : ResponseTensor L M N)
    (R₀ : Fin L → Fin M → Fin D → Bool) (l : Fin L) :
    bayesGreedyBinary R R₀ l =
      bayesMean (fun l' m n ↦ if R l' m n then (1 : Fin 2) else 0)
        (fun m d ↦ if R₀ l m d then (1 : Fin 2) else 0) (![0, 1] : Fin 2 → ℝ) l := by rfl

/-- Closed-form binary `Bayes_{R_0}@N` score `(S_l + S^0_l + M) / (M (N + D + 2))`. Evaluates to
`0` when `M = 0`. -/
noncomputable def bayesGreedyBinaryScore {L M N D : ℕ} (R : ResponseTensor L M N)
    (R₀ : Fin L → Fin M → Fin D → Bool) (l : Fin L) : ℝ :=
  ((totalSolveCount R l : ℝ) +
      (∑ m : Fin M, ∑ d : Fin D, if R₀ l m d then (1 : ℝ) else 0) + (M : ℝ)) /
    ((M : ℝ) * ((N : ℝ) + (D : ℝ) + 2))

theorem bayesGreedyBinaryScore_def {L M N D : ℕ} (R : ResponseTensor L M N)
    (R₀ : Fin L → Fin M → Fin D → Bool) :
    bayesGreedyBinaryScore R R₀ = fun l ↦
      ((totalSolveCount R l : ℝ) +
          (∑ m : Fin M, ∑ d : Fin D, if R₀ l m d then (1 : ℝ) else 0) + (M : ℝ)) /
        ((M : ℝ) * ((N : ℝ) + (D : ℝ) + 2)) := by rfl

@[simp]
theorem bayesGreedyBinaryScore_apply {L M N D : ℕ} (R : ResponseTensor L M N)
    (R₀ : Fin L → Fin M → Fin D → Bool) (l : Fin L) :
    bayesGreedyBinaryScore R R₀ l =
      ((totalSolveCount R l : ℝ) +
          (∑ m : Fin M, ∑ d : Fin D, if R₀ l m d then (1 : ℝ) else 0) + (M : ℝ)) /
        ((M : ℝ) * ((N : ℝ) + (D : ℝ) + 2)) := by rfl

/-! ### Question-level voting quantities -/

/-- Number of questions preferring model `i` to model `j`:
`W^{(q)}_{ij} = ∑_m 1[k_{im} > k_{jm}]`. -/
def questionPrefCount {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℕ :=
  ∑ m : Fin M, if solveCount R j m < solveCount R i m then 1 else 0

theorem questionPrefCount_def {L M N : ℕ} (R : ResponseTensor L M N) :
    questionPrefCount R =
      fun i j ↦ ∑ m : Fin M, if solveCount R j m < solveCount R i m then 1 else 0 := by rfl

@[simp]
theorem questionPrefCount_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    questionPrefCount R i j =
      ∑ m : Fin M, if solveCount R j m < solveCount R i m then 1 else 0 := by rfl

/-- Question-level tied-split preference matrix
`P^{(q)}_{ij} = ∑_m (1[k_{im} > k_{jm}] + (1/2) 1[k_{im} = k_{jm}])`. -/
noncomputable def questionPrefTied {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℝ :=
  ∑ m : Fin M,
    ((if solveCount R j m < solveCount R i m then (1 : ℝ) else 0) +
      (if solveCount R i m = solveCount R j m then (1 / 2 : ℝ) else 0))

theorem questionPrefTied_def {L M N : ℕ} (R : ResponseTensor L M N) :
    questionPrefTied R = fun i j ↦
      ∑ m : Fin M,
        ((if solveCount R j m < solveCount R i m then (1 : ℝ) else 0) +
          (if solveCount R i m = solveCount R j m then (1 / 2 : ℝ) else 0)) := by rfl

@[simp]
theorem questionPrefTied_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    questionPrefTied R i j =
      ∑ m : Fin M,
        ((if solveCount R j m < solveCount R i m then (1 : ℝ) else 0) +
          (if solveCount R i m = solveCount R j m then (1 / 2 : ℝ) else 0)) := by rfl

/-- Question-level pairwise margin `Δ_{ij} = P^{(q)}_{ij} - P^{(q)}_{ji}`. -/
noncomputable def questionMargin {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) : ℝ :=
  questionPrefTied R i j - questionPrefTied R j i

theorem questionMargin_def {L M N : ℕ} (R : ResponseTensor L M N) :
    questionMargin R = fun i j ↦ questionPrefTied R i j - questionPrefTied R j i := by rfl

@[simp]
theorem questionMargin_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    questionMargin R i j = questionPrefTied R i j - questionPrefTied R j i := by rfl

/-- Copeland score `∑_{j ≠ i} sign(W^{(q)}_{ij} - W^{(q)}_{ji})` with `sign 0 = 0`. -/
noncomputable def copelandScore {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    Real.sign ((questionPrefCount R i j : ℝ) - (questionPrefCount R j i : ℝ))

theorem copelandScore_def {L M N : ℕ} (R : ResponseTensor L M N) :
    copelandScore R = fun i ↦
      ∑ j ∈ Finset.univ.erase i,
        Real.sign ((questionPrefCount R i j : ℝ) - (questionPrefCount R j i : ℝ)) := by rfl

@[simp]
theorem copelandScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) :
    copelandScore R i =
      ∑ j ∈ Finset.univ.erase i,
        Real.sign ((questionPrefCount R i j : ℝ) - (questionPrefCount R j i : ℝ)) := by rfl

/-- Question-level decisive win-rate score `(∑_{j ≠ i} W^{(q)}_{ij}) / ∑_{j ≠ i} (W^{(q)}_{ij}
+ W^{(q)}_{ji})`, returning `1 / 2` when the denominator vanishes. -/
noncomputable def winRateScore {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) : ℝ :=
  if (∑ j ∈ Finset.univ.erase i, (questionPrefCount R i j + questionPrefCount R j i)) = 0 then
    (1 / 2 : ℝ)
  else
    ((∑ j ∈ Finset.univ.erase i, questionPrefCount R i j : ℕ) : ℝ) /
      ((∑ j ∈ Finset.univ.erase i, (questionPrefCount R i j + questionPrefCount R j i) : ℕ) : ℝ)

theorem winRateScore_def {L M N : ℕ} (R : ResponseTensor L M N) :
    winRateScore R = fun i ↦
      if (∑ j ∈ Finset.univ.erase i, (questionPrefCount R i j + questionPrefCount R j i)) = 0 then
        (1 / 2 : ℝ)
      else
        ((∑ j ∈ Finset.univ.erase i, questionPrefCount R i j : ℕ) : ℝ) /
          ((∑ j ∈ Finset.univ.erase i,
            (questionPrefCount R i j + questionPrefCount R j i) : ℕ) : ℝ) := by rfl

@[simp]
theorem winRateScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) :
    winRateScore R i =
      if (∑ j ∈ Finset.univ.erase i, (questionPrefCount R i j + questionPrefCount R j i)) = 0 then
        (1 / 2 : ℝ)
      else
        ((∑ j ∈ Finset.univ.erase i, questionPrefCount R i j : ℕ) : ℝ) /
          ((∑ j ∈ Finset.univ.erase i,
            (questionPrefCount R i j + questionPrefCount R j i) : ℕ) : ℝ) := by rfl

/-- Simpson–Kramer minimax score `-max_{j ≠ i} max(0, Δ_{ji})`. Evaluates to `0` when
`L ≤ 1`. -/
noncomputable def minimaxScore {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    -((Finset.univ.erase i).sup' h fun j ↦ max (0 : ℝ) (questionMargin R j i))
  else 0

theorem minimaxScore_def {L M N : ℕ} (R : ResponseTensor L M N) :
    minimaxScore R = fun i ↦
      if h : (Finset.univ.erase i).Nonempty then
        -((Finset.univ.erase i).sup' h fun j ↦ max (0 : ℝ) (questionMargin R j i))
      else 0 := by rfl

@[simp]
theorem minimaxScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (i : Fin L) :
    minimaxScore R i =
      if h : (Finset.univ.erase i).Nonempty then
        -((Finset.univ.erase i).sup' h fun j ↦ max (0 : ℝ) (questionMargin R j i))
      else 0 := by rfl

/-! ### Unordered pair counts for Kendall's tau-b -/

/-- Number of concordant unordered pairs `n_c` (`i < j` with `(x_i - x_j)(y_i - y_j) > 0`). -/
noncomputable def concordantPairs {ι : Type*} [Fintype ι] [LinearOrder ι]
    (x y : ι → ℝ) : ℕ :=
  ((Finset.univ : Finset (ι × ι)).filter
    fun p ↦ p.1 < p.2 ∧ 0 < (x p.1 - x p.2) * (y p.1 - y p.2)).card

theorem concordantPairs_def {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → ℝ) :
    concordantPairs x = fun y ↦
      ((Finset.univ : Finset (ι × ι)).filter
        fun p ↦ p.1 < p.2 ∧ 0 < (x p.1 - x p.2) * (y p.1 - y p.2)).card := by rfl

@[simp]
theorem concordantPairs_apply {ι : Type*} [Fintype ι] [LinearOrder ι] (x y : ι → ℝ) :
    concordantPairs x y =
      ((Finset.univ : Finset (ι × ι)).filter
        fun p ↦ p.1 < p.2 ∧ 0 < (x p.1 - x p.2) * (y p.1 - y p.2)).card := by rfl

/-- Number of discordant unordered pairs `n_d` (`i < j` with `(x_i - x_j)(y_i - y_j) < 0`). -/
noncomputable def discordantPairs {ι : Type*} [Fintype ι] [LinearOrder ι]
    (x y : ι → ℝ) : ℕ :=
  ((Finset.univ : Finset (ι × ι)).filter
    fun p ↦ p.1 < p.2 ∧ (x p.1 - x p.2) * (y p.1 - y p.2) < 0).card

theorem discordantPairs_def {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → ℝ) :
    discordantPairs x = fun y ↦
      ((Finset.univ : Finset (ι × ι)).filter
        fun p ↦ p.1 < p.2 ∧ (x p.1 - x p.2) * (y p.1 - y p.2) < 0).card := by rfl

@[simp]
theorem discordantPairs_apply {ι : Type*} [Fintype ι] [LinearOrder ι] (x y : ι → ℝ) :
    discordantPairs x y =
      ((Finset.univ : Finset (ι × ι)).filter
        fun p ↦ p.1 < p.2 ∧ (x p.1 - x p.2) * (y p.1 - y p.2) < 0).card := by rfl

/-- Number of unordered pairs `n_1` tied in the left ranking (`i < j` with `x_i = x_j`). -/
noncomputable def tiedPairsLeft {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → ℝ) : ℕ :=
  ((Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 < p.2 ∧ x p.1 = x p.2).card

theorem tiedPairsLeft_def {ι : Type*} [Fintype ι] [LinearOrder ι] :
    tiedPairsLeft (ι := ι) = fun x ↦
      ((Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 < p.2 ∧ x p.1 = x p.2).card := by rfl

@[simp]
theorem tiedPairsLeft_apply {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → ℝ) :
    tiedPairsLeft x =
      ((Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 < p.2 ∧ x p.1 = x p.2).card := by rfl

/-- Number of unordered pairs `n_2` tied in the right ranking (`i < j` with `y_i = y_j`). -/
noncomputable def tiedPairsRight {ι : Type*} [Fintype ι] [LinearOrder ι] (y : ι → ℝ) : ℕ :=
  ((Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 < p.2 ∧ y p.1 = y p.2).card

theorem tiedPairsRight_def {ι : Type*} [Fintype ι] [LinearOrder ι] :
    tiedPairsRight (ι := ι) = fun y ↦
      ((Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 < p.2 ∧ y p.1 = y p.2).card := by rfl

@[simp]
theorem tiedPairsRight_apply {ι : Type*} [Fintype ι] [LinearOrder ι] (y : ι → ℝ) :
    tiedPairsRight y =
      ((Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 < p.2 ∧ y p.1 = y p.2).card := by rfl

/-- Count-based Kendall's $\tau_b$ formula `(n_c - n_d) / √((n_0 - n_1)(n_0 - n_2))` with
`n_0 = n (n - 1) / 2`. Evaluates to `0` if either ranking is constant. -/
noncomputable def kendallTauBCounts {ι : Type*} [Fintype ι] [LinearOrder ι]
    (x y : ι → ℝ) : ℝ :=
  ((concordantPairs x y : ℝ) - (discordantPairs x y : ℝ)) /
    Real.sqrt
      ((((Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) : ℝ) - (tiedPairsLeft x : ℝ)) *
        (((Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) : ℝ) - (tiedPairsRight y : ℝ)))

theorem kendallTauBCounts_def {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → ℝ) :
    kendallTauBCounts x = fun y ↦
      ((concordantPairs x y : ℝ) - (discordantPairs x y : ℝ)) /
        Real.sqrt
          ((((Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) : ℝ) - (tiedPairsLeft x : ℝ)) *
            (((Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) : ℝ) -
              (tiedPairsRight y : ℝ))) := by rfl

@[simp]
theorem kendallTauBCounts_apply {ι : Type*} [Fintype ι] [LinearOrder ι] (x y : ι → ℝ) :
    kendallTauBCounts x y =
      ((concordantPairs x y : ℝ) - (discordantPairs x y : ℝ)) /
        Real.sqrt
          ((((Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) : ℝ) - (tiedPairsLeft x : ℝ)) *
            (((Fintype.card ι * (Fintype.card ι - 1) / 2 : ℕ) : ℝ) -
              (tiedPairsRight y : ℝ))) := by rfl

end Papers.arxiv_2603_10960
