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

public import PaperLib.Statistics.Estimation.PairedComparison.BradleyTerry
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2603_10960.Defs

/-!
# Additional Ranking Method Definitions for Test-Time Scaling

This module defines the remaining ranking methods from `arXiv:2603.10960v1` (*Ranking Reasoning
LLMs under Test-Time Scaling*, Appendix `scorio.tex` and Section `method.tex`) on canonical
`Mathlib` and `PaperLib` carriers under standard Lean axioms, complementing
`Papers.arxiv_2603_10960.Defs`.

## Main declarations

- Voting rules: `tieAvgRank`, `bordaScore`, `kemenyYoungObj`.
- Bayesian methods: `thompsonPostParams`, `bayesianBTPostLogDens`.
- Tie-extended paired comparisons: `davidsonWinProb`, `davidsonTieProb`, `davidsonLogLik`,
  `raoKupperWinProb`, `raoKupperTieProb`, `raoKupperLogLik`.
- Sequential rating systems: `eloExpectedScore`, `eloUpdatePair`, `glickoQ`, `glickoG`,
  `glickoExpectedScore`, `glickoInvD2`, `glickoUpdateRD`, `glickoUpdateRating`.
- Listwise / setwise choice models: `luceTieFactor`, `davidsonLuceZ`, `davidsonLuceEventProb`,
  `plackettLuceMMDenominator`, `plackettLuceMMCoordUpdate`, `plackettLuceMMSweep`,
  `plackettLuceMMStep`, `plackettLuceMMInit`, `plackettLuceMMIter`.
- Item response theory (using `Real.sigmoid`): `binomialLogLik`, `raschProb`, `twoPLProb`,
  `threePLProb`, `raschLogLik`, `twoPLLogLik`, `threePLLogLik`, `dynamicIRTProb`,
  `dynamicIRTLogLik`.
- Graph, spectral, seriation, and HodgeRank methods: `pageRankTransition`, `pageRankEquation`,
  `spectralSelfLoopMatrix`, `rankCentralityMatrix`, `alphaRankFixation`, `alphaRankMatrix`,
  `nashExpectedScore`, `serialRankSimilarity`, `serialRankLaplacian`, `hodgeObjective`.
-/

public section

open scoped BigOperators Matrix
open PaperLib

namespace Papers.arxiv_2603_10960

/-! ### Voting rules -/

/-- One-indexed descending average-tie rank `r_{lm}` of `solveCount R l m` among all models
`l' : Fin L` on question `m`. -/
noncomputable def tieAvgRank {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M)
    (l : Fin L) : ℝ :=
  1 + ((Finset.univ.filter fun l' ↦ solveCount R l m < solveCount R l' m).card : ℝ) +
    (((Finset.univ.filter fun l' ↦ solveCount R l' m = solveCount R l m).card : ℝ) - 1) / 2
theorem tieAvgRank_def {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M) :
    tieAvgRank R m = fun l ↦
      1 + ((Finset.univ.filter fun l' ↦ solveCount R l m < solveCount R l' m).card : ℝ) +
        (((Finset.univ.filter fun l' ↦ solveCount R l' m = solveCount R l m).card : ℝ) - 1) /
          2 := by rfl
@[simp] theorem tieAvgRank_apply {L M N : ℕ} (R : ResponseTensor L M N) (m : Fin M)
    (l : Fin L) :
    tieAvgRank R m l =
      1 + ((Finset.univ.filter fun l' ↦ solveCount R l m < solveCount R l' m).card : ℝ) +
        (((Finset.univ.filter fun l' ↦ solveCount R l' m = solveCount R l m).card : ℝ) - 1) /
          2 := by rfl

/-- Borda score `s_l^{\mathrm{Borda}} = ∑_m (L - r_{lm})` across all `M` questions. -/
noncomputable def bordaScore {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) : ℝ :=
  ∑ m : Fin M, ((L : ℝ) - tieAvgRank R m l)
theorem bordaScore_def {L M N : ℕ} (R : ResponseTensor L M N) :
    bordaScore R = fun l ↦ ∑ m : Fin M, ((L : ℝ) - tieAvgRank R m l) := by rfl
@[simp] theorem bordaScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (l : Fin L) :
    bordaScore R l = ∑ m : Fin M, ((L : ℝ) - tieAvgRank R m l) := by rfl

/-- Kemeny–Young objective `∑_{i < j} P^{(q)}_{π(i), π(j)}` measuring agreement with the
question-level tied-split preference matrix along ranking `π` (where `π 0` is ranked best). -/
noncomputable def kemenyYoungObj {L M N : ℕ} (R : ResponseTensor L M N)
    (π : Equiv.Perm (Fin L)) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 < p.2),
    questionPrefTied R (π p.1) (π p.2)
theorem kemenyYoungObj_def {L M N : ℕ} (R : ResponseTensor L M N) :
    kemenyYoungObj R = fun π ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 < p.2),
        questionPrefTied R (π p.1) (π p.2) := by rfl
@[simp] theorem kemenyYoungObj_apply {L M N : ℕ} (R : ResponseTensor L M N)
    (π : Equiv.Perm (Fin L)) :
    kemenyYoungObj R π =
      ∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 < p.2),
        questionPrefTied R (π p.1) (π p.2) := by rfl

/-! ### Bayesian methods -/

/-- Conjugate Beta posterior parameters `(α + S_l, β + M N - S_l)` for Thompson sampling over
aggregate success probability `p_l` with Beta`(α, β)` prior. -/
def thompsonPostParams {L M N : ℕ} (R : ResponseTensor L M N) (α β : ℝ)
    (l : Fin L) : ℝ × ℝ :=
  (α + (totalSolveCount R l : ℝ), β + ((M * N : ℕ) : ℝ) - (totalSolveCount R l : ℝ))
theorem thompsonPostParams_def {L M N : ℕ} (R : ResponseTensor L M N) (α β : ℝ) :
    thompsonPostParams R α β = fun l ↦
      (α + (totalSolveCount R l : ℝ),
        β + ((M * N : ℕ) : ℝ) - (totalSolveCount R l : ℝ)) := by rfl
@[simp] theorem thompsonPostParams_apply {L M N : ℕ} (R : ResponseTensor L M N) (α β : ℝ)
    (l : Fin L) :
    thompsonPostParams R α β l =
      (α + (totalSolveCount R l : ℝ),
        β + ((M * N : ℕ) : ℝ) - (totalSolveCount R l : ℝ)) := by rfl

/-- Unnormalized Bayesian Bradley–Terry log-posterior density with independent centered Gaussian
prior `θ_i ~ N(0, σ^2)` in log-strength coordinates `π_i = exp(θ_i)`. -/
noncomputable def bayesianBTPostLogDens {L M N : ℕ} (R : ResponseTensor L M N) (σ : ℝ)
    (θ : Fin L → ℝ) : ℝ :=
  ProbabilityTheory.bradleyTerryLogLik (winCountReal R) (fun i ↦ Real.exp (θ i)) -
    ∑ i : Fin L, θ i ^ 2 / (2 * σ ^ 2)
theorem bayesianBTPostLogDens_def {L M N : ℕ} (R : ResponseTensor L M N) (σ : ℝ) :
    bayesianBTPostLogDens R σ = fun θ ↦
      ProbabilityTheory.bradleyTerryLogLik (winCountReal R) (fun i ↦ Real.exp (θ i)) -
        ∑ i : Fin L, θ i ^ 2 / (2 * σ ^ 2) := by rfl
@[simp] theorem bayesianBTPostLogDens_apply {L M N : ℕ} (R : ResponseTensor L M N) (σ : ℝ)
    (θ : Fin L → ℝ) :
    bayesianBTPostLogDens R σ θ =
      ProbabilityTheory.bradleyTerryLogLik (winCountReal R) (fun i ↦ Real.exp (θ i)) -
        ∑ i : Fin L, θ i ^ 2 / (2 * σ ^ 2) := by rfl

/-! ### Tie-extended paired-comparison models -/

/-- Davidson paired-comparison win probability `π_i / (π_i + π_j + ν √(π_i π_j))`. -/
noncomputable def davidsonWinProb {ι : Type*} (π : ι → ℝ) (ν : ℝ) (i j : ι) : ℝ :=
  π i / (π i + π j + ν * Real.sqrt (π i * π j))
theorem davidsonWinProb_def {ι : Type*} (π : ι → ℝ) (ν : ℝ) :
    davidsonWinProb π ν =
      fun i j ↦ π i / (π i + π j + ν * Real.sqrt (π i * π j)) := by rfl
@[simp] theorem davidsonWinProb_apply {ι : Type*} (π : ι → ℝ) (ν : ℝ) (i j : ι) :
    davidsonWinProb π ν i j = π i / (π i + π j + ν * Real.sqrt (π i * π j)) := by rfl

/-- Davidson paired-comparison tie probability `ν √(π_i π_j) / (π_i + π_j + ν √(π_i π_j))`. -/
noncomputable def davidsonTieProb {ι : Type*} (π : ι → ℝ) (ν : ℝ) (i j : ι) : ℝ :=
  (ν * Real.sqrt (π i * π j)) / (π i + π j + ν * Real.sqrt (π i * π j))
theorem davidsonTieProb_def {ι : Type*} (π : ι → ℝ) (ν : ℝ) :
    davidsonTieProb π ν =
      fun i j ↦ (ν * Real.sqrt (π i * π j)) / (π i + π j + ν * Real.sqrt (π i * π j)) := by rfl
@[simp] theorem davidsonTieProb_apply {ι : Type*} (π : ι → ℝ) (ν : ℝ) (i j : ι) :
    davidsonTieProb π ν i j =
      (ν * Real.sqrt (π i * π j)) / (π i + π j + ν * Real.sqrt (π i * π j)) := by rfl

/-- Davidson paired-comparison log-likelihood over distinct pairs `(i, j)` for win counts `W` and
symmetric tie counts `T`. -/
noncomputable def davidsonLogLik {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W T : ι → ι → ℝ) (π : ι → ℝ) (ν : ℝ) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
    (W i j * Real.log (davidsonWinProb π ν i j) +
      (1 / 2 : ℝ) * T i j * Real.log (davidsonTieProb π ν i j))
theorem davidsonLogLik_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W T : ι → ι → ℝ)
    (π : ι → ℝ) :
    davidsonLogLik W T π = fun ν ↦
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (W i j * Real.log (davidsonWinProb π ν i j) +
          (1 / 2 : ℝ) * T i j * Real.log (davidsonTieProb π ν i j)) := by rfl
@[simp] theorem davidsonLogLik_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (W T : ι → ι → ℝ)
    (π : ι → ℝ) (ν : ℝ) :
    davidsonLogLik W T π ν =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (W i j * Real.log (davidsonWinProb π ν i j) +
          (1 / 2 : ℝ) * T i j * Real.log (davidsonTieProb π ν i j)) := by rfl

/-- Rao–Kupper paired-comparison win probability `π_i / (π_i + κ π_j)`. -/
noncomputable def raoKupperWinProb {ι : Type*} (π : ι → ℝ) (κ : ℝ) (i j : ι) : ℝ :=
  π i / (π i + κ * π j)
theorem raoKupperWinProb_def {ι : Type*} (π : ι → ℝ) (κ : ℝ) :
    raoKupperWinProb π κ = fun i j ↦ π i / (π i + κ * π j) := by rfl
@[simp] theorem raoKupperWinProb_apply {ι : Type*} (π : ι → ℝ) (κ : ℝ) (i j : ι) :
    raoKupperWinProb π κ i j = π i / (π i + κ * π j) := by rfl

/-- Rao–Kupper paired-comparison tie probability
`((κ^2 - 1) π_i π_j) / ((π_i + κ π_j)(κ π_i + π_j))`. -/
noncomputable def raoKupperTieProb {ι : Type*} (π : ι → ℝ) (κ : ℝ) (i j : ι) : ℝ :=
  ((κ ^ 2 - 1) * π i * π j) / ((π i + κ * π j) * (κ * π i + π j))
theorem raoKupperTieProb_def {ι : Type*} (π : ι → ℝ) (κ : ℝ) :
    raoKupperTieProb π κ =
      fun i j ↦ ((κ ^ 2 - 1) * π i * π j) / ((π i + κ * π j) * (κ * π i + π j)) := by rfl
@[simp] theorem raoKupperTieProb_apply {ι : Type*} (π : ι → ℝ) (κ : ℝ) (i j : ι) :
    raoKupperTieProb π κ i j =
      ((κ ^ 2 - 1) * π i * π j) / ((π i + κ * π j) * (κ * π i + π j)) := by rfl

/-- Rao–Kupper paired-comparison log-likelihood over distinct pairs `(i, j)` for win counts `W`
and symmetric tie counts `T`. -/
noncomputable def raoKupperLogLik {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W T : ι → ι → ℝ) (π : ι → ℝ) (κ : ℝ) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
    (W i j * Real.log (raoKupperWinProb π κ i j) +
      (1 / 2 : ℝ) * T i j * Real.log (raoKupperTieProb π κ i j))
theorem raoKupperLogLik_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W T : ι → ι → ℝ)
    (π : ι → ℝ) :
    raoKupperLogLik W T π = fun κ ↦
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (W i j * Real.log (raoKupperWinProb π κ i j) +
          (1 / 2 : ℝ) * T i j * Real.log (raoKupperTieProb π κ i j)) := by rfl
@[simp] theorem raoKupperLogLik_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W T : ι → ι → ℝ) (π : ι → ℝ) (κ : ℝ) :
    raoKupperLogLik W T π κ =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (W i j * Real.log (raoKupperWinProb π κ i j) +
          (1 / 2 : ℝ) * T i j * Real.log (raoKupperTieProb π κ i j)) := by rfl

/-! ### Sequential rating systems -/

/-- Elo expected score `E_{ij} = 1 / (1 + 10 ^ ((r_j - r_i) / 400))`. -/
noncomputable def eloExpectedScore {ι : Type*} (r : ι → ℝ) (i j : ι) : ℝ :=
  1 / (1 + (10 : ℝ) ^ ((r j - r i) / 400))
theorem eloExpectedScore_def {ι : Type*} (r : ι → ℝ) :
    eloExpectedScore r = fun i j ↦ 1 / (1 + (10 : ℝ) ^ ((r j - r i) / 400)) := by rfl
@[simp] theorem eloExpectedScore_apply {ι : Type*} (r : ι → ℝ) (i j : ι) :
    eloExpectedScore r i j = 1 / (1 + (10 : ℝ) ^ ((r j - r i) / 400)) := by rfl

/-- Single-match Elo rating update pair `(r_i + K (S_{ij} - E_{ij}), r_j + K ((1 - S_{ij}) - (1 -
E_{ij})))` for models `i` and `j`. -/
noncomputable def eloUpdatePair {L : ℕ} (K sᵢⱼ : ℝ) (r : Fin L → ℝ) (i j : Fin L) : ℝ × ℝ :=
  (r i + K * (sᵢⱼ - eloExpectedScore r i j),
    r j + K * ((1 - sᵢⱼ) - (1 - eloExpectedScore r i j)))
theorem eloUpdatePair_def {L : ℕ} (K sᵢⱼ : ℝ) (r : Fin L → ℝ) (i : Fin L) :
    eloUpdatePair K sᵢⱼ r i = fun j ↦
      (r i + K * (sᵢⱼ - eloExpectedScore r i j),
        r j + K * ((1 - sᵢⱼ) - (1 - eloExpectedScore r i j))) := by rfl
@[simp] theorem eloUpdatePair_apply {L : ℕ} (K sᵢⱼ : ℝ) (r : Fin L → ℝ) (i j : Fin L) :
    eloUpdatePair K sᵢⱼ r i j =
      (r i + K * (sᵢⱼ - eloExpectedScore r i j),
        r j + K * ((1 - sᵢⱼ) - (1 - eloExpectedScore r i j))) := by rfl

/-- Glicko scaling constant `q = log 10 / 400`. -/
noncomputable def glickoQ : ℝ := Real.log 10 / 400
theorem glickoQ_def : glickoQ = Real.log 10 / 400 := by rfl

/-- Glicko rating-deviation attenuation factor `g(RD) = 1 / √(1 + 3 q^2 RD^2 / π^2)`. -/
noncomputable def glickoG (rd : ℝ) : ℝ :=
  1 / Real.sqrt (1 + 3 * glickoQ ^ 2 * rd ^ 2 / Real.pi ^ 2)
theorem glickoG_def :
    glickoG = fun rd ↦ 1 / Real.sqrt (1 + 3 * glickoQ ^ 2 * rd ^ 2 / Real.pi ^ 2) := by rfl
@[simp] theorem glickoG_apply (rd : ℝ) :
    glickoG rd = 1 / Real.sqrt (1 + 3 * glickoQ ^ 2 * rd ^ 2 / Real.pi ^ 2) := by rfl

/-- Glicko expected score `E_{ij} = 1 / (1 + 10 ^ (-g(RD_j)(r_i - r_j) / 400))`. -/
noncomputable def glickoExpectedScore {ι : Type*} (r rd : ι → ℝ) (i j : ι) : ℝ :=
  1 / (1 + (10 : ℝ) ^ (-(glickoG (rd j) * (r i - r j)) / 400))
theorem glickoExpectedScore_def {ι : Type*} (r rd : ι → ℝ) :
    glickoExpectedScore r rd =
      fun i j ↦ 1 / (1 + (10 : ℝ) ^ (-(glickoG (rd j) * (r i - r j)) / 400)) := by rfl
@[simp] theorem glickoExpectedScore_apply {ι : Type*} (r rd : ι → ℝ) (i j : ι) :
    glickoExpectedScore r rd i j =
      1 / (1 + (10 : ℝ) ^ (-(glickoG (rd j) * (r i - r j)) / 400)) := by rfl

/-- Inverse squared Fisher information `1 / d_i^2 = q^2 ∑_{j ∈ opp} g(RD_j)^2 E_{ij} (1 - E_{ij})`
in a Glicko rating period. -/
noncomputable def glickoInvD2 {ι : Type*} (opp : Finset ι) (r rd : ι → ℝ) (i : ι) : ℝ :=
  glickoQ ^ 2 *
    ∑ j ∈ opp,
      glickoG (rd j) ^ 2 * glickoExpectedScore r rd i j * (1 - glickoExpectedScore r rd i j)
theorem glickoInvD2_def {ι : Type*} (opp : Finset ι) (r rd : ι → ℝ) :
    glickoInvD2 opp r rd = fun i ↦
      glickoQ ^ 2 *
        ∑ j ∈ opp,
          glickoG (rd j) ^ 2 * glickoExpectedScore r rd i j *
            (1 - glickoExpectedScore r rd i j) := by rfl
@[simp] theorem glickoInvD2_apply {ι : Type*} (opp : Finset ι) (r rd : ι → ℝ) (i : ι) :
    glickoInvD2 opp r rd i =
      glickoQ ^ 2 *
        ∑ j ∈ opp,
          glickoG (rd j) ^ 2 * glickoExpectedScore r rd i j *
            (1 - glickoExpectedScore r rd i j) := by rfl

/-- Updated Glicko rating deviation `RD_i' = (1 / RD_i^2 + 1 / d_i^2) ^ (-1 / 2)`. -/
noncomputable def glickoUpdateRD {ι : Type*} (opp : Finset ι) (r rd : ι → ℝ) (i : ι) : ℝ :=
  (1 / rd i ^ 2 + glickoInvD2 opp r rd i) ^ (-(1 / 2 : ℝ))
theorem glickoUpdateRD_def {ι : Type*} (opp : Finset ι) (r rd : ι → ℝ) :
    glickoUpdateRD opp r rd =
      fun i ↦ (1 / rd i ^ 2 + glickoInvD2 opp r rd i) ^ (-(1 / 2 : ℝ)) := by rfl
@[simp] theorem glickoUpdateRD_apply {ι : Type*} (opp : Finset ι) (r rd : ι → ℝ) (i : ι) :
    glickoUpdateRD opp r rd i =
      (1 / rd i ^ 2 + glickoInvD2 opp r rd i) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Updated Glicko rating `r_i' = r_i + (q / (1 / RD_i^2 + 1 / d_i^2)) ∑_{j ∈ opp} g(RD_j)
(S_{ij} - E_{ij})`. -/
noncomputable def glickoUpdateRating {ι : Type*} (opp : Finset ι) (s : ι → ι → ℝ)
    (r rd : ι → ℝ) (i : ι) : ℝ :=
  r i + (glickoQ / (1 / rd i ^ 2 + glickoInvD2 opp r rd i)) *
    ∑ j ∈ opp, glickoG (rd j) * (s i j - glickoExpectedScore r rd i j)
theorem glickoUpdateRating_def {ι : Type*} (opp : Finset ι) (s : ι → ι → ℝ) (r rd : ι → ℝ) :
    glickoUpdateRating opp s r rd = fun i ↦
      r i + (glickoQ / (1 / rd i ^ 2 + glickoInvD2 opp r rd i)) *
        ∑ j ∈ opp, glickoG (rd j) * (s i j - glickoExpectedScore r rd i j) := by rfl
@[simp] theorem glickoUpdateRating_apply {ι : Type*} (opp : Finset ι) (s : ι → ι → ℝ)
    (r rd : ι → ℝ) (i : ι) :
    glickoUpdateRating opp s r rd i =
      r i + (glickoQ / (1 / rd i ^ 2 + glickoInvD2 opp r rd i)) *
        ∑ j ∈ opp, glickoG (rd j) * (s i j - glickoExpectedScore r rd i j) := by rfl

/-! ### Listwise and setwise choice models -/

/-- Geometric-mean tie factor `g_t(T) = (∏_{i ∈ T} π_i) ^ (1 / |T|)` in the Davidson–Luce
setwise model. -/
noncomputable def luceTieFactor {L : ℕ} (π : Fin L → ℝ) (T : Finset (Fin L)) : ℝ :=
  (∏ i ∈ T, π i) ^ ((1 : ℝ) / (T.card : ℝ))
theorem luceTieFactor_def {L : ℕ} (π : Fin L → ℝ) :
    luceTieFactor π = fun T ↦ (∏ i ∈ T, π i) ^ ((1 : ℝ) / (T.card : ℝ)) := by rfl
@[simp] theorem luceTieFactor_apply {L : ℕ} (π : Fin L → ℝ) (T : Finset (Fin L)) :
    luceTieFactor π T = (∏ i ∈ T, π i) ^ ((1 : ℝ) / (T.card : ℝ)) := by rfl

/-- Davidson–Luce normalizing constant `Z(S) = ∑_{t=1}^{min(D, |S|)} δ_t ∑_{T ⊆ S, |T|=t}
g_t(T)`. -/
noncomputable def davidsonLuceZ {L : ℕ} (D : ℕ) (δ : ℕ → ℝ) (π : Fin L → ℝ)
    (S : Finset (Fin L)) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (min D S.card), δ t * ∑ T ∈ S.powersetCard t, luceTieFactor π T
theorem davidsonLuceZ_def {L : ℕ} (D : ℕ) (δ : ℕ → ℝ) (π : Fin L → ℝ) :
    davidsonLuceZ D δ π = fun S ↦
      ∑ t ∈ Finset.Icc 1 (min D S.card),
        δ t * ∑ T ∈ S.powersetCard t, luceTieFactor π T := by rfl
@[simp] theorem davidsonLuceZ_apply {L : ℕ} (D : ℕ) (δ : ℕ → ℝ) (π : Fin L → ℝ)
    (S : Finset (Fin L)) :
    davidsonLuceZ D δ π S =
      ∑ t ∈ Finset.Icc 1 (min D S.card),
        δ t * ∑ T ∈ S.powersetCard t, luceTieFactor π T := by rfl

/-- Davidson–Luce setwise-choice event probability `δ_{|U|} g_{|U|}(U) / Z(U ∪ V)`. -/
noncomputable def davidsonLuceEventProb {L : ℕ} (D : ℕ) (δ : ℕ → ℝ) (π : Fin L → ℝ)
    (U V : Finset (Fin L)) : ℝ :=
  (δ U.card * luceTieFactor π U) / davidsonLuceZ D δ π (U ∪ V)
theorem davidsonLuceEventProb_def {L : ℕ} (D : ℕ) (δ : ℕ → ℝ) (π : Fin L → ℝ)
    (U : Finset (Fin L)) :
    davidsonLuceEventProb D δ π U =
      fun V ↦ (δ U.card * luceTieFactor π U) / davidsonLuceZ D δ π (U ∪ V) := by rfl
@[simp] theorem davidsonLuceEventProb_apply {L : ℕ} (D : ℕ) (δ : ℕ → ℝ) (π : Fin L → ℝ)
    (U V : Finset (Fin L)) :
    davidsonLuceEventProb D δ π U V =
      (δ U.card * luceTieFactor π U) / davidsonLuceZ D δ π (U ∪ V) := by rfl

/-- Minorization–maximization denominator `d_i = ∑_{j ≠ i : W_{ij} + W_{ji} > 0} (W_{ij} + W_{ji})
/ (π_i + π_j)` for the Plackett–Luce / Bradley–Terry MM update. -/
noncomputable def plackettLuceMMDenominator {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ)
    (i : Fin L) : ℝ :=
  ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ 0 < W i j + W j i),
    (W i j + W j i) / (π i + π j)
theorem plackettLuceMMDenominator_def {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ) :
    plackettLuceMMDenominator W π = fun i ↦
      ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ 0 < W i j + W j i),
        (W i j + W j i) / (π i + π j) := by rfl
@[simp] theorem plackettLuceMMDenominator_apply {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ)
    (i : Fin L) :
    plackettLuceMMDenominator W π i =
      ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ 0 < W i j + W j i),
        (W i j + W j i) / (π i + π j) := by rfl

/-- Single sequential coordinate update `π_i ← (∑_j W_{ij}) / d_i(π)` in Algorithm 5
(`alg:app:pl_mm`). -/
noncomputable def plackettLuceMMCoordUpdate {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ)
    (i : Fin L) : Fin L → ℝ :=
  Function.update π i ((∑ j : Fin L, W i j) / plackettLuceMMDenominator W π i)

theorem plackettLuceMMCoordUpdate_def {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ) :
    plackettLuceMMCoordUpdate W π =
      fun i ↦ Function.update π i ((∑ j : Fin L, W i j) / plackettLuceMMDenominator W π i) := by
  rfl

@[simp] theorem plackettLuceMMCoordUpdate_apply {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ)
    (i j : Fin L) :
    plackettLuceMMCoordUpdate W π i j =
      Function.update π i ((∑ k : Fin L, W i k) / plackettLuceMMDenominator W π i) j := by rfl

/-- Unnormalized sequential coordinatewise sweep `for i = 1 to L: π_i ← w_i / d_i(π)` in
Algorithm 5 (`alg:app:pl_mm`). -/
noncomputable def plackettLuceMMSweep {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ) :
    Fin L → ℝ :=
  (List.finRange L).foldl (plackettLuceMMCoordUpdate W) π

theorem plackettLuceMMSweep_def {L : ℕ} (W : Fin L → Fin L → ℝ) :
    plackettLuceMMSweep W =
      fun π ↦ (List.finRange L).foldl (plackettLuceMMCoordUpdate W) π := by rfl

@[simp] theorem plackettLuceMMSweep_apply {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ)
    (i : Fin L) :
    plackettLuceMMSweep W π i =
      (List.finRange L).foldl (plackettLuceMMCoordUpdate W) π i := by rfl

/-- Normalized Plackett–Luce / Bradley–Terry MM update step (Algorithm 5, `alg:app:pl_mm`):
sequential coordinatewise sweep followed by normalization to unit sum. -/
noncomputable def plackettLuceMMStep {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ)
    (i : Fin L) : ℝ :=
  plackettLuceMMSweep W π i / ∑ k : Fin L, plackettLuceMMSweep W π k

theorem plackettLuceMMStep_def {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ) :
    plackettLuceMMStep W π =
      fun i ↦ plackettLuceMMSweep W π i / ∑ k : Fin L, plackettLuceMMSweep W π k := by rfl

@[simp] theorem plackettLuceMMStep_apply {L : ℕ} (W : Fin L → Fin L → ℝ) (π : Fin L → ℝ)
    (i : Fin L) :
    plackettLuceMMStep W π i =
      plackettLuceMMSweep W π i / ∑ k : Fin L, plackettLuceMMSweep W π k := by rfl

/-- Initial normalized strength vector `π_i ∝ ∑_j W_{ij}` for Algorithm 5 (`alg:app:pl_mm`). -/
noncomputable def plackettLuceMMInit {L : ℕ} (W : Fin L → Fin L → ℝ) (i : Fin L) : ℝ :=
  (∑ j : Fin L, W i j) / ∑ k : Fin L, ∑ j : Fin L, W k j

theorem plackettLuceMMInit_def {L : ℕ} (W : Fin L → Fin L → ℝ) :
    plackettLuceMMInit W =
      fun i ↦ (∑ j : Fin L, W i j) / ∑ k : Fin L, ∑ j : Fin L, W k j := by rfl

@[simp] theorem plackettLuceMMInit_apply {L : ℕ} (W : Fin L → Fin L → ℝ) (i : Fin L) :
    plackettLuceMMInit W i =
      (∑ j : Fin L, W i j) / ∑ k : Fin L, ∑ j : Fin L, W k j := by rfl

/-- Output of `T` normalized sequential sweeps of Algorithm 5 (`alg:app:pl_mm`) starting from
`plackettLuceMMInit W`. -/
noncomputable def plackettLuceMMIter {L : ℕ} (W : Fin L → Fin L → ℝ) (T : ℕ) : Fin L → ℝ :=
  (plackettLuceMMStep W)^[T] (plackettLuceMMInit W)

theorem plackettLuceMMIter_def {L : ℕ} (W : Fin L → Fin L → ℝ) (T : ℕ) :
    plackettLuceMMIter W T = (plackettLuceMMStep W)^[T] (plackettLuceMMInit W) := by rfl

@[simp] theorem plackettLuceMMIter_apply {L : ℕ} (W : Fin L → Fin L → ℝ) (T : ℕ)
    (i : Fin L) :
    plackettLuceMMIter W T i = (plackettLuceMMStep W)^[T] (plackettLuceMMInit W) i := by rfl

/-! ### Item response theory models -/

/-- Binomial log-likelihood `k log p + (n - k) log(1 - p)` (up to the combinatorial constant
`log (choose n k)`). -/
noncomputable def binomialLogLik (k n : ℕ) (p : ℝ) : ℝ :=
  (k : ℝ) * Real.log p + ((n : ℝ) - (k : ℝ)) * Real.log (1 - p)

theorem binomialLogLik_def (k n : ℕ) :
    binomialLogLik k n =
      fun p ↦ (k : ℝ) * Real.log p + ((n : ℝ) - (k : ℝ)) * Real.log (1 - p) := by rfl

@[simp] theorem binomialLogLik_apply (k n : ℕ) (p : ℝ) :
    binomialLogLik k n p =
      (k : ℝ) * Real.log p + ((n : ℝ) - (k : ℝ)) * Real.log (1 - p) := by rfl

/-- Rasch (1PL) item response probability `Real.sigmoid (θ - b)`. -/
noncomputable def raschProb (θ b : ℝ) : ℝ := Real.sigmoid (θ - b)
theorem raschProb_def (θ : ℝ) : raschProb θ = fun b ↦ Real.sigmoid (θ - b) := by rfl
@[simp] theorem raschProb_apply (θ b : ℝ) : raschProb θ b = Real.sigmoid (θ - b) := by rfl

/-- Two-parameter logistic (2PL) item response probability `Real.sigmoid (a * (θ - b))`. -/
noncomputable def twoPLProb (θ a b : ℝ) : ℝ := Real.sigmoid (a * (θ - b))
theorem twoPLProb_def (θ a : ℝ) : twoPLProb θ a = fun b ↦ Real.sigmoid (a * (θ - b)) := by rfl
@[simp] theorem twoPLProb_apply (θ a b : ℝ) :
    twoPLProb θ a b = Real.sigmoid (a * (θ - b)) := by rfl

/-- Three-parameter logistic (3PL) item response probability
`c + (1 - c) * Real.sigmoid (a * (θ - b))`. -/
noncomputable def threePLProb (θ a b c : ℝ) : ℝ := c + (1 - c) * Real.sigmoid (a * (θ - b))
theorem threePLProb_def (θ a b : ℝ) :
    threePLProb θ a b = fun c ↦ c + (1 - c) * Real.sigmoid (a * (θ - b)) := by rfl
@[simp] theorem threePLProb_apply (θ a b c : ℝ) :
    threePLProb θ a b c = c + (1 - c) * Real.sigmoid (a * (θ - b)) := by rfl

/-- Binomial Rasch (1PL) log-likelihood `∑_{l, m} ℓ(k_{lm}; N, raschProb (θ l) (b m))`. -/
noncomputable def raschLogLik {L M N : ℕ} (R : ResponseTensor L M N) (θ : Fin L → ℝ)
    (b : Fin M → ℝ) : ℝ :=
  ∑ l : Fin L, ∑ m : Fin M, binomialLogLik (solveCount R l m) N (raschProb (θ l) (b m))
theorem raschLogLik_def {L M N : ℕ} (R : ResponseTensor L M N) (θ : Fin L → ℝ) :
    raschLogLik R θ = fun b ↦
      ∑ l : Fin L, ∑ m : Fin M,
        binomialLogLik (solveCount R l m) N (raschProb (θ l) (b m)) := by rfl
@[simp] theorem raschLogLik_apply {L M N : ℕ} (R : ResponseTensor L M N) (θ : Fin L → ℝ)
    (b : Fin M → ℝ) :
    raschLogLik R θ b =
      ∑ l : Fin L, ∑ m : Fin M,
        binomialLogLik (solveCount R l m) N (raschProb (θ l) (b m)) := by rfl

/-- Binomial 2PL IRT log-likelihood `∑_{l, m} ℓ(k_{lm}; N, twoPLProb (θ l) (a m) (b m))`. -/
noncomputable def twoPLLogLik {L M N : ℕ} (R : ResponseTensor L M N) (θ : Fin L → ℝ)
    (a b : Fin M → ℝ) : ℝ :=
  ∑ l : Fin L, ∑ m : Fin M, binomialLogLik (solveCount R l m) N (twoPLProb (θ l) (a m) (b m))
theorem twoPLLogLik_def {L M N : ℕ} (R : ResponseTensor L M N) (θ : Fin L → ℝ) (a : Fin M → ℝ) :
    twoPLLogLik R θ a = fun b ↦
      ∑ l : Fin L, ∑ m : Fin M,
        binomialLogLik (solveCount R l m) N (twoPLProb (θ l) (a m) (b m)) := by rfl
@[simp] theorem twoPLLogLik_apply {L M N : ℕ} (R : ResponseTensor L M N) (θ : Fin L → ℝ)
    (a b : Fin M → ℝ) :
    twoPLLogLik R θ a b =
      ∑ l : Fin L, ∑ m : Fin M,
        binomialLogLik (solveCount R l m) N (twoPLProb (θ l) (a m) (b m)) := by rfl

/-- Binomial 3PL IRT log-likelihood
`∑_{l, m} ℓ(k_{lm}; N, threePLProb (θ l) (a m) (b m) (c m))`. -/
noncomputable def threePLLogLik {L M N : ℕ} (R : ResponseTensor L M N) (θ : Fin L → ℝ)
    (a b c : Fin M → ℝ) : ℝ :=
  ∑ l : Fin L, ∑ m : Fin M,
    binomialLogLik (solveCount R l m) N (threePLProb (θ l) (a m) (b m) (c m))
theorem threePLLogLik_def {L M N : ℕ} (R : ResponseTensor L M N) (θ : Fin L → ℝ)
    (a b : Fin M → ℝ) :
    threePLLogLik R θ a b = fun c ↦
      ∑ l : Fin L, ∑ m : Fin M,
        binomialLogLik (solveCount R l m) N (threePLProb (θ l) (a m) (b m) (c m)) := by rfl
@[simp] theorem threePLLogLik_apply {L M N : ℕ} (R : ResponseTensor L M N) (θ : Fin L → ℝ)
    (a b c : Fin M → ℝ) :
    threePLLogLik R θ a b c =
      ∑ l : Fin L, ∑ m : Fin M,
        binomialLogLik (solveCount R l m) N (threePLProb (θ l) (a m) (b m) (c m)) := by rfl

/-- Longitudinal dynamic IRT success probability `Real.sigmoid (θ_0 + θ_1 * t - b)`. -/
noncomputable def dynamicIRTProb (θ₀ θ₁ t b : ℝ) : ℝ := Real.sigmoid (θ₀ + θ₁ * t - b)
theorem dynamicIRTProb_def (θ₀ θ₁ t : ℝ) :
    dynamicIRTProb θ₀ θ₁ t = fun b ↦ Real.sigmoid (θ₀ + θ₁ * t - b) := by rfl
@[simp] theorem dynamicIRTProb_apply (θ₀ θ₁ t b : ℝ) :
    dynamicIRTProb θ₀ θ₁ t b = Real.sigmoid (θ₀ + θ₁ * t - b) := by rfl

/-- Bernoulli log-likelihood across all `(l, m, n)` for the longitudinal dynamic IRT growth
model with normalized time grid `t : Fin N → ℝ`. -/
noncomputable def dynamicIRTLogLik {L M N : ℕ} (R : ResponseTensor L M N) (t : Fin N → ℝ)
    (θ₀ θ₁ : Fin L → ℝ) (b : Fin M → ℝ) : ℝ :=
  ∑ l : Fin L, ∑ m : Fin M, ∑ n : Fin N,
    if R l m n then Real.log (dynamicIRTProb (θ₀ l) (θ₁ l) (t n) (b m))
    else Real.log (1 - dynamicIRTProb (θ₀ l) (θ₁ l) (t n) (b m))
theorem dynamicIRTLogLik_def {L M N : ℕ} (R : ResponseTensor L M N) (t : Fin N → ℝ)
    (θ₀ θ₁ : Fin L → ℝ) :
    dynamicIRTLogLik R t θ₀ θ₁ = fun b ↦
      ∑ l : Fin L, ∑ m : Fin M, ∑ n : Fin N,
        if R l m n then Real.log (dynamicIRTProb (θ₀ l) (θ₁ l) (t n) (b m))
        else Real.log (1 - dynamicIRTProb (θ₀ l) (θ₁ l) (t n) (b m)) := by rfl
@[simp] theorem dynamicIRTLogLik_apply {L M N : ℕ} (R : ResponseTensor L M N) (t : Fin N → ℝ)
    (θ₀ θ₁ : Fin L → ℝ) (b : Fin M → ℝ) :
    dynamicIRTLogLik R t θ₀ θ₁ b =
      ∑ l : Fin L, ∑ m : Fin M, ∑ n : Fin N,
        if R l m n then Real.log (dynamicIRTProb (θ₀ l) (θ₁ l) (t n) (b m))
        else Real.log (1 - dynamicIRTProb (θ₀ l) (θ₁ l) (t n) (b m)) := by rfl

/-! ### Graph, spectral, seriation, and HodgeRank methods -/

/-- Column-stochastic PageRank transition matrix `P_{ij} = P̂_{i ≻ j} / ∑_{k ≠ j} P̂_{k ≻ j}`
(`i ≠ j`), with uniform dangling-node column `1 / L` whenever the off-diagonal column sum is
zero. -/
noncomputable def pageRankTransition {L M N : ℕ} (R : ResponseTensor L M N) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦
    if (∑ k ∈ Finset.univ.erase j, tiedSplitWinProb R k j) = 0 then (1 : ℝ) / (L : ℝ)
    else if i = j then 0
    else tiedSplitWinProb R i j / ∑ k ∈ Finset.univ.erase j, tiedSplitWinProb R k j
theorem pageRankTransition_def {L M N : ℕ} (R : ResponseTensor L M N) :
    pageRankTransition R = Matrix.of fun i j ↦
      if (∑ k ∈ Finset.univ.erase j, tiedSplitWinProb R k j) = 0 then (1 : ℝ) / (L : ℝ)
      else if i = j then 0
      else tiedSplitWinProb R i j / ∑ k ∈ Finset.univ.erase j, tiedSplitWinProb R k j := by rfl
@[simp] theorem pageRankTransition_apply {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    pageRankTransition R i j =
      if (∑ k ∈ Finset.univ.erase j, tiedSplitWinProb R k j) = 0 then (1 : ℝ) / (L : ℝ)
      else if i = j then 0
      else tiedSplitWinProb R i j / ∑ k ∈ Finset.univ.erase j, tiedSplitWinProb R k j := by rfl

/-- PageRank fixed-point equation `r = d • (P *ᵥ r) + ((1 - d) / L) • 1` for damping factor
`d`. -/
noncomputable def pageRankEquation {L M N : ℕ} (R : ResponseTensor L M N) (d : ℝ)
    (r : Fin L → ℝ) : Prop :=
  r = d • (pageRankTransition R *ᵥ r) + ((1 - d) / (L : ℝ)) • (1 : Fin L → ℝ)
theorem pageRankEquation_def {L M N : ℕ} (R : ResponseTensor L M N) (d : ℝ) :
    pageRankEquation R d = fun r ↦
      r = d • (pageRankTransition R *ᵥ r) + ((1 - d) / (L : ℝ)) • (1 : Fin L → ℝ) := by rfl
@[simp] theorem pageRankEquation_iff {L M N : ℕ} (R : ResponseTensor L M N) (d : ℝ)
    (r : Fin L → ℝ) :
    pageRankEquation R d r ↔
      r = d • (pageRankTransition R *ᵥ r) + ((1 - d) / (L : ℝ)) • (1 : Fin L → ℝ) := Iff.rfl

/-- Spectral eigenvector-centrality matrix `W` with off-diagonal entries `P̂_{i ≻ j}` and
self-loop diagonal `W_{ii} = ∑_{k ≠ i} P̂_{i ≻ k}`. -/
noncomputable def spectralSelfLoopMatrix {L M N : ℕ} (R : ResponseTensor L M N) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k ∈ Finset.univ.erase i, tiedSplitWinProb R i k
    else tiedSplitWinProb R i j
theorem spectralSelfLoopMatrix_def {L M N : ℕ} (R : ResponseTensor L M N) :
    spectralSelfLoopMatrix R = Matrix.of fun i j ↦
      if i = j then ∑ k ∈ Finset.univ.erase i, tiedSplitWinProb R i k
      else tiedSplitWinProb R i j := by rfl
@[simp] theorem spectralSelfLoopMatrix_apply {L M N : ℕ} (R : ResponseTensor L M N)
    (i j : Fin L) :
    spectralSelfLoopMatrix R i j =
      if i = j then ∑ k ∈ Finset.univ.erase i, tiedSplitWinProb R i k
      else tiedSplitWinProb R i j := by rfl

/-- Rank Centrality row-stochastic transition matrix with off-diagonal entries
`P_{ij} = P̂_{j ≻ i} / (L - 1)` and diagonal `P_{ii} = 1 - ∑_{k ≠ i} P_{ik}`. -/
noncomputable def rankCentralityMatrix {L M N : ℕ} (R : ResponseTensor L M N) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ k ∈ Finset.univ.erase i, tiedSplitWinProb R k i / ((L : ℝ) - 1)
    else tiedSplitWinProb R j i / ((L : ℝ) - 1)
theorem rankCentralityMatrix_def {L M N : ℕ} (R : ResponseTensor L M N) :
    rankCentralityMatrix R = Matrix.of fun i j ↦
      if i = j then 1 - ∑ k ∈ Finset.univ.erase i, tiedSplitWinProb R k i / ((L : ℝ) - 1)
      else tiedSplitWinProb R j i / ((L : ℝ) - 1) := by rfl
@[simp] theorem rankCentralityMatrix_apply {L M N : ℕ} (R : ResponseTensor L M N)
    (i j : Fin L) :
    rankCentralityMatrix R i j =
      if i = j then 1 - ∑ k ∈ Finset.univ.erase i, tiedSplitWinProb R k i / ((L : ℝ) - 1)
      else tiedSplitWinProb R j i / ((L : ℝ) - 1) := by rfl

/-- Constant-sum `α`-Rank fixation probability `ρ_{r, s}` for population size `m`, selection
intensity `α`, and mutant-vs-resident payoff `p_{rs}`. -/
noncomputable def alphaRankFixation (α : ℝ) (m : ℕ) (pᵣₛ : ℝ) : ℝ :=
  if α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2) = 0 then (1 : ℝ) / (m : ℝ)
  else
    (1 - Real.exp (-(α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2)))) /
      (1 - Real.exp (-(m : ℝ) * (α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2))))
theorem alphaRankFixation_def (α : ℝ) (m : ℕ) :
    alphaRankFixation α m = fun pᵣₛ ↦
      if α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2) = 0 then (1 : ℝ) / (m : ℝ)
      else
        (1 - Real.exp (-(α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2)))) /
          (1 - Real.exp (-(m : ℝ) * (α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2)))) := by rfl
@[simp] theorem alphaRankFixation_apply (α : ℝ) (m : ℕ) (pᵣₛ : ℝ) :
    alphaRankFixation α m pᵣₛ =
      if α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2) = 0 then (1 : ℝ) / (m : ℝ)
      else
        (1 - Real.exp (-(α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2)))) /
          (1 - Real.exp (-(m : ℝ) * (α * ((m : ℝ) / ((m : ℝ) - 1)) * (pᵣₛ - 1 / 2)))) := by rfl

/-- `α`-Rank row-stochastic Markov transition matrix `C_{sr} = ρ_{r, s} / (L - 1)` (`s ≠ r`) and
`C_{ss} = 1 - ∑_{r ≠ s} C_{sr}`. -/
noncomputable def alphaRankMatrix {L M N : ℕ} (R : ResponseTensor L M N) (α : ℝ) (m : ℕ) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun s r ↦
    if s = r then
      1 - ∑ r' ∈ Finset.univ.erase s,
        alphaRankFixation α m (tiedSplitWinProb R r' s) / ((L : ℝ) - 1)
    else alphaRankFixation α m (tiedSplitWinProb R r s) / ((L : ℝ) - 1)
theorem alphaRankMatrix_def {L M N : ℕ} (R : ResponseTensor L M N) (α : ℝ) (m : ℕ) :
    alphaRankMatrix R α m = Matrix.of fun s r ↦
      if s = r then
        1 - ∑ r' ∈ Finset.univ.erase s,
          alphaRankFixation α m (tiedSplitWinProb R r' s) / ((L : ℝ) - 1)
      else alphaRankFixation α m (tiedSplitWinProb R r s) / ((L : ℝ) - 1) := by rfl
@[simp] theorem alphaRankMatrix_apply {L M N : ℕ} (R : ResponseTensor L M N) (α : ℝ) (m : ℕ)
    (s r : Fin L) :
    alphaRankMatrix R α m s r =
      if s = r then
        1 - ∑ r' ∈ Finset.univ.erase s,
          alphaRankFixation α m (tiedSplitWinProb R r' s) / ((L : ℝ) - 1)
      else alphaRankFixation α m (tiedSplitWinProb R r s) / ((L : ℝ) - 1) := by rfl

/-- Nash expected score `s_i = ∑_j P̂_{i ≻ j} x_j` against an opponent mixture `x`. -/
noncomputable def nashExpectedScore {L M N : ℕ} (R : ResponseTensor L M N) (x : Fin L → ℝ)
    (i : Fin L) : ℝ :=
  ∑ j : Fin L, tiedSplitWinProb R i j * x j
theorem nashExpectedScore_def {L M N : ℕ} (R : ResponseTensor L M N) (x : Fin L → ℝ) :
    nashExpectedScore R x = fun i ↦ ∑ j : Fin L, tiedSplitWinProb R i j * x j := by rfl
@[simp] theorem nashExpectedScore_apply {L M N : ℕ} (R : ResponseTensor L M N) (x : Fin L → ℝ)
    (i : Fin L) :
    nashExpectedScore R x i = ∑ j : Fin L, tiedSplitWinProb R i j * x j := by rfl

/-- SerialRank similarity matrix `S = (1 / 2) • (L • (1 1ᵀ) + C Cᵀ)` built from
`serialRankMatrix R`. -/
noncomputable def serialRankSimilarity {L M N : ℕ} (R : ResponseTensor L M N) :
    Matrix (Fin L) (Fin L) ℝ :=
  (1 / 2 : ℝ) •
    ((L : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) +
      Matrix.of (serialRankMatrix R) * (Matrix.of (serialRankMatrix R))ᵀ)
theorem serialRankSimilarity_def {L M N : ℕ} (R : ResponseTensor L M N) :
    serialRankSimilarity R =
      (1 / 2 : ℝ) •
        ((L : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) +
          Matrix.of (serialRankMatrix R) * (Matrix.of (serialRankMatrix R))ᵀ) := by rfl
@[simp] theorem serialRankSimilarity_apply {L M N : ℕ} (R : ResponseTensor L M N)
    (i j : Fin L) :
    serialRankSimilarity R i j =
      (1 / 2 : ℝ) *
        ((L : ℝ) + ∑ k : Fin L, serialRankMatrix R i k * serialRankMatrix R j k) := by
  simp [serialRankSimilarity_def, Matrix.mul_apply]

/-- SerialRank graph Laplacian `L_S = diag(S 1) - S`. -/
noncomputable def serialRankLaplacian {L M N : ℕ} (R : ResponseTensor L M N) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.diagonal (serialRankSimilarity R *ᵥ (1 : Fin L → ℝ)) - serialRankSimilarity R
theorem serialRankLaplacian_def {L M N : ℕ} (R : ResponseTensor L M N) :
    serialRankLaplacian R =
      Matrix.diagonal (serialRankSimilarity R *ᵥ (1 : Fin L → ℝ)) -
        serialRankSimilarity R := by rfl
@[simp] theorem serialRankLaplacian_apply {L M N : ℕ} (R : ResponseTensor L M N)
    (i j : Fin L) :
    serialRankLaplacian R i j =
      if i = j then (∑ k : Fin L, serialRankSimilarity R i k) - serialRankSimilarity R i i
      else -serialRankSimilarity R i j := by
  by_cases hij : i = j <;> simp [serialRankLaplacian_def, hij, Matrix.mulVec, dotProduct]

/-- HodgeRank weighted least-squares objective `∑_{i < j} w_{ij} ((s_j - s_i) - Ȳ_{ij})^2`. -/
noncomputable def hodgeObjective {L M N : ℕ} (R : ResponseTensor L M N)
    (w : Fin L → Fin L → ℝ) (s : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (i < ·),
    w i j * ((s j - s i) - hodgeFlow R i j) ^ 2
theorem hodgeObjective_def {L M N : ℕ} (R : ResponseTensor L M N) (w : Fin L → Fin L → ℝ) :
    hodgeObjective R w = fun s ↦
      ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (i < ·),
        w i j * ((s j - s i) - hodgeFlow R i j) ^ 2 := by rfl
@[simp] theorem hodgeObjective_apply {L M N : ℕ} (R : ResponseTensor L M N)
    (w : Fin L → Fin L → ℝ) (s : Fin L → ℝ) :
    hodgeObjective R w s =
      ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (i < ·),
        w i j * ((s j - s i) - hodgeFlow R i j) ^ 2 := by rfl

end Papers.arxiv_2603_10960
