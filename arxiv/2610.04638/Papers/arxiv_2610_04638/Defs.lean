module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nianli Peng, Geoffrey J. Gordon, Kianté
   Brantley, "Policy as Data: Replay-Based Policy Dual Averaging via Advantage Regression",
   arXiv:2610.04638 (v1), https://arxiv.org/abs/2610.04638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PerformanceDifference
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Replay-Based Policy Dual Averaging (RDA2C)

Canonical definitions and API lemmas for the discounted Markov decision process, entropy mirror
geometry, replay-window Bayes targets, coverage coefficients, stability/error assumptions, and
value-gap bounds of Peng, Gordon, and Brantley (`arXiv:2610.04638v1`).

## Main declarations

- `Papers.«arxiv-2610.04638».policyReturn`, `Papers.«arxiv-2610.04638».stateDist`,
  `Papers.«arxiv-2610.04638».stateActionOccupancy`, `Papers.«arxiv-2610.04638».avgStateDist`:
  discounted return $J(\pi)$, normalized discounted state visitation distribution $d^\pi$,
  state-action occupancy $\mu^\pi$, and historical average state distribution $\bar d_t$.
- `Papers.«arxiv-2610.04638».policyScoreInner`, `Papers.«arxiv-2610.04638».negEntropy`,
  `Papers.«arxiv-2610.04638».policyNegEntropy`, `Papers.«arxiv-2610.04638».avgAdvantageScore`,
  `Papers.«arxiv-2610.04638».softmaxPolicy`, `Papers.«arxiv-2610.04638».tempSchedule`,
  `Papers.«arxiv-2610.04638».learnedReadout`: mirror-geometry inner product, negative entropy
  potential, density-weighted average advantage score $Z_t$, softmax readout, and temperature
  schedule $\alpha_t = \lambda + \beta / t$.
- `Papers.«arxiv-2610.04638».windowLen`, `Papers.«arxiv-2610.04638».windowSet`,
  `Papers.«arxiv-2610.04638».replayMarginal`, `Papers.«arxiv-2610.04638».replayStateMarginal`,
  `Papers.«arxiv-2610.04638».replayBayesTarget`,
  `Papers.«arxiv-2610.04638».densityWeightedWindowDist`,
  `Papers.«arxiv-2610.04638».densityWeightedWindowScore`: FIFO window $\mathcal{W}_t$, population
  replay marginal $\mu_t$, replay Bayes target $Z_t^A$, and density-weighted surrogate score
  $\bar Z_t^W$.
- `Papers.«arxiv-2610.04638».windowL2Norm`, `Papers.«arxiv-2610.04638».coverageCoeff`,
  `Papers.«arxiv-2610.04638».stateCoverageCoeff`, `Papers.«arxiv-2610.04638».policyL1Dist`,
  `Papers.«arxiv-2610.04638».supPolicyL1Dist`,
  `Papers.«arxiv-2610.04638».regularizedValueGap`, `Papers.«arxiv-2610.04638».advDriftConst`,
  `Papers.«arxiv-2610.04638».locDriftConst`, `Papers.«arxiv-2610.04638».fittedReplayBound`,
  `Papers.«arxiv-2610.04638».PathStability`, `Papers.«arxiv-2610.04638».ReplayErrorBounds`,
  `Papers.«arxiv-2610.04638».clippedScore`, `Papers.«arxiv-2610.04638».clippedDualLoss`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2610.04638v1`):
- Section 2 (Preliminaries): `policyReturn`, `stateDist`, `stateActionOccupancy`, `avgStateDist`.
- Sections 3.1, 3.2, and 4.1; Eqs. (2), (3), and (5): `policyScoreInner`, `negEntropy`,
  `policyNegEntropy`, `avgAdvantageScore`, `softmaxPolicy`, `tempSchedule`, `learnedReadout`.
- Section 5 and Appendix F (Assumption F.2, Appendix F.4, Assumption F.8, and Appendix F.7):
  `windowLen`, `windowSet`, `replayMarginal`, `replayStateMarginal`, `replayBayesTarget`,
  `densityWeightedWindowDist`, `densityWeightedWindowScore`, `windowL2Norm`, `coverageCoeff`,
  `stateCoverageCoeff`, `policyL1Dist`, `supPolicyL1Dist`, `regularizedValueGap`, `advDriftConst`,
  `locDriftConst`, `fittedReplayBound`, `PathStability`, `ReplayErrorBounds`.
- Appendix A.4 (Optional clipped dual regression): `clippedScore`, `clippedDualLoss`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory

namespace Papers.arxiv_2610_04638

section MDPAndOccupancies

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

/-- Scalar expected discounted return $J(\pi) = \mathbb{E}_{s_0 \sim \rho_0}[V^\pi(s_0)]$
relative to an initial state distribution `ρ₀ : PMF S`. -/
def policyReturn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A) : ℝ :=
  ∑ s : S, (ρ₀ s).toReal * randPolicyValue P r hγ₀ hγ₁ π s

/-- Definitional unfolding of `policyReturn`. -/
lemma policyReturn_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A) :
    policyReturn P r hγ₀ hγ₁ ρ₀ π =
      ∑ s : S, (ρ₀ s).toReal * randPolicyValue P r hγ₀ hγ₁ π s := (rfl)

/-- Normalized discounted state visitation distribution $d^\pi(s)$ induced by initial state
distribution `ρ₀ : PMF S`. -/
def stateDist {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A)
    (s : S) : ℝ :=
  discountedStateDist P hγ₀ hγ₁ (fun s' ↦ (ρ₀ s').toReal) π s

/-- Definitional unfolding of `stateDist`. -/
lemma stateDist_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A) :
    stateDist P hγ₀ hγ₁ ρ₀ π =
      discountedStateDist P hγ₀ hγ₁ (fun s' ↦ (ρ₀ s').toReal) π := (rfl)

/-- Pointwise evaluation formula for `stateDist`. -/
@[simp, grind =]
lemma stateDist_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A)
    (s : S) :
    stateDist P hγ₀ hγ₁ ρ₀ π s =
      discountedStateDist P hγ₀ hγ₁ (fun s' ↦ (ρ₀ s').toReal) π s := (rfl)

/-- Pointwise nonnegativity of the discounted state visitation distribution `stateDist`. -/
lemma stateDist_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A)
    (s : S) : 0 ≤ stateDist P hγ₀ hγ₁ ρ₀ π s :=
  discountedStateDist_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s

/-- Total probability mass of `stateDist` equals `1`. -/
lemma sum_stateDist_eq_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A) :
    ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ π s = 1 :=
  (sum_discountedStateDist_eq P hγ₀ hγ₁ (fun s' ↦ (ρ₀ s').toReal) π).trans
    (PMF.sum_toReal_eq_one ρ₀)

/-- Discounted state-action occupancy $\mu^\pi(s, a) = d^\pi(s)\,\pi(a \mid s)$. -/
def stateActionOccupancy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A)
    (sa : S × A) : ℝ :=
  stateDist P hγ₀ hγ₁ ρ₀ π sa.1 * (π sa.1 sa.2).toReal

/-- Definitional unfolding of `stateActionOccupancy`. -/
lemma stateActionOccupancy_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (π : S → PMF A) :
    stateActionOccupancy P hγ₀ hγ₁ ρ₀ π =
      fun sa ↦ stateDist P hγ₀ hγ₁ ρ₀ π sa.1 * (π sa.1 sa.2).toReal := (rfl)

/-- Pointwise evaluation formula for `stateActionOccupancy`. -/
@[simp, grind =]
lemma stateActionOccupancy_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (π : S → PMF A) (sa : S × A) :
    stateActionOccupancy P hγ₀ hγ₁ ρ₀ π sa =
      stateDist P hγ₀ hγ₁ ρ₀ π sa.1 * (π sa.1 sa.2).toReal := (rfl)

/-- Pointwise nonnegativity of `stateActionOccupancy`. -/
lemma stateActionOccupancy_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (π : S → PMF A) (sa : S × A) : 0 ≤ stateActionOccupancy P hγ₀ hγ₁ ρ₀ π sa :=
  mul_nonneg (stateDist_nonneg P hγ₀ hγ₁ ρ₀ π sa.1) ENNReal.toReal_nonneg

/-- Summing `stateActionOccupancy` over actions recovers `stateDist`. -/
lemma sum_stateActionOccupancy_action {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (π : S → PMF A) (s : S) :
    ∑ a : A, stateActionOccupancy P hγ₀ hγ₁ ρ₀ π (s, a) = stateDist P hγ₀ hγ₁ ρ₀ π s := by
  simp only [stateActionOccupancy_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Total mass of `stateActionOccupancy` over `S × A` equals `1`. -/
lemma sum_stateActionOccupancy_eq_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (π : S → PMF A) :
    ∑ sa : S × A, stateActionOccupancy P hγ₀ hγ₁ ρ₀ π sa = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_stateActionOccupancy_action, sum_stateDist_eq_one]

/-- Historical average state visitation distribution $\bar d_t(s) = \frac{1}{t}\sum_{k=1}^t
d^{\pi_k}(s)$. -/
def avgStateDist {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (πs : ℕ → S → PMF A) (t : ℕ) (s : S) : ℝ :=
  (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s

/-- Definitional unfolding of `avgStateDist`. -/
lemma avgStateDist_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (πs : ℕ → S → PMF A) (t : ℕ) :
    avgStateDist P hγ₀ hγ₁ ρ₀ πs t =
      fun s ↦ (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s := (rfl)

/-- Pointwise evaluation formula for `avgStateDist`. -/
@[simp, grind =]
lemma avgStateDist_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (πs : ℕ → S → PMF A) (t : ℕ) (s : S) :
    avgStateDist P hγ₀ hγ₁ ρ₀ πs t s =
      (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s := (rfl)

/-- Pointwise nonnegativity of `avgStateDist`. -/
lemma avgStateDist_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (πs : ℕ → S → PMF A) (t : ℕ) (s : S) :
    0 ≤ avgStateDist P hγ₀ hγ₁ ρ₀ πs t s :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t))
    (Finset.sum_nonneg fun k _ ↦ stateDist_nonneg P hγ₀ hγ₁ ρ₀ (πs k) s)

/-- Total mass of `avgStateDist` for `1 ≤ t` equals `1`. -/
lemma sum_avgStateDist_eq_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    (πs : ℕ → S → PMF A) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s : S, avgStateDist P hγ₀ hγ₁ ρ₀ πs t s = 1 := by
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  simp only [avgStateDist_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_stateDist_eq_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
    Nat.add_sub_cancel]
  exact inv_mul_cancel₀ htpos.ne'

end MDPAndOccupancies

section MirrorDefs

variable {S A : Type*} [Fintype S] [Fintype A]

/-- State-weighted bilinear inner product $\langle f, \pi \rangle_d = \sum_{s \in S} d(s)
\sum_{a \in A} f(s, a)\,\pi(a \mid s)$. -/
def policyScoreInner (d : S → ℝ) (f : S → A → ℝ) (π : S → PMF A) : ℝ :=
  ∑ s : S, d s * ∑ a : A, f s a * (π s a).toReal

/-- Definitional unfolding of `policyScoreInner`. -/
lemma policyScoreInner_def (d : S → ℝ) (f : S → A → ℝ) (π : S → PMF A) :
    policyScoreInner d f π = ∑ s : S, d s * ∑ a : A, f s a * (π s a).toReal := (rfl)

omit [Fintype S] in
/-- Statewise negative Shannon entropy mirror potential $\varphi(p) = \sum_{a \in A}
p(a)\,\log p(a) = -H(p)$. -/
def negEntropy (p : PMF A) : ℝ :=
  -pmfShannonEntropyReal p

omit [Fintype S] in
/-- Definitional unfolding of `negEntropy`. -/
lemma negEntropy_def (p : PMF A) :
    negEntropy p = -pmfShannonEntropyReal p := (rfl)

/-- Policy-space state-weighted negative entropy $\varphi_d(\pi) = \sum_{s \in S} d(s)\,
\varphi(\pi(\cdot \mid s))$. -/
def policyNegEntropy (d : S → ℝ) (π : S → PMF A) : ℝ :=
  ∑ s : S, d s * negEntropy (π s)

/-- Definitional unfolding of `policyNegEntropy`. -/
lemma policyNegEntropy_def (d : S → ℝ) (π : S → PMF A) :
    policyNegEntropy d π = ∑ s : S, d s * negEntropy (π s) := (rfl)

/-- Density-weighted average advantage score $Z_t(s, a)$ over rounds $1, \dots, t$, using the
uniform average on zero-visitation states. -/
def avgAdvantageScore (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (t : ℕ) (s : S) (a : A) : ℝ :=
  let denom := ∑ k ∈ Finset.Icc 1 t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s
  if 0 < denom then
    (∑ k ∈ Finset.Icc 1 t,
      stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) / denom
  else
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a

/-- Definitional unfolding of `avgAdvantageScore`. -/
lemma avgAdvantageScore_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (t : ℕ) (s : S) (a : A) :
    avgAdvantageScore P r hγ₀ hγ₁ ρ₀ πs t s a =
      let denom := ∑ k ∈ Finset.Icc 1 t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s
      if 0 < denom then
        (∑ k ∈ Finset.Icc 1 t,
          stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) / denom
      else
        (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a := (rfl)

end MirrorDefs

section ReadoutDefs

variable {S A : Type*}

/-- Statewise softmax policy readout $\pi(\cdot \mid s) = \mathrm{softmax}(Z(s, \cdot) / \alpha)$
realized by the canonical Boltzmann-Gibbs distribution `ProbabilityTheory.gibbsPMF`. -/
def softmaxPolicy [Fintype A] [Nonempty A] (α : ℝ) (Z : S → A → ℝ) (s : S) : PMF A :=
  gibbsPMF α (Z s)

/-- Definitional unfolding of `softmaxPolicy`. -/
lemma softmaxPolicy_def [Fintype A] [Nonempty A] (α : ℝ) (Z : S → A → ℝ) :
    softmaxPolicy α Z = fun s ↦ gibbsPMF α (Z s) := (rfl)

/-- Pointwise evaluation formula for `softmaxPolicy`. -/
@[simp, grind =]
lemma softmaxPolicy_apply [Fintype A] [Nonempty A] (α : ℝ) (Z : S → A → ℝ) (s : S) :
    softmaxPolicy α Z s = gibbsPMF α (Z s) := (rfl)

/-- RDA2C effective entropy temperature schedule $\alpha_t = \lambda + \beta / t$. -/
def tempSchedule (lam beta : ℝ) (t : ℕ) : ℝ :=
  lam + beta / (t : ℝ)

/-- Definitional unfolding of `tempSchedule`. -/
lemma tempSchedule_def (lam beta : ℝ) (t : ℕ) :
    tempSchedule lam beta t = lam + beta / (t : ℝ) := (rfl)

/-- Positivity of `tempSchedule` for `0 < lam` and `0 ≤ beta`. -/
lemma tempSchedule_pos {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 ≤ beta) (t : ℕ) :
    0 < tempSchedule lam beta t := by
  rw [tempSchedule_def]
  exact add_pos_of_pos_of_nonneg hlam (div_nonneg hbeta (Nat.cast_nonneg t))

/-- Fitted actor policy $\pi_{\theta_t}(\cdot \mid s) = \mathrm{softmax}(Z_{\theta_{t-1}}(s, \cdot)
/ \alpha_{t-1})$ produced from the score `Z (t - 1)`. -/
def learnedReadout [Fintype A] [Nonempty A] (lam beta : ℝ) (Z : ℕ → S → A → ℝ) (t : ℕ)
    (s : S) : PMF A :=
  softmaxPolicy (tempSchedule lam beta (t - 1)) (Z (t - 1)) s

/-- Definitional unfolding of `learnedReadout`. -/
lemma learnedReadout_def [Fintype A] [Nonempty A] (lam beta : ℝ) (Z : ℕ → S → A → ℝ) (t : ℕ) :
    learnedReadout lam beta Z t = softmaxPolicy (tempSchedule lam beta (t - 1)) (Z (t - 1)) :=
  (rfl)

/-- Pointwise evaluation formula for `learnedReadout`. -/
@[simp, grind =]
lemma learnedReadout_apply [Fintype A] [Nonempty A] (lam beta : ℝ) (Z : ℕ → S → A → ℝ) (t : ℕ)
    (s : S) :
    learnedReadout lam beta Z t s =
      softmaxPolicy (tempSchedule lam beta (t - 1)) (Z (t - 1)) s := (rfl)

end ReadoutDefs

section WindowIndices

/-- Replay window length $W_t = \max\{1, \lfloor t^\zeta \rfloor\}$. -/
def windowLen (ζ : ℝ) (t : ℕ) : ℕ :=
  max 1 (Nat.floor ((t : ℝ) ^ ζ))

/-- Definitional unfolding of `windowLen`. -/
lemma windowLen_def (ζ : ℝ) (t : ℕ) :
    windowLen ζ t = max 1 (Nat.floor ((t : ℝ) ^ ζ)) := (rfl)

/-- Every `windowLen` is at least `1`. -/
lemma one_le_windowLen (ζ : ℝ) (t : ℕ) : 1 ≤ windowLen ζ t :=
  le_max_left 1 _

/-- For `0 < ζ` and `2 ≤ t`, `(windowLen ζ t : ℝ) ≤ (t : ℝ) ^ ζ`. -/
lemma windowLen_cast_le_rpow {ζ : ℝ} (hζ₀ : 0 < ζ) {t : ℕ} (ht : 2 ≤ t) :
    (windowLen ζ t : ℝ) ≤ (t : ℝ) ^ ζ := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast le_trans (by decide : 1 ≤ 2) ht
  have hrpow1 : (1 : ℝ) ≤ (t : ℝ) ^ ζ := Real.one_le_rpow ht1 hζ₀.le
  rw [windowLen_def, Nat.cast_max, Nat.cast_one]
  exact max_le hrpow1 (Nat.floor_le (by positivity))

/-- For `0 < ζ < 1` and `2 ≤ t`, `windowLen ζ t ≤ t - 1`. -/
lemma windowLen_le_pred {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) {t : ℕ} (ht : 2 ≤ t) :
    windowLen ζ t ≤ t - 1 := by
  have ht1 : (1 : ℝ) < t := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) ht
  have hlt : (t : ℝ) ^ ζ < t := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt ht1 hζ₁
  have hcast : (windowLen ζ t : ℝ) < t :=
    (windowLen_cast_le_rpow hζ₀ ht).trans_lt hlt
  have hnat : windowLen ζ t < t := by exact_mod_cast hcast
  omega

/-- Replay index window $\mathcal{W}_t = \{t - W_t, \dots, t - 1\}$. -/
def windowSet (ζ : ℝ) (t : ℕ) : Finset ℕ :=
  Finset.Ico (t - windowLen ζ t) t

/-- Definitional unfolding of `windowSet`. -/
lemma windowSet_def (ζ : ℝ) (t : ℕ) :
    windowSet ζ t = Finset.Ico (t - windowLen ζ t) t := (rfl)

/-- Membership characterization for `windowSet`. -/
@[simp]
lemma mem_windowSet {ζ : ℝ} {t k : ℕ} :
    k ∈ windowSet ζ t ↔ t - windowLen ζ t ≤ k ∧ k < t :=
  Finset.mem_Ico

/-- Cardinality of `windowSet` equals `windowLen ζ t` whenever `0 < ζ < 1` and `2 ≤ t`. -/
lemma card_windowSet {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) {t : ℕ} (ht : 2 ≤ t) :
    (windowSet ζ t).card = windowLen ζ t := by
  have hle : windowLen ζ t ≤ t := (windowLen_le_pred hζ₀ hζ₁ ht).trans (Nat.sub_le t 1)
  rw [windowSet_def, Nat.card_Ico]
  omega

/-- For `0 < ζ < 1` and `2 ≤ t`, `windowSet ζ t` is nonempty. -/
lemma windowSet_nonempty {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) {t : ℕ} (ht : 2 ≤ t) :
    (windowSet ζ t).Nonempty := by
  rw [← Finset.card_pos, card_windowSet hζ₀ hζ₁ ht]
  exact one_le_windowLen ζ t

/-- Every index in `windowSet ζ t` satisfies `1 ≤ k` when `0 < ζ < 1` and `2 ≤ t`. -/
lemma one_le_of_mem_windowSet {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) {t k : ℕ} (ht : 2 ≤ t)
    (hk : k ∈ windowSet ζ t) : 1 ≤ k := by
  rw [mem_windowSet] at hk
  have hle := windowLen_le_pred hζ₀ hζ₁ ht
  omega

end WindowIndices

section ReplayDistributions

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Window replay marginal state-action distribution $\mu_t(s, a) = W_t^{-1}
\sum_{k \in \mathcal{W}_t} \mu_k(s, a)$. -/
def replayMarginal (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (sa : S × A) : ℝ :=
  (windowLen ζ t : ℝ)⁻¹ *
    ∑ k ∈ windowSet ζ t, stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs k) sa

/-- Definitional unfolding of `replayMarginal`. -/
lemma replayMarginal_def (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) :
    replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t = fun sa ↦
      (windowLen ζ t : ℝ)⁻¹ *
        ∑ k ∈ windowSet ζ t, stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs k) sa := (rfl)

/-- Pointwise evaluation formula for `replayMarginal`. -/
@[simp, grind =]
lemma replayMarginal_apply (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (sa : S × A) :
    replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t sa =
      (windowLen ζ t : ℝ)⁻¹ *
        ∑ k ∈ windowSet ζ t, stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs k) sa := (rfl)

/-- Pointwise nonnegativity of `replayMarginal`. -/
lemma replayMarginal_nonneg (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (sa : S × A) :
    0 ≤ replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t sa :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ stateActionOccupancy_nonneg P hγ₀ hγ₁ ρ₀ (πs k) sa)

/-- Total mass of `replayMarginal` over `S × A` equals `1`. -/
lemma sum_replayMarginal_eq_one (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1)
    {t : ℕ} (ht : 2 ≤ t) :
    ∑ sa : S × A, replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t sa = 1 := by
  have hw_pos : (0 : ℝ) < windowLen ζ t := Nat.cast_pos.mpr (one_le_windowLen ζ t)
  simp only [replayMarginal_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_stateActionOccupancy_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_windowSet hζ₀ hζ₁ ht]
  exact inv_mul_cancel₀ hw_pos.ne'

/-- Replay state marginal $\mu_t^S(s) = \sum_{a \in A} \mu_t(s, a)$. -/
def replayStateMarginal (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (s : S) : ℝ :=
  ∑ a : A, replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t (s, a)

/-- Definitional unfolding of `replayStateMarginal`. -/
lemma replayStateMarginal_def (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) :
    replayStateMarginal P hγ₀ hγ₁ ρ₀ πs ζ t =
      fun s ↦ ∑ a : A, replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t (s, a) := (rfl)

/-- Pointwise evaluation formula for `replayStateMarginal`. -/
@[simp, grind =]
lemma replayStateMarginal_apply (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (s : S) :
    replayStateMarginal P hγ₀ hγ₁ ρ₀ πs ζ t s =
      ∑ a : A, replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t (s, a) := (rfl)

/-- Pointwise nonnegativity of `replayStateMarginal`. -/
lemma replayStateMarginal_nonneg (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (s : S) :
    0 ≤ replayStateMarginal P hγ₀ hγ₁ ρ₀ πs ζ t s :=
  Finset.sum_nonneg fun a _ ↦ replayMarginal_nonneg P hγ₀ hγ₁ ρ₀ πs ζ t (s, a)

/-- Replay Bayes target $Z_t^A(s, a)$ with true advantages over window $\mathcal{W}_t$. -/
def replayBayesTarget (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (sa : S × A) : ℝ :=
  let denom := ∑ k ∈ windowSet ζ t, stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs k) sa
  if 0 < denom then
    (∑ k ∈ windowSet ζ t,
      stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs k) sa *
        randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2) / denom
  else
    (windowLen ζ t : ℝ)⁻¹ *
      ∑ k ∈ windowSet ζ t, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2

/-- Definitional unfolding of `replayBayesTarget`. -/
lemma replayBayesTarget_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) :
    replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t = fun sa ↦
      let denom := ∑ k ∈ windowSet ζ t, stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs k) sa
      if 0 < denom then
        (∑ k ∈ windowSet ζ t,
          stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs k) sa *
            randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2) / denom
      else
        (windowLen ζ t : ℝ)⁻¹ *
          ∑ k ∈ windowSet ζ t, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2 := (rfl)

/-- Windowed average state occupancy $\bar d_t^W(s) = W_t^{-1}\sum_{k \in \mathcal{W}_t}
d^{\pi_k}(s)$. -/
def densityWeightedWindowDist (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (s : S) : ℝ :=
  (windowLen ζ t : ℝ)⁻¹ * ∑ k ∈ windowSet ζ t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s

/-- Definitional unfolding of `densityWeightedWindowDist`. -/
lemma densityWeightedWindowDist_def (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) :
    densityWeightedWindowDist P hγ₀ hγ₁ ρ₀ πs ζ t = fun s ↦
      (windowLen ζ t : ℝ)⁻¹ * ∑ k ∈ windowSet ζ t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s := (rfl)

/-- Pointwise evaluation formula for `densityWeightedWindowDist`. -/
@[simp, grind =]
lemma densityWeightedWindowDist_apply (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (s : S) :
    densityWeightedWindowDist P hγ₀ hγ₁ ρ₀ πs ζ t s =
      (windowLen ζ t : ℝ)⁻¹ * ∑ k ∈ windowSet ζ t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s := (rfl)

/-- Pointwise nonnegativity of `densityWeightedWindowDist`. -/
lemma densityWeightedWindowDist_nonneg (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (s : S) :
    0 ≤ densityWeightedWindowDist P hγ₀ hγ₁ ρ₀ πs ζ t s :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ stateDist_nonneg P hγ₀ hγ₁ ρ₀ (πs k) s)

/-- Density-weighted windowed surrogate score $\bar Z_t^W(s, a)$. -/
def densityWeightedWindowScore (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) (sa : S × A) : ℝ :=
  let denom := ∑ k ∈ windowSet ζ t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) sa.1
  if 0 < denom then
    (∑ k ∈ windowSet ζ t,
      stateDist P hγ₀ hγ₁ ρ₀ (πs k) sa.1 *
        randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2) / denom
  else
    (windowLen ζ t : ℝ)⁻¹ *
      ∑ k ∈ windowSet ζ t, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2

/-- Definitional unfolding of `densityWeightedWindowScore`. -/
lemma densityWeightedWindowScore_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ : ℝ) (t : ℕ) :
    densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t = fun sa ↦
      let denom := ∑ k ∈ windowSet ζ t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) sa.1
      if 0 < denom then
        (∑ k ∈ windowSet ζ t,
          stateDist P hγ₀ hγ₁ ρ₀ (πs k) sa.1 *
            randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2) / denom
      else
        (windowLen ζ t : ℝ)⁻¹ *
          ∑ k ∈ windowSet ζ t, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2 := (rfl)

end ReplayDistributions

section NormsCoverageAndAssumptions

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Weighted $L_2(\mu)$ norm $\|f\|_{2, \mu} = \bigl(\sum_{s, a} \mu(s, a)\,f(s, a)^2\bigr)^{1/2}$
for a nonnegative weight vector `μ : S × A → ℝ`. -/
def windowL2Norm (μ f : S × A → ℝ) : ℝ :=
  Real.sqrt (∑ sa : S × A, μ sa * f sa ^ 2)

/-- Definitional unfolding of `windowL2Norm`. -/
lemma windowL2Norm_def (μ f : S × A → ℝ) :
    windowL2Norm μ f = Real.sqrt (∑ sa : S × A, μ sa * f sa ^ 2) := (rfl)

/-- Nonnegativity of `windowL2Norm`. -/
lemma windowL2Norm_nonneg (μ f : S × A → ℝ) : 0 ≤ windowL2Norm μ f :=
  Real.sqrt_nonneg _

/-- Quadratic replay-to-comparator coverage coefficient
$C_t^{\mathrm{cov}}(\pi^\star) = \sup_{s, a} d^{\pi^\star}(s) / \mu_t(s, a)$ in `ℝ≥0∞`,
taking the value `⊤` whenever $d^{\pi^\star}(s) > 0$ and $\mu_t(s, a) = 0$. -/
def coverageCoeff (dStar : S → ℝ) (μt : S × A → ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun sa : S × A ↦ ENNReal.ofReal (dStar sa.1) / ENNReal.ofReal (μt sa)

/-- Definitional unfolding of `coverageCoeff`. -/
lemma coverageCoeff_def (dStar : S → ℝ) (μt : S × A → ℝ) :
    coverageCoeff dStar μt =
      Finset.univ.sup fun sa : S × A ↦ ENNReal.ofReal (dStar sa.1) / ENNReal.ofReal (μt sa) :=
  (rfl)

omit [Fintype A] in
/-- State-level replay-to-comparator coverage coefficient
$\sup_s d^{\pi^\star}(s) / \mu_t^S(s)$ in `ℝ≥0∞`. -/
def stateCoverageCoeff (dStar μS : S → ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun s : S ↦ ENNReal.ofReal (dStar s) / ENNReal.ofReal (μS s)

omit [Fintype A] in
/-- Definitional unfolding of `stateCoverageCoeff`. -/
lemma stateCoverageCoeff_def (dStar μS : S → ℝ) :
    stateCoverageCoeff dStar μS =
      Finset.univ.sup fun s : S ↦ ENNReal.ofReal (dStar s) / ENNReal.ofReal (μS s) := (rfl)

omit [Fintype S] in
/-- Statewise $\ell_1$ policy distance $\|\pi(\cdot \mid s) - \pi'(\cdot \mid s)\|_1$. -/
def policyL1Dist (π π' : S → PMF A) (s : S) : ℝ :=
  ∑ a : A, |(π s a).toReal - (π' s a).toReal|

omit [Fintype S] in
/-- Definitional unfolding of `policyL1Dist`. -/
lemma policyL1Dist_def (π π' : S → PMF A) (s : S) :
    policyL1Dist π π' s = ∑ a : A, |(π s a).toReal - (π' s a).toReal| := (rfl)

omit [Fintype S] in
/-- Nonnegativity of `policyL1Dist`. -/
lemma policyL1Dist_nonneg (π π' : S → PMF A) (s : S) : 0 ≤ policyL1Dist π π' s :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Uniform supremum over states of the action $\ell_1$ policy distance:
$\sup_s \|\pi(\cdot \mid s) - \pi'(\cdot \mid s)\|_1$. -/
def supPolicyL1Dist (π π' : S → PMF A) : ℝ :=
  ‖fun s ↦ policyL1Dist π π' s‖

/-- Definitional unfolding of `supPolicyL1Dist`. -/
lemma supPolicyL1Dist_def (π π' : S → PMF A) :
    supPolicyL1Dist π π' = ‖fun s ↦ policyL1Dist π π' s‖ := (rfl)

/-- Nonnegativity of `supPolicyL1Dist`. -/
lemma supPolicyL1Dist_nonneg (π π' : S → PMF A) : 0 ≤ supPolicyL1Dist π π' :=
  norm_nonneg _

/-- Pointwise state bound by `supPolicyL1Dist`. -/
lemma policyL1Dist_le_supPolicyL1Dist (π π' : S → PMF A) (s : S) :
    policyL1Dist π π' s ≤ supPolicyL1Dist π π' := by
  have h := norm_le_pi_norm (fun s' ↦ policyL1Dist π π' s') s
  rwa [Real.norm_of_nonneg (policyL1Dist_nonneg π π' s)] at h

/-- Regularized average value gap $\mathcal{G}_T^{\mathrm{reg}}(\pi^\star)$ against a stationary
comparator policy $\pi^\star$. -/
def regularizedValueGap (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ₀ : PMF S) (lam : ℝ) (πs : ℕ → S → PMF A) (πStar : S → PMF A) (T : ℕ) : ℝ :=
  ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
    ((policyReturn P r hγ₀ hγ₁ ρ₀ πStar - policyReturn P r hγ₀ hγ₁ ρ₀ (πs t)) +
      lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
        (negEntropy (πs t s) - negEntropy (πStar s)))

/-- Definitional unfolding of `regularizedValueGap`. -/
lemma regularizedValueGap_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (lam : ℝ) (πs : ℕ → S → PMF A) (πStar : S → PMF A) (T : ℕ) :
    regularizedValueGap P r hγ₀ hγ₁ ρ₀ lam πs πStar T =
      ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
        ((policyReturn P r hγ₀ hγ₁ ρ₀ πStar - policyReturn P r hγ₀ hγ₁ ρ₀ (πs t)) +
          lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
            (negEntropy (πs t s) - negEntropy (πStar s))) := (rfl)

/-- Local advantage drift constant $L_A = \frac{(1 + \gamma) R_{\max} C_\pi}{(1 - \gamma)^2}$. -/
def advDriftConst (γ Rmax Cpi : ℝ) : ℝ :=
  (1 + γ) * Rmax * Cpi / (1 - γ) ^ 2

/-- Definitional unfolding of `advDriftConst`. -/
lemma advDriftConst_def (γ Rmax Cpi : ℝ) :
    advDriftConst γ Rmax Cpi = (1 + γ) * Rmax * Cpi / (1 - γ) ^ 2 := (rfl)

/-- Windowed local drift constant $C_{\mathrm{loc}} = \frac{L_A}{1 - 2^{\zeta - 1}}$. -/
def locDriftConst (γ Rmax Cpi ζ : ℝ) : ℝ :=
  advDriftConst γ Rmax Cpi / (1 - (2 : ℝ) ^ (ζ - 1))

/-- Definitional unfolding of `locDriftConst`. -/
lemma locDriftConst_def (γ Rmax Cpi ζ : ℝ) :
    locDriftConst γ Rmax Cpi ζ = advDriftConst γ Rmax Cpi / (1 - (2 : ℝ) ^ (ζ - 1)) := (rfl)

/-- Right-hand side bound $\mathcal{B}_T(\pi^\star)$ in Theorem 5.1. -/
def fittedReplayBound (γ Rmax Cpi ζ beta cardA Ccov epsFitBar eps0 Cvar : ℝ) (T : ℕ) : ℝ :=
  (1 - γ)⁻¹ *
    (beta * Real.log cardA * (1 + Real.log T) / ((T : ℝ) - 1) +
      2 * locDriftConst γ Rmax Cpi ζ / ζ * ((T : ℝ) ^ ζ / ((T : ℝ) - 1)) +
      2 * Real.sqrt Ccov *
        (epsFitBar + eps0 + Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1))))

/-- Definitional unfolding of `fittedReplayBound`. -/
lemma fittedReplayBound_def (γ Rmax Cpi ζ beta cardA Ccov epsFitBar eps0 Cvar : ℝ) (T : ℕ) :
    fittedReplayBound γ Rmax Cpi ζ beta cardA Ccov epsFitBar eps0 Cvar T =
      (1 - γ)⁻¹ *
        (beta * Real.log cardA * (1 + Real.log T) / ((T : ℝ) - 1) +
          2 * locDriftConst γ Rmax Cpi ζ / ζ * ((T : ℝ) ^ ζ / ((T : ℝ) - 1)) +
          2 * Real.sqrt Ccov *
            (epsFitBar + eps0 + Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1)))) :=
  (rfl)

/-- Assumption F.2: consecutive learned policies move by at
most $C_\pi / k$ in $\sup_s \|\cdot\|_1$ for every $k \ge 1$, with $C_\pi > 0$. -/
def PathStability (πs : ℕ → S → PMF A) (Cpi : ℝ) : Prop :=
  0 < Cpi ∧ ∀ k : ℕ, 1 ≤ k → supPolicyL1Dist (πs (k + 1)) (πs k) ≤ Cpi / (k : ℝ)

/-- Definitional characterization of `PathStability`. -/
@[simp, grind =]
lemma pathStability_iff (πs : ℕ → S → PMF A) (Cpi : ℝ) :
    PathStability πs Cpi ↔
      0 < Cpi ∧ ∀ k : ℕ, 1 ≤ k → supPolicyL1Dist (πs (k + 1)) (πs k) ≤ Cpi / (k : ℝ) :=
  Iff.rfl

/-- Nonnegativity of the local drift constant `locDriftConst γ Rmax Cpi ζ` under `0 ≤ γ`,
`ζ < 1`, bounded rewards `|r s a| ≤ Rmax`, and `PathStability πs Cpi`. -/
lemma locDriftConst_nonneg_of_stability (r : S → A → ℝ) {γ Rmax Cpi ζ : ℝ} (hγ₀ : 0 ≤ γ)
    (hζ₁ : ζ < 1) (ρ₀ : PMF S) {πs : ℕ → S → PMF A} (hRmax : ∀ s a, |r s a| ≤ Rmax)
    (hstab : PathStability πs Cpi) :
    0 ≤ locDriftConst γ Rmax Cpi ζ := by
  obtain ⟨s₀, _⟩ := ρ₀.support_nonempty
  obtain ⟨a₀, _⟩ := (πs 1 s₀).support_nonempty
  have hRmax₀ : 0 ≤ Rmax := (abs_nonneg (r s₀ a₀)).trans (hRmax s₀ a₀)
  have hCpi : 0 < Cpi := ((pathStability_iff πs Cpi).mp hstab).1
  have hpow_lt : (2 : ℝ) ^ (ζ - 1) < 1 := by
    simpa [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : ζ - 1 < 0)
  rw [locDriftConst_def, advDriftConst_def]
  exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hRmax₀) hCpi.le)
    (sq_nonneg _)) (sub_pos.mpr hpow_lt).le

/-- Assumption F.8: primitive windowed replay fitting, finite-buffer
concentration, and critic label bias bounds relative to the replay weights `μ`. -/
def ReplayErrorBounds (ζ epsFitBar eps0 Cvar : ℝ)
    (Ztheta Ztilde Zcrit Ztrue : ℕ → S × A → ℝ) (μ : ℕ → S × A → ℝ) : Prop :=
  (∀ T : ℕ, 2 ≤ T →
    ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztheta (t - 1) - Ztilde t) ≤
      epsFitBar) ∧
  (∀ t : ℕ, 2 ≤ t →
    windowL2Norm (μ t) (Ztilde t - Zcrit t) ≤ Cvar * (t : ℝ) ^ (-(ζ / 2))) ∧
  (∀ T : ℕ, 2 ≤ T →
    ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Zcrit t - Ztrue t) ≤ eps0)

/-- Definitional characterization of `ReplayErrorBounds`. -/
@[simp, grind =]
lemma replayErrorBounds_iff (ζ epsFitBar eps0 Cvar : ℝ)
    (Ztheta Ztilde Zcrit Ztrue : ℕ → S × A → ℝ) (μ : ℕ → S × A → ℝ) :
    ReplayErrorBounds ζ epsFitBar eps0 Cvar Ztheta Ztilde Zcrit Ztrue μ ↔
      (∀ T : ℕ, 2 ≤ T →
        ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztheta (t - 1) - Ztilde t) ≤
          epsFitBar) ∧
      (∀ t : ℕ, 2 ≤ t →
        windowL2Norm (μ t) (Ztilde t - Zcrit t) ≤ Cvar * (t : ℝ) ^ (-(ζ / 2))) ∧
      (∀ T : ℕ, 2 ≤ T →
        ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Zcrit t - Ztrue t) ≤ eps0) :=
  Iff.rfl

end NormsCoverageAndAssumptions

section ClippedRegressionDefs

variable {S A : Type*}

/-- Clipped dual score prediction
$Z_\theta^{\mathrm{clip}}(s, a) = Z_{\mathrm{old}}(s, a) +
\mathrm{clip}(Z_\theta(s, a) - Z_{\mathrm{old}}(s, a), -\epsilon_{\mathrm{clip}},
\epsilon_{\mathrm{clip}})$. -/
def clippedScore (Z Zold : S × A → ℝ) (epsClip : ℝ) (sa : S × A) : ℝ :=
  Zold sa + max (-epsClip) (min epsClip (Z sa - Zold sa))

/-- Definitional unfolding of `clippedScore`. -/
lemma clippedScore_def (Z Zold : S × A → ℝ) (epsClip : ℝ) :
    clippedScore Z Zold epsClip =
      fun sa ↦ Zold sa + max (-epsClip) (min epsClip (Z sa - Zold sa)) := (rfl)

/-- Pointwise evaluation formula for `clippedScore`. -/
@[simp, grind =]
lemma clippedScore_apply (Z Zold : S × A → ℝ) (epsClip : ℝ) (sa : S × A) :
    clippedScore Z Zold epsClip sa =
      Zold sa + max (-epsClip) (min epsClip (Z sa - Zold sa)) := (rfl)

/-- Optional clipped dual regression loss over a finite sample distribution `w` on `S × A × ℝ`:
$\mathcal{L}_{\mathrm{clip}} = \frac{1}{2}\mathbb{E}[\max\{(Z_\theta - \hat A)^2,
(Z_\theta^{\mathrm{clip}} - \hat A)^2\}]$. -/
def clippedDualLoss {ι : Type*} [Fintype ι] (w : PMF ι) (sa : ι → S × A) (Ahat : ι → ℝ)
    (Z Zold : S × A → ℝ) (epsClip : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, (w i).toReal *
    max ((Z (sa i) - Ahat i) ^ 2) ((clippedScore Z Zold epsClip (sa i) - Ahat i) ^ 2)

/-- Definitional unfolding of `clippedDualLoss`. -/
lemma clippedDualLoss_def {ι : Type*} [Fintype ι] (w : PMF ι) (sa : ι → S × A) (Ahat : ι → ℝ)
    (Z Zold : S × A → ℝ) (epsClip : ℝ) :
    clippedDualLoss w sa Ahat Z Zold epsClip =
      (1 / 2 : ℝ) * ∑ i : ι, (w i).toReal *
        max ((Z (sa i) - Ahat i) ^ 2) ((clippedScore Z Zold epsClip (sa i) - Ahat i) ^ 2) := (rfl)

end ClippedRegressionDefs

end Papers.arxiv_2610_04638

end
end
