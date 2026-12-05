module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torgeir Aambø, "Collective deterrence as a
   classification problem: Voting rules, deterrence credibility, and escalation risk",
   arXiv:2604.08482, https://arxiv.org/abs/2604.08482. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_08482/README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2604_08482.Model
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# ROC Analysis, Coalition AUC, Youden's J Statistic, and Condorcet's Jury Theorem

This module formalizes the binary-classification and ROC-analytic framework of collective
deterrence under standard Lean axioms:

1. **Score pushforward laws and ROC space**: pushforward probability measures
   `scoreLawGivenAttack` and `scoreLawGivenPeace` of the weighted vote sum `weightedScore w`,
   their exact finite Dirac expansions in terms of `TauCeti.Probability.poissonBinomialWeight`,
   identification of `retaliationProb` and `escalationRisk` with upper-tail measures, and the
   ROC curve trajectory `rocPoint` and squared Euclidean distance `rocDistSqToPerfect` to
   `perfectClassifier = (0, 1)`.
2. **Coalition AUC and trapezoidal ROC equivalence**: `coalitionAuc` defined via
   `ProbabilityTheory.distributionalAuc`, symmetry, strict-monotone score invariance, exact
   subset-weight formula, exact equivalence `retaliationTrapzArea_eq_coalitionAuc` with
   trapezoidal integration over separating grids covering all subset scores in `[t 0, t m)`,
   the exact terminal-triangle defect `retaliationTrapzArea_eq_coalitionAuc_sub_rightEndpoint` on
   closed intervals `[t 0, t m]`, the closed-form dictator AUC `coalitionAuc_single`, and the
   pointwise lower bound `retaliationProb * (1 - escalationRisk) ≤ coalitionAuc`.
3. **Youden's `J` statistic**: `youdenJ`, piecewise constancy between subset scores, existence of a
   global maximizer `exists_isMax_youdenJ` and explicit formula `youdenJMax`, and the closed-form
   dictator optimum `youdenJ_single`.
4. **Condorcet's Jury Theorem**: non-asymptotic Hoeffding bounds on majority-rule retaliation
   credibility and escalation risk, together with asymptotic convergence of retaliation credibility,
   escalation risk, Youden's `J`, and coalition AUC to those of the perfect classifier as coalition
   size grows.

## Main declarations

- Score laws and ROC space: `scoreLawGivenAttack`, `scoreLawGivenPeace`,
  `scoreLawGivenAttack_eq_sum_dirac`, `scoreLawGivenPeace_eq_sum_dirac`,
  `retaliationProb_eq_scoreLaw_Ici`, `escalationRisk_eq_scoreLaw_Ici`, `rocPoint`,
  `perfectClassifier`, `rocPoint_mem_unitSquare`, `rocPoint_of_nonpos`, `rocPoint_of_sum_lt`,
  `rocDistSqToPerfect`, `rocDistSqToPerfect_nonneg`, `rocDistSqToPerfect_eq_zero_iff`.
- Coalition AUC and trapezoidal ROC: `coalitionAuc`, `coalitionAuc_mem_Icc`,
  `coalitionAuc_add_swap`, `coalitionAuc_self`, `coalitionAuc_eq_measureReal_lt_add_half_eq`,
  `coalitionAuc_map_strictMono`, `coalitionAuc_eq_sum_poissonBinomialWeight`,
  `retaliationTrapzArea`, `retaliationTrapzArea_eq_coalitionAuc`,
  `exists_retaliationTrapzArea_eq_coalitionAuc`,
  `retaliationTrapzArea_eq_coalitionAuc_sub_rightEndpoint`, `coalitionAuc_single`,
  `one_half_lt_coalitionAuc_single_iff`,
  `retaliationProb_mul_one_sub_escalationRisk_le_coalitionAuc`.
- Youden's `J` statistic: `youdenJ`, `youdenJ_eq_const_between_scores`, `youdenJMax`,
  `youdenJ_le_youdenJMax`, `exists_youdenJ_eq_youdenJMax`, `exists_isMax_youdenJ`,
  `youdenJ_single`.
- Condorcet's Jury Theorem: `one_sub_exp_le_retaliationProb_majority`,
  `escalationRisk_majority_le_exp`, `tendsto_retaliationProb_majority_one`,
  `tendsto_escalationRisk_majority_zero`, `tendsto_youdenJ_majority_one`,
  `tendsto_coalitionAuc_majority_one`.

## Source correspondence

- `3-ROC.tex` (Section 4 opening and Section 4.1 "ROC curves"): `rocPoint`, `perfectClassifier`,
  `rocPoint_mem_unitSquare`, `rocDistSqToPerfect`, `coalitionAuc`, `youdenJ`, and the Condorcet
  Jury Theorem asymptotics.
- `3-ROC.tex` (Section 4.2 "The needed computations"): `scoreLawGivenAttack`, `scoreLawGivenPeace`,
  `scoreLawGivenAttack_eq_sum_dirac`, `scoreLawGivenPeace_eq_sum_dirac`,
  `coalitionAuc_eq_sum_poissonBinomialWeight`, `retaliationTrapzArea`,
  `retaliationTrapzArea_eq_coalitionAuc`, `retaliationTrapzArea_eq_coalitionAuc_sub_rightEndpoint`.
- `3-ROC.tex` (Section 4.5 "Threshold performance"): `youdenJ`, `youdenJMax`,
  `exists_isMax_youdenJ`, `youdenJ_single`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2604_08482/FourMemberComputations.lean`
for the numerical consequences of the right-endpoint truncation captured abstractly by
`retaliationTrapzArea_eq_coalitionAuc_sub_rightEndpoint`.
-/

namespace Papers.arxiv_2604_08482

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval ProbabilityTheory Topology BigOperators

/-! ### Score pushforward laws and ROC space -/

section ScoreLawsAndRocSpace

variable {ι : Type*} [Fintype ι]

private lemma measurable_weightedScore (w : ι → ℝ) : Measurable (weightedScore w) := by
  change Measurable fun v : ι → ℕ ↦ ∑ i, w i * (v i : ℝ)
  refine Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul ?_
  exact Measurable.of_discrete.comp (measurable_pi_apply i)

private def scoreIndicatorVote (s : Finset ι) [DecidablePred (· ∈ s)] (i : ι) : ℕ :=
  if i ∈ s then 1 else 0

omit [Fintype ι] in
private lemma scoreIndicatorVote_binary (s : Finset ι) [DecidablePred (· ∈ s)] (i : ι) :
    scoreIndicatorVote s i = 0 ∨ scoreIndicatorVote s i = 1 := by
  rw [scoreIndicatorVote]
  split_ifs <;> simp

private lemma filter_scoreIndicatorVote_eq_one (s : Finset ι) [DecidablePred (· ∈ s)] :
    Finset.univ.filter (fun i ↦ scoreIndicatorVote s i = 1) = s := by
  ext i
  simp [scoreIndicatorVote]

private lemma weightedScore_scoreIndicatorVote (w : ι → ℝ) (s : Finset ι)
    [DecidablePred (· ∈ s)] :
    weightedScore w (scoreIndicatorVote s) = ∑ i ∈ s, w i := by
  rw [weightedScore_eq_sum_filter w (scoreIndicatorVote_binary s), filter_scoreIndicatorVote_eq_one]

/-- Pushforward probability distribution of the weighted coalition vote sum `weightedScore w`
conditional on an aggressive adversary (`T = 1`). -/
def scoreLawGivenAttack (w : ι → ℝ) (p : ι → unitInterval) : Measure ℝ :=
  (lawGivenAttack p).map (weightedScore w)

/-- Unfolding formula for `scoreLawGivenAttack`. -/
theorem scoreLawGivenAttack_def (w : ι → ℝ) (p : ι → unitInterval) :
    scoreLawGivenAttack w p = (lawGivenAttack p).map (weightedScore w) :=
  rfl

/-- Pushforward probability distribution of the weighted coalition vote sum `weightedScore w`
conditional on a benign adversary (`T = 0`). -/
def scoreLawGivenPeace (w : ι → ℝ) (q : ι → unitInterval) : Measure ℝ :=
  (lawGivenPeace q).map (weightedScore w)

/-- Unfolding formula for `scoreLawGivenPeace`. -/
theorem scoreLawGivenPeace_def (w : ι → ℝ) (q : ι → unitInterval) :
    scoreLawGivenPeace w q = (lawGivenPeace q).map (weightedScore w) :=
  rfl

/-- `scoreLawGivenAttack w p` is a probability measure. -/
instance instIsProbabilityMeasureScoreLawGivenAttack (w : ι → ℝ) (p : ι → unitInterval) :
    IsProbabilityMeasure (scoreLawGivenAttack w p) := by
  rw [scoreLawGivenAttack_def]
  infer_instance

/-- `scoreLawGivenPeace w q` is a probability measure. -/
instance instIsProbabilityMeasureScoreLawGivenPeace (w : ι → ℝ) (q : ι → unitInterval) :
    IsProbabilityMeasure (scoreLawGivenPeace w q) := by
  rw [scoreLawGivenPeace_def]
  infer_instance

/-- Exact finite Dirac mixture expansion of `scoreLawGivenAttack w p` in terms of
`TauCeti.Probability.poissonBinomialWeight`. -/
theorem scoreLawGivenAttack_eq_sum_dirac (w : ι → ℝ) (p : ι → unitInterval) :
    scoreLawGivenAttack w p =
      ∑ s : Finset ι,
        (TauCeti.Probability.poissonBinomialWeight p s : ℝ≥0∞) •
          Measure.dirac (∑ i ∈ s, w i) := by
  classical
  ext A hA
  let binSet : Set (ι → ℕ) := {v | ∀ i, v i = 0 ∨ v i = 1}
  let event : Set (ι → ℕ) := weightedScore w ⁻¹' A
  have hbin : lawGivenAttack p binSet = 1 := lawGivenAttack_binary_support p
  have hbin_meas : MeasurableSet binSet := by
    have hpi : binSet = Set.pi Set.univ (fun _ : ι ↦ ({0, 1} : Set ℕ)) := by
      ext v
      simp [binSet]
    rw [hpi]
    exact MeasurableSet.univ_pi fun _ ↦ .of_discrete
  have hcompl0 : lawGivenAttack p binSetᶜ = 0 := by
    rw [measure_compl hbin_meas (measure_ne_top _ _), measure_univ, hbin, tsub_self]
  have hevent_inter : lawGivenAttack p event = lawGivenAttack p (event ∩ binSet) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc
      lawGivenAttack p event ≤ lawGivenAttack p (event ∩ binSet ∪ binSetᶜ) := by
        refine measure_mono fun v hv ↦ ?_
        by_cases hvb : v ∈ binSet
        · exact Or.inl ⟨hv, hvb⟩
        · exact Or.inr hvb
      _ ≤ lawGivenAttack p (event ∩ binSet) + lawGivenAttack p binSetᶜ := measure_union_le _ _
      _ = lawGivenAttack p (event ∩ binSet) := by rw [hcompl0, add_zero]
  let F : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι ↦ ∑ i ∈ s, w i ∈ A
  have hdecomp : event ∩ binSet = ⋃ s ∈ F, ({scoreIndicatorVote s} : Set (ι → ℕ)) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff,
      event, binSet, Set.mem_ofPred_eq, F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvA, hvbin⟩
      refine ⟨Finset.univ.filter fun i ↦ v i = 1, ?_, ?_⟩
      · rwa [← weightedScore_eq_sum_filter w hvbin]
      · ext i
        rcases hvbin i with h0 | h1
        · simp [scoreIndicatorVote, h0]
        · simp [scoreIndicatorVote, h1]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, scoreIndicatorVote_binary s⟩
      rwa [weightedScore_scoreIndicatorVote]
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset ι))
      fun s ↦ ({scoreIndicatorVote s} : Set (ι → ℕ)) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_singleton]
    intro heq
    apply hne
    have h1 : Finset.univ.filter (fun i ↦ scoreIndicatorVote s₁ i = 1) =
        Finset.univ.filter (fun i ↦ scoreIndicatorVote s₂ i = 1) := by
      rw [heq]
    simpa only [filter_scoreIndicatorVote_eq_one] using h1
  have hmeas : ∀ s ∈ F, MeasurableSet ({scoreIndicatorVote s} : Set (ι → ℕ)) := by
    intro s _
    have hpi : ({scoreIndicatorVote s} : Set (ι → ℕ)) =
        Set.pi Set.univ fun i ↦ {scoreIndicatorVote s i} := by
      ext v
      simp [funext_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hmass : ∀ s : Finset ι,
      lawGivenAttack p {scoreIndicatorVote s} =
        (TauCeti.Probability.poissonBinomialWeight p s : ℝ≥0∞) := by
    intro s
    have hreal := lawGivenAttack_real_singleton_eq_poissonBinomialWeight p
      (scoreIndicatorVote_binary s)
    rw [filter_scoreIndicatorVote_eq_one, measureReal_def] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (lawGivenAttack p) {scoreIndicatorVote s}), hreal,
      ENNReal.ofReal_coe_nnreal]
  rw [scoreLawGivenAttack_def, Measure.map_apply (measurable_weightedScore w) hA]
  change lawGivenAttack p event = _
  rw [hevent_inter, hdecomp, measure_biUnion_finset hdisj (fun s hs ↦ hmeas s hs)]
  simp_rw [hmass]
  rw [_root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA, Set.indicator_apply,
    Pi.one_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp

/-- Exact finite Dirac mixture expansion of `scoreLawGivenPeace w q` in terms of
`TauCeti.Probability.poissonBinomialWeight`. -/
theorem scoreLawGivenPeace_eq_sum_dirac (w : ι → ℝ) (q : ι → unitInterval) :
    scoreLawGivenPeace w q =
      ∑ s : Finset ι,
        (TauCeti.Probability.poissonBinomialWeight q s : ℝ≥0∞) •
          Measure.dirac (∑ i ∈ s, w i) :=
  scoreLawGivenAttack_eq_sum_dirac w q

/-- `retaliationProb w p τ` equals the upper-tail probability
`(scoreLawGivenAttack w p).real [τ, ∞)`. -/
theorem retaliationProb_eq_scoreLaw_Ici (w : ι → ℝ) (p : ι → unitInterval) (τ : ℝ) :
    retaliationProb w p τ = (scoreLawGivenAttack w p).real (Set.Ici τ) := by
  rw [retaliationProb_def, scoreLawGivenAttack_def,
    map_measureReal_apply (measurable_weightedScore w) measurableSet_Ici]
  rfl

/-- `escalationRisk w q τ` equals the upper-tail probability
`(scoreLawGivenPeace w q).real [τ, ∞)`. -/
theorem escalationRisk_eq_scoreLaw_Ici (w : ι → ℝ) (q : ι → unitInterval) (τ : ℝ) :
    escalationRisk w q τ = (scoreLawGivenPeace w q).real (Set.Ici τ) :=
  retaliationProb_eq_scoreLaw_Ici w q τ

/-- Point `(F(τ), R(τ))` in ROC space traced by weighted threshold rule `(w, τ)`. -/
def rocPoint (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) : ℝ × ℝ :=
  (escalationRisk w q τ, retaliationProb w p τ)

/-- Unfolding formula for `rocPoint`. -/
theorem rocPoint_def (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    rocPoint w p q τ = (escalationRisk w q τ, retaliationProb w p τ) :=
  rfl

/-- The ideal point `(0, 1)` in ROC space (`FPR = 0`, `TPR = 1`). -/
def perfectClassifier : ℝ × ℝ := (0, 1)

/-- Unfolding formula for `perfectClassifier`. -/
theorem perfectClassifier_def : perfectClassifier = (0, 1) :=
  rfl

/-- Every ROC point lies in the unit square `[0, 1] × [0, 1]`. -/
theorem rocPoint_mem_unitSquare (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    (rocPoint w p q τ).1 ∈ Set.Icc 0 1 ∧ (rocPoint w p q τ).2 ∈ Set.Icc 0 1 :=
  ⟨escalationRisk_mem_Icc w q τ, retaliationProb_mem_Icc w p τ⟩

/-- For nonnegative weights `w` and nonpositive threshold `τ ≤ 0`, `rocPoint w p q τ = (1, 1)`. -/
theorem rocPoint_of_nonpos {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p q : ι → unitInterval)
    {τ : ℝ} (hτ : τ ≤ 0) :
    rocPoint w p q τ = (1, 1) := by
  rw [rocPoint_def, escalationRisk_eq_one_of_nonpos hw q hτ,
    retaliationProb_eq_one_of_nonpos hw p hτ]

/-- When threshold `τ` strictly exceeds `∑ i, max (w i) 0`, `rocPoint w p q τ = (0, 0)`. -/
theorem rocPoint_of_sum_lt (w : ι → ℝ) (p q : ι → unitInterval) {τ : ℝ}
    (hτ : ∑ i, max (w i) 0 < τ) :
    rocPoint w p q τ = (0, 0) := by
  rw [rocPoint_def, escalationRisk_eq_zero_of_sum_lt w q hτ,
    retaliationProb_eq_zero_of_sum_lt w p hτ]

/-- Squared Euclidean distance in `[0, 1]²` from `(x, y)` to `perfectClassifier = (0, 1)`. -/
theorem rocPoint_sq_dist_perfect (x y : ℝ) :
    0 ≤ x ^ 2 + (1 - y) ^ 2 ∧ (x ^ 2 + (1 - y) ^ 2 = 0 ↔ (x, y) = perfectClassifier) := by
  refine ⟨by positivity, ?_⟩
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg (1 - y)), sq_eq_zero_iff, sq_eq_zero_iff,
    sub_eq_zero, eq_comm (a := (1 : ℝ)) (b := y), perfectClassifier_def, Prod.ext_iff]

/-- Squared Euclidean distance from `rocPoint w p q τ` to `perfectClassifier = (0, 1)`. -/
def rocDistSqToPerfect (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) : ℝ :=
  (escalationRisk w q τ) ^ 2 + (1 - retaliationProb w p τ) ^ 2

/-- Unfolding formula for `rocDistSqToPerfect`. -/
theorem rocDistSqToPerfect_def (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    rocDistSqToPerfect w p q τ =
      (escalationRisk w q τ) ^ 2 + (1 - retaliationProb w p τ) ^ 2 :=
  rfl

/-- `rocDistSqToPerfect` is nonnegative. -/
theorem rocDistSqToPerfect_nonneg (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    0 ≤ rocDistSqToPerfect w p q τ := by
  rw [rocDistSqToPerfect_def]
  positivity

/-- `rocDistSqToPerfect w p q τ = 0` iff `rocPoint w p q τ = perfectClassifier`. -/
theorem rocDistSqToPerfect_eq_zero_iff (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    rocDistSqToPerfect w p q τ = 0 ↔ rocPoint w p q τ = perfectClassifier :=
  (rocPoint_sq_dist_perfect (escalationRisk w q τ) (retaliationProb w p τ)).2

end ScoreLawsAndRocSpace

/-! ### Coalition AUC and trapezoidal ROC equivalence -/

section CoalitionAucAndTrapezoid

variable {ι : Type*} [Fintype ι]

/-- Area under the ROC curve (AUC) of a coalition weight vector `w` for signal distributions
`p` (aggressive adversary) and `q` (benign adversary), defined via
`ProbabilityTheory.distributionalAuc`. -/
def coalitionAuc (w : ι → ℝ) (p q : ι → unitInterval) : ℝ :=
  distributionalAuc (scoreLawGivenAttack w p) (scoreLawGivenPeace w q)

/-- Unfolding formula for `coalitionAuc`. -/
theorem coalitionAuc_def (w : ι → ℝ) (p q : ι → unitInterval) :
    coalitionAuc w p q =
      distributionalAuc (scoreLawGivenAttack w p) (scoreLawGivenPeace w q) :=
  rfl

/-- `coalitionAuc` is nonnegative. -/
theorem coalitionAuc_nonneg (w : ι → ℝ) (p q : ι → unitInterval) : 0 ≤ coalitionAuc w p q :=
  distributionalAuc_nonneg _ _

/-- `coalitionAuc` is bounded above by `1`. -/
theorem coalitionAuc_le_one (w : ι → ℝ) (p q : ι → unitInterval) : coalitionAuc w p q ≤ 1 :=
  distributionalAuc_le_one _ _

/-- `coalitionAuc` takes values in `[0, 1]`. -/
theorem coalitionAuc_mem_Icc (w : ι → ℝ) (p q : ι → unitInterval) :
    coalitionAuc w p q ∈ Set.Icc 0 1 :=
  distributionalAuc_mem_Icc _ _

/-- Swapping `p` and `q` reflects `coalitionAuc` across `1 / 2`:
`coalitionAuc w p q + coalitionAuc w q p = 1`. -/
theorem coalitionAuc_add_swap (w : ι → ℝ) (p q : ι → unitInterval) :
    coalitionAuc w p q + coalitionAuc w q p = 1 :=
  distributionalAuc_add_swap (scoreLawGivenAttack w p) (scoreLawGivenPeace w q)

/-- Identical attack and peace signal probabilities yield chance-level
`coalitionAuc w p p = 1 / 2`. -/
theorem coalitionAuc_self (w : ι → ℝ) (p : ι → unitInterval) :
    coalitionAuc w p p = 1 / 2 :=
  distributionalAuc_self (scoreLawGivenAttack w p)

/-- Decomposition of `coalitionAuc w p q` into the strict-separation probability plus half the tie
probability under `(scoreLawGivenAttack w p).prod (scoreLawGivenPeace w q)`. -/
theorem coalitionAuc_eq_measureReal_lt_add_half_eq (w : ι → ℝ) (p q : ι → unitInterval) :
    coalitionAuc w p q =
      ((scoreLawGivenAttack w p).prod (scoreLawGivenPeace w q)).real
          {r : ℝ × ℝ | r.2 < r.1} +
        (1 / 2 : ℝ) *
          ((scoreLawGivenAttack w p).prod (scoreLawGivenPeace w q)).real
            {r : ℝ × ℝ | r.2 = r.1} :=
  distributionalAuc_eq_measureReal_lt_add_half_eq _ _

/-- Pushing both score distributions along a strictly increasing score transform `f : ℝ → ℝ`
leaves `coalitionAuc` invariant. -/
theorem coalitionAuc_map_strictMono (w : ι → ℝ) (p q : ι → unitInterval)
    {f : ℝ → ℝ} (hf : StrictMono f) :
    distributionalAuc ((scoreLawGivenAttack w p).map f) ((scoreLawGivenPeace w q).map f) =
      coalitionAuc w p q :=
  distributionalAuc_map_strictMono (scoreLawGivenAttack w p) (scoreLawGivenPeace w q) hf

/-- Scaling all coalition weights by a positive scalar `c` leaves `coalitionAuc` invariant. -/
theorem coalitionAuc_const_mul {c : ℝ} (hc : 0 < c) (w : ι → ℝ) (p q : ι → unitInterval) :
    coalitionAuc (fun i ↦ c * w i) p q = coalitionAuc w p q := by
  have hscore : weightedScore (fun i ↦ c * w i) = (fun x ↦ c * x) ∘ weightedScore w := by
    ext v
    simp only [Function.comp_apply, weightedScore_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hA : scoreLawGivenAttack (fun i ↦ c * w i) p =
      (scoreLawGivenAttack w p).map (fun x ↦ c * x) := by
    rw [scoreLawGivenAttack_def, scoreLawGivenAttack_def, hscore,
      ← Measure.map_map (by fun_prop) (measurable_weightedScore w)]
  have hP : scoreLawGivenPeace (fun i ↦ c * w i) q =
      (scoreLawGivenPeace w q).map (fun x ↦ c * x) := by
    rw [scoreLawGivenPeace_def, scoreLawGivenPeace_def, hscore,
      ← Measure.map_map (by fun_prop) (measurable_weightedScore w)]
  rw [coalitionAuc_def, hA, hP]
  exact coalitionAuc_map_strictMono w p q (strictMono_mul_left_of_pos hc)

/-- Exact Poisson-binomial subset-weight expansion of `coalitionAuc w p q`. -/
theorem coalitionAuc_eq_sum_poissonBinomialWeight (w : ι → ℝ) (p q : ι → unitInterval) :
    coalitionAuc w p q =
      ∑ s₁ : Finset ι, ∑ s₀ : Finset ι,
        (TauCeti.Probability.poissonBinomialWeight p s₁ : ℝ) *
          (TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ) *
          rocIndicator (∑ i ∈ s₁, w i) (∑ i ∈ s₀, w i) := by
  rw [coalitionAuc_def, distributionalAuc_def,
    integral_prod _ (integrable_rocIndicator _ _)]
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, rocIndicator x y ∂scoreLawGivenPeace w q =
        ∑ s₀ : Finset ι, (TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ) *
          rocIndicator x (∑ i ∈ s₀, w i) := fun x ↦ by
    rw [scoreLawGivenPeace_eq_sum_dirac]
    have hint : ∀ s₀ ∈ (Finset.univ : Finset (Finset ι)),
        Integrable (fun y : ℝ ↦ rocIndicator x y)
          ((TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ≥0∞) •
            Measure.dirac (∑ i ∈ s₀, w i)) := by
      intro s₀ _
      exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
    rw [integral_finsetSum_measure hint]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    have hsm : StronglyMeasurable (fun y : ℝ ↦ rocIndicator x y) :=
      (measurable_rocIndicator.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    rw [integral_smul_measure, ENNReal.coe_toReal, integral_dirac' _ _ hsm, smul_eq_mul]
  simp_rw [hinner]
  rw [scoreLawGivenAttack_eq_sum_dirac]
  have hint_outer : ∀ s₁ ∈ (Finset.univ : Finset (Finset ι)),
      Integrable
        (fun x : ℝ ↦ ∑ s₀ : Finset ι,
          (TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ) *
            rocIndicator x (∑ i ∈ s₀, w i))
        ((TauCeti.Probability.poissonBinomialWeight p s₁ : ℝ≥0∞) •
          Measure.dirac (∑ i ∈ s₁, w i)) := by
    intro s₁ _
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  rw [integral_finsetSum_measure hint_outer]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  have houter_sm : StronglyMeasurable
      (fun x : ℝ ↦ ∑ s₀ : Finset ι,
        (TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ) *
          rocIndicator x (∑ i ∈ s₀, w i)) :=
    (Finset.measurable_sum Finset.univ fun s₀ _ ↦
      measurable_const.mul (measurable_rocIndicator.comp
        (measurable_id.prodMk measurable_const))).stronglyMeasurable
  rw [integral_smul_measure, ENNReal.coe_toReal, integral_dirac' _ _ houter_sm, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  ring

/-- Trapezoidal area under the coalition ROC polyline
`(escalationRisk w q (t k), retaliationProb w p (t k))` evaluated along a threshold grid
`t : Fin (m + 1) → ℝ`. -/
def retaliationTrapzArea (w : ι → ℝ) (p q : ι → unitInterval) {m : ℕ}
    (t : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, (1 / 2 : ℝ) *
    (retaliationProb w p (t k.castSucc) + retaliationProb w p (t k.succ)) *
    (escalationRisk w q (t k.castSucc) - escalationRisk w q (t k.succ))

/-- Unfolding formula for `retaliationTrapzArea`. -/
theorem retaliationTrapzArea_def (w : ι → ℝ) (p q : ι → unitInterval) {m : ℕ}
    (t : Fin (m + 1) → ℝ) :
    retaliationTrapzArea w p q t =
      ∑ k : Fin m, (1 / 2 : ℝ) *
        (retaliationProb w p (t k.castSucc) + retaliationProb w p (t k.succ)) *
        (escalationRisk w q (t k.castSucc) - escalationRisk w q (t k.succ)) :=
  rfl

private lemma retaliationProb_eq_sum_ite (w : ι → ℝ) (p : ι → unitInterval) (τ : ℝ) :
    retaliationProb w p τ =
      ∑ s : Finset ι, (TauCeti.Probability.poissonBinomialWeight p s : ℝ) *
        (if τ ≤ ∑ i ∈ s, w i then (1 : ℝ) else 0) := by
  classical
  rw [retaliationProb_eq_sum_poissonBinomialWeight, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp

private lemma existsUnique_grid_interval_Ico {m : ℕ} {t : Fin (m + 1) → ℝ} (hmono : StrictMono t)
    {y : ℝ} (hy₀ : t 0 ≤ y) (hym : y < t (Fin.last m)) :
    ∃! k : Fin m, t k.castSucc ≤ y ∧ y < t k.succ := by
  have hS : (Finset.univ.filter fun q : Fin (m + 1) ↦ y < t q).Nonempty :=
    ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hym⟩⟩
  let p := (Finset.univ.filter fun q : Fin (m + 1) ↦ y < t q).min' hS
  have hp_mem : y < t p := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  have hp_ne : p ≠ 0 := fun h0 ↦ not_lt_of_ge (h0 ▸ hy₀) hp_mem
  obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hp_ne
  have hp_succ : y < t k.succ := hk ▸ hp_mem
  have hk_le : t k.castSucc ≤ y := by
    by_contra hlt
    push Not at hlt
    have hmem_cs : k.castSucc ∈ Finset.univ.filter fun q : Fin (m + 1) ↦ y < t q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hmin := (Finset.univ.filter fun q : Fin (m + 1) ↦ y < t q).min'_le k.castSucc hmem_cs
    exact not_lt_of_ge (hk ▸ hmin) k.castSucc_lt_succ
  refine ⟨k, ⟨hk_le, hp_succ⟩, fun k' ⟨hk'₁, hk'₂⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle_succ : k'.succ ≤ k.castSucc := Nat.succ_le_of_lt hlt
    linarith [hmono.monotone hle_succ]
  · have hle_succ : k.succ ≤ k'.castSucc := Nat.succ_le_of_lt hgt
    linarith [hmono.monotone hle_succ]

private lemma sum_trapezoid_pair_Ico_eq_rocIndicator {m : ℕ} {t : Fin (m + 1) → ℝ}
    (hmono : StrictMono t) {x y : ℝ} (hy₀ : t 0 ≤ y) (hym : y < t (Fin.last m))
    (hsep : ∀ k : Fin m, t k.castSucc ≤ x → x < t k.succ →
      t k.castSucc ≤ y → y < t k.succ → x = y) :
    ∑ k : Fin m, (1 / 2 : ℝ) *
        ((if t k.castSucc ≤ x then (1 : ℝ) else 0) + (if t k.succ ≤ x then (1 : ℝ) else 0)) *
        ((if t k.castSucc ≤ y then (1 : ℝ) else 0) - (if t k.succ ≤ y then (1 : ℝ) else 0)) =
      rocIndicator x y := by
  obtain ⟨k₀, ⟨hk₀_le, hk₀_lt⟩, hk₀_uniq⟩ := existsUnique_grid_interval_Ico hmono hy₀ hym
  rw [Finset.sum_eq_single k₀]
  · have hnot_succ_y : ¬ t k₀.succ ≤ y := not_le_of_gt hk₀_lt
    simp only [hk₀_le, hnot_succ_y, ↓reduceIte, sub_zero, mul_one]
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have hx₁ : t k₀.castSucc ≤ x := hk₀_le.trans hlt.le
      have hx₂ : t k₀.succ ≤ x := by
        by_contra hlt'
        push Not at hlt'
        exact hlt.ne' (hsep k₀ hx₁ hlt' hk₀_le hk₀_lt)
      simp only [hx₁, hx₂, ↓reduceIte, rocIndicator_of_lt hlt]
      norm_num
    · simp only [hk₀_le, hnot_succ_y, ↓reduceIte, add_zero, mul_one, rocIndicator_self]
    · have hx₂ : ¬ t k₀.succ ≤ x := not_le_of_gt (hgt.trans hk₀_lt)
      have hx₁ : ¬ t k₀.castSucc ≤ x := fun hle' ↦
        hgt.ne (hsep k₀ hle' (hgt.trans hk₀_lt) hk₀_le hk₀_lt)
      simp only [hx₁, hx₂, ↓reduceIte, add_zero, mul_zero, rocIndicator_of_gt hgt]
  · intro k _ hk_ne
    by_cases h1 : t k.castSucc ≤ y
    · have h2 : t k.succ ≤ y := by
        by_contra hlt'
        push Not at hlt'
        exact hk_ne (hk₀_uniq k ⟨h1, hlt'⟩)
      simp [h1, h2]
    · have h2 : ¬ t k.succ ≤ y := fun hle' ↦ h1 ((hmono k.castSucc_lt_succ).le.trans hle')
      simp [h1, h2]
  · exact fun hmem ↦ absurd (Finset.mem_univ k₀) hmem

private lemma sum_trapezoid_pair_Icc_eq_rocIndicator_sub {m : ℕ} {t : Fin (m + 1) → ℝ}
    (hmono : StrictMono t) {x y : ℝ}
    (hxm : x ≤ t (Fin.last m)) (hy₀ : t 0 ≤ y) (hym : y ≤ t (Fin.last m))
    (hsep : ∀ k : Fin m, t k.castSucc ≤ x → x < t k.succ →
      t k.castSucc ≤ y → y < t k.succ → x = y) :
    ∑ k : Fin m, (1 / 2 : ℝ) *
        ((if t k.castSucc ≤ x then (1 : ℝ) else 0) + (if t k.succ ≤ x then (1 : ℝ) else 0)) *
        ((if t k.castSucc ≤ y then (1 : ℝ) else 0) - (if t k.succ ≤ y then (1 : ℝ) else 0)) =
      rocIndicator x y -
        (1 / 2 : ℝ) *
          (if t (Fin.last m) ≤ x then (1 : ℝ) else 0) *
          (if t (Fin.last m) ≤ y then (1 : ℝ) else 0) := by
  rcases lt_or_eq_of_le hym with hylt | rfl
  · have hnot : ¬ t (Fin.last m) ≤ y := not_le_of_gt hylt
    rw [sum_trapezoid_pair_Ico_eq_rocIndicator hmono hy₀ hylt hsep]
    simp [hnot]
  · have hsum0 :
        ∑ k : Fin m, (1 / 2 : ℝ) *
          ((if t k.castSucc ≤ x then (1 : ℝ) else 0) + (if t k.succ ≤ x then (1 : ℝ) else 0)) *
          ((if t k.castSucc ≤ t (Fin.last m) then (1 : ℝ) else 0) -
            (if t k.succ ≤ t (Fin.last m) then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h1 : t k.castSucc ≤ t (Fin.last m) := hmono.monotone (Fin.le_last k.castSucc)
      have h2 : t k.succ ≤ t (Fin.last m) := hmono.monotone (Fin.le_last k.succ)
      simp [h1, h2]
    rw [hsum0]
    rcases lt_or_eq_of_le hxm with hxlt | rfl
    · have hnot : ¬ t (Fin.last m) ≤ x := not_le_of_gt hxlt
      simp [rocIndicator_of_gt hxlt, hnot]
    · simp

private lemma retaliationTrapzArea_eq_sum_pairs (w : ι → ℝ) (p q : ι → unitInterval) {m : ℕ}
    (t : Fin (m + 1) → ℝ) :
    retaliationTrapzArea w p q t =
      ∑ s₁ : Finset ι, ∑ s₀ : Finset ι,
        (TauCeti.Probability.poissonBinomialWeight p s₁ : ℝ) *
          (TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ) *
          ∑ k : Fin m, (1 / 2 : ℝ) *
            ((if t k.castSucc ≤ ∑ i ∈ s₁, w i then (1 : ℝ) else 0) +
              (if t k.succ ≤ ∑ i ∈ s₁, w i then (1 : ℝ) else 0)) *
            ((if t k.castSucc ≤ ∑ i ∈ s₀, w i then (1 : ℝ) else 0) -
              (if t k.succ ≤ ∑ i ∈ s₀, w i then (1 : ℝ) else 0)) := by
  rw [retaliationTrapzArea_def]
  have hterm : ∀ k : Fin m,
      (1 / 2 : ℝ) *
        (retaliationProb w p (t k.castSucc) + retaliationProb w p (t k.succ)) *
        (escalationRisk w q (t k.castSucc) - escalationRisk w q (t k.succ)) =
      ∑ s₁ : Finset ι, ∑ s₀ : Finset ι,
        (TauCeti.Probability.poissonBinomialWeight p s₁ : ℝ) *
          (TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ) *
          ((1 / 2 : ℝ) *
            ((if t k.castSucc ≤ ∑ i ∈ s₁, w i then (1 : ℝ) else 0) +
              (if t k.succ ≤ ∑ i ∈ s₁, w i then (1 : ℝ) else 0)) *
            ((if t k.castSucc ≤ ∑ i ∈ s₀, w i then (1 : ℝ) else 0) -
              (if t k.succ ≤ ∑ i ∈ s₀, w i then (1 : ℝ) else 0))) := by
    intro k
    change (1 / 2 : ℝ) *
        (retaliationProb w p (t k.castSucc) + retaliationProb w p (t k.succ)) *
        (retaliationProb w q (t k.castSucc) - retaliationProb w q (t k.succ)) = _
    rw [retaliationProb_eq_sum_ite, retaliationProb_eq_sum_ite,
      retaliationProb_eq_sum_ite, retaliationProb_eq_sum_ite,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [← Finset.mul_sum]

/-- **Trapezoidal ROC Area Theorem**: for any strictly increasing grid `t : Fin (m + 1) → ℝ`
covering all subset scores in `[t 0, t (Fin.last m))` and separating distinct subset scores across
half-open bins `[t k.castSucc, t k.succ)`, `retaliationTrapzArea w p q t = coalitionAuc w p q`. -/
theorem retaliationTrapzArea_eq_coalitionAuc (w : ι → ℝ) (p q : ι → unitInterval) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (hmono : StrictMono t)
    (hcov : ∀ s₀ : Finset ι, t 0 ≤ ∑ i ∈ s₀, w i ∧ ∑ i ∈ s₀, w i < t (Fin.last m))
    (hsep : ∀ (k : Fin m) (s₁ s₀ : Finset ι),
      t k.castSucc ≤ ∑ i ∈ s₁, w i → ∑ i ∈ s₁, w i < t k.succ →
      t k.castSucc ≤ ∑ i ∈ s₀, w i → ∑ i ∈ s₀, w i < t k.succ →
      ∑ i ∈ s₁, w i = ∑ i ∈ s₀, w i) :
    retaliationTrapzArea w p q t = coalitionAuc w p q := by
  rw [retaliationTrapzArea_eq_sum_pairs, coalitionAuc_eq_sum_poissonBinomialWeight]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [sum_trapezoid_pair_Ico_eq_rocIndicator hmono (hcov s₀).1 (hcov s₀).2
    (fun k hx₁ hx₂ hy₁ hy₂ ↦ hsep k s₁ s₀ hx₁ hx₂ hy₁ hy₂)]

/-- For any coalition weight vector `w`, there exists a strictly increasing threshold grid
`t : Fin (m + 1) → ℝ` covering all subset scores in `[t 0, t (Fin.last m))` and separating all
distinct subset-score pairs, on which `retaliationTrapzArea w p q t = coalitionAuc w p q`. -/
theorem exists_retaliationTrapzArea_eq_coalitionAuc (w : ι → ℝ) (p q : ι → unitInterval) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
      StrictMono t ∧
      (∀ s : Finset ι, t 0 ≤ ∑ i ∈ s, w i ∧ ∑ i ∈ s, w i < t (Fin.last m)) ∧
      (∀ (k : Fin m) (s₁ s₀ : Finset ι),
        t k.castSucc ≤ ∑ i ∈ s₁, w i → ∑ i ∈ s₁, w i < t k.succ →
        t k.castSucc ≤ ∑ i ∈ s₀, w i → ∑ i ∈ s₀, w i < t k.succ →
        ∑ i ∈ s₁, w i = ∑ i ∈ s₀, w i) ∧
      retaliationTrapzArea w p q t = coalitionAuc w p q := by
  let S : Finset ℝ := Finset.univ.image fun s : Finset ι ↦ ∑ i ∈ s, w i
  have hS : S.Nonempty := ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, Finset.sum_empty⟩⟩
  let b : ℝ := S.max' hS + 1
  have hlt_b : ∀ x ∈ S, x < b := fun x hx ↦ by
    dsimp [b]
    linarith [S.le_max' x hx]
  let S' : Finset ℝ := insert b S
  have hcard : S'.card = S.card + 1 :=
    Finset.card_insert_of_notMem fun hb ↦ lt_irrefl b (hlt_b b hb)
  let e : Fin (S.card + 1) ↪o ℝ := S'.orderEmbOfFin hcard
  have hrange : ∀ x ∈ S', ∃ r : Fin (S.card + 1), e r = x := fun x hx ↦ by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S' hcard] at hx
    exact hx
  have hcov : ∀ s : Finset ι, e 0 ≤ ∑ i ∈ s, w i ∧ ∑ i ∈ s, w i < e (Fin.last S.card) := by
    intro s
    have hs : ∑ i ∈ s, w i ∈ S := Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
    obtain ⟨px, hpx⟩ := hrange (∑ i ∈ s, w i) (Finset.mem_insert_of_mem hs)
    obtain ⟨pb, hpb⟩ := hrange b (Finset.mem_insert_self b S)
    refine ⟨hpx ▸ e.monotone (Fin.zero_le px), ?_⟩
    exact lt_of_lt_of_le (hlt_b _ hs) (hpb ▸ e.monotone (Fin.le_last pb))
  have hbin : ∀ (k : Fin S.card) {x : ℝ}, x ∈ S →
      e k.castSucc ≤ x → x < e k.succ → x = e k.castSucc := by
    intro k x hx hle hlt
    obtain ⟨r, rfl⟩ := hrange x (Finset.mem_insert_of_mem hx)
    have hr1 : k.val ≤ r.val := by
      simpa only [Fin.le_def, Fin.val_castSucc] using e.strictMono.le_iff_le.mp hle
    have hr2 : r.val < k.val + 1 := by
      simpa only [Fin.lt_def, Fin.val_succ] using e.strictMono.lt_iff_lt.mp hlt
    congr 1
    ext
    simp only [Fin.val_castSucc]
    omega
  have hsep : ∀ (k : Fin S.card) (s₁ s₀ : Finset ι),
      e k.castSucc ≤ ∑ i ∈ s₁, w i → ∑ i ∈ s₁, w i < e k.succ →
      e k.castSucc ≤ ∑ i ∈ s₀, w i → ∑ i ∈ s₀, w i < e k.succ →
      ∑ i ∈ s₁, w i = ∑ i ∈ s₀, w i := fun k s₁ s₀ hx₁ hx₂ hy₁ hy₂ ↦ by
    have hs₁ : ∑ i ∈ s₁, w i ∈ S := Finset.mem_image.mpr ⟨s₁, Finset.mem_univ _, rfl⟩
    have hs₀ : ∑ i ∈ s₀, w i ∈ S := Finset.mem_image.mpr ⟨s₀, Finset.mem_univ _, rfl⟩
    rw [hbin k hs₁ hx₁ hx₂, hbin k hs₀ hy₁ hy₂]
  exact ⟨S.card, e, e.strictMono, hcov, hsep,
    retaliationTrapzArea_eq_coalitionAuc w p q e e.strictMono hcov hsep⟩

/-- **Open-Endpoint Trapezoidal Defect Formula**: when the threshold grid `t : Fin (m + 1) → ℝ`
only covers all subset scores on the closed interval `[t 0, t (Fin.last m)]` (rather than the
half-open interval `[t 0, t (Fin.last m))`), `retaliationTrapzArea w p q t` omits the terminal
triangle `(1 / 2) * R(t_m) * F(t_m)` connecting `(F(t_m), R(t_m))` to `(0, 0)`. -/
theorem retaliationTrapzArea_eq_coalitionAuc_sub_rightEndpoint
    (w : ι → ℝ) (p q : ι → unitInterval) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (hmono : StrictMono t)
    (hcov : ∀ s : Finset ι, t 0 ≤ ∑ i ∈ s, w i ∧ ∑ i ∈ s, w i ≤ t (Fin.last m))
    (hsep : ∀ (k : Fin m) (s₁ s₀ : Finset ι),
      t k.castSucc ≤ ∑ i ∈ s₁, w i → ∑ i ∈ s₁, w i < t k.succ →
      t k.castSucc ≤ ∑ i ∈ s₀, w i → ∑ i ∈ s₀, w i < t k.succ →
      ∑ i ∈ s₁, w i = ∑ i ∈ s₀, w i) :
    retaliationTrapzArea w p q t =
      coalitionAuc w p q -
        (1 / 2 : ℝ) * retaliationProb w p (t (Fin.last m)) *
          escalationRisk w q (t (Fin.last m)) := by
  rw [retaliationTrapzArea_eq_sum_pairs]
  have hsub : ∀ s₁ s₀ : Finset ι,
      (TauCeti.Probability.poissonBinomialWeight p s₁ : ℝ) *
          (TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ) *
          ∑ k : Fin m, (1 / 2 : ℝ) *
            ((if t k.castSucc ≤ ∑ i ∈ s₁, w i then (1 : ℝ) else 0) +
              (if t k.succ ≤ ∑ i ∈ s₁, w i then (1 : ℝ) else 0)) *
            ((if t k.castSucc ≤ ∑ i ∈ s₀, w i then (1 : ℝ) else 0) -
              (if t k.succ ≤ ∑ i ∈ s₀, w i then (1 : ℝ) else 0)) =
        (TauCeti.Probability.poissonBinomialWeight p s₁ : ℝ) *
            (TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ) *
            rocIndicator (∑ i ∈ s₁, w i) (∑ i ∈ s₀, w i) -
          (1 / 2 : ℝ) *
            ((TauCeti.Probability.poissonBinomialWeight p s₁ : ℝ) *
              (if t (Fin.last m) ≤ ∑ i ∈ s₁, w i then (1 : ℝ) else 0)) *
            ((TauCeti.Probability.poissonBinomialWeight q s₀ : ℝ) *
              (if t (Fin.last m) ≤ ∑ i ∈ s₀, w i then (1 : ℝ) else 0)) := fun s₁ s₀ ↦ by
    rw [sum_trapezoid_pair_Icc_eq_rocIndicator_sub hmono (hcov s₁).2 (hcov s₀).1 (hcov s₀).2
      (fun k hx₁ hx₂ hy₁ hy₂ ↦ hsep k s₁ s₀ hx₁ hx₂ hy₁ hy₂)]
    ring
  simp_rw [hsub, Finset.sum_sub_distrib, ← coalitionAuc_eq_sum_poissonBinomialWeight]
  congr 1
  change _ = (1 / 2 : ℝ) * retaliationProb w p (t (Fin.last m)) *
    retaliationProb w q (t (Fin.last m))
  rw [retaliationProb_eq_sum_ite, retaliationProb_eq_sum_ite]
  symm
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  ring

/-- Specializing `retaliationTrapzArea_eq_coalitionAuc_sub_rightEndpoint` to nonnegative weights
`w ≥ 0` on the interval `[0, ∑ i, w i]`: a grid with `t 0 = 0` and `t (Fin.last m) = ∑ i, w i`
omits the terminal triangle `(1 / 2) * R(∑ w) * F(∑ w)`. -/
theorem retaliationTrapzArea_eq_coalitionAuc_sub_sum
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p q : ι → unitInterval) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (hmono : StrictMono t)
    (ht0 : t 0 = 0) (htm : t (Fin.last m) = ∑ i, w i)
    (hsep : ∀ (k : Fin m) (s₁ s₀ : Finset ι),
      t k.castSucc ≤ ∑ i ∈ s₁, w i → ∑ i ∈ s₁, w i < t k.succ →
      t k.castSucc ≤ ∑ i ∈ s₀, w i → ∑ i ∈ s₀, w i < t k.succ →
      ∑ i ∈ s₁, w i = ∑ i ∈ s₀, w i) :
    retaliationTrapzArea w p q t =
      coalitionAuc w p q -
        (1 / 2 : ℝ) * retaliationProb w p (∑ i, w i) * escalationRisk w q (∑ i, w i) := by
  have hcov : ∀ s : Finset ι, t 0 ≤ ∑ i ∈ s, w i ∧ ∑ i ∈ s, w i ≤ t (Fin.last m) := fun s ↦ by
    rw [ht0, htm]
    exact ⟨Finset.sum_nonneg fun i _ ↦ hw i, Finset.sum_le_univ_sum_of_nonneg hw⟩
  simpa only [htm] using
    retaliationTrapzArea_eq_coalitionAuc_sub_rightEndpoint w p q t hmono hcov hsep

/-- Under the dictatorial weight vector `Pi.single j W`, the attack score law is the real
Bernoulli distribution `Ber(W, 0, p j)`. -/
theorem scoreLawGivenAttack_single [DecidableEq ι] (j : ι) (W : ℝ) (p : ι → unitInterval) :
    scoreLawGivenAttack (Pi.single j W) p = Ber(W, (0 : ℝ), p j) := by
  have hscore : weightedScore (Pi.single j W) = (fun k : ℕ ↦ W * (k : ℝ)) ∘ (fun v ↦ v j) := by
    ext v
    exact weightedScore_single j W v
  have hmul : Measurable (fun k : ℕ ↦ W * (k : ℝ)) := Measurable.of_discrete
  rw [scoreLawGivenAttack_def, hscore, ← Measure.map_map hmul (measurable_pi_apply j),
    (hasLaw_eval_lawGivenAttack p j).map_eq, map_bernoulliMeasure' _ _ hmul]
  simp

/-- Under the dictatorial weight vector `Pi.single j W`, the peace score law is the real
Bernoulli distribution `Ber(W, 0, q j)`. -/
theorem scoreLawGivenPeace_single [DecidableEq ι] (j : ι) (W : ℝ) (q : ι → unitInterval) :
    scoreLawGivenPeace (Pi.single j W) q = Ber(W, (0 : ℝ), q j) :=
  scoreLawGivenAttack_single j W q

/-- Exact AUC of a dictatorial weight vector `Pi.single j W` (`0 < W`):
`coalitionAuc (Pi.single j W) p q = (1 + p j - q j) / 2`. -/
theorem coalitionAuc_single [DecidableEq ι] (j : ι) {W : ℝ} (hW : 0 < W)
    (p q : ι → unitInterval) :
    coalitionAuc (Pi.single j W) p q = (1 + (p j : ℝ) - (q j : ℝ)) / 2 := by
  rw [coalitionAuc_def, scoreLawGivenAttack_single, scoreLawGivenPeace_single,
    distributionalAuc_def, integral_prod _ (integrable_rocIndicator _ _)]
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, rocIndicator x y ∂Ber(W, (0 : ℝ), q j) =
        (q j : ℝ) * rocIndicator x W + (1 - (q j : ℝ)) * rocIndicator x 0 := fun x ↦ by
    rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
  simp_rw [hinner]
  rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul,
    rocIndicator_self W, rocIndicator_of_lt hW, rocIndicator_of_gt hW, rocIndicator_self 0]
  ring

/-- A dictatorial scheme `Pi.single j W` (`0 < W`) beats random guessing (`1 / 2 < coalitionAuc`)
if and only if member `j` has strictly higher attack probability than false-alarm probability. -/
theorem one_half_lt_coalitionAuc_single_iff [DecidableEq ι] (j : ι) {W : ℝ} (hW : 0 < W)
    (p q : ι → unitInterval) :
    1 / 2 < coalitionAuc (Pi.single j W) p q ↔ (q j : ℝ) < (p j : ℝ) := by
  rw [coalitionAuc_single j hW p q]
  constructor <;> intro h <;> linarith

/-- Lower bound on `coalitionAuc` from any single ROC point `(F(τ), R(τ))`:
`R(τ) * (1 - F(τ)) ≤ coalitionAuc w p q`. -/
theorem retaliationProb_mul_one_sub_escalationRisk_le_coalitionAuc
    (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    retaliationProb w p τ * (1 - escalationRisk w q τ) ≤ coalitionAuc w p q := by
  let P₁ := scoreLawGivenAttack w p
  let P₀ := scoreLawGivenPeace w q
  have hcompl : 1 - escalationRisk w q τ = P₀.real (Set.Iio τ) := by
    rw [escalationRisk_eq_scoreLaw_Ici, ← Set.compl_Ici, measureReal_compl measurableSet_Ici]
    simp [P₀]
  have hprod :
      retaliationProb w p τ * (1 - escalationRisk w q τ) =
        (P₁.prod P₀).real (Set.Ici τ ×ˢ Set.Iio τ) := by
    rw [retaliationProb_eq_scoreLaw_Ici, hcompl, measureReal_def, measureReal_def, measureReal_def,
      Measure.prod_prod, ENNReal.toReal_mul]
  have hrect_meas : MeasurableSet (Set.Ici τ ×ˢ Set.Iio τ) :=
    measurableSet_Ici.prod measurableSet_Iio
  have hint_ind : Integrable
      ((Set.Ici τ ×ˢ Set.Iio τ).indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (P₁.prod P₀) :=
    (integrable_const (1 : ℝ)).indicator hrect_meas
  have hind_eq :
      (P₁.prod P₀).real (Set.Ici τ ×ˢ Set.Iio τ) =
        ∫ r : ℝ × ℝ, (Set.Ici τ ×ˢ Set.Iio τ).indicator (fun _ ↦ (1 : ℝ)) r ∂(P₁.prod P₀) := by
    rw [integral_indicator_const _ hrect_meas, smul_eq_mul, mul_one]
  rw [hprod, hind_eq, coalitionAuc_def, distributionalAuc_def]
  refine integral_mono hint_ind (integrable_rocIndicator P₁ P₀) fun r ↦ ?_
  by_cases hr : r ∈ Set.Ici τ ×ˢ Set.Iio τ
  · rw [Set.indicator_of_mem hr, rocIndicator_of_lt (lt_of_lt_of_le hr.2 hr.1)]
  · rw [Set.indicator_of_notMem hr]
    exact rocIndicator_nonneg r.1 r.2

end CoalitionAucAndTrapezoid

/-! ### Youden's J statistic -/

section YoudenJ

variable {ι : Type*} [Fintype ι]

/-- Youden's `J` statistic `J(τ) = R(τ) - F(τ)` for weighted score `w` at threshold `τ`. -/
def youdenJ (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) : ℝ :=
  retaliationProb w p τ - escalationRisk w q τ

/-- Unfolding formula for `youdenJ`. -/
theorem youdenJ_def (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    youdenJ w p q τ = retaliationProb w p τ - escalationRisk w q τ :=
  rfl

/-- `youdenJ` takes values in `[-1, 1]`. -/
theorem youdenJ_mem_Icc (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    youdenJ w p q τ ∈ Set.Icc (-1) 1 := by
  have hR := retaliationProb_mem_Icc w p τ
  have hF := escalationRisk_mem_Icc w q τ
  rw [youdenJ_def]
  exact ⟨by linarith [hR.1, hF.2], by linarith [hR.2, hF.1]⟩

/-- When `p = q`, Youden's `J` vanishes at every threshold `τ`. -/
@[simp]
theorem youdenJ_eq_zero_of_eq (w : ι → ℝ) (p : ι → unitInterval) (τ : ℝ) :
    youdenJ w p p τ = 0 := by
  rw [youdenJ_def, retaliationProb_def, escalationRisk_def, lawGivenPeace_def, ← lawGivenAttack_def,
    sub_self]

/-- For nonnegative weights `w` and nonpositive threshold `τ ≤ 0`, `youdenJ w p q τ = 0`. -/
theorem youdenJ_eq_zero_of_nonpos {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p q : ι → unitInterval)
    {τ : ℝ} (hτ : τ ≤ 0) :
    youdenJ w p q τ = 0 := by
  rw [youdenJ_def, retaliationProb_eq_one_of_nonpos hw p hτ,
    escalationRisk_eq_one_of_nonpos hw q hτ, sub_self]

/-- When threshold `τ` strictly exceeds `∑ i, max (w i) 0`, `youdenJ w p q τ = 0`. -/
theorem youdenJ_eq_zero_of_sum_lt (w : ι → ℝ) (p q : ι → unitInterval) {τ : ℝ}
    (hτ : ∑ i, max (w i) 0 < τ) :
    youdenJ w p q τ = 0 := by
  rw [youdenJ_def, retaliationProb_eq_zero_of_sum_lt w p hτ,
    escalationRisk_eq_zero_of_sum_lt w q hτ, sub_self]

/-- Exact Poisson-binomial subset-weight expansion of `youdenJ w p q τ`. -/
theorem youdenJ_eq_sum_poissonBinomialWeight (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    youdenJ w p q τ =
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ τ ≤ ∑ i ∈ s, w i),
        ((TauCeti.Probability.poissonBinomialWeight p s : ℝ) -
          (TauCeti.Probability.poissonBinomialWeight q s : ℝ)) := by
  classical
  rw [youdenJ_def, retaliationProb_eq_sum_poissonBinomialWeight,
    escalationRisk_eq_sum_poissonBinomialWeight, ← Finset.sum_sub_distrib]

/-- `youdenJ w p q τ` depends only on the acceptance set `{s : Finset ι | τ ≤ ∑ i ∈ s, w i}`. -/
theorem youdenJ_eq_const_between_scores (w : ι → ℝ) (p q : ι → unitInterval) {τ₁ τ₂ : ℝ}
    (h : {s : Finset ι | τ₁ ≤ ∑ i ∈ s, w i} = {s : Finset ι | τ₂ ≤ ∑ i ∈ s, w i}) :
    youdenJ w p q τ₁ = youdenJ w p q τ₂ := by
  classical
  have hfilt :
      Finset.univ.filter (fun s : Finset ι ↦ τ₁ ≤ ∑ i ∈ s, w i) =
        Finset.univ.filter (fun s : Finset ι ↦ τ₂ ≤ ∑ i ∈ s, w i) := by
    ext s
    simpa using Set.ext_iff.mp h s
  rw [youdenJ_eq_sum_poissonBinomialWeight, youdenJ_eq_sum_poissonBinomialWeight, hfilt]

/-- Global maximum of Youden's `J` statistic across all thresholds `τ : ℝ`. -/
def youdenJMax (w : ι → ℝ) (p q : ι → unitInterval) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty
    fun s : Finset ι ↦ youdenJ w p q (∑ i ∈ s, w i))

/-- Unfolding formula for `youdenJMax`. -/
theorem youdenJMax_def (w : ι → ℝ) (p q : ι → unitInterval) :
    youdenJMax w p q =
      max 0 (Finset.univ.sup' Finset.univ_nonempty
        fun s : Finset ι ↦ youdenJ w p q (∑ i ∈ s, w i)) :=
  rfl

/-- Every threshold value `youdenJ w p q τ` is bounded above by `youdenJMax w p q`. -/
theorem youdenJ_le_youdenJMax (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    youdenJ w p q τ ≤ youdenJMax w p q := by
  classical
  let Sτ : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι ↦ τ ≤ ∑ i ∈ s, w i
  by_cases hSτ : Sτ.Nonempty
  · let A : Finset ℝ := Sτ.image fun s : Finset ι ↦ ∑ i ∈ s, w i
    have hA : A.Nonempty := hSτ.image _
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem A hA)
    have hs₀_τ : τ ≤ ∑ i ∈ s₀, w i := (Finset.mem_filter.mp hs₀_mem).2
    have hset :
        {s : Finset ι | τ ≤ ∑ i ∈ s, w i} = {s : Finset ι | ∑ i ∈ s₀, w i ≤ ∑ i ∈ s, w i} := by
      ext s
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hs
        have hmemA : ∑ i ∈ s, w i ∈ A :=
          Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩, rfl⟩
        rw [hs₀_eq]
        exact A.min'_le _ hmemA
      · intro hs
        exact hs₀_τ.trans hs
    rw [youdenJ_eq_const_between_scores w p q hset, youdenJMax_def]
    exact le_max_of_le_right
      (Finset.le_sup' (fun s : Finset ι ↦ youdenJ w p q (∑ i ∈ s, w i)) (Finset.mem_univ s₀))
  · rw [Finset.not_nonempty_iff_eq_empty] at hSτ
    have hJ0 : youdenJ w p q τ = 0 := by
      rw [youdenJ_eq_sum_poissonBinomialWeight]
      have hSτ' : Finset.univ.filter (fun s : Finset ι ↦ τ ≤ ∑ i ∈ s, w i) = ∅ := hSτ
      rw [hSτ', Finset.sum_empty]
    rw [hJ0, youdenJMax_def]
    exact le_max_left _ _

/-- `youdenJMax w p q` is attained at some threshold `τStar : ℝ`. -/
theorem exists_youdenJ_eq_youdenJMax (w : ι → ℝ) (p q : ι → unitInterval) :
    ∃ τStar : ℝ, youdenJ w p q τStar = youdenJMax w p q := by
  let supVal := Finset.univ.sup' Finset.univ_nonempty
    fun s : Finset ι ↦ youdenJ w p q (∑ i ∈ s, w i)
  by_cases h0 : 0 ≤ supVal
  · obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun s : Finset ι ↦ youdenJ w p q (∑ i ∈ s, w i))
    refine ⟨∑ i ∈ s₀, w i, ?_⟩
    rw [youdenJMax_def, max_eq_right h0, ← hs₀]
  · refine ⟨∑ i, max (w i) 0 + 1, ?_⟩
    rw [youdenJ_eq_zero_of_sum_lt w p q (by linarith), youdenJMax_def,
      max_eq_left (le_of_not_ge h0)]

/-- Existence of a globally optimal threshold `τStar : ℝ` maximizing Youden's `J` statistic. -/
theorem exists_isMax_youdenJ (w : ι → ℝ) (p q : ι → unitInterval) :
    ∃ τStar : ℝ, ∀ τ : ℝ, youdenJ w p q τ ≤ youdenJ w p q τStar := by
  obtain ⟨τStar, hτStar⟩ := exists_youdenJ_eq_youdenJMax w p q
  exact ⟨τStar, fun τ ↦ (youdenJ_le_youdenJMax w p q τ).trans_eq hτStar.symm⟩

/-- For nonnegative weights `w`, `youdenJMax` simplifies to the finite supremum over subset
scores `∑ i ∈ s, w i`. -/
theorem youdenJMax_of_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p q : ι → unitInterval) :
    youdenJMax w p q =
      Finset.univ.sup' Finset.univ_nonempty fun s : Finset ι ↦ youdenJ w p q (∑ i ∈ s, w i) := by
  have h0 : youdenJ w p q (∑ i ∈ (∅ : Finset ι), w i) = 0 := by
    rw [Finset.sum_empty]
    exact youdenJ_eq_zero_of_nonpos hw p q le_rfl
  have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      fun s : Finset ι ↦ youdenJ w p q (∑ i ∈ s, w i) := by
    rw [← h0]
    exact Finset.le_sup' (fun s : Finset ι ↦ youdenJ w p q (∑ i ∈ s, w i)) (Finset.mem_univ ∅)
  rw [youdenJMax_def, max_eq_right hnonneg]

/-- Under dictatorial weights `Pi.single j W`, for any `τ ∈ Set.Ioc 0 W`,
`retaliationProb (Pi.single j W) p τ = p j`. -/
theorem retaliationProb_single_of_mem_Ioc [DecidableEq ι] (j : ι) (W : ℝ)
    (p : ι → unitInterval) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 W) :
    retaliationProb (Pi.single j W) p τ = (p j : ℝ) := by
  rw [retaliationProb_eq_scoreLaw_Ici, scoreLawGivenAttack_single]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem (p j) measurableSet_Ici hτ.2
    (not_le_of_gt hτ.1)

/-- Under dictatorial weights `Pi.single j W` (`0 < W`), for any `τ > W`,
`retaliationProb (Pi.single j W) p τ = 0`. -/
theorem retaliationProb_single_of_gt [DecidableEq ι] (j : ι) {W : ℝ} (hW : 0 < W)
    (p : ι → unitInterval) {τ : ℝ} (hτ : W < τ) :
    retaliationProb (Pi.single j W) p τ = 0 := by
  rw [retaliationProb_eq_scoreLaw_Ici, scoreLawGivenAttack_single]
  exact bernoulliMeasure_real_apply_of_notMem_of_notMem (p j) measurableSet_Ici
    (not_le_of_gt hτ) (not_le_of_gt (hW.trans hτ))

/-- Under dictatorial weights `Pi.single j W`, for any `τ ∈ Set.Ioc 0 W`,
`escalationRisk (Pi.single j W) q τ = q j`. -/
theorem escalationRisk_single_of_mem_Ioc [DecidableEq ι] (j : ι) (W : ℝ)
    (q : ι → unitInterval) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 W) :
    escalationRisk (Pi.single j W) q τ = (q j : ℝ) :=
  retaliationProb_single_of_mem_Ioc j W q hτ

/-- Under dictatorial weights `Pi.single j W` (`0 < W`), Youden's `J` equals `p j - q j` on
`Set.Ioc 0 W`, and when `q j ≤ p j` this value is the global maximum `youdenJMax`. -/
theorem youdenJ_single [DecidableEq ι] (j : ι) {W : ℝ} (hW : 0 < W)
    (p q : ι → unitInterval) (hqp : (q j : ℝ) ≤ (p j : ℝ)) :
    youdenJMax (Pi.single j W) p q = (p j : ℝ) - (q j : ℝ) ∧
      ∀ τ ∈ Set.Ioc 0 W, youdenJ (Pi.single j W) p q τ = (p j : ℝ) - (q j : ℝ) := by
  have hIoc : ∀ τ ∈ Set.Ioc 0 W, youdenJ (Pi.single j W) p q τ = (p j : ℝ) - (q j : ℝ) := by
    intro τ hτ
    rw [youdenJ_def, retaliationProb_single_of_mem_Ioc j W p hτ,
      escalationRisk_single_of_mem_Ioc j W q hτ]
  refine ⟨?_, hIoc⟩
  have hw_nonneg : ∀ i, (0 : ℝ) ≤ (Pi.single j W : ι → ℝ) i := fun i ↦ by
    rw [Pi.single_apply]
    split_ifs
    · exact hW.le
    · exact le_rfl
  rw [youdenJMax_of_nonneg hw_nonneg p q]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun s _ ↦ ?_
    by_cases hj : j ∈ s
    · have hsum : ∑ i ∈ s, Pi.single j W i = W := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij]
        · exact fun hns ↦ absurd hj hns
      rw [hsum, hIoc W ⟨hW, le_rfl⟩]
    · have hsum : ∑ i ∈ s, Pi.single j W i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [Pi.single_eq_of_ne hij]
      rw [hsum, youdenJ_eq_zero_of_nonpos hw_nonneg p q le_rfl]
      exact sub_nonneg.mpr hqp
  · have hsum : ∑ i ∈ ({j} : Finset ι), (Pi.single j W : ι → ℝ) i = W := by simp
    have hle := Finset.le_sup' (fun s : Finset ι ↦ youdenJ (Pi.single j W) p q
      (∑ i ∈ s, (Pi.single j W : ι → ℝ) i)) (Finset.mem_univ ({j} : Finset ι))
    rwa [hsum, hIoc W ⟨hW, le_rfl⟩] at hle

end YoudenJ

/-! ### Condorcet's Jury Theorem for majority-rule deterrence -/

section CondorcetJuryTheorem

private lemma retaliationProb_majority_eq_lawGivenAttack_majorityRule
    {n : ℕ} (p : Fin n → unitInterval) :
    retaliationProb (fun _ ↦ 1) p ((n : ℝ) / 2 + 1 / 2) =
      (lawGivenAttack p).real {v | majorityRule n v = 1} := by
  rw [retaliationProb_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, ← weightedThresholdRule_eq_one_iff,
    ← majorityRule_eq_weightedThresholdRule]

private lemma escalationRisk_majority_eq_lawGivenPeace_majorityRule
    {n : ℕ} (q : Fin n → unitInterval) :
    escalationRisk (fun _ ↦ 1) q ((n : ℝ) / 2 + 1 / 2) =
      (lawGivenPeace q).real {v | majorityRule n v = 1} :=
  retaliationProb_majority_eq_lawGivenAttack_majorityRule q

private lemma ae_mem_Icc_cast_eval_lawGivenAttack {n : ℕ} (p : Fin n → unitInterval)
    (i : Fin n) :
    ∀ᵐ v ∂lawGivenAttack p, (v i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hbin : lawGivenAttack p {v : Fin n → ℕ | ∀ k, v k = 0 ∨ v k = 1} = 1 :=
    lawGivenAttack_binary_support p
  have hpi : {v : Fin n → ℕ | ∀ k, v k = 0 ∨ v k = 1} =
      Set.pi Set.univ (fun _ : Fin n ↦ ({0, 1} : Set ℕ)) := by
    ext v
    simp
  have hmeas : MeasurableSet {v : Fin n → ℕ | ∀ k, v k = 0 ∨ v k = 1} := by
    rw [hpi]
    exact MeasurableSet.univ_pi fun _ ↦ .of_discrete
  have hcompl : lawGivenAttack p {v : Fin n → ℕ | ∀ k, v k = 0 ∨ v k = 1}ᶜ = 0 := by
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, hbin, tsub_self]
  have hae : ∀ᵐ v ∂lawGivenAttack p, ∀ k, v k = 0 ∨ v k = 1 := by
    rw [ae_iff]
    exact hcompl
  filter_upwards [hae] with v hv
  rcases hv i with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma hasSubgaussianMGF_cast_eval_sub_lawGivenAttack {n : ℕ} (p : Fin n → unitInterval)
    (i : Fin n) :
    HasSubgaussianMGF (fun v : Fin n → ℕ ↦ (v i : ℝ) - (p i : ℝ)) (1 / 4 : ℝ≥0)
      (lawGivenAttack p) := by
  have hlaw : HasLaw (fun v : Fin n → ℕ ↦ (v i : ℝ)) Ber((1 : ℝ), 0, p i) (lawGivenAttack p) := by
    rw [lawGivenAttack_def]
    exact TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure p i
  have hint : (lawGivenAttack p)[fun v : Fin n → ℕ ↦ (v i : ℝ)] = (p i : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hlaw
  have hmeas : AEMeasurable (fun v : Fin n → ℕ ↦ (v i : ℝ)) (lawGivenAttack p) :=
    (Measurable.of_discrete.comp (measurable_pi_apply i)).aemeasurable
  have hsg := hasSubgaussianMGF_of_mem_Icc hmeas (ae_mem_Icc_cast_eval_lawGivenAttack p i)
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext
    norm_num
  rw [hint, hc] at hsg
  exact hsg

/-- **Condorcet Jury Theorem (Upper Tail / False-Alarm Decay)**: if every member has false-alarm
probability `q i ≤ 1 / 2 - δ` (`0 ≤ δ`), the majority-rule escalation risk decays at most
exponentially as `exp (-2 * n * δ ^ 2)`. -/
theorem escalationRisk_majority_le_exp {n : ℕ} (q : Fin n → unitInterval) {δ : ℝ} (hδ : 0 ≤ δ)
    (hq : ∀ i, (q i : ℝ) ≤ 1 / 2 - δ) :
    escalationRisk (fun _ ↦ 1) q ((n : ℝ) / 2 + 1 / 2) ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  let μ := lawGivenPeace q
  let X : Fin n → (Fin n → ℕ) → ℝ := fun i v ↦ (v i : ℝ) - (q i : ℝ)
  have hindep : iIndepFun X μ :=
    (iIndepFun_eval_lawGivenPeace q).comp (fun i k ↦ (k : ℝ) - (q i : ℝ))
      (fun _ ↦ Measurable.of_discrete)
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (X i) (1 / 4 : ℝ≥0) μ := fun i _ ↦
    hasSubgaussianMGF_cast_eval_sub_lawGivenAttack q i
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG
    (mul_nonneg (Nat.cast_nonneg n) hδ)
  have hsub : {v : Fin n → ℕ | (n : ℝ) / 2 + 1 / 2 ≤ weightedScore (fun _ ↦ 1) v} ⊆
      {v : Fin n → ℕ | (n : ℝ) * δ ≤ ∑ i : Fin n, X i v} := by
    intro v hv
    rw [Set.mem_ofPred_eq, weightedScore_const_one] at hv
    rw [Set.mem_ofPred_eq]
    have hsumq : ∑ i : Fin n, (q i : ℝ) ≤ (n : ℝ) * (1 / 2 - δ) := by
      calc
        ∑ i : Fin n, (q i : ℝ) ≤ ∑ _i : Fin n, (1 / 2 - δ) :=
          Finset.sum_le_sum fun i _ ↦ hq i
        _ = (n : ℝ) * (1 / 2 - δ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsumX : ∑ i : Fin n, X i v = (∑ i : Fin n, (v i : ℝ)) - ∑ i : Fin n, (q i : ℝ) := by
      simp [X, Finset.sum_sub_distrib]
    rw [hsumX]
    linarith
  have hexp :
      -((n : ℝ) * δ) ^ 2 /
          (2 * ((∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) =
        -2 * (n : ℝ) * δ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    have hq4 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [hq4]
    by_cases hn : n = 0
    · simp [hn]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
      ring
  rw [escalationRisk_def]
  calc
    μ.real {v | (n : ℝ) / 2 + 1 / 2 ≤ weightedScore (fun _ ↦ 1) v}
        ≤ μ.real {v | (n : ℝ) * δ ≤ ∑ i : Fin n, X i v} := measureReal_mono hsub
    _ ≤ Real.exp
          (-((n : ℝ) * δ) ^ 2 /
            (2 * ((∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ))) := hhoeff
    _ = Real.exp (-2 * (n : ℝ) * δ ^ 2) := by rw [hexp]

/-- **Condorcet Jury Theorem (Majority-Rule Escalation Risk Bound)**: restated directly on
`{v | majorityRule n v = 1}`. -/
theorem lawGivenPeace_majorityRule_le_exp {n : ℕ} (q : Fin n → unitInterval) {δ : ℝ} (hδ : 0 ≤ δ)
    (hq : ∀ i, (q i : ℝ) ≤ 1 / 2 - δ) :
    (lawGivenPeace q).real {v | majorityRule n v = 1} ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  rw [← escalationRisk_majority_eq_lawGivenPeace_majorityRule]
  exact escalationRisk_majority_le_exp q hδ hq

/-- **Condorcet Jury Theorem (Lower Tail / Credibility Convergence)**: if every member has
attack-detection probability `1 / 2 + δ ≤ p i` (`0 ≤ δ`), the majority-rule retaliation
credibility is at least `1 - exp (-2 * n * δ ^ 2)`. -/
theorem one_sub_exp_le_retaliationProb_majority {n : ℕ} (p : Fin n → unitInterval) {δ : ℝ}
    (hδ : 0 ≤ δ) (hp : ∀ i, 1 / 2 + δ ≤ (p i : ℝ)) :
    1 - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤
      retaliationProb (fun _ ↦ 1) p ((n : ℝ) / 2 + 1 / 2) := by
  let μ := lawGivenAttack p
  let Y : Fin n → (Fin n → ℕ) → ℝ := fun i v ↦ (p i : ℝ) - (v i : ℝ)
  have hindep : iIndepFun Y μ :=
    (iIndepFun_eval_lawGivenAttack p).comp (fun i k ↦ (p i : ℝ) - (k : ℝ))
      (fun _ ↦ Measurable.of_discrete)
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0) μ := fun i _ ↦ by
    have hneg := (hasSubgaussianMGF_cast_eval_sub_lawGivenAttack p i).neg
    convert hneg using 1
    ext v
    simp [Y]
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG
    (mul_nonneg (Nat.cast_nonneg n) hδ)
  let E : Set (Fin n → ℕ) := {v | (n : ℝ) / 2 + 1 / 2 ≤ weightedScore (fun _ ↦ 1) v}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_weightedScore _)
  have hcompl_sub : Eᶜ ⊆ {v : Fin n → ℕ | (n : ℝ) * δ ≤ ∑ i : Fin n, Y i v} := by
    intro v hv
    have hv' : weightedScore (fun _ ↦ 1) v < (n : ℝ) / 2 + 1 / 2 := by
      simpa [E] using hv
    have hv_nat : ∑ i : Fin n, v i ≤ n / 2 := by
      have hv_cast : ((∑ i : Fin n, v i : ℕ) : ℝ) < (n : ℝ) / 2 + 1 / 2 := by
        simpa [weightedScore_const_one_eq_natCast] using hv'
      have hv_two : (2 : ℝ) * ((∑ i : Fin n, v i : ℕ) : ℝ) < (n : ℝ) + 1 := by linarith
      have hv_nat2 : 2 * ∑ i : Fin n, v i < n + 1 := by exact_mod_cast hv_two
      omega
    have hv_le : ∑ i : Fin n, (v i : ℝ) ≤ (n : ℝ) / 2 := by
      have hv_nat2 : ((2 * ∑ i : Fin n, v i : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 2 * ∑ i : Fin n, v i ≤ n)
      have hv_real2 : (2 : ℝ) * (∑ i : Fin n, (v i : ℝ)) ≤ (n : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_sum] using hv_nat2
      linarith
    have hsump : (n : ℝ) * (1 / 2 + δ) ≤ ∑ i : Fin n, (p i : ℝ) := by
      calc
        (n : ℝ) * (1 / 2 + δ) = ∑ _i : Fin n, (1 / 2 + δ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, (p i : ℝ) := Finset.sum_le_sum fun i _ ↦ hp i
    have hsumY : ∑ i : Fin n, Y i v = (∑ i : Fin n, (p i : ℝ)) - ∑ i : Fin n, (v i : ℝ) := by
      simp [Y, Finset.sum_sub_distrib]
    rw [Set.mem_ofPred_eq, hsumY]
    linarith
  have hexp :
      -((n : ℝ) * δ) ^ 2 /
          (2 * ((∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) =
        -2 * (n : ℝ) * δ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    have hq4 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [hq4]
    by_cases hn : n = 0
    · simp [hn]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
      ring
  have hcompl_le : μ.real Eᶜ ≤ Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    calc
      μ.real Eᶜ ≤ μ.real {v | (n : ℝ) * δ ≤ ∑ i : Fin n, Y i v} := measureReal_mono hcompl_sub
      _ ≤ Real.exp
            (-((n : ℝ) * δ) ^ 2 /
              (2 * ((∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ))) := hhoeff
      _ = Real.exp (-2 * (n : ℝ) * δ ^ 2) := by rw [hexp]
  have hcomp_eq : 1 - μ.real E = μ.real Eᶜ := by
    rw [measureReal_compl hE_meas]
    simp [μ]
  rw [retaliationProb_def]
  change 1 - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤ μ.real E
  linarith

/-- **Condorcet Jury Theorem (Majority-Rule Credibility Bound)**: restated directly on
`{v | majorityRule n v = 1}`. -/
theorem one_sub_exp_le_lawGivenAttack_majorityRule {n : ℕ} (p : Fin n → unitInterval) {δ : ℝ}
    (hδ : 0 ≤ δ) (hp : ∀ i, 1 / 2 + δ ≤ (p i : ℝ)) :
    1 - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤
      (lawGivenAttack p).real {v | majorityRule n v = 1} := by
  rw [← retaliationProb_majority_eq_lawGivenAttack_majorityRule]
  exact one_sub_exp_le_retaliationProb_majority p hδ hp

private lemma tendsto_exp_neg_two_mul_sq {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-2 * (n : ℝ) * δ ^ 2)) atTop (nhds 0) := by
  have hc : 0 < 2 * δ ^ 2 := by positivity
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * δ ^ 2)) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hc tendsto_natCast_atTop_atTop
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  refine h.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1
  ring

/-- Asymptotic Condorcet limit for majority-rule retaliation credibility (`→ 1`). -/
theorem tendsto_retaliationProb_majority_one {δ : ℝ} (hδ : 0 < δ)
    (p : (n : ℕ) → Fin n → unitInterval) (hp : ∀ n i, 1 / 2 + δ ≤ (p n i : ℝ)) :
    Tendsto (fun n : ℕ ↦ retaliationProb (fun _ ↦ 1) (p n) ((n : ℝ) / 2 + 1 / 2))
      atTop (nhds 1) := by
  have hlow :
      Tendsto (fun n : ℕ ↦ 1 - Real.exp (-2 * (n : ℝ) * δ ^ 2)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_exp_neg_two_mul_sq hδ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n ↦ one_sub_exp_le_retaliationProb_majority (p n) hδ.le (hp n))
    (fun _ ↦ (retaliationProb_mem_Icc _ _ _).2)

/-- Asymptotic Condorcet limit for majority-rule escalation risk (`→ 0`). -/
theorem tendsto_escalationRisk_majority_zero {δ : ℝ} (hδ : 0 < δ)
    (q : (n : ℕ) → Fin n → unitInterval) (hq : ∀ n i, (q n i : ℝ) ≤ 1 / 2 - δ) :
    Tendsto (fun n : ℕ ↦ escalationRisk (fun _ ↦ 1) (q n) ((n : ℝ) / 2 + 1 / 2))
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_exp_neg_two_mul_sq hδ)
    (fun _ ↦ (escalationRisk_mem_Icc _ _ _).1)
    (fun n ↦ escalationRisk_majority_le_exp (q n) hδ.le (hq n))

/-- Asymptotic Condorcet limit for majority-rule Youden's `J` statistic (`→ 1`). -/
theorem tendsto_youdenJ_majority_one {δ : ℝ} (hδ : 0 < δ)
    (p q : (n : ℕ) → Fin n → unitInterval)
    (hp : ∀ n i, 1 / 2 + δ ≤ (p n i : ℝ)) (hq : ∀ n i, (q n i : ℝ) ≤ 1 / 2 - δ) :
    Tendsto (fun n : ℕ ↦ youdenJ (fun _ ↦ 1) (p n) (q n) ((n : ℝ) / 2 + 1 / 2))
      atTop (nhds 1) := by
  simpa only [youdenJ_def, sub_zero] using
    (tendsto_retaliationProb_majority_one hδ p hp).sub
      (tendsto_escalationRisk_majority_zero hδ q hq)

/-- Asymptotic Condorcet limit for the global supremum `youdenJMax` under equal weights (`→ 1`). -/
theorem tendsto_youdenJMax_majority_one {δ : ℝ} (hδ : 0 < δ)
    (p q : (n : ℕ) → Fin n → unitInterval)
    (hp : ∀ n i, 1 / 2 + δ ≤ (p n i : ℝ)) (hq : ∀ n i, (q n i : ℝ) ≤ 1 / 2 - δ) :
    Tendsto (fun n : ℕ ↦ youdenJMax (fun _ : Fin n ↦ 1) (p n) (q n)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_youdenJ_majority_one hδ p q hp hq) tendsto_const_nhds ?_ ?_
  · intro n
    exact youdenJ_le_youdenJMax _ _ _ _
  · intro n
    obtain ⟨τStar, hτStar⟩ := exists_youdenJ_eq_youdenJMax (fun _ : Fin n ↦ (1 : ℝ)) (p n) (q n)
    dsimp only
    rw [← hτStar]
    exact (youdenJ_mem_Icc _ _ _ _).2

/-- Asymptotic Condorcet limit for equal-weight coalition AUC (`→ 1`). -/
theorem tendsto_coalitionAuc_majority_one {δ : ℝ} (hδ : 0 < δ)
    (p q : (n : ℕ) → Fin n → unitInterval)
    (hp : ∀ n i, 1 / 2 + δ ≤ (p n i : ℝ)) (hq : ∀ n i, (q n i : ℝ) ≤ 1 / 2 - δ) :
    Tendsto (fun n : ℕ ↦ coalitionAuc (fun _ : Fin n ↦ 1) (p n) (q n)) atTop (nhds 1) := by
  have hlow :
      Tendsto (fun n : ℕ ↦
        retaliationProb (fun _ : Fin n ↦ 1) (p n) ((n : ℝ) / 2 + 1 / 2) *
          (1 - escalationRisk (fun _ : Fin n ↦ 1) (q n) ((n : ℝ) / 2 + 1 / 2)))
        atTop (nhds 1) := by
    simpa using (tendsto_retaliationProb_majority_one hδ p hp).mul
      (tendsto_const_nhds.sub (tendsto_escalationRisk_majority_zero hδ q hq))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n ↦ retaliationProb_mul_one_sub_escalationRisk_le_coalitionAuc _ _ _ _)
    (fun n ↦ coalitionAuc_le_one _ _ _)

end CondorcetJuryTheorem

end

end

end Papers.arxiv_2604_08482
