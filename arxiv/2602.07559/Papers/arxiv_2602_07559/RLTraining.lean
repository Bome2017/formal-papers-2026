module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaleem Ullah Qasim, Jiashu Zhang, Hao Li,
   Muhammad Kafeel Shaheen, "VERIFY-RL: Verifiable Recursive Decomposition for Reinforcement
   Learning in Mathematical Reasoning", arXiv:2602.07559 (v1), https://arxiv.org/abs/2602.07559.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07559.Curriculum
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# GRPO Policy Optimization, Rule-Based Rewards, and Evaluation Metrics

This module formalizes the Group Relative Policy Optimization (GRPO) advantage estimator and
KL-regularized clipped surrogate objective (`sec:training`), the rule-based base and extended
reward functions (`sec:reward`), the evaluation metrics `Acc_k` and `Δ_k` (`sec:experiments`),
and an end-to-end verified curriculum + RL training witness for `arXiv:2602.07559v1`
(`VerifyRL.tex`).

## Main declarations

- `accuracyReward`, `formatReward`, `baseReward`, `extendedReward`, `symbolicAccuracyReward`:
  rule-based accuracy and format rewards (`R_base = r_acc + r_fmt`, maximum `1.1`) and
  decomposition-aware extended rewards (`sec:reward`).
- `groupMean`, `groupVariance`, `groupStd`, `grpoAdvantage`: group-relative advantage
  normalization (`sec:training`), proving variance nonnegativity, strict denominator positivity,
  zero-sum centering (`∑ i, grpoAdvantage rewards eps i = 0`), vanishing on constant rewards,
  strict order preservation, and shift invariance.
- `importanceRatio`, `clipRatio`, `grpoSurrogateTerm`, `grpoProblemObjective`,
  `grpoCurriculumObjective`: clipped policy ratio and KL-regularized GRPO objective formulated
  on canonical `PMF` policies and `InformationTheory.klDiv`, with piecewise clipping identities
  and on-policy vanishing (`InformationTheory.klDiv_self`).
- `levelAccuracy`, `relativeImprovement`: difficulty-level accuracy `Acc_k` and percentage
  relative gain `Δ_k` (`sec:experiments`).
- `verifyRL_end_to_end_witness`: end-to-end theorem connecting recursive decomposition of
  `sin(cos(tan(x^2)))` (`D_4`), topological curriculum construction (`D_1 → D_2 → D_3 → D_4`),
  base reward bounds, and GRPO advantage centering.

## Source correspondence

- Section 3.4.2 (`sec:training`, Policy Optimization): `groupMean`, `groupVariance`, `groupStd`,
  `grpoAdvantage`, `importanceRatio`, `clipRatio`, `grpoSurrogateTerm`, `grpoProblemObjective`,
  `grpoCurriculumObjective`.
- Section 3.5 (`sec:reward`, Reward Function): `accuracyReward`, `formatReward`, `baseReward`,
  `extendedReward`, `symbolicAccuracyReward`.
- Section 4.1.3 (`sec:experiments`, Evaluation Metrics): `levelAccuracy`, `relativeImprovement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_07559

/-! ## Rule-Based Reward Functions (Section 3.5) -/

/-- Accuracy reward component `r_acc ∈ {0, 1}`. -/
def accuracyReward (isCorrect : Bool) : ℝ :=
  if isCorrect then 1 else 0

/-- Format reward component `r_fmt ∈ {0, 0.1}` for `\boxed{}` answer delimiters. -/
noncomputable def formatReward (hasBoxed : Bool) : ℝ :=
  if hasBoxed then (1 / 10 : ℝ) else 0

/-- Base reward `R_base = r_acc + r_fmt` used in all main experiments (`max = 1.1`). -/
noncomputable def baseReward (isCorrect hasBoxed : Bool) : ℝ :=
  accuracyReward isCorrect + formatReward hasBoxed

/-- Equational characterization of `baseReward`. -/
theorem baseReward_def (isCorrect hasBoxed : Bool) :
    baseReward isCorrect hasBoxed =
      (if isCorrect then 1 else 0) + (if hasBoxed then (1 / 10 : ℝ) else 0) :=
  rfl

/-- `baseReward` is always nonnegative. -/
theorem baseReward_nonneg (isCorrect hasBoxed : Bool) :
    0 ≤ baseReward isCorrect hasBoxed := by
  unfold baseReward accuracyReward formatReward
  split_ifs <;> norm_num

/-- `baseReward` is bounded above by `11 / 10` (`1.1`). -/
theorem baseReward_le_max (isCorrect hasBoxed : Bool) :
    baseReward isCorrect hasBoxed ≤ (11 / 10 : ℝ) := by
  unfold baseReward accuracyReward formatReward
  split_ifs <;> norm_num

/-- `baseReward` attains its maximum `11 / 10` if and only if both accuracy and format checks
succeed. -/
theorem baseReward_eq_max_iff (isCorrect hasBoxed : Bool) :
    baseReward isCorrect hasBoxed = (11 / 10 : ℝ) ↔ isCorrect = true ∧ hasBoxed = true := by
  cases isCorrect <;> cases hasBoxed <;>
    simp [baseReward, accuracyReward, formatReward] <;> norm_num

/-- Extended decomposition-aware reward (`sec:reward`) adding rule identification (`+0.2`), child
solution usage (`+0.3`), and intermediate derivation step credit (`+0.1` per step). -/
noncomputable def extendedReward (isCorrect hasBoxed hasRule hasChild : Bool) (validSteps : ℕ) :
    ℝ :=
  baseReward isCorrect hasBoxed +
    (if hasRule then (2 / 10 : ℝ) else 0) +
    (if hasChild then (3 / 10 : ℝ) else 0) +
    (validSteps : ℝ) * (1 / 10 : ℝ)

/-- `extendedReward` is always at least `baseReward`. -/
theorem baseReward_le_extendedReward (isCorrect hasBoxed hasRule hasChild : Bool)
    (validSteps : ℕ) :
    baseReward isCorrect hasBoxed ≤
      extendedReward isCorrect hasBoxed hasRule hasChild validSteps := by
  unfold extendedReward
  have h1 : (0 : ℝ) ≤ if hasRule then (2 / 10 : ℝ) else 0 := by split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ if hasChild then (3 / 10 : ℝ) else 0 := by split_ifs <;> norm_num
  have h3 : (0 : ℝ) ≤ (validSteps : ℝ) * (1 / 10 : ℝ) := by positivity
  linarith

/-- Symbolic accuracy reward comparing a candidate derivative expression against `p.deriv`. -/
noncomputable def symbolicAccuracyReward (p candidate : Expr) : ℝ :=
  @ite _ (candidate = p.deriv) (Classical.propDecidable _) 1 0

/-- Exact symbolic derivative `p.deriv` achieves symbolic accuracy reward `1`. -/
@[simp] theorem symbolicAccuracyReward_self (p : Expr) :
    symbolicAccuracyReward p p.deriv = 1 := by
  unfold symbolicAccuracyReward
  exact ite_eq_left rfl

/-- Semantic accuracy reward (`r_acc ∈ {0, 1}`): awards `1` when `candidate` agrees pointwise
with `p.deriv` on `p.domain` (corresponding to `Simplify(ŷ - σ(p)) = 0` in Section 3.5). -/
noncomputable def semanticAccuracyReward (p candidate : Expr) : ℝ :=
  @ite _ (∀ x ∈ p.domain, candidate.eval x = p.deriv.eval x) (Classical.propDecidable _) 1 0

/-- Exact symbolic equality implies semantic accuracy reward `1`. -/
@[simp] theorem semanticAccuracyReward_self (p : Expr) :
    semanticAccuracyReward p p.deriv = 1 := by
  unfold semanticAccuracyReward
  exact ite_eq_left fun _ _ ↦ rfl

/-- Syntactic accuracy reward never exceeds semantic accuracy reward. -/
theorem symbolicAccuracyReward_le_semanticAccuracyReward (p candidate : Expr) :
    symbolicAccuracyReward p candidate ≤ semanticAccuracyReward p candidate := by
  unfold symbolicAccuracyReward semanticAccuracyReward
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; exact h2 fun x _ ↦ by rw [h1]
  · norm_num
  · exact le_rfl

/-! ## GRPO Group-Relative Advantage Normalization (Section 3.4.2) -/

/-- Empirical group mean `μ_G = (1 / G) ∑_{j=1}^G R(p, y_j)`. -/
noncomputable def groupMean {G : ℕ} (rewards : Fin G → ℝ) : ℝ :=
  (∑ j : Fin G, rewards j) / (G : ℝ)

/-- Empirical group variance `σ_G^2 = (1 / G) ∑_{j=1}^G (R(p, y_j) - μ_G)^2`. -/
noncomputable def groupVariance {G : ℕ} (rewards : Fin G → ℝ) : ℝ :=
  (∑ j : Fin G, (rewards j - groupMean rewards) ^ 2) / (G : ℝ)

/-- Empirical group standard deviation `σ_G = √(σ_G^2)`. -/
noncomputable def groupStd {G : ℕ} (rewards : Fin G → ℝ) : ℝ :=
  Real.sqrt (groupVariance rewards)

/-- Group-normalized GRPO advantage `Â_i = (R(p, y_i) - μ_G) / (σ_G + ε)`. -/
noncomputable def grpoAdvantage {G : ℕ} (rewards : Fin G → ℝ) (eps : ℝ) (i : Fin G) : ℝ :=
  (rewards i - groupMean rewards) / (groupStd rewards + eps)

/-- `groupVariance` is always nonnegative. -/
theorem groupVariance_nonneg {G : ℕ} (rewards : Fin G → ℝ) :
    0 ≤ groupVariance rewards := by
  unfold groupVariance
  refine div_nonneg ?_ (Nat.cast_nonneg G)
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- `groupStd` is always nonnegative. -/
theorem groupStd_nonneg {G : ℕ} (rewards : Fin G → ℝ) :
    0 ≤ groupStd rewards :=
  Real.sqrt_nonneg _

/-- For any `0 < eps`, the GRPO normalization denominator `groupStd rewards + eps` is strictly
positive. -/
theorem groupStd_add_pos {G : ℕ} (rewards : Fin G → ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 < groupStd rewards + eps := by
  have h := groupStd_nonneg rewards
  linarith

/-- Sum of deviations from `groupMean` vanishes whenever `0 < G`. -/
theorem sum_sub_groupMean_eq_zero {G : ℕ} (hG : 0 < G) (rewards : Fin G → ℝ) :
    ∑ i : Fin G, (rewards i - groupMean rewards) = 0 := by
  have hGne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hG)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, groupMean]
  rw [mul_div_cancel₀ _ hGne, sub_self]

/-- **Zero-sum centering of GRPO advantages**: within any nonempty group (`0 < G`), the sum of
group-normalized advantages is `0`. -/
theorem sum_grpoAdvantage_eq_zero {G : ℕ} (hG : 0 < G) (rewards : Fin G → ℝ) (eps : ℝ) :
    ∑ i : Fin G, grpoAdvantage rewards eps i = 0 := by
  unfold grpoAdvantage
  rw [← Finset.sum_div, sum_sub_groupMean_eq_zero hG rewards, zero_div]

/-- When all responses in a group receive the same reward `c`, every GRPO advantage vanishes. -/
theorem grpoAdvantage_eq_zero_of_const {G : ℕ} (hG : 0 < G) (c eps : ℝ) (i : Fin G) :
    grpoAdvantage (fun _ : Fin G ↦ c) eps i = 0 := by
  have hGne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hG)
  unfold grpoAdvantage groupMean
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ c hGne, sub_self, zero_div]

/-- A response receives strictly positive GRPO advantage if and only if its reward exceeds the
group mean (for `0 < eps`). -/
theorem grpoAdvantage_pos_iff {G : ℕ} (rewards : Fin G → ℝ) {eps : ℝ} (heps : 0 < eps)
    (i : Fin G) :
    0 < grpoAdvantage rewards eps i ↔ groupMean rewards < rewards i := by
  unfold grpoAdvantage
  rw [div_pos_iff_of_pos_right (groupStd_add_pos rewards heps), sub_pos]

/-- GRPO advantages preserve strict reward ordering within every group (for `0 < eps`). -/
theorem grpoAdvantage_lt_iff {G : ℕ} (rewards : Fin G → ℝ) {eps : ℝ} (heps : 0 < eps)
    (i j : Fin G) :
    grpoAdvantage rewards eps i < grpoAdvantage rewards eps j ↔ rewards i < rewards j := by
  unfold grpoAdvantage
  rw [div_lt_div_iff_of_pos_right (groupStd_add_pos rewards heps), sub_lt_sub_iff_right]

/-- Adding a constant baseline `c` to every reward in a group leaves `grpoAdvantage` invariant
(for `0 < G`). -/
theorem grpoAdvantage_shift_invariant {G : ℕ} (hG : 0 < G) (rewards : Fin G → ℝ)
    (c eps : ℝ) (i : Fin G) :
    grpoAdvantage (fun j ↦ rewards j + c) eps i = grpoAdvantage rewards eps i := by
  have hGne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hG)
  have hmean : groupMean (fun j ↦ rewards j + c) = groupMean rewards + c := by
    unfold groupMean
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [add_div, mul_div_cancel_left₀ c hGne]
  have hvar : groupVariance (fun j ↦ rewards j + c) = groupVariance rewards := by
    unfold groupVariance
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmean]
    ring
  unfold grpoAdvantage groupStd
  rw [hmean, hvar]
  ring

/-! ## Clipped Surrogate Objective and KL Regularization (Section 3.4.2) -/

/-- Importance sampling ratio `r_i(θ) = π_θ(y_i | p) / π_ref(y_i | p)` between discrete `PMF`
policies. -/
noncomputable def importanceRatio {Response : Type*} (πθ πref : PMF Response)
    (y : Response) : ℝ :=
  (πθ y).toReal / (πref y).toReal

/-- On-policy importance ratio `importanceRatio π π y = 1` for every response `y ∈ π.support`. -/
theorem importanceRatio_self {Response : Type*} (π : PMF Response) {y : Response}
    (hy : y ∈ π.support) :
    importanceRatio π π y = 1 := by
  unfold importanceRatio
  have hne : (π y).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff π y).mp hy, PMF.apply_ne_top π y⟩
  exact div_self hne

/-- Symmetric ratio clipping `clip(r, 1 - ε, 1 + ε)`. -/
def clipRatio (r eps : ℝ) : ℝ :=
  max (1 - eps) (min (1 + eps) r)

/-- Unclipped-vs-clipped token/response surrogate `min(r * Â, clip(r, 1 - ε, 1 + ε) * Â)`. -/
def grpoSurrogateTerm (r adv eps : ℝ) : ℝ :=
  min (r * adv) (clipRatio r eps * adv)

/-- For `0 ≤ eps` and nonnegative advantage `0 ≤ adv`, `grpoSurrogateTerm` clips only from above
at `1 + eps`. -/
theorem grpoSurrogateTerm_of_nonneg {r adv eps : ℝ} (heps : 0 ≤ eps) (hadv : 0 ≤ adv) :
    grpoSurrogateTerm r adv eps = min r (1 + eps) * adv := by
  unfold grpoSurrogateTerm clipRatio
  rcases le_total r (1 + eps) with hle | hge
  · have hmin : min (1 + eps) r = r := min_eq_right hle
    have hmin' : min r (1 + eps) = r := min_eq_left hle
    have hclip : r ≤ max (1 - eps) r := le_max_right _ _
    rw [hmin, hmin', min_eq_left (mul_le_mul_of_nonneg_right hclip hadv)]
  · have hmin : min (1 + eps) r = 1 + eps := min_eq_left hge
    have hmin' : min r (1 + eps) = 1 + eps := min_eq_right hge
    have hclip : max (1 - eps) (1 + eps) = 1 + eps := max_eq_right (by linarith)
    rw [hmin, hmin', hclip, min_eq_right (mul_le_mul_of_nonneg_right hge hadv)]

/-- At the on-policy point `r = 1` with `0 ≤ eps`, `clipRatio 1 eps = 1` and
`grpoSurrogateTerm 1 adv eps = adv`. -/
@[simp] theorem grpoSurrogateTerm_one (adv : ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    grpoSurrogateTerm 1 adv eps = adv := by
  unfold grpoSurrogateTerm clipRatio
  have hmin : min (1 + eps) 1 = 1 := min_eq_right (by linarith)
  have hmax : max (1 - eps) 1 = 1 := max_eq_right (by linarith)
  simp [hmin, hmax]

/-- Single-problem KL-regularized GRPO objective over a group of `G` responses
`ys : Fin G → Response`, using `PMF` policies and `InformationTheory.klDiv` on their induced
measures. -/
noncomputable def grpoProblemObjective {Response : Type*} [MeasurableSpace Response]
    (p : Expr) {G : ℕ} (ys : Fin G → Response) (R : Expr → Response → ℝ)
    (πθ πref : Expr → PMF Response) (eps β : ℝ) : ℝ :=
  (∑ i : Fin G,
    grpoSurrogateTerm
      (importanceRatio (πθ p) (πref p) (ys i))
      (grpoAdvantage (fun j ↦ R p (ys j)) eps i)
      eps) / (G : ℝ) -
    β * (InformationTheory.klDiv (πθ p).toMeasure (πref p).toMeasure).toReal

/-- Curriculum-averaged GRPO objective `L(θ)` across a curriculum `C : List Expr`. -/
noncomputable def grpoCurriculumObjective {Response : Type*} [MeasurableSpace Response]
    (C : List Expr) {G : ℕ} (ys : Expr → Fin G → Response) (R : Expr → Response → ℝ)
    (πθ πref : Expr → PMF Response) (eps β : ℝ) : ℝ :=
  (C.map fun p ↦ grpoProblemObjective p (ys p) R πθ πref eps β).sum / (C.length : ℝ)

/-- When `πθ p = πref p` on a supported group `∀ i, ys i ∈ (πref p).support` (`0 < G`, `0 ≤ eps`),
the KL divergence vanishes by `InformationTheory.klDiv_self` and `grpoProblemObjective` vanishes
by zero-sum centering of GRPO advantages. -/
theorem grpoProblemObjective_eq_zero_of_eq {Response : Type*} [MeasurableSpace Response]
    (p : Expr) {G : ℕ} (hG : 0 < G) (ys : Fin G → Response)
    (πref : Expr → PMF Response) (hsupp : ∀ i : Fin G, ys i ∈ (πref p).support)
    (R : Expr → Response → ℝ) {eps : ℝ} (heps : 0 ≤ eps) (β : ℝ) :
    grpoProblemObjective p ys R πref πref eps β = 0 := by
  unfold grpoProblemObjective
  rw [InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero, sub_zero]
  have hsum :
      (∑ i : Fin G,
        grpoSurrogateTerm
          (importanceRatio (πref p) (πref p) (ys i))
          (grpoAdvantage (fun j ↦ R p (ys j)) eps i)
          eps) = 0 := by
    have hterm : ∀ i : Fin G,
        grpoSurrogateTerm
          (importanceRatio (πref p) (πref p) (ys i))
          (grpoAdvantage (fun j ↦ R p (ys j)) eps i)
          eps = grpoAdvantage (fun j ↦ R p (ys j)) eps i := by
      intro i
      rw [importanceRatio_self (πref p) (hsupp i), grpoSurrogateTerm_one _ heps]
    simp only [hterm]
    exact sum_grpoAdvantage_eq_zero hG _ eps
  rw [hsum, zero_div]

/-! ## Evaluation Metrics (Section 4.1.3) -/

/-- Difficulty-level test accuracy `Acc_k = (1 / |D_k^test|) ∑_{p ∈ D_k^test} 1[Verify(ŷ_p, σ(p))]`.
-/
noncomputable def levelAccuracy {α : Type*} (testSet : Finset α) (correct : α → Bool) : ℝ :=
  ((testSet.filter fun p ↦ correct p = true).card : ℝ) / (testSet.card : ℝ)

/-- `levelAccuracy` always lies in `[0, 1]`. -/
theorem levelAccuracy_mem_Icc {α : Type*} (testSet : Finset α) (correct : α → Bool) :
    levelAccuracy testSet correct ∈ Set.Icc (0 : ℝ) 1 := by
  unfold levelAccuracy
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases testSet.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hpos : (0 : ℝ) < (testSet.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Level-size-weighted overall test accuracy across difficulty levels (`sec:experiments`). -/
noncomputable def overallAccuracy {ι α : Type*} (levels : Finset ι) (testSets : ι → Finset α)
    (correct : α → Bool) : ℝ :=
  (∑ k ∈ levels, (((testSets k).filter fun p ↦ correct p = true).card : ℝ)) /
    (∑ k ∈ levels, ((testSets k).card : ℝ))

/-- `overallAccuracy` always lies in `[0, 1]`. -/
theorem overallAccuracy_mem_Icc {ι α : Type*} (levels : Finset ι) (testSets : ι → Finset α)
    (correct : α → Bool) :
    overallAccuracy levels testSets correct ∈ Set.Icc (0 : ℝ) 1 := by
  unfold overallAccuracy
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _), ?_⟩
  have hle : ∑ k ∈ levels, (((testSets k).filter fun p ↦ correct p = true).card : ℝ) ≤
      ∑ k ∈ levels, ((testSets k).card : ℝ) :=
    Finset.sum_le_sum fun k _ ↦ Nat.cast_le.mpr (Finset.card_filter_le _ _)
  rcases eq_or_lt_of_le (Finset.sum_nonneg (s := levels)
      (f := fun k ↦ ((testSets k).card : ℝ)) fun _ _ ↦ Nat.cast_nonneg _) with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr hle

/-- When every difficulty level has the same positive test-set size `m`, `overallAccuracy` equals
the arithmetic average of `levelAccuracy` across levels. -/
theorem overallAccuracy_eq_avg_of_card_eq {ι α : Type*} (levels : Finset ι)
    (testSets : ι → Finset α) (correct : α → Bool) {m : ℕ} (hm : 0 < m)
    (hcard : ∀ k ∈ levels, (testSets k).card = m) :
    overallAccuracy levels testSets correct =
      (∑ k ∈ levels, levelAccuracy (testSets k) correct) / (levels.card : ℝ) := by
  rcases levels.eq_empty_or_nonempty with rfl | hne
  · simp [overallAccuracy]
  · have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hkne : (levels.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hden : (∑ k ∈ levels, ((testSets k).card : ℝ)) = (levels.card : ℝ) * (m : ℝ) := by
      have hcongr : ∑ k ∈ levels, ((testSets k).card : ℝ) = ∑ _ ∈ levels, (m : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hcard k hk]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hnum : (∑ k ∈ levels, levelAccuracy (testSets k) correct) =
        (∑ k ∈ levels, (((testSets k).filter fun p ↦ correct p = true).card : ℝ)) / (m : ℝ) := by
      have hcongr : ∑ k ∈ levels, levelAccuracy (testSets k) correct =
          ∑ k ∈ levels, (((testSets k).filter fun p ↦ correct p = true).card : ℝ) / (m : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [levelAccuracy, hcard k hk]
      rw [hcongr, Finset.sum_div]
    unfold overallAccuracy
    rw [hden, hnum, div_div, mul_comm (levels.card : ℝ) (m : ℝ)]

/-- Percentage relative improvement `Δ_k = ((Acc_k^trained - Acc_k^base) / Acc_k^base) * 100`. -/
noncomputable def relativeImprovement (accBase accTrained : ℝ) : ℝ :=
  (accTrained - accBase) / accBase * 100

/-- For strictly positive baseline accuracy `0 < accBase`, `relativeImprovement` is positive iff
trained accuracy exceeds baseline accuracy. -/
theorem relativeImprovement_pos_iff {accBase accTrained : ℝ} (hbase : 0 < accBase) :
    0 < relativeImprovement accBase accTrained ↔ accBase < accTrained := by
  unfold relativeImprovement
  rw [mul_pos_iff_of_pos_right (by norm_num), div_pos_iff_of_pos_right hbase, sub_pos]

/-- Doubling baseline accuracy yields a `+100%` relative improvement. -/
theorem relativeImprovement_double {accBase : ℝ} (hbase : accBase ≠ 0) :
    relativeImprovement accBase (2 * accBase) = 100 := by
  unfold relativeImprovement
  have hsub : 2 * accBase - accBase = accBase := by ring
  rw [hsub, div_self hbase, one_mul]

/-! ## End-to-End Verified Decomposition and RL Witness -/

/-- End-to-end verification theorem connecting symbolic differentiation, recursive decomposition
of `sin(cos(tan(x^2)))` (`D_4`), topological curriculum ordering (`D_1 → D_2 → D_3 → D_4`),
base reward bounds, and zero-sum GRPO advantage centering. -/
theorem verifyRL_end_to_end_witness :
    (buildDecompTree exprSinCosTanXSq).IsValid ∧
      (buildDecompTree exprSinCosTanXSq).treeDepth ≤ 3 ∧
      buildCurriculum [exprSinCosTanXSq] =
        [exprXSq, exprTanXSq, exprCosTanXSq, exprSinCosTanXSq] ∧
      (∀ x ∈ buildCurriculum [exprSinCosTanXSq], inDifficultyLevels x) ∧
      baseReward true true = (11 / 10 : ℝ) ∧
      (∀ (rewards : Fin 4 → ℝ), ∑ i : Fin 4, grpoAdvantage rewards (1 / 10 : ℝ) i = 0) := by
  refine ⟨buildDecompTree_exprSinCosTanXSq_props.1,
    le_of_eq buildDecompTree_exprSinCosTanXSq_props.2.1,
    buildCurriculum_exprSinCosTanXSq, ?_,
    (baseReward_eq_max_iff true true).mpr ⟨rfl, rfl⟩,
    fun rewards ↦ sum_grpoAdvantage_eq_zero (by decide) rewards (1 / 10 : ℝ)⟩
  intro x hx
  rw [buildCurriculum_exprSinCosTanXSq] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact inDifficultyLevels_exprXSq
  · rw [inDifficultyLevels_iff]; simp
  · rw [inDifficultyLevels_iff]; simp
  · exact inDifficultyLevels_exprSinCosTanXSq

end Papers.arxiv_2602_07559
