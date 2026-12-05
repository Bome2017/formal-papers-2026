module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Donkiewicz, "Adaptive Subproblem
   Selection in Benders Decomposition for Survivable Network Design Problems", arXiv:2604.09031,
   https://arxiv.org/abs/2604.09031, DOI: https://doi.org/10.4230/LIPIcs.SEA.2026.17. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GeneralizedLinear.BinaryChoice
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.List.Induction
import TauCeti.Analysis.Calculus.Gradient

/-!
# Logistic Regression, Welford Normalization, Shifted Geometric Mean, and Metrics

This module formalizes the machine-learning scoring model, online feature normalization,
statistical aggregation metric, and binary classification evaluation metrics used in Donkiewicz's
adaptive subproblem selection framework for Benders decomposition:

1. **Logistic regression model and online SGD (`EuclideanSpace ℝ (Fin d)`)**:
   - The `8`-dimensional scenario feature space `FeatureSpace := EuclideanSpace ℝ (Fin 8)` and
     general `d`-dimensional logistic infeasibility probability `logisticProb w b φ`.
   - The binary negative log-likelihood `logisticLoss z w b φ`, its exact identification with
     `ProbabilityTheory.bernoulliNLL`, and its `L²`-regularized objective
     `regLogisticLoss reg z w b φ`.
   - Exact Fréchet gradient in weights `hasGradientAt_regLogisticLoss_weights` and exact bias
     derivative `hasDerivAt_regLogisticLoss_bias`, verifying the online SGD update rules
     `sgdUpdateWeights` and `sgdUpdateBias`.
   - Global `reg`-strong convexity (`regLogisticLoss_strongConvexOn_weights`) via
     `ProbabilityTheory.strongConvexOn_univ_ridgeSumBernoulliNLL` on a singleton observation set,
     yielding convexity for `0 ≤ reg` and strict convexity for `0 < reg`.
2. **Welford's online mean and variance algorithm (`WelfordState`)**:
   - State record `WelfordState` (`count`, `mean`, `m2`), initialization `WelfordState.init`,
     one-step update `WelfordState.step`, and fold `WelfordState.run`.
   - Exact algebraic invariants `welford_count_eq`, `welford_mean_eq`, and `welford_m2_eq` over
     arbitrary finite real sample lists.
   - Guarded z-score standardization `welfordNormalize`, with proofs of zero sample mean and unit
     sample variance on non-degenerate samples.
3. **Shifted geometric mean (`shiftedGeomMean`)**:
   - Definition `(∏ i, (x i + s)) ^ (1 / n) - s`, nonnegativity, constant-vector identity,
     monotonicity, strict positivity under positive shifts with nonzero entries (even when some
     coordinates vanish), and the shifted AM-GM upper bound `shiftedGeomMean_le_arith_mean` via
     `Real.geom_mean_le_arith_mean_weighted`.
4. **Binary classification metrics (`accuracy`, `precision`, `«recall»`, `f1Score`)**:
   - Guarded confusion-matrix metrics for counts `tp fp fn tn : ℕ`, `[0, 1]` range bounds,
     harmonic-mean equivalence `f1Score_eq_two_mul_tp_div`, and harmonic/min/max/arithmetic-mean
     inequalities.

## Main declarations

- `FeatureSpace`, `logisticProb`, `logisticProb_pos`, `logisticProb_lt_one`,
  `logisticProb_mem_Ioo`, `logisticLoss`, `logisticLoss_eq_bernoulliNLL`, `regLogisticLoss`,
  `hasGradientAt_regLogisticLoss_weights`, `hasDerivAt_regLogisticLoss_bias`,
  `sgdUpdateWeights`, `sgdUpdateBias`, `regLogisticLoss_strongConvexOn_weights`,
  `regLogisticLoss_convexOn_weights`, `regLogisticLoss_strictConvexOn_weights`.
- `WelfordState`, `WelfordState.init`, `WelfordState.step`, `WelfordState.run`,
  `welford_count_eq`, `welford_mean_eq`, `welford_m2_eq`, `welfordNormalize`,
  `welfordNormalize_run_sum_eq_zero`, `welfordNormalize_run_sampleVariance_eq_one`.
- `shiftedGeomMean`, `shiftedGeomMean_nonneg`, `shiftedGeomMean_const`,
  `shiftedGeomMean_mono`, `shiftedGeomMean_pos_of_exists_pos`, `shiftedGeomMean_le_arith_mean`.
- `accuracy`, `precision`, `«recall»`, `f1Score`, `accuracy_mem_Icc`, `precision_mem_Icc`,
  `recall_mem_Icc`, `f1Score_mem_Icc`, `f1Score_eq_two_mul_tp_div`,
  `f1Score_le_max_precision_recall`, `min_precision_recall_le_f1Score`, `f1Score_le_arith_mean`.

## Source correspondence

Anchored to `arXiv:2604.09031`:
- `sections/4-adaptive-filtering.tex` (Section 4.2.2, Machine Learning-Based Scoring,
  Eqs. (19)–(22) and Welford's online algorithm): `FeatureSpace`, `logisticProb`,
  `logisticLoss`, `regLogisticLoss`, `hasGradientAt_regLogisticLoss_weights`,
  `hasDerivAt_regLogisticLoss_bias`, `sgdUpdateWeights`, `sgdUpdateBias`,
  `regLogisticLoss_strongConvexOn_weights`, `regLogisticLoss_convexOn_weights`, `WelfordState`,
  `WelfordState.init`, `WelfordState.step`, `WelfordState.run`, `welford_count_eq`,
  `welford_mean_eq`, `welford_m2_eq`, `welfordNormalize`.
- `tables/table_methods_summary.tex` (Table 4, shifted geometric mean with `s = 10`):
  `shiftedGeomMean`, `shiftedGeomMean_nonneg`, `shiftedGeomMean_const`, `shiftedGeomMean_mono`,
  `shiftedGeomMean_pos_of_exists_pos`, `shiftedGeomMean_le_arith_mean`.
- `sections/8-appendix.tex` (Appendix Section B, Regression Model Analysis):
  `accuracy`, `precision`, `«recall»`, `f1Score`, `[0, 1]` bounds, `f1Score_eq_two_mul_tp_div`,
  and `f1Score_le_max_precision_recall`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09031

open scoped BigOperators

/-! ### Logistic regression model and online SGD -/

section LogisticRegression

open PaperLib

/-- Eight-dimensional scenario feature space `ℝ^8` combining four historical cut-generation
components and four failed-edge topological components. -/
abbrev FeatureSpace : Type := EuclideanSpace ℝ (Fin 8)

/-- Logistic regression infeasibility probability `σ(⟨w, φ⟩ + b)` for weight vector `w`, scalar
bias `b`, and feature vector `φ` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def logisticProb {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sigmoid (inner ℝ w φ + b)

/-- Definitional expansion of `logisticProb`. -/
theorem logisticProb_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    logisticProb w b φ = Real.sigmoid (inner ℝ w φ + b) :=
  rfl

/-- Every logistic regression probability `logisticProb w b φ` is strictly positive. -/
theorem logisticProb_pos {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : 0 < logisticProb w b φ :=
  Real.sigmoid_pos _

/-- Every logistic regression probability `logisticProb w b φ` is strictly less than `1`. -/
theorem logisticProb_lt_one {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : logisticProb w b φ < 1 :=
  Real.sigmoid_lt_one _

/-- Every logistic regression probability `logisticProb w b φ` lies in the open unit interval
`(0, 1)`. -/
theorem logisticProb_mem_Ioo {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : logisticProb w b φ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨logisticProb_pos w b φ, logisticProb_lt_one w b φ⟩

/-- Negative log-likelihood loss `-log p(z | φ; w, b)` for binary outcome `z : Bool` (where
`true` encodes an infeasible cut-generating subproblem and `false` a feasible one). -/
noncomputable def logisticLoss {d : ℕ} (z : Bool) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Real.log (if z then logisticProb w b φ else 1 - logisticProb w b φ)

/-- Definitional expansion of `logisticLoss`. -/
theorem logisticLoss_def {d : ℕ} (z : Bool) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    logisticLoss z w b φ =
      -Real.log (if z then logisticProb w b φ else 1 - logisticProb w b φ) :=
  rfl

/-- Unfolding `logisticLoss` at a positive outcome `z = true`. -/
@[simp, grind =]
theorem logisticLoss_true {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    logisticLoss true w b φ = -Real.log (logisticProb w b φ) :=
  rfl

/-- Unfolding `logisticLoss` at a negative outcome `z = false`. -/
@[simp, grind =]
theorem logisticLoss_false {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    logisticLoss false w b φ = -Real.log (1 - logisticProb w b φ) :=
  rfl

/-- Exact identification of `logisticLoss` with `ProbabilityTheory.bernoulliNLL` evaluated at
indicator `(if z then 1 else 0)` and linear predictor `⟨w, φ⟩ + b`. -/
theorem logisticLoss_eq_bernoulliNLL {d : ℕ} (z : Bool) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    logisticLoss z w b φ =
      ProbabilityTheory.bernoulliNLL (if z then 1 else 0) (inner ℝ w φ + b) := by
  cases z <;>
    simp [logisticLoss_def, logisticProb_def, ProbabilityTheory.bernoulliNLL_def]

/-- Every `logisticLoss z w b φ` is strictly positive. -/
theorem logisticLoss_pos {d : ℕ} (z : Bool) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : 0 < logisticLoss z w b φ := by
  rw [logisticLoss_eq_bernoulliNLL]
  refine ProbabilityTheory.bernoulliNLL_pos ?_ _
  cases z <;> simp

/-- Every `logisticLoss z w b φ` is nonnegative. -/
theorem logisticLoss_nonneg {d : ℕ} (z : Bool) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : 0 ≤ logisticLoss z w b φ :=
  (logisticLoss_pos z w b φ).le

/-- `L²`-regularized logistic loss `logisticLoss z w b φ + (reg / 2) * ‖w‖ ^ 2` with
regularization parameter `reg`. -/
noncomputable def regLogisticLoss {d : ℕ} (reg : ℝ) (z : Bool) (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (φ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  logisticLoss z w b φ + (reg / 2) * ‖w‖ ^ 2

/-- Definitional expansion of `regLogisticLoss`. -/
theorem regLogisticLoss_def {d : ℕ} (reg : ℝ) (z : Bool) (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    regLogisticLoss reg z w b φ = logisticLoss z w b φ + (reg / 2) * ‖w‖ ^ 2 :=
  rfl

/-- Identification of `regLogisticLoss` with `ProbabilityTheory.bernoulliNLL` plus the quadratic
ridge penalty. -/
theorem regLogisticLoss_eq_bernoulliNLL_add {d : ℕ} (reg : ℝ) (z : Bool)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    regLogisticLoss reg z w b φ =
      ProbabilityTheory.bernoulliNLL (if z then 1 else 0) (inner ℝ w φ + b) +
        (reg / 2) * ‖w‖ ^ 2 := by
  rw [regLogisticLoss_def, logisticLoss_eq_bernoulliNLL]

/-- For nonnegative regularization `0 ≤ reg`, `regLogisticLoss reg z w b φ` is strictly
positive. -/
theorem regLogisticLoss_pos {d : ℕ} {reg : ℝ} (hreg : 0 ≤ reg) (z : Bool)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    0 < regLogisticLoss reg z w b φ :=
  add_pos_of_pos_of_nonneg (logisticLoss_pos z w b φ) (by positivity)

/-- For nonnegative regularization `0 ≤ reg`, `regLogisticLoss reg z w b φ` is nonnegative. -/
theorem regLogisticLoss_nonneg {d : ℕ} {reg : ℝ} (hreg : 0 ≤ reg) (z : Bool)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ regLogisticLoss reg z w b φ :=
  (regLogisticLoss_pos hreg z w b φ).le

private lemma hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun v ↦ f v + g v) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  rw [map_add]
  exact hf.add hg

private lemma hasGradientAt_inner_left_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ x : E) (b : ℝ) :
    HasGradientAt (fun v : E ↦ inner ℝ v φ + b) φ x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun v : E ↦ (innerSL ℝ φ) v + b) (innerSL ℝ φ) x :=
    (innerSL ℝ φ).hasFDerivAt.add_const b
  refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [real_inner_comm]

/-- Exact weight gradient of the `L²`-regularized logistic loss:
`∇_w (regLogisticLoss reg z · b φ) w = (logisticProb w b φ - y) • φ + reg • w` where
`y = if z then 1 else 0`. -/
theorem hasGradientAt_regLogisticLoss_weights {d : ℕ} (reg : ℝ) (z : Bool)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun w' ↦ regLogisticLoss reg z w' b φ)
      ((logisticProb w b φ - (if z then (1 : ℝ) else 0)) • φ + reg • w) w := by
  have heq :
      (fun w' ↦ regLogisticLoss reg z w' b φ) =
        fun w' ↦
          ProbabilityTheory.bernoulliNLL (if z then 1 else 0) (inner ℝ w' φ + b) +
            ((reg / 2) * ‖w'‖ ^ 2 + 0) := by
    ext w'
    rw [regLogisticLoss_eq_bernoulliNLL_add, add_zero]
  rw [heq]
  have hloss :
      HasGradientAt
        (fun w' ↦ ProbabilityTheory.bernoulliNLL (if z then 1 else 0) (inner ℝ w' φ + b))
        ((logisticProb w b φ - (if z then (1 : ℝ) else 0)) • φ) w := by
    have hcomp :=
      (ProbabilityTheory.hasDerivAt_bernoulliNLL (if z then 1 else 0)
        (inner ℝ w φ + b)).comp_hasGradientAt
        (g := fun v ↦ inner ℝ v φ + b) (hasGradientAt_inner_left_add_const φ w b)
    simpa [Function.comp_def, logisticProb_def] using hcomp
  exact hasGradientAt_add_fun hloss (TauCeti.hasGradientAt_mul_norm_sq_add reg 0 w)

/-- Exact bias derivative of the `L²`-regularized logistic loss:
`d/db' (regLogisticLoss reg z w b' φ) = logisticProb w b φ - y` where `y = if z then 1 else 0`. -/
theorem hasDerivAt_regLogisticLoss_bias {d : ℕ} (reg : ℝ) (z : Bool)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun b' ↦ regLogisticLoss reg z w b' φ)
      (logisticProb w b φ - (if z then (1 : ℝ) else 0)) b := by
  have heq :
      (fun b' ↦ regLogisticLoss reg z w b' φ) =
        fun b' ↦
          ProbabilityTheory.bernoulliNLL (if z then 1 else 0) (inner ℝ w φ + b') +
            (reg / 2) * ‖w‖ ^ 2 := by
    ext b'
    exact regLogisticLoss_eq_bernoulliNLL_add reg z w b' φ
  rw [heq]
  have haff : HasDerivAt (fun b' : ℝ ↦ inner ℝ w φ + b') 1 b :=
    (hasDerivAt_id' b).const_add (inner ℝ w φ)
  have hcomp :=
    (ProbabilityTheory.hasDerivAt_bernoulliNLL (if z then 1 else 0)
      (inner ℝ w φ + b)).comp b haff
  simpa [logisticProb_def] using hcomp.add_const ((reg / 2) * ‖w‖ ^ 2)

/-- Online stochastic gradient descent update rule for the weight vector `w`:
`w - α • ((logisticProb w b φ - y) • φ + reg • w)` with learning rate `α` and `L²` penalty
parameter `reg`. -/
noncomputable def sgdUpdateWeights {d : ℕ} (α reg : ℝ) (z : Bool)
    (w φ : EuclideanSpace ℝ (Fin d)) (b : ℝ) : EuclideanSpace ℝ (Fin d) :=
  w - α • ((logisticProb w b φ - (if z then 1 else 0)) • φ + reg • w)

/-- Definitional expansion of `sgdUpdateWeights`. -/
theorem sgdUpdateWeights_def {d : ℕ} (α reg : ℝ) (z : Bool)
    (w φ : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    sgdUpdateWeights α reg z w φ b =
      w - α • ((logisticProb w b φ - (if z then 1 else 0)) • φ + reg • w) :=
  rfl

/-- `sgdUpdateWeights` performs an exact gradient descent step `w - α • ∇_w regLogisticLoss`. -/
theorem sgdUpdateWeights_eq_sub_smul_gradient {d : ℕ} (α reg : ℝ) (z : Bool)
    (w φ : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    sgdUpdateWeights α reg z w φ b =
      w - α • gradient (fun w' ↦ regLogisticLoss reg z w' b φ) w := by
  rw [sgdUpdateWeights_def, (hasGradientAt_regLogisticLoss_weights reg z w b φ).gradient]

/-- Online stochastic gradient descent update rule for the scalar bias `b`:
`b - α * (logisticProb w b φ - y)`. -/
noncomputable def sgdUpdateBias {d : ℕ} (α : ℝ) (z : Bool) (w φ : EuclideanSpace ℝ (Fin d))
    (b : ℝ) : ℝ :=
  b - α * (logisticProb w b φ - (if z then 1 else 0))

/-- Definitional expansion of `sgdUpdateBias`. -/
theorem sgdUpdateBias_def {d : ℕ} (α : ℝ) (z : Bool) (w φ : EuclideanSpace ℝ (Fin d))
    (b : ℝ) :
    sgdUpdateBias α z w φ b = b - α * (logisticProb w b φ - (if z then 1 else 0)) :=
  rfl

/-- `sgdUpdateBias` performs an exact derivative descent step `b - α * d/db regLogisticLoss`. -/
theorem sgdUpdateBias_eq_sub_mul_deriv {d : ℕ} (α reg : ℝ) (z : Bool)
    (w φ : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    sgdUpdateBias α z w φ b =
      b - α * deriv (fun b' ↦ regLogisticLoss reg z w b' φ) b := by
  rw [sgdUpdateBias_def, (hasDerivAt_regLogisticLoss_bias reg z w b φ).deriv]

private noncomputable def liftWithBias {d : ℕ} (b : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp w) b)

private lemma liftWithBias_inner {d : ℕ} (b : ℝ) (φ w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (liftWithBias 1 φ) (liftWithBias b w) = inner ℝ w φ + b := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  have hsum :
      ∑ i : Fin d, inner ℝ ((liftWithBias 1 φ) i.castSucc) ((liftWithBias b w) i.castSucc) =
        inner ℝ w φ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [liftWithBias, mul_comm]
  rw [hsum]
  simp [liftWithBias]

private lemma liftWithBias_norm_sq {d : ℕ} (b : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖liftWithBias b w‖ ^ 2 = ‖w‖ ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin d, ((liftWithBias b w) i.castSucc) ^ 2 = ∑ i : Fin d, (w i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [liftWithBias]
  rw [hsum]
  simp [liftWithBias]

private lemma liftWithBias_affine {d : ℕ} (b : ℝ) (u v : EuclideanSpace ℝ (Fin d))
    {t₁ t₂ : ℝ} (hsum : t₁ + t₂ = 1) :
    liftWithBias b (t₁ • u + t₂ • v) = t₁ • liftWithBias b u + t₂ • liftWithBias b v := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp only [liftWithBias, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.snoc_last]
    calc
      b = (t₁ + t₂) * b := by rw [hsum, one_mul]
      _ = t₁ * b + t₂ * b := by ring
  | cast j =>
    simp [liftWithBias]

private lemma liftWithBias_norm_sub {d : ℕ} (b : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ‖liftWithBias b u - liftWithBias b v‖ = ‖u - v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  have hsum :
      ∑ i : Fin d, ((liftWithBias b u - liftWithBias b v) i.castSucc) ^ 2 =
        ∑ i : Fin d, ((u - v) i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [liftWithBias]
  rw [hsum]
  simp [liftWithBias]

/-- Global `reg`-strong convexity of `regLogisticLoss reg z · b φ` in the weight vector `w`,
derived from `ProbabilityTheory.strongConvexOn_univ_ridgeSumBernoulliNLL` on the singleton
observation set `({0} : Finset (Fin 1))`. -/
theorem regLogisticLoss_strongConvexOn_weights {d : ℕ} (reg : ℝ) (z : Bool) (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ reg (fun w' ↦ regLogisticLoss reg z w' b φ) := by
  let s : Finset (Fin 1) := {0}
  let y : Fin 1 → ℝ := fun _ ↦ if z then 1 else 0
  let a : Fin 1 → EuclideanSpace ℝ (Fin (d + 1)) := fun _ ↦ liftWithBias 1 φ
  have hbridge (w' : EuclideanSpace ℝ (Fin d)) :
      ProbabilityTheory.ridgeSumBernoulliNLL s y a reg (liftWithBias b w') =
        regLogisticLoss reg z w' b φ + (reg / 2) * b ^ 2 := by
    rw [ProbabilityTheory.ridgeSumBernoulliNLL_def, Finset.sum_singleton,
      liftWithBias_inner, liftWithBias_norm_sq, regLogisticLoss_eq_bernoulliNLL_add]
    simp only [y]
    ring
  have hstrong := ProbabilityTheory.strongConvexOn_univ_ridgeSumBernoulliNLL s y a reg
  refine ⟨convex_univ, fun u _ v _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have hineq := hstrong.2 (Set.mem_univ (liftWithBias b u)) (Set.mem_univ (liftWithBias b v))
    ht₁ ht₂ hsum
  rw [← liftWithBias_affine b u v hsum, hbridge (t₁ • u + t₂ • v), hbridge u, hbridge v,
    liftWithBias_norm_sub] at hineq
  simp only [smul_eq_mul] at hineq ⊢
  have hconst : (t₁ + t₂) * ((reg / 2) * b ^ 2) = (reg / 2) * b ^ 2 := by rw [hsum, one_mul]
  linarith

/-- Global convexity of `regLogisticLoss reg z · b φ` in the weight vector `w` whenever
`0 ≤ reg`. -/
theorem regLogisticLoss_convexOn_weights {d : ℕ} {reg : ℝ} (hreg : 0 ≤ reg) (z : Bool)
    (b : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun w' ↦ regLogisticLoss reg z w' b φ) :=
  strongConvexOn_zero.mp ((regLogisticLoss_strongConvexOn_weights reg z b φ).mono hreg)

/-- Global strict convexity of `regLogisticLoss reg z · b φ` in the weight vector `w` whenever
`0 < reg`. -/
theorem regLogisticLoss_strictConvexOn_weights {d : ℕ} {reg : ℝ} (hreg : 0 < reg) (z : Bool)
    (b : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    StrictConvexOn ℝ Set.univ (fun w' ↦ regLogisticLoss reg z w' b φ) :=
  (regLogisticLoss_strongConvexOn_weights reg z b φ).strictConvexOn hreg

/-- Concrete `8`-dimensional witness evaluating `logisticProb`, `regLogisticLoss`, and
`sgdUpdateWeights` at zero weights and zero bias. -/
theorem featureSpace_zero_init_witness (φ : FeatureSpace) (α reg : ℝ) :
    logisticProb (0 : FeatureSpace) 0 φ = 1 / 2 ∧
      regLogisticLoss reg true (0 : FeatureSpace) 0 φ = Real.log 2 ∧
      sgdUpdateWeights α reg true (0 : FeatureSpace) φ 0 = (α / 2) • φ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [logisticProb_def]
  · rw [regLogisticLoss_eq_bernoulliNLL_add]
    simp
  · rw [sgdUpdateWeights_def]
    have hprob : logisticProb (0 : FeatureSpace) 0 φ = 1 / 2 := by simp [logisticProb_def]
    rw [hprob]
    ext i
    simp
    ring

end LogisticRegression

/-! ### Welford's online mean and variance algorithm -/

section WelfordAlgorithm

/-- State maintained by Welford's one-pass online mean and variance algorithm: sample count
`count`, running arithmetic mean `mean`, and running sum of squared deviations `m2`. -/
@[ext]
structure WelfordState where
  /-- Number of processed observations. -/
  count : ℕ
  /-- Running sample arithmetic mean. -/
  mean : ℝ
  /-- Running sum of squared deviations `∑ (xᵢ - mean)^2`. -/
  m2 : ℝ

namespace WelfordState

/-- Initial empty Welford accumulator `⟨0, 0, 0⟩`. -/
def init : WelfordState :=
  ⟨0, 0, 0⟩

/-- Definitional expansion of `WelfordState.init`. -/
theorem init_def : init = ⟨0, 0, 0⟩ :=
  rfl

/-- Single-observation Welford update `step st x`. -/
noncomputable def step (st : WelfordState) (x : ℝ) : WelfordState :=
  let n' := st.count + 1
  let δ := x - st.mean
  let mean' := st.mean + δ / (n' : ℝ)
  let δ2 := x - mean'
  ⟨n', mean', st.m2 + δ * δ2⟩

/-- Definitional expansion of `WelfordState.step`. -/
theorem step_def (st : WelfordState) (x : ℝ) :
    st.step x =
      ⟨st.count + 1, st.mean + (x - st.mean) / ((st.count + 1 : ℕ) : ℝ),
        st.m2 + (x - st.mean) *
          (x - (st.mean + (x - st.mean) / ((st.count + 1 : ℕ) : ℝ)))⟩ :=
  rfl

/-- Run Welford's online algorithm sequentially across a list of real observations `xs`. -/
noncomputable def run (xs : List ℝ) : WelfordState :=
  xs.foldl step init

/-- Definitional expansion of `WelfordState.run`. -/
theorem run_def (xs : List ℝ) : run xs = xs.foldl step init :=
  rfl

/-- Running Welford's algorithm on the empty list returns `WelfordState.init`. -/
@[simp, grind =]
theorem run_nil : run [] = init :=
  rfl

/-- Appending one observation `x` to `xs` applies one `WelfordState.step`. -/
@[simp, grind =]
theorem run_concat (xs : List ℝ) (x : ℝ) : run (xs ++ [x]) = (run xs).step x := by
  simp [run_def]

end WelfordState

private lemma list_sum_map_sub_const (ys : List ℝ) (μ : ℝ) :
    (ys.map fun y ↦ y - μ).sum = ys.sum - (ys.length : ℝ) * μ := by
  induction ys with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma list_sum_map_sub_sq_shift (ys : List ℝ) (μ μ' : ℝ) :
    (ys.map fun y ↦ (y - μ') ^ 2).sum =
      (ys.map fun y ↦ (y - μ) ^ 2).sum +
        2 * (μ - μ') * (ys.map fun y ↦ y - μ).sum +
        (ys.length : ℝ) * (μ - μ') ^ 2 := by
  induction ys with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma welford_invariants_aux (xs : List ℝ) :
    (WelfordState.run xs).count = xs.length ∧
      ((xs.length : ℝ) * (WelfordState.run xs).mean = xs.sum) ∧
      (WelfordState.run xs).m2 =
        (xs.map fun y ↦ (y - (WelfordState.run xs).mean) ^ 2).sum := by
  induction xs using List.reverseRecOn with
  | nil =>
    simp [WelfordState.init_def]
  | append_singleton xs x ih =>
    rcases ih with ⟨hcnt, hmul, hm2⟩
    let st := WelfordState.run xs
    have hcnt' : (WelfordState.run (xs ++ [x])).count = (xs ++ [x]).length := by
      rw [WelfordState.run_concat, WelfordState.step_def, List.length_append, List.length_singleton,
        hcnt]
    let n : ℝ := (xs.length : ℝ)
    have hn1 : n + 1 ≠ 0 := by positivity
    have hmul' :
        ((xs ++ [x]).length : ℝ) * (WelfordState.run (xs ++ [x])).mean = (xs ++ [x]).sum := by
      rw [WelfordState.run_concat, WelfordState.step_def, hcnt, List.sum_append,
        List.sum_singleton, List.length_append, List.length_singleton]
      push_cast
      change (n + 1) * (st.mean + (x - st.mean) / (n + 1)) = xs.sum + x
      have hmul0 : n * st.mean = xs.sum := hmul
      field_simp [hn1]
      linarith
    have hsum_dev : (xs.map fun y ↦ y - st.mean).sum = 0 := by
      rw [list_sum_map_sub_const, hmul, sub_self]
    have hm2' :
        (WelfordState.run (xs ++ [x])).m2 =
          ((xs ++ [x]).map fun y ↦ (y - (WelfordState.run (xs ++ [x])).mean) ^ 2).sum := by
      rw [WelfordState.run_concat, WelfordState.step_def, hcnt]
      set μ' : ℝ := st.mean + (x - st.mean) / ((xs.length + 1 : ℕ) : ℝ)
      rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        list_sum_map_sub_sq_shift xs st.mean μ', hsum_dev, ← hm2, mul_zero, add_zero]
      have hμ' : μ' = st.mean + (x - st.mean) / (n + 1) := by
        simp only [μ', n]
        push_cast
        rfl
      rw [hμ']
      change st.m2 + (x - st.mean) * (x - (st.mean + (x - st.mean) / (n + 1))) =
        st.m2 + n * (st.mean - (st.mean + (x - st.mean) / (n + 1))) ^ 2 +
          (x - (st.mean + (x - st.mean) / (n + 1))) ^ 2
      field_simp [hn1]
      ring
    exact ⟨hcnt', hmul', hm2'⟩

/-- Welford's online algorithm tracks the exact observation count `xs.length`. -/
theorem welford_count_eq (xs : List ℝ) : (WelfordState.run xs).count = xs.length :=
  (welford_invariants_aux xs).1

/-- For any nonempty observation list `xs`, Welford's running mean equals the arithmetic mean
`xs.sum / xs.length`. -/
theorem welford_mean_eq (xs : List ℝ) (hxs : xs ≠ []) :
    (WelfordState.run xs).mean = xs.sum / (xs.length : ℝ) := by
  have hlen : (xs.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hxs).ne'
  exact (eq_div_iff hlen).mpr (by simpa [mul_comm] using (welford_invariants_aux xs).2.1)

/-- Welford's running `m2` accumulator equals the exact sum of squared deviations
`∑ (x - mean)^2` around the running mean. -/
theorem welford_m2_eq (xs : List ℝ) :
    (WelfordState.run xs).m2 =
      (xs.map fun x ↦ (x - (WelfordState.run xs).mean) ^ 2).sum :=
  (welford_invariants_aux xs).2.2

/-- Guarded z-score normalization using a `WelfordState` accumulator, returning `0` unless at
least two observations have been seen (`1 < st.count`) with strictly positive sample variance
(`0 < st.m2`). -/
noncomputable def welfordNormalize (st : WelfordState) (x : ℝ) : ℝ :=
  if 1 < st.count ∧ 0 < st.m2 then
    (x - st.mean) / Real.sqrt (st.m2 / ((st.count - 1 : ℕ) : ℝ))
  else 0

/-- Definitional expansion of `welfordNormalize`. -/
theorem welfordNormalize_def (st : WelfordState) (x : ℝ) :
    welfordNormalize st x =
      if 1 < st.count ∧ 0 < st.m2 then
        (x - st.mean) / Real.sqrt (st.m2 / ((st.count - 1 : ℕ) : ℝ))
      else 0 :=
  rfl

private lemma list_sum_map_sub_div (xs : List ℝ) (μ c : ℝ) :
    (xs.map fun x ↦ (x - μ) / c).sum = (xs.sum - (xs.length : ℝ) * μ) / c := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma list_sum_map_sq_div (xs : List ℝ) (μ d : ℝ) :
    (xs.map fun x ↦ ((x - μ) / d) ^ 2).sum =
      (xs.map fun x ↦ (x - μ) ^ 2).sum / d ^ 2 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- Features standardized by `welfordNormalize (WelfordState.run xs)` always have zero sample sum
and therefore zero sample mean. -/
theorem welfordNormalize_run_sum_eq_zero (xs : List ℝ) :
    (xs.map (welfordNormalize (WelfordState.run xs))).sum = 0 := by
  let st := WelfordState.run xs
  by_cases hcond : 1 < st.count ∧ 0 < st.m2
  · have hmap :
        xs.map (welfordNormalize st) =
          xs.map fun x ↦ (x - st.mean) / Real.sqrt (st.m2 / ((st.count - 1 : ℕ) : ℝ)) := by
      refine List.map_congr_left fun x _ ↦ ?_
      rw [welfordNormalize_def]
      split_ifs
      rfl
    rw [hmap, list_sum_map_sub_div, (welford_invariants_aux xs).2.1, sub_self, zero_div]
  · have hmap : xs.map (welfordNormalize st) = xs.map fun _ ↦ (0 : ℝ) := by
      refine List.map_congr_left fun x _ ↦ ?_
      rw [welfordNormalize_def]
      split_ifs
      rfl
    rw [hmap]
    simp

/-- Whenever `1 < xs.length` and `0 < (WelfordState.run xs).m2`, the features standardized by
`welfordNormalize (WelfordState.run xs)` have sample variance exactly `1`. -/
theorem welfordNormalize_run_sampleVariance_eq_one {xs : List ℝ} (hlen : 1 < xs.length)
    (hm2 : 0 < (WelfordState.run xs).m2) :
    ((xs.map fun x ↦ (welfordNormalize (WelfordState.run xs) x) ^ 2).sum) /
        ((xs.length - 1 : ℕ) : ℝ) = 1 := by
  let st := WelfordState.run xs
  have hcnt : st.count = xs.length := welford_count_eq xs
  have hcond : 1 < st.count ∧ 0 < st.m2 := ⟨hcnt ▸ hlen, hm2⟩
  have hden_pos : 0 < ((xs.length - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hlen
  have hvar_pos : 0 < st.m2 / ((st.count - 1 : ℕ) : ℝ) := by
    rw [hcnt]
    exact div_pos hm2 hden_pos
  have hmap :
      (xs.map fun x ↦ (welfordNormalize st x) ^ 2) =
        xs.map fun x ↦ ((x - st.mean) / Real.sqrt (st.m2 / ((st.count - 1 : ℕ) : ℝ))) ^ 2 := by
    refine List.map_congr_left fun x _ ↦ ?_
    rw [welfordNormalize_def]
    split_ifs
    rfl
  have hm2_eq : (xs.map fun x ↦ (x - st.mean) ^ 2).sum = st.m2 := (welford_m2_eq xs).symm
  rw [hmap, list_sum_map_sq_div, hm2_eq, Real.sq_sqrt hvar_pos.le, hcnt]
  have hm2_ne : st.m2 ≠ 0 := hm2.ne'
  have hden_ne : ((xs.length - 1 : ℕ) : ℝ) ≠ 0 := hden_pos.ne'
  field_simp [hm2_ne, hden_ne]

/-- Concrete three-observation witness verifying Welford's count, mean, `m2`, and unit-variance
normalization on `[1, 2, 3]`. -/
theorem welford_run_witness_one_two_three :
    (WelfordState.run [1, 2, 3]).count = 3 ∧
      (WelfordState.run [1, 2, 3]).mean = 2 ∧
      (WelfordState.run [1, 2, 3]).m2 = 2 ∧
      welfordNormalize (WelfordState.run [1, 2, 3]) 3 = 1 := by
  have hcnt : (WelfordState.run [1, 2, 3]).count = 3 := by simpa using welford_count_eq [1, 2, 3]
  have hmean : (WelfordState.run [1, 2, 3]).mean = 2 := by
    have h := welford_mean_eq [1, 2, 3] (by simp)
    norm_num at h
    exact h
  have hm2 : (WelfordState.run [1, 2, 3]).m2 = 2 := by
    have h := welford_m2_eq [1, 2, 3]
    rw [hmean] at h
    norm_num at h
    exact h
  refine ⟨hcnt, hmean, hm2, ?_⟩
  rw [welfordNormalize_def, hcnt, hmean, hm2]
  norm_num

end WelfordAlgorithm

/-! ### Shifted geometric mean -/

section ShiftedGeometricMean

/-- Shifted geometric mean `(∏ i : Fin n, (x i + s)) ^ (1 / n) - s` with shift `s`. -/
noncomputable def shiftedGeomMean {n : ℕ} (s : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, (x i + s)) ^ (1 / (n : ℝ)) - s

/-- Definitional expansion of `shiftedGeomMean`. -/
theorem shiftedGeomMean_def {n : ℕ} (s : ℝ) (x : Fin n → ℝ) :
    shiftedGeomMean s x = (∏ i : Fin n, (x i + s)) ^ (1 / (n : ℝ)) - s :=
  rfl

/-- For `0 < n`, nonnegative shift `0 ≤ s`, and nonnegative entries `x i ≥ 0`, the shifted
geometric mean `shiftedGeomMean s x` is nonnegative. -/
theorem shiftedGeomMean_nonneg {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ shiftedGeomMean s x := by
  rw [shiftedGeomMean_def, sub_nonneg]
  have hprod : s ^ n ≤ ∏ i : Fin n, (x i + s) := by
    calc
      s ^ n = ∏ _i : Fin n, s := by simp [Finset.prod_const]
      _ ≤ ∏ i : Fin n, (x i + s) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hs) fun i _ ↦ le_add_of_nonneg_left (hx i)
  have hrpow :
      (s ^ n) ^ (1 / (n : ℝ)) ≤ (∏ i : Fin n, (x i + s)) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hs n) hprod (by positivity)
  rw [one_div, Real.pow_rpow_inv_natCast hs hn.ne'] at hrpow
  simpa [one_div] using hrpow

/-- Evaluating `shiftedGeomMean` on a constant vector `fun _ : Fin n ↦ c` recovers `c` whenever
`0 < n` and `0 < s + c`. -/
theorem shiftedGeomMean_const {n : ℕ} (hn : 0 < n) (s : ℝ) {c : ℝ} (hsc : 0 < s + c) :
    shiftedGeomMean s (fun _ : Fin n ↦ c) = c := by
  rw [shiftedGeomMean_def]
  have hprod : (∏ _i : Fin n, (c + s)) = (c + s) ^ n := by
    simp [Finset.prod_const]
  have hnonneg : 0 ≤ c + s := by linarith
  rw [hprod, one_div, Real.pow_rpow_inv_natCast hnonneg hn.ne']
  ring

/-- Pointwise monotonicity of `shiftedGeomMean s`: if `0 ≤ s`, `0 ≤ x i`, and `x i ≤ y i` for
every coordinate `i`, then `shiftedGeomMean s x ≤ shiftedGeomMean s y`. -/
theorem shiftedGeomMean_mono {n : ℕ} {s : ℝ} (hs : 0 ≤ s) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    shiftedGeomMean s x ≤ shiftedGeomMean s y := by
  rw [shiftedGeomMean_def, shiftedGeomMean_def]
  refine sub_le_sub_right (Real.rpow_le_rpow ?_ ?_ (by positivity)) s
  · exact Finset.prod_nonneg fun i _ ↦ add_nonneg (hx i) hs
  · exact Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg (hx i) hs)
      fun i _ ↦ add_le_add_left (hxy i) s

/-- Under a strictly positive shift `0 < s`, the shifted geometric mean of nonnegative values
with at least one strictly positive coordinate `x i₀ > 0` is strictly positive, even if other
coordinates vanish. -/
theorem shiftedGeomMean_pos_of_exists_pos {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hpos : ∃ i₀ : Fin n, 0 < x i₀) :
    0 < shiftedGeomMean s x := by
  obtain ⟨i₀, hi₀⟩ := hpos
  rw [shiftedGeomMean_def, sub_pos]
  have hprod_pos : s ^ n < ∏ i : Fin n, (x i + s) := by
    have hsplit :
        ∏ i : Fin n, (x i + s) =
          (x i₀ + s) * ∏ i ∈ Finset.univ.erase i₀, (x i + s) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ x i + s) (Finset.mem_univ i₀)).symm
    have hrest :
        s ^ (n - 1) ≤ ∏ i ∈ Finset.univ.erase i₀, (x i + s) := by
      have hcard : (Finset.univ.erase i₀ : Finset (Fin n)).card = n - 1 := by
        simp [Finset.card_erase_of_mem]
      calc
        s ^ (n - 1) = ∏ _i ∈ Finset.univ.erase i₀, s := by
          rw [Finset.prod_const, hcard]
        _ ≤ ∏ i ∈ Finset.univ.erase i₀, (x i + s) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hs.le) fun i _ ↦ le_add_of_nonneg_left (hx i)
    have hlt_factor : s < x i₀ + s := lt_add_of_pos_left s hi₀
    have hrest_pos : 0 < s ^ (n - 1) := pow_pos hs _
    have hmul : s * s ^ (n - 1) < (x i₀ + s) * ∏ i ∈ Finset.univ.erase i₀, (x i + s) := by
      calc
        s * s ^ (n - 1) < (x i₀ + s) * s ^ (n - 1) :=
          mul_lt_mul_of_pos_right hlt_factor hrest_pos
        _ ≤ (x i₀ + s) * ∏ i ∈ Finset.univ.erase i₀, (x i + s) :=
          mul_le_mul_of_nonneg_left hrest (by linarith)
    have hpow : s ^ n = s * s ^ (n - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
      simp [pow_succ']
    rw [hsplit, hpow]
    exact hmul
  have hrpow :
      (s ^ n) ^ (1 / (n : ℝ)) < (∏ i : Fin n, (x i + s)) ^ (1 / (n : ℝ)) :=
    Real.rpow_lt_rpow (pow_nonneg hs.le n) hprod_pos (by positivity)
  rw [one_div, Real.pow_rpow_inv_natCast hs.le hn.ne'] at hrpow
  simpa [one_div] using hrpow

/-- Shifted AM-GM inequality: for `0 < n`, `0 ≤ s`, and nonnegative `x`, the shifted geometric
mean never exceeds the arithmetic mean `(∑ i : Fin n, x i) / n`. -/
theorem shiftedGeomMean_le_arith_mean {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    shiftedGeomMean s x ≤ (∑ i : Fin n, x i) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ 1 / (n : ℝ) := fun _ _ ↦ by
    positivity
  have hw' : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ)) = 1 := by
    simp [Finset.sum_const, mul_inv_cancel₀ hn_ne]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x i + s := fun i _ ↦
    add_nonneg (hx i) hs
  have hamgm :=
    Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
      (fun _ ↦ 1 / (n : ℝ)) (fun i ↦ x i + s) hw hw' hz
  rw [Real.finsetProd_rpow Finset.univ (fun i ↦ x i + s) (fun i hi ↦ hz i hi) (1 / (n : ℝ))]
    at hamgm
  have harith :
      ∑ i : Fin n, (1 / (n : ℝ)) * (x i + s) = (∑ i : Fin n, x i) / (n : ℝ) + s := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  rw [harith] at hamgm
  rw [shiftedGeomMean_def]
  linarith

/-- Concrete witness for the shift `s = 10` on `![0, 30]`: the unshifted geometric mean collapses
to `0`, whereas `shiftedGeomMean 10 ![0, 30] = 10 < 15`, strictly below the arithmetic mean. -/
theorem shiftedGeomMean_ten_witness :
    shiftedGeomMean (10 : ℝ) ![0, (30 : ℝ)] = 10 ∧
      shiftedGeomMean (10 : ℝ) ![0, (30 : ℝ)] <
        (∑ i : Fin 2, (![0, (30 : ℝ)] : Fin 2 → ℝ) i) / (2 : ℝ) := by
  have hval : shiftedGeomMean (10 : ℝ) ![0, (30 : ℝ)] = 10 := by
    rw [shiftedGeomMean_def, Fin.prod_univ_two]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, Fin.sum_univ_two]
  norm_num

end ShiftedGeometricMean

/-! ### Binary classification metrics -/

section ClassificationMetrics

/-- Guarded classification accuracy `(tp + tn) / (tp + fp + fn + tn)` for confusion counts
`tp fp fn tn : ℕ`, returning `0` when the total sample count is zero. -/
noncomputable def accuracy (tp fp fn tn : ℕ) : ℝ :=
  if tp + fp + fn + tn = 0 then 0
  else ((tp + tn : ℕ) : ℝ) / ((tp + fp + fn + tn : ℕ) : ℝ)

/-- Definitional expansion of `accuracy`. -/
theorem accuracy_def (tp fp fn tn : ℕ) :
    accuracy tp fp fn tn =
      if tp + fp + fn + tn = 0 then 0
      else ((tp + tn : ℕ) : ℝ) / ((tp + fp + fn + tn : ℕ) : ℝ) :=
  rfl

/-- Guarded classification precision `tp / (tp + fp)` for true positives `tp` and false
positives `fp`, returning `0` when `tp + fp = 0`. -/
noncomputable def precision (tp fp : ℕ) : ℝ :=
  if tp + fp = 0 then 0 else (tp : ℝ) / ((tp + fp : ℕ) : ℝ)

/-- Definitional expansion of `precision`. -/
theorem precision_def (tp fp : ℕ) :
    precision tp fp = if tp + fp = 0 then 0 else (tp : ℝ) / ((tp + fp : ℕ) : ℝ) :=
  rfl

/-- Unfolding `precision` when at least one positive prediction occurs (`0 < tp + fp`). -/
theorem precision_of_pos {tp fp : ℕ} (hpos : 0 < tp + fp) :
    precision tp fp = (tp : ℝ) / ((tp + fp : ℕ) : ℝ) := by
  rw [precision_def]
  split_ifs with h
  · exact absurd h hpos.ne'
  · rfl

/-- Guarded classification recall `tp / (tp + fn)` for true positives `tp` and false negatives
`fn`, returning `0` when `tp + fn = 0`. -/
noncomputable def «recall» (tp fn : ℕ) : ℝ :=
  if tp + fn = 0 then 0 else (tp : ℝ) / ((tp + fn : ℕ) : ℝ)

/-- Definitional expansion of `«recall»`. -/
theorem recall_def (tp fn : ℕ) :
    «recall» tp fn = if tp + fn = 0 then 0 else (tp : ℝ) / ((tp + fn : ℕ) : ℝ) :=
  rfl

/-- Unfolding `«recall»` when at least one positive observation occurs (`0 < tp + fn`). -/
theorem recall_of_pos {tp fn : ℕ} (hact : 0 < tp + fn) :
    «recall» tp fn = (tp : ℝ) / ((tp + fn : ℕ) : ℝ) := by
  rw [recall_def]
  split_ifs with h
  · exact absurd h hact.ne'
  · rfl

/-- Guarded F1-score defined as the harmonic mean of `precision tp fp` and `«recall» tp fn`,
returning `0` when `precision tp fp + «recall» tp fn = 0`. -/
noncomputable def f1Score (tp fp fn : ℕ) : ℝ :=
  let p := precision tp fp
  let r := «recall» tp fn
  if p + r = 0 then 0 else 2 * p * r / (p + r)

/-- Definitional expansion of `f1Score`. -/
theorem f1Score_def (tp fp fn : ℕ) :
    f1Score tp fp fn =
      let p := precision tp fp
      let r := «recall» tp fn
      if p + r = 0 then 0 else 2 * p * r / (p + r) :=
  rfl

/-- Unconditional identification of `f1Score` with the totalized harmonic-mean quotient
`2 * precision * recall / (precision + recall)`. -/
theorem f1Score_eq_harmonicMean (tp fp fn : ℕ) :
    f1Score tp fp fn =
      2 * precision tp fp * «recall» tp fn / (precision tp fp + «recall» tp fn) := by
  rw [f1Score_def]
  dsimp only
  split_ifs with h
  · rw [h, div_zero]
  · rfl

/-- `accuracy tp fp fn tn` is nonnegative. -/
theorem accuracy_nonneg (tp fp fn tn : ℕ) : 0 ≤ accuracy tp fp fn tn := by
  rw [accuracy_def]
  split_ifs <;> positivity

/-- `accuracy tp fp fn tn` is at most `1`. -/
theorem accuracy_le_one (tp fp fn tn : ℕ) : accuracy tp fp fn tn ≤ 1 := by
  rw [accuracy_def]
  split_ifs with h
  · norm_num
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact_mod_cast (by omega : tp + tn ≤ tp + fp + fn + tn)

/-- `accuracy tp fp fn tn` takes values in `[0, 1]`. -/
theorem accuracy_mem_Icc (tp fp fn tn : ℕ) : accuracy tp fp fn tn ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨accuracy_nonneg tp fp fn tn, accuracy_le_one tp fp fn tn⟩

/-- `precision tp fp` is nonnegative. -/
theorem precision_nonneg (tp fp : ℕ) : 0 ≤ precision tp fp := by
  rw [precision_def]
  split_ifs <;> positivity

/-- `precision tp fp` is at most `1`. -/
theorem precision_le_one (tp fp : ℕ) : precision tp fp ≤ 1 := by
  rw [precision_def]
  split_ifs with h
  · norm_num
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact_mod_cast (by omega : tp ≤ tp + fp)

/-- `precision tp fp` takes values in `[0, 1]`. -/
theorem precision_mem_Icc (tp fp : ℕ) : precision tp fp ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨precision_nonneg tp fp, precision_le_one tp fp⟩

/-- `«recall» tp fn` is nonnegative. -/
theorem recall_nonneg (tp fn : ℕ) : 0 ≤ «recall» tp fn := by
  rw [recall_def]
  split_ifs <;> positivity

/-- `«recall» tp fn` is at most `1`. -/
theorem recall_le_one (tp fn : ℕ) : «recall» tp fn ≤ 1 := by
  rw [recall_def]
  split_ifs with h
  · norm_num
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact_mod_cast (by omega : tp ≤ tp + fn)

/-- `«recall» tp fn` takes values in `[0, 1]`. -/
theorem recall_mem_Icc (tp fn : ℕ) : «recall» tp fn ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨recall_nonneg tp fn, recall_le_one tp fn⟩

/-- `f1Score tp fp fn` is nonnegative. -/
theorem f1Score_nonneg (tp fp fn : ℕ) : 0 ≤ f1Score tp fp fn := by
  rw [f1Score_def]
  dsimp only
  have hp := precision_nonneg tp fp
  have hr := recall_nonneg tp fn
  split_ifs <;> positivity

private lemma f1Aux_pos_of_ne {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (h : p + r ≠ 0) : 0 < p + r :=
  lt_of_le_of_ne (add_nonneg hp hr) h.symm

/-- For every `tp fp fn : ℕ`, `f1Score tp fp fn ≤ max (precision tp fp) («recall» tp fn)`. -/
theorem f1Score_le_max_precision_recall (tp fp fn : ℕ) :
    f1Score tp fp fn ≤ max (precision tp fp) («recall» tp fn) := by
  rw [f1Score_def]
  dsimp only
  split_ifs with h
  · exact le_trans (precision_nonneg tp fp) (le_max_left _ _)
  · rw [div_le_iff₀ (f1Aux_pos_of_ne (precision_nonneg tp fp) (recall_nonneg tp fn) h)]
    rcases le_total (precision tp fp) («recall» tp fn) with hpr | hrp
    · rw [max_eq_right hpr]
      nlinarith [precision_nonneg tp fp, recall_nonneg tp fn]
    · rw [max_eq_left hrp]
      nlinarith [precision_nonneg tp fp, recall_nonneg tp fn]

/-- For every `tp fp fn : ℕ`, `min (precision tp fp) («recall» tp fn) ≤ f1Score tp fp fn`. -/
theorem min_precision_recall_le_f1Score (tp fp fn : ℕ) :
    min (precision tp fp) («recall» tp fn) ≤ f1Score tp fp fn := by
  rw [f1Score_def]
  dsimp only
  split_ifs with h
  · have hp0 : precision tp fp = 0 := by linarith [precision_nonneg tp fp, recall_nonneg tp fn]
    simp [hp0]
  · rw [le_div_iff₀ (f1Aux_pos_of_ne (precision_nonneg tp fp) (recall_nonneg tp fn) h)]
    rcases le_total (precision tp fp) («recall» tp fn) with hpr | hrp
    · rw [min_eq_left hpr]
      nlinarith [precision_nonneg tp fp, recall_nonneg tp fn]
    · rw [min_eq_right hrp]
      nlinarith [precision_nonneg tp fp, recall_nonneg tp fn]

/-- Harmonic-mean vs arithmetic-mean inequality: `f1Score` never exceeds the average of
`precision` and `«recall»`. -/
theorem f1Score_le_arith_mean (tp fp fn : ℕ) :
    f1Score tp fp fn ≤ (precision tp fp + «recall» tp fn) / 2 := by
  rw [f1Score_def]
  dsimp only
  split_ifs with h
  · exact div_nonneg (add_nonneg (precision_nonneg tp fp) (recall_nonneg tp fn)) (by norm_num)
  · rw [div_le_div_iff₀ (f1Aux_pos_of_ne (precision_nonneg tp fp) (recall_nonneg tp fn) h)
      (by norm_num)]
    nlinarith [sq_nonneg (precision tp fp - «recall» tp fn)]

/-- `f1Score tp fp fn` is at most `1`. -/
theorem f1Score_le_one (tp fp fn : ℕ) : f1Score tp fp fn ≤ 1 :=
  (f1Score_le_max_precision_recall tp fp fn).trans
    (max_le (precision_le_one tp fp) (recall_le_one tp fn))

/-- `f1Score tp fp fn` takes values in `[0, 1]`. -/
theorem f1Score_mem_Icc (tp fp fn : ℕ) : f1Score tp fp fn ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨f1Score_nonneg tp fp fn, f1Score_le_one tp fp fn⟩

/-- Closed-form equivalence of `f1Score` with `2 * tp / (2 * tp + fp + fn)` whenever both
predicted positives (`0 < tp + fp`) and actual positives (`0 < tp + fn`) are positive. -/
theorem f1Score_eq_two_mul_tp_div {tp fp fn : ℕ} (hpos : 0 < tp + fp) (hact : 0 < tp + fn) :
    f1Score tp fp fn = 2 * (tp : ℝ) / (2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ)) := by
  rw [f1Score_eq_harmonicMean, precision_of_pos hpos, recall_of_pos hact]
  by_cases htp : tp = 0
  · simp [htp]
  · have htp_pos : (0 : ℝ) < (tp : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero htp)
    have h1 : (0 : ℝ) < (tp : ℝ) + (fp : ℝ) := by exact_mod_cast hpos
    have h2 : (0 : ℝ) < (tp : ℝ) + (fn : ℝ) := by exact_mod_cast hact
    have hsum_ne : (tp : ℝ) / ((tp + fp : ℕ) : ℝ) + (tp : ℝ) / ((tp + fn : ℕ) : ℝ) ≠ 0 := by
      push_cast
      positivity
    have hden_ne : 2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h1.ne', h2.ne', hsum_ne, hden_ne]
    ring

/-- Concrete non-degenerate confusion-matrix witness `(tp, fp, fn, tn) = (7, 14, 3, 76)` verifying
exact values of `accuracy`, `precision`, `«recall»`, and `f1Score`. -/
theorem classification_metrics_witness :
    accuracy 7 14 3 76 = 83 / 100 ∧
      precision 7 14 = 1 / 3 ∧
      «recall» 7 3 = 7 / 10 ∧
      f1Score 7 14 3 = 14 / 31 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [accuracy_def]
    norm_num
  · rw [precision_of_pos (by decide)]
    norm_num
  · rw [recall_of_pos (by decide)]
    norm_num
  · rw [f1Score_eq_two_mul_tp_div (by decide) (by decide)]
    norm_num

end ClassificationMetrics

end Papers.arxiv_2604_09031
