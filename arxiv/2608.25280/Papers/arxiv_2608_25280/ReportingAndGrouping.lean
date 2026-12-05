module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.ERGMModel

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Thresholded Reporting, Coefficient Grouping, and Simulation Metrics for Elastic-Net ERGMs

This module formalizes the post-fitting decision-theoretic reporting rule, the zero posterior mass
property on coordinate hyperplanes, the pseudolikelihood and full-likelihood elastic-net
coefficient-grouping theorems, and the Monte Carlo simulation evaluation metrics from Sections 4
and 5 of Han, Modisette, Li, and Haque (`arXiv:2608.25280v1`).

## Main declarations

* `coordHyperplane`, `volume_coordHyperplane_eq_zero`,
  `ergmPosteriorMeasure_coordHyperplane_eq_zero`:
  Lebesgue and elastic-net ERGM posterior nullity of coordinate hyperplanes $\{\theta_j = 0\}$.
* `practicalActivityEvent`, `activityProb`, `ergmPosteriorActivityProb`, `reportingLoss`,
  `posteriorReportingRisk`, `posteriorReportingRisk_true_eq`, `posteriorReportingRisk_false_eq`,
  `posteriorReportingRisk_true_lt_false_iff`, `ergmPosteriorReportingRisk_true_lt_false_iff`,
  `reportingCutoff_ninety_iff`, `empActivityProb`:
  **Proposition 3**, characterizing the Bayes-optimal
  thresholded activity decision rule $p_j(\delta) > c_{\mathrm{FP}} / (c_{\mathrm{FP}} +
  c_{\mathrm{FN}})$, its $0.90$ simulation cutoff $c_{\mathrm{FP}} = 9 c_{\mathrm{FN}}$, and the
  empirical Monte Carlo reporting summary $\widehat{p}_j(\delta)$.
* `logisticProb`, `logisticLoss`, `plElasticNetObj`, `plElasticNetObj_kkt_of_ne_zero`,
  `abs_sub_le_of_isMinOn_plElasticNetObj`, `eq_of_eq_col_plElasticNetObj`,
  `standardized_col_diff_norm_sq`, `ergmLogPseudoLik_neg_add_penalty_eq_plElasticNetObj`:
  **Proposition 4**, KKT optimality, $\ell_1/\ell_2$
  pseudolikelihood coefficient-grouping bounds, equality of same-sign nonzero estimates under
  identical design columns, standardized design correlation identity, and specialization to
  `ergmLogPseudoLik`.
* `ergmStatMean`, `hasDerivAt_log_ergmPartition_coord`, `ergmNegLogPost_kkt_of_ne_zero`,
  `statDiffRange`, `ergmMAP_grouping_eq`, `abs_sub_le_of_isMinOn_ergmNegLogPost`,
  `abs_sub_le_of_isMaxOn_ergmPosteriorDensity`, `eq_of_const_stat_diff`:
  **Theorem 4**, exact full-likelihood MAP
  difference identity $2\lambda_2(\widehat{\theta}_j - \widehat{\theta}_k) = g_{jk}(y) -
  \mathbb{E}_{\widehat{\theta}}\{g_{jk}(Y)\}$, range bound $D_{jk} / (2\lambda_2)$, and exact
  coefficient equality when $s_j - s_k$ is constant on $\mathcal{Y}$.
* `subsetMSE`, `subsetMSE_union_disjoint`, `reportedActiveSet`, `truePositives`,
  `falsePositives`, `truePositiveRate`, `falsePositiveRate`, `falseDiscoveryRate`:
  Monte Carlo simulation error decomposition and active-set classification metrics from Section 5.2.

## Source correspondence

* `main.tex` (`\label{sec:theory}`, Section 4;
  `\label{sec:simulation}`, Section 5.2; and Appendix Sections 7.4–7.6):
  - Coordinate hyperplane nullity (`\Pi(\theta_j = 0 \mid y) = 0`):
    `ergmPosteriorMeasure_coordHyperplane_eq_zero`.
  - Proposition 3, Appendix `\label{app:proof-reporting}`:
    `posteriorReportingRisk_true_lt_false_iff`, `ergmPosteriorReportingRisk_true_lt_false_iff`,
    `posteriorReportingRisk_true_le_false_iff`, `reportingCutoff_ninety_iff`, `empActivityProb`.
  - Proposition 4, Appendix `\label{app:pl-grouping-proof}`:
    `plElasticNetObj_kkt_of_ne_zero`, `abs_sub_le_of_isMinOn_plElasticNetObj`,
    `eq_of_eq_col_plElasticNetObj`, `standardized_col_diff_norm_sq`,
    `ergmLogPseudoLik_neg_add_penalty_eq_plElasticNetObj`.
  - Theorem 4, Appendix
    `\label{app:full-likelihood-grouping-proof}`: `ergmMAP_grouping_eq`,
    `abs_sub_le_of_isMinOn_ergmNegLogPost`, `abs_sub_le_of_isMaxOn_ergmPosteriorDensity`,
    `eq_of_const_stat_diff`.
  - Section 5.2 simulation evaluation metrics: `subsetMSE`, `subsetMSE_union_disjoint`,
    `truePositives_add_falsePositives`, `truePositiveRate_le_one`, `falseDiscoveryRate_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_25280

/-! ### 1. Zero Posterior Mass on Coordinate Hyperplanes -/

/-- The coordinate hyperplane $\{\theta \in \mathbb{R}^p : \theta_j = 0\}$. -/
def coordHyperplane (p : ℕ) (j : Fin p) : Set (Fin p → ℝ) :=
  {θ : Fin p → ℝ | θ j = 0}
theorem coordHyperplane_def (p : ℕ) (j : Fin p) :
    coordHyperplane p j = {θ : Fin p → ℝ | θ j = 0} := rfl

@[simp, grind =]
theorem mem_coordHyperplane {p : ℕ} {j : Fin p} {θ : Fin p → ℝ} :
    θ ∈ coordHyperplane p j ↔ θ j = 0 := Iff.rfl

/-- Measurability of `coordHyperplane p j`. -/
theorem measurableSet_coordHyperplane (p : ℕ) (j : Fin p) :
    MeasurableSet (coordHyperplane p j) :=
  (measurableSet_singleton 0).preimage (measurable_pi_apply j)

/-- Lebesgue measure on $\mathbb{R}^p$ assigns zero mass to every coordinate hyperplane
$\{\theta_j = 0\}$. -/
theorem volume_coordHyperplane_eq_zero (p : ℕ) (j : Fin p) :
    (volume : Measure (Fin p → ℝ)) (coordHyperplane p j) = 0 := by
  have hpi : coordHyperplane p j =
      Set.univ.pi (Function.update (fun _ : Fin p ↦ Set.univ) j {0}) := by
    ext θ; simp only [mem_coordHyperplane, mem_univ_pi]
    refine ⟨fun hj i ↦ ?_, fun hall ↦ by simpa using hall j⟩
    by_cases hi : i = j
    · subst hi; simp [hj]
    · simp [hi]
  rw [hpi, MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp

/-- Continuous elastic-net ERGM posterior assigns zero probability mass to every coordinate
hyperplane: $\Pi(\theta_j = 0 \mid y) = 0$ (Section 4). -/
theorem ergmPosteriorMeasure_coordHyperplane_eq_zero {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (j : Fin p) :
    ergmPosteriorMeasure s y lam1 lam2 (coordHyperplane p j) = 0 := by
  rw [ergmPosteriorMeasure_eq_withDensity s y hlam1 hlam2,
    withDensity_apply _ (measurableSet_coordHyperplane p j)]
  exact setLIntegral_measure_zero _ _ (volume_coordHyperplane_eq_zero p j)

/-! ### 2. Decision-Theoretic Bayes Reporting Rule (Proposition 3) -/

/-- Practical-activity event $A_j(\delta) = \{\theta \in \mathbb{R}^p : |\theta_j| > \delta\}$
for threshold $\delta > 0$. -/
def practicalActivityEvent (p : ℕ) (δ : ℝ) (j : Fin p) : Set (Fin p → ℝ) :=
  {θ : Fin p → ℝ | δ < |θ j|}
theorem practicalActivityEvent_def (p : ℕ) (δ : ℝ) (j : Fin p) :
    practicalActivityEvent p δ j = {θ : Fin p → ℝ | δ < |θ j|} := rfl

@[simp, grind =]
theorem mem_practicalActivityEvent {p : ℕ} {δ : ℝ} {j : Fin p} {θ : Fin p → ℝ} :
    θ ∈ practicalActivityEvent p δ j ↔ δ < |θ j| := Iff.rfl

/-- Measurability of `practicalActivityEvent p δ j`. -/
theorem measurableSet_practicalActivityEvent (p : ℕ) (δ : ℝ) (j : Fin p) :
    MeasurableSet (practicalActivityEvent p δ j) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply j))

/-- Posterior practical-activity probability $p_j(\delta) = \Pi\{A_j(\delta)\}$ under a
posterior measure $\Pi$ on $\mathbb{R}^p$. -/
def activityProb {p : ℕ} (PiMeas : Measure (Fin p → ℝ)) (δ : ℝ) (j : Fin p) : ℝ :=
  PiMeas.real (practicalActivityEvent p δ j)
theorem activityProb_def {p : ℕ} (PiMeas : Measure (Fin p → ℝ)) (δ : ℝ) (j : Fin p) :
    activityProb PiMeas δ j = PiMeas.real (practicalActivityEvent p δ j) := rfl

/-- Practical-activity probability under the elastic-net ERGM posterior `ergmPosteriorMeasure`. -/
def ergmPosteriorActivityProb {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 δ : ℝ) (j : Fin p) : ℝ :=
  activityProb (ergmPosteriorMeasure s y lam1 lam2) δ j
theorem ergmPosteriorActivityProb_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 δ : ℝ) (j : Fin p) :
    ergmPosteriorActivityProb s y lam1 lam2 δ j =
      activityProb (ergmPosteriorMeasure s y lam1 lam2) δ j := rfl

/-- False-positive / false-negative loss function for reporting action $d \in \{\mathrm{false},
\mathrm{true}\}$ at threshold $\delta$:
$L(d, \theta_j) = c_{\mathrm{FP}} \mathbb{I}\{d = 1, |\theta_j| \le \delta\} +
c_{\mathrm{FN}} \mathbb{I}\{d = 0, |\theta_j| > \delta\}$. -/
def reportingLoss (cFP cFN δ : ℝ) (d : Bool) (θj : ℝ) : ℝ :=
  (if d && !decide (δ < |θj|) then cFP else 0) + (if !d && decide (δ < |θj|) then cFN else 0)
theorem reportingLoss_def (cFP cFN δ : ℝ) (d : Bool) (θj : ℝ) :
    reportingLoss cFP cFN δ d θj =
      (if d && !decide (δ < |θj|) then cFP else 0) +
        (if !d && decide (δ < |θj|) then cFN else 0) := rfl

/-- Posterior expected reporting risk $R(d_j \mid y) = \int L(d_j, \theta_j)\,d\Pi(\theta)$. -/
def posteriorReportingRisk {p : ℕ} (PiMeas : Measure (Fin p → ℝ))
    (cFP cFN δ : ℝ) (j : Fin p) (d : Bool) : ℝ :=
  ∫ θ : Fin p → ℝ, reportingLoss cFP cFN δ d (θ j) ∂PiMeas
theorem posteriorReportingRisk_def {p : ℕ} (PiMeas : Measure (Fin p → ℝ))
    (cFP cFN δ : ℝ) (j : Fin p) (d : Bool) :
    posteriorReportingRisk PiMeas cFP cFN δ j d =
      ∫ θ : Fin p → ℝ, reportingLoss cFP cFN δ d (θ j) ∂PiMeas := rfl

/-- Closed-form posterior risk of reporting term $j$ as active ($d_j = 1$):
$R(d_j = 1 \mid y) = c_{\mathrm{FP}} \{1 - p_j(\delta)\}$
(Appendix `\label{app:proof-reporting}`). -/
theorem posteriorReportingRisk_true_eq {p : ℕ} (PiMeas : Measure (Fin p → ℝ))
    [IsProbabilityMeasure PiMeas] (cFP cFN δ : ℝ) (j : Fin p) :
    posteriorReportingRisk PiMeas cFP cFN δ j true = cFP * (1 - activityProb PiMeas δ j) := by
  rw [posteriorReportingRisk_def, activityProb_def]
  have hA : MeasurableSet (practicalActivityEvent p δ j) :=
    measurableSet_practicalActivityEvent p δ j
  have hpt : (fun θ : Fin p → ℝ ↦ reportingLoss cFP cFN δ true (θ j)) =
      (practicalActivityEvent p δ j)ᶜ.indicator (fun _ ↦ cFP) := by
    ext θ; by_cases h : δ < |θ j| <;> simp [reportingLoss_def, h]
  have hcomp := measureReal_add_measureReal_compl (μ := PiMeas) hA
  simp [Measure.real, measure_univ] at hcomp
  rw [hpt, integral_indicator hA.compl, setIntegral_const, smul_eq_mul, mul_comm]
  congr 1; rw [Measure.real, Measure.real]; linarith

/-- Closed-form posterior risk of not reporting term $j$ ($d_j = 0$):
$R(d_j = 0 \mid y) = c_{\mathrm{FN}} p_j(\delta)$ (Appendix `\label{app:proof-reporting}`). -/
theorem posteriorReportingRisk_false_eq {p : ℕ} (PiMeas : Measure (Fin p → ℝ))
    (cFP cFN δ : ℝ) (j : Fin p) :
    posteriorReportingRisk PiMeas cFP cFN δ j false = cFN * activityProb PiMeas δ j := by
  rw [posteriorReportingRisk_def, activityProb_def]
  have hA : MeasurableSet (practicalActivityEvent p δ j) :=
    measurableSet_practicalActivityEvent p δ j
  have hpt : (fun θ : Fin p → ℝ ↦ reportingLoss cFP cFN δ false (θ j)) =
      (practicalActivityEvent p δ j).indicator (fun _ ↦ cFN) := by
    ext θ; by_cases h : δ < |θ j| <;> simp [reportingLoss_def, h]
  rw [hpt, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Proposition 3** (`\label{prop:reporting-decision}`, Bayes reporting rule): for
$c_{\mathrm{FP}}, c_{\mathrm{FN}} > 0$, reporting term $j$ as active strictly lowers posterior
expected loss if and only if $p_j(\delta) > \frac{c_{\mathrm{FP}}}{c_{\mathrm{FP}} +
c_{\mathrm{FN}}}$. -/
theorem posteriorReportingRisk_true_lt_false_iff {p : ℕ} (PiMeas : Measure (Fin p → ℝ))
    [IsProbabilityMeasure PiMeas] {cFP cFN : ℝ} (hcFP : 0 < cFP) (hcFN : 0 < cFN)
    (δ : ℝ) (j : Fin p) :
    posteriorReportingRisk PiMeas cFP cFN δ j true <
        posteriorReportingRisk PiMeas cFP cFN δ j false ↔
      cFP / (cFP + cFN) < activityProb PiMeas δ j := by
  rw [posteriorReportingRisk_true_eq, posteriorReportingRisk_false_eq, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Specialization of **Proposition 3** to the elastic-net
ERGM posterior measure `ergmPosteriorMeasure s y lam1 lam2` for `0 < lam1` and `0 < lam2`. -/
theorem ergmPosteriorReportingRisk_true_lt_false_iff {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {cFP cFN : ℝ} (hcFP : 0 < cFP) (hcFN : 0 < cFN) (δ : ℝ) (j : Fin p) :
    posteriorReportingRisk (ergmPosteriorMeasure s y lam1 lam2) cFP cFN δ j true <
        posteriorReportingRisk (ergmPosteriorMeasure s y lam1 lam2) cFP cFN δ j false ↔
      cFP / (cFP + cFN) < ergmPosteriorActivityProb s y lam1 lam2 δ j := by
  have : IsProbabilityMeasure (ergmPosteriorMeasure s y lam1 lam2) :=
    isProbabilityMeasure_ergmPosteriorMeasure s y hlam1 hlam2
  exact posteriorReportingRisk_true_lt_false_iff _ hcFP hcFN δ j

/-- Weak inequality version of **Proposition 3**:
$R(d_j = 1 \mid y) \le R(d_j = 0 \mid y) \iff p_j(\delta) \ge
\frac{c_{\mathrm{FP}}}{c_{\mathrm{FP}} + c_{\mathrm{FN}}}$. -/
theorem posteriorReportingRisk_true_le_false_iff {p : ℕ} (PiMeas : Measure (Fin p → ℝ))
    [IsProbabilityMeasure PiMeas] {cFP cFN : ℝ} (hcFP : 0 < cFP) (hcFN : 0 < cFN)
    (δ : ℝ) (j : Fin p) :
    posteriorReportingRisk PiMeas cFP cFN δ j true ≤
        posteriorReportingRisk PiMeas cFP cFN δ j false ↔
      cFP / (cFP + cFN) ≤ activityProb PiMeas δ j := by
  rw [posteriorReportingRisk_true_eq, posteriorReportingRisk_false_eq, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Indifference characterization in **Proposition 3**:
$R(d_j = 1 \mid y) = R(d_j = 0 \mid y) \iff p_j(\delta) =
\frac{c_{\mathrm{FP}}}{c_{\mathrm{FP}} + c_{\mathrm{FN}}}$. -/
theorem posteriorReportingRisk_true_eq_false_iff {p : ℕ} (PiMeas : Measure (Fin p → ℝ))
    [IsProbabilityMeasure PiMeas] {cFP cFN : ℝ} (hcFP : 0 < cFP) (hcFN : 0 < cFN)
    (δ : ℝ) (j : Fin p) :
    posteriorReportingRisk PiMeas cFP cFN δ j true =
        posteriorReportingRisk PiMeas cFP cFN δ j false ↔
      activityProb PiMeas δ j = cFP / (cFP + cFN) := by
  rw [posteriorReportingRisk_true_eq, posteriorReportingRisk_false_eq, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- Cutoff calibration in **Proposition 3**: for
$c_{\mathrm{FN}} > 0$, the threshold $0.90 = 9 / 10$ corresponds to $c_{\mathrm{FP}} =
9 c_{\mathrm{FN}}$. -/
theorem reportingCutoff_ninety_iff {cFP cFN : ℝ} (hcFN : 0 < cFN) :
    cFP / (cFP + cFN) = (9 / 10 : ℝ) ↔ cFP = 9 * cFN := by
  constructor
  · intro h
    have hne : cFP + cFN ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h
      norm_num at h
    rw [div_eq_iff hne] at h
    linarith
  · rintro rfl
    have hne : 9 * cFN + cFN ≠ 0 := by linarith
    field_simp [hne]
    ring

/-- Empirical Monte Carlo activity summary
$\widehat{p}_j(\delta) = \frac{1}{B} \sum_{b=1}^B \mathbb{I}\{|\theta_j^{(b)}| > \delta\}$
computed from $B$ posterior draws (Section 4.1). -/
def empActivityProb {B p : ℕ} (draws : Fin B → Fin p → ℝ) (δ : ℝ) (j : Fin p) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, if δ < |draws b j| then (1 : ℝ) else 0
theorem empActivityProb_def {B p : ℕ} (draws : Fin B → Fin p → ℝ) (δ : ℝ) (j : Fin p) :
    empActivityProb draws δ j =
      (B : ℝ)⁻¹ * ∑ b : Fin B, if δ < |draws b j| then (1 : ℝ) else 0 := rfl

/-- Nonnegativity of `empActivityProb`. -/
theorem empActivityProb_nonneg {B p : ℕ} (draws : Fin B → Fin p → ℝ) (δ : ℝ) (j : Fin p) :
    0 ≤ empActivityProb draws δ j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Unit upper bound `empActivityProb ≤ 1` for `1 ≤ B`. -/
theorem empActivityProb_le_one {B p : ℕ} (hB : 1 ≤ B) (draws : Fin B → Fin p → ℝ)
    (δ : ℝ) (j : Fin p) :
    empActivityProb draws δ j ≤ 1 := by
  rw [empActivityProb_def]
  have hsum : (∑ b : Fin B, if δ < |draws b j| then (1 : ℝ) else 0) ≤ B := by
    calc ∑ b : Fin B, (if δ < |draws b j| then (1 : ℝ) else 0)
      _ ≤ ∑ _b : Fin B, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = B := by simp
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  calc (B : ℝ)⁻¹ * ∑ b : Fin B, (if δ < |draws b j| then (1 : ℝ) else 0)
    _ ≤ (B : ℝ)⁻¹ * B := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB_pos.le)
    _ = 1 := inv_mul_cancel₀ hB_pos.ne'

/-! ### 3. Pseudolikelihood Coefficient Grouping (Proposition 4) -/

/-- Logistic conditional probability $\mu(z) = \frac{\exp(z)}{1 + \exp(z)}$ (Appendix
`\label{app:pl-grouping-proof}`). -/
def logisticProb (z : ℝ) : ℝ :=
  Real.exp z / (1 + Real.exp z)
theorem logisticProb_def (z : ℝ) :
    logisticProb z = Real.exp z / (1 + Real.exp z) := rfl

/-- Strict positivity $0 < \mu(z)$ of the logistic probability. -/
theorem logisticProb_pos (z : ℝ) : 0 < logisticProb z :=
  div_pos (Real.exp_pos z) (by linarith [Real.exp_pos z])

/-- Strict upper bound $\mu(z) < 1$ of the logistic probability. -/
theorem logisticProb_lt_one (z : ℝ) : logisticProb z < 1 := by
  rw [logisticProb_def, div_lt_one (by linarith [Real.exp_pos z])]
  linarith

/-- Residual bound $|y - \mu(z)| \le 1$ whenever $0 \le y \le 1$. -/
theorem abs_sub_logisticProb_le_one {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) (z : ℝ) :
    |y - logisticProb z| ≤ 1 := by
  have hp₀ := (logisticProb_pos z).le
  have hp₁ := (logisticProb_lt_one z).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Logistic negative log-likelihood term $\ell_{\mathrm{log}}(z, y) = \log(1 + \exp(z)) - y z$. -/
def logisticLoss (z y : ℝ) : ℝ :=
  Real.log (1 + Real.exp z) - y * z
theorem logisticLoss_def (z y : ℝ) :
    logisticLoss z y = Real.log (1 + Real.exp z) - y * z := rfl

/-- Derivative $\frac{d}{dz} \ell_{\mathrm{log}}(z, y) = \mu(z) - y$. -/
theorem hasDerivAt_logisticLoss (z y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ logisticLoss t y) (logisticProb z - y) z := by
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp z) z :=
    (Real.hasDerivAt_exp z).const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
      (Real.exp z / (1 + Real.exp z)) z :=
    hexp.log (by linarith [Real.exp_pos z])
  have hlin : HasDerivAt (fun t : ℝ ↦ y * t) y z := by
    simpa using (hasDerivAt_id z).const_mul y
  simpa only [logisticLoss_def, logisticProb_def] using hlog.fun_sub hlin

/-- Coordinate sign function $\mathrm{sign}(x) \in \{-1, 0, 1\}$ for subgradient KKT
conditions of $\ell_1$-penalized objectives. -/
def coordSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0
theorem coordSign_def (x : ℝ) :
    coordSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

@[simp, grind =]
theorem coordSign_of_pos {x : ℝ} (hx : 0 < x) : coordSign x = 1 := by
  simp [coordSign_def, hx]

@[simp, grind =]
theorem coordSign_of_neg {x : ℝ} (hx : x < 0) : coordSign x = -1 := by
  simp [coordSign_def, hx, not_lt.mpr hx.le]

/-- For nonzero coordinates $x, y \neq 0$, `coordSign x = coordSign y ↔ 0 < x * y`. -/
theorem coordSign_eq_iff_mul_pos {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    coordSign x = coordSign y ↔ 0 < x * y := by
  rcases lt_trichotomy x 0 with hxn | rfl | hxp <;>
    rcases lt_trichotomy y 0 with hyn | rfl | hyp
  · simp [hxn, hyn, mul_pos_of_neg_of_neg hxn hyn]
  · exact (hy rfl).elim
  · rw [coordSign_of_neg hxn, coordSign_of_pos hyp]
    refine ⟨fun h ↦ by norm_num at h,
      fun h ↦ absurd h (not_lt.mpr (mul_neg_of_neg_of_pos hxn hyp).le)⟩
  · exact (hx rfl).elim
  · exact (hy rfl).elim
  · exact (hx rfl).elim
  · rw [coordSign_of_pos hxp, coordSign_of_neg hyn]
    refine ⟨fun h ↦ by norm_num at h,
      fun h ↦ absurd h (not_lt.mpr (mul_neg_of_pos_of_neg hxp hyn).le)⟩
  · exact (hy rfl).elim
  · simp [hxp, hyp, mul_pos hxp hyp]

/-- Elastic-net penalized logistic pseudolikelihood objective
$Q_{\mathrm{PL}}(\theta) = \sum_{m=1}^M [\log(1 + \exp(x_m^\top \theta)) - y_m x_m^\top \theta] +
\lambda_1 \|\theta\|_1 + \lambda_2 \|\theta\|_2^2$ (Appendix `\label{app:pl-grouping-proof}`). -/
def plElasticNetObj {M p : ℕ} (X : Fin M → Fin p → ℝ) (y : Fin M → ℝ)
    (lam1 lam2 : ℝ) (θ : Fin p → ℝ) : ℝ :=
  (∑ m : Fin M, logisticLoss (dotProduct (X m) θ) (y m)) + elasticNetPenalty lam1 lam2 θ
theorem plElasticNetObj_def {M p : ℕ} (X : Fin M → Fin p → ℝ) (y : Fin M → ℝ)
    (lam1 lam2 : ℝ) (θ : Fin p → ℝ) :
    plElasticNetObj X y lam1 lam2 θ =
      (∑ m : Fin M, logisticLoss (dotProduct (X m) θ) (y m)) + elasticNetPenalty lam1 lam2 θ := rfl

private lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt abs (coordSign x) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [coordSign_of_neg hlt]
    have hev : abs =ᶠ[nhds x] fun t : ℝ ↦ -t := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact abs_of_neg ht
    exact ((hasDerivAt_id x).neg).congr_of_eventuallyEq hev
  · exact (hx rfl).elim
  · rw [coordSign_of_pos hgt]
    have hev : abs =ᶠ[nhds x] fun t : ℝ ↦ t := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact abs_of_pos ht
    exact (hasDerivAt_id x).congr_of_eventuallyEq hev

private lemma hasDerivAt_elasticNetPenalty_coord {p : ℕ} (lam1 lam2 : ℝ) (θ : Fin p → ℝ)
    (j : Fin p) (hj : θ j ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ elasticNetPenalty lam1 lam2 (Function.update θ j t))
      (lam1 * coordSign (θ j) + 2 * lam2 * θ j) (θ j) := by
  let c : ℝ := lam1 * (∑ i ∈ Finset.univ.erase j, |θ i|) +
    lam2 * (∑ i ∈ Finset.univ.erase j, (θ i) ^ 2)
  have heq : (fun t : ℝ ↦ elasticNetPenalty lam1 lam2 (Function.update θ j t)) =
      fun t : ℝ ↦ (lam1 * |t| + lam2 * t ^ 2) + c := by
    ext t
    simp only [elasticNetPenalty_def, c]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ |Function.update θ j t i|) (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ (Function.update θ j t i) ^ 2)
        (Finset.mem_univ j)]
    simp only [Function.update_self]
    have h1 : ∑ i ∈ Finset.univ.erase j, |Function.update θ j t i| =
        ∑ i ∈ Finset.univ.erase j, |θ i| :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    have h2 : ∑ i ∈ Finset.univ.erase j, (Function.update θ j t i) ^ 2 =
        ∑ i ∈ Finset.univ.erase j, (θ i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [h1, h2]; ring
  rw [heq]
  have hd1 : HasDerivAt (fun t : ℝ ↦ lam1 * |t|) (lam1 * coordSign (θ j)) (θ j) :=
    (hasDerivAt_abs_of_ne_zero hj).const_mul lam1
  have hd2 : HasDerivAt (fun t : ℝ ↦ lam2 * t ^ 2) (2 * lam2 * θ j) (θ j) := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ j) (θ j) := by
      simpa using (hasDerivAt_id (θ j)).fun_pow 2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hpow.const_mul lam2
  exact (hd1.add hd2).add_const c

private lemma hasDerivAt_dotProduct_update {p : ℕ} (x θ : Fin p → ℝ) (j : Fin p) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ dotProduct x (Function.update θ j t)) (x j) t₀ := by
  let c : ℝ := ∑ i ∈ Finset.univ.erase j, x i * θ i
  have heq : (fun t : ℝ ↦ dotProduct x (Function.update θ j t)) = fun t : ℝ ↦ x j * t + c := by
    ext t
    simp only [dotProduct, c]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i * Function.update θ j t i)
      (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [heq]
  have hmul : HasDerivAt (fun t : ℝ ↦ x j * t) (x j) t₀ := by
    simpa using (hasDerivAt_id t₀).const_mul (x j)
  exact hmul.add_const c

/-- KKT first-order optimality equation for a nonzero coordinate $\widehat{\theta}_j^{\mathrm{PL}}
\neq 0$ of a global minimizer of `plElasticNetObj`:
$\sum_{m=1}^M \{\mu_m(\widehat{\theta}^{\mathrm{PL}}) - y_m\} x_{mj} +
\lambda_1 \mathrm{sign}(\widehat{\theta}_j^{\mathrm{PL}}) +
2\lambda_2 \widehat{\theta}_j^{\mathrm{PL}} = 0$ (Appendix `\label{app:pl-grouping-proof}`). -/
theorem plElasticNetObj_kkt_of_ne_zero {M p : ℕ} {X : Fin M → Fin p → ℝ} {y : Fin M → ℝ}
    {lam1 lam2 : ℝ} {θhat : Fin p → ℝ}
    (hmin : IsMinOn (plElasticNetObj X y lam1 lam2) Set.univ θhat)
    {j : Fin p} (hj : θhat j ≠ 0) :
    (∑ m : Fin M, (logisticProb (dotProduct (X m) θhat) - y m) * X m j) +
      lam1 * coordSign (θhat j) + 2 * lam2 * θhat j = 0 := by
  let f : ℝ → ℝ := fun t ↦ plElasticNetObj X y lam1 lam2 (Function.update θhat j t)
  have hf_min : IsLocalMin f (θhat j) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa [f, Function.update_eq_self] using hmin (Set.mem_univ (Function.update θhat j t))
  have hterm : ∀ m : Fin M,
      HasDerivAt (fun t : ℝ ↦ logisticLoss (dotProduct (X m) (Function.update θhat j t)) (y m))
        ((logisticProb (dotProduct (X m) θhat) - y m) * X m j) (θhat j) := fun m ↦ by
    have hcomp := (hasDerivAt_logisticLoss (dotProduct (X m) (Function.update θhat j (θhat j)))
      (y m)).comp (θhat j) (hasDerivAt_dotProduct_update (X m) θhat j (θhat j))
    simpa [Function.comp_def, Function.update_eq_self] using hcomp
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ m : Fin M, logisticLoss (dotProduct (X m) (Function.update θhat j t)) (y m))
      (∑ m : Fin M, (logisticProb (dotProduct (X m) θhat) - y m) * X m j) (θhat j) :=
    HasDerivAt.fun_sum fun m _ ↦ hterm m
  have hf_deriv : HasDerivAt f
      ((∑ m : Fin M, (logisticProb (dotProduct (X m) θhat) - y m) * X m j) +
        (lam1 * coordSign (θhat j) + 2 * lam2 * θhat j)) (θhat j) :=
    hsum.add (hasDerivAt_elasticNetPenalty_coord lam1 lam2 θhat j hj)
  have h0 := hf_min.hasDerivAt_eq_zero hf_deriv
  linarith

/-- **Proposition 4** (`\label{prop:pl-grouping}`, pseudolikelihood coefficient grouping):
for `0 < lam2` and binary responses $y_m \in [0, 1]$, any two nonzero coordinates $j, k$ of a
minimizer $\widehat{\theta}^{\mathrm{PL}}$ of `plElasticNetObj` having the same sign satisfy
$|\widehat{\theta}_j^{\mathrm{PL}} - \widehat{\theta}_k^{\mathrm{PL}}| \le
\frac{\|X_j - X_k\|_1}{2\lambda_2} \le \frac{\sqrt{M}\,\|X_j - X_k\|_2}{2\lambda_2}$. -/
theorem abs_sub_le_of_isMinOn_plElasticNetObj {M p : ℕ} {X : Fin M → Fin p → ℝ} {y : Fin M → ℝ}
    (hy₀ : ∀ m, 0 ≤ y m) (hy₁ : ∀ m, y m ≤ 1)
    {lam1 lam2 : ℝ} (hlam2 : 0 < lam2) {θhat : Fin p → ℝ}
    (hmin : IsMinOn (plElasticNetObj X y lam1 lam2) Set.univ θhat)
    {j k : Fin p} (hj : θhat j ≠ 0) (hk : θhat k ≠ 0)
    (hsign : coordSign (θhat j) = coordSign (θhat k)) :
    |θhat j - θhat k| ≤ (∑ m : Fin M, |X m j - X m k|) / (2 * lam2) ∧
      (∑ m : Fin M, |X m j - X m k|) / (2 * lam2) ≤
        (Real.sqrt (M : ℝ) * Real.sqrt (∑ m : Fin M, (X m j - X m k) ^ 2)) / (2 * lam2) := by
  have hkkt_j := plElasticNetObj_kkt_of_ne_zero hmin hj
  have hkkt_k := plElasticNetObj_kkt_of_ne_zero hmin hk
  have hdiff_eq : 2 * lam2 * (θhat j - θhat k) =
      ∑ m : Fin M, (y m - logisticProb (dotProduct (X m) θhat)) * (X m j - X m k) := by
    have hsub : ((∑ m : Fin M, (logisticProb (dotProduct (X m) θhat) - y m) * X m j) +
        lam1 * coordSign (θhat j) + 2 * lam2 * θhat j) -
        ((∑ m : Fin M, (logisticProb (dotProduct (X m) θhat) - y m) * X m k) +
        lam1 * coordSign (θhat k) + 2 * lam2 * θhat k) = 0 := by
      rw [hkkt_j, hkkt_k, sub_zero]
    rw [hsign] at hsub
    have hlin : (∑ m : Fin M, (logisticProb (dotProduct (X m) θhat) - y m) * X m k) -
        (∑ m : Fin M, (logisticProb (dotProduct (X m) θhat) - y m) * X m j) =
        ∑ m : Fin M, (y m - logisticProb (dotProduct (X m) θhat)) * (X m j - X m k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have habs_le : 2 * lam2 * |θhat j - θhat k| ≤ ∑ m : Fin M, |X m j - X m k| := by
    calc 2 * lam2 * |θhat j - θhat k|
      _ = |2 * lam2 * (θhat j - θhat k)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * lam2)]
      _ = |∑ m : Fin M, (y m - logisticProb (dotProduct (X m) θhat)) * (X m j - X m k)| := by
          rw [hdiff_eq]
      _ ≤ ∑ m : Fin M, |(y m - logisticProb (dotProduct (X m) θhat)) * (X m j - X m k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin M, |y m - logisticProb (dotProduct (X m) θhat)| * |X m j - X m k| := by
          simp_rw [abs_mul]
      _ ≤ ∑ m : Fin M, 1 * |X m j - X m k| := Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_right (abs_sub_logisticProb_le_one (hy₀ m) (hy₁ m) _) (abs_nonneg _)
      _ = ∑ m : Fin M, |X m j - X m k| := by simp
  have hcs : ∑ m : Fin M, |X m j - X m k| ≤
      Real.sqrt (M : ℝ) * Real.sqrt (∑ m : Fin M, (X m j - X m k) ^ 2) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin M ↦ (1 : ℝ))
      (fun m : Fin M ↦ |X m j - X m k|)
    simpa [sq_abs] using h1
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,
    div_le_div_of_nonneg_right hcs (by positivity)⟩
  linarith

/-- **Proposition 4** (`\label{prop:pl-grouping}`, identical-column corollary): if $\lambda_2 > 0$,
$\widehat{\theta}_j^{\mathrm{PL}}$ and $\widehat{\theta}_k^{\mathrm{PL}}$ are nonzero with the same
sign, and columns $X_j$ and $X_k$ are identical (`∀ m, X m j = X m k`), then
$\widehat{\theta}_j^{\mathrm{PL}} = \widehat{\theta}_k^{\mathrm{PL}}$. -/
theorem eq_of_eq_col_plElasticNetObj {M p : ℕ} {X : Fin M → Fin p → ℝ} {y : Fin M → ℝ}
    (hy₀ : ∀ m, 0 ≤ y m) (hy₁ : ∀ m, y m ≤ 1)
    {lam1 lam2 : ℝ} (hlam2 : 0 < lam2) {θhat : Fin p → ℝ}
    (hmin : IsMinOn (plElasticNetObj X y lam1 lam2) Set.univ θhat)
    {j k : Fin p} (hj : θhat j ≠ 0) (hk : θhat k ≠ 0)
    (hsign : coordSign (θhat j) = coordSign (θhat k))
    (hcol : ∀ m : Fin M, X m j = X m k) :
    θhat j = θhat k := by
  have hle := (abs_sub_le_of_isMinOn_plElasticNetObj hy₀ hy₁ hlam2 hmin hj hk hsign).1
  have hzero : (∑ m : Fin M, |X m j - X m k|) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [hcol m, sub_self, abs_zero]
  rw [hzero, zero_div] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Standardized design-column squared-distance identity (Appendix `\label{app:pl-grouping-proof}`):
if $\|X_j\|_2^2 = \|X_k\|_2^2 = M$ and $X_j^\top X_k = M r_{jk}$, then
$\|X_j - X_k\|_2^2 = 2 M (1 - r_{jk})$. -/
theorem standardized_col_diff_norm_sq {M p : ℕ} (X : Fin M → Fin p → ℝ) (j k : Fin p) (r : ℝ)
    (hj : ∑ m : Fin M, (X m j) ^ 2 = M) (hk : ∑ m : Fin M, (X m k) ^ 2 = M)
    (hcorr : ∑ m : Fin M, X m j * X m k = (M : ℝ) * r) :
    ∑ m : Fin M, (X m j - X m k) ^ 2 = 2 * (M : ℝ) * (1 - r) := by
  have hexp : ∀ m : Fin M, (X m j - X m k) ^ 2 = (X m j) ^ 2 + (X m k) ^ 2 - 2 * (X m j * X m k) :=
    fun m ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hj, hk, hcorr]
  ring

/-- Exact bridge between the negative penalized ERGM log-pseudolikelihood `-ergmLogPseudoLik s G θ +
elasticNetPenalty lam1 lam2 θ` on `SimpleGraph V` and `plElasticNetObj` over `undirectedDyads V`. -/
theorem ergmLogPseudoLik_neg_add_penalty_eq_plElasticNetObj {V : Type*} [Fintype V]
    [LinearOrder V] {p : ℕ} (s : SimpleGraph V → Fin p → ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam1 lam2 : ℝ) (θ : Fin p → ℝ) :
    -ergmLogPseudoLik s G θ + elasticNetPenalty lam1 lam2 θ =
      plElasticNetObj
        (fun idx : Fin (undirectedDyads V).card ↦
          let elt := (undirectedDyads V).equivFin.symm idx
          simpleGraphChangeStat s G elt.1.1 elt.1.2 (mem_undirectedDyads.mp elt.2).ne)
        (fun idx : Fin (undirectedDyads V).card ↦
          let e := ((undirectedDyads V).equivFin.symm idx).1
          if G.Adj e.1 e.2 then (1 : ℝ) else 0)
        lam1 lam2 θ := by
  classical
  rw [ergmLogPseudoLik_def, plElasticNetObj_def]
  congr 1
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_equiv (undirectedDyads V).equivFin.symm
    (fun idx ↦ ⟨fun _ ↦ Finset.mem_attach _ _, fun _ ↦ Finset.mem_univ _⟩)
    fun idx _ ↦ ?_
  dsimp only [logisticLoss, condDyadProbSimpleGraph_def]
  by_cases hadj : G.Adj ((undirectedDyads V).equivFin.symm idx).1.1
      ((undirectedDyads V).equivFin.symm idx).1.2
  · simp only [hadj, ↓reduceIte, one_mul]; rw [dotProduct_comm]; ring
  · simp only [hadj, ↓reduceIte, zero_mul, sub_zero]; rw [dotProduct_comm]; ring

/-! ### 4. Full-Likelihood MAP Coefficient Grouping (Theorem 4) -/

/-- Negative unnormalized log-posterior objective
$\theta \mapsto \log z(\theta) - \theta^\top s(y) + P(\theta)$ minimized by the elastic-net
ERGM MAP estimator. -/
def ergmNegLogPost {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (θ : Fin p → ℝ) : ℝ :=
  Real.log (ergmPartition s θ) - dotProduct θ (s y) + elasticNetPenalty lam1 lam2 θ
theorem ergmNegLogPost_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (θ : Fin p → ℝ) :
    ergmNegLogPost s y lam1 lam2 θ =
      Real.log (ergmPartition s θ) - dotProduct θ (s y) + elasticNetPenalty lam1 lam2 θ := rfl

/-- Equivalence between maximizing `ergmPosteriorDensity` and minimizing `ergmNegLogPost`. -/
theorem isMaxOn_ergmPosteriorDensity_iff_isMinOn_ergmNegLogPost {𝒴 : Type*} [Fintype 𝒴]
    [Nonempty 𝒴] {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (θhat : Fin p → ℝ) :
    IsMaxOn (ergmPosteriorDensity s y lam1 lam2) Set.univ θhat ↔
      IsMinOn (ergmNegLogPost s y lam1 lam2) Set.univ θhat := by
  rw [isMaxOn_ergmPosteriorDensity_iff s y hlam1 hlam2, isMaxOn_iff, isMinOn_iff]
  refine forall_congr' fun θ ↦ forall_congr' fun _ ↦ ?_
  rw [ergmNegLogPost_def, ergmNegLogPost_def, ergmLogLik_def, ergmLogLik_def]
  constructor <;> intro h <;> linarith

/-- Expected sufficient-statistic coordinate $\mathbb{E}_\theta\{s_j(Y)\} =
\sum_{u \in \mathcal{Y}} \pi(u \mid \theta) s_j(u)$ under the ERGM distribution `ergmProb s θ`. -/
def ergmStatMean {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (j : Fin p) : ℝ :=
  ∑ u : 𝒴, ergmProb s θ u * s u j
theorem ergmStatMean_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (j : Fin p) :
    ergmStatMean s θ j = ∑ u : 𝒴, ergmProb s θ u * s u j := rfl

/-- Partial derivative of the ERGM log-partition function along coordinate $j$:
$\frac{\partial}{\partial \theta_j} \log z(\theta) = \mathbb{E}_\theta\{s_j(Y)\}$
(Appendix `\label{app:full-likelihood-grouping-proof}`). -/
theorem hasDerivAt_log_ergmPartition_coord {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (j : Fin p) :
    HasDerivAt (fun t : ℝ ↦ Real.log (ergmPartition s (Function.update θ j t)))
      (ergmStatMean s θ j) (θ j) := by
  have hterm : ∀ u : 𝒴,
      HasDerivAt (fun t : ℝ ↦ Real.exp (dotProduct (Function.update θ j t) (s u)))
        (Real.exp (dotProduct θ (s u)) * s u j) (θ j) := fun u ↦ by
    have hdot :
        HasDerivAt (fun t : ℝ ↦ dotProduct (Function.update θ j t) (s u)) (s u j) (θ j) := by
      simpa only [dotProduct_comm] using hasDerivAt_dotProduct_update (s u) θ j (θ j)
    have hexp :=
      (Real.hasDerivAt_exp (dotProduct (Function.update θ j (θ j)) (s u))).comp (θ j) hdot
    simpa [Function.comp_def, Function.update_eq_self] using hexp
  have hsum : HasDerivAt (fun t : ℝ ↦ ergmPartition s (Function.update θ j t))
      (∑ u : 𝒴, Real.exp (dotProduct θ (s u)) * s u j) (θ j) := by
    simpa only [ergmPartition_def] using HasDerivAt.fun_sum fun u _ ↦ hterm u
  have hZ_pos : 0 < ergmPartition s (Function.update θ j (θ j)) := by
    rw [Function.update_eq_self]; exact ergmPartition_pos s θ
  have hlog := hsum.log hZ_pos.ne'
  convert hlog using 1
  rw [Function.update_eq_self, ergmStatMean_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ergmProb_def]; ring

/-- KKT first-order optimality equation for a nonzero coordinate $\widehat{\theta}_j \neq 0$ of
a global minimizer of `ergmNegLogPost`:
$\mathbb{E}_{\widehat{\theta}}\{s_j(Y)\} - s_j(y) +
\lambda_1 \mathrm{sign}(\widehat{\theta}_j) +
2\lambda_2 \widehat{\theta}_j = 0$ (Appendix `\label{app:full-likelihood-grouping-proof}`). -/
theorem ergmNegLogPost_kkt_of_ne_zero {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) {θhat : Fin p → ℝ}
    (hmin : IsMinOn (ergmNegLogPost s y lam1 lam2) Set.univ θhat)
    {j : Fin p} (hj : θhat j ≠ 0) :
    ergmStatMean s θhat j - s y j + lam1 * coordSign (θhat j) + 2 * lam2 * θhat j = 0 := by
  let f : ℝ → ℝ := fun t ↦ ergmNegLogPost s y lam1 lam2 (Function.update θhat j t)
  have hf_min : IsLocalMin f (θhat j) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [f, Function.update_eq_self]
    exact hmin (Set.mem_univ (Function.update θhat j t))
  have hlin : HasDerivAt (fun t : ℝ ↦ dotProduct (Function.update θhat j t) (s y))
      (s y j) (θhat j) := by
    simpa only [dotProduct_comm] using hasDerivAt_dotProduct_update (s y) θhat j (θhat j)
  have hf_eq : f = fun t : ℝ ↦
      Real.log (ergmPartition s (Function.update θhat j t)) -
        dotProduct (Function.update θhat j t) (s y) +
        elasticNetPenalty lam1 lam2 (Function.update θhat j t) := by
    ext t; simp [f, ergmNegLogPost_def, sub_eq_add_neg, add_assoc]
  have hf_deriv : HasDerivAt f
      (ergmStatMean s θhat j - s y j + (lam1 * coordSign (θhat j) + 2 * lam2 * θhat j))
      (θhat j) := by
    rw [hf_eq]
    exact ((hasDerivAt_log_ergmPartition_coord s θhat j).fun_sub hlin).add
      (hasDerivAt_elasticNetPenalty_coord lam1 lam2 θhat j hj)
  have h0 := hf_min.hasDerivAt_eq_zero hf_deriv
  linarith

/-- Oscillation range $D_{jk} = \max_{u \in \mathcal{Y}} (s_j(u) - s_k(u)) -
\min_{u \in \mathcal{Y}} (s_j(u) - s_k(u))$ of the statistic difference $g_{jk}(u) =
s_j(u) - s_k(u)$ over a finite nonempty network space $\mathcal{Y}$ (Section 4.2). -/
def statDiffRange {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (j k : Fin p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun u : 𝒴 ↦ s u j - s u k) -
    Finset.univ.inf' Finset.univ_nonempty (fun u : 𝒴 ↦ s u j - s u k)
theorem statDiffRange_def {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (j k : Fin p) :
    statDiffRange s j k =
      Finset.univ.sup' Finset.univ_nonempty (fun u : 𝒴 ↦ s u j - s u k) -
        Finset.univ.inf' Finset.univ_nonempty (fun u : 𝒴 ↦ s u j - s u k) := rfl

/-- Nonnegativity of `statDiffRange s j k`. -/
theorem statDiffRange_nonneg {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (j k : Fin p) :
    0 ≤ statDiffRange s j k := by
  obtain ⟨u₀⟩ := ‹Nonempty 𝒴›
  rw [statDiffRange_def]
  have h1 := Finset.inf'_le (f := fun u : 𝒴 ↦ s u j - s u k) (Finset.mem_univ u₀)
  have h2 := Finset.le_sup' (f := fun u : 𝒴 ↦ s u j - s u k) (Finset.mem_univ u₀)
  linarith

/-- **Theorem 4** (`\label{thm:full-likelihood-grouping-effect}`, exact score-difference identity):
for any two nonzero coordinates $j, k$ of a global minimizer $\widehat{\theta}$ of `ergmNegLogPost`
having the same sign,
$2\lambda_2 (\widehat{\theta}_j - \widehat{\theta}_k) = g_{jk}(y) -
\mathbb{E}_{\widehat{\theta}}\{g_{jk}(Y)\}$ where $g_{jk}(u) = s_j(u) - s_k(u)$. -/
theorem ergmMAP_grouping_eq {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) {θhat : Fin p → ℝ}
    (hmin : IsMinOn (ergmNegLogPost s y lam1 lam2) Set.univ θhat)
    {j k : Fin p} (hj : θhat j ≠ 0) (hk : θhat k ≠ 0)
    (hsign : coordSign (θhat j) = coordSign (θhat k)) :
    2 * lam2 * (θhat j - θhat k) =
      (s y j - s y k) - ∑ u : 𝒴, ergmProb s θhat u * (s u j - s u k) := by
  have hkkt_j := ergmNegLogPost_kkt_of_ne_zero s y lam1 lam2 hmin hj
  have hkkt_k := ergmNegLogPost_kkt_of_ne_zero s y lam1 lam2 hmin hk
  have hsub : (ergmStatMean s θhat j - s y j + lam1 * coordSign (θhat j) + 2 * lam2 * θhat j) -
      (ergmStatMean s θhat k - s y k + lam1 * coordSign (θhat k) + 2 * lam2 * θhat k) = 0 := by
    rw [hkkt_j, hkkt_k, sub_zero]
  rw [hsign] at hsub
  have hmean : ergmStatMean s θhat k - ergmStatMean s θhat j =
      -(∑ u : 𝒴, ergmProb s θhat u * (s u j - s u k)) := by
    rw [ergmStatMean_def, ergmStatMean_def, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  linarith

/-- **Theorem 4** (`\label{thm:full-likelihood-grouping-effect}`, full-likelihood MAP grouping
bound): for `0 < lam2`, any two nonzero coordinates $j, k$ of a global minimizer $\widehat{\theta}$
of `ergmNegLogPost` having the same sign satisfy
$|\widehat{\theta}_j - \widehat{\theta}_k| \le \frac{D_{jk}}{2\lambda_2}$. -/
theorem abs_sub_le_of_isMinOn_ergmNegLogPost {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam2 : 0 < lam2) {θhat : Fin p → ℝ}
    (hmin : IsMinOn (ergmNegLogPost s y lam1 lam2) Set.univ θhat)
    {j k : Fin p} (hj : θhat j ≠ 0) (hk : θhat k ≠ 0)
    (hsign : coordSign (θhat j) = coordSign (θhat k)) :
    |θhat j - θhat k| ≤ statDiffRange s j k / (2 * lam2) := by
  let g : 𝒴 → ℝ := fun u ↦ s u j - s u k
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty g
  have hm_le : ∀ u : 𝒴, m ≤ g u := fun u ↦ Finset.inf'_le (f := g) (Finset.mem_univ u)
  have hle_M : ∀ u : 𝒴, g u ≤ M := fun u ↦ Finset.le_sup' (f := g) (Finset.mem_univ u)
  have hprob_nn : ∀ u : 𝒴, 0 ≤ ergmProb s θhat u := fun u ↦ (ergmProb_pos s θhat u).le
  have hsum_prob : ∑ u : 𝒴, ergmProb s θhat u = 1 := sum_ergmProb s θhat
  have hexp_ge : m ≤ ∑ u : 𝒴, ergmProb s θhat u * g u := by
    calc m = ∑ u : 𝒴, ergmProb s θhat u * m := by rw [← Finset.sum_mul, hsum_prob, one_mul]
      _ ≤ ∑ u : 𝒴, ergmProb s θhat u * g u := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hm_le u) (hprob_nn u)
  have hexp_le : (∑ u : 𝒴, ergmProb s θhat u * g u) ≤ M := by
    calc ∑ u : 𝒴, ergmProb s θhat u * g u
      _ ≤ ∑ u : 𝒴, ergmProb s θhat u * M := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hle_M u) (hprob_nn u)
      _ = M := by rw [← Finset.sum_mul, hsum_prob, one_mul]
  have hy_ge : m ≤ g y := hm_le y
  have hy_le : g y ≤ M := hle_M y
  have hdiff_abs : |g y - ∑ u : 𝒴, ergmProb s θhat u * g u| ≤ statDiffRange s j k := by
    rw [statDiffRange_def]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgrp := ergmMAP_grouping_eq s y lam1 lam2 hmin hj hk hsign
  rw [le_div_iff₀ (by positivity)]
  calc |θhat j - θhat k| * (2 * lam2)
    _ = |2 * lam2 * (θhat j - θhat k)| := by
        rw [mul_comm, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam2)]
    _ = |g y - ∑ u : 𝒴, ergmProb s θhat u * g u| := by rw [hgrp]
    _ ≤ statDiffRange s j k := hdiff_abs

/-- **Theorem 4** (`\label{thm:full-likelihood-grouping-effect}`, constant-difference corollary):
if $s_j - s_k$ is constant on $\mathcal{Y}$, then $D_{jk} = 0$ and $\widehat{\theta}_j =
\widehat{\theta}_k$. -/
theorem eq_of_const_stat_diff {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam2 : 0 < lam2) {θhat : Fin p → ℝ}
    (hmin : IsMinOn (ergmNegLogPost s y lam1 lam2) Set.univ θhat)
    {j k : Fin p} (hj : θhat j ≠ 0) (hk : θhat k ≠ 0)
    (hsign : coordSign (θhat j) = coordSign (θhat k))
    (hconst : ∃ c : ℝ, ∀ u : 𝒴, s u j - s u k = c) :
    θhat j = θhat k := by
  obtain ⟨c, hc⟩ := hconst
  have hrange0 : statDiffRange s j k = 0 := by
    rw [statDiffRange_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun u : 𝒴 ↦ s u j - s u k) = c := by
      refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ (hc u).le) ?_
      obtain ⟨u₀⟩ := ‹Nonempty 𝒴›
      exact (hc u₀).symm.le.trans
        (Finset.le_sup' (f := fun u : 𝒴 ↦ s u j - s u k) (Finset.mem_univ u₀))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun u : 𝒴 ↦ s u j - s u k) = c := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun u _ ↦ (hc u).symm.le)
      obtain ⟨u₀⟩ := ‹Nonempty 𝒴›
      exact (Finset.inf'_le (f := fun u : 𝒴 ↦ s u j - s u k) (Finset.mem_univ u₀)).trans (hc u₀).le
    rw [hsup, hinf, sub_self]
  have hle := abs_sub_le_of_isMinOn_ergmNegLogPost s y hlam2 hmin hj hk hsign
  rw [hrange0, zero_div] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- **Theorem 4** stated directly on a posterior
mode `IsMaxOn (ergmPosteriorDensity s y lam1 lam2) Set.univ θhat` for `0 < lam1` and `0 < lam2`. -/
theorem abs_sub_le_of_isMaxOn_ergmPosteriorDensity {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {θhat : Fin p → ℝ} (hmax : IsMaxOn (ergmPosteriorDensity s y lam1 lam2) Set.univ θhat)
    {j k : Fin p} (hj : θhat j ≠ 0) (hk : θhat k ≠ 0)
    (hsign : coordSign (θhat j) = coordSign (θhat k)) :
    2 * lam2 * (θhat j - θhat k) =
        (s y j - s y k) - ∑ u : 𝒴, ergmProb s θhat u * (s u j - s u k) ∧
      |θhat j - θhat k| ≤ statDiffRange s j k / (2 * lam2) := by
  have hmin := (isMaxOn_ergmPosteriorDensity_iff_isMinOn_ergmNegLogPost s y hlam1 hlam2 θhat).mp
    hmax
  exact ⟨ergmMAP_grouping_eq s y lam1 lam2 hmin hj hk hsign,
    abs_sub_le_of_isMinOn_ergmNegLogPost s y hlam2 hmin hj hk hsign⟩

/-! ### 5. Simulation Evaluation Metrics (Section 5.2) -/

/-- Subset mean squared error across $R$ Monte Carlo replications:
$\mathrm{MSE}(\mathcal{S}) = \frac{1}{R |\mathcal{S}|}
\sum_{r=1}^R \sum_{j \in \mathcal{S}} (\widehat{\theta}_{rj} - \theta_{0j})^2$ (Section 5.2). -/
def subsetMSE {R p : ℕ} (θhat : Fin R → Fin p → ℝ) (θ0 : Fin p → ℝ)
    (S : Finset (Fin p)) : ℝ :=
  ((R * S.card : ℕ) : ℝ)⁻¹ * ∑ r : Fin R, ∑ j ∈ S, (θhat r j - θ0 j) ^ 2
theorem subsetMSE_def {R p : ℕ} (θhat : Fin R → Fin p → ℝ) (θ0 : Fin p → ℝ)
    (S : Finset (Fin p)) :
    subsetMSE θhat θ0 S =
      ((R * S.card : ℕ) : ℝ)⁻¹ * ∑ r : Fin R, ∑ j ∈ S, (θhat r j - θ0 j) ^ 2 := rfl

/-- Exact decomposition of subset MSE over disjoint active and inactive term sets $\mathcal{A}$
and $\mathcal{N}$ when $R \ge 1$ and $\mathcal{A}, \mathcal{N}$ are nonempty:
$(|\mathcal{A}| + |\mathcal{N}|)\,\mathrm{MSE}(\mathcal{A} \cup \mathcal{N}) =
|\mathcal{A}|\,\mathrm{MSE}(\mathcal{A}) + |\mathcal{N}|\,\mathrm{MSE}(\mathcal{N})$. -/
theorem subsetMSE_union_disjoint {R p : ℕ} (hR : 1 ≤ R) (θhat : Fin R → Fin p → ℝ)
    (θ0 : Fin p → ℝ) {A N : Finset (Fin p)} (hdisj : Disjoint A N)
    (hA : A.Nonempty) (hN : N.Nonempty) :
    ((A ∪ N).card : ℝ) * subsetMSE θhat θ0 (A ∪ N) =
      (A.card : ℝ) * subsetMSE θhat θ0 A + (N.card : ℝ) * subsetMSE θhat θ0 N := by
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  have hN_ne : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hN).ne'
  have hAN_card : (A ∪ N).card = A.card + N.card := Finset.card_union_of_disjoint hdisj
  have hAN_ne : ((A ∪ N).card : ℝ) ≠ 0 := by rw [hAN_card]; push_cast; positivity
  rw [subsetMSE_def, subsetMSE_def, subsetMSE_def]
  simp only [Nat.cast_mul]
  have hsum : (∑ r : Fin R, ∑ j ∈ A ∪ N, (θhat r j - θ0 j) ^ 2) =
      (∑ r : Fin R, ∑ j ∈ A, (θhat r j - θ0 j) ^ 2) +
        ∑ r : Fin R, ∑ j ∈ N, (θhat r j - θ0 j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_union hdisj
  rw [hsum]
  field_simp [hR_ne, hA_ne, hN_ne, hAN_ne]

/-- Reported active set $\widehat{\mathcal{A}}_r = \{j : \widehat{p}_{rj}(\delta) > c\}$ at cutoff
$c$ (Section 5.2). -/
def reportedActiveSet {p : ℕ} (p_hat : Fin p → ℝ) (cutoff : ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun j : Fin p ↦ cutoff < p_hat j
theorem reportedActiveSet_def {p : ℕ} (p_hat : Fin p → ℝ) (cutoff : ℝ) :
    reportedActiveSet p_hat cutoff = Finset.univ.filter fun j : Fin p ↦ cutoff < p_hat j := rfl

/-- True positive count $\mathrm{TP}_r = |\mathcal{A} \cap \widehat{\mathcal{A}}_r|$. -/
def truePositives {p : ℕ} (A reported : Finset (Fin p)) : ℕ :=
  (A ∩ reported).card
theorem truePositives_def {p : ℕ} (A reported : Finset (Fin p)) :
    truePositives A reported = (A ∩ reported).card := rfl

/-- False positive count $\mathrm{FP}_r = |\mathcal{N} \cap \widehat{\mathcal{A}}_r|$. -/
def falsePositives {p : ℕ} (N reported : Finset (Fin p)) : ℕ :=
  (N ∩ reported).card
theorem falsePositives_def {p : ℕ} (N reported : Finset (Fin p)) :
    falsePositives N reported = (N ∩ reported).card := rfl

/-- Partition identity $\mathrm{TP}_r + \mathrm{FP}_r = |\widehat{\mathcal{A}}_r|$
when $\mathcal{A}$ and $\mathcal{N}$ are disjoint and $\widehat{\mathcal{A}}_r \subseteq
\mathcal{A} \cup \mathcal{N}$. -/
theorem truePositives_add_falsePositives {p : ℕ} {A N reported : Finset (Fin p)}
    (hdisj : Disjoint A N) (hsub : reported ⊆ A ∪ N) :
    truePositives A reported + falsePositives N reported = reported.card := by
  rw [truePositives_def, falsePositives_def, ← Finset.card_union_of_disjoint
    (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
  congr 1
  ext j; simp only [Finset.mem_union, Finset.mem_inter]
  refine ⟨fun h ↦ h.elim And.right And.right, fun hr ↦ ?_⟩
  rcases Finset.mem_union.mp (hsub hr) with hA | hN
  · exact Or.inl ⟨hA, hr⟩
  · exact Or.inr ⟨hN, hr⟩

/-- True positive rate $\mathrm{TPR}_r = \mathrm{TP}_r / |\mathcal{A}|$
(Section 5.2). -/
def truePositiveRate {p : ℕ} (A reported : Finset (Fin p)) : ℝ :=
  (truePositives A reported : ℝ) / (A.card : ℝ)
theorem truePositiveRate_def {p : ℕ} (A reported : Finset (Fin p)) :
    truePositiveRate A reported = (truePositives A reported : ℝ) / (A.card : ℝ) := rfl

/-- False positive rate $\mathrm{FPR}_r = \mathrm{FP}_r / |\mathcal{N}|$
(Section 5.2). -/
def falsePositiveRate {p : ℕ} (N reported : Finset (Fin p)) : ℝ :=
  (falsePositives N reported : ℝ) / (N.card : ℝ)
theorem falsePositiveRate_def {p : ℕ} (N reported : Finset (Fin p)) :
    falsePositiveRate N reported = (falsePositives N reported : ℝ) / (N.card : ℝ) := rfl

/-- False discovery rate $\mathrm{FDR}_r = \mathrm{FP}_r / \max\{1,
|\widehat{\mathcal{A}}_r|\}$ (Section 5.2). -/
def falseDiscoveryRate {p : ℕ} (N reported : Finset (Fin p)) : ℝ :=
  (falsePositives N reported : ℝ) / ((max 1 reported.card : ℕ) : ℝ)
theorem falseDiscoveryRate_def {p : ℕ} (N reported : Finset (Fin p)) :
    falseDiscoveryRate N reported =
      (falsePositives N reported : ℝ) / ((max 1 reported.card : ℕ) : ℝ) := rfl

/-- Nonnegativity $0 \le \mathrm{TPR}_r$. -/
theorem truePositiveRate_nonneg {p : ℕ} (A reported : Finset (Fin p)) :
    0 ≤ truePositiveRate A reported := by
  rw [truePositiveRate_def]; positivity

/-- Unit upper bound $\mathrm{TPR}_r \le 1$ for a nonempty active set $\mathcal{A}$. -/
theorem truePositiveRate_le_one {p : ℕ} {A : Finset (Fin p)} (hA : A.Nonempty)
    (reported : Finset (Fin p)) :
    truePositiveRate A reported ≤ 1 := by
  rw [truePositiveRate_def, div_le_one (Nat.cast_pos.mpr (Finset.card_pos.mpr hA))]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

/-- Nonnegativity $0 \le \mathrm{FPR}_r$. -/
theorem falsePositiveRate_nonneg {p : ℕ} (N reported : Finset (Fin p)) :
    0 ≤ falsePositiveRate N reported := by
  rw [falsePositiveRate_def]; positivity

/-- Unit upper bound $\mathrm{FPR}_r \le 1$ for a nonempty inactive set $\mathcal{N}$. -/
theorem falsePositiveRate_le_one {p : ℕ} {N : Finset (Fin p)} (hN : N.Nonempty)
    (reported : Finset (Fin p)) :
    falsePositiveRate N reported ≤ 1 := by
  rw [falsePositiveRate_def, div_le_one (Nat.cast_pos.mpr (Finset.card_pos.mpr hN))]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

/-- Unit bounds $0 \le \mathrm{FDR}_r \le 1$. -/
theorem falseDiscoveryRate_nonneg {p : ℕ} (N reported : Finset (Fin p)) :
    0 ≤ falseDiscoveryRate N reported := by
  rw [falseDiscoveryRate_def]; positivity

theorem falseDiscoveryRate_le_one {p : ℕ} (N reported : Finset (Fin p)) :
    falseDiscoveryRate N reported ≤ 1 := by
  rw [falseDiscoveryRate_def, div_le_one (Nat.cast_pos.mpr (by omega))]
  exact Nat.cast_le.mpr
    ((Finset.card_le_card Finset.inter_subset_right).trans (Nat.le_max_right 1 _))

end Papers.arxiv_2608_25280

end
