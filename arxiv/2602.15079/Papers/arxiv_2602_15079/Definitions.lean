module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Liu, "Fundamental questions on
   robustness and accuracy for classical and quantum learning algorithms", arXiv:2602.15079
   (v1), https://arxiv.org/abs/2602.15079. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Classification Loss, Risk Decomposition, Accuracy, and Robustness Definitions

Foundational definitions and structural identities for classical and quantum classification under
environmental and adversarial perturbations (`arXiv:2602.15079v1`, Section 2 `\label{sec:xref}`,
Subsection `\label{sec:10definitions}`, Definitions 1--16):

1. **Loss functions, risk minimization, and excess risk** (Definitions 1--4, Eqs. 203, 210, 215,
   222, 229, 237): `localLoss`, `globalLoss`, `pmfGlobalLoss`,
   `globalLoss_toMeasure_eq_pmfGlobalLoss`, `IsGlobalLossMinimizer`, `IsPmfGlobalLossMinimizer`,
   `generalizationError`, `approximationError`, `excessRisk`,
   `excessRisk_eq_generalizationError_add_approximationError`.
2. **Relevant/irrelevant perturbations and robust losses** (Definitions 5--8, Eqs. 248--249, 257,
   262, 269): `IsRelevantPerturbation`, `IsIrrelevantPerturbation`,
   `not_isRelevantPerturbation_iff_isIrrelevantPerturbation`, `ciRobustLoss` ($\tilde{L}$),
   `pcRobustLoss` ($L^*$), `erRobustLoss` ($\bar{L}$), `pmfCiRobustLoss`, `pmfPcRobustLoss`,
   `pmfErRobustLoss`, `erRobustLoss_eq_ciRobustLoss_of_irrelevant`.
3. **Zero-one loss, error region, accuracy, and robustness** (Definitions 9--13, Eqs. 278, 283,
   290, 297, 304): `zeroOneLoss`, `errorRegion`, `accuracy` ($A$), `ciRobustAccuracy` ($\tilde{A}$),
   `pcRobustness` ($A^*$), `erRobustAccuracy` ($\bar{A}$), `accuracy_eq_one_sub_globalLoss`,
   `ciRobustAccuracy_eq_one_sub_ciRobustLoss`, `pcRobustness_eq_one_sub_pcRobustLoss`,
   `erRobustAccuracy_eq_one_sub_erRobustLoss`, `erRobustAccuracy_eq_ciRobustAccuracy_of_irrelevant`,
   and `PMF` stochastic counterparts `stochasticAccuracy`, `stochasticCiRobustAccuracy`,
   `stochasticPcRobustness`, `stochasticErRobustAccuracy`.
4. **Adversarial perturbation radii** (Definitions 14--16, Eqs. 313, 318, 324, 329, 336, 341):
   `ciAdvRobustness` ($\tilde{\Delta}$), `pcAdvRobustness` ($\Delta^*$), `erAdvRobustness`
   ($\bar{\Delta}$), `eCiAdvRobustness`, `ePcAdvRobustness`, `eErAdvRobustness`,
   `expectedCiAdvRobustness`, `expectedPcAdvRobustness`, `expectedErAdvRobustness`,
   `eq_of_dist_lt_pcAdvRobustness`, `eq_of_edist_lt_ePcAdvRobustness`,
   `ciAdvRobustness_eq_pcAdvRobustness_of_eq`, `erAdvRobustness_eq_ciAdvRobustness_of_irrelevant`.
5. **Intended-domain witness**: `exists_finFour_classification_witness` on
   $\mathrm{Fin}\,4 \to \mathrm{Fin}\,3$.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2602_15079

/-! ### 1. Loss Functions, Risk Minimization, and Excess Risk -/

section LossAndRisk

variable {Ω State C : Type*}

/-- Local loss $l_h(\sigma, y) = \mathrm{loss}(h(\sigma), y)$ evaluating prediction $h(\sigma)$
against target label $y$ under pointwise loss criterion `loss`. -/
def localLoss (loss : C → C → ℝ) (h : State → C) (σ : State) (y : C) : ℝ := loss (h σ) y

@[simp, grind =]
lemma localLoss_apply (loss : C → C → ℝ) (h : State → C) (σ : State) (y : C) :
    localLoss loss h σ y = loss (h σ) y := by rfl

section MeasureLoss

variable [MeasurableSpace Ω]

/-- Global loss $L_{l, P} = \mathbf{E}_{\omega \sim P}[l(\sigma(\omega), c(\omega))]$ under
measure $P$, feature map $\sigma : \Omega \to \mathrm{State}$, and label map $c : \Omega \to C$. -/
noncomputable def globalLoss (P : Measure Ω) (l : State → C → ℝ) (σ : Ω → State) (c : Ω → C) :
    ℝ :=
  ∫ ω, l (σ ω) (c ω) ∂P

lemma globalLoss_def (P : Measure Ω) (l : State → C → ℝ) (σ : Ω → State) (c : Ω → C) :
    globalLoss P l σ c = ∫ ω, l (σ ω) (c ω) ∂P := by rfl

lemma globalLoss_nonneg (P : Measure Ω) (l : State → C → ℝ) (σ : Ω → State) (c : Ω → C)
    (hl : ∀ ω, 0 ≤ l (σ ω) (c ω)) : 0 ≤ globalLoss P l σ c :=
  integral_nonneg hl

/-- A classifier $h^* \in H$ is a global loss minimizer over hypothesis class $H$ if
$h^* \in H$ and $L_{l(h^*), P} \le L_{l(h), P}$ for all $h \in H$. -/
def IsGlobalLossMinimizer (P : Measure Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (H : Set (State → C)) (hStar : State → C) : Prop :=
  hStar ∈ H ∧ ∀ h ∈ H, globalLoss P (l hStar) σ c ≤ globalLoss P (l h) σ c

@[simp, grind =]
lemma isGlobalLossMinimizer_iff {P : Measure Ω} {l : (State → C) → State → C → ℝ}
    {σ : Ω → State} {c : Ω → C} {H : Set (State → C)} {hStar : State → C} :
    IsGlobalLossMinimizer P l σ c H hStar ↔
      hStar ∈ H ∧ ∀ h ∈ H, globalLoss P (l hStar) σ c ≤ globalLoss P (l h) σ c := Iff.rfl

lemma IsGlobalLossMinimizer.le {P : Measure Ω} {l : (State → C) → State → C → ℝ}
    {σ : Ω → State} {c : Ω → C} {H : Set (State → C)} {hStar : State → C}
    (hm : IsGlobalLossMinimizer P l σ c H hStar) {h : State → C} (hh : h ∈ H) :
    globalLoss P (l hStar) σ c ≤ globalLoss P (l h) σ c := hm.2 h hh

/-- Generalization (estimation) error
$G_L = L_{h_{\mathrm{train}}, P_{\mathrm{true}}} - L_{h_{\mathrm{true}}, P_{\mathrm{true}}}$. -/
noncomputable def generalizationError (PTrue : Measure Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (hTrain hTrue : State → C) : ℝ :=
  globalLoss PTrue (l hTrain) σ c - globalLoss PTrue (l hTrue) σ c

lemma generalizationError_def (PTrue : Measure Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (hTrain hTrue : State → C) :
    generalizationError PTrue l σ c hTrain hTrue =
      globalLoss PTrue (l hTrain) σ c - globalLoss PTrue (l hTrue) σ c := by rfl

/-- Approximation error
$A_L = L_{h_{\mathrm{true}}, P_{\mathrm{true}}} - L_{h_{\mathrm{Bayes}}, P_{\mathrm{true}}}$. -/
noncomputable def approximationError (PTrue : Measure Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (hTrue hBayes : State → C) : ℝ :=
  globalLoss PTrue (l hTrue) σ c - globalLoss PTrue (l hBayes) σ c

lemma approximationError_def (PTrue : Measure Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (hTrue hBayes : State → C) :
    approximationError PTrue l σ c hTrue hBayes =
      globalLoss PTrue (l hTrue) σ c - globalLoss PTrue (l hBayes) σ c := by rfl

/-- Excess risk
$E_L = L_{h_{\mathrm{train}}, P_{\mathrm{true}}} - L_{h_{\mathrm{Bayes}}, P_{\mathrm{true}}}$. -/
noncomputable def excessRisk (PTrue : Measure Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (hTrain hBayes : State → C) : ℝ :=
  globalLoss PTrue (l hTrain) σ c - globalLoss PTrue (l hBayes) σ c

lemma excessRisk_def (PTrue : Measure Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (hTrain hBayes : State → C) :
    excessRisk PTrue l σ c hTrain hBayes =
      globalLoss PTrue (l hTrain) σ c - globalLoss PTrue (l hBayes) σ c := by rfl

/-- Exact excess risk decomposition $E_L = G_L + A_L$ into generalization error and approximation
error. -/
theorem excessRisk_eq_generalizationError_add_approximationError
    (PTrue : Measure Ω) (l : (State → C) → State → C → ℝ) (σ : Ω → State) (c : Ω → C)
    (hTrain hTrue hBayes : State → C) :
    excessRisk PTrue l σ c hTrain hBayes =
      generalizationError PTrue l σ c hTrain hTrue +
        approximationError PTrue l σ c hTrue hBayes := by
  simp only [excessRisk_def, generalizationError_def, approximationError_def]; ring

lemma generalizationError_nonneg (PTrue : Measure Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (H : Set (State → C)) (hTrain hTrue : State → C)
    (htrain : hTrain ∈ H) (htrue : IsGlobalLossMinimizer PTrue l σ c H hTrue) :
    0 ≤ generalizationError PTrue l σ c hTrain hTrue := sub_nonneg.mpr (htrue.le htrain)

lemma approximationError_nonneg (PTrue : Measure Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (H HAll : Set (State → C)) (hTrue hBayes : State → C)
    (hsub : H ⊆ HAll) (htrue : hTrue ∈ H)
    (hbayes : IsGlobalLossMinimizer PTrue l σ c HAll hBayes) :
    0 ≤ approximationError PTrue l σ c hTrue hBayes := sub_nonneg.mpr (hbayes.le (hsub htrue))

end MeasureLoss

section PmfLoss

variable [Fintype Ω]

/-- Discrete global loss
$L_{l, p} = \sum_{\omega \in \Omega} p(\omega)\, l(\sigma(\omega), c(\omega))$ for `p : PMF Ω`
on a finite sample space. -/
noncomputable def pmfGlobalLoss (p : PMF Ω) (l : State → C → ℝ) (σ : Ω → State) (c : Ω → C) :
    ℝ :=
  ∑ ω, (p ω).toReal * l (σ ω) (c ω)

lemma pmfGlobalLoss_def (p : PMF Ω) (l : State → C → ℝ) (σ : Ω → State) (c : Ω → C) :
    pmfGlobalLoss p l σ c = ∑ ω, (p ω).toReal * l (σ ω) (c ω) := by rfl

/-- On a finite sample space, `globalLoss p.toMeasure` coincides with `pmfGlobalLoss p`. -/
lemma globalLoss_toMeasure_eq_pmfGlobalLoss [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (l : State → C → ℝ) (σ : Ω → State) (c : Ω → C) :
    globalLoss p.toMeasure l σ c = pmfGlobalLoss p l σ c := by
  rw [globalLoss_def, PMF.integral_eq_sum]; rfl

/-- Discrete global loss minimizer over hypothesis class $H$ for `p : PMF Ω`. -/
def IsPmfGlobalLossMinimizer (p : PMF Ω) (l : (State → C) → State → C → ℝ)
    (σ : Ω → State) (c : Ω → C) (H : Set (State → C)) (hStar : State → C) : Prop :=
  hStar ∈ H ∧ ∀ h ∈ H, pmfGlobalLoss p (l hStar) σ c ≤ pmfGlobalLoss p (l h) σ c

@[simp, grind =]
lemma isPmfGlobalLossMinimizer_iff {p : PMF Ω} {l : (State → C) → State → C → ℝ}
    {σ : Ω → State} {c : Ω → C} {H : Set (State → C)} {hStar : State → C} :
    IsPmfGlobalLossMinimizer p l σ c H hStar ↔
      hStar ∈ H ∧ ∀ h ∈ H, pmfGlobalLoss p (l hStar) σ c ≤ pmfGlobalLoss p (l h) σ c := Iff.rfl

lemma isGlobalLossMinimizer_toMeasure_iff [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (l : (State → C) → State → C → ℝ) (σ : Ω → State) (c : Ω → C)
    (H : Set (State → C)) (hStar : State → C) :
    IsGlobalLossMinimizer p.toMeasure l σ c H hStar ↔
      IsPmfGlobalLossMinimizer p l σ c H hStar := by
  simp only [isGlobalLossMinimizer_iff, isPmfGlobalLossMinimizer_iff,
    globalLoss_toMeasure_eq_pmfGlobalLoss]

end PmfLoss

end LossAndRisk

/-! ### 2. Relevant and Irrelevant Perturbations and Robust Losses -/

section PerturbationsAndRobustLoss

variable {Ω State C : Type*}

/-- A perturbation $N : \mathrm{State} \to \mathrm{State}$ is *relevant* at $\sigma$ with respect
to ground-truth labeling $c$ if $c(N(\sigma)) \neq c(\sigma)$. -/
def IsRelevantPerturbation (c : State → C) (N : State → State) (σ : State) : Prop :=
  c (N σ) ≠ c σ

@[simp, grind =]
lemma isRelevantPerturbation_iff {c : State → C} {N : State → State} {σ : State} :
    IsRelevantPerturbation c N σ ↔ c (N σ) ≠ c σ := Iff.rfl

/-- A perturbation $N : \mathrm{State} \to \mathrm{State}$ is *irrelevant* at $\sigma$ with
respect to ground-truth labeling $c$ if $c(N(\sigma)) = c(\sigma)$. -/
def IsIrrelevantPerturbation (c : State → C) (N : State → State) (σ : State) : Prop :=
  c (N σ) = c σ

@[simp, grind =]
lemma isIrrelevantPerturbation_iff {c : State → C} {N : State → State} {σ : State} :
    IsIrrelevantPerturbation c N σ ↔ c (N σ) = c σ := Iff.rfl

/-- A perturbation is not relevant at $\sigma$ if and only if it is irrelevant at $\sigma$. -/
lemma not_isRelevantPerturbation_iff_isIrrelevantPerturbation
    (c : State → C) (N : State → State) (σ : State) :
    ¬ IsRelevantPerturbation c N σ ↔ IsIrrelevantPerturbation c N σ := not_ne_iff

lemma not_isIrrelevantPerturbation_iff_isRelevantPerturbation
    (c : State → C) (N : State → State) (σ : State) :
    ¬ IsIrrelevantPerturbation c N σ ↔ IsRelevantPerturbation c N σ := Iff.rfl

lemma isIrrelevantPerturbation_id (c : State → C) (σ : State) :
    IsIrrelevantPerturbation c id σ := by rfl

section MeasureRobustLoss

variable [MeasurableSpace Ω]

/-- Corrupted-instance robust loss (CI-robust loss)
$\tilde{L} = \mathbf{E}_{\omega \sim P}[l(N(\sigma(\omega)), c(\sigma(\omega)))]$. -/
noncomputable def ciRobustLoss (P : Measure Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C) : ℝ :=
  ∫ ω, l (N (σ ω)) (c (σ ω)) ∂P

lemma ciRobustLoss_def (P : Measure Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C) :
    ciRobustLoss P l N σ c = ∫ ω, l (N (σ ω)) (c (σ ω)) ∂P := by rfl

/-- Prediction-change robust loss (PC-robust loss)
$L^* = \mathbf{E}_{\omega \sim P}[l(N(\sigma(\omega)), h(\sigma(\omega)))]$. -/
noncomputable def pcRobustLoss (P : Measure Ω) (l : State → C → ℝ)
    (h : State → C) (N : State → State) (σ : Ω → State) : ℝ :=
  ∫ ω, l (N (σ ω)) (h (σ ω)) ∂P

lemma pcRobustLoss_def (P : Measure Ω) (l : State → C → ℝ)
    (h : State → C) (N : State → State) (σ : Ω → State) :
    pcRobustLoss P l h N σ = ∫ ω, l (N (σ ω)) (h (σ ω)) ∂P := by rfl

/-- Error-region robust loss (ER-robust loss)
$\bar{L} = \mathbf{E}_{\omega \sim P}[l(N(\sigma(\omega)), c(N(\sigma(\omega))))]$. -/
noncomputable def erRobustLoss (P : Measure Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C) : ℝ :=
  ∫ ω, l (N (σ ω)) (c (N (σ ω))) ∂P

lemma erRobustLoss_def (P : Measure Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C) :
    erRobustLoss P l N σ c = ∫ ω, l (N (σ ω)) (c (N (σ ω))) ∂P := by rfl

/-- Under an everywhere irrelevant perturbation, error-region robust loss $\bar{L}$ coincides with
corrupted-instance robust loss $\tilde{L}$. -/
theorem erRobustLoss_eq_ciRobustLoss_of_irrelevant (P : Measure Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C)
    (hirr : ∀ ω, IsIrrelevantPerturbation c N (σ ω)) :
    erRobustLoss P l N σ c = ciRobustLoss P l N σ c := by
  simp only [erRobustLoss_def, ciRobustLoss_def]
  exact integral_congr_ae (ae_of_all P fun ω ↦
    congrArg (l (N (σ ω))) (isIrrelevantPerturbation_iff.mp (hirr ω)))

end MeasureRobustLoss

section PmfRobustLoss

variable [Fintype Ω]

/-- Discrete CI-robust loss for `p : PMF Ω`. -/
noncomputable def pmfCiRobustLoss (p : PMF Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C) : ℝ :=
  ∑ ω, (p ω).toReal * l (N (σ ω)) (c (σ ω))

lemma pmfCiRobustLoss_def (p : PMF Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C) :
    pmfCiRobustLoss p l N σ c = ∑ ω, (p ω).toReal * l (N (σ ω)) (c (σ ω)) := by rfl

/-- Discrete PC-robust loss for `p : PMF Ω`. -/
noncomputable def pmfPcRobustLoss (p : PMF Ω) (l : State → C → ℝ)
    (h : State → C) (N : State → State) (σ : Ω → State) : ℝ :=
  ∑ ω, (p ω).toReal * l (N (σ ω)) (h (σ ω))

lemma pmfPcRobustLoss_def (p : PMF Ω) (l : State → C → ℝ)
    (h : State → C) (N : State → State) (σ : Ω → State) :
    pmfPcRobustLoss p l h N σ = ∑ ω, (p ω).toReal * l (N (σ ω)) (h (σ ω)) := by rfl

/-- Discrete ER-robust loss for `p : PMF Ω`. -/
noncomputable def pmfErRobustLoss (p : PMF Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C) : ℝ :=
  ∑ ω, (p ω).toReal * l (N (σ ω)) (c (N (σ ω)))

lemma pmfErRobustLoss_def (p : PMF Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C) :
    pmfErRobustLoss p l N σ c = ∑ ω, (p ω).toReal * l (N (σ ω)) (c (N (σ ω))) := by rfl

theorem pmfErRobustLoss_eq_pmfCiRobustLoss_of_irrelevant (p : PMF Ω) (l : State → C → ℝ)
    (N : State → State) (σ : Ω → State) (c : State → C)
    (hirr : ∀ ω, IsIrrelevantPerturbation c N (σ ω)) :
    pmfErRobustLoss p l N σ c = pmfCiRobustLoss p l N σ c := by
  simp only [pmfErRobustLoss_def, pmfCiRobustLoss_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [isIrrelevantPerturbation_iff.mp (hirr ω)]

end PmfRobustLoss

end PerturbationsAndRobustLoss

/-! ### 3. Zero-One Loss, Error Region, Accuracy, and Robustness Measures -/

section AccuracyAndRobustness

variable {Ω State C : Type*}

/-- The $1\text{-}0$ classification loss $\mathbf{1}(h(\sigma) \neq y)$, returning $0$ when
$h(\sigma) = y$ and $1$ when $h(\sigma) \neq y$. -/
def zeroOneLoss [DecidableEq C] (h : State → C) (σ : State) (y : C) : ℝ :=
  if h σ = y then 0 else 1

@[simp, grind =]
lemma zeroOneLoss_apply [DecidableEq C] (h : State → C) (σ : State) (y : C) :
    zeroOneLoss h σ y = if h σ = y then 0 else 1 := by rfl

lemma zeroOneLoss_eq_zero_iff [DecidableEq C] (h : State → C) (σ : State) (y : C) :
    zeroOneLoss h σ y = 0 ↔ h σ = y := by rw [zeroOneLoss_apply]; split_ifs <;> simp_all

lemma zeroOneLoss_eq_one_iff [DecidableEq C] (h : State → C) (σ : State) (y : C) :
    zeroOneLoss h σ y = 1 ↔ h σ ≠ y := by rw [zeroOneLoss_apply]; split_ifs <;> simp_all

/-- Error region $\mathcal{M} = \{\sigma \in \mathrm{State} \mid h(\sigma) \neq c(\sigma)\}$ of
states misclassified by $h$ relative to ground truth $c$. -/
def errorRegion (h c : State → C) : Set State := {σ | h σ ≠ c σ}

@[simp, grind =]
lemma mem_errorRegion_iff {h c : State → C} {σ₀ : State} :
    σ₀ ∈ errorRegion h c ↔ h σ₀ ≠ c σ₀ := Iff.rfl

lemma zeroOneLoss_eq_indicator_errorRegion [DecidableEq C] (h c : State → C) (σ₀ : State) :
    zeroOneLoss h σ₀ (c σ₀) = Set.indicator (errorRegion h c) (fun _ ↦ (1 : ℝ)) σ₀ := by
  by_cases heq : h σ₀ = c σ₀ <;> simp [heq]

section MeasureAccuracy

variable [MeasurableSpace Ω]

/-- Classification accuracy $A = P(\{\omega \mid h_\sigma(\omega) = h_c(\omega)\})$. -/
noncomputable def accuracy (P : Measure Ω) (hσ hc : Ω → C) : ℝ := P.real {ω | hσ ω = hc ω}

lemma accuracy_def (P : Measure Ω) (hσ hc : Ω → C) :
    accuracy P hσ hc = P.real {ω | hσ ω = hc ω} := by rfl

/-- Corrupted-instance robustness accuracy (CI-robustness accuracy)
$\tilde{A} = P(\{\omega \mid h_{\mathrm{pert}}(\omega) = h_c(\omega)\})$. -/
noncomputable def ciRobustAccuracy (P : Measure Ω) (hPert hc : Ω → C) : ℝ :=
  P.real {ω | hPert ω = hc ω}

lemma ciRobustAccuracy_def (P : Measure Ω) (hPert hc : Ω → C) :
    ciRobustAccuracy P hPert hc = P.real {ω | hPert ω = hc ω} := by rfl

/-- Prediction-change robustness (PC-robustness)
$A^* = P(\{\omega \mid h_{\mathrm{pert}}(\omega) = h_\sigma(\omega)\})$. -/
noncomputable def pcRobustness (P : Measure Ω) (hPert hσ : Ω → C) : ℝ :=
  P.real {ω | hPert ω = hσ ω}

lemma pcRobustness_def (P : Measure Ω) (hPert hσ : Ω → C) :
    pcRobustness P hPert hσ = P.real {ω | hPert ω = hσ ω} := by rfl

/-- Error-region robustness accuracy (ER-robustness accuracy)
$\bar{A} = P(\{\omega \mid h_{\mathrm{pert}}(\omega) = c_{\mathrm{pert}}(\omega)\})$. -/
noncomputable def erRobustAccuracy (P : Measure Ω) (hPert cPert : Ω → C) : ℝ :=
  P.real {ω | hPert ω = cPert ω}

lemma erRobustAccuracy_def (P : Measure Ω) (hPert cPert : Ω → C) :
    erRobustAccuracy P hPert cPert = P.real {ω | hPert ω = cPert ω} := by rfl

private lemma prob_real_le_one (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := by
  rw [measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    (measure_univ (μ := P) ▸ measure_mono (Set.subset_univ s))

lemma accuracy_mem_Icc (P : Measure Ω) [IsProbabilityMeasure P] (hσ hc : Ω → C) :
    accuracy P hσ hc ∈ Set.Icc 0 1 := ⟨measureReal_nonneg, prob_real_le_one P _⟩

lemma ciRobustAccuracy_mem_Icc (P : Measure Ω) [IsProbabilityMeasure P] (hPert hc : Ω → C) :
    ciRobustAccuracy P hPert hc ∈ Set.Icc 0 1 := ⟨measureReal_nonneg, prob_real_le_one P _⟩

lemma pcRobustness_mem_Icc (P : Measure Ω) [IsProbabilityMeasure P] (hPert hσ : Ω → C) :
    pcRobustness P hPert hσ ∈ Set.Icc 0 1 := ⟨measureReal_nonneg, prob_real_le_one P _⟩

lemma erRobustAccuracy_mem_Icc (P : Measure Ω) [IsProbabilityMeasure P] (hPert cPert : Ω → C) :
    erRobustAccuracy P hPert cPert ∈ Set.Icc 0 1 := ⟨measureReal_nonneg, prob_real_le_one P _⟩

private lemma probReal_eq_one_sub_integral_ite [DecidableEq C]
    (P : Measure Ω) [IsProbabilityMeasure P] (f g : Ω → C)
    (hs : MeasurableSet {ω | f ω = g ω}) :
    P.real {ω | f ω = g ω} = 1 - ∫ ω, (if f ω = g ω then (0 : ℝ) else 1) ∂P := by
  have hind : (fun ω ↦ if f ω = g ω then (0 : ℝ) else 1) =
      Set.indicator {ω | f ω = g ω}ᶜ (fun _ ↦ (1 : ℝ)) := by
    funext ω; by_cases h : f ω = g ω <;> simp [h]
  have hsum : P.real {ω | f ω = g ω} + P.real {ω | f ω = g ω}ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hs, measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [hind, integral_indicator_const (1 : ℝ) hs.compl, smul_eq_mul, mul_one]
  linarith

/-- Bridge between accuracy $A$ and expected $1\text{-}0$ global loss: $A = 1 - L$. -/
theorem accuracy_eq_one_sub_globalLoss [DecidableEq C]
    (P : Measure Ω) [IsProbabilityMeasure P] (h c : State → C) (σ : Ω → State)
    (hs : MeasurableSet {ω | h (σ ω) = c (σ ω)}) :
    accuracy P (h ∘ σ) (c ∘ σ) = 1 - globalLoss P (zeroOneLoss h) σ (c ∘ σ) :=
  probReal_eq_one_sub_integral_ite P (h ∘ σ) (c ∘ σ) hs

/-- Bridge between CI-robustness accuracy $\tilde{A}$ and expected $1\text{-}0$ CI-robust loss:
$\tilde{A} = 1 - \tilde{L}$. -/
theorem ciRobustAccuracy_eq_one_sub_ciRobustLoss [DecidableEq C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : State → C) (N : State → State) (σ : Ω → State) (c : State → C)
    (hs : MeasurableSet {ω | h (N (σ ω)) = c (σ ω)}) :
    ciRobustAccuracy P (h ∘ N ∘ σ) (c ∘ σ) = 1 - ciRobustLoss P (zeroOneLoss h) N σ c :=
  probReal_eq_one_sub_integral_ite P (h ∘ N ∘ σ) (c ∘ σ) hs

/-- Bridge between PC-robustness $A^*$ and expected $1\text{-}0$ PC-robust loss:
$A^* = 1 - L^*$. -/
theorem pcRobustness_eq_one_sub_pcRobustLoss [DecidableEq C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : State → C) (N : State → State) (σ : Ω → State)
    (hs : MeasurableSet {ω | h (N (σ ω)) = h (σ ω)}) :
    pcRobustness P (h ∘ N ∘ σ) (h ∘ σ) = 1 - pcRobustLoss P (zeroOneLoss h) h N σ :=
  probReal_eq_one_sub_integral_ite P (h ∘ N ∘ σ) (h ∘ σ) hs

/-- Bridge between ER-robustness accuracy $\bar{A}$ and expected $1\text{-}0$ ER-robust loss:
$\bar{A} = 1 - \bar{L}$. -/
theorem erRobustAccuracy_eq_one_sub_erRobustLoss [DecidableEq C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : State → C) (N : State → State) (σ : Ω → State) (c : State → C)
    (hs : MeasurableSet {ω | h (N (σ ω)) = c (N (σ ω))}) :
    erRobustAccuracy P (h ∘ N ∘ σ) (c ∘ N ∘ σ) =
      1 - erRobustLoss P (zeroOneLoss h) N σ c :=
  probReal_eq_one_sub_integral_ite P (h ∘ N ∘ σ) (c ∘ N ∘ σ) hs

/-- Under an everywhere irrelevant perturbation, error-region robustness accuracy $\bar{A}$
coincides with corrupted-instance robustness accuracy $\tilde{A}$. -/
theorem erRobustAccuracy_eq_ciRobustAccuracy_of_irrelevant
    (P : Measure Ω) (hPert : Ω → C) (N : State → State) (σ : Ω → State) (c : State → C)
    (hirr : ∀ ω, IsIrrelevantPerturbation c N (σ ω)) :
    erRobustAccuracy P hPert (c ∘ N ∘ σ) = ciRobustAccuracy P hPert (c ∘ σ) := by
  simp only [erRobustAccuracy_def, ciRobustAccuracy_def]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply]
  rw [isIrrelevantPerturbation_iff.mp (hirr ω)]

end MeasureAccuracy

section StochasticAccuracy

variable [Fintype Ω]

/-- Expected accuracy $A_s = \sum_{\omega} p(\omega)\, P_s(h_\sigma(\omega) = h_c(\omega))$ of a
stochastic classifier $h_\sigma : \Omega \to \mathrm{PMF}\,C$ against deterministic ground-truth
labels $h_c : \Omega \to C$ under `p : PMF Ω`. -/
noncomputable def stochasticAccuracy (p : PMF Ω) (hσ : Ω → PMF C) (hc : Ω → C) : ℝ :=
  ∑ ω, (p ω).toReal * (hσ ω (hc ω)).toReal

lemma stochasticAccuracy_def (p : PMF Ω) (hσ : Ω → PMF C) (hc : Ω → C) :
    stochasticAccuracy p hσ hc = ∑ ω, (p ω).toReal * (hσ ω (hc ω)).toReal := by rfl

/-- Expected corrupted-instance robustness accuracy
$\tilde{A}_s = \sum_{\omega} p(\omega)\, P_s(h_{\mathrm{pert}}(\omega) = h_c(\omega))$. -/
noncomputable def stochasticCiRobustAccuracy (p : PMF Ω) (hPert : Ω → PMF C) (hc : Ω → C) : ℝ :=
  ∑ ω, (p ω).toReal * (hPert ω (hc ω)).toReal

lemma stochasticCiRobustAccuracy_def (p : PMF Ω) (hPert : Ω → PMF C) (hc : Ω → C) :
    stochasticCiRobustAccuracy p hPert hc = ∑ ω, (p ω).toReal * (hPert ω (hc ω)).toReal := by rfl

/-- Expected prediction-change robustness
$A^*_s = \sum_{\omega} p(\omega) \sum_{y \in C} P_s(h_{\mathrm{pert}}(\omega) = y)\,
P_s(h_\sigma(\omega) = y)$ for stochastic classifiers on a finite label space $C$. -/
noncomputable def stochasticPcRobustness [Fintype C] (p : PMF Ω) (hPert hσ : Ω → PMF C) : ℝ :=
  ∑ ω, (p ω).toReal * ∑ y, (hPert ω y).toReal * (hσ ω y).toReal

lemma stochasticPcRobustness_def [Fintype C] (p : PMF Ω) (hPert hσ : Ω → PMF C) :
    stochasticPcRobustness p hPert hσ =
      ∑ ω, (p ω).toReal * ∑ y, (hPert ω y).toReal * (hσ ω y).toReal := by rfl

/-- Expected error-region robustness accuracy
$\bar{A}_s = \sum_{\omega} p(\omega)\, P_s(h_{\mathrm{pert}}(\omega) = c_{\mathrm{pert}}(\omega))$.
-/
noncomputable def stochasticErRobustAccuracy (p : PMF Ω) (hPert : Ω → PMF C) (cPert : Ω → C) :
    ℝ :=
  ∑ ω, (p ω).toReal * (hPert ω (cPert ω)).toReal

lemma stochasticErRobustAccuracy_def (p : PMF Ω) (hPert : Ω → PMF C) (cPert : Ω → C) :
    stochasticErRobustAccuracy p hPert cPert =
      ∑ ω, (p ω).toReal * (hPert ω (cPert ω)).toReal := by rfl

private lemma sum_pmf_mul_mem_Icc (p : PMF Ω) (w : Ω → ℝ) (hw : ∀ ω, w ω ∈ Set.Icc 0 1) :
    (∑ ω, (p ω).toReal * w ω) ∈ Set.Icc 0 1 := by
  refine ⟨Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw ω).1, ?_⟩
  calc ∑ ω, (p ω).toReal * w ω ≤ ∑ ω, (p ω).toReal * 1 :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hw ω).2 ENNReal.toReal_nonneg
    _ = 1 := by simp

private lemma pmf_apply_toReal_le_one (q : PMF C) (y : C) : (q y).toReal ≤ 1 := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one q y)

lemma stochasticAccuracy_mem_Icc (p : PMF Ω) (hσ : Ω → PMF C) (hc : Ω → C) :
    stochasticAccuracy p hσ hc ∈ Set.Icc 0 1 :=
  sum_pmf_mul_mem_Icc p (fun ω ↦ (hσ ω (hc ω)).toReal)
    fun ω ↦ ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (hσ ω) (hc ω)⟩

lemma stochasticCiRobustAccuracy_mem_Icc (p : PMF Ω) (hPert : Ω → PMF C) (hc : Ω → C) :
    stochasticCiRobustAccuracy p hPert hc ∈ Set.Icc 0 1 :=
  sum_pmf_mul_mem_Icc p (fun ω ↦ (hPert ω (hc ω)).toReal)
    fun ω ↦ ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (hPert ω) (hc ω)⟩

lemma stochasticPcRobustness_mem_Icc [Fintype C] (p : PMF Ω) (hPert hσ : Ω → PMF C) :
    stochasticPcRobustness p hPert hσ ∈ Set.Icc 0 1 :=
  sum_pmf_mul_mem_Icc p (fun ω ↦ ∑ y, (hPert ω y).toReal * (hσ ω y).toReal)
    fun ω ↦ sum_pmf_mul_mem_Icc (hPert ω) (fun y ↦ (hσ ω y).toReal)
      fun y ↦ ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (hσ ω) y⟩

lemma stochasticErRobustAccuracy_mem_Icc (p : PMF Ω) (hPert : Ω → PMF C) (cPert : Ω → C) :
    stochasticErRobustAccuracy p hPert cPert ∈ Set.Icc 0 1 :=
  sum_pmf_mul_mem_Icc p (fun ω ↦ (hPert ω (cPert ω)).toReal)
    fun ω ↦ ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (hPert ω) (cPert ω)⟩

theorem stochasticErRobustAccuracy_eq_stochasticCiRobustAccuracy_of_irrelevant
    (p : PMF Ω) (hPert : Ω → PMF C) (N : State → State) (σ : Ω → State) (c : State → C)
    (hirr : ∀ ω, IsIrrelevantPerturbation c N (σ ω)) :
    stochasticErRobustAccuracy p hPert (c ∘ N ∘ σ) =
      stochasticCiRobustAccuracy p hPert (c ∘ σ) := by
  simp only [stochasticErRobustAccuracy_def, stochasticCiRobustAccuracy_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Function.comp_apply]; rw [isIrrelevantPerturbation_iff.mp (hirr ω)]

private lemma sum_pmf_pure_eq_measureReal [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (f g : Ω → C) :
    (∑ ω, (p ω).toReal * ((PMF.pure (f ω)) (g ω)).toReal) =
      p.toMeasure.real {ω | f ω = g ω} := by
  classical
  have h1 : p.toMeasure.real {ω | f ω = g ω} =
      1 - ∫ ω, (if f ω = g ω then (0 : ℝ) else 1) ∂p.toMeasure :=
    probReal_eq_one_sub_integral_ite p.toMeasure f g (.of_discrete)
  rw [h1, PMF.integral_eq_sum]
  have hsum :
      (∑ ω, (p ω).toReal • (if f ω = g ω then (0 : ℝ) else 1)) =
        ∑ ω, (p ω).toReal - ∑ ω, (p ω).toReal * ((PMF.pure (f ω)) (g ω)).toReal := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases heq : f ω = g ω
    · simp [heq, smul_eq_mul]
    · simp [heq, Ne.symm heq, PMF.pure_apply, smul_eq_mul]
  rw [hsum, PMF.sum_toReal_eq_one]; ring

lemma stochasticAccuracy_pure_eq_accuracy [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (f hc : Ω → C) :
    stochasticAccuracy p (fun ω ↦ PMF.pure (f ω)) hc = accuracy p.toMeasure f hc :=
  sum_pmf_pure_eq_measureReal p f hc

lemma stochasticPcRobustness_pure_eq_pcRobustness [Fintype C]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω) (f g : Ω → C) :
    stochasticPcRobustness p (fun ω ↦ PMF.pure (f ω)) (fun ω ↦ PMF.pure (g ω)) =
      pcRobustness p.toMeasure f g := by
  classical
  rw [pcRobustness_def, ← sum_pmf_pure_eq_measureReal p f g, stochasticPcRobustness_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single (g ω)]
  · rw [mul_comm]; simp
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · intro hmem; exact absurd (Finset.mem_univ (g ω)) hmem

end StochasticAccuracy

end AccuracyAndRobustness

/-! ### 4. Adversarial Perturbation Radii -/

section AdversarialRobustness

variable {Ω State C Δ : Type*}

/-- Corrupted-instance robustness to adversarial perturbations
$\tilde{\Delta}(h, \sigma) = \inf \{ d(\sigma, N_\delta(\sigma)) \mid
h(N_\delta(\sigma)) \neq c(\sigma) \}$. -/
noncomputable def ciAdvRobustness (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) : ℝ :=
  sInf {r : ℝ | ∃ δ, distFn σ (N δ σ) = r ∧ h (N δ σ) ≠ c σ}

lemma ciAdvRobustness_def (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) :
    ciAdvRobustness distFn N h c σ =
      sInf {r : ℝ | ∃ δ, distFn σ (N δ σ) = r ∧ h (N δ σ) ≠ c σ} := by rfl

/-- Prediction-change robustness to adversarial perturbations
$\Delta^*(h, \sigma) = \inf \{ d(\sigma, N_\delta(\sigma)) \mid
h(N_\delta(\sigma)) \neq h(\sigma) \}$. -/
noncomputable def pcAdvRobustness (distFn : State → State → ℝ) (N : Δ → State → State)
    (h : State → C) (σ : State) : ℝ :=
  sInf {r : ℝ | ∃ δ, distFn σ (N δ σ) = r ∧ h (N δ σ) ≠ h σ}

lemma pcAdvRobustness_def (distFn : State → State → ℝ) (N : Δ → State → State)
    (h : State → C) (σ : State) :
    pcAdvRobustness distFn N h σ =
      sInf {r : ℝ | ∃ δ, distFn σ (N δ σ) = r ∧ h (N δ σ) ≠ h σ} := by rfl

/-- Error-region robustness to adversarial perturbations
$\bar{\Delta}(h, \sigma) = \inf \{ d(\sigma, N_\delta(\sigma)) \mid
h(N_\delta(\sigma)) \neq c(N_\delta(\sigma)) \}$. -/
noncomputable def erAdvRobustness (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) : ℝ :=
  sInf {r : ℝ | ∃ δ, distFn σ (N δ σ) = r ∧ h (N δ σ) ≠ c (N δ σ)}

lemma erAdvRobustness_def (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) :
    erAdvRobustness distFn N h c σ =
      sInf {r : ℝ | ∃ δ, distFn σ (N δ σ) = r ∧ h (N δ σ) ≠ c (N δ σ)} := by rfl

/-- Extended nonnegative real corrupted-instance adversarial robustness radius, returning $\top$
when no perturbation in the family flips the prediction away from $c(\sigma)$. -/
noncomputable def eCiAdvRobustness (eDistFn : State → State → ℝ≥0∞) (N : Δ → State → State)
    (h c : State → C) (σ : State) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ δ, eDistFn σ (N δ σ) = r ∧ h (N δ σ) ≠ c σ}

lemma eCiAdvRobustness_def (eDistFn : State → State → ℝ≥0∞) (N : Δ → State → State)
    (h c : State → C) (σ : State) :
    eCiAdvRobustness eDistFn N h c σ =
      sInf {r : ℝ≥0∞ | ∃ δ, eDistFn σ (N δ σ) = r ∧ h (N δ σ) ≠ c σ} := by rfl

/-- Extended nonnegative real prediction-change adversarial robustness radius, returning $\top$ when
no perturbation in the family alters $h(\sigma)$. -/
noncomputable def ePcAdvRobustness (eDistFn : State → State → ℝ≥0∞) (N : Δ → State → State)
    (h : State → C) (σ : State) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ δ, eDistFn σ (N δ σ) = r ∧ h (N δ σ) ≠ h σ}

lemma ePcAdvRobustness_def (eDistFn : State → State → ℝ≥0∞) (N : Δ → State → State)
    (h : State → C) (σ : State) :
    ePcAdvRobustness eDistFn N h σ =
      sInf {r : ℝ≥0∞ | ∃ δ, eDistFn σ (N δ σ) = r ∧ h (N δ σ) ≠ h σ} := by rfl

/-- Extended nonnegative real error-region adversarial robustness radius, returning $\top$ when no
perturbation in the family moves $\sigma$ into the error region. -/
noncomputable def eErAdvRobustness (eDistFn : State → State → ℝ≥0∞) (N : Δ → State → State)
    (h c : State → C) (σ : State) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ δ, eDistFn σ (N δ σ) = r ∧ h (N δ σ) ≠ c (N δ σ)}

lemma eErAdvRobustness_def (eDistFn : State → State → ℝ≥0∞) (N : Δ → State → State)
    (h c : State → C) (σ : State) :
    eErAdvRobustness eDistFn N h c σ =
      sInf {r : ℝ≥0∞ | ∃ δ, eDistFn σ (N δ σ) = r ∧ h (N δ σ) ≠ c (N δ σ)} := by rfl

/-- Expected corrupted-instance adversarial robustness
$\langle \tilde{\Delta}(h) \rangle = \mathbf{E}_{\omega \sim P}[\tilde{\Delta}(h, \sigma(\omega))]$.
-/
noncomputable def expectedCiAdvRobustness [MeasurableSpace Ω]
    (P : Measure Ω) (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : Ω → State) : ℝ :=
  ∫ ω, ciAdvRobustness distFn N h c (σ ω) ∂P

lemma expectedCiAdvRobustness_def [MeasurableSpace Ω]
    (P : Measure Ω) (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : Ω → State) :
    expectedCiAdvRobustness P distFn N h c σ =
      ∫ ω, ciAdvRobustness distFn N h c (σ ω) ∂P := by rfl

/-- Expected prediction-change adversarial robustness
$\langle \Delta^*(h) \rangle = \mathbf{E}_{\omega \sim P}[\Delta^*(h, \sigma(\omega))]$. -/
noncomputable def expectedPcAdvRobustness [MeasurableSpace Ω]
    (P : Measure Ω) (distFn : State → State → ℝ) (N : Δ → State → State)
    (h : State → C) (σ : Ω → State) : ℝ :=
  ∫ ω, pcAdvRobustness distFn N h (σ ω) ∂P

lemma expectedPcAdvRobustness_def [MeasurableSpace Ω]
    (P : Measure Ω) (distFn : State → State → ℝ) (N : Δ → State → State)
    (h : State → C) (σ : Ω → State) :
    expectedPcAdvRobustness P distFn N h σ =
      ∫ ω, pcAdvRobustness distFn N h (σ ω) ∂P := by rfl

/-- Expected error-region adversarial robustness
$\langle \bar{\Delta}(h) \rangle = \mathbf{E}_{\omega \sim P}[\bar{\Delta}(h, \sigma(\omega))]$.
-/
noncomputable def expectedErAdvRobustness [MeasurableSpace Ω]
    (P : Measure Ω) (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : Ω → State) : ℝ :=
  ∫ ω, erAdvRobustness distFn N h c (σ ω) ∂P

lemma expectedErAdvRobustness_def [MeasurableSpace Ω]
    (P : Measure Ω) (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : Ω → State) :
    expectedErAdvRobustness P distFn N h c σ =
      ∫ ω, erAdvRobustness distFn N h c (σ ω) ∂P := by rfl

private lemma sInf_nonneg_of_nonneg {S : Set ℝ} (hS : ∀ r ∈ S, 0 ≤ r) : 0 ≤ sInf S := by
  by_cases hne : S.Nonempty
  · exact le_csInf hne hS
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma ciAdvRobustness_nonneg (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) (hnonneg : ∀ δ, 0 ≤ distFn σ (N δ σ)) :
    0 ≤ ciAdvRobustness distFn N h c σ :=
  sInf_nonneg_of_nonneg fun _ ⟨δ, hEq, _⟩ ↦ hEq ▸ hnonneg δ

lemma pcAdvRobustness_nonneg (distFn : State → State → ℝ) (N : Δ → State → State)
    (h : State → C) (σ : State) (hnonneg : ∀ δ, 0 ≤ distFn σ (N δ σ)) :
    0 ≤ pcAdvRobustness distFn N h σ :=
  sInf_nonneg_of_nonneg fun _ ⟨δ, hEq, _⟩ ↦ hEq ▸ hnonneg δ

lemma erAdvRobustness_nonneg (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) (hnonneg : ∀ δ, 0 ≤ distFn σ (N δ σ)) :
    0 ≤ erAdvRobustness distFn N h c σ :=
  sInf_nonneg_of_nonneg fun _ ⟨δ, hEq, _⟩ ↦ hEq ▸ hnonneg δ

lemma ePcAdvRobustness_eq_top_of_forall_eq (eDistFn : State → State → ℝ≥0∞)
    (N : Δ → State → State) (h : State → C) (σ : State) (hinv : ∀ δ, h (N δ σ) = h σ) :
    ePcAdvRobustness eDistFn N h σ = ⊤ := by
  rw [ePcAdvRobustness, sInf_eq_top]; rintro r ⟨δ, _, hne⟩; exact absurd (hinv δ) hne

lemma eErAdvRobustness_eq_top_of_forall_eq (eDistFn : State → State → ℝ≥0∞)
    (N : Δ → State → State) (h c : State → C) (σ : State)
    (hinv : ∀ δ, h (N δ σ) = c (N δ σ)) :
    eErAdvRobustness eDistFn N h c σ = ⊤ := by
  rw [eErAdvRobustness, sInf_eq_top]; rintro r ⟨δ, _, hne⟩; exact absurd (hinv δ) hne

private lemma toReal_sInf_ofReal_eq (f : Δ → ℝ) (P : Δ → Prop)
    (hf : ∀ δ, 0 ≤ f δ) (hne : ∃ δ, P δ) :
    (sInf {r : ℝ≥0∞ | ∃ δ, ENNReal.ofReal (f δ) = r ∧ P δ}).toReal =
      sInf {r : ℝ | ∃ δ, f δ = r ∧ P δ} := by
  obtain ⟨δ₀, hP₀⟩ := hne
  set S : Set ℝ := {r : ℝ | ∃ δ, f δ = r ∧ P δ}
  have hS_ne : S.Nonempty := ⟨f δ₀, δ₀, rfl, hP₀⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro r ⟨δ, rfl, _⟩; exact hf δ⟩
  have hT_ne_top : sInf {r : ℝ≥0∞ | ∃ δ, ENNReal.ofReal (f δ) = r ∧ P δ} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_le ⟨δ₀, rfl, hP₀⟩)
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_; rintro r ⟨δ, rfl, hP⟩
    calc (sInf {r : ℝ≥0∞ | ∃ δ, ENNReal.ofReal (f δ) = r ∧ P δ}).toReal
        ≤ (ENNReal.ofReal (f δ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (sInf_le ⟨δ, rfl, hP⟩)
      _ = f δ := ENNReal.toReal_ofReal (hf δ)
  · have hle : ENNReal.ofReal (sInf S) ≤
        sInf {r : ℝ≥0∞ | ∃ δ, ENNReal.ofReal (f δ) = r ∧ P δ} := by
      refine le_sInf ?_; rintro r ⟨δ, rfl, hP⟩
      exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨δ, rfl, hP⟩)
    exact (ENNReal.ofReal_le_iff_le_toReal hT_ne_top).mp hle

theorem toReal_eCiAdvRobustness_eq (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State)
    (hnonneg : ∀ δ, 0 ≤ distFn σ (N δ σ)) (hne : ∃ δ, h (N δ σ) ≠ c σ) :
    (eCiAdvRobustness (fun x y ↦ ENNReal.ofReal (distFn x y)) N h c σ).toReal =
      ciAdvRobustness distFn N h c σ :=
  toReal_sInf_ofReal_eq (fun δ ↦ distFn σ (N δ σ)) (fun δ ↦ h (N δ σ) ≠ c σ) hnonneg hne

theorem toReal_ePcAdvRobustness_eq (distFn : State → State → ℝ) (N : Δ → State → State)
    (h : State → C) (σ : State)
    (hnonneg : ∀ δ, 0 ≤ distFn σ (N δ σ)) (hne : ∃ δ, h (N δ σ) ≠ h σ) :
    (ePcAdvRobustness (fun x y ↦ ENNReal.ofReal (distFn x y)) N h σ).toReal =
      pcAdvRobustness distFn N h σ :=
  toReal_sInf_ofReal_eq (fun δ ↦ distFn σ (N δ σ)) (fun δ ↦ h (N δ σ) ≠ h σ) hnonneg hne

theorem toReal_eErAdvRobustness_eq (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State)
    (hnonneg : ∀ δ, 0 ≤ distFn σ (N δ σ)) (hne : ∃ δ, h (N δ σ) ≠ c (N δ σ)) :
    (eErAdvRobustness (fun x y ↦ ENNReal.ofReal (distFn x y)) N h c σ).toReal =
      erAdvRobustness distFn N h c σ :=
  toReal_sInf_ofReal_eq (fun δ ↦ distFn σ (N δ σ)) (fun δ ↦ h (N δ σ) ≠ c (N δ σ)) hnonneg hne

/-- Prediction invariance inside the open adversarial ball: every perturbation strictly closer
than `pcAdvRobustness` preserves the classifier's prediction $h(\sigma)$. -/
theorem eq_of_dist_lt_pcAdvRobustness (distFn : State → State → ℝ) (N : Δ → State → State)
    (h : State → C) (σ : State) (hnonneg : ∀ δ', 0 ≤ distFn σ (N δ' σ))
    {δ : Δ} (hlt : distFn σ (N δ σ) < pcAdvRobustness distFn N h σ) :
    h (N δ σ) = h σ := by
  by_contra hne
  have hbdd : BddBelow {r : ℝ | ∃ δ', distFn σ (N δ' σ) = r ∧ h (N δ' σ) ≠ h σ} :=
    ⟨0, by rintro r ⟨δ', rfl, _⟩; exact hnonneg δ'⟩
  exact absurd (csInf_le hbdd ⟨δ, rfl, hne⟩) (not_le_of_gt hlt)

/-- Extended nonnegative prediction invariance inside the open adversarial ball: every perturbation
strictly closer than `ePcAdvRobustness` preserves $h(\sigma)$. -/
theorem eq_of_edist_lt_ePcAdvRobustness (eDistFn : State → State → ℝ≥0∞)
    (N : Δ → State → State) (h : State → C) (σ : State)
    {δ : Δ} (hlt : eDistFn σ (N δ σ) < ePcAdvRobustness eDistFn N h σ) :
    h (N δ σ) = h σ := by
  by_contra hne
  have hmem : eDistFn σ (N δ σ) ∈
      {r : ℝ≥0∞ | ∃ δ', eDistFn σ (N δ' σ) = r ∧ h (N δ' σ) ≠ h σ} := ⟨δ, rfl, hne⟩
  exact absurd (sInf_le hmem) (not_le_of_gt hlt)

theorem eq_of_dist_lt_ciAdvRobustness (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) (hnonneg : ∀ δ', 0 ≤ distFn σ (N δ' σ))
    {δ : Δ} (hlt : distFn σ (N δ σ) < ciAdvRobustness distFn N h c σ) :
    h (N δ σ) = c σ := by
  by_contra hne
  have hbdd : BddBelow {r : ℝ | ∃ δ', distFn σ (N δ' σ) = r ∧ h (N δ' σ) ≠ c σ} :=
    ⟨0, by rintro r ⟨δ', rfl, _⟩; exact hnonneg δ'⟩
  exact absurd (csInf_le hbdd ⟨δ, rfl, hne⟩) (not_le_of_gt hlt)

/-- At any correctly classified state $h(\sigma) = c(\sigma)$, corrupted-instance adversarial
robustness $\tilde{\Delta}(h, \sigma)$ equals prediction-change adversarial robustness
$\Delta^*(h, \sigma)$. -/
theorem ciAdvRobustness_eq_pcAdvRobustness_of_eq
    (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) (heq : h σ = c σ) :
    ciAdvRobustness distFn N h c σ = pcAdvRobustness distFn N h σ := by
  simp only [ciAdvRobustness_def, pcAdvRobustness_def, heq]

theorem eCiAdvRobustness_eq_ePcAdvRobustness_of_eq
    (eDistFn : State → State → ℝ≥0∞) (N : Δ → State → State)
    (h c : State → C) (σ : State) (heq : h σ = c σ) :
    eCiAdvRobustness eDistFn N h c σ = ePcAdvRobustness eDistFn N h σ := by
  simp only [eCiAdvRobustness, ePcAdvRobustness, heq]

/-- When all perturbations in the family are irrelevant at $\sigma$, error-region adversarial
robustness $\bar{\Delta}(h, \sigma)$ equals corrupted-instance adversarial robustness
$\tilde{\Delta}(h, \sigma)$. -/
theorem erAdvRobustness_eq_ciAdvRobustness_of_irrelevant
    (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) (hirr : ∀ δ, IsIrrelevantPerturbation c (N δ) σ) :
    erAdvRobustness distFn N h c σ = ciAdvRobustness distFn N h c σ := by
  simp only [erAdvRobustness_def, ciAdvRobustness_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  rw [isIrrelevantPerturbation_iff.mp (hirr δ)]

theorem eErAdvRobustness_eq_eCiAdvRobustness_of_irrelevant
    (eDistFn : State → State → ℝ≥0∞) (N : Δ → State → State)
    (h c : State → C) (σ : State) (hirr : ∀ δ, IsIrrelevantPerturbation c (N δ) σ) :
    eErAdvRobustness eDistFn N h c σ = eCiAdvRobustness eDistFn N h c σ := by
  simp only [eErAdvRobustness, eCiAdvRobustness]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  rw [isIrrelevantPerturbation_iff.mp (hirr δ)]

theorem expectedCiAdvRobustness_eq_expectedPcAdvRobustness_of_eq [MeasurableSpace Ω]
    (P : Measure Ω) (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : Ω → State) (heq : ∀ ω, h (σ ω) = c (σ ω)) :
    expectedCiAdvRobustness P distFn N h c σ = expectedPcAdvRobustness P distFn N h σ := by
  simp only [expectedCiAdvRobustness, expectedPcAdvRobustness]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  exact ciAdvRobustness_eq_pcAdvRobustness_of_eq distFn N h c (σ ω) (heq ω)

theorem expectedErAdvRobustness_eq_expectedCiAdvRobustness_of_irrelevant [MeasurableSpace Ω]
    (P : Measure Ω) (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : Ω → State)
    (hirr : ∀ ω δ, IsIrrelevantPerturbation c (N δ) (σ ω)) :
    expectedErAdvRobustness P distFn N h c σ = expectedCiAdvRobustness P distFn N h c σ := by
  simp only [expectedErAdvRobustness, expectedCiAdvRobustness]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  exact erAdvRobustness_eq_ciAdvRobustness_of_irrelevant distFn N h c (σ ω) (hirr ω)

/-- On a misclassified state $h(\sigma) \neq c(\sigma)$ admitting a zero-distance identity
perturbation, the corrupted-instance adversarial robustness radius $\tilde{\Delta}(h, \sigma)$
vanishes. -/
theorem ciAdvRobustness_eq_zero_of_ne (distFn : State → State → ℝ) (N : Δ → State → State)
    (h c : State → C) (σ : State) (hnonneg : ∀ δ, 0 ≤ distFn σ (N δ σ))
    (hid : ∃ δ₀, N δ₀ σ = σ ∧ distFn σ σ = 0) (hne : h σ ≠ c σ) :
    ciAdvRobustness distFn N h c σ = 0 := by
  obtain ⟨δ₀, hN₀, hd₀⟩ := hid
  refine le_antisymm ?_ (ciAdvRobustness_nonneg distFn N h c σ hnonneg)
  have hbdd : BddBelow {r : ℝ | ∃ δ, distFn σ (N δ σ) = r ∧ h (N δ σ) ≠ c σ} :=
    ⟨0, by rintro r ⟨δ, rfl, _⟩; exact hnonneg δ⟩
  refine csInf_le hbdd ⟨δ₀, ?_, ?_⟩
  · rw [hN₀, hd₀]
  · rw [hN₀]; exact hne

end AdversarialRobustness

/-! ### 5. Intended-Domain Inhabitation Witness -/

section Witness

private def witnessTruth : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2

private def witnessPred : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

private def witnessAltPred : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2

private def witnessPert : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 3

private def witnessAdvFamily (δ σ : Fin 4) : Fin 4 := ⟨min (σ.val + δ.val) 3, by omega⟩

private def witnessDist (x y : Fin 4) : ℝ := |(x : ℝ) - (y : ℝ)|

private noncomputable def witnessEDist (x y : Fin 4) : ℝ≥0∞ := ENNReal.ofReal (witnessDist x y)

private lemma witnessDist_nonneg (x y : Fin 4) : 0 ≤ witnessDist x y := abs_nonneg _

private noncomputable def uniformFin4 : PMF (Fin 4) :=
  PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])

private lemma measureReal_uniform_fin4_eq (f g : Fin 4 → Fin 3) (k : ℕ)
    (hk : (Finset.univ.filter fun i : Fin 4 ↦ f i = g i).card = k) :
    uniformFin4.toMeasure.real {ω | f ω = g ω} = (k : ℝ) / 4 := by
  classical
  rw [measureReal_def, PMF.toMeasure_apply uniformFin4 (.of_discrete)]
  have htsum :
      (∑' i : Fin 4, ({ω | f ω = g ω} : Set (Fin 4)).indicator uniformFin4 i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ f i = g i), (4 : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : f i = g i
    · simp [hi, uniformFin4, PMF.ofFintype_apply]
    · simp [hi]
  rw [htsum, Finset.sum_const, hk, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private lemma witnessPcAdv_zero :
    pcAdvRobustness witnessDist witnessAdvFamily witnessPred 0 = 1 := by
  rw [pcAdvRobustness_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, by rintro r ⟨δ, rfl, _⟩; exact witnessDist_nonneg _ _⟩ ⟨1, ?_, by decide⟩
    simp [witnessDist, witnessAdvFamily]
  · refine le_csInf ⟨1, 1, by simp [witnessDist, witnessAdvFamily], by decide⟩ ?_
    rintro r ⟨δ, rfl, hne⟩; fin_cases δ
    · exact absurd rfl hne
    · simp [witnessDist, witnessAdvFamily]
    · simp [witnessDist, witnessAdvFamily]
    · simp [witnessDist, witnessAdvFamily]

/-- Concrete non-degenerate multiclass classification witness on
$\mathrm{Fin}\,4 \to \mathrm{Fin}\,3$ verifying joint satisfiability of accuracy, robustness,
perturbation, risk minimization, and adversarial radius definitions, with strictly separated values
$A = 3/4$, $\tilde{A} = 1/2$, $A^* = 1/4$, $\bar{A} = 3/4$,
$\tilde{\Delta}(h, 0) = \Delta^*(h, 0) = 1$, $\tilde{\Delta}(h, 1) = 0$, $\Delta^*(h, 1) = 2$,
$\bar{\Delta}_\infty(h, 2) = \top$, and $E_L = G_L + A_L = 1/4 + 1/4$. -/
theorem exists_finFour_classification_witness :
    ∃ (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (h hAlt c : Fin 4 → Fin 3) (N : Fin 4 → Fin 4)
      (distFn : Fin 4 → Fin 4 → ℝ) (eDistFn : Fin 4 → Fin 4 → ℝ≥0∞)
      (NAdv : Fin 4 → Fin 4 → Fin 4),
      accuracy P h c = 3 / 4 ∧
      ciRobustAccuracy P (h ∘ N) c = 1 / 2 ∧
      pcRobustness P (h ∘ N) h = 1 / 4 ∧
      erRobustAccuracy P (h ∘ N) (c ∘ N) = 3 / 4 ∧
      IsIrrelevantPerturbation c N 0 ∧
      IsRelevantPerturbation c N 2 ∧
      errorRegion h c = {1} ∧
      ciAdvRobustness distFn NAdv h c 0 = 1 ∧
      pcAdvRobustness distFn NAdv h 0 = 1 ∧
      ciAdvRobustness distFn NAdv h c 1 = 0 ∧
      pcAdvRobustness distFn NAdv h 1 = 2 ∧
      eErAdvRobustness eDistFn NAdv h c 2 = ⊤ ∧
      IsGlobalLossMinimizer P zeroOneLoss id c {h, hAlt} h ∧
      excessRisk P zeroOneLoss id c hAlt c =
        generalizationError P zeroOneLoss id c hAlt h +
          approximationError P zeroOneLoss id c h c := by
  refine ⟨uniformFin4.toMeasure, inferInstance, witnessPred, witnessAltPred, witnessTruth,
    witnessPert, witnessDist, witnessEDist, witnessAdvFamily,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [accuracy_def, measureReal_uniform_fin4_eq _ _ 3 (by decide)]; norm_num
  · rw [ciRobustAccuracy_def, measureReal_uniform_fin4_eq _ _ 2 (by decide)]; norm_num
  · rw [pcRobustness_def, measureReal_uniform_fin4_eq _ _ 1 (by decide)]; norm_num
  · rw [erRobustAccuracy_def, measureReal_uniform_fin4_eq _ _ 3 (by decide)]; norm_num
  · simp only [isIrrelevantPerturbation_iff]; decide
  · simp only [isRelevantPerturbation_iff]; decide
  · ext i; simp only [mem_errorRegion_iff, Set.mem_singleton_iff]; fin_cases i <;> decide
  · rw [ciAdvRobustness_eq_pcAdvRobustness_of_eq witnessDist witnessAdvFamily witnessPred
      witnessTruth 0 (by decide)]
    exact witnessPcAdv_zero
  · exact witnessPcAdv_zero
  · exact ciAdvRobustness_eq_zero_of_ne witnessDist witnessAdvFamily witnessPred witnessTruth 1
      (fun δ ↦ witnessDist_nonneg 1 (witnessAdvFamily δ 1))
      ⟨0, by decide, by simp [witnessDist]⟩ (by decide)
  · rw [pcAdvRobustness_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, by rintro r ⟨δ, rfl, _⟩; exact witnessDist_nonneg _ _⟩ ⟨2, ?_, by decide⟩
      simp [witnessDist, witnessAdvFamily]; norm_num
    · refine le_csInf ⟨2, 2, by simp [witnessDist, witnessAdvFamily]; norm_num, by decide⟩ ?_
      rintro r ⟨δ, rfl, hne⟩; fin_cases δ
      · exact absurd rfl hne
      · exact absurd (by decide : witnessPred (witnessAdvFamily 1 1) = witnessPred 1) hne
      · simp [witnessDist, witnessAdvFamily]; norm_num
      · simp [witnessDist, witnessAdvFamily]; norm_num
  · refine eErAdvRobustness_eq_top_of_forall_eq witnessEDist witnessAdvFamily witnessPred
      witnessTruth 2 fun δ ↦ ?_
    fin_cases δ <;> decide
  · refine ⟨Set.mem_insert _ _, fun f hf ↦ ?_⟩
    simp only [globalLoss_toMeasure_eq_pmfGlobalLoss, pmfGlobalLoss_def, uniformFin4,
      PMF.ofFintype_apply, id_eq]
    rcases hf with rfl | rfl
    · exact le_rfl
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      fin_cases i <;> simp [witnessPred, witnessAltPred, witnessTruth]
  · exact excessRisk_eq_generalizationError_add_approximationError
      uniformFin4.toMeasure zeroOneLoss id witnessTruth witnessAltPred witnessPred witnessTruth

end Witness

end Papers.arxiv_2602_15079
