module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato de Paula, Helena Mouriño, Tiago Dias
   Domingues, "Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of
   Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference",
   arXiv:2605.07829 (v1), https://arxiv.org/abs/2605.07829v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Matrix.PosDef

/-!
# Diagnostic Model, Parametric ROC Curve, Youden Index, and Misclassification Risk Definitions

Core definitions and algebraic interfaces for the two-group parametric diagnostic model, ROC curve,
Youden index, area under the ROC curve (AUC), decision-theoretic misclassification risk, estimating
function, asymptotic variance, and Wald confidence interval under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_07829.joinParams`, `Papers.arxiv_2605_07829.projGroup0`,
  `Papers.arxiv_2605_07829.projGroup1`: joint parameter vector
  $\theta = (\theta_0^\top, \theta_1^\top)^\top \in \mathbb{R}^{p_0 + p_1}$ and continuous linear
  group projections on `EuclideanSpace ℝ (ι₀ ⊕ ι₁)`.
* `Papers.arxiv_2605_07829.decisionRule`, `Papers.arxiv_2605_07829.fpf`,
  `Papers.arxiv_2605_07829.tpf`, `Papers.arxiv_2605_07829.sensitivity`,
  `Papers.arxiv_2605_07829.specificity`: threshold classification rule $\delta_c(x) =
  \mathbf{1}(x > c)$ and operating-point error/accuracy fractions.
* `Papers.arxiv_2605_07829.rocCurve`, `Papers.arxiv_2605_07829.likelihoodRatio`,
  `Papers.arxiv_2605_07829.logLikelihoodRatio`: parametric ROC curve
  $1 - F_1(Q_0(1 - r))$ and class-density likelihood / log-likelihood ratios.
* `Papers.arxiv_2605_07829.youdenIndex`, `Papers.arxiv_2605_07829.youdenMaximizerSet`,
  `Papers.arxiv_2605_07829.empiricalYoudenIndex`: population and empirical Youden criteria.
* `Papers.arxiv_2605_07829.rocIntegralAuc`, `Papers.arxiv_2605_07829.trapezoidalAucApprox`:
  integral representation of AUC and composite trapezoidal plug-in approximation.
* `Papers.arxiv_2605_07829.costPrevRatio`, `Papers.arxiv_2605_07829.misclassificationRisk`,
  `Papers.arxiv_2605_07829.optimalCutoffSet`, `Papers.arxiv_2605_07829.estimatingFunction`:
  cost-prevalence ratio $(\lambda_0 \pi_0)/(\lambda_1 \pi_1)$, expected weighted misclassification
  risk $R(c; \theta)$, optimal cutoff set $\mathcal{M}(\theta)$, and risk derivative
  $\varphi(c, \theta)$.
* `Papers.arxiv_2605_07829.asymptoticCutoffVariance`,
  `Papers.arxiv_2605_07829.separateGroupCovMatrix`,
  `Papers.arxiv_2605_07829.waldConfidenceInterval`: delta-method cutoff variance, separate-group
  inverse-Fisher block covariance matrix $\Sigma_{\mathrm{sep}}$, and Wald confidence interval.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.07829v1`):
* `\label{sec:setup}`:
  `joinParams`, `projGroup0`, `projGroup1`, `decisionRule`, `fpf`, `tpf`, `sensitivity`,
  `specificity`.
* `\label{sec:roc}`:
  `rocCurve`, `likelihoodRatio`, `logLikelihoodRatio`, `youdenIndex`, `youdenMaximizerSet`,
  `empiricalYoudenIndex`, `rocIntegralAuc`, `trapezoidalAucApprox`.
* `\label{sec:cutoff}`: `costPrevRatio`, `misclassificationRisk`,
  `optimalCutoffSet`, `estimatingFunction`, `asymptoticCutoffVariance`, `separateGroupCovMatrix`,
  `waldConfidenceInterval`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07829

open MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Block Euclidean Parameter Spaces -/

section BlockParams

variable {ι₀ ι₁ : Type*}

/-- Concatenates group parameter vectors `θ₀ : EuclideanSpace ℝ ι₀` and `θ₁ : EuclideanSpace ℝ ι₁`
into the joint parameter vector `(θ₀, θ₁) : EuclideanSpace ℝ (ι₀ ⊕ ι₁)`. -/
def joinParams (θ₀ : EuclideanSpace ℝ ι₀) (θ₁ : EuclideanSpace ℝ ι₁) :
    EuclideanSpace ℝ (ι₀ ⊕ ι₁) :=
  toLp 2 (Sum.elim θ₀.ofLp θ₁.ofLp)

/-- Unfolding formula for `joinParams`. -/
theorem joinParams_def (θ₀ : EuclideanSpace ℝ ι₀) (θ₁ : EuclideanSpace ℝ ι₁) :
    joinParams θ₀ θ₁ = toLp 2 (Sum.elim θ₀.ofLp θ₁.ofLp) := by rfl

@[simp, grind =]
theorem joinParams_inl (θ₀ : EuclideanSpace ℝ ι₀) (θ₁ : EuclideanSpace ℝ ι₁) (i : ι₀) :
    joinParams θ₀ θ₁ (Sum.inl i) = θ₀ i := by rfl

@[simp, grind =]
theorem joinParams_inr (θ₀ : EuclideanSpace ℝ ι₀) (θ₁ : EuclideanSpace ℝ ι₁) (j : ι₁) :
    joinParams θ₀ θ₁ (Sum.inr j) = θ₁ j := by rfl

@[simp, grind =]
theorem joinParams_zero :
    joinParams (0 : EuclideanSpace ℝ ι₀) (0 : EuclideanSpace ℝ ι₁) = 0 := by
  ext k; cases k <;> rfl

@[simp, grind =]
theorem joinParams_add (a₀ b₀ : EuclideanSpace ℝ ι₀) (a₁ b₁ : EuclideanSpace ℝ ι₁) :
    joinParams (a₀ + b₀) (a₁ + b₁) = joinParams a₀ a₁ + joinParams b₀ b₁ := by
  ext k; cases k <;> rfl

@[simp, grind =]
theorem joinParams_sub (a₀ b₀ : EuclideanSpace ℝ ι₀) (a₁ b₁ : EuclideanSpace ℝ ι₁) :
    joinParams (a₀ - b₀) (a₁ - b₁) = joinParams a₀ a₁ - joinParams b₀ b₁ := by
  ext k; cases k <;> rfl

@[simp, grind =]
theorem joinParams_smul (r : ℝ) (θ₀ : EuclideanSpace ℝ ι₀) (θ₁ : EuclideanSpace ℝ ι₁) :
    joinParams (r • θ₀) (r • θ₁) = r • joinParams θ₀ θ₁ := by
  ext k; cases k <;> rfl

/-- Continuous linear projection extracting the group-`0` parameter vector from a joint parameter
vector in `EuclideanSpace ℝ (ι₀ ⊕ ι₁)`. -/
def projGroup0 [Fintype ι₀] [Fintype ι₁] :
    EuclideanSpace ℝ (ι₀ ⊕ ι₁) →L[ℝ] EuclideanSpace ℝ ι₀ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ toLp 2 fun i ↦ θ (Sum.inl i)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

/-- Continuous linear projection extracting the group-`1` parameter vector from a joint parameter
vector in `EuclideanSpace ℝ (ι₀ ⊕ ι₁)`. -/
def projGroup1 [Fintype ι₀] [Fintype ι₁] :
    EuclideanSpace ℝ (ι₀ ⊕ ι₁) →L[ℝ] EuclideanSpace ℝ ι₁ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ toLp 2 fun j ↦ θ (Sum.inr j)
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }

@[simp, grind =]
theorem projGroup0_apply_coord [Fintype ι₀] [Fintype ι₁]
    (θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁)) (i : ι₀) :
    projGroup0 θ i = θ (Sum.inl i) := by rfl

@[simp, grind =]
theorem projGroup1_apply_coord [Fintype ι₀] [Fintype ι₁]
    (θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁)) (j : ι₁) :
    projGroup1 θ j = θ (Sum.inr j) := by rfl

@[simp, grind =]
theorem projGroup0_joinParams [Fintype ι₀] [Fintype ι₁]
    (θ₀ : EuclideanSpace ℝ ι₀) (θ₁ : EuclideanSpace ℝ ι₁) :
    projGroup0 (joinParams θ₀ θ₁) = θ₀ := by
  ext i; rfl

@[simp, grind =]
theorem projGroup1_joinParams [Fintype ι₀] [Fintype ι₁]
    (θ₀ : EuclideanSpace ℝ ι₀) (θ₁ : EuclideanSpace ℝ ι₁) :
    projGroup1 (joinParams θ₀ θ₁) = θ₁ := by
  ext j; rfl

@[simp, grind =]
theorem joinParams_proj [Fintype ι₀] [Fintype ι₁] (θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁)) :
    joinParams (projGroup0 θ) (projGroup1 θ) = θ := by
  ext k; cases k <;> rfl

/-- Euclidean inner product decomposes additively across `joinParams`. -/
theorem inner_joinParams [Fintype ι₀] [Fintype ι₁]
    (u₀ v₀ : EuclideanSpace ℝ ι₀) (u₁ v₁ : EuclideanSpace ℝ ι₁) :
    ⟪joinParams u₀ u₁, joinParams v₀ v₁⟫ = ⟪u₀, v₀⟫ + ⟪u₁, v₁⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, joinParams_inl, joinParams_inr]

/-- Euclidean norm-squared decomposes additively across `joinParams`. -/
theorem norm_sq_joinParams [Fintype ι₀] [Fintype ι₁]
    (u₀ : EuclideanSpace ℝ ι₀) (u₁ : EuclideanSpace ℝ ι₁) :
    ‖joinParams u₀ u₁‖ ^ 2 = ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_joinParams]

end BlockParams

/-! ### 2. Threshold Classification Rule and Operating Fractions -/

/-- Binary threshold classification rule $\delta_c(x) = \mathbf{1}(x > c)$, returning `1` when
the biomarker value `x` strictly exceeds the threshold `c` and `0` when `x ≤ c`. -/
def decisionRule (c x : ℝ) : ℝ :=
  if c < x then 1 else 0

/-- Unfolding formula for `decisionRule`. -/
theorem decisionRule_def (c x : ℝ) :
    decisionRule c x = if c < x then 1 else 0 := by rfl

@[simp, grind =]
theorem decisionRule_of_lt {c x : ℝ} (h : c < x) : decisionRule c x = 1 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

@[simp, grind =]
theorem decisionRule_of_le {c x : ℝ} (h : x ≤ c) : decisionRule c x = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- False positive fraction $\mathrm{FPF}(c) = 1 - F_0(c)$ of the non-diseased distribution `P₀`
at threshold `c`. -/
def fpf (P₀ : Measure ℝ) (c : ℝ) : ℝ :=
  1 - cdf P₀ c

/-- Unfolding formula for `fpf`. -/
theorem fpf_def (P₀ : Measure ℝ) : fpf P₀ = fun c ↦ 1 - cdf P₀ c := by rfl

@[simp, grind =]
theorem fpf_apply (P₀ : Measure ℝ) (c : ℝ) : fpf P₀ c = 1 - cdf P₀ c := by rfl

/-- True positive fraction $\mathrm{TPF}(c) = 1 - F_1(c)$ of the diseased distribution `P₁`
at threshold `c`. -/
def tpf (P₁ : Measure ℝ) (c : ℝ) : ℝ :=
  1 - cdf P₁ c

/-- Unfolding formula for `tpf`. -/
theorem tpf_def (P₁ : Measure ℝ) : tpf P₁ = fun c ↦ 1 - cdf P₁ c := by rfl

@[simp, grind =]
theorem tpf_apply (P₁ : Measure ℝ) (c : ℝ) : tpf P₁ c = 1 - cdf P₁ c := by rfl

/-- Sensitivity $\mathrm{Se}(c) = \mathrm{TPF}(c) = 1 - F_1(c)$ at threshold `c`. -/
def sensitivity (P₁ : Measure ℝ) (c : ℝ) : ℝ :=
  1 - cdf P₁ c

/-- Unfolding formula for `sensitivity`. -/
theorem sensitivity_def (P₁ : Measure ℝ) : sensitivity P₁ = fun c ↦ 1 - cdf P₁ c := by rfl

@[simp, grind =]
theorem sensitivity_apply (P₁ : Measure ℝ) (c : ℝ) : sensitivity P₁ c = 1 - cdf P₁ c := by rfl

/-- Sensitivity coincides with the true positive fraction `tpf`. -/
theorem sensitivity_eq_tpf (P₁ : Measure ℝ) (c : ℝ) : sensitivity P₁ c = tpf P₁ c := by rfl

/-- Specificity $\mathrm{Sp}(c) = 1 - \mathrm{FPF}(c) = F_0(c)$ at threshold `c`. -/
def specificity (P₀ : Measure ℝ) (c : ℝ) : ℝ :=
  cdf P₀ c

/-- Unfolding formula for `specificity`. -/
theorem specificity_def (P₀ : Measure ℝ) : specificity P₀ = fun c ↦ cdf P₀ c := by rfl

@[simp, grind =]
theorem specificity_apply (P₀ : Measure ℝ) (c : ℝ) : specificity P₀ c = cdf P₀ c := by rfl

/-- Specificity equals `1 - fpf P₀ c`. -/
theorem specificity_eq_one_sub_fpf (P₀ : Measure ℝ) (c : ℝ) :
    specificity P₀ c = 1 - fpf P₀ c := by
  simp

private lemma one_sub_cdf_eq_measureReal_Ioi (P : Measure ℝ) [IsProbabilityMeasure P] (c : ℝ) :
    1 - cdf P c = P.real (Ioi c) := by
  rw [cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

/-- For a probability measure `P₀`, `fpf P₀ c = P₀.real (Ioi c)`. -/
theorem fpf_eq_measureReal_Ioi (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] (c : ℝ) :
    fpf P₀ c = P₀.real (Ioi c) :=
  one_sub_cdf_eq_measureReal_Ioi P₀ c

/-- For a probability measure `P₁`, `tpf P₁ c = P₁.real (Ioi c)`. -/
theorem tpf_eq_measureReal_Ioi (P₁ : Measure ℝ) [IsProbabilityMeasure P₁] (c : ℝ) :
    tpf P₁ c = P₁.real (Ioi c) :=
  one_sub_cdf_eq_measureReal_Ioi P₁ c

/-! ### 3. Parametric ROC Curve, Likelihood Ratio, Youden Index, and AUC -/

/-- Parametric ROC curve $\mathrm{ROC}(r) = 1 - F_1(Q_0(1 - r))$ expressing the true positive
fraction as a function of the false positive fraction $r \in (0, 1)$, where $Q_0$ is the quantile
function `MeasureTheory.Measure.quantile` of `P₀`. -/
def rocCurve (P₀ P₁ : Measure ℝ) (r : ℝ) : ℝ :=
  1 - cdf P₁ (P₀.quantile (1 - r))

/-- Unfolding formula for `rocCurve`. -/
theorem rocCurve_def (P₀ P₁ : Measure ℝ) :
    rocCurve P₀ P₁ = fun r ↦ 1 - cdf P₁ (P₀.quantile (1 - r)) := by rfl

@[simp, grind =]
theorem rocCurve_apply (P₀ P₁ : Measure ℝ) (r : ℝ) :
    rocCurve P₀ P₁ r = 1 - cdf P₁ (P₀.quantile (1 - r)) := by rfl

/-- Density likelihood ratio $\Lambda(c) = f_1(c) / f_0(c)$ at threshold `c`. -/
def likelihoodRatio (f₀ f₁ : ℝ → ℝ) (c : ℝ) : ℝ :=
  f₁ c / f₀ c

/-- Unfolding formula for `likelihoodRatio`. -/
theorem likelihoodRatio_def (f₀ f₁ : ℝ → ℝ) :
    likelihoodRatio f₀ f₁ = fun c ↦ f₁ c / f₀ c := by rfl

@[simp, grind =]
theorem likelihoodRatio_apply (f₀ f₁ : ℝ → ℝ) (c : ℝ) :
    likelihoodRatio f₀ f₁ c = f₁ c / f₀ c := by rfl

/-- Log-likelihood ratio $g(c) = \log \Lambda(c) = \log(f_1(c) / f_0(c))$. -/
def logLikelihoodRatio (f₀ f₁ : ℝ → ℝ) (c : ℝ) : ℝ :=
  Real.log (likelihoodRatio f₀ f₁ c)

/-- Unfolding formula for `logLikelihoodRatio`. -/
theorem logLikelihoodRatio_def (f₀ f₁ : ℝ → ℝ) :
    logLikelihoodRatio f₀ f₁ = fun c ↦ Real.log (likelihoodRatio f₀ f₁ c) := by rfl

@[simp, grind =]
theorem logLikelihoodRatio_apply (f₀ f₁ : ℝ → ℝ) (c : ℝ) :
    logLikelihoodRatio f₀ f₁ c = Real.log (f₁ c / f₀ c) := by rfl

/-- On thresholds where both densities are strictly positive, `logLikelihoodRatio f₀ f₁ c` equals
`Real.log (f₁ c) - Real.log (f₀ c)`. -/
theorem logLikelihoodRatio_eq_sub {f₀ f₁ : ℝ → ℝ} {c : ℝ} (h₀ : 0 < f₀ c) (h₁ : 0 < f₁ c) :
    logLikelihoodRatio f₀ f₁ c = Real.log (f₁ c) - Real.log (f₀ c) := by
  rw [logLikelihoodRatio_apply, Real.log_div h₁.ne' h₀.ne']

/-- Population Youden index $J(c) = F_0(c) - F_1(c)$ at threshold `c`. -/
def youdenIndex (P₀ P₁ : Measure ℝ) (c : ℝ) : ℝ :=
  cdf P₀ c - cdf P₁ c

/-- Unfolding formula for `youdenIndex`. -/
theorem youdenIndex_def (P₀ P₁ : Measure ℝ) :
    youdenIndex P₀ P₁ = fun c ↦ cdf P₀ c - cdf P₁ c := by rfl

@[simp, grind =]
theorem youdenIndex_apply (P₀ P₁ : Measure ℝ) (c : ℝ) :
    youdenIndex P₀ P₁ c = cdf P₀ c - cdf P₁ c := by rfl

/-- Equivalent sensitivity-specificity identity $J(c) = \mathrm{Se}(c) + \mathrm{Sp}(c) - 1$. -/
theorem youdenIndex_eq_sensitivity_add_specificity_sub_one (P₀ P₁ : Measure ℝ) (c : ℝ) :
    youdenIndex P₀ P₁ c = sensitivity P₁ c + specificity P₀ c - 1 := by
  simp only [youdenIndex_apply, sensitivity_apply, specificity_apply]
  ring

/-- Equivalent vertical ROC distance identity $J(c) = \mathrm{TPF}(c) - \mathrm{FPF}(c)$. -/
theorem youdenIndex_eq_tpf_sub_fpf (P₀ P₁ : Measure ℝ) (c : ℝ) :
    youdenIndex P₀ P₁ c = tpf P₁ c - fpf P₀ c := by
  simp only [youdenIndex_apply, tpf_apply, fpf_apply]
  ring

/-- Set of population Youden maximisers $\arg\max_{c \in [a, b]} J(c)$ over the compact admissible
interval $\mathcal{C} = [a, b]$. -/
def youdenMaximizerSet (a b : ℝ) (P₀ P₁ : Measure ℝ) : Set ℝ :=
  {c ∈ Icc a b | IsMaxOn (youdenIndex P₀ P₁) (Icc a b) c}

/-- Unfolding formula for `youdenMaximizerSet`. -/
theorem youdenMaximizerSet_def (a b : ℝ) (P₀ P₁ : Measure ℝ) :
    youdenMaximizerSet a b P₀ P₁ =
      {c ∈ Icc a b | IsMaxOn (youdenIndex P₀ P₁) (Icc a b) c} := by rfl

@[simp, grind =]
theorem mem_youdenMaximizerSet_iff {a b : ℝ} {P₀ P₁ : Measure ℝ} {c : ℝ} :
    c ∈ youdenMaximizerSet a b P₀ P₁ ↔ c ∈ Icc a b ∧ IsMaxOn (youdenIndex P₀ P₁) (Icc a b) c := by
  rfl

/-- Empirical Youden objective $\frac{1}{n_1} \sum_j \mathbf{1}(X_{1j} > c) +
\frac{1}{n_0} \sum_i \mathbf{1}(X_{0i} \le c) - 1$ for finite negative and positive samples `X₀`
and `X₁`. -/
def empiricalYoudenIndex {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (X₀ : ι₀ → ℝ) (X₁ : ι₁ → ℝ) (c : ℝ) : ℝ :=
  ((Finset.univ.filter fun j ↦ c < X₁ j).card : ℝ) / (Fintype.card ι₁ : ℝ) +
    ((Finset.univ.filter fun i ↦ X₀ i ≤ c).card : ℝ) / (Fintype.card ι₀ : ℝ) - 1

/-- Unfolding formula for `empiricalYoudenIndex`. -/
theorem empiricalYoudenIndex_def {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (X₀ : ι₀ → ℝ) (X₁ : ι₁ → ℝ) (c : ℝ) :
    empiricalYoudenIndex X₀ X₁ c =
      ((Finset.univ.filter fun j ↦ c < X₁ j).card : ℝ) / (Fintype.card ι₁ : ℝ) +
        ((Finset.univ.filter fun i ↦ X₀ i ≤ c).card : ℝ) / (Fintype.card ι₀ : ℝ) - 1 := by rfl

/-- For a nonempty negative sample `ι₀`, the empirical Youden objective equals
`ProbabilityTheory.empiricalTpr X₁ c - ProbabilityTheory.empiricalFpr X₀ c`. -/
theorem empiricalYoudenIndex_eq_empiricalTpr_sub_empiricalFpr
    {ι₀ ι₁ : Type*} [Fintype ι₀] [Nonempty ι₀] [Fintype ι₁]
    (X₀ : ι₀ → ℝ) (X₁ : ι₁ → ℝ) (c : ℝ) :
    empiricalYoudenIndex X₀ X₁ c = empiricalTpr X₁ c - empiricalFpr X₀ c := by
  have hcard₀ : (Fintype.card ι₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpart : (Finset.univ.filter fun i : ι₀ ↦ c < X₀ i).card +
      (Finset.univ.filter fun i : ι₀ ↦ X₀ i ≤ c).card = Fintype.card ι₀ := by
    have hnot : (Finset.univ.filter fun i : ι₀ ↦ X₀ i ≤ c) =
        Finset.univ.filter fun i : ι₀ ↦ ¬ c < X₀ i := by
      ext i; simp [not_lt]
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hsum : ((Finset.univ.filter fun i : ι₀ ↦ c < X₀ i).card : ℝ) / (Fintype.card ι₀ : ℝ) +
      ((Finset.univ.filter fun i : ι₀ ↦ X₀ i ≤ c).card : ℝ) / (Fintype.card ι₀ : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart, div_self hcard₀]
  rw [empiricalYoudenIndex_def, empiricalTpr_def, empiricalFpr_def]
  linarith

/-- Area under the parametric ROC curve $\mathrm{AUC} = \int_0^1 \mathrm{ROC}(r)\,\mathrm{d}r$. -/
def rocIntegralAuc (P₀ P₁ : Measure ℝ) : ℝ :=
  ∫ r in Ioo (0 : ℝ) 1, rocCurve P₀ P₁ r

/-- Unfolding formula for `rocIntegralAuc`. -/
theorem rocIntegralAuc_def (P₀ P₁ : Measure ℝ) :
    rocIntegralAuc P₀ P₁ = ∫ r in Ioo (0 : ℝ) 1, rocCurve P₀ P₁ r := by rfl

/-- Composite trapezoidal approximation $\frac{1}{h}\bigl[\frac{1}{2} +
\sum_{i=1}^{h-1} (1 - F_1(Q_0(i/h)))\bigr]$ of `rocIntegralAuc P₀ P₁` on `h` equal subintervals. -/
def trapezoidalAucApprox (P₀ P₁ : Measure ℝ) (h : ℕ) : ℝ :=
  (h : ℝ)⁻¹ * (1 / 2 + ∑ i ∈ Finset.Ico 1 h, (1 - cdf P₁ (P₀.quantile ((i : ℝ) / (h : ℝ)))))

/-- Unfolding formula for `trapezoidalAucApprox`. -/
theorem trapezoidalAucApprox_def (P₀ P₁ : Measure ℝ) (h : ℕ) :
    trapezoidalAucApprox P₀ P₁ h =
      (h : ℝ)⁻¹ * (1 / 2 + ∑ i ∈ Finset.Ico 1 h, (1 - cdf P₁ (P₀.quantile ((i : ℝ) / (h : ℝ))))) :=
  by rfl

/-! ### 4. Misclassification Risk, Optimal Cutoffs, Estimating Function, and Wald Inference -/

/-- Cost-prevalence ratio $(\lambda_0 \pi_0) / (\lambda_1 \pi_1)$ governing the optimal ROC slope
and likelihood-ratio threshold. -/
def costPrevRatio (lam₀ lam₁ π₀ π₁ : ℝ) : ℝ :=
  (lam₀ * π₀) / (lam₁ * π₁)

/-- Unfolding formula for `costPrevRatio`. -/
theorem costPrevRatio_def (lam₀ lam₁ π₀ π₁ : ℝ) :
    costPrevRatio lam₀ lam₁ π₀ π₁ = (lam₀ * π₀) / (lam₁ * π₁) := by rfl

@[simp, grind =]
theorem costPrevRatio_apply (lam₀ lam₁ π₀ π₁ : ℝ) :
    costPrevRatio lam₀ lam₁ π₀ π₁ = (lam₀ * π₀) / (lam₁ * π₁) := by rfl

/-- Positivity of `costPrevRatio` under positive misclassification costs and prevalences. -/
theorem costPrevRatio_pos {lam₀ lam₁ π₀ π₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) :
    0 < costPrevRatio lam₀ lam₁ π₀ π₁ := by
  rw [costPrevRatio_apply]; positivity

/-- Expected weighted misclassification risk
$R(c) = \lambda_1 \pi_1 F_1(c) + \lambda_0 \pi_0 (1 - F_0(c))$ at threshold `c` for cumulative
distribution functions `F₀` and `F₁`. -/
def misclassificationRisk (lam₀ lam₁ π₀ π₁ : ℝ) (F₀ F₁ : ℝ → ℝ) (c : ℝ) : ℝ :=
  lam₁ * π₁ * F₁ c + lam₀ * π₀ * (1 - F₀ c)

/-- Unfolding formula for `misclassificationRisk`. -/
theorem misclassificationRisk_def (lam₀ lam₁ π₀ π₁ : ℝ) (F₀ F₁ : ℝ → ℝ) :
    misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁ =
      fun c ↦ lam₁ * π₁ * F₁ c + lam₀ * π₀ * (1 - F₀ c) := by rfl

@[simp, grind =]
theorem misclassificationRisk_apply (lam₀ lam₁ π₀ π₁ : ℝ) (F₀ F₁ : ℝ → ℝ) (c : ℝ) :
    misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁ c =
      lam₁ * π₁ * F₁ c + lam₀ * π₀ * (1 - F₀ c) := by rfl

/-- For probability measures `P₀` and `P₁`, the weighted misclassification risk decomposes into
weighted false-negative probability $\lambda_1 \pi_1 P_1((-\infty, c])$ plus weighted false-positive
probability $\lambda_0 \pi_0 P_0((c, \infty))$. -/
theorem misclassificationRisk_cdf_eq_tail_probs (lam₀ lam₁ π₀ π₁ : ℝ)
    (P₀ P₁ : Measure ℝ) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (c : ℝ) :
    misclassificationRisk lam₀ lam₁ π₀ π₁ (cdf P₀) (cdf P₁) c =
      lam₁ * π₁ * P₁.real (Iic c) + lam₀ * π₀ * P₀.real (Ioi c) := by
  rw [misclassificationRisk_apply, one_sub_cdf_eq_measureReal_Ioi, cdf_eq_real]

/-- Under symmetric weighted costs $\lambda_0 \pi_0 = \lambda_1 \pi_1$, the misclassification risk
is affine-antitone in the Youden index:
$R(c) = \lambda_0 \pi_0 (1 - J(c))$. -/
theorem misclassificationRisk_eq_mul_one_sub_youdenIndex
    {lam₀ lam₁ π₀ π₁ : ℝ} (hsym : lam₀ * π₀ = lam₁ * π₁) (P₀ P₁ : Measure ℝ) (c : ℝ) :
    misclassificationRisk lam₀ lam₁ π₀ π₁ (cdf P₀) (cdf P₁) c =
      lam₀ * π₀ * (1 - youdenIndex P₀ P₁ c) := by
  rw [misclassificationRisk_apply, youdenIndex_apply, ← hsym]
  ring

/-- Set of global risk minimisers $\mathcal{M}(\theta) = \arg\min_{c \in [a, b]} R(c; \theta)$ over
the admissible interval $\mathcal{C} = [a, b]$. -/
def optimalCutoffSet (a b lam₀ lam₁ π₀ π₁ : ℝ) (F₀ F₁ : ℝ → ℝ) : Set ℝ :=
  {c ∈ Icc a b | IsMinOn (misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁) (Icc a b) c}

/-- Unfolding formula for `optimalCutoffSet`. -/
theorem optimalCutoffSet_def (a b lam₀ lam₁ π₀ π₁ : ℝ) (F₀ F₁ : ℝ → ℝ) :
    optimalCutoffSet a b lam₀ lam₁ π₀ π₁ F₀ F₁ =
      {c ∈ Icc a b | IsMinOn (misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁) (Icc a b) c} := by rfl

@[simp, grind =]
theorem mem_optimalCutoffSet_iff {a b lam₀ lam₁ π₀ π₁ : ℝ} {F₀ F₁ : ℝ → ℝ} {c : ℝ} :
    c ∈ optimalCutoffSet a b lam₀ lam₁ π₀ π₁ F₀ F₁ ↔
      c ∈ Icc a b ∧ IsMinOn (misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁) (Icc a b) c := by
  rfl

/-- Estimating function $\varphi(c, \theta) = \lambda_1 \pi_1 f_1(c; \theta_1) -
\lambda_0 \pi_0 f_0(c; \theta_0)$ representing the threshold derivative of the misclassification
risk. -/
def estimatingFunction (lam₀ lam₁ π₀ π₁ : ℝ) (f₀ f₁ : ℝ → ℝ) (c : ℝ) : ℝ :=
  lam₁ * π₁ * f₁ c - lam₀ * π₀ * f₀ c

/-- Unfolding formula for `estimatingFunction`. -/
theorem estimatingFunction_def (lam₀ lam₁ π₀ π₁ : ℝ) (f₀ f₁ : ℝ → ℝ) :
    estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ =
      fun c ↦ lam₁ * π₁ * f₁ c - lam₀ * π₀ * f₀ c := by rfl

@[simp, grind =]
theorem estimatingFunction_apply (lam₀ lam₁ π₀ π₁ : ℝ) (f₀ f₁ : ℝ → ℝ) (c : ℝ) :
    estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c =
      lam₁ * π₁ * f₁ c - lam₀ * π₀ * f₀ c := by rfl

/-- Asymptotic cutoff variance formula
$V = ([\nabla_\theta \varphi]^\top \Sigma [\nabla_\theta \varphi]) / (\partial_c \varphi)^2$
evaluated on a parameter gradient vector `gradPhi`, covariance matrix `Sigma`, and scalar slope
`slopePhi`. -/
def asymptoticCutoffVariance {ι : Type*} [Fintype ι]
    (gradPhi : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (slopePhi : ℝ) : ℝ :=
  (gradPhi.ofLp ⬝ᵥ Sigma.mulVec gradPhi.ofLp) / slopePhi ^ 2

/-- Unfolding formula for `asymptoticCutoffVariance`. -/
theorem asymptoticCutoffVariance_def {ι : Type*} [Fintype ι]
    (gradPhi : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (slopePhi : ℝ) :
    asymptoticCutoffVariance gradPhi Sigma slopePhi =
      (gradPhi.ofLp ⬝ᵥ Sigma.mulVec gradPhi.ofLp) / slopePhi ^ 2 := by rfl

@[simp, grind =]
theorem asymptoticCutoffVariance_apply {ι : Type*} [Fintype ι]
    (gradPhi : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (slopePhi : ℝ) :
    asymptoticCutoffVariance gradPhi Sigma slopePhi =
      (gradPhi.ofLp ⬝ᵥ Sigma.mulVec gradPhi.ofLp) / slopePhi ^ 2 := by rfl

/-- Nonnegativity of `asymptoticCutoffVariance` whenever `Sigma` is positive semidefinite. -/
theorem asymptoticCutoffVariance_nonneg {ι : Type*} [Fintype ι]
    (gradPhi : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (slopePhi : ℝ) :
    0 ≤ asymptoticCutoffVariance gradPhi Sigma slopePhi :=
  div_nonneg (hSigma.dotProduct_mulVec_nonneg gradPhi.ofLp) (sq_nonneg slopePhi)

/-- Block-diagonal asymptotic covariance matrix
$\Sigma_{\mathrm{sep}} = \mathrm{diag}(\eta_0^{-1} I_0^{-1},\, \eta_1^{-1} I_1^{-1})$ for
independent separate-group maximum likelihood estimators with limiting sample proportions
`η₀, η₁` and per-observation Fisher information matrices `I₀, I₁`. -/
def separateGroupCovMatrix {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁]
    (η₀ η₁ : ℝ) (I₀ : Matrix ι₀ ι₀ ℝ) (I₁ : Matrix ι₁ ι₁ ℝ) :
    Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ :=
  Matrix.fromBlocks (η₀⁻¹ • I₀⁻¹) 0 0 (η₁⁻¹ • I₁⁻¹)

/-- Unfolding formula for `separateGroupCovMatrix`. -/
theorem separateGroupCovMatrix_def {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁]
    (η₀ η₁ : ℝ) (I₀ : Matrix ι₀ ι₀ ℝ) (I₁ : Matrix ι₁ ι₁ ℝ) :
    separateGroupCovMatrix η₀ η₁ I₀ I₁ =
      Matrix.fromBlocks (η₀⁻¹ • I₀⁻¹) 0 0 (η₁⁻¹ • I₁⁻¹) := by rfl

/-- Asymptotic standard error $\mathrm{se}(\hat{c}) = \sqrt{\hat{V} / n}$ of the plug-in cutoff
estimator. -/
def cutoffStandardError (vHat : ℝ) (n : ℕ) : ℝ :=
  √(vHat / (n : ℝ))

/-- Unfolding formula for `cutoffStandardError`. -/
theorem cutoffStandardError_def (vHat : ℝ) (n : ℕ) :
    cutoffStandardError vHat n = √(vHat / (n : ℝ)) := by rfl

@[simp, grind =]
theorem cutoffStandardError_apply (vHat : ℝ) (n : ℕ) :
    cutoffStandardError vHat n = √(vHat / (n : ℝ)) := by rfl

/-- Wald $(1 - \alpha)$ confidence interval
$[\hat{c} - z_{1 - \alpha/2}\sqrt{\hat{V}/n},\, \hat{c} + z_{1 - \alpha/2}\sqrt{\hat{V}/n}]$ for
the optimal cutoff, with normal critical value `zCrit = z_{1 - α/2}`. -/
def waldConfidenceInterval (cHat vHat zCrit : ℝ) (n : ℕ) : Set ℝ :=
  Icc (cHat - zCrit * cutoffStandardError vHat n) (cHat + zCrit * cutoffStandardError vHat n)

/-- Unfolding formula for `waldConfidenceInterval`. -/
theorem waldConfidenceInterval_def (cHat vHat zCrit : ℝ) (n : ℕ) :
    waldConfidenceInterval cHat vHat zCrit n =
      Icc (cHat - zCrit * cutoffStandardError vHat n)
        (cHat + zCrit * cutoffStandardError vHat n) := by rfl

@[simp, grind =]
theorem mem_waldConfidenceInterval_iff {cHat vHat zCrit : ℝ} {n : ℕ} {c : ℝ} :
    c ∈ waldConfidenceInterval cHat vHat zCrit n ↔
      cHat - zCrit * √(vHat / (n : ℝ)) ≤ c ∧ c ≤ cHat + zCrit * √(vHat / (n : ℝ)) := by
  rfl

end Papers.arxiv_2605_07829
