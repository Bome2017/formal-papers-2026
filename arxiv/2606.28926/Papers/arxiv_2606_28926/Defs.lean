module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.ExponentialFamily.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2606_28926.Calculus

/-!
# Probabilistic In-Context Learning Model, EER, Regularity Assumptions, and Exponential Families

Defines the coupled parametric conditional distribution model, maximum likelihood estimator (MLE),
conditional Kullback–Leibler divergence via Mathlib's `InformationTheory.klDiv`, expected excessive
risk (EER), Fisher information matrix (FIM), the five standing regularity assumptions, and
conditional exponential families built on `PaperLib.Statistics.ExponentialFamily.Basic`
for *A Theoretical Interpretation of In-Context Learning via Probabilistic Modeling* (Zhenyu Liu,
Huaze Tang, Shao-Lun Huang, `arXiv:2606.28926v1`).

## Main declarations

* `ConditionalDensityFamily`: genuinely coupled parametric family of conditional densities
  $P_{Y|X}^{(\alpha)}(y \mid x)$ with respect to a reference measure $\nu$, inducing
  `condMeasure`, `logDensity`, `jointCondMeasure`, `jointCondDensity`, `jointLogLikelihood`,
  `score`, `logDensityHessian`, `avgScore`, `avgHessian`, `IsMLE`, `condKLDiv` (via
  `InformationTheory.klDiv`), `expectedLogDensity`, `eer`, `fim`, and `avgDemFIM`.
* `HasZeroMeanScore`, `HasBoundedFIM`, `HasHessianSingularValueLowerBound`,
  `HasBoundedThirdPartialDeriv`, `HasBoundedScoreFourthMoment`: the five standing regularity
  assumptions (Section II, Eqs. (3)–(7)), with integrability guards against Bochner-integral
  junk values.
* `ConditionalExponentialFamily`: conditional exponential family
  $P_{Y|X}^{(\alpha)}(y \mid x) = h(x, y) \exp(\alpha^{\mathrm{T}} f(x, y) - b(\alpha, x))$ built
  directly on `ProbabilityTheory.logPartition`, `ProbabilityTheory.expFamilyPDFReal`, and
  `ProbabilityTheory.expFamilyMeasure`, with canonical coercion `toConditionalDensityFamily`.

## Source correspondence

* Section II, lines 111–209, Eqs. `\label{eq:def_eer}`, `\label{eq:def_fim}`,
  `\label{eq:regular}`–`\label{eq:finite_fourth_moment}`, and `\label{eq:exp_family}`.

## Formalization notes

None. All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_28926

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ContDiff ENNReal InnerProductSpace MatrixOrder NNReal

/-! ### Section II: Coupled Parametric Conditional Distribution Family -/

/-- A coupled parametric family of conditional probability densities $P_{Y|X}^{(\alpha)}(y \mid x)$
on $\mathcal{Y}$ with respect to a reference measure $\nu$ over parameter domain
$\mathcal{A} \subseteq \mathbb{R}^K$. The conditional measure `condMeasure` is defined by
`refMeasure.withDensity` and the log-density `logDensity` is defined as `Real.log ∘ condDensity`. -/
@[ext]
structure ConditionalDensityFamily (K : ℕ) (𝒳 𝒴 : Type*) [MeasurableSpace 𝒴] where
  /-- Parameter domain $\mathcal{A} \subseteq \mathbb{R}^K$. -/
  paramDomain : Set (Fin K → ℝ)
  /-- Reference measure $\nu$ on $\mathcal{Y}$ (e.g., Lebesgue or counting measure). -/
  refMeasure : Measure 𝒴
  /-- Conditional probability density $P_{Y|X}^{(\alpha)}(y \mid x)$ with respect to $\nu$. -/
  condDensity : (Fin K → ℝ) → 𝒳 → 𝒴 → ℝ
  /-- Strict positivity $P_{Y|X}^{(\alpha)}(y \mid x) > 0$ on $\mathcal{A}$. -/
  condDensity_pos : ∀ α ∈ paramDomain, ∀ x y, 0 < condDensity α x y
  /-- Measurability of $y \mapsto P_{Y|X}^{(\alpha)}(y \mid x)$ on $\mathcal{A}$. -/
  measurable_condDensity : ∀ α ∈ paramDomain, ∀ x, Measurable (condDensity α x)
  /-- Integrability of $y \mapsto P_{Y|X}^{(\alpha)}(y \mid x)$ with respect to $\nu$. -/
  integrable_condDensity : ∀ α ∈ paramDomain, ∀ x, Integrable (condDensity α x) refMeasure
  /-- Normalization $\int_{\mathcal{Y}} P_{Y|X}^{(\alpha)}(y \mid x)\,\mathrm{d}\nu(y) = 1$. -/
  integral_condDensity_eq_one :
    ∀ α ∈ paramDomain, ∀ x, ∫ y, condDensity α x y ∂refMeasure = 1

namespace ConditionalDensityFamily

variable {K : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- The conditional probability distribution $P_{Y|X}^{(\alpha)}(\cdot \mid x)$ obtained from
`P.refMeasure` via the density `P.condDensity α x`. -/
noncomputable def condMeasure (P : ConditionalDensityFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) : Measure 𝒴 :=
  P.refMeasure.withDensity (fun y ↦ ENNReal.ofReal (P.condDensity α x y))

/-- Definitional expansion of `condMeasure`. -/
theorem condMeasure_def (P : ConditionalDensityFamily K 𝒳 𝒴) (α : Fin K → ℝ) (x : 𝒳) :
    P.condMeasure α x =
      P.refMeasure.withDensity (fun y ↦ ENNReal.ofReal (P.condDensity α x y)) := by rfl

/-- For every $\alpha \in \mathcal{A}$ and $x \in \mathcal{X}$, `P.condMeasure α x` is a
probability measure. -/
theorem isProbabilityMeasure_condMeasure (P : ConditionalDensityFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) (x : 𝒳) :
    IsProbabilityMeasure (P.condMeasure α x) := by
  refine ⟨?_⟩
  rw [condMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (P.integrable_condDensity α hα x)
      (ae_of_all _ fun y ↦ (P.condDensity_pos α hα x y).le),
    P.integral_condDensity_eq_one α hα x, ENNReal.ofReal_one]

/-- The conditional log-density $\log P_{Y|X}^{(\alpha)}(y \mid x)$. -/
noncomputable def logDensity (P : ConditionalDensityFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) : ℝ :=
  Real.log (P.condDensity α x y)

/-- Definitional expansion of `logDensity`. -/
theorem logDensity_def (P : ConditionalDensityFamily K 𝒳 𝒴) (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) :
    P.logDensity α x y = Real.log (P.condDensity α x y) := by rfl

/-- Measurability of $y \mapsto \log P_{Y|X}^{(\alpha)}(y \mid x)$ for $\alpha \in \mathcal{A}$. -/
theorem measurable_logDensity (P : ConditionalDensityFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) (x : 𝒳) :
    Measurable (fun y ↦ P.logDensity α x y) := by
  simp only [logDensity_def]
  exact Real.measurable_log.comp (P.measurable_condDensity α hα x)

/-- Change-of-measure formula relating `P.condMeasure α₁ x` and `P.condMeasure α₂ x` via the
density ratio $P_{Y|X}^{(\alpha_1)}(y \mid x) / P_{Y|X}^{(\alpha_2)}(y \mid x)$. -/
theorem condMeasure_eq_withDensity_div (P : ConditionalDensityFamily K 𝒳 𝒴)
    {α₁ α₂ : Fin K → ℝ} (h₁ : α₁ ∈ P.paramDomain) (h₂ : α₂ ∈ P.paramDomain) (x : 𝒳) :
    P.condMeasure α₁ x = (P.condMeasure α₂ x).withDensity
      (fun y ↦ ENNReal.ofReal (P.condDensity α₁ x y / P.condDensity α₂ x y)) := by
  have hm₂ : Measurable (fun y ↦ ENNReal.ofReal (P.condDensity α₂ x y)) :=
    ENNReal.measurable_ofReal.comp (P.measurable_condDensity α₂ h₂ x)
  have hm_div : Measurable (fun y ↦ ENNReal.ofReal (P.condDensity α₁ x y / P.condDensity α₂ x y)) :=
    ENNReal.measurable_ofReal.comp
      ((P.measurable_condDensity α₁ h₁ x).div (P.measurable_condDensity α₂ h₂ x))
  rw [condMeasure_def, condMeasure_def, ← withDensity_mul P.refMeasure hm₂ hm_div]
  congr 1
  ext y
  change ENNReal.ofReal (P.condDensity α₁ x y) =
    ENNReal.ofReal (P.condDensity α₂ x y) *
      ENNReal.ofReal (P.condDensity α₁ x y / P.condDensity α₂ x y)
  rw [← ENNReal.ofReal_mul (P.condDensity_pos α₂ h₂ x y).le,
    mul_div_cancel₀ _ (P.condDensity_pos α₂ h₂ x y).ne']

/-- Mutual absolute continuity of conditional distributions at any two parameters in
$\mathcal{A}$. -/
theorem condMeasure_absolutelyContinuous (P : ConditionalDensityFamily K 𝒳 𝒴)
    {α₁ α₂ : Fin K → ℝ} (h₁ : α₁ ∈ P.paramDomain) (h₂ : α₂ ∈ P.paramDomain) (x : 𝒳) :
    P.condMeasure α₁ x ≪ P.condMeasure α₂ x := by
  rw [P.condMeasure_eq_withDensity_div h₁ h₂ x]
  exact withDensity_absolutelyContinuous _ _

/-- Almost-everywhere Radon–Nikodym derivative between conditional distributions at two parameters
in $\mathcal{A}$. -/
theorem rnDeriv_condMeasure (P : ConditionalDensityFamily K 𝒳 𝒴)
    {α₁ α₂ : Fin K → ℝ} (h₁ : α₁ ∈ P.paramDomain) (h₂ : α₂ ∈ P.paramDomain) (x : 𝒳) :
    (P.condMeasure α₁ x).rnDeriv (P.condMeasure α₂ x) =ᵐ[P.condMeasure α₁ x]
      fun y ↦ ENNReal.ofReal (P.condDensity α₁ x y / P.condDensity α₂ x y) := by
  have : IsProbabilityMeasure (P.condMeasure α₂ x) := P.isProbabilityMeasure_condMeasure h₂ x
  have hmeas : Measurable
      (fun y ↦ ENNReal.ofReal (P.condDensity α₁ x y / P.condDensity α₂ x y)) :=
    ENNReal.measurable_ofReal.comp
      ((P.measurable_condDensity α₁ h₁ x).div (P.measurable_condDensity α₂ h₂ x))
  have hae₂ : (P.condMeasure α₁ x).rnDeriv (P.condMeasure α₂ x) =ᵐ[P.condMeasure α₂ x]
      fun y ↦ ENNReal.ofReal (P.condDensity α₁ x y / P.condDensity α₂ x y) := by
    rw [P.condMeasure_eq_withDensity_div h₁ h₂ x]
    exact Measure.rnDeriv_withDensity (P.condMeasure α₂ x) hmeas
  exact (P.condMeasure_absolutelyContinuous h₁ h₂ x).ae_eq hae₂

/-- Almost-everywhere log-likelihood ratio between conditional distributions at two parameters in
$\mathcal{A}$. -/
theorem llr_condMeasure (P : ConditionalDensityFamily K 𝒳 𝒴)
    {α₁ α₂ : Fin K → ℝ} (h₁ : α₁ ∈ P.paramDomain) (h₂ : α₂ ∈ P.paramDomain) (x : 𝒳) :
    MeasureTheory.llr (P.condMeasure α₁ x) (P.condMeasure α₂ x) =ᵐ[P.condMeasure α₁ x]
      fun y ↦ P.logDensity α₁ x y - P.logDensity α₂ x y := by
  filter_upwards [P.rnDeriv_condMeasure h₁ h₂ x] with y hy
  simp only [MeasureTheory.llr, hy]
  have hp₁ := P.condDensity_pos α₁ h₁ x y
  have hp₂ := P.condDensity_pos α₂ h₂ x y
  rw [ENNReal.toReal_ofReal (div_pos hp₁ hp₂).le, Real.log_div hp₁.ne' hp₂.ne',
    logDensity_def, logDensity_def]

/-- The joint conditional distribution $P_{Y^n|X^n}^{(\alpha)}(\cdot \mid x^n)$ of $n$ conditionally
independent demonstration answers $Y^n$ given inputs $x^n$. -/
noncomputable def jointCondMeasure (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) : Measure (Fin n → 𝒴) :=
  Measure.pi (fun i : Fin n ↦ P.condMeasure α (x i))

/-- Definitional expansion of `jointCondMeasure`. -/
theorem jointCondMeasure_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) :
    P.jointCondMeasure α x = Measure.pi (fun i : Fin n ↦ P.condMeasure α (x i)) := by rfl

/-- For $\alpha \in \mathcal{A}$, `P.jointCondMeasure α x` is a probability measure on
$\mathcal{Y}^n$. -/
theorem isProbabilityMeasure_jointCondMeasure (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) (x : Fin n → 𝒳) :
    IsProbabilityMeasure (P.jointCondMeasure α x) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (P.condMeasure α (x i)) :=
    fun i ↦ P.isProbabilityMeasure_condMeasure hα (x i)
  rw [jointCondMeasure_def]
  infer_instance

/-- The factorized joint conditional density
$P_{Y^n|X^n}^{(\alpha)}(y^n \mid x^n) = \prod_{i=1}^n P_{Y|X}^{(\alpha)}(y_i \mid x_i)$. -/
noncomputable def jointCondDensity (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) : ℝ :=
  ∏ i : Fin n, P.condDensity α (x i) (y i)

/-- Definitional expansion of `jointCondDensity`. -/
theorem jointCondDensity_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.jointCondDensity α x y = ∏ i : Fin n, P.condDensity α (x i) (y i) := by rfl

/-- The joint conditional log-likelihood
$\log P_{Y^n|X^n}^{(\alpha)}(y^n \mid x^n) = \sum_{i=1}^n \log P_{Y|X}^{(\alpha)}(y_i \mid x_i)$. -/
noncomputable def jointLogLikelihood (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) : ℝ :=
  ∑ i : Fin n, P.logDensity α (x i) (y i)

/-- Definitional expansion of `jointLogLikelihood`. -/
theorem jointLogLikelihood_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.jointLogLikelihood α x y = ∑ i : Fin n, P.logDensity α (x i) (y i) := by rfl

/-- For $\alpha \in \mathcal{A}$, the joint log-likelihood equals the logarithm of the product joint
conditional density. -/
theorem jointLogLikelihood_eq_log_jointCondDensity (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.jointLogLikelihood α x y = Real.log (P.jointCondDensity α x y) := by
  rw [jointLogLikelihood_def, jointCondDensity_def,
    Real.log_prod (fun i _ ↦ (P.condDensity_pos α hα (x i) (y i)).ne')]
  exact Finset.sum_congr rfl fun i _ ↦ P.logDensity_def α (x i) (y i)

/-- The score function $\frac{\partial}{\partial \alpha} \log P_{Y|X}^{(\alpha)}(y \mid x)$. -/
noncomputable def score (P : ConditionalDensityFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) : Fin K → ℝ :=
  grad (fun α' ↦ P.logDensity α' x y) α

/-- Definitional expansion of `score`. -/
theorem score_def (P : ConditionalDensityFamily K 𝒳 𝒴) (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) :
    P.score α x y = grad (fun α' ↦ P.logDensity α' x y) α := by rfl

/-- Coordinate evaluation of `score`. -/
@[simp, grind =] theorem score_apply (P : ConditionalDensityFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) (k : Fin K) :
    P.score α x y k = partialDeriv k (fun α' ↦ P.logDensity α' x y) α := by rfl

/-- The Hessian matrix $\frac{\partial^2}{\partial \alpha \partial \alpha^{\mathrm{T}}}
\log P_{Y|X}^{(\alpha)}(y \mid x)$ of the conditional log-density. -/
noncomputable def logDensityHessian (P : ConditionalDensityFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) : Matrix (Fin K) (Fin K) ℝ :=
  hessian (fun α' ↦ P.logDensity α' x y) α

/-- Definitional expansion of `logDensityHessian`. -/
theorem logDensityHessian_def (P : ConditionalDensityFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) :
    P.logDensityHessian α x y = hessian (fun α' ↦ P.logDensity α' x y) α := by rfl

/-- Entrywise evaluation of `logDensityHessian`. -/
@[simp, grind =] theorem logDensityHessian_apply (P : ConditionalDensityFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) (j k : Fin K) :
    P.logDensityHessian α x y j k =
      partialDeriv k (partialDeriv j (fun α' ↦ P.logDensity α' x y)) α := by rfl

/-- The empirical average score function
$l(\alpha; y^n) = \frac{1}{n} \sum_{i=1}^n \frac{\partial}{\partial \alpha}
\log P_{Y|X}^{(\alpha)}(y_i \mid x_i)$. -/
noncomputable def avgScore (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) : Fin K → ℝ :=
  fun k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, P.score α (x i) (y i) k

/-- Coordinate evaluation of `avgScore`. -/
@[simp, grind =] theorem avgScore_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) (k : Fin K) :
    P.avgScore α x y k = (n : ℝ)⁻¹ * ∑ i : Fin n, P.score α (x i) (y i) k := by rfl

/-- Vector expansion of `avgScore` as $(n : \mathbb{R})^{-1} \bullet \sum_{i=1}^n
\mathrm{score}$. -/
theorem avgScore_eq_inv_smul_sum_score (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.avgScore α x y = (n : ℝ)⁻¹ • ∑ i : Fin n, P.score α (x i) (y i) := by
  ext k; simp [avgScore]

/-- The empirical average log-density Hessian matrix $\nabla^{\mathrm{T}} l(\alpha; y^n)$. -/
noncomputable def avgHessian (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) : Matrix (Fin K) (Fin K) ℝ :=
  fun j k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, P.logDensityHessian α (x i) (y i) j k

/-- Entrywise evaluation of `avgHessian`. -/
@[simp, grind =] theorem avgHessian_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) (j k : Fin K) :
    P.avgHessian α x y j k =
      (n : ℝ)⁻¹ * ∑ i : Fin n, P.logDensityHessian α (x i) (y i) j k := by rfl

/-- Matrix expansion of `avgHessian` as the average of single-demonstration Hessians. -/
theorem avgHessian_eq_inv_smul_sum_logDensityHessian (P : ConditionalDensityFamily K 𝒳 𝒴)
    {n : ℕ} (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.avgHessian α x y = (n : ℝ)⁻¹ • ∑ i : Fin n, P.logDensityHessian α (x i) (y i) := by
  ext j k; simp [avgHessian, Matrix.sum_apply]

/-- When each demonstration score component is differentiable at $\alpha$, the Jacobian of
`avgScore` equals `avgHessian`. -/
theorem jacobian_avgScore_eq_avgHessian (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (hdiff : ∀ i : Fin n, ∀ j : Fin K,
      DifferentiableAt ℝ (fun α' ↦ P.score α' (x i) (y i) j) α) :
    jacobian (fun α' ↦ P.avgScore α' x y) α = P.avgHessian α x y := by
  ext j k
  simp only [jacobian_apply, avgScore_apply, avgHessian_apply, logDensityHessian_apply,
    partialDeriv_const_mul]
  congr 1
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, P.score (Function.update α k t) (x i) (y i) j)
      (∑ i : Fin n, partialDeriv k (partialDeriv j (fun α' ↦ P.logDensity α' (x i) (y i))) α)
      (α k) :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_update_of_differentiableAt k (hdiff i j)
  exact hsum.deriv

/-- Predicate stating that $\alpha^* \in \mathcal{A}$ is a maximum log-likelihood estimator (MLE)
for demonstrations $(x^n, y^n)$ over `P.paramDomain`. -/
def IsMLE (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (x : Fin n → 𝒳) (y : Fin n → 𝒴) (αStar : Fin K → ℝ) : Prop :=
  αStar ∈ P.paramDomain ∧
    ∀ α ∈ P.paramDomain, P.jointLogLikelihood α x y ≤ P.jointLogLikelihood αStar x y

/-- Definitional expansion of `IsMLE`. -/
theorem isMLE_iff (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (x : Fin n → 𝒳) (y : Fin n → 𝒴) (αStar : Fin K → ℝ) :
    P.IsMLE x y αStar ↔
      αStar ∈ P.paramDomain ∧
        ∀ α ∈ P.paramDomain, P.jointLogLikelihood α x y ≤ P.jointLogLikelihood αStar x y :=
  Iff.rfl

/-- First-order stationarity of the MLE: if $\alpha^* \in \mathrm{int}(\mathcal{A})$ is an MLE, the
sum of demonstration scores at $\alpha^*$ vanishes. -/
theorem sum_score_eq_zero_of_isMLE (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {x : Fin n → 𝒳} {y : Fin n → 𝒴} {αStar : Fin K → ℝ}
    (hMLE : P.IsMLE x y αStar) (hint : αStar ∈ interior P.paramDomain)
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun α' ↦ P.logDensity α' (x i) (y i)) αStar) :
    ∑ i : Fin n, P.score αStar (x i) (y i) = 0 := by
  ext k; simp only [Finset.sum_apply, Pi.zero_apply]
  have hloc : IsLocalMax (fun α' ↦ P.jointLogLikelihood α' x y) αStar :=
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hint) hMLE.2
  have hcont : Filter.Tendsto (fun t : ℝ ↦ Function.update αStar k t)
      (nhds (αStar k)) (nhds αStar) := by
    simpa only [Function.update_eq_self] using
      (_root_.hasDerivAt_update αStar k (αStar k)).continuousAt.tendsto
  have hloc1 : IsLocalMax
      (fun t : ℝ ↦ P.jointLogLikelihood (Function.update αStar k t) x y) (αStar k) := by
    simpa only [IsLocalMax, IsMaxFilter, Function.update_eq_self] using hcont.eventually hloc
  have hsum : HasDerivAt
      (fun t : ℝ ↦ P.jointLogLikelihood (Function.update αStar k t) x y)
      (∑ i : Fin n, P.score αStar (x i) (y i) k) (αStar k) :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_update_of_differentiableAt k (hdiff i)
  rw [← hsum.deriv]; exact hloc1.deriv_eq_zero

/-- First-order stationarity of the MLE: $l(\alpha^*; y^n) = 0$ for an interior MLE $\alpha^*$. -/
theorem avgScore_eq_zero_of_isMLE (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {x : Fin n → 𝒳} {y : Fin n → 𝒴} {αStar : Fin K → ℝ}
    (hMLE : P.IsMLE x y αStar) (hint : αStar ∈ interior P.paramDomain)
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun α' ↦ P.logDensity α' (x i) (y i)) αStar) :
    P.avgScore αStar x y = 0 := by
  rw [avgScore_eq_inv_smul_sum_score, sum_score_eq_zero_of_isMLE P hMLE hint hdiff, smul_zero]

/-- Conditional Kullback–Leibler divergence
$D_{\mathrm{KL}}(P_{Y|X}^{(\alpha_{\mathrm{true}})} \parallel P_{Y|X}^{(\alpha_{\mathrm{est}})})$
at query input $x_{\mathrm{Q}}$, defined directly via Mathlib's canonical
`InformationTheory.klDiv`. -/
noncomputable def condKLDiv (P : ConditionalDensityFamily K 𝒳 𝒴)
    (αTrue αEst : Fin K → ℝ) (xQ : 𝒳) : ℝ :=
  (InformationTheory.klDiv (P.condMeasure αTrue xQ) (P.condMeasure αEst xQ)).toReal

/-- Definitional expansion of `condKLDiv`. -/
theorem condKLDiv_def (P : ConditionalDensityFamily K 𝒳 𝒴)
    (αTrue αEst : Fin K → ℝ) (xQ : 𝒳) :
    P.condKLDiv αTrue αEst xQ =
      (InformationTheory.klDiv (P.condMeasure αTrue xQ) (P.condMeasure αEst xQ)).toReal := by rfl

/-- Nonnegativity of the conditional KL divergence. -/
theorem condKLDiv_nonneg (P : ConditionalDensityFamily K 𝒳 𝒴)
    (αTrue αEst : Fin K → ℝ) (xQ : 𝒳) : 0 ≤ P.condKLDiv αTrue αEst xQ :=
  ENNReal.toReal_nonneg

/-- The conditional KL divergence between a parameter in $\mathcal{A}$ and itself is zero. -/
@[simp] theorem condKLDiv_self (P : ConditionalDensityFamily K 𝒳 𝒴)
    {αTrue : Fin K → ℝ} (hTrue : αTrue ∈ P.paramDomain) (xQ : 𝒳) :
    P.condKLDiv αTrue αTrue xQ = 0 := by
  have : IsProbabilityMeasure (P.condMeasure αTrue xQ) :=
    P.isProbabilityMeasure_condMeasure hTrue xQ
  rw [condKLDiv_def, InformationTheory.klDiv_self, ENNReal.toReal_zero]

/-- Gibbs' inequality: for $\alpha_{\mathrm{true}}, \alpha_{\mathrm{est}} \in \mathcal{A}$ with
integrable log-density ratio, the log-density difference integral is nonnegative. -/
theorem integral_logDensity_sub_nonneg (P : ConditionalDensityFamily K 𝒳 𝒴)
    {αTrue αEst : Fin K → ℝ} (hTrue : αTrue ∈ P.paramDomain) (hEst : αEst ∈ P.paramDomain)
    (xQ : 𝒳)
    (hInt : Integrable (fun y ↦ P.logDensity αTrue xQ y - P.logDensity αEst xQ y)
      (P.condMeasure αTrue xQ)) :
    0 ≤ ∫ y, (P.logDensity αTrue xQ y - P.logDensity αEst xQ y) ∂(P.condMeasure αTrue xQ) := by
  have : IsProbabilityMeasure (P.condMeasure αTrue xQ) :=
    P.isProbabilityMeasure_condMeasure hTrue xQ
  have hm₁ : Measurable (fun y ↦ ENNReal.ofReal (P.condDensity αTrue xQ y)) :=
    ENNReal.measurable_ofReal.comp (P.measurable_condDensity αTrue hTrue xQ)
  have hratio_int : Integrable (fun y ↦ P.condDensity αEst xQ y / P.condDensity αTrue xQ y)
      (P.condMeasure αTrue xQ) := by
    rw [condMeasure_def,
      integrable_withDensity_iff hm₁ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (P.integrable_condDensity αEst hEst xQ).congr (ae_of_all _ fun y ↦ ?_)
    have hp := P.condDensity_pos αTrue hTrue xQ y
    simp only [ENNReal.toReal_ofReal hp.le]
    exact (div_mul_cancel₀ _ hp.ne').symm
  have hratio_eval :
      ∫ y, (P.condDensity αEst xQ y / P.condDensity αTrue xQ y) ∂(P.condMeasure αTrue xQ) = 1 := by
    rw [condMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hm₁
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr :
        (fun y ↦ (ENNReal.ofReal (P.condDensity αTrue xQ y)).toReal •
          (P.condDensity αEst xQ y / P.condDensity αTrue xQ y)) =
        fun y ↦ P.condDensity αEst xQ y := by
      ext y
      have hp := P.condDensity_pos αTrue hTrue xQ y
      simp only [ENNReal.toReal_ofReal hp.le, smul_eq_mul, mul_div_cancel₀ _ hp.ne']
    rw [hcongr, P.integral_condDensity_eq_one αEst hEst xQ]
  have hpt : ∀ y,
      1 - P.condDensity αEst xQ y / P.condDensity αTrue xQ y ≤
        P.logDensity αTrue xQ y - P.logDensity αEst xQ y := by
    intro y
    have hp₁ := P.condDensity_pos αTrue hTrue xQ y
    have hp₂ := P.condDensity_pos αEst hEst xQ y
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp₂ hp₁)
    rw [Real.log_div hp₂.ne' hp₁.ne'] at hlog
    rw [logDensity_def, logDensity_def]
    linarith
  have hsub_int : Integrable
      (fun y ↦ (1 : ℝ) - P.condDensity αEst xQ y / P.condDensity αTrue xQ y)
      (P.condMeasure αTrue xQ) := (integrable_const (1 : ℝ)).sub hratio_int
  have hmono := integral_mono hsub_int hInt hpt
  rw [integral_sub (integrable_const (1 : ℝ)) hratio_int, integral_const, hratio_eval] at hmono
  simpa using hmono

/-- Integral representation of `condKLDiv` matching Section II of the paper: whenever
$\alpha_{\mathrm{true}}, \alpha_{\mathrm{est}} \in \mathcal{A}$ and the log-density ratio is
integrable,
$$D_{\mathrm{KL}}(P_{Y|X}^{(\alpha_{\mathrm{true}})} \parallel P_{Y|X}^{(\alpha_{\mathrm{est}})})
  = \mathbb{E}_{P_{Y|X}^{(\alpha_{\mathrm{true}})}}
    \bigl[\log P_{Y|X}^{(\alpha_{\mathrm{true}})}(Y \mid x_{\mathrm{Q}})
      - \log P_{Y|X}^{(\alpha_{\mathrm{est}})}(Y \mid x_{\mathrm{Q}})\bigr].$$ -/
theorem condKLDiv_eq_integral_sub (P : ConditionalDensityFamily K 𝒳 𝒴)
    {αTrue αEst : Fin K → ℝ} (hTrue : αTrue ∈ P.paramDomain) (hEst : αEst ∈ P.paramDomain)
    (xQ : 𝒳)
    (hInt : Integrable (fun y ↦ P.logDensity αTrue xQ y - P.logDensity αEst xQ y)
      (P.condMeasure αTrue xQ)) :
    P.condKLDiv αTrue αEst xQ =
      ∫ y, (P.logDensity αTrue xQ y - P.logDensity αEst xQ y) ∂(P.condMeasure αTrue xQ) := by
  have : IsProbabilityMeasure (P.condMeasure αTrue xQ) :=
    P.isProbabilityMeasure_condMeasure hTrue xQ
  have : IsProbabilityMeasure (P.condMeasure αEst xQ) :=
    P.isProbabilityMeasure_condMeasure hEst xQ
  have hac := P.condMeasure_absolutelyContinuous hTrue hEst xQ
  have hllr := P.llr_condMeasure hTrue hEst xQ
  have hInt_llr : Integrable (MeasureTheory.llr (P.condMeasure αTrue xQ) (P.condMeasure αEst xQ))
      (P.condMeasure αTrue xQ) := hInt.congr hllr.symm
  rw [condKLDiv_def, InformationTheory.klDiv_of_ac_of_integrable hac hInt_llr]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr,
    ENNReal.toReal_ofReal (P.integral_logDensity_sub_nonneg hTrue hEst xQ hInt)]

/-- Expected log-likelihood function
$g(\alpha) = \mathbb{E}_{P_{Y|X}^{(\alpha_{\mathrm{true}})}}[\log P_{Y|X}^{(\alpha)}(Y \mid
x_{\mathrm{Q}}) \mid X = x_{\mathrm{Q}}]$. -/
noncomputable def expectedLogDensity (P : ConditionalDensityFamily K 𝒳 𝒴)
    (αTrue : Fin K → ℝ) (xQ : 𝒳) (α : Fin K → ℝ) : ℝ :=
  ∫ y, P.logDensity α xQ y ∂(P.condMeasure αTrue xQ)

/-- Definitional expansion of `expectedLogDensity`. -/
theorem expectedLogDensity_def (P : ConditionalDensityFamily K 𝒳 𝒴)
    (αTrue : Fin K → ℝ) (xQ : 𝒳) (α : Fin K → ℝ) :
    P.expectedLogDensity αTrue xQ α =
      ∫ y, P.logDensity α xQ y ∂(P.condMeasure αTrue xQ) := by rfl

/-- Decomposition $D_{\mathrm{KL}}(P_{Y|X}^{(\alpha_{\mathrm{true}})} \parallel
P_{Y|X}^{(\alpha_{\mathrm{est}})}) = -(g(\alpha_{\mathrm{est}}) - g(\alpha_{\mathrm{true}}))$. -/
theorem condKLDiv_eq_neg_sub_expectedLogDensity (P : ConditionalDensityFamily K 𝒳 𝒴)
    {αTrue αEst : Fin K → ℝ} (hTrue : αTrue ∈ P.paramDomain) (hEst : αEst ∈ P.paramDomain)
    (xQ : 𝒳)
    (hTrueInt : Integrable (fun y ↦ P.logDensity αTrue xQ y) (P.condMeasure αTrue xQ))
    (hEstInt : Integrable (fun y ↦ P.logDensity αEst xQ y) (P.condMeasure αTrue xQ)) :
    P.condKLDiv αTrue αEst xQ =
      -(P.expectedLogDensity αTrue xQ αEst - P.expectedLogDensity αTrue xQ αTrue) := by
  rw [P.condKLDiv_eq_integral_sub hTrue hEst xQ (hTrueInt.sub hEstInt),
    integral_sub hTrueInt hEstInt, expectedLogDensity_def, expectedLogDensity_def]
  ring

/-- The expected excessive risk (EER) $\ell(x_{\mathrm{Q}}; x^n)$ from Eq. `\label{eq:def_eer}`. -/
noncomputable def eer (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (αMLE : (Fin n → 𝒴) → (Fin K → ℝ)) (xQ : 𝒳) (x : Fin n → 𝒳) : ℝ :=
  ∫ y : Fin n → 𝒴, P.condKLDiv αTrue (αMLE y) xQ ∂(P.jointCondMeasure αTrue x)

/-- Definitional expansion of `eer`. -/
theorem eer_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (αMLE : (Fin n → 𝒴) → (Fin K → ℝ)) (xQ : 𝒳) (x : Fin n → 𝒳) :
    P.eer αTrue αMLE xQ x =
      ∫ y : Fin n → 𝒴, P.condKLDiv αTrue (αMLE y) xQ ∂(P.jointCondMeasure αTrue x) := by rfl

/-- The Fisher information matrix (FIM) $J(\alpha; x) \in \mathbb{R}^{K \times K}$ from
Eq. `\label{eq:def_fim}`. -/
noncomputable def fim (P : ConditionalDensityFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) : Matrix (Fin K) (Fin K) ℝ :=
  fun j k ↦ -∫ y, P.logDensityHessian α x y j k ∂(P.condMeasure α x)

/-- Entrywise evaluation of `fim`. -/
@[simp, grind =] theorem fim_apply (P : ConditionalDensityFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) (j k : Fin K) :
    P.fim α x j k = -∫ y, P.logDensityHessian α x y j k ∂(P.condMeasure α x) := by rfl

/-- The average demonstration Fisher information matrix
$\bar{J}(\alpha; x^n) = \frac{1}{n} \sum_{i=1}^n J(\alpha; x_i)$. -/
noncomputable def avgDemFIM (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) : Matrix (Fin K) (Fin K) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, P.fim α (x i)

/-- Definitional expansion of `avgDemFIM`. -/
theorem avgDemFIM_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) :
    P.avgDemFIM α x = (n : ℝ)⁻¹ • ∑ i : Fin n, P.fim α (x i) := by rfl

/-- Entrywise evaluation of `avgDemFIM`. -/
theorem avgDemFIM_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (j k : Fin K) :
    P.avgDemFIM α x j k = (n : ℝ)⁻¹ * ∑ i : Fin n, P.fim α (x i) j k := by
  simp [avgDemFIM, Matrix.sum_apply]

/-! ### Standing Regularity Assumptions 1–5 (Section II, Eqs. (3)–(7)) -/

/-- Assumption 1 (regularity condition, Eq. `\label{eq:regular}`): the score function is integrable
and has mean zero across $x \in \mathcal{X}$ and $\alpha \in \mathcal{A}$. -/
def HasZeroMeanScore (P : ConditionalDensityFamily K 𝒳 𝒴) : Prop :=
  ∀ x : 𝒳, ∀ α ∈ P.paramDomain, ∀ k : Fin K,
    Integrable (fun y ↦ P.score α x y k) (P.condMeasure α x) ∧
      ∫ y, P.score α x y k ∂(P.condMeasure α x) = 0

/-- Definitional expansion of `HasZeroMeanScore`. -/
theorem hasZeroMeanScore_iff (P : ConditionalDensityFamily K 𝒳 𝒴) :
    P.HasZeroMeanScore ↔
      ∀ x : 𝒳, ∀ α ∈ P.paramDomain, ∀ k : Fin K,
        Integrable (fun y ↦ P.score α x y k) (P.condMeasure α x) ∧
          ∫ y, P.score α x y k ∂(P.condMeasure α x) = 0 := Iff.rfl

/-- Assumption 2 (finite FIM, Eq. `\label{eq:finite_fim}`): $J(\alpha; x_{\mathrm{Q}}) \preceq
c_1 I$ and $J(\alpha; x_i) \preceq c_1 I$ for all $\alpha \in \mathcal{A}$ and $i = 1, \dots, n$,
with $c_1 > 0$. -/
def HasBoundedFIM (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (xQ : 𝒳) (x : Fin n → 𝒳) (c₁ : ℝ) : Prop :=
  0 < c₁ ∧
    (∀ α ∈ P.paramDomain, (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - P.fim α xQ).PosSemidef) ∧
    ∀ α ∈ P.paramDomain, ∀ i : Fin n,
      (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - P.fim α (x i)).PosSemidef

/-- Definitional expansion of `HasBoundedFIM`. -/
theorem hasBoundedFIM_iff (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (xQ : 𝒳) (x : Fin n → 𝒳) (c₁ : ℝ) :
    P.HasBoundedFIM xQ x c₁ ↔
      0 < c₁ ∧
        (∀ α ∈ P.paramDomain, (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - P.fim α xQ).PosSemidef) ∧
        ∀ α ∈ P.paramDomain, ∀ i : Fin n,
          (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - P.fim α (x i)).PosSemidef := Iff.rfl

/-- Assumption 3 (singular values for Hessian bounded away from zero,
Eq. `\label{eq:positive_fim}`): there exists $c_2 > 0$ such that
$\sigma_{\min}(\nabla^{\mathrm{T}} l(\alpha; y^n)) \ge c_2$ for all $\alpha \in \mathcal{A}$ and
$y^n \in \mathcal{Y}^n$, using canonical `Matrix.minSingularValue`. -/
def HasHessianSingularValueLowerBound (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (x : Fin n → 𝒳) (c₂ : ℝ) : Prop :=
  0 < c₂ ∧ ∀ α ∈ P.paramDomain, ∀ y : Fin n → 𝒴,
    c₂ ≤ Matrix.minSingularValue (P.avgHessian α x y)

/-- Definitional expansion of `HasHessianSingularValueLowerBound`. -/
theorem hasHessianSingularValueLowerBound_iff (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (x : Fin n → 𝒳) (c₂ : ℝ) :
    P.HasHessianSingularValueLowerBound x c₂ ↔
      0 < c₂ ∧ ∀ α ∈ P.paramDomain, ∀ y : Fin n → 𝒴,
        c₂ ≤ Matrix.minSingularValue (P.avgHessian α x y) := Iff.rfl

/-- Assumption 4 (finite third-order derivative, Eq. `\label{eq:finite_third_order_dem}`): all
third-order partial derivatives of $\log P_{Y|X}^{(\alpha)}(y \mid x)$ at $x_{\mathrm{Q}}$ and
$x_1, \dots, x_n$ are bounded in absolute value by $c_3 \ge 0$. -/
def HasBoundedThirdPartialDeriv (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (xQ : 𝒳) (x : Fin n → 𝒳) (c₃ : ℝ) : Prop :=
  0 ≤ c₃ ∧
    (∀ α ∈ P.paramDomain, ∀ y : 𝒴, ∀ j k l : Fin K,
      |partialDeriv3 j k l (fun α' ↦ P.logDensity α' xQ y) α| ≤ c₃) ∧
    ∀ α ∈ P.paramDomain, ∀ y : 𝒴, ∀ i : Fin n, ∀ j k l : Fin K,
      |partialDeriv3 j k l (fun α' ↦ P.logDensity α' (x i) y) α| ≤ c₃

/-- Definitional expansion of `HasBoundedThirdPartialDeriv`. -/
theorem hasBoundedThirdPartialDeriv_iff (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (xQ : 𝒳) (x : Fin n → 𝒳) (c₃ : ℝ) :
    P.HasBoundedThirdPartialDeriv xQ x c₃ ↔
      0 ≤ c₃ ∧
        (∀ α ∈ P.paramDomain, ∀ y : 𝒴, ∀ j k l : Fin K,
          |partialDeriv3 j k l (fun α' ↦ P.logDensity α' xQ y) α| ≤ c₃) ∧
        ∀ α ∈ P.paramDomain, ∀ y : 𝒴, ∀ i : Fin n, ∀ j k l : Fin K,
          |partialDeriv3 j k l (fun α' ↦ P.logDensity α' (x i) y) α| ≤ c₃ := Iff.rfl

/-- Assumption 5 (finite fourth moment of score function, Eq. `\label{eq:finite_fourth_moment}`):
the fourth power of the Euclidean score norm is integrable and bounded in expectation by $c_4$ for
each demonstration $i = 1, \dots, n$. -/
def HasBoundedScoreFourthMoment (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (c₄ : ℝ) : Prop :=
  ∀ i : Fin n,
    Integrable (fun y ↦ vecNorm (P.score αTrue (x i) y) ^ 4) (P.condMeasure αTrue (x i)) ∧
      ∫ y, vecNorm (P.score αTrue (x i) y) ^ 4 ∂(P.condMeasure αTrue (x i)) ≤ c₄

/-- Definitional expansion of `HasBoundedScoreFourthMoment`. -/
theorem hasBoundedScoreFourthMoment_iff (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (c₄ : ℝ) :
    P.HasBoundedScoreFourthMoment αTrue x c₄ ↔
      ∀ i : Fin n,
        Integrable (fun y ↦ vecNorm (P.score αTrue (x i) y) ^ 4) (P.condMeasure αTrue (x i)) ∧
          ∫ y, vecNorm (P.score αTrue (x i) y) ^ 4 ∂(P.condMeasure αTrue (x i)) ≤ c₄ := Iff.rfl

end ConditionalDensityFamily

/-! ### Conditional Exponential Families on `PaperLib.Statistics.ExponentialFamily.Basic`
-/

/-- A conditional exponential family
$$P_{Y|X}^{(\alpha)}(y \mid x) = h(x, y) \exp\bigl(\alpha^{\mathrm{T}} f(x, y) -
b(\alpha, x)\bigr)$$
built directly on the canonical exponential-family definitions in
`PaperLib.Statistics.ExponentialFamily.Basic`. The log-partition function $b(\alpha, x)$,
conditional density, and conditional probability measure are all canonically derived from
`refMeasure`, `baseDensity`, and `embedding`. -/
@[ext]
structure ConditionalExponentialFamily (K : ℕ) (𝒳 𝒴 : Type*) [MeasurableSpace 𝒴] where
  /-- Open parameter domain $\mathcal{A} \subseteq \mathbb{R}^K$. -/
  paramDomain : Set (Fin K → ℝ)
  /-- Openness of the parameter domain $\mathcal{A}$. -/
  isOpen_paramDomain : IsOpen paramDomain
  /-- Reference measure $\nu$ on $\mathcal{Y}$. -/
  refMeasure : Measure 𝒴
  /-- Strictly positive measurable base / carrier density $h(x, y) > 0$. -/
  baseDensity : 𝒳 → 𝒴 → ℝ
  /-- Semantic embedding $f(x, y) \in \mathbb{R}^K$ generated by the pre-trained LLM. -/
  embedding : 𝒳 → 𝒴 → (Fin K → ℝ)
  /-- Strict positivity of the base density $h(x, y) > 0$. -/
  baseDensity_pos : ∀ x y, 0 < baseDensity x y
  /-- Measurability of $y \mapsto h(x, y)$. -/
  measurable_baseDensity : ∀ x, Measurable (baseDensity x)
  /-- Measurability of $y \mapsto f(x, y)$. -/
  measurable_embedding : ∀ x, Measurable (embedding x)
  /-- Every parameter in $\mathcal{A}$ lies in the natural parameter domain for every $x$. -/
  paramDomain_subset_naturalParamDomain :
    ∀ x, paramDomain ⊆
      ProbabilityTheory.naturalParamDomain refMeasure (baseDensity x) (embedding x)

namespace ConditionalExponentialFamily

variable {K : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- Canonical log-partition function $b(\alpha, x) = \log \int h(x, y) \exp(\alpha^{\mathrm{T}}
f(x, y))\,\mathrm{d}\nu(y)$ via `ProbabilityTheory.logPartition`. -/
noncomputable def logPartition (E : ConditionalExponentialFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) : ℝ :=
  ProbabilityTheory.logPartition E.refMeasure (E.baseDensity x) (E.embedding x) α

/-- Definitional expansion of `logPartition`. -/
theorem logPartition_def (E : ConditionalExponentialFamily K 𝒳 𝒴) (α : Fin K → ℝ) (x : 𝒳) :
    E.logPartition α x =
      ProbabilityTheory.logPartition E.refMeasure (E.baseDensity x) (E.embedding x) α := by rfl

/-- Canonical conditional probability measure $P_{Y|X}^{(\alpha)}(\cdot \mid x)$ via
`ProbabilityTheory.expFamilyMeasure`. -/
noncomputable def condMeasure (E : ConditionalExponentialFamily K 𝒳 𝒴)
    (α : Fin K → ℝ) (x : 𝒳) : Measure 𝒴 :=
  ProbabilityTheory.expFamilyMeasure E.refMeasure (E.baseDensity x) (E.embedding x) α

/-- Definitional expansion of `condMeasure`. -/
theorem condMeasure_def (E : ConditionalExponentialFamily K 𝒳 𝒴) (α : Fin K → ℝ) (x : 𝒳) :
    E.condMeasure α x =
      ProbabilityTheory.expFamilyMeasure E.refMeasure (E.baseDensity x) (E.embedding x) α := by rfl

/-- For $\alpha \in \mathcal{A}$, `E.condMeasure α x` is a probability measure. -/
theorem isProbabilityMeasure_condMeasure (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) :
    IsProbabilityMeasure (E.condMeasure α x) :=
  ProbabilityTheory.isProbabilityMeasure_expFamilyMeasure
    (fun y ↦ (E.baseDensity_pos x y).le) (E.paramDomain_subset_naturalParamDomain x hα)

/-- Canonical conversion of a `ConditionalExponentialFamily` into a coupled
`ConditionalDensityFamily`. -/
noncomputable def toConditionalDensityFamily (E : ConditionalExponentialFamily K 𝒳 𝒴) :
    ConditionalDensityFamily K 𝒳 𝒴 where
  paramDomain := E.paramDomain
  refMeasure := E.refMeasure
  condDensity α x y :=
    ProbabilityTheory.expFamilyPDFReal E.refMeasure (E.baseDensity x) (E.embedding x) α y
  condDensity_pos _ _ x y := mul_pos (E.baseDensity_pos x y) (Real.exp_pos _)
  measurable_condDensity α _ x :=
    ProbabilityTheory.measurable_expFamilyPDFReal E.refMeasure
      (E.measurable_baseDensity x) (E.measurable_embedding x) α
  integrable_condDensity _ hα x :=
    ProbabilityTheory.integrable_expFamilyPDFReal (E.paramDomain_subset_naturalParamDomain x hα)
  integral_condDensity_eq_one _ hα x :=
    ProbabilityTheory.integral_expFamilyPDFReal_eq_one
      (E.paramDomain_subset_naturalParamDomain x hα)

/-- Parameter domain of `E.toConditionalDensityFamily`. -/
@[simp, grind =] theorem toConditionalDensityFamily_paramDomain
    (E : ConditionalExponentialFamily K 𝒳 𝒴) :
    E.toConditionalDensityFamily.paramDomain = E.paramDomain := by rfl

/-- Reference measure of `E.toConditionalDensityFamily`. -/
@[simp, grind =] theorem toConditionalDensityFamily_refMeasure
    (E : ConditionalExponentialFamily K 𝒳 𝒴) :
    E.toConditionalDensityFamily.refMeasure = E.refMeasure := by rfl

/-- Conditional measure of `E.toConditionalDensityFamily` agrees definitionally with
`E.condMeasure`. -/
@[simp, grind =] theorem toConditionalDensityFamily_condMeasure
    (E : ConditionalExponentialFamily K 𝒳 𝒴) (α : Fin K → ℝ) (x : 𝒳) :
    E.toConditionalDensityFamily.condMeasure α x = E.condMeasure α x := by rfl

/-- Conditional density of `E.toConditionalDensityFamily`. -/
@[simp, grind =] theorem toConditionalDensityFamily_condDensity
    (E : ConditionalExponentialFamily K 𝒳 𝒴) (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) :
    E.toConditionalDensityFamily.condDensity α x y =
      E.baseDensity x y * Real.exp ((α ⬝ᵥ E.embedding x y) - E.logPartition α x) := by rfl

/-- Conditional log-density of `E.toConditionalDensityFamily`. -/
@[simp, grind =] theorem toConditionalDensityFamily_logDensity
    (E : ConditionalExponentialFamily K 𝒳 𝒴) (α : Fin K → ℝ) (x : 𝒳) (y : 𝒴) :
    E.toConditionalDensityFamily.logDensity α x y =
      Real.log (E.baseDensity x y) + (α ⬝ᵥ E.embedding x y) - E.logPartition α x := by
  rw [ConditionalDensityFamily.logDensity_def, toConditionalDensityFamily_condDensity,
    Real.log_mul (E.baseDensity_pos x y).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

end ConditionalExponentialFamily

end Papers.arxiv_2606_28926

end
