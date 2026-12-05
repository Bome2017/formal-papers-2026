module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Minimax Hypothesis Testing Framework and Prediction Model (`arXiv:2608.10155`)

This module formalizes the general minimax hypothesis testing framework, the $d$-dimensional
Gaussian sequence model with $m$ auxiliary black-box predictions, and the oracle and adaptive
critical separation concepts from Sections 1–2 of `arXiv:2608.10155`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.IsBinaryTest`, `IsValidTest`, `worstCaseTypeIIError`,
  `IsPowerfulTest`, `minimaxTestingRisk`: measurable $\{0, 1\}$-valued tests, type-I/type-II
  error control, and minimax testing risk $R_*$.
* `Papers.arxiv_2608_10155.statQuantile`, `quantileThreshold`, `thresholdTest`,
  `quantileTest`, `bonferroniTest`: upper quantiles $q_{1-\alpha}(P, T)$, supremum-quantile
  threshold tests, and Bonferroni union tests.
* `Papers.arxiv_2608_10155.gaussianSeqMeasure`, `nullSeqMeasure`, `oracleAltMeasures`,
  `adaptiveAltMeasures`: Gaussian sequence model $X \sim \mathcal{N}(\theta, I_d / n)$ and
  localized oracle and adaptive alternative families.
* `Papers.arxiv_2608_10155.predDirMatrix`, `predSpan`, `predProj`, `predOrthProj`,
  `predCosineMatrix`, `predIntrinsicDim`, `intrinsicProjNormSq`: prediction span, standard and
  intrinsic projections, cosine similarity matrix $\Sigma = \hat{U}^T \hat{U}$, and intrinsic
  dimension $\mathrm{Int}\,\Sigma^2$.
* `Papers.arxiv_2608_10155.IsOracleSeparation`, `IsOptimalOracleSeparation`,
  `IsSeparationCurve`, `IsOptimalSeparationCurve`: oracle and adaptive separation definitions.

## Source correspondence

* `guess.tex` (`arXiv:2608.10155`):
  - `\label{sec:minimax}`, `\label{eq:minimax_risk_definition}`
  - `\label{def:oracle_critical_separation}`, `\label{def:critical_separtion_curve}`
  - `\label{eq:intrinsinc_projection_span_of_predictions}`, `\label{eq:intrinsic_dimension}`

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream statement notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Set Submodule
open scoped ENNReal NNReal Real Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. General Hypothesis Testing and Minimax Risk -/

section PointwiseTests

variable {𝒳 : Type*}

/-- Indicator threshold test $\psi(x) = I(T(x) > t)$ rejecting when $T(x) > t$. -/
def thresholdTest (T : 𝒳 → ℝ) (t : ℝ) (x : 𝒳) : ℝ :=
  by classical exact if t < T x then 1 else 0

lemma thresholdTest_def (T : 𝒳 → ℝ) (t : ℝ) :
    thresholdTest T t = fun x ↦ by classical exact if t < T x then 1 else 0 := by rfl

@[simp, grind =]
lemma thresholdTest_apply (T : 𝒳 → ℝ) (t : ℝ) (x : 𝒳) :
    thresholdTest T t x = (by classical exact if t < T x then 1 else 0) := by rfl

/-- Pointwise union (maximum) $\psi_1 \lor \psi_2$ of two binary tests, used in Bonferroni
aggregation. -/
def bonferroniTest (ψ₁ ψ₂ : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  max (ψ₁ x) (ψ₂ x)

lemma bonferroniTest_def (ψ₁ ψ₂ : 𝒳 → ℝ) :
    bonferroniTest ψ₁ ψ₂ = fun x ↦ max (ψ₁ x) (ψ₂ x) := by rfl

@[simp, grind =]
lemma bonferroniTest_apply (ψ₁ ψ₂ : 𝒳 → ℝ) (x : 𝒳) :
    bonferroniTest ψ₁ ψ₂ x = max (ψ₁ x) (ψ₂ x) := by rfl

end PointwiseTests

section GeneralTesting

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A measurable $\{0, 1\}$-valued decision rule $\psi : \mathcal{X} \to \mathbb{R}$, where
$\psi(x) = 1$ rejects $H_0$ and $\psi(x) = 0$ fails to reject $H_0$. -/
def IsBinaryTest (ψ : 𝒳 → ℝ) : Prop :=
  Measurable ψ ∧ ∀ x, ψ x = 0 ∨ ψ x = 1

lemma isBinaryTest_def (ψ : 𝒳 → ℝ) :
    IsBinaryTest ψ = (Measurable ψ ∧ ∀ x, ψ x = 0 ∨ ψ x = 1) := by rfl

@[simp, grind =]
lemma isBinaryTest_iff {ψ : 𝒳 → ℝ} :
    IsBinaryTest ψ ↔ Measurable ψ ∧ ∀ x, ψ x = 0 ∨ ψ x = 1 := by rfl

/-- A binary test $\psi$ is valid at level $\alpha$ over a null family $\mathcal{P}_0$ if
$P(\psi(X) = 1) \le \alpha$ for every $P \in \mathcal{P}_0$. -/
def IsValidTest (α : ℝ) (P₀ : Set (Measure 𝒳)) (ψ : 𝒳 → ℝ) : Prop :=
  IsBinaryTest ψ ∧ ∀ P ∈ P₀, P.real {x | ψ x = 1} ≤ α

lemma isValidTest_def (α : ℝ) (P₀ : Set (Measure 𝒳)) (ψ : 𝒳 → ℝ) :
    IsValidTest α P₀ ψ = (IsBinaryTest ψ ∧ ∀ P ∈ P₀, P.real {x | ψ x = 1} ≤ α) := by rfl

@[simp, grind =]
lemma isValidTest_iff {α : ℝ} {P₀ : Set (Measure 𝒳)} {ψ : 𝒳 → ℝ} :
    IsValidTest α P₀ ψ ↔ IsBinaryTest ψ ∧ ∀ P ∈ P₀, P.real {x | ψ x = 1} ≤ α := by rfl

/-- The set $\Psi_\alpha(\mathcal{P}_0)$ of all level-$\alpha$ binary tests for $\mathcal{P}_0$. -/
def validTests (α : ℝ) (P₀ : Set (Measure 𝒳)) : Set (𝒳 → ℝ) :=
  {ψ | IsValidTest α P₀ ψ}

lemma validTests_def (α : ℝ) (P₀ : Set (Measure 𝒳)) :
    validTests α P₀ = {ψ | IsValidTest α P₀ ψ} := by rfl

@[simp, grind =]
lemma mem_validTests_iff {α : ℝ} {P₀ : Set (Measure 𝒳)} {ψ : 𝒳 → ℝ} :
    ψ ∈ validTests α P₀ ↔ IsValidTest α P₀ ψ := by rfl

/-- Worst-case type-II error $R(\mathcal{P}_1, \psi) = \sup_{P \in \mathcal{P}_1} P(\psi(X) = 0)$
of a test $\psi$ over an alternative family $\mathcal{P}_1$ (`0` when empty). -/
def worstCaseTypeIIError (P₁ : Set (Measure 𝒳)) (ψ : 𝒳 → ℝ) : ℝ :=
  sSup ((fun P : Measure 𝒳 ↦ P.real {x | ψ x = 0}) '' P₁)

lemma worstCaseTypeIIError_def (P₁ : Set (Measure 𝒳)) (ψ : 𝒳 → ℝ) :
    worstCaseTypeIIError P₁ ψ = sSup ((fun P : Measure 𝒳 ↦ P.real {x | ψ x = 0}) '' P₁) := by rfl

@[simp]
lemma worstCaseTypeIIError_empty (ψ : 𝒳 → ℝ) :
    worstCaseTypeIIError (∅ : Set (Measure 𝒳)) ψ = 0 := by
  simp [worstCaseTypeIIError]

/-- A test $\psi$ is valid at level $\alpha$ for $\mathcal{P}_0$ and powerful at type-II level
$\beta$ against $\mathcal{P}_1$ if $\psi \in \Psi_\alpha(\mathcal{P}_0)$ and
$R(\mathcal{P}_1, \psi) \le \beta$. -/
def IsPowerfulTest (α β : ℝ) (P₀ P₁ : Set (Measure 𝒳)) (ψ : 𝒳 → ℝ) : Prop :=
  IsValidTest α P₀ ψ ∧ worstCaseTypeIIError P₁ ψ ≤ β

lemma isPowerfulTest_def (α β : ℝ) (P₀ P₁ : Set (Measure 𝒳)) (ψ : 𝒳 → ℝ) :
    IsPowerfulTest α β P₀ P₁ ψ = (IsValidTest α P₀ ψ ∧ worstCaseTypeIIError P₁ ψ ≤ β) := by rfl

@[simp, grind =]
lemma isPowerfulTest_iff {α β : ℝ} {P₀ P₁ : Set (Measure 𝒳)} {ψ : 𝒳 → ℝ} :
    IsPowerfulTest α β P₀ P₁ ψ ↔ IsValidTest α P₀ ψ ∧ worstCaseTypeIIError P₁ ψ ≤ β := by rfl

/-- Minimax testing risk
$R_*(\mathcal{P}_1) = \inf_{\psi \in \Psi_\alpha(\mathcal{P}_0)} R(\mathcal{P}_1, \psi)$. -/
def minimaxTestingRisk (α : ℝ) (P₀ P₁ : Set (Measure 𝒳)) : ℝ :=
  sInf (worstCaseTypeIIError P₁ '' validTests α P₀)

lemma minimaxTestingRisk_def (α : ℝ) (P₀ P₁ : Set (Measure 𝒳)) :
    minimaxTestingRisk α P₀ P₁ = sInf (worstCaseTypeIIError P₁ '' validTests α P₀) := by rfl

/-- Upper tail $(1 - \alpha)$-quantile $q_{1-\alpha}(P, T) = \inf\{u \in \mathbb{R} :
P(T(X) > u) \le \alpha\}$ of a real-valued test statistic $T$ under $P$. -/
def statQuantile (P : Measure 𝒳) (T : 𝒳 → ℝ) (α : ℝ) : ℝ :=
  sInf {u : ℝ | P.real {x | u < T x} ≤ α}

lemma statQuantile_def (P : Measure 𝒳) (T : 𝒳 → ℝ) (α : ℝ) :
    statQuantile P T α = sInf {u : ℝ | P.real {x | u < T x} ≤ α} := by rfl

/-- Worst-case null threshold $t = \sup_{P \in \mathcal{P}_0} q_{1-\alpha}(P, T)$. -/
def quantileThreshold (P₀ : Set (Measure 𝒳)) (T : 𝒳 → ℝ) (α : ℝ) : ℝ :=
  sSup ((fun P : Measure 𝒳 ↦ statQuantile P T α) '' P₀)

lemma quantileThreshold_def (P₀ : Set (Measure 𝒳)) (T : 𝒳 → ℝ) (α : ℝ) :
    quantileThreshold P₀ T α = sSup ((fun P : Measure 𝒳 ↦ statQuantile P T α) '' P₀) := by rfl

@[simp]
lemma quantileThreshold_singleton (P : Measure 𝒳) (T : 𝒳 → ℝ) (α : ℝ) :
    quantileThreshold {P} T α = statQuantile P T α := by
  simp [quantileThreshold]

/-- Supremum-quantile test $\psi(x) = I(T(x) > \sup_{P \in \mathcal{P}_0} q_{1-\alpha}(P, T))$. -/
def quantileTest (P₀ : Set (Measure 𝒳)) (T : 𝒳 → ℝ) (α : ℝ) : 𝒳 → ℝ :=
  thresholdTest T (quantileThreshold P₀ T α)

lemma quantileTest_def (P₀ : Set (Measure 𝒳)) (T : 𝒳 → ℝ) (α : ℝ) :
    quantileTest P₀ T α = thresholdTest T (quantileThreshold P₀ T α) := by rfl

@[simp, grind =]
lemma quantileTest_apply (P₀ : Set (Measure 𝒳)) (T : 𝒳 → ℝ) (α : ℝ) (x : 𝒳) :
    quantileTest P₀ T α x = thresholdTest T (quantileThreshold P₀ T α) x := by rfl

end GeneralTesting

/-! ### 2. Gaussian Sequence Model and Prediction Geometry -/

/-- Sample-mean Gaussian measure $P_\theta = \mathcal{N}(\theta, I_d / n)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianSeqMeasure (d n : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian θ ((n : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))

lemma gaussianSeqMeasure_def (d n : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianSeqMeasure d n θ =
      multivariateGaussian θ ((n : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Null distribution $P_0 = \mathcal{N}(0, I_d / n)$ in the Gaussian sequence model. -/
def nullSeqMeasure (d n : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussianSeqMeasure d n 0

lemma nullSeqMeasure_def (d n : ℕ) :
    nullSeqMeasure d n = gaussianSeqMeasure d n 0 := by rfl

/-- Standing assumption that every black-box prediction $\hat{\theta}_i$ is nonzero. -/
def IsNonzeroPredictions {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i, θHat i ≠ 0

lemma isNonzeroPredictions_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsNonzeroPredictions θHat = ∀ i, θHat i ≠ 0 := by rfl

@[simp, grind =]
lemma isNonzeroPredictions_iff {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)} :
    IsNonzeroPredictions θHat ↔ ∀ i, θHat i ≠ 0 := by rfl

/-- Pairwise orthogonality of the predictions $\hat{\theta}_1, \dots, \hat{\theta}_m$. -/
def AreOrthogonalPredictions {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  Pairwise fun i j ↦ ⟪θHat i, θHat j⟫ = 0

lemma areOrthogonalPredictions_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    AreOrthogonalPredictions θHat = Pairwise fun i j ↦ ⟪θHat i, θHat j⟫ = 0 := by rfl

@[simp, grind =]
lemma areOrthogonalPredictions_iff {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)} :
    AreOrthogonalPredictions θHat ↔ Pairwise fun i j ↦ ⟪θHat i, θHat j⟫ = 0 := by rfl

/-- Euclidean length $h_i = \|\hat{\theta}_i\|_2$ of the $i$-th prediction. -/
def predNorm {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) : ℝ :=
  ‖θHat i‖

lemma predNorm_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    predNorm θHat = fun i ↦ ‖θHat i‖ := by rfl

@[simp, grind =]
lemma predNorm_apply {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    predNorm θHat i = ‖θHat i‖ := by rfl

/-- Unit direction $\hat{u}_i = \hat{\theta}_i / \|\hat{\theta}_i\|_2$ of the $i$-th prediction. -/
def predDir {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  (‖θHat i‖)⁻¹ • θHat i

lemma predDir_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    predDir θHat = fun i ↦ (‖θHat i‖)⁻¹ • θHat i := by rfl

@[simp, grind =]
lemma predDir_apply {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    predDir θHat i = (‖θHat i‖)⁻¹ • θHat i := by rfl

/-- Prediction direction matrix $\hat{U} \in \mathbb{R}^{d \times m}$ whose $i$-th column is
$\hat{u}_i$. -/
def predDirMatrix {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun j i ↦ (predDir θHat i).ofLp j

lemma predDirMatrix_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    predDirMatrix θHat = Matrix.of fun j i ↦ (predDir θHat i).ofLp j := by rfl

@[simp, grind =]
lemma predDirMatrix_apply {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (j : Fin d) (i : Fin m) :
    predDirMatrix θHat j i = (predDir θHat i).ofLp j := by rfl

/-- Subspace $\mathrm{span}\{\hat{u}_1, \dots, \hat{u}_m\} \subseteq \mathbb{R}^d$ spanned by the
predicted directions. -/
def predSpan {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range (predDir θHat))

lemma predSpan_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    predSpan θHat = Submodule.span ℝ (Set.range (predDir θHat)) := by rfl

/-- Orthogonal projection $\Pi_{\hat{U}}$ onto the span of the predictions. -/
def predProj {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (predSpan θHat).starProjection

lemma predProj_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    predProj θHat = (predSpan θHat).starProjection := by rfl

@[simp, grind =]
lemma predProj_apply {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    predProj θHat x = (predSpan θHat).starProjection x := by rfl

/-- Orthogonal projection $\Pi_{\hat{U}^\perp}$ onto the orthogonal complement of the predictions'
span. -/
def predOrthProj {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (predSpan θHat)ᗮ.starProjection

lemma predOrthProj_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    predOrthProj θHat = (predSpan θHat)ᗮ.starProjection := by rfl

@[simp, grind =]
lemma predOrthProj_apply {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    predOrthProj θHat x = (predSpan θHat)ᗮ.starProjection x := by rfl

/-- Cosine similarity $\mathrm{CS}(a, b) = \langle a, b \rangle / (\|a\|_2 \|b\|_2)$ for nonzero
vectors, and `0` if $a = 0$ or $b = 0$. -/
def cosineSimilarity {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if a = 0 ∨ b = 0 then 0 else ⟪a, b⟫ / (‖a‖ * ‖b‖)

lemma cosineSimilarity_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    cosineSimilarity a b = if a = 0 ∨ b = 0 then 0 else ⟪a, b⟫ / (‖a‖ * ‖b‖) := by rfl

@[simp]
lemma cosineSimilarity_eq_div {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    cosineSimilarity a b = ⟪a, b⟫ / (‖a‖ * ‖b‖) := by
  unfold cosineSimilarity
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · rfl

/-- Predictions' cosine similarity Gram matrix
$\Sigma = \hat{U}^T \hat{U} \in \mathbb{R}^{m \times m}$. -/
def predCosineMatrix {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin m) ℝ :=
  (predDirMatrix θHat)ᵀ * predDirMatrix θHat

lemma predCosineMatrix_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    predCosineMatrix θHat = (predDirMatrix θHat)ᵀ * predDirMatrix θHat := by rfl

/-- Intrinsic dimension $\mathrm{Int}\,\Sigma^2 = \mathrm{Tr}(\Sigma^2) /
\|\Sigma^2\|_{\mathrm{op}}$ of the squared cosine similarity matrix $\Sigma^2$. -/
def predIntrinsicDim {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (predCosineMatrix θHat * predCosineMatrix θHat).intrinsicDim

lemma predIntrinsicDim_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    predIntrinsicDim θHat = (predCosineMatrix θHat * predCosineMatrix θHat).intrinsicDim := by rfl

/-- Squared Euclidean norm $\|\Pi^{\mathrm{Int}}_{\hat{U}} x\|_2^2 =
\|\hat{U}^T x\|_2^2 / \|\hat{U}\|_{\mathrm{op}}^2$ of the intrinsic projection onto the
predictions' span. -/
def intrinsicProjNormSq {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖(predDirMatrix θHat)ᵀ.toEuclideanLin x‖ ^ 2 / ‖predDirMatrix θHat‖ ^ 2

lemma intrinsicProjNormSq_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    intrinsicProjNormSq θHat x =
      ‖(predDirMatrix θHat)ᵀ.toEuclideanLin x‖ ^ 2 / ‖predDirMatrix θHat‖ ^ 2 := by rfl

/-- Intersection $B_r = \bigcap_{i=1}^m B_2^d(\hat{\theta}_i, r_i)$ of the closed Euclidean
prediction neighborhoods. -/
def predBall {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ i, Metric.closedBall (θHat i) (r i)

lemma predBall_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) :
    predBall θHat r = ⋂ i, Metric.closedBall (θHat i) (r i) := by rfl

@[simp, grind =]
lemma mem_predBall_iff {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    {r : Fin m → ℝ≥0} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ predBall θHat r ↔ ∀ i, ‖θ - θHat i‖ ≤ r i := by
  simp [predBall, Metric.mem_closedBall, dist_eq_norm]

/-- Sphere $S_\epsilon = \{\theta \in \mathbb{R}^d : \|\theta\|_2 = \epsilon\}$ of radius
$\epsilon$ centered at the origin. -/
def sepSphere (d : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.sphere 0 ε

lemma sepSphere_def (d : ℕ) (ε : ℝ) : sepSphere d ε = Metric.sphere 0 ε := by rfl

@[simp, grind =]
lemma mem_sepSphere_iff {d : ℕ} {ε : ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ sepSphere d ε ↔ ‖θ‖ = ε := by
  simp [sepSphere]

/-- Open Euclidean ball $B_\epsilon^\circ = \{\theta \in \mathbb{R}^d : \|\theta\|_2 < \epsilon\}$
centered at the origin. -/
def openSepBall (d : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball 0 ε

lemma openSepBall_def (d : ℕ) (ε : ℝ) : openSepBall d ε = Metric.ball 0 ε := by rfl

@[simp, grind =]
lemma mem_openSepBall_iff {d : ℕ} {ε : ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ openSepBall d ε ↔ ‖θ‖ < ε := by
  simp [openSepBall]

/-- Localized alternative parameter set
$H_1(\epsilon, r) = \{\theta \in \mathbb{R}^d : \|\theta\|_2 \ge \epsilon \text{ and }
\theta \in B_r\}$. -/
def altParamSet {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ε ≤ ‖θ‖ ∧ θ ∈ predBall θHat r}

lemma altParamSet_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    altParamSet θHat ε r = {θ | ε ≤ ‖θ‖ ∧ θ ∈ predBall θHat r} := by rfl

@[simp, grind =]
lemma mem_altParamSet_iff {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} {r : Fin m → ℝ≥0} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ altParamSet θHat ε r ↔ ε ≤ ‖θ‖ ∧ θ ∈ predBall θHat r := by rfl

/-- Localized oracle alternative distribution set
$\mathcal{P}(\epsilon, r) = \{P_\theta : \theta \in H_1(\epsilon, r)\}$. -/
def oracleAltMeasures {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  gaussianSeqMeasure d n '' altParamSet θHat ε r

lemma oracleAltMeasures_def {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) :
    oracleAltMeasures n θHat ε r = gaussianSeqMeasure d n '' altParamSet θHat ε r := by rfl

/-- Adaptive union alternative parameter set
$H_1(\epsilon) = \bigcup_{r \in \mathbb{R}_+^m} H_1(\epsilon(r), r)$. -/
def adaptiveParamSet {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (εCurve : (Fin m → ℝ≥0) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ r : Fin m → ℝ≥0, altParamSet θHat (εCurve r) r

lemma adaptiveParamSet_def {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (εCurve : (Fin m → ℝ≥0) → ℝ) :
    adaptiveParamSet θHat εCurve = ⋃ r : Fin m → ℝ≥0, altParamSet θHat (εCurve r) r := by rfl

@[simp, grind =]
lemma mem_adaptiveParamSet_iff {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    {εCurve : (Fin m → ℝ≥0) → ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ adaptiveParamSet θHat εCurve ↔ ∃ r : Fin m → ℝ≥0, θ ∈ altParamSet θHat (εCurve r) r := by
  simp [adaptiveParamSet]

/-- Adaptive union alternative distribution set
$\mathcal{P}(\epsilon) = \bigcup_{r \in \mathbb{R}_+^m} \mathcal{P}(\epsilon(r), r)$. -/
def adaptiveAltMeasures {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (εCurve : (Fin m → ℝ≥0) → ℝ) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  gaussianSeqMeasure d n '' adaptiveParamSet θHat εCurve

lemma adaptiveAltMeasures_def {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (εCurve : (Fin m → ℝ≥0) → ℝ) :
    adaptiveAltMeasures n θHat εCurve =
      gaussianSeqMeasure d n '' adaptiveParamSet θHat εCurve := by rfl

lemma adaptiveAltMeasures_eq_iUnion {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (εCurve : (Fin m → ℝ≥0) → ℝ) :
    adaptiveAltMeasures n θHat εCurve =
      ⋃ r : Fin m → ℝ≥0, oracleAltMeasures n θHat (εCurve r) r := by
  simp [adaptiveAltMeasures, adaptiveParamSet, oracleAltMeasures, Set.image_iUnion]

/-! ### 3. Oracle Separation and Separation Curve Definitions (Section 2) -/

/-- Definition of an oracle separation (`\label{def:oracle_critical_separation}`, part 1):
at fixed accuracy vector $r \in \mathbb{R}_+^m$, $\epsilon_*(r)$ is an oracle separation if
$R_*(\mathcal{P}(\epsilon_*(r), r)) \le \beta$. -/
def IsOracleSeparation {d m : ℕ} (n : ℕ) (α β : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) (εStar : ℝ) : Prop :=
  minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat εStar r) ≤ β

lemma isOracleSeparation_def {d m : ℕ} (n : ℕ) (α β : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) (εStar : ℝ) :
    IsOracleSeparation n α β θHat r εStar =
      (minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat εStar r) ≤ β) := by rfl

@[simp, grind =]
lemma isOracleSeparation_iff {d m : ℕ} {n : ℕ} {α β : ℝ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {r : Fin m → ℝ≥0} {εStar : ℝ} :
    IsOracleSeparation n α β θHat r εStar ↔
      minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat εStar r) ≤ β := by rfl

/-- Definition of an optimal oracle separation (`\label{def:oracle_critical_separation}`, part 2):
$\epsilon_*(r)$ is an oracle separation and every strictly smaller $\epsilon < \epsilon_*(r)$
satisfies $R_*(\mathcal{P}(\epsilon, r)) > \beta$. -/
def IsOptimalOracleSeparation {d m : ℕ} (n : ℕ) (α β : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) (εStar : ℝ) : Prop :=
  IsOracleSeparation n α β θHat r εStar ∧
    ∀ ε : ℝ, 0 ≤ ε → ε < εStar →
      β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r)

lemma isOptimalOracleSeparation_def {d m : ℕ} (n : ℕ) (α β : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) (εStar : ℝ) :
    IsOptimalOracleSeparation n α β θHat r εStar =
      (IsOracleSeparation n α β θHat r εStar ∧
        ∀ ε : ℝ, 0 ≤ ε → ε < εStar →
          β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r)) := by rfl

/-- Definition of a separation curve (`\label{def:critical_separtion_curve}`, part 1):
$r \mapsto \epsilon_*(r)$ is a separation curve if $R_*(\mathcal{P}(\epsilon_*)) \le \beta$. -/
def IsSeparationCurve {d m : ℕ} (n : ℕ) (α β : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (εStar : (Fin m → ℝ≥0) → ℝ) : Prop :=
  minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εStar) ≤ β

lemma isSeparationCurve_def {d m : ℕ} (n : ℕ) (α β : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (εStar : (Fin m → ℝ≥0) → ℝ) :
    IsSeparationCurve n α β θHat εStar =
      (minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εStar) ≤ β) := by rfl

@[simp, grind =]
lemma isSeparationCurve_iff {d m : ℕ} {n : ℕ} {α β : ℝ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {εStar : (Fin m → ℝ≥0) → ℝ} :
    IsSeparationCurve n α β θHat εStar ↔
      minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εStar) ≤ β := by rfl

/-- Definition of an optimal separation curve (`\label{def:critical_separtion_curve}`, part 2)
among a class $\mathcal{E}$ of candidate curves with constant $C > 0$: $\epsilon_*$ is a
separation curve and any $\epsilon \in \mathcal{E}$ with $\epsilon(r) < C \cdot \epsilon_*(r)$ at
some $r \in \mathbb{R}_+^m$ satisfies $R_*(\mathcal{P}(\epsilon)) > \beta$. -/
def IsOptimalSeparationCurve {d m : ℕ} (n : ℕ) (α β C : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ℰ : Set ((Fin m → ℝ≥0) → ℝ)) (εStar : (Fin m → ℝ≥0) → ℝ) : Prop :=
  0 < C ∧ IsSeparationCurve n α β θHat εStar ∧
    ∀ ε ∈ ℰ, (∃ r : Fin m → ℝ≥0, ε r < C * εStar r) →
      β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat ε)

lemma isOptimalSeparationCurve_def {d m : ℕ} (n : ℕ) (α β C : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ℰ : Set ((Fin m → ℝ≥0) → ℝ)) (εStar : (Fin m → ℝ≥0) → ℝ) :
    IsOptimalSeparationCurve n α β C θHat ℰ εStar =
      (0 < C ∧ IsSeparationCurve n α β θHat εStar ∧
        ∀ ε ∈ ℰ, (∃ r : Fin m → ℝ≥0, ε r < C * εStar r) →
          β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat ε)) := by rfl

end Papers.arxiv_2608_10155
