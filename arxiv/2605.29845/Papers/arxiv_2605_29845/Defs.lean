module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Problem Formulation, Assumptions, Dynamic Quantizer, and Algorithm 1

Core definitions for Zhiguo Zhang, Cheng Kui, Qian Ma, and Dongrui Wu,
*Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic Optimization*
(`arXiv:2605.29845`, Section 2 and Section 3).

## Main declarations

- `localObjective`, `globalObjective`, `onlineLocalObjective`, `onlineGlobalObjective`,
  `onlineLocalGrad`: distributed stochastic and online empirical objectives `(1)`–`(2)`.
- `HasOptimalAndBoundedLevelSets`, `HasBoundedVarianceLipschitzGrad`, `HasBoundedGradL1`,
  `HasSpanningTreeWeights`, `HasPositiveLeftEigenvector`: standing Assumptions 1–4.
- `matrixVecNorm`: column-wise $\ell_2$-aggregated matrix norm (Definition 1).
- `IsAdjacentDataset`, `IsZeroDeltaLDP`, `IsFiniteZeroDeltaLDP`: dataset adjacency and
  $(0, \delta)$-local differential privacy (Definitions 2–3).
- `quantizerFloorIdx`, `quantizerResidual`, `quantizerLowerProb`, `quantizerUpperProb`,
  `quantizerMeasure`, `quantizerVecMeasure`, `quantizerLayerMeasure`: dynamic stochastic
  quantizer `(3)`.
- `algoStepSize`, `quantStepsize`, `IsValidAlgoParams`, `eigenvectorTracker`, `agentAvgTheta`,
  `agentAvgPsi`, `IsAlgoTrajectory`, `IsAlgoStochasticProcess`: Algorithm 1 parameters, state
  recursions `(4)`, weighted averages `(6)`, and filtered stochastic execution.

## Source correspondence

- `...tex`: Eqs. `(1)`–`(6)`, Assumptions 1–4 (`assumption 1`–`4`),
  Definitions 1–4 (`definition 1`–`4`), Dynamic Stochastic Quantizer (`quantizer`), and
  Algorithm 1 (`algorithm1`, `states_update`).
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory

noncomputable section

section Objectives

variable {m d : ℕ} {Data : Type*}

/-- Euclidean $\ell_1$ norm on $\mathbb{R}^d$. -/
def vecL1Norm (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ ℓ : Fin d, |x.ofLp ℓ|

lemma vecL1Norm_def (x : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm x = ∑ ℓ : Fin d, |x.ofLp ℓ| := by rfl

@[simp]
lemma vecL1Norm_apply (x : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm x = ∑ ℓ : Fin d, |x.ofLp ℓ| := by rfl

lemma vecL1Norm_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ vecL1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma norm_le_vecL1Norm (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ vecL1Norm x := by
  rw [EuclideanSpace.norm_eq, vecL1Norm_apply]
  have h1 : ∑ ℓ : Fin d, ‖x.ofLp ℓ‖ ^ 2 ≤ (∑ ℓ : Fin d, |x.ofLp ℓ|) ^ 2 := by
    calc ∑ ℓ : Fin d, ‖x.ofLp ℓ‖ ^ 2
        = ∑ ℓ : Fin d, |x.ofLp ℓ| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ (∑ ℓ : Fin d, |x.ofLp ℓ|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, h1⟩

lemma vecL1Norm_le_sqrt_mul_norm (x : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm x ≤ Real.sqrt (d : ℝ) * ‖x‖ := by
  rw [vecL1Norm_apply, EuclideanSpace.norm_eq]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun ℓ ↦ |x.ofLp ℓ|)
  simpa [Real.norm_eq_abs] using hcs

/-- Local objective function $f_i(\theta)$ of agent $i \in \mathrm{Fin}\, m$. -/
def localObjective (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f i θ

lemma localObjective_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m)
    (θ : EuclideanSpace ℝ (Fin d)) :
    localObjective f i θ = f i θ := by rfl

@[simp]
lemma localObjective_apply (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m)
    (θ : EuclideanSpace ℝ (Fin d)) :
    localObjective f i θ = f i θ := by rfl

/-- Global distributed objective $F(\theta) = \frac{1}{m}\sum_{i=1}^m f_i(\theta)$ in `(1)`. -/
def globalObjective (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, f i θ

lemma globalObjective_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    globalObjective f θ = (1 / (m : ℝ)) * ∑ i : Fin m, f i θ := by rfl

@[simp]
lemma globalObjective_apply (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    globalObjective f θ = (1 / (m : ℝ)) * ∑ i : Fin m, f i θ := by rfl

/-- Empirical local objective $f_t^i(\theta) = \frac{1}{t+1}\sum_{k=0}^t l_i(\theta, x_k^i)$
in `(2)`. -/
def onlineLocalObjective (l : Fin m → EuclideanSpace ℝ (Fin d) → Data → ℝ)
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1), l i θ (x i k)

lemma onlineLocalObjective_def (l : Fin m → EuclideanSpace ℝ (Fin d) → Data → ℝ)
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    onlineLocalObjective l x i t θ =
      (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1), l i θ (x i k) := by rfl

@[simp]
lemma onlineLocalObjective_apply (l : Fin m → EuclideanSpace ℝ (Fin d) → Data → ℝ)
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    onlineLocalObjective l x i t θ =
      (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1), l i θ (x i k) := by rfl

/-- Empirical global objective $F_t(\theta) = \frac{1}{m}\sum_{i=1}^m f_t^i(\theta)$ in `(2)`. -/
def onlineGlobalObjective (l : Fin m → EuclideanSpace ℝ (Fin d) → Data → ℝ)
    (x : Fin m → ℕ → Data) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, onlineLocalObjective l x i t θ

lemma onlineGlobalObjective_def (l : Fin m → EuclideanSpace ℝ (Fin d) → Data → ℝ)
    (x : Fin m → ℕ → Data) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    onlineGlobalObjective l x t θ =
      (1 / (m : ℝ)) * ∑ i : Fin m, onlineLocalObjective l x i t θ := by rfl

@[simp]
lemma onlineGlobalObjective_apply (l : Fin m → EuclideanSpace ℝ (Fin d) → Data → ℝ)
    (x : Fin m → ℕ → Data) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    onlineGlobalObjective l x t θ =
      (1 / (m : ℝ)) * ∑ i : Fin m, onlineLocalObjective l x i t θ := by rfl

/-- Empirical local stochastic gradient $\nabla f_t^i(\theta)$ at step $t$. -/
def onlineLocalGrad (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 / ((t : ℝ) + 1)) : ℝ) • ∑ k ∈ Finset.range (t + 1), gradL i θ (x i k)

lemma onlineLocalGrad_def
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    onlineLocalGrad gradL x i t θ =
      ((1 / ((t : ℝ) + 1)) : ℝ) • ∑ k ∈ Finset.range (t + 1), gradL i θ (x i k) := by rfl

@[simp]
lemma onlineLocalGrad_apply
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    onlineLocalGrad gradL x i t θ =
      ((1 / ((t : ℝ) + 1)) : ℝ) • ∑ k ∈ Finset.range (t + 1), gradL i θ (x i k) := by rfl

end Objectives

section Assumptions

variable {m d : ℕ} {Data : Type*}

/-- **Assumption 1**: Problem `(1)` admits a global minimizer $\theta^*$, and $F$ is convex with
bounded sublevel sets. -/
def HasOptimalAndBoundedLevelSets (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMinOn F Set.univ θStar ∧
    ConvexOn ℝ Set.univ F ∧
    ∀ c : ℝ, Bornology.IsBounded {θ : EuclideanSpace ℝ (Fin d) | F θ ≤ c}

lemma hasOptimalAndBoundedLevelSets_def {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} :
    HasOptimalAndBoundedLevelSets F θStar =
      (IsMinOn F Set.univ θStar ∧ ConvexOn ℝ Set.univ F ∧
        ∀ c : ℝ, Bornology.IsBounded {θ : EuclideanSpace ℝ (Fin d) | F θ ≤ c}) := by rfl

@[simp]
lemma hasOptimalAndBoundedLevelSets_iff {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} :
    HasOptimalAndBoundedLevelSets F θStar ↔
      IsMinOn F Set.univ θStar ∧ ConvexOn ℝ Set.univ F ∧
        ∀ c : ℝ, Bornology.IsBounded {θ : EuclideanSpace ℝ (Fin d) | F θ ≤ c} := Iff.rfl

section Assumption2

variable {Ω : Type*} [MeasurableSpace Data] {mΩ : MeasurableSpace Ω}

/-- **Assumption 2**: Sample data $\{x_k^i\}$ are i.i.d. across $k$ for each agent $i$, sample
gradients have unbiased expectation $\nabla f_i(\theta)$, second-moment variance bounded by
$\kappa^2$, and $L$-Lipschitz continuity in $\theta$, and $F$ has gradient
$\nabla F(\theta) = \frac{1}{m}\sum_{i=1}^m \nabla f_i(\theta)$ with $L$-Lipschitz local
gradients $\nabla f_i$. -/
def HasBoundedVarianceLipschitzGrad (μ : Measure Ω)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℕ → Ω → Data) (κ L : ℝ) : Prop :=
  0 ≤ κ ∧ 0 < L ∧
    (∀ θ, HasGradientAt F (gradF θ) θ) ∧
    (∀ θ, gradF θ = ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, gradf i θ) ∧
    (∀ i θ₁ θ₂, ‖gradf i θ₁ - gradf i θ₂‖ ≤ L * ‖θ₁ - θ₂‖) ∧
    (∀ i data θ₁ θ₂, ‖gradL i θ₁ data - gradL i θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖) ∧
    (∀ i k, Measurable (X i k)) ∧
    (∀ i, iIndepFun (X i) μ) ∧
    (∀ i k, IdentDistrib (X i k) (X i 0) μ μ) ∧
    (∀ i, Measurable (Function.uncurry (gradL i))) ∧
    (∀ i k θ, Integrable (fun ω ↦ gradL i θ (X i k ω)) μ) ∧
    (∀ i k θ, Integrable (fun ω ↦ ‖gradL i θ (X i k ω) - gradf i θ‖ ^ 2) μ) ∧
    (∀ i k θ, ∫ ω, gradL i θ (X i k ω) ∂μ = gradf i θ) ∧
    (∀ i k θ, ∫ ω, ‖gradL i θ (X i k ω) - gradf i θ‖ ^ 2 ∂μ ≤ κ ^ 2)

lemma hasBoundedVarianceLipschitzGrad_def (μ : Measure Ω)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℕ → Ω → Data) (κ L : ℝ) :
    HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L =
      (0 ≤ κ ∧ 0 < L ∧
        (∀ θ, HasGradientAt F (gradF θ) θ) ∧
        (∀ θ, gradF θ = ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, gradf i θ) ∧
        (∀ i θ₁ θ₂, ‖gradf i θ₁ - gradf i θ₂‖ ≤ L * ‖θ₁ - θ₂‖) ∧
        (∀ i data θ₁ θ₂, ‖gradL i θ₁ data - gradL i θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖) ∧
        (∀ i k, Measurable (X i k)) ∧
        (∀ i, iIndepFun (X i) μ) ∧
        (∀ i k, IdentDistrib (X i k) (X i 0) μ μ) ∧
        (∀ i, Measurable (Function.uncurry (gradL i))) ∧
        (∀ i k θ, Integrable (fun ω ↦ gradL i θ (X i k ω)) μ) ∧
        (∀ i k θ, Integrable (fun ω ↦ ‖gradL i θ (X i k ω) - gradf i θ‖ ^ 2) μ) ∧
        (∀ i k θ, ∫ ω, gradL i θ (X i k ω) ∂μ = gradf i θ) ∧
        (∀ i k θ, ∫ ω, ‖gradL i θ (X i k ω) - gradf i θ‖ ^ 2 ∂μ ≤ κ ^ 2)) := by rfl

@[simp]
lemma hasBoundedVarianceLipschitzGrad_iff {μ : Measure Ω}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L : ℝ} :
    HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L ↔
      0 ≤ κ ∧ 0 < L ∧
        (∀ θ, HasGradientAt F (gradF θ) θ) ∧
        (∀ θ, gradF θ = ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, gradf i θ) ∧
        (∀ i θ₁ θ₂, ‖gradf i θ₁ - gradf i θ₂‖ ≤ L * ‖θ₁ - θ₂‖) ∧
        (∀ i data θ₁ θ₂, ‖gradL i θ₁ data - gradL i θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖) ∧
        (∀ i k, Measurable (X i k)) ∧
        (∀ i, iIndepFun (X i) μ) ∧
        (∀ i k, IdentDistrib (X i k) (X i 0) μ μ) ∧
        (∀ i, Measurable (Function.uncurry (gradL i))) ∧
        (∀ i k θ, Integrable (fun ω ↦ gradL i θ (X i k ω)) μ) ∧
        (∀ i k θ, Integrable (fun ω ↦ ‖gradL i θ (X i k ω) - gradf i θ‖ ^ 2) μ) ∧
        (∀ i k θ, ∫ ω, gradL i θ (X i k ω) ∂μ = gradf i θ) ∧
        (∀ i k θ, ∫ ω, ‖gradL i θ (X i k ω) - gradf i θ‖ ^ 2 ∂μ ≤ κ ^ 2) := Iff.rfl

end Assumption2

/-- **Assumption 3**: Uniform $\ell_1$-norm bound $\|\nabla l_i(\theta, x_k^i)\|_1 \le d_l$ on
sample gradients. -/
def HasBoundedGradL1
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (d_l : ℝ) : Prop :=
  0 < d_l ∧ ∀ i data θ, vecL1Norm (gradL i θ data) ≤ d_l

lemma hasBoundedGradL1_def
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (d_l : ℝ) :
    HasBoundedGradL1 gradL d_l =
      (0 < d_l ∧ ∀ i data θ, vecL1Norm (gradL i θ data) ≤ d_l) := by rfl

@[simp]
lemma hasBoundedGradL1_iff
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)} {d_l : ℝ} :
    HasBoundedGradL1 gradL d_l ↔
      0 < d_l ∧ ∀ i data θ, vecL1Norm (gradL i θ data) ≤ d_l := Iff.rfl

/-- Directed walk condition in the induced graph $\mathcal{G}_A$ (edge $u \to v$ iff
$A_{v,u} > 0$) witnessing a directed spanning tree rooted at `r`. -/
def HasDirectedSpanningTree (A : Matrix (Fin m) (Fin m) ℝ) (r : Fin m) : Prop :=
  ∀ i : Fin m, ∃ (k : ℕ) (γ : Fin (k + 1) → Fin m),
    k < m ∧ γ 0 = r ∧ γ ⟨k, Nat.lt_succ_self k⟩ = i ∧
      ∀ s : Fin k, 0 < A (γ s.succ) (γ s.castSucc)

lemma hasDirectedSpanningTree_def (A : Matrix (Fin m) (Fin m) ℝ) (r : Fin m) :
    HasDirectedSpanningTree A r =
      (∀ i : Fin m, ∃ (k : ℕ) (γ : Fin (k + 1) → Fin m),
        k < m ∧ γ 0 = r ∧ γ ⟨k, Nat.lt_succ_self k⟩ = i ∧
          ∀ s : Fin k, 0 < A (γ s.succ) (γ s.castSucc)) := by rfl

@[simp]
lemma hasDirectedSpanningTree_iff {A : Matrix (Fin m) (Fin m) ℝ} {r : Fin m} :
    HasDirectedSpanningTree A r ↔
      ∀ i : Fin m, ∃ (k : ℕ) (γ : Fin (k + 1) → Fin m),
        k < m ∧ γ 0 = r ∧ γ ⟨k, Nat.lt_succ_self k⟩ = i ∧
          ∀ s : Fin k, 0 < A (γ s.succ) (γ s.castSucc) := Iff.rfl

/-- **Assumption 4**: Weight matrices $R$ and $C$ have nonnegative off-diagonal entries, negative
diagonal entries satisfying $1 + R_{ii} > 0$ and $1 + C_{ii} > 0$, zero row sums for $R$, zero
column sums for $C$, and induced directed graphs $\mathcal{G}_R$ and $\mathcal{G}_{C^T}$ with
directed spanning trees sharing a common root. -/
def HasSpanningTreeWeights (R C : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ R i j) ∧
    (∀ i j, i ≠ j → 0 ≤ C i j) ∧
    (∀ i, R i i < 0 ∧ 0 < 1 + R i i) ∧
    (∀ i, C i i < 0 ∧ 0 < 1 + C i i) ∧
    (∀ i, ∑ j : Fin m, R i j = 0) ∧
    (∀ i, ∑ j : Fin m, C j i = 0) ∧
    ∃ r : Fin m, HasDirectedSpanningTree R r ∧ HasDirectedSpanningTree C.transpose r

lemma hasSpanningTreeWeights_def (R C : Matrix (Fin m) (Fin m) ℝ) :
    HasSpanningTreeWeights R C =
      ((∀ i j, i ≠ j → 0 ≤ R i j) ∧
        (∀ i j, i ≠ j → 0 ≤ C i j) ∧
        (∀ i, R i i < 0 ∧ 0 < 1 + R i i) ∧
        (∀ i, C i i < 0 ∧ 0 < 1 + C i i) ∧
        (∀ i, ∑ j : Fin m, R i j = 0) ∧
        (∀ i, ∑ j : Fin m, C j i = 0) ∧
        ∃ r : Fin m, HasDirectedSpanningTree R r ∧ HasDirectedSpanningTree C.transpose r) := by rfl

@[simp]
lemma hasSpanningTreeWeights_iff {R C : Matrix (Fin m) (Fin m) ℝ} :
    HasSpanningTreeWeights R C ↔
      (∀ i j, i ≠ j → 0 ≤ R i j) ∧
        (∀ i j, i ≠ j → 0 ≤ C i j) ∧
        (∀ i, R i i < 0 ∧ 0 < 1 + R i i) ∧
        (∀ i, C i i < 0 ∧ 0 < 1 + C i i) ∧
        (∀ i, ∑ j : Fin m, R i j = 0) ∧
        (∀ i, ∑ j : Fin m, C j i = 0) ∧
        ∃ r : Fin m, HasDirectedSpanningTree R r ∧ HasDirectedSpanningTree C.transpose r :=
  Iff.rfl

/-- Positivity of the normalized left Perron eigenvector $u$ of $I + R$ ($u_i > 0$ for all $i$,
$\sum_i u_i = m$, $u^T (I + R) = u^T$). -/
def HasPositiveLeftEigenvector (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ u : Fin m → ℝ, (∀ i, 0 < u i) ∧ ∑ i : Fin m, u i = (m : ℝ) ∧
    ∀ j : Fin m, ∑ i : Fin m, u i * ((1 + R) i j) = u j

lemma hasPositiveLeftEigenvector_def (R : Matrix (Fin m) (Fin m) ℝ) :
    HasPositiveLeftEigenvector R =
      (∃ u : Fin m → ℝ, (∀ i, 0 < u i) ∧ ∑ i : Fin m, u i = (m : ℝ) ∧
        ∀ j : Fin m, ∑ i : Fin m, u i * ((1 + R) i j) = u j) := by rfl

@[simp]
lemma hasPositiveLeftEigenvector_iff {R : Matrix (Fin m) (Fin m) ℝ} :
    HasPositiveLeftEigenvector R ↔
      ∃ u : Fin m → ℝ, (∀ i, 0 < u i) ∧ ∑ i : Fin m, u i = (m : ℝ) ∧
        ∀ j : Fin m, ∑ i : Fin m, u i * ((1 + R) i j) = u j := Iff.rfl

end Assumptions

section MatrixNormAndPrivacy

variable {m d : ℕ}

/-- **Definition 1**: Given a vector norm $\|\cdot\|_A$ on $\mathbb{R}^m$, the aggregated matrix
norm $\|w\|_A$ on $\mathbb{R}^{m \times d}$ is the Euclidean 2-norm of the column norms
$(\|w(\cdot, 1)\|_A, \dots, \|w(\cdot, d)\|_A)$. -/
def matrixVecNorm (normA : (Fin m → ℝ) → ℝ) (w : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ ℓ : Fin d, (normA (fun i ↦ w i ℓ)) ^ 2)

lemma matrixVecNorm_def (normA : (Fin m → ℝ) → ℝ) (w : Matrix (Fin m) (Fin d) ℝ) :
    matrixVecNorm normA w = Real.sqrt (∑ ℓ : Fin d, (normA (fun i ↦ w i ℓ)) ^ 2) := by rfl

lemma matrixVecNorm_nonneg (normA : (Fin m → ℝ) → ℝ) (w : Matrix (Fin m) (Fin d) ℝ) :
    0 ≤ matrixVecNorm normA w :=
  Real.sqrt_nonneg _

@[simp]
lemma matrixVecNorm_sq (normA : (Fin m → ℝ) → ℝ) (w : Matrix (Fin m) (Fin d) ℝ) :
    (matrixVecNorm normA w) ^ 2 = ∑ ℓ : Fin d, (normA (fun i ↦ w i ℓ)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Definition 2 (Adjacency)**: Two local trajectories $\mathcal{D}^i, \mathcal{D}'^i$ of length
$T$ are adjacent if they differ at a single time instant $k \in \mathrm{Fin}\, T$. -/
def IsAdjacentDataset {Data : Type*} {T : ℕ} (D D' : Fin T → Data) : Prop :=
  InformationTheory.HammingDistOne D D'

lemma isAdjacentDataset_def {Data : Type*} {T : ℕ} (D D' : Fin T → Data) :
    IsAdjacentDataset D D' = InformationTheory.HammingDistOne D D' := by rfl

@[simp]
lemma isAdjacentDataset_iff {Data : Type*} {T : ℕ} {D D' : Fin T → Data} :
    IsAdjacentDataset D D' ↔ ∃ k : Fin T, D k ≠ D' k ∧ ∀ p : Fin T, p ≠ k → D p = D' p :=
  InformationTheory.hammingDistOne_iff D D'

lemma isAdjacentDataset_iff_hammingDistOne {Data : Type*} {T : ℕ} {D D' : Fin T → Data} :
    IsAdjacentDataset D D' ↔ InformationTheory.HammingDistOne D D' := Iff.rfl

/-- **Definition 3 ($(0, \delta)$-LDP, measure-theoretic form)**: Probability mechanism
$M : D \to \mathrm{Measure}\, Y$ achieves $(0, \delta)$-local differential privacy with respect
to adjacency `Adj` if $\mathbb{P}[M(D) \in S] \le \mathbb{P}[M(D') \in S] + \delta$ for every
adjacent pair $(D, D')$ and every measurable set $S$. -/
def IsZeroDeltaLDP {Data Y : Type*} [MeasurableSpace Y]
    (Adj : Data → Data → Prop) (M : Data → Measure Y) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ (∀ D, IsProbabilityMeasure (M D)) ∧
    ∀ ⦃D D' : Data⦄, Adj D D' → ∀ S : Set Y, MeasurableSet S →
      (M D).real S ≤ (M D').real S + δ

lemma isZeroDeltaLDP_def {Data Y : Type*} [MeasurableSpace Y]
    (Adj : Data → Data → Prop) (M : Data → Measure Y) (δ : ℝ) :
    IsZeroDeltaLDP Adj M δ =
      (0 ≤ δ ∧ δ ≤ 1 ∧ (∀ D, IsProbabilityMeasure (M D)) ∧
        ∀ ⦃D D' : Data⦄, Adj D D' → ∀ S : Set Y, MeasurableSet S →
          (M D).real S ≤ (M D').real S + δ) := by rfl

@[simp]
lemma isZeroDeltaLDP_iff {Data Y : Type*} [MeasurableSpace Y]
    {Adj : Data → Data → Prop} {M : Data → Measure Y} {δ : ℝ} :
    IsZeroDeltaLDP Adj M δ ↔
      0 ≤ δ ∧ δ ≤ 1 ∧ (∀ D, IsProbabilityMeasure (M D)) ∧
        ∀ ⦃D D' : Data⦄, Adj D D' → ∀ S : Set Y, MeasurableSet S →
          (M D).real S ≤ (M D').real S + δ := Iff.rfl

/-- Equivalence between symmetric `IsZeroDeltaLDP` and `InformationTheory.IsApproxIndistinguishable`
with $\varepsilon = 0$. -/
lemma isZeroDeltaLDP_iff_isApproxIndistinguishable {Data Y : Type*} [MeasurableSpace Y]
    {Adj : Data → Data → Prop} (hSymm : ∀ ⦃D D' : Data⦄, Adj D D' → Adj D' D)
    {M : Data → Measure Y} {δ : ℝ} :
    IsZeroDeltaLDP Adj M δ ↔
      0 ≤ δ ∧ δ ≤ 1 ∧ (∀ D, IsProbabilityMeasure (M D)) ∧
        ∀ ⦃D D' : Data⦄, Adj D D' →
          InformationTheory.IsApproxIndistinguishable 0 δ (M D) (M D') := by
  constructor
  · rintro ⟨h0, h1, hP, hle⟩
    refine ⟨h0, h1, hP, fun D D' hAdj ↦ ?_⟩
    rw [InformationTheory.isApproxIndistinguishable_iff]
    refine ⟨measure_ne_top (M D) Set.univ, measure_ne_top (M D') Set.univ, fun E hE ↦ ?_⟩
    simp only [InformationTheory.approxIndistinguishableReal_iff, Real.exp_zero, one_mul]
    exact ⟨hle hAdj E hE, hle (hSymm hAdj) E hE⟩
  · rintro ⟨h0, h1, hP, hInd⟩
    refine ⟨h0, h1, hP, fun D D' hAdj S hS ↦ ?_⟩
    have hE := ((InformationTheory.isApproxIndistinguishable_iff 0 δ (M D) (M D')).mp
      (hInd hAdj)).2.2 S hS
    simpa [InformationTheory.approxIndistinguishableReal_iff] using hE.1

/-- Discrete finite-output bridge to `InformationTheory.IsApproxDP` at $\varepsilon = 0$. -/
def IsFiniteZeroDeltaLDP {Data Y : Type*} [Fintype Y]
    (Adj : Data → Data → Prop) (M : Data → Y → ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ InformationTheory.IsDiscreteMarkovKernel M ∧
    InformationTheory.IsApproxDP Adj M 0 δ

lemma isFiniteZeroDeltaLDP_def {Data Y : Type*} [Fintype Y]
    (Adj : Data → Data → Prop) (M : Data → Y → ℝ) (δ : ℝ) :
    IsFiniteZeroDeltaLDP Adj M δ =
      (0 ≤ δ ∧ δ ≤ 1 ∧ InformationTheory.IsDiscreteMarkovKernel M ∧
        InformationTheory.IsApproxDP Adj M 0 δ) := by
  rfl

@[simp]
lemma isFiniteZeroDeltaLDP_iff {Data Y : Type*} [Fintype Y]
    {Adj : Data → Data → Prop} {M : Data → Y → ℝ} {δ : ℝ} :
    IsFiniteZeroDeltaLDP Adj M δ ↔
      0 ≤ δ ∧ δ ≤ 1 ∧ InformationTheory.IsDiscreteMarkovKernel M ∧
        InformationTheory.IsApproxDP Adj M 0 δ := Iff.rfl

end MatrixNormAndPrivacy

section DynamicQuantizer

/-- Integer grid index $n = \lceil y / d_t \rceil - 1$ such that $y - n d_t \in (0, d_t]$. -/
def quantizerFloorIdx (d_t y : ℝ) : ℤ :=
  ⌈y / d_t⌉ - 1

lemma quantizerFloorIdx_def (d_t y : ℝ) :
    quantizerFloorIdx d_t y = ⌈y / d_t⌉ - 1 := by rfl

@[simp]
lemma quantizerFloorIdx_apply (d_t y : ℝ) :
    quantizerFloorIdx d_t y = ⌈y / d_t⌉ - 1 := by rfl

/-- Residual $z = y - n d_t \in (0, d_t]$ in `(3)`. -/
def quantizerResidual (d_t y : ℝ) : ℝ :=
  y - (quantizerFloorIdx d_t y : ℝ) * d_t

lemma quantizerResidual_def (d_t y : ℝ) :
    quantizerResidual d_t y = y - (quantizerFloorIdx d_t y : ℝ) * d_t := by rfl

@[simp]
lemma quantizerResidual_apply (d_t y : ℝ) :
    quantizerResidual d_t y = y - (quantizerFloorIdx d_t y : ℝ) * d_t := by rfl

/-- Upper-grid-point probability $z / d_t$ in `(3)`. -/
def quantizerUpperProb (d_t y : ℝ) : ℝ :=
  quantizerResidual d_t y / d_t

lemma quantizerUpperProb_def (d_t y : ℝ) :
    quantizerUpperProb d_t y = quantizerResidual d_t y / d_t := by rfl

@[simp]
lemma quantizerUpperProb_apply (d_t y : ℝ) :
    quantizerUpperProb d_t y = quantizerResidual d_t y / d_t := by rfl

/-- Lower-grid-point probability $1 - z / d_t$ in `(3)`. -/
def quantizerLowerProb (d_t y : ℝ) : ℝ :=
  1 - quantizerUpperProb d_t y

lemma quantizerLowerProb_def (d_t y : ℝ) :
    quantizerLowerProb d_t y = 1 - quantizerUpperProb d_t y := by rfl

@[simp]
lemma quantizerLowerProb_apply (d_t y : ℝ) :
    quantizerLowerProb d_t y = 1 - quantizerUpperProb d_t y := by rfl

/-- Probability law of the dynamic stochastic quantizer $Q(y)$ with stepsize $d_t > 0$ in `(3)`:
places mass $1 - z / d_t$ at $n d_t$ and mass $z / d_t$ at $(n + 1) d_t$. -/
def quantizerMeasure (d_t y : ℝ) : Measure ℝ :=
  ENNReal.ofReal (quantizerLowerProb d_t y) •
      Measure.dirac ((quantizerFloorIdx d_t y : ℝ) * d_t) +
    ENNReal.ofReal (quantizerUpperProb d_t y) •
      Measure.dirac (((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t)

lemma quantizerMeasure_def (d_t y : ℝ) :
    quantizerMeasure d_t y =
      ENNReal.ofReal (quantizerLowerProb d_t y) •
          Measure.dirac ((quantizerFloorIdx d_t y : ℝ) * d_t) +
        ENNReal.ofReal (quantizerUpperProb d_t y) •
          Measure.dirac (((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t) := by rfl

lemma quantizerResidual_pos {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    0 < quantizerResidual d_t y := by
  rw [quantizerResidual_def, quantizerFloorIdx_def]
  have hlt : (⌈y / d_t⌉ - 1 : ℤ) < y / d_t := by
    have := Int.ceil_lt_add_one (y / d_t)
    push_cast
    linarith
  have hlt' : ((⌈y / d_t⌉ - 1 : ℤ) : ℝ) * d_t < y := (lt_div_iff₀ hd).mp hlt
  linarith

lemma quantizerResidual_le {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    quantizerResidual d_t y ≤ d_t := by
  rw [quantizerResidual_def, quantizerFloorIdx_def]
  have hle : y / d_t ≤ (⌈y / d_t⌉ : ℝ) := Int.le_ceil (y / d_t)
  have hle' : y ≤ (⌈y / d_t⌉ : ℝ) * d_t := (div_le_iff₀ hd).mp hle
  push_cast
  linarith

lemma quantizerUpperProb_pos {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    0 < quantizerUpperProb d_t y :=
  div_pos (quantizerResidual_pos hd y) hd

lemma quantizerUpperProb_le_one {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    quantizerUpperProb d_t y ≤ 1 :=
  (div_le_one hd).mpr (quantizerResidual_le hd y)

lemma quantizerLowerProb_nonneg {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    0 ≤ quantizerLowerProb d_t y :=
  sub_nonneg.mpr (quantizerUpperProb_le_one hd y)

lemma quantizerLowerProb_lt_one {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    quantizerLowerProb d_t y < 1 :=
  sub_lt_self 1 (quantizerUpperProb_pos hd y)

/-- Coordinatewise independent product law of the dynamic stochastic quantizer on
$\mathbb{R}^d$. -/
def quantizerVecMeasure {d : ℕ} (d_t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun ℓ : Fin d ↦ quantizerMeasure d_t (y.ofLp ℓ)).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm

lemma quantizerVecMeasure_def {d : ℕ} (d_t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    quantizerVecMeasure d_t y =
      (Measure.pi fun ℓ : Fin d ↦ quantizerMeasure d_t (y.ofLp ℓ)).map
        (WithLp.equiv 2 (Fin d → ℝ)).symm := by rfl

/-- Network-wide independent product law of the dynamic stochastic quantizer across $m$ agents
at step sizes `d_t : Fin m → ℝ`. -/
def quantizerLayerMeasure {m d : ℕ} (d_t : Fin m → ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun i : Fin m ↦ quantizerVecMeasure (d_t i) (y i)

lemma quantizerLayerMeasure_def {m d : ℕ} (d_t : Fin m → ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    quantizerLayerMeasure d_t y =
      Measure.pi fun i : Fin m ↦ quantizerVecMeasure (d_t i) (y i) := by rfl

end DynamicQuantizer

section Algorithm1

variable {m d : ℕ} {Data : Type*}

/-- Iteration stepsize $\lambda_t = \lambda_0 / (t + 1)^\nu$ in Algorithm 1. -/
def algoStepSize (lam0 nu : ℝ) (t : ℕ) : ℝ :=
  ProbabilityTheory.polyStepSize lam0 1 nu t

lemma algoStepSize_def (lam0 nu : ℝ) (t : ℕ) :
    algoStepSize lam0 nu t = lam0 / ((t : ℝ) + 1) ^ nu :=
  ProbabilityTheory.polyStepSize_apply lam0 1 nu t

@[simp]
lemma algoStepSize_apply (lam0 nu : ℝ) (t : ℕ) :
    algoStepSize lam0 nu t = lam0 / ((t : ℝ) + 1) ^ nu :=
  ProbabilityTheory.polyStepSize_apply lam0 1 nu t

/-- Dynamic quantization stepsize $d_t^i = d_0^i / (t + 1)^{\varsigma^i}$ in Algorithm 1. -/
def quantStepsize (d0 sigma : ℝ) (t : ℕ) : ℝ :=
  ProbabilityTheory.polyStepSize d0 1 sigma t

lemma quantStepsize_def (d0 sigma : ℝ) (t : ℕ) :
    quantStepsize d0 sigma t = d0 / ((t : ℝ) + 1) ^ sigma :=
  ProbabilityTheory.polyStepSize_apply d0 1 sigma t

@[simp]
lemma quantStepsize_apply (d0 sigma : ℝ) (t : ℕ) :
    quantStepsize d0 sigma t = d0 / ((t : ℝ) + 1) ^ sigma :=
  ProbabilityTheory.polyStepSize_apply d0 1 sigma t

/-- Valid step-size and quantization decay exponents in Algorithm 1:
$\lambda_0, d_0^i > 0$, $\nu, \varsigma^i \in (1/2, 1)$, and
$\max_{i \in [m]} \varsigma^i < \nu$. -/
def IsValidAlgoParams (lam0 nu : ℝ) (d0 sigma : Fin m → ℝ) : Prop :=
  0 < lam0 ∧ 1 / 2 < nu ∧ nu < 1 ∧
    (∀ i, 0 < d0 i) ∧ (∀ i, 1 / 2 < sigma i) ∧ (∀ i, sigma i < 1) ∧
    (∀ i, sigma i < nu)

lemma isValidAlgoParams_def (lam0 nu : ℝ) (d0 sigma : Fin m → ℝ) :
    IsValidAlgoParams lam0 nu d0 sigma =
      (0 < lam0 ∧ 1 / 2 < nu ∧ nu < 1 ∧
        (∀ i, 0 < d0 i) ∧ (∀ i, 1 / 2 < sigma i) ∧ (∀ i, sigma i < 1) ∧
        (∀ i, sigma i < nu)) := by rfl

@[simp]
lemma isValidAlgoParams_iff {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ} :
    IsValidAlgoParams lam0 nu d0 sigma ↔
      0 < lam0 ∧ 1 / 2 < nu ∧ nu < 1 ∧
        (∀ i, 0 < d0 i) ∧ (∀ i, 1 / 2 < sigma i) ∧ (∀ i, sigma i < 1) ∧
        (∀ i, sigma i < nu) := Iff.rfl

/-- Deterministic eigenvector tracker recursion $z_{t+1}^i = z_t^i + \sum_j R_{ij}(z_t^j - z_t^i)$
initialized at $z_0^i = e_i$ in `(4)`. -/
def eigenvectorTracker (R : Matrix (Fin m) (Fin m) ℝ) : ℕ → Fin m → Fin m → ℝ
  | 0, i, j => if i = j then 1 else 0
  | t + 1, i, j => ∑ k : Fin m, (1 + R) i k * eigenvectorTracker R t k j

@[simp]
lemma eigenvectorTracker_zero (R : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    eigenvectorTracker R 0 i j = if i = j then 1 else 0 := by rfl

@[simp]
lemma eigenvectorTracker_succ (R : Matrix (Fin m) (Fin m) ℝ) (t : ℕ) (i j : Fin m) :
    eigenvectorTracker R (t + 1) i j =
      ∑ k : Fin m, (1 + R) i k * eigenvectorTracker R t k j := by rfl

/-- Closed-form matrix power representation $z_t^i = ((I + R)^t)_{i, \cdot}$ of the eigenvector
tracker recursion. -/
lemma eigenvectorTracker_eq_pow (R : Matrix (Fin m) (Fin m) ℝ) (t : ℕ) (i j : Fin m) :
    eigenvectorTracker R t i j = ((1 + R) ^ t) i j := by
  induction t generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [eigenvectorTracker_succ, pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih k j]

/-- Weighted agent average $\bar{\theta}_t = \frac{1}{m}\sum_{i=1}^m u_i \theta_t^i$ in `(6)`. -/
def agentAvgTheta (u : Fin m → ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, u i • θ i

lemma agentAvgTheta_def (u : Fin m → ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    agentAvgTheta u θ = ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, u i • θ i := by rfl

@[simp]
lemma agentAvgTheta_apply (u : Fin m → ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    agentAvgTheta u θ = ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, u i • θ i := by rfl

/-- Unweighted gradient-tracker average $\bar{\psi}_t = \frac{1}{m}\sum_{i=1}^m \psi_t^i$
in `(6)`. -/
def agentAvgPsi (ψ : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, ψ i

lemma agentAvgPsi_def (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    agentAvgPsi ψ = ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, ψ i := by rfl

@[simp]
lemma agentAvgPsi_apply (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    agentAvgPsi ψ = ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, ψ i := by rfl

/-- Predicate stating that a sequence of agent iterates `(θ, ψ)` coupled with quantized
messages `(qθ, qψ)` and sample data `x` satisfies Algorithm 1's state updates `(4)`. -/
def IsAlgoTrajectory
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℕ → Data) (lam0 nu : ℝ)
    (θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (t : ℕ) (i : Fin m),
    ψ (t + 1) i =
      (1 + C i i) • ψ t i +
        ∑ j ∈ Finset.univ.erase i, C i j • qψ t j +
        algoStepSize lam0 nu t • onlineLocalGrad gradL x i t (θ t i) ∧
    θ (t + 1) i =
      (1 + R i i) • θ t i +
        ∑ j ∈ Finset.univ.erase i, R i j • qθ t j -
        ((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i - ψ t i)

lemma isAlgoTrajectory_def
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℕ → Data) (lam0 nu : ℝ)
    (θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)) :
    IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ =
      (∀ (t : ℕ) (i : Fin m),
        ψ (t + 1) i =
          (1 + C i i) • ψ t i +
            ∑ j ∈ Finset.univ.erase i, C i j • qψ t j +
            algoStepSize lam0 nu t • onlineLocalGrad gradL x i t (θ t i) ∧
        θ (t + 1) i =
          (1 + R i i) • θ t i +
            ∑ j ∈ Finset.univ.erase i, R i j • qθ t j -
            ((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i - ψ t i)) := by rfl

@[simp]
lemma isAlgoTrajectory_iff
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℕ → Data} {lam0 nu : ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)} :
    IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ ↔
      ∀ (t : ℕ) (i : Fin m),
        ψ (t + 1) i =
          (1 + C i i) • ψ t i +
            ∑ j ∈ Finset.univ.erase i, C i j • qψ t j +
            algoStepSize lam0 nu t • onlineLocalGrad gradL x i t (θ t i) ∧
        θ (t + 1) i =
          (1 + R i i) • θ t i +
            ∑ j ∈ Finset.univ.erase i, R i j • qθ t j -
            ((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i - ψ t i) :=
  Iff.rfl

/-- Stochastic execution of Algorithm 1 on a filtered probability space `(Ω, ℱ, μ)`: iterates
`(θ, ψ)` are `ℱ`-adapted, `(qθ, qψ, X)` are measurable, sample paths obey `(4)`, and conditioned on
`ℱ t` the quantized messages `(qθ t, qψ t)` follow independent dynamic stochastic quantizer laws
around `(θ t, ψ t)`. -/
def IsAlgoStochasticProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℕ → Ω → Data) (lam0 nu : ℝ) (d0 sigma : Fin m → ℝ)
    (θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t i, StronglyMeasurable[ℱ t] (θ t i)) ∧
    (∀ t i, StronglyMeasurable[ℱ t] (ψ t i)) ∧
    (∀ t i, Measurable (qθ t i)) ∧
    (∀ t i, Measurable (qψ t i)) ∧
    (∀ ω, IsAlgoTrajectory R C gradL (fun j k ↦ X j k ω) lam0 nu
      (fun t i ↦ θ t i ω) (fun t i ↦ ψ t i ω) (fun t i ↦ qθ t i ω) (fun t i ↦ qψ t i ω)) ∧
    (∀ (t : ℕ)
      (φ : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
        (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ),
      Measurable (fun x :
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
          φ x.1 x.2.1 x.2.2.1 x.2.2.2) →
      (∃ M : ℝ, ∀ a b c e, |φ a b c e| ≤ M) →
      μ[(fun ω ↦ φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω)
          (fun i ↦ qθ t i ω) (fun i ↦ qψ t i ω)) | ℱ t] =ᵐ[μ]
        fun ω ↦ ∫ p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
            (Fin m → EuclideanSpace ℝ (Fin d)),
          φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω) p.1 p.2 ∂
            ((quantizerLayerMeasure (fun i ↦ quantStepsize (d0 i) (sigma i) t)
                (fun i ↦ θ t i ω)).prod
              (quantizerLayerMeasure (fun i ↦ quantStepsize (d0 i) (sigma i) t)
                (fun i ↦ ψ t i ω))))

lemma isAlgoStochasticProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℕ → Ω → Data) (lam0 nu : ℝ) (d0 sigma : Fin m → ℝ)
    (θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)) :
    IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ =
      ((∀ t i, StronglyMeasurable[ℱ t] (θ t i)) ∧
        (∀ t i, StronglyMeasurable[ℱ t] (ψ t i)) ∧
        (∀ t i, Measurable (qθ t i)) ∧
        (∀ t i, Measurable (qψ t i)) ∧
        (∀ ω, IsAlgoTrajectory R C gradL (fun j k ↦ X j k ω) lam0 nu
          (fun t i ↦ θ t i ω) (fun t i ↦ ψ t i ω) (fun t i ↦ qθ t i ω) (fun t i ↦ qψ t i ω)) ∧
        (∀ (t : ℕ)
          (φ : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
            (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ),
          Measurable (fun x :
            (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
            (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
              φ x.1 x.2.1 x.2.2.1 x.2.2.2) →
          (∃ M : ℝ, ∀ a b c e, |φ a b c e| ≤ M) →
          μ[(fun ω ↦ φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω)
              (fun i ↦ qθ t i ω) (fun i ↦ qψ t i ω)) | ℱ t] =ᵐ[μ]
            fun ω ↦ ∫ p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
                (Fin m → EuclideanSpace ℝ (Fin d)),
              φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω) p.1 p.2 ∂
                ((quantizerLayerMeasure (fun i ↦ quantStepsize (d0 i) (sigma i) t)
                    (fun i ↦ θ t i ω)).prod
                  (quantizerLayerMeasure (fun i ↦ quantStepsize (d0 i) (sigma i) t)
                    (fun i ↦ ψ t i ω))))) := by rfl

end Algorithm1

section IntendedDomainWitness

/-- Non-degenerate 2-agent communication network verifying that `HasSpanningTreeWeights`,
`HasPositiveLeftEigenvector`, and `IsValidAlgoParams` are jointly satisfiable. -/
lemma exists_nontrivial_algo_setup :
    ∃ (R C : Matrix (Fin 2) (Fin 2) ℝ) (d0 sigma : Fin 2 → ℝ),
      HasSpanningTreeWeights R C ∧
      HasPositiveLeftEigenvector R ∧
      IsValidAlgoParams (1 / 2) (3 / 4) d0 sigma := by
  refine ⟨Matrix.of fun i j ↦ if i = j then (-1 / 2 : ℝ) else 1 / 2,
    Matrix.of fun i j ↦ if i = j then (-1 / 2 : ℝ) else 1 / 2,
    fun _ ↦ 1, fun _ ↦ 3 / 5, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨0, ?_, ?_⟩⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> simp <;> norm_num
    · intro i; fin_cases i <;> simp <;> norm_num
    · intro i; (fin_cases i <;> simp [Fin.sum_univ_two]) <;> norm_num
    · intro i; (fin_cases i <;> simp [Fin.sum_univ_two]) <;> norm_num
    · intro i
      fin_cases i
      · exact ⟨0, fun _ ↦ 0, by omega, rfl, rfl, fun s ↦ Fin.elim0 s⟩
      · exact ⟨1, ![0, 1], by omega, rfl, rfl, fun s ↦ by fin_cases s; simp⟩
    · intro i
      fin_cases i
      · exact ⟨0, fun _ ↦ 0, by omega, rfl, rfl, fun s ↦ Fin.elim0 s⟩
      · exact ⟨1, ![0, 1], by omega, rfl, rfl, fun s ↦ by fin_cases s; simp⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp, fun j ↦ ?_⟩
    fin_cases j <;> simp [Fin.sum_univ_two, Matrix.add_apply] <;> norm_num
  · refine ⟨by norm_num, by norm_num, by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

end IntendedDomainWitness

end

end Papers.arxiv_2605_29845
