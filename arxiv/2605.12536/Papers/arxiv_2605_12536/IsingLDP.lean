module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.AsymptoticRegimes
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Probability.Distributions.LogNormal.Basic

/-!
# Large Deviations Regime and Neuronal Ising Networks

Formalization of Section 5.5 (`5-IIT-FEP/5_IIT_FEP.tex:960-1245`) of `arXiv:2605.12536v1`,
covering neuronal Ising transition networks, lognormal and logistic-normal synaptic parameter laws,
path caliber and empirical pair-count MaxCal optimization, finite-$T$ Markov trajectory KL chain
rules, bipartition weight cutting, and LDP Variational Free Energy:

1. **Neuronal Ising model & parameter laws (Sections 5.5.1–5.5.2, Fig. 5.1)**:
   canonical `Real.sigmoid`, `TauCeti.Probability.logNormalMeasure`, and logistic-normal
   pushforward `logisticNormalMeasure` via `gaussianReal`, synaptic coupling energy `isingEnergy`,
   softmax Gibbs transition matrix `isingTransitionMatrix` = independent Bernoulli logistic-sigmoid
   product, and bipartition weight-cutting `cutIsingWeights` yielding exact Ising transition
   factorization `isingTransitionMatrix_cutIsingWeights`.
2. **Caliber, empirical pair counts, & finite-$T$ MaxCal optimality (Section 5.5.3)**:
   `pathCaliber`, `empiricalPairCount`, normalized `empiricalPairDist`, Lagrangian double-sum
   exchange `sum_mul_empiricalPairCount`, `tiltedMarkovPathWeight`, stationary pair-count
   matching `sum_markovPathDist_mul_empiricalPairCount`, trajectory KL chain rule
   `discreteKLDiv_markovPathDist_eq_ldpInfo` (reusing `Basic.lean`'s `markovPathDist`), unique
   finite-$T$ constrained MaxCal optimality `pathCaliber_le_markovPathDist_of_constraints`, and
   trajectory log-probability identity `neg_log_markovPathDist_eq_empiricalPairDist`.
3. **LDP Variational Free Energy and integration (Sections 5.5.4–5.5.5)**:
   `ldpRegularizer`, exact Gaussian NLL `ldpVFEGaussian` derived from `multivariateGaussianPDF`,
   `ldpIntegration`, partitioned VFE difference identities `ldpReducedVFE_sub_partition_eq` and
   `ldpVFEGaussian_sub_partition_eq` under `PosDef` covariances and
   `IsProbDist`/`IsStochasticMatrix` guards, and vanishing `ldpIntegration` for factorized
   `cutIsingWeights` models.

## Formalization notes

See `Papers/arxiv_2605_12536/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2605_12536/Errata.lean` for Section 5.5 discrepancies (`5_IIT_FEP.tex:1116-1125`
rate sign, `:1178-1203` dimension normalization, and `:1226` notation `\phi_{ldp}(\phi)`).
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

/-! ### 1. Neuronal Ising Model, Lognormal/Logistic-Normal Laws, and Bipartition Cutting -/

section NeuronalIsing

variable {ι Y Z : Type*}

/-- Canonical `TauCeti.Probability.logNormalMeasure μ v` modeling synaptic strengths
$e^{\lambda_{ij}}$ and baseline rates $e^{b_j}$ (`5_IIT_FEP.tex:1013-1014`) is a probability
measure supported on $(0, \infty)$. -/
theorem logNormalMeasure_Ioi_zero (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (TauCeti.Probability.logNormalMeasure μ v) ∧
      TauCeti.Probability.logNormalMeasure μ v (Set.Ioi (0 : ℝ)) = 1 := by
  refine ⟨inferInstance, ?_⟩
  rw [TauCeti.Probability.logNormalMeasure_map_exp,
    Measure.map_apply Real.continuous_exp.measurable measurableSet_Ioi]
  have hpre : Real.exp ⁻¹' Set.Ioi (0 : ℝ) = Set.univ := by
    ext x
    simp [Real.exp_pos]
  rw [hpre, measure_univ]

/-- Logistic-normal probability measure $\sigma(U)$ with $U \sim \mathcal{N}(\mu, v)$ on
$\mathbb{R}$ modeling spike-transfer probabilities (`5_IIT_FEP.tex:1014`), defined via Mathlib's
canonical `Real.sigmoid`. -/
def logisticNormalMeasure (μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  Measure.map Real.sigmoid (gaussianReal μ v)

/-- Unfolding lemma for `logisticNormalMeasure`. -/
lemma logisticNormalMeasure_def (μ : ℝ) (v : ℝ≥0) :
    logisticNormalMeasure μ v = Measure.map Real.sigmoid (gaussianReal μ v) := by rfl

/-- `logisticNormalMeasure μ v` is a probability measure supported on $(0, 1)$. -/
theorem logisticNormalMeasure_Ioo_zero_one (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (logisticNormalMeasure μ v) ∧
      logisticNormalMeasure μ v (Set.Ioo (0 : ℝ) 1) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [logisticNormalMeasure_def]
    exact inferInstance
  · rw [logisticNormalMeasure_def,
      Measure.map_apply continuous_sigmoid.measurable measurableSet_Ioo]
    have hpre : Real.sigmoid ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.univ := by
      ext x
      simp [Real.sigmoid_pos x, Real.sigmoid_lt_one x]
    rw [hpre, measure_univ]

/-- Binary $\{0, 1\}$-valued indicator $\mathbf{1}_a \in \mathbb{R}$ of a Boolean neuron state
$a \in \mathrm{Bool}$. -/
def boolIndicator (a : Bool) : ℝ :=
  if a then 1 else 0

@[simp, grind =]
lemma boolIndicator_true : boolIndicator true = 1 := by rfl

@[simp, grind =]
lemma boolIndicator_false : boolIndicator false = 0 := by rfl

/-- Incoming synaptic signal $\bm{\lambda}_j(\bm{x}^{t-1}) = \sum_{i \in \iota} x_i^{t-1} W_{ij}$
received by neuron $j$ from predecessor configuration $\bm{x}^{t-1} : \iota \to \mathrm{Bool}$
(Fig. 5.1, Section 5.5.1). -/
def synapticInput [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → Bool) (j : ι) : ℝ :=
  ∑ i : ι, boolIndicator (x i) * W i j

/-- Unfolding lemma for `synapticInput`. -/
lemma synapticInput_def [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → Bool) (j : ι) :
    synapticInput W x j = ∑ i : ι, boolIndicator (x i) * W i j := by rfl

/-- Pairwise synaptic coupling function
$\bm{\lambda}(\bm{x}^{t-1}, \bm{x}^t) =
\sum_{j \in \iota} x_j^t \sum_{i \in \iota} x_i^{t-1} W_{ij}$
between consecutive binary configurations (Section 5.5.2). -/
def isingCoupling [Fintype ι] (W : Matrix ι ι ℝ) (x x' : ι → Bool) : ℝ :=
  ∑ j : ι, boolIndicator (x' j) * synapticInput W x j

/-- Unfolding lemma for `isingCoupling`. -/
lemma isingCoupling_def [Fintype ι] (W : Matrix ι ι ℝ) (x x' : ι → Bool) :
    isingCoupling W x x' = ∑ j : ι, boolIndicator (x' j) * synapticInput W x j := by rfl

/-- Configuration bias potential $b(\bm{x}^t) = \sum_{j \in \iota} x_j^t b_j$ (Section 5.5.2). -/
def isingBiasPotential [Fintype ι] (b : ι → ℝ) (x' : ι → Bool) : ℝ :=
  ∑ j : ι, boolIndicator (x' j) * b j

/-- Unfolding lemma for `isingBiasPotential`. -/
lemma isingBiasPotential_def [Fintype ι] (b : ι → ℝ) (x' : ι → Bool) :
    isingBiasPotential b x' = ∑ j : ι, boolIndicator (x' j) * b j := by rfl

/-- Global neuronal Ising transition energy
$$E_{\mathrm{ising}}(b, W)(\bm{x}^{t-1}, \bm{x}^t) =
-\sum_{j \in \iota} x_j^t \left(b_j + \sum_{i \in \iota} x_i^{t-1} W_{ij}\right)$$
(Fig. 5.1, Section 5.5.2, Section 5.5.5). -/
def isingEnergy [Fintype ι] (b : ι → ℝ) (W : Matrix ι ι ℝ) (x x' : ι → Bool) : ℝ :=
  -∑ j : ι, boolIndicator (x' j) * (b j + synapticInput W x j)

/-- Unfolding lemma for `isingEnergy`. -/
lemma isingEnergy_def [Fintype ι] (b : ι → ℝ) (W : Matrix ι ι ℝ) (x x' : ι → Bool) :
    isingEnergy b W x x' =
      -∑ j : ι, boolIndicator (x' j) * (b j + synapticInput W x j) := by rfl

/-- Matrix-energy decomposition $\bm{E} = -\bm{\Lambda} - \bm{1}\bm{b}^\top$
(Fig. 5.1 & Section 5.5.5):
$E_{\mathrm{ising}}(b, W)(\bm{x}^{t-1}, \bm{x}^t) =
-\bm{\lambda}(\bm{x}^{t-1}, \bm{x}^t) - b(\bm{x}^t)$. -/
theorem isingEnergy_eq_neg_isingCoupling_sub_isingBiasPotential [Fintype ι]
    (b : ι → ℝ) (W : Matrix ι ι ℝ) (x x' : ι → Bool) :
    isingEnergy b W x x' = -isingCoupling W x x' - isingBiasPotential b x' := by
  rw [isingEnergy_def, isingCoupling_def, isingBiasPotential_def]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  ring

/-- Single-neuron conditional Bernoulli firing probability
$p_j(a \mid \bm{x}^{t-1}) = \frac{\exp(\mathbf{1}_a (b_j +
\bm{\lambda}_j(\bm{x}^{t-1})))}{1 + \exp(b_j + \bm{\lambda}_j(\bm{x}^{t-1}))}$
(Section 5.5.1, Fig. 5.1). -/
def neuronBernoulliProb [Fintype ι] (b : ι → ℝ) (W : Matrix ι ι ℝ)
    (x : ι → Bool) (j : ι) (a : Bool) : ℝ :=
  Real.exp (boolIndicator a * (b j + synapticInput W x j)) /
    (1 + Real.exp (b j + synapticInput W x j))

/-- Unfolding lemma for `neuronBernoulliProb`. -/
lemma neuronBernoulliProb_def [Fintype ι] (b : ι → ℝ) (W : Matrix ι ι ℝ)
    (x : ι → Bool) (j : ι) (a : Bool) :
    neuronBernoulliProb b W x j a =
      Real.exp (boolIndicator a * (b j + synapticInput W x j)) /
        (1 + Real.exp (b j + synapticInput W x j)) := by rfl

/-- When neuron $j$ fires ($a = \mathrm{true}$), its conditional probability is
$\sigma(b_j + \bm{\lambda}_j(\bm{x}^{t-1}))$. -/
@[simp, grind =]
theorem neuronBernoulliProb_true [Fintype ι] (b : ι → ℝ) (W : Matrix ι ι ℝ)
    (x : ι → Bool) (j : ι) :
    neuronBernoulliProb b W x j true = Real.sigmoid (b j + synapticInput W x j) := by
  set u := b j + synapticInput W x j
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have h1 : 0 < 1 + Real.exp u := by linarith
  rw [neuronBernoulliProb_def, boolIndicator_true, one_mul, Real.sigmoid_def, Real.exp_neg]
  field_simp [hpos.ne', h1.ne']
  ring

/-- When neuron $j$ is quiescent ($a = \mathrm{false}$), its conditional probability is
$1 - \sigma(b_j + \bm{\lambda}_j(\bm{x}^{t-1}))$. -/
@[simp, grind =]
theorem neuronBernoulliProb_false [Fintype ι] (b : ι → ℝ) (W : Matrix ι ι ℝ)
    (x : ι → Bool) (j : ι) :
    neuronBernoulliProb b W x j false = 1 - Real.sigmoid (b j + synapticInput W x j) := by
  rw [neuronBernoulliProb_def, boolIndicator_false, zero_mul, Real.exp_zero,
    ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, one_div]

/-- The softmax Gibbs Ising transition probability matrix
$$\bm{P}_{\mathrm{ising}}(b, W)(\bm{x}^{t-1}, \bm{x}^t) =
\frac{\exp(-E_{\mathrm{ising}}(\bm{x}^{t-1}, \bm{x}^t))}{\sum_{\bm{x}}
\exp(-E_{\mathrm{ising}}(\bm{x}^{t-1}, \bm{x}))}$$
(Fig. 5.1 & Section 5.5.2, Eq. 5.24). -/
def isingTransitionMatrix [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (W : Matrix ι ι ℝ) :
    Matrix (ι → Bool) (ι → Bool) ℝ :=
  fun x x' ↦
    Real.exp (-isingEnergy b W x x') /
      ∑ y : ι → Bool, Real.exp (-isingEnergy b W x y)

/-- Unfolding lemma for `isingTransitionMatrix`. -/
lemma isingTransitionMatrix_def [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (W : Matrix ι ι ℝ) :
    isingTransitionMatrix b W = fun x x' ↦
      Real.exp (-isingEnergy b W x x') /
        ∑ y : ι → Bool, Real.exp (-isingEnergy b W x y) := by rfl

@[grind =]
lemma isingTransitionMatrix_apply [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (W : Matrix ι ι ℝ)
    (x x' : ι → Bool) :
    isingTransitionMatrix b W x x' =
      Real.exp (-isingEnergy b W x x') /
        ∑ y : ι → Bool, Real.exp (-isingEnergy b W x y) := by rfl

/-- The softmax Gibbs Ising transition matrix $\bm{P}_{\mathrm{ising}}(b, W)$ is row-stochastic. -/
theorem isStochasticMatrix_isingTransitionMatrix [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (W : Matrix ι ι ℝ) :
    IsStochasticMatrix (isingTransitionMatrix b W) := by
  have hZ : ∀ x : ι → Bool, 0 < ∑ y : ι → Bool, Real.exp (-isingEnergy b W x y) := fun x ↦
    Finset.sum_pos (fun y _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [isStochasticMatrix_iff]
  refine ⟨fun x x' ↦ (div_pos (Real.exp_pos _) (hZ x)).le, fun x ↦ ?_⟩
  simp_rw [isingTransitionMatrix_apply, ← Finset.sum_div]
  exact div_self (hZ x).ne'

/-- Every transition entry of `isingTransitionMatrix b W` is strictly positive. -/
theorem isingTransitionMatrix_pos [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (W : Matrix ι ι ℝ) (x x' : ι → Bool) :
    0 < isingTransitionMatrix b W x x' := by
  have hZ : 0 < ∑ y : ι → Bool, Real.exp (-isingEnergy b W x y) :=
    Finset.sum_pos (fun y _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [isingTransitionMatrix_apply]
  exact div_pos (Real.exp_pos _) hZ

/-- Product factorization of the Ising partition denominator:
$\sum_{\bm{x}} \exp(-E_{\mathrm{ising}}(\bm{x}^{t-1}, \bm{x})) =
\prod_{j \in \iota} \left(1 + \exp(b_j + \bm{\lambda}_j(\bm{x}^{t-1}))\right)$. -/
theorem sum_exp_neg_isingEnergy_eq_prod [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (W : Matrix ι ι ℝ) (x : ι → Bool) :
    (∑ y : ι → Bool, Real.exp (-isingEnergy b W x y)) =
      ∏ j : ι, (1 + Real.exp (b j + synapticInput W x j)) := by
  have hterm : ∀ y : ι → Bool,
      Real.exp (-isingEnergy b W x y) =
        ∏ j : ι, Real.exp (boolIndicator (y j) * (b j + synapticInput W x j)) := fun y ↦ by
    rw [isingEnergy_def, neg_neg, Real.exp_sum]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j b' ↦ Real.exp (boolIndicator b' * (b j + synapticInput W x j)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [add_comm]

/-- **Equivalence between the softmax Gibbs Ising transition matrix and independent Bernoulli
logistic-sigmoid neuronal firing** (Fig. 5.1 & Section 5.5.2, Eq. 5.24):
$$\bm{P}_{\mathrm{ising}}(b, W)(\bm{x}^{t-1}, \bm{x}^t) =
\prod_{j \in \iota} p_j(x_j^t \mid \bm{x}^{t-1}).$$ -/
theorem isingTransitionMatrix_eq_prod_neuronBernoulliProb [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (W : Matrix ι ι ℝ) (x x' : ι → Bool) :
    isingTransitionMatrix b W x x' =
      ∏ j : ι, neuronBernoulliProb b W x j (x' j) := by
  rw [isingTransitionMatrix_apply, sum_exp_neg_isingEnergy_eq_prod, isingEnergy_def, neg_neg,
    Real.exp_sum, ← Finset.prod_div_distrib]
  rfl

/-- Synaptic weight matrix after cutting cross-partition connections
$\bm{\Lambda}_{y \to z} = 0$, $\bm{\Lambda}_{z \to y} = 0$ across bipartition $Y \oplus Z$
(`5_IIT_FEP.tex:1127`). -/
def cutIsingWeights (W_yy : Matrix Y Y ℝ) (W_zz : Matrix Z Z ℝ) :
    Matrix (Y ⊕ Z) (Y ⊕ Z) ℝ :=
  Matrix.fromBlocks W_yy 0 0 W_zz

/-- Unfolding lemma for `cutIsingWeights`. -/
lemma cutIsingWeights_def (W_yy : Matrix Y Y ℝ) (W_zz : Matrix Z Z ℝ) :
    cutIsingWeights W_yy W_zz = Matrix.fromBlocks W_yy 0 0 W_zz := by rfl

/-- Synaptic input to a $Y$-neuron under `cutIsingWeights` depends only on $Y$-neurons. -/
theorem synapticInput_cutIsingWeights_inl [Fintype Y] [Fintype Z]
    (W_yy : Matrix Y Y ℝ) (W_zz : Matrix Z Z ℝ) (x : Y ⊕ Z → Bool) (y : Y) :
    synapticInput (cutIsingWeights W_yy W_zz) x (Sum.inl y) =
      synapticInput W_yy (x ∘ Sum.inl) y := by
  rw [synapticInput_def, synapticInput_def, Fintype.sum_sum_type]
  simp [cutIsingWeights_def, Matrix.fromBlocks]

/-- Synaptic input to a $Z$-neuron under `cutIsingWeights` depends only on $Z$-neurons. -/
theorem synapticInput_cutIsingWeights_inr [Fintype Y] [Fintype Z]
    (W_yy : Matrix Y Y ℝ) (W_zz : Matrix Z Z ℝ) (x : Y ⊕ Z → Bool) (z : Z) :
    synapticInput (cutIsingWeights W_yy W_zz) x (Sum.inr z) =
      synapticInput W_zz (x ∘ Sum.inr) z := by
  rw [synapticInput_def, synapticInput_def, Fintype.sum_sum_type]
  simp [cutIsingWeights_def, Matrix.fromBlocks]

/-- Additive energy splitting across a synaptic cut (`5_IIT_FEP.tex:1127`). -/
theorem isingEnergy_cutIsingWeights [Fintype Y] [Fintype Z]
    (b : Y ⊕ Z → ℝ) (W_yy : Matrix Y Y ℝ) (W_zz : Matrix Z Z ℝ) (x x' : Y ⊕ Z → Bool) :
    isingEnergy b (cutIsingWeights W_yy W_zz) x x' =
      isingEnergy (b ∘ Sum.inl) W_yy (x ∘ Sum.inl) (x' ∘ Sum.inl) +
        isingEnergy (b ∘ Sum.inr) W_zz (x ∘ Sum.inr) (x' ∘ Sum.inr) := by
  rw [isingEnergy_def, isingEnergy_def, isingEnergy_def, Fintype.sum_sum_type]
  simp_rw [Function.comp_apply, synapticInput_cutIsingWeights_inl,
    synapticInput_cutIsingWeights_inr]
  ring

/-- **Tensor factorization of the bipartition-cut Ising transition matrix**
(`5_IIT_FEP.tex:1127`): cutting synaptic weights between $Y$ and $Z$ splits
$\bm{P}_{\mathrm{ising}}(b, \mathrm{diag}(W_{yy}, W_{zz}))$ into the product of the independent
$Y$- and $Z$-subsystem Ising transition matrices. -/
theorem isingTransitionMatrix_cutIsingWeights [Fintype Y] [Fintype Z] [DecidableEq Y]
    [DecidableEq Z] (b : Y ⊕ Z → ℝ) (W_yy : Matrix Y Y ℝ) (W_zz : Matrix Z Z ℝ)
    (x x' : Y ⊕ Z → Bool) :
    isingTransitionMatrix b (cutIsingWeights W_yy W_zz) x x' =
      isingTransitionMatrix (b ∘ Sum.inl) W_yy (x ∘ Sum.inl) (x' ∘ Sum.inl) *
        isingTransitionMatrix (b ∘ Sum.inr) W_zz (x ∘ Sum.inr) (x' ∘ Sum.inr) := by
  rw [isingTransitionMatrix_eq_prod_neuronBernoulliProb,
    isingTransitionMatrix_eq_prod_neuronBernoulliProb,
    isingTransitionMatrix_eq_prod_neuronBernoulliProb, Fintype.prod_sum_type]
  simp_rw [neuronBernoulliProb_def, Function.comp_apply, synapticInput_cutIsingWeights_inl,
    synapticInput_cutIsingWeights_inr]

end NeuronalIsing

/-! ### 2. Path Caliber, Empirical Pair Counts, Tilted Ensembles, and Finite-T MaxCal -/

section PathCaliberAndLDP

variable {X Ω : Type*}

/-- The path caliber functional $\mathcal{C}[\Gamma, \Pi] = -\mathcal{D}(\Gamma \parallel \Pi)$
relative to a reference path ensemble $\Pi$. -/
def pathCaliber [Fintype Ω] (Γ P_ref : Ω → ℝ) : ℝ :=
  -discreteKLDiv Γ P_ref

/-- Unfolding lemma for `pathCaliber`. -/
lemma pathCaliber_def [Fintype Ω] (Γ P_ref : Ω → ℝ) :
    pathCaliber Γ P_ref = -discreteKLDiv Γ P_ref := by rfl

@[simp, grind =]
theorem pathCaliber_self [Fintype Ω] (P_ref : Ω → ℝ) :
    pathCaliber P_ref P_ref = 0 := by
  rw [pathCaliber_def, discreteKLDiv_self, neg_zero]

/-- Path caliber $\mathcal{C}[\Gamma, \Pi]$ is nonpositive for probability distributions $\Gamma$
absolutely continuous with respect to $\Pi$. -/
theorem pathCaliber_le_zero [Fintype Ω] {Γ P_ref : Ω → ℝ}
    (hΓ : IsProbDist Γ) (hP_ref : IsProbDist P_ref) (hsupp : ∀ γ, P_ref γ = 0 → Γ γ = 0) :
    pathCaliber Γ P_ref ≤ 0 := by
  rw [pathCaliber_def, neg_nonpos]
  exact discreteKLDiv_nonneg hΓ.nonneg hP_ref.nonneg hΓ.sum_eq_one hP_ref.sum_eq_one hsupp

/-- The pairwise empirical transition count
$\nu^T(x, \hat{x})(\gamma) = \sum_{t=0}^{T-1}
\mathbf{1}\{\gamma_t = x \land \gamma_{t+1} = \hat{x}\}$
along a trajectory $\gamma : \mathrm{Fin}(T + 1) \to X$ (Section 5.5.3). -/
def empiricalPairCount [DecidableEq X] (T : ℕ) (γ : Fin (T + 1) → X) (x x' : X) : ℝ :=
  ∑ t : Fin T, if γ t.castSucc = x ∧ γ t.succ = x' then 1 else 0

/-- Unfolding lemma for `empiricalPairCount`. -/
lemma empiricalPairCount_def [DecidableEq X] (T : ℕ) (γ : Fin (T + 1) → X) (x x' : X) :
    empiricalPairCount T γ x x' =
      ∑ t : Fin T, if γ t.castSucc = x ∧ γ t.succ = x' then 1 else 0 := by rfl

/-- Empirical pair counts are always nonnegative. -/
theorem empiricalPairCount_nonneg [DecidableEq X] (T : ℕ) (γ : Fin (T + 1) → X) (x x' : X) :
    0 ≤ empiricalPairCount T γ x x' :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Every transition step $( \gamma_t, \gamma_{t+1} )$ along trajectory $\gamma$ contributes at
least $1$ to `empiricalPairCount T γ (γ t.castSucc) (γ t.succ)`. -/
theorem one_le_empiricalPairCount_step [DecidableEq X] (T : ℕ) (γ : Fin (T + 1) → X)
    (t : Fin T) :
    1 ≤ empiricalPairCount T γ (γ t.castSucc) (γ t.succ) := by
  rw [empiricalPairCount_def]
  have hle := Finset.single_le_sum
    (f := fun s : Fin T ↦ if γ s.castSucc = γ t.castSucc ∧ γ s.succ = γ t.succ then (1 : ℝ) else 0)
    (fun s _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ t)
  simpa using hle

/-- **Lagrangian double-sum exchange identity for empirical pair counts** (Section 5.5.3,
line 1080): for any multiplier matrix $m : \mathrm{Matrix}\,X\,X\,\mathbb{R}$ and trajectory
$\gamma : \mathrm{Fin}(T + 1) \to X$,
$$\sum_{x, \hat{x} \in X} m(x, \hat{x}) \nu^T(x, \hat{x})(\gamma) =
\sum_{t=0}^{T-1} m(\gamma_t, \gamma_{t+1}).$$ -/
theorem sum_mul_empiricalPairCount [Fintype X] [DecidableEq X]
    (T : ℕ) (m : Matrix X X ℝ) (γ : Fin (T + 1) → X) :
    (∑ x : X, ∑ x' : X, m x x' * empiricalPairCount T γ x x') =
      ∑ t : Fin T, m (γ t.castSucc) (γ t.succ) := by
  simp_rw [empiricalPairCount_def, Finset.mul_sum]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fintype.sum_eq_single (γ t.castSucc)]
  · rw [Fintype.sum_eq_single (γ t.succ)]
    · simp
    · intro x' hx'
      simp [hx'.symm]
  · intro x hx
    exact Finset.sum_eq_zero fun x' _ ↦ by simp [hx.symm]

/-- The total empirical pair count over all state pairs $(x, \hat{x}) \in X \times X$ equals $T$. -/
theorem sum_empiricalPairCount [Fintype X] [DecidableEq X]
    (T : ℕ) (γ : Fin (T + 1) → X) :
    (∑ x : X, ∑ x' : X, empiricalPairCount T γ x x') = (T : ℝ) := by
  simpa using sum_mul_empiricalPairCount T (fun _ _ ↦ (1 : ℝ)) γ

/-- Normalized pairwise empirical frequency distribution
$\hat{\nu}^T_\gamma(x, \hat{x}) = \frac{1}{T} \nu^T(x, \hat{x})(\gamma)$ on $X \times X$
(Section 5.5.3). -/
def empiricalPairDist [DecidableEq X] (T : ℕ) (γ : Fin (T + 1) → X) (p : X × X) : ℝ :=
  empiricalPairCount T γ p.1 p.2 / (T : ℝ)

/-- Unfolding lemma for `empiricalPairDist`. -/
lemma empiricalPairDist_def [DecidableEq X] (T : ℕ) (γ : Fin (T + 1) → X) (p : X × X) :
    empiricalPairDist T γ p = empiricalPairCount T γ p.1 p.2 / (T : ℝ) := by rfl

/-- For every horizon $T > 0$ and trajectory $\gamma$, `empiricalPairDist T γ` is a probability
distribution on $X \times X$. -/
theorem isProbDist_empiricalPairDist [Fintype X] [DecidableEq X] {T : ℕ} (hT : 0 < T)
    (γ : Fin (T + 1) → X) :
    IsProbDist (empiricalPairDist T γ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [isProbDist_iff]
  refine ⟨fun p ↦ div_nonneg (empiricalPairCount_nonneg T γ p.1 p.2) hTpos.le, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [empiricalPairDist_def, ← Finset.sum_div]
  rw [sum_empiricalPairCount, div_self hTpos.ne']

/-- Expectation identity for `empiricalPairDist` over transition multipliers $m$. -/
theorem sum_mul_empiricalPairDist [Fintype X] [DecidableEq X] {T : ℕ} (hT : 0 < T)
    (m : Matrix X X ℝ) (γ : Fin (T + 1) → X) :
    (∑ p : X × X, m p.1 p.2 * empiricalPairDist T γ p) =
      (∑ t : Fin T, m (γ t.castSucc) (γ t.succ)) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x x' : X,
      m x x' * empiricalPairDist T γ (x, x') = (m x x' * empiricalPairCount T γ x x') / (T : ℝ) :=
    fun x x' ↦ by rw [empiricalPairDist_def, mul_div_assoc]
  simp_rw [hterm, ← Finset.sum_div, sum_mul_empiricalPairCount]

/-- The unnormalized Lagrange-tilted Markov trajectory weight
$\Gamma_{\bm{m}}(\gamma) = \pi(\gamma_0) \prod_{t=0}^{T-1} \bm{P}(\gamma_t, \gamma_{t+1})
e^{\bm{m}(\gamma_t, \gamma_{t+1})}$ (Section 5.5.3, Eq. 5.26). -/
def tiltedMarkovPathWeight (T : ℕ) (π : X → ℝ) (P m : Matrix X X ℝ)
    (γ : Fin (T + 1) → X) : ℝ :=
  π (γ 0) * ∏ t : Fin T, (P (γ t.castSucc) (γ t.succ) * Real.exp (m (γ t.castSucc) (γ t.succ)))

/-- Unfolding lemma for `tiltedMarkovPathWeight`. -/
lemma tiltedMarkovPathWeight_def (T : ℕ) (π : X → ℝ) (P m : Matrix X X ℝ)
    (γ : Fin (T + 1) → X) :
    tiltedMarkovPathWeight T π P m γ =
      π (γ 0) *
        ∏ t : Fin T, (P (γ t.castSucc) (γ t.succ) * Real.exp (m (γ t.castSucc) (γ t.succ))) := by
          rfl

/-- **Tilted Markov path ensemble equivalence** (Section 5.5.3, Eq. 5.26):
$\pi(\gamma_0) \prod_{t=0}^{T-1} \bm{P}(\gamma_t, \gamma_{t+1})
e^{\bm{m}(\gamma_t, \gamma_{t+1})} =
(\pi \times \bm{P}^T)(\gamma) \exp\left(\sum_{x, \hat{x}} \bm{m}(x, \hat{x})
\nu^T(x, \hat{x})(\gamma)\right)$ (using `Basic.lean`'s `markovPathDist`). -/
theorem tiltedMarkovPathWeight_eq_markovPathDist_mul_exp [Fintype X] [DecidableEq X]
    (T : ℕ) (π : X → ℝ) (P m : Matrix X X ℝ) (γ : Fin (T + 1) → X) :
    tiltedMarkovPathWeight T π P m γ =
      markovPathDist T π P γ *
        Real.exp (∑ x : X, ∑ x' : X, m x x' * empiricalPairCount T γ x x') := by
  rw [tiltedMarkovPathWeight_def, markovPathDist_def, Finset.prod_mul_distrib,
    sum_mul_empiricalPairCount, Real.exp_sum, mul_assoc]

/-- Logarithmic form of the tilted Markov path ensemble (Section 5.5.3, line 1079):
$$\log \Gamma_{\bm{m}}(\gamma) = \log \pi(\gamma_0) +
\sum_{t=0}^{T-1} \log \bm{P}(\gamma_t, \gamma_{t+1}) +
\sum_{x, \hat{x}} \bm{m}(x, \hat{x}) \nu^T(x, \hat{x})(\gamma).$$ -/
theorem log_tiltedMarkovPathWeight [Fintype X] [DecidableEq X]
    (T : ℕ) {π : X → ℝ} {P : Matrix X X ℝ} (m : Matrix X X ℝ) (γ : Fin (T + 1) → X)
    (hπ : 0 < π (γ 0)) (hP : ∀ t : Fin T, 0 < P (γ t.castSucc) (γ t.succ)) :
    Real.log (tiltedMarkovPathWeight T π P m γ) =
      Real.log (π (γ 0)) +
        (∑ t : Fin T, Real.log (P (γ t.castSucc) (γ t.succ))) +
        ∑ x : X, ∑ x' : X, m x x' * empiricalPairCount T γ x x' := by
  have hprod_pos : 0 < ∏ t : Fin T, P (γ t.castSucc) (γ t.succ) :=
    Finset.prod_pos fun t _ ↦ hP t
  have hM_pos : 0 < markovPathDist T π P γ := mul_pos hπ hprod_pos
  rw [tiltedMarkovPathWeight_eq_markovPathDist_mul_exp,
    Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp, markovPathDist_def,
    Real.log_mul hπ.ne' hprod_pos.ne',
    Real.log_prod (fun t _ ↦ (hP t).ne')]

private lemma empiricalPairCount_succ_split [DecidableEq X] (T : ℕ)
    (γ : Fin (T + 1) → X) (y x x' : X) :
    empiricalPairCount (T + 1) ((markovPathSplitEquiv (T + 1) X).symm (γ, y)) x x' =
      empiricalPairCount T γ x x' + (if γ (Fin.last T) = x ∧ y = x' then 1 else 0) := by
  rw [empiricalPairCount_def, empiricalPairCount_def, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    change (if Fin.lastCases y γ t.castSucc.castSucc = x ∧ Fin.lastCases y γ t.castSucc.succ = x'
        then (1 : ℝ) else 0) =
      if γ t.castSucc = x ∧ γ t.succ = x' then 1 else 0
    rw [Fin.lastCases_castSucc t.castSucc, ← Fin.castSucc_succ, Fin.lastCases_castSucc t.succ]
  · change (if Fin.lastCases y γ (Fin.last T).castSucc = x ∧
        Fin.lastCases y γ (Fin.last (T + 1)) = x' then (1 : ℝ) else 0) =
      if γ (Fin.last T) = x ∧ y = x' then 1 else 0
    rw [Fin.lastCases_castSucc (Fin.last T), Fin.lastCases_last]

/-- Expected pairwise transition counts under a stationary Markov trajectory ensemble
$\rho \times \bm{Q}^T$ satisfy
$\mathbb{E}_{\rho \times \bm{Q}^T}[\nu^T(x, \hat{x})] = T \cdot \rho(x) \bm{Q}(x, \hat{x})$
(Section 5.5.3, line 1055). -/
theorem sum_markovPathDist_mul_empiricalPairCount [Fintype X] [DecidableEq X] (T : ℕ)
    {ρ : X → ℝ} {Q : Matrix X X ℝ} (hQ : IsStochasticMatrix Q)
    (hstat : outputMarginal ρ Q = ρ) (x x' : X) :
    (∑ γ : Fin (T + 1) → X, markovPathDist T ρ Q γ * empiricalPairCount T γ x x') =
      (T : ℝ) * pathEnsemble ρ Q (x, x') := by
  induction T with
  | zero =>
    have hzero : ∀ γ : Fin 1 → X, empiricalPairCount 0 γ x x' = 0 := fun γ ↦ by
      simp [empiricalPairCount_def]
    simp [hzero]
  | succ T ih =>
    rw [← Equiv.sum_comp (markovPathSplitEquiv (T + 1) X).symm
      (fun γ ↦ markovPathDist (T + 1) ρ Q γ * empiricalPairCount (T + 1) γ x x'),
      Fintype.sum_prod_type]
    have hrow : ∀ γ : Fin (T + 1) → X,
        (∑ y : X,
          markovPathDist (T + 1) ρ Q ((markovPathSplitEquiv (T + 1) X).symm (γ, y)) *
            empiricalPairCount (T + 1) ((markovPathSplitEquiv (T + 1) X).symm (γ, y)) x x') =
          markovPathDist T ρ Q γ * empiricalPairCount T γ x x' +
            markovPathDist T ρ Q γ * (if γ (Fin.last T) = x then Q x x' else 0) := fun γ ↦ by
      simp_rw [markovPathDist_succ_split, empiricalPairCount_succ_split, mul_add,
        Finset.sum_add_distrib]
      have h1 :
          (∑ y : X, markovPathDist T ρ Q γ * Q (γ (Fin.last T)) y * empiricalPairCount T γ x x') =
            markovPathDist T ρ Q γ * empiricalPairCount T γ x x' := by
        have hpt : ∀ y : X,
            markovPathDist T ρ Q γ * Q (γ (Fin.last T)) y * empiricalPairCount T γ x x' =
              (markovPathDist T ρ Q γ * empiricalPairCount T γ x x') * Q (γ (Fin.last T)) y :=
          fun y ↦ by ring
        simp_rw [hpt, ← Finset.mul_sum, hQ.row_sum, mul_one]
      have h2 :
          (∑ y : X,
            markovPathDist T ρ Q γ * Q (γ (Fin.last T)) y *
              (if γ (Fin.last T) = x ∧ y = x' then (1 : ℝ) else 0)) =
            markovPathDist T ρ Q γ * (if γ (Fin.last T) = x then Q x x' else 0) := by
        by_cases hx : γ (Fin.last T) = x
        · rw [Fintype.sum_eq_single x' (fun y hy ↦ by
              split_ifs with h
              · exact absurd h.2 hy
              · exact mul_zero _)]
          split_ifs with h1
          · rw [mul_one, hx]
          · exact absurd ⟨hx, rfl⟩ h1
        · rw [Finset.sum_eq_zero (fun y _ ↦ by
              split_ifs with h
              · exact absurd h.1 hx
              · exact mul_zero _)]
          split_ifs
          rw [mul_zero]
      rw [h1, h2]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ih,
      sum_markovPathDist_mul_last T hstat (fun z : X ↦ if z = x then Q x x' else 0)]
    have hlast : (∑ z : X, ρ z * (if z = x then Q x x' else 0)) = pathEnsemble ρ Q (x, x') := by
      rw [Fintype.sum_eq_single x (fun z hz ↦ by simp [hz])]
      simp [pathEnsemble_apply]
    rw [hlast, Nat.cast_add, Nat.cast_one]
    ring

/-- The Large Deviations Principle (LDP) information / rate functional
$$\psi_{\mathrm{ldp}}(\rho, \pi, \nu, \bm{P}, T) =
\mathcal{D}(\rho \parallel \pi) + T \cdot \mathcal{D}(\nu \parallel \rho \times \bm{P})$$. -/
def ldpInfo [Fintype X] (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) : ℝ :=
  discreteKLDiv ρ π + (T : ℝ) * discreteKLDiv ν (pathEnsemble ρ P)

/-- Unfolding lemma for `ldpInfo`. -/
lemma ldpInfo_def [Fintype X] (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) :
    ldpInfo ρ π ν P T =
      discreteKLDiv ρ π + (T : ℝ) * discreteKLDiv ν (pathEnsemble ρ P) := by rfl

/-- Nonnegativity of `ldpInfo` whenever $\rho, \pi, \nu$ are probability distributions and
$\bm{P}$ is row-stochastic with $\rho \ll \pi$ and $\nu \ll \rho \times \bm{P}$
(underlying the rate-function sign identity in `5_IIT_FEP.tex:1116-1125`). -/
theorem ldpInfo_nonneg [Fintype X] {ρ π : X → ℝ} {ν : X × X → ℝ} {P : Matrix X X ℝ} (T : ℕ)
    (hρ : IsProbDist ρ) (hπ : IsProbDist π) (hν : IsProbDist ν) (hP : IsStochasticMatrix P)
    (hπ_supp : ∀ x, π x = 0 → ρ x = 0)
    (hP_supp : ∀ p, pathEnsemble ρ P p = 0 → ν p = 0) :
    0 ≤ ldpInfo ρ π ν P T := by
  have h1 : 0 ≤ discreteKLDiv ρ π :=
    discreteKLDiv_nonneg hρ.nonneg hπ.nonneg hρ.sum_eq_one hπ.sum_eq_one hπ_supp
  have hens := isProbDist_pathEnsemble hρ hP
  have h2 : 0 ≤ discreteKLDiv ν (pathEnsemble ρ P) :=
    discreteKLDiv_nonneg hν.nonneg hens.nonneg hν.sum_eq_one hens.sum_eq_one hP_supp
  rw [ldpInfo_def]
  positivity

/-- **Stationary Markov trajectory KL divergence chain rule** (Section 5.5.3):
for any row-stochastic stationary empirical transition matrix $\bm{Q}$ with
$\nu = \rho \times \bm{Q}$, $\rho \bm{Q} = \rho$, nonnegative $\rho, \pi, \bm{P}$, and
absolute continuity $\rho \ll \pi$ and $\bm{Q} \ll \bm{P}$, the $T$-step trajectory KL divergence
$\mathcal{D}(\rho \times \bm{Q}^T \parallel \pi \times \bm{P}^T)$ equals
$$\mathcal{D}(\rho \parallel \pi) + T \cdot \mathcal{D}(\rho \times \bm{Q} \parallel
\rho \times \bm{P}) = \psi_{\mathrm{ldp}}(\rho, \pi, \rho \times \bm{Q}, \bm{P}, T).$$ -/
theorem discreteKLDiv_markovPathDist_eq_ldpInfo [Fintype X] (T : ℕ)
    {ρ π : X → ℝ} {Q P : Matrix X X ℝ}
    (hQ : IsStochasticMatrix Q)
    (hρ : ∀ x, 0 ≤ ρ x) (hπ : ∀ x, 0 ≤ π x) (hP : ∀ x y, 0 ≤ P x y)
    (hstat : outputMarginal ρ Q = ρ)
    (hπ_supp : ∀ x, π x = 0 → ρ x = 0)
    (hP_supp : ∀ x y, P x y = 0 → Q x y = 0) :
    discreteKLDiv (markovPathDist T ρ Q) (markovPathDist T π P) =
      ldpInfo ρ π (pathEnsemble ρ Q) P T := by
  have hpath_supp : ∀ (t : ℕ) (γ : Fin (t + 1) → X),
      markovPathDist t π P γ = 0 → markovPathDist t ρ Q γ = 0 := by
    intro t
    induction t with
    | zero =>
      intro γ h0
      simp only [markovPathDist_def, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0 ⊢
      exact hπ_supp (γ 0) h0
    | succ t ih =>
      intro γ h0
      let γ_init : Fin (t + 1) → X := fun i ↦ γ i.castSucc
      let y : X := γ (Fin.last (t + 1))
      have hsplit : γ = (markovPathSplitEquiv (t + 1) X).symm (γ_init, y) :=
        ((markovPathSplitEquiv (t + 1) X).symm_apply_apply γ).symm
      rw [hsplit, markovPathDist_succ_split] at h0 ⊢
      rcases mul_eq_zero.mp h0 with hinit | hstep
      · rw [ih γ_init hinit, zero_mul]
      · rw [hP_supp _ _ hstep, mul_zero]
  have hpair_kl :
      (∑ x : X, ρ x * ∑ y : X, Q x y * Real.log (Q x y / P x y)) =
        discreteKLDiv (pathEnsemble ρ Q) (pathEnsemble ρ P) := by
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hρx : ρ x = 0
    · simp [pathEnsemble_apply, hρx]
    · simp only [pathEnsemble_apply]
      rw [mul_div_mul_left _ _ hρx, mul_assoc]
  rw [ldpInfo_def]
  induction T with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
    simpa [markovPathDist_def] using
      Equiv.sum_comp (Equiv.funUnique (Fin 1) X) (fun x ↦ ρ x * Real.log (ρ x / π x))
  | succ T ih =>
    rw [discreteKLDiv_eq_sum,
      ← Equiv.sum_comp (markovPathSplitEquiv (T + 1) X).symm
        (fun γ ↦ markovPathDist (T + 1) ρ Q γ *
          Real.log (markovPathDist (T + 1) ρ Q γ / markovPathDist (T + 1) π P γ)),
      Fintype.sum_prod_type]
    simp_rw [markovPathDist_succ_split]
    have hrow : ∀ γ : Fin (T + 1) → X,
        (∑ y : X, (markovPathDist T ρ Q γ * Q (γ (Fin.last T)) y) *
          Real.log ((markovPathDist T ρ Q γ * Q (γ (Fin.last T)) y) /
            (markovPathDist T π P γ * P (γ (Fin.last T)) y))) =
        markovPathDist T ρ Q γ * Real.log (markovPathDist T ρ Q γ / markovPathDist T π P γ) +
          markovPathDist T ρ Q γ *
            (∑ y : X, Q (γ (Fin.last T)) y *
              Real.log (Q (γ (Fin.last T)) y / P (γ (Fin.last T)) y)) := fun γ ↦ by
      by_cases hM : markovPathDist T ρ Q γ = 0
      · simp [hM]
      · have hM_π : markovPathDist T π P γ ≠ 0 := mt (hpath_supp T γ) hM
        have hM_nn : 0 ≤ markovPathDist T ρ Q γ :=
          mul_nonneg (hρ (γ 0)) (Finset.prod_nonneg fun _ _ ↦ hQ.nonneg _ _)
        have hM_π_nn : 0 ≤ markovPathDist T π P γ :=
          mul_nonneg (hπ (γ 0)) (Finset.prod_nonneg fun _ _ ↦ hP _ _)
        have hM_pos : 0 < markovPathDist T ρ Q γ := lt_of_le_of_ne hM_nn (Ne.symm hM)
        have hM_π_pos : 0 < markovPathDist T π P γ := lt_of_le_of_ne hM_π_nn (Ne.symm hM_π)
        have hM_div_pos : 0 < markovPathDist T ρ Q γ / markovPathDist T π P γ :=
          div_pos hM_pos hM_π_pos
        have hterm : ∀ y : X,
            (markovPathDist T ρ Q γ * Q (γ (Fin.last T)) y) *
              Real.log ((markovPathDist T ρ Q γ * Q (γ (Fin.last T)) y) /
                (markovPathDist T π P γ * P (γ (Fin.last T)) y)) =
            (markovPathDist T ρ Q γ *
              Real.log (markovPathDist T ρ Q γ / markovPathDist T π P γ)) *
                Q (γ (Fin.last T)) y +
              markovPathDist T ρ Q γ *
                (Q (γ (Fin.last T)) y *
                  Real.log (Q (γ (Fin.last T)) y / P (γ (Fin.last T)) y)) := fun y ↦ by
          by_cases hQy : Q (γ (Fin.last T)) y = 0
          · simp [hQy]
          · have hPy : P (γ (Fin.last T)) y ≠ 0 := mt (hP_supp (γ (Fin.last T)) y) hQy
            have hQy_pos : 0 < Q (γ (Fin.last T)) y :=
              lt_of_le_of_ne (hQ.nonneg _ _) (Ne.symm hQy)
            have hPy_pos : 0 < P (γ (Fin.last T)) y := lt_of_le_of_ne (hP _ _) (Ne.symm hPy)
            have hQP_div_pos : 0 < Q (γ (Fin.last T)) y / P (γ (Fin.last T)) y :=
              div_pos hQy_pos hPy_pos
            rw [mul_div_mul_comm, Real.log_mul hM_div_pos.ne' hQP_div_pos.ne']
            ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hQ.row_sum (γ (Fin.last T)), mul_one,
          ← Finset.mul_sum]
    simp_rw [hrow]
    have hstep :
        (∑ x : Fin (T + 1) → X,
          markovPathDist T ρ Q x *
            ∑ y : X,
              Q (x (Fin.last T)) y * Real.log (Q (x (Fin.last T)) y / P (x (Fin.last T)) y)) =
        ∑ x : X, ρ x * ∑ y : X, Q x y * Real.log (Q x y / P x y) :=
      sum_markovPathDist_mul_last T hstat
        (fun x ↦ ∑ y : X, Q x y * Real.log (Q x y / P x y))
    rw [Finset.sum_add_distrib, ← discreteKLDiv_eq_sum, ih, hstep, hpair_kl, Nat.cast_add,
      Nat.cast_one]
    ring

/-- **Constrained finite-$T$ MaxCal trajectory decomposition** (Section 5.5.3, line 1092):
for any trajectory probability distribution $\Gamma$ matching initial marginal
`timeMarginal T Γ 0 = ρ` and expected empirical pair counts
$\mathbb{E}_\Gamma[\nu^T(x, \hat{x})] = T \cdot \rho(x) \bm{Q}(x, \hat{x})$, with nonnegative
$\rho, \pi, \bm{Q}, \bm{P}$ and $\rho \ll \pi$, $\bm{Q} \ll \bm{P}$,
$$\mathcal{D}(\Gamma \parallel \pi \times \bm{P}^T) =
\mathcal{D}(\Gamma \parallel \rho \times \bm{Q}^T) +
\psi_{\mathrm{ldp}}(\rho, \pi, \rho \times \bm{Q}, \bm{P}, T).$$ -/
theorem discreteKLDiv_eq_add_ldpInfo_of_constraints [Fintype X] [DecidableEq X] (T : ℕ)
    {Γ : (Fin (T + 1) → X) → ℝ} {ρ π : X → ℝ} {Q P : Matrix X X ℝ}
    (hΓ : IsProbDist Γ) (h_init : timeMarginal T Γ 0 = ρ)
    (h_pair : ∀ x y : X,
      (∑ γ : Fin (T + 1) → X, Γ γ * empiricalPairCount T γ x y) =
        (T : ℝ) * pathEnsemble ρ Q (x, y))
    (hρ : ∀ x, 0 ≤ ρ x) (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (hP : ∀ x y, 0 ≤ P x y)
    (hπ_supp : ∀ x, π x = 0 → ρ x = 0) (hP_supp : ∀ x y, P x y = 0 → Q x y = 0) :
    discreteKLDiv Γ (markovPathDist T π P) =
      discreteKLDiv Γ (markovPathDist T ρ Q) + ldpInfo ρ π (pathEnsemble ρ Q) P T := by
  have hM_supp : ∀ γ : Fin (T + 1) → X, markovPathDist T ρ Q γ = 0 → Γ γ = 0 := by
    intro γ h0
    rw [markovPathDist_def] at h0
    rcases mul_eq_zero.mp h0 with hρ0 | hprod0
    · have hsum0 : timeMarginal T Γ 0 (γ 0) = 0 := by rw [h_init, hρ0]
      rw [timeMarginal_def, Finset.sum_eq_zero_iff_of_nonneg fun γ' _ ↦ by
        split_ifs <;> [exact hΓ.nonneg γ'; exact le_rfl]] at hsum0
      simpa using hsum0 γ (Finset.mem_univ γ)
    · rw [Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨t, _, ht0⟩ := hprod0
      have hpair0 := h_pair (γ t.castSucc) (γ t.succ)
      rw [pathEnsemble_apply, ht0, mul_zero, mul_zero] at hpair0
      have hterm_nn : ∀ γ' : Fin (T + 1) → X,
          0 ≤ Γ γ' * empiricalPairCount T γ' (γ t.castSucc) (γ t.succ) := fun γ' ↦
        mul_nonneg (hΓ.nonneg γ') (empiricalPairCount_nonneg T γ' _ _)
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ ↦ hterm_nn γ').mp hpair0
        γ (Finset.mem_univ γ)
      have hge1 := one_le_empiricalPairCount_step T γ t
      rcases mul_eq_zero.mp hzero with hΓ0 | hcnt0
      · exact hΓ0
      · linarith
  have hP_path_supp : ∀ γ : Fin (T + 1) → X,
      markovPathDist T π P γ = 0 → markovPathDist T ρ Q γ = 0 := by
    intro γ h0
    rw [markovPathDist_def] at h0 ⊢
    rcases mul_eq_zero.mp h0 with hπ0 | hprod0
    · rw [hπ_supp (γ 0) hπ0, zero_mul]
    · rw [Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨t, ht, ht0⟩ := hprod0
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero ht (hP_supp _ _ ht0))
  have hlog_split : ∀ γ : Fin (T + 1) → X,
      Γ γ * Real.log (Γ γ / markovPathDist T π P γ) =
        Γ γ * Real.log (Γ γ / markovPathDist T ρ Q γ) +
          Γ γ * Real.log (ρ (γ 0) / π (γ 0)) +
          Γ γ * ∑ t : Fin T, Real.log (Q (γ t.castSucc) (γ t.succ) /
            P (γ t.castSucc) (γ t.succ)) := fun γ ↦ by
    by_cases hΓ0 : Γ γ = 0
    · simp [hΓ0]
    · have hM_ne : markovPathDist T ρ Q γ ≠ 0 := mt (hM_supp γ) hΓ0
      have hP_ne : markovPathDist T π P γ ≠ 0 := mt (fun h ↦ hM_supp γ (hP_path_supp γ h)) hΓ0
      have hρ_ne : ρ (γ 0) ≠ 0 := fun h ↦ hM_ne (by simp [markovPathDist_def, h])
      have hπ_ne : π (γ 0) ≠ 0 := mt (hπ_supp (γ 0)) hρ_ne
      have hQ_ne : ∀ t ∈ (Finset.univ : Finset (Fin T)), Q (γ t.castSucc) (γ t.succ) ≠ 0 :=
        fun t ht hq ↦ hM_ne (by
          rw [markovPathDist_def, Finset.prod_eq_zero ht hq, mul_zero])
      have hPt_ne : ∀ t ∈ (Finset.univ : Finset (Fin T)), P (γ t.castSucc) (γ t.succ) ≠ 0 :=
        fun t ht ↦ mt (hP_supp _ _) (hQ_ne t ht)
      have hΓ_pos : 0 < Γ γ := lt_of_le_of_ne (hΓ.nonneg γ) (Ne.symm hΓ0)
      have hM_pos : 0 < markovPathDist T ρ Q γ := lt_of_le_of_ne
        (mul_nonneg (hρ (γ 0)) (Finset.prod_nonneg fun _ _ ↦ hQ _ _)) (Ne.symm hM_ne)
      have hP_pos : 0 < markovPathDist T π P γ := lt_of_le_of_ne
        (mul_nonneg (hπ (γ 0)) (Finset.prod_nonneg fun _ _ ↦ hP _ _)) (Ne.symm hP_ne)
      have hρ_pos : 0 < ρ (γ 0) := lt_of_le_of_ne (hρ (γ 0)) (Ne.symm hρ_ne)
      have hπ_pos : 0 < π (γ 0) := lt_of_le_of_ne (hπ (γ 0)) (Ne.symm hπ_ne)
      have hQ_pos : ∀ t ∈ (Finset.univ : Finset (Fin T)), 0 < Q (γ t.castSucc) (γ t.succ) :=
        fun t ht ↦ lt_of_le_of_ne (hQ _ _) (Ne.symm (hQ_ne t ht))
      have hPt_pos : ∀ t ∈ (Finset.univ : Finset (Fin T)), 0 < P (γ t.castSucc) (γ t.succ) :=
        fun t ht ↦ lt_of_le_of_ne (hP _ _) (Ne.symm (hPt_ne t ht))
      have hratio :
          markovPathDist T ρ Q γ / markovPathDist T π P γ =
            (ρ (γ 0) / π (γ 0)) *
              ∏ t : Fin T, (Q (γ t.castSucc) (γ t.succ) / P (γ t.castSucc) (γ t.succ)) := by
        rw [markovPathDist_def, markovPathDist_def, mul_div_mul_comm, Finset.prod_div_distrib]
      have hdiv_pos : 0 < Γ γ / markovPathDist T ρ Q γ := div_pos hΓ_pos hM_pos
      have hM_div_pos : 0 < markovPathDist T ρ Q γ / markovPathDist T π P γ :=
        div_pos hM_pos hP_pos
      have hρπ_pos : 0 < ρ (γ 0) / π (γ 0) := div_pos hρ_pos hπ_pos
      have hQP_pos : ∀ t ∈ (Finset.univ : Finset (Fin T)),
          0 < Q (γ t.castSucc) (γ t.succ) / P (γ t.castSucc) (γ t.succ) :=
        fun t ht ↦ div_pos (hQ_pos t ht) (hPt_pos t ht)
      have hprod_pos :
          0 < ∏ t : Fin T, (Q (γ t.castSucc) (γ t.succ) / P (γ t.castSucc) (γ t.succ)) :=
        Finset.prod_pos hQP_pos
      rw [show Γ γ / markovPathDist T π P γ =
          (Γ γ / markovPathDist T ρ Q γ) * (markovPathDist T ρ Q γ / markovPathDist T π P γ) by
            field_simp [hM_pos.ne'],
        Real.log_mul hdiv_pos.ne' hM_div_pos.ne', hratio,
        Real.log_mul hρπ_pos.ne' hprod_pos.ne',
        Real.log_prod fun t ht ↦ (hQP_pos t ht).ne']
      ring
  have h1 :
      (∑ γ : Fin (T + 1) → X, Γ γ * Real.log (ρ (γ 0) / π (γ 0))) = discreteKLDiv ρ π := by
    rw [discreteKLDiv_eq_sum]
    have hsplit_init :
        (∑ γ : Fin (T + 1) → X, Γ γ * Real.log (ρ (γ 0) / π (γ 0))) =
          ∑ x : X, ∑ γ : Fin (T + 1) → X,
            (if γ 0 = x then Γ γ else 0) * Real.log (ρ x / π x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Fintype.sum_eq_single (γ 0) (fun x hx ↦ by simp [Ne.symm hx])]
      simp
    rw [hsplit_init]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, ← timeMarginal_def, h_init]
  have h2 :
      (∑ γ : Fin (T + 1) → X, Γ γ *
        ∑ t : Fin T, Real.log (Q (γ t.castSucc) (γ t.succ) / P (γ t.castSucc) (γ t.succ))) =
        (T : ℝ) * discreteKLDiv (pathEnsemble ρ Q) (pathEnsemble ρ P) := by
    let m : Matrix X X ℝ := fun x y ↦ Real.log (Q x y / P x y)
    have hpt : ∀ γ : Fin (T + 1) → X,
        Γ γ * ∑ t : Fin T, m (γ t.castSucc) (γ t.succ) =
          ∑ x : X, ∑ y : X, m x y * (Γ γ * empiricalPairCount T γ x y) := fun γ ↦ by
      rw [← sum_mul_empiricalPairCount T m γ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    change (∑ γ : Fin (T + 1) → X, Γ γ * ∑ t : Fin T, m (γ t.castSucc) (γ t.succ)) = _
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hinner :
        (∑ x : X, ∑ γ : Fin (T + 1) → X, ∑ y : X, m x y * (Γ γ * empiricalPairCount T γ x y)) =
          ∑ x : X, ∑ y : X, m x y * ((T : ℝ) * pathEnsemble ρ Q (x, y)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum, h_pair x y]
    rw [hinner, discreteKLDiv_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hρx : ρ x = 0
    · simp [pathEnsemble_apply, hρx]
    · simp only [m, pathEnsemble_apply]
      rw [mul_div_mul_left _ _ hρx]
      ring
  rw [discreteKLDiv_eq_sum]
  simp_rw [hlog_split]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← discreteKLDiv_eq_sum, h1, h2, ldpInfo_def,
    add_assoc]

/-- **Constrained MaxCal trajectory optimality theorem** (Section 5.5.3, line 1092):
over all trajectory probability distributions $\Gamma$ on $\mathrm{Fin}(T + 1) \to X$ matching
initial distribution $\rho$ and expected empirical pair counts
$\mathbb{E}_\Gamma[\nu^T(x, \hat{x})] = T \cdot \rho(x) \bm{Q}(x, \hat{x})$, for nonnegative
$\pi, \bm{P}$ with $\rho \ll \pi$ and $\bm{Q} \ll \bm{P}$, the Markov trajectory ensemble
$\rho \times \bm{Q}^T$ uniquely maximizes path caliber relative to $\pi \times \bm{P}^T$:
$$\mathcal{C}[\Gamma, \pi \times \bm{P}^T] \le
\mathcal{C}[\rho \times \bm{Q}^T, \pi \times \bm{P}^T] =
-\psi_{\mathrm{ldp}}(\rho, \pi, \rho \times \bm{Q}, \bm{P}, T),$$
with equality if and only if $\Gamma = \rho \times \bm{Q}^T$. Moreover, when $\rho \bm{Q} = \rho$,
`markovPathDist T ρ Q` itself satisfies both constraints. -/
theorem pathCaliber_le_markovPathDist_of_constraints [Fintype X] [DecidableEq X] (T : ℕ)
    {Γ : (Fin (T + 1) → X) → ℝ} {ρ π : X → ℝ} {Q P : Matrix X X ℝ}
    (hΓ : IsProbDist Γ) (hρ : IsProbDist ρ) (hQ : IsStochasticMatrix Q)
    (hπ : ∀ x, 0 ≤ π x) (hP : ∀ x y, 0 ≤ P x y)
    (hstat : outputMarginal ρ Q = ρ) (h_init : timeMarginal T Γ 0 = ρ)
    (h_pair : ∀ x y : X,
      (∑ γ : Fin (T + 1) → X, Γ γ * empiricalPairCount T γ x y) =
        (T : ℝ) * pathEnsemble ρ Q (x, y))
    (hπ_supp : ∀ x, π x = 0 → ρ x = 0) (hP_supp : ∀ x y, P x y = 0 → Q x y = 0) :
    pathCaliber Γ (markovPathDist T π P) ≤
        pathCaliber (markovPathDist T ρ Q) (markovPathDist T π P) ∧
      (pathCaliber Γ (markovPathDist T π P) =
        pathCaliber (markovPathDist T ρ Q) (markovPathDist T π P) ↔
        Γ = markovPathDist T ρ Q) := by
  have hM := isProbDist_markovPathDist T hρ hQ
  have hdecomp := discreteKLDiv_eq_add_ldpInfo_of_constraints T hΓ h_init h_pair
    hρ.nonneg hπ hQ.nonneg hP hπ_supp hP_supp
  have hval := discreteKLDiv_markovPathDist_eq_ldpInfo T hQ hρ.nonneg hπ hP hstat hπ_supp hP_supp
  have hM_supp : ∀ γ : Fin (T + 1) → X, markovPathDist T ρ Q γ = 0 → Γ γ = 0 := by
    intro γ hγ0
    rw [markovPathDist_def] at hγ0
    rcases mul_eq_zero.mp hγ0 with hρ0 | hprod0
    · have hsum0 : timeMarginal T Γ 0 (γ 0) = 0 := by rw [h_init, hρ0]
      rw [timeMarginal_def, Finset.sum_eq_zero_iff_of_nonneg fun γ' _ ↦ by
        split_ifs <;> [exact hΓ.nonneg γ'; exact le_rfl]] at hsum0
      simpa using hsum0 γ (Finset.mem_univ γ)
    · rw [Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨t, _, ht0⟩ := hprod0
      have hpair0 := h_pair (γ t.castSucc) (γ t.succ)
      rw [pathEnsemble_apply, ht0, mul_zero, mul_zero] at hpair0
      have hterm_nn : ∀ γ' : Fin (T + 1) → X,
          0 ≤ Γ γ' * empiricalPairCount T γ' (γ t.castSucc) (γ t.succ) := fun γ' ↦
        mul_nonneg (hΓ.nonneg γ') (empiricalPairCount_nonneg T γ' _ _)
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ ↦ hterm_nn γ').mp hpair0
        γ (Finset.mem_univ γ)
      have hge1 := one_le_empiricalPairCount_step T γ t
      rcases mul_eq_zero.mp hzero with hΓ0 | hcnt0
      · exact hΓ0
      · linarith
  have hkl_nn : 0 ≤ discreteKLDiv Γ (markovPathDist T ρ Q) :=
    discreteKLDiv_nonneg hΓ.nonneg hM.nonneg hΓ.sum_eq_one hM.sum_eq_one hM_supp
  rw [pathCaliber_def, pathCaliber_def, hdecomp, hval]
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩⟩
  have hkl0 : discreteKLDiv Γ (markovPathDist T ρ Q) = 0 := by linarith
  let q := markovPathDist T ρ Q
  have hterm_nn : ∀ γ : Fin (T + 1) → X, 0 ≤ Γ γ * Real.log (Γ γ / q γ) - (Γ γ - q γ) :=
    fun γ ↦ by
      by_cases hΓ0 : Γ γ = 0
      · simp only [hΓ0, zero_mul, zero_sub, sub_neg_eq_add, zero_add]
        exact hM.nonneg γ
      · have hq0 : q γ ≠ 0 := mt (hM_supp γ) hΓ0
        have hΓpos : 0 < Γ γ := lt_of_le_of_ne (hΓ.nonneg γ) (Ne.symm hΓ0)
        have hqpos : 0 < q γ := lt_of_le_of_ne (hM.nonneg γ) (Ne.symm hq0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hΓpos)
        rw [show Real.log (q γ / Γ γ) = -Real.log (Γ γ / q γ) by rw [← inv_div, Real.log_inv]]
          at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hΓpos.le
        have hdiv : Γ γ * (q γ / Γ γ - 1) = q γ - Γ γ := by field_simp [hΓpos.ne']
        linarith
  have hsum0 : ∑ γ : Fin (T + 1) → X, (Γ γ * Real.log (Γ γ / q γ) - (Γ γ - q γ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, hkl0,
      hΓ.sum_eq_one, hM.sum_eq_one, sub_self, sub_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun γ _ ↦ hterm_nn γ).mp hsum0
  ext γ
  have hγ := hall γ (Finset.mem_univ γ)
  by_cases hΓ0 : Γ γ = 0
  · simp [hΓ0] at hγ
    linarith [hM.nonneg γ]
  · have hq0 : q γ ≠ 0 := mt (hM_supp γ) hΓ0
    have hΓpos : 0 < Γ γ := lt_of_le_of_ne (hΓ.nonneg γ) (Ne.symm hΓ0)
    have hqpos : 0 < q γ := lt_of_le_of_ne (hM.nonneg γ) (Ne.symm hq0)
    have hlog_eq : Real.log (q γ / Γ γ) = q γ / Γ γ - 1 := by
      rw [show Real.log (q γ / Γ γ) = -Real.log (Γ γ / q γ) by rw [← inv_div, Real.log_inv]]
      have hdiv : Γ γ * (q γ / Γ γ - 1) = q γ - Γ γ := by field_simp [hΓpos.ne']
      nlinarith
    have hrat : q γ / Γ γ = 1 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
      have hexp : Real.exp (q γ / Γ γ - 1) = q γ / Γ γ := by
        rw [← hlog_eq, Real.exp_log (div_pos hqpos hΓpos)]
      linarith
    exact ((div_eq_one_iff_eq hΓpos.ne').mp hrat).symm

/-- **Finite-$T$ trajectory log-probability / empirical pair likelihood identity**
(`5_IIT_FEP.tex:1116-1125`): for $T > 0$ and a trajectory $\gamma$ with positive transitions,
$$-\log (\pi \times \bm{P}^T)(\gamma) = -\log \pi(\gamma_0) -
T \sum_{(x, \hat{x}) \in X \times X} \hat{\nu}^T_\gamma(x, \hat{x}) \log \bm{P}(x, \hat{x}).$$
Compare with `Errata.lean`, where `5_IIT_FEP.tex:1116-1125` writes $\psi_{\mathrm{ldp}} \approx
+\log \mathbb{P}$ instead of $-\log \mathbb{P}$. -/
theorem neg_log_markovPathDist_eq_empiricalPairDist [Fintype X] [DecidableEq X]
    {T : ℕ} (hT : 0 < T) {π : X → ℝ} {P : Matrix X X ℝ} (γ : Fin (T + 1) → X)
    (hπ : 0 < π (γ 0)) (hP : ∀ t : Fin T, 0 < P (γ t.castSucc) (γ t.succ)) :
    -Real.log (markovPathDist T π P γ) =
      -Real.log (π (γ 0)) -
        (T : ℝ) * ∑ p : X × X, empiricalPairDist T γ p * Real.log (P p.1 p.2) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hprod_pos : 0 < ∏ t : Fin T, P (γ t.castSucc) (γ t.succ) :=
    Finset.prod_pos fun t _ ↦ hP t
  have hsum :
      (∑ p : X × X, empiricalPairDist T γ p * Real.log (P p.1 p.2)) =
        (∑ t : Fin T, Real.log (P (γ t.castSucc) (γ t.succ))) / (T : ℝ) := by
    have hcomm :
        (∑ p : X × X, empiricalPairDist T γ p * Real.log (P p.1 p.2)) =
          ∑ p : X × X, Real.log (P p.1 p.2) * empiricalPairDist T γ p :=
      Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [hcomm, sum_mul_empiricalPairDist hT (fun x y ↦ Real.log (P x y)) γ]
  rw [markovPathDist_def, Real.log_mul hπ.ne' hprod_pos.ne',
    Real.log_prod fun t _ ↦ (hP t).ne', hsum, mul_div_cancel₀ _ hTpos.ne']
  ring

end PathCaliberAndLDP

/-! ### 3. LDP Variational Free Energy, Regularization, and Partition Differences -/

section LDPVariationalFreeEnergy

variable {X X_y X_z L L_y L_z B B_y B_z : Type*}

/-- The L2-regularization penalty
$\frac{1}{2}\epsilon_\lambda^\top \Sigma_\lambda^{-1} \epsilon_\lambda +
\frac{1}{2}\epsilon_b^\top \Sigma_b^{-1} \epsilon_b$ on synaptic weight and bias deviations
(Sections 5.5.4–5.5.5). -/
def ldpRegularizer [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (S_w : Matrix L L ℝ) (S_b : Matrix B B ℝ) (ε_w : L → ℝ) (ε_b : B → ℝ) : ℝ :=
  (1 / 2) * gaussianPrecisionQuadForm S_w ε_w + (1 / 2) * gaussianPrecisionQuadForm S_b ε_b

/-- Unfolding lemma for `ldpRegularizer`. -/
lemma ldpRegularizer_def [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (S_w : Matrix L L ℝ) (S_b : Matrix B B ℝ) (ε_w : L → ℝ) (ε_b : B → ℝ) :
    ldpRegularizer S_w S_b ε_w ε_b =
      (1 / 2) * gaussianPrecisionQuadForm S_w ε_w +
        (1 / 2) * gaussianPrecisionQuadForm S_b ε_b := by rfl

/-- Exact Gaussian Large Deviations Variational Free Energy
$-\log\bigl(\mathcal{N}(\bm{\Lambda}; \bar{\bm{\Lambda}}, \Sigma_\lambda)
\mathcal{N}(\bm{b}; \bar{\bm{b}}, \Sigma_b)\bigr) + \psi_{\mathrm{ldp}}(\nu)$
(`5_IIT_FEP.tex:1161-1173`), derived directly from `multivariateGaussianPDF`. -/
def ldpVFEGaussian [Fintype X] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (S_w : Matrix L L ℝ) (S_b : Matrix B B ℝ) (ε_w : L → ℝ) (ε_b : B → ℝ)
    (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) : ℝ :=
  -Real.log (multivariateGaussianPDF 0 S_w ε_w * multivariateGaussianPDF 0 S_b ε_b) +
    ldpInfo ρ π ν P T

/-- Unfolding lemma for `ldpVFEGaussian`. -/
lemma ldpVFEGaussian_def [Fintype X] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (S_w : Matrix L L ℝ) (S_b : Matrix B B ℝ) (ε_w : L → ℝ) (ε_b : B → ℝ)
    (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) :
    ldpVFEGaussian S_w S_b ε_w ε_b ρ π ν P T =
      -Real.log (multivariateGaussianPDF 0 S_w ε_w * multivariateGaussianPDF 0 S_b ε_b) +
        ldpInfo ρ π ν P T := by rfl

/-- Exact decomposition of `ldpVFEGaussian` into `ldpRegularizer`, `ldpInfo`, and the exact
Gaussian normalization constant under positive-definite covariances $\Sigma_\lambda, \Sigma_b
\succ 0$. -/
theorem ldpVFEGaussian_eq [Fintype X] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    {S_w : Matrix L L ℝ} {S_b : Matrix B B ℝ} (hS_w : S_w.PosDef) (hS_b : S_b.PosDef)
    (ε_w : L → ℝ) (ε_b : B → ℝ) (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) :
    ldpVFEGaussian S_w S_b ε_w ε_b ρ π ν P T =
      ldpRegularizer S_w S_b ε_w ε_b +
        ldpInfo ρ π ν P T +
        ((((Fintype.card L : ℝ) + (Fintype.card B : ℝ)) / 2) * Real.log (2 * Real.pi) +
          (1 / 2) * Real.log (S_w.det * S_b.det)) := by
  have hw_pos := multivariateGaussianPDF_pos 0 hS_w ε_w
  have hb_pos := multivariateGaussianPDF_pos 0 hS_b ε_b
  rw [ldpVFEGaussian_def, Real.log_mul hw_pos.ne' hb_pos.ne', neg_add, ← gaussianLayerNLL_def,
    ← gaussianLayerNLL_def, gaussianLayerNLL_eq hS_w ε_w, gaussianLayerNLL_eq hS_b ε_b,
    ldpRegularizer_def, gaussianPrecisionQuadForm_def, gaussianPrecisionQuadForm_def,
    Real.log_mul hS_w.det_pos.ne' hS_b.det_pos.ne']
  ring

/-- Literal Eq. (`\label{freeEn_ldp}`, `5_IIT_FEP.tex:1178-1203`) using baseline coefficient
$2^{n-1}(2^n - 1)\log(2\pi)$. See `ldpVFEGaussian` for the exact dimension normalization
$\frac{|L| + |B|}{2}\log(2\pi) = 2^{n-1}(2^n + 1)\log(2\pi)$ and `Errata.lean`. -/
def ldpVFE [Fintype X] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (n : ℕ) (S_w : Matrix L L ℝ) (S_b : Matrix B B ℝ) (ε_w : L → ℝ) (ε_b : B → ℝ)
    (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) : ℝ :=
  ((2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n - 1)) * Real.log (2 * Real.pi) +
    (1 / 2) * Real.log (S_w.det * S_b.det) +
    (1 / 2) * gaussianPrecisionQuadForm S_w ε_w +
    (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
    ldpInfo ρ π ν P T

/-- Unfolding lemma for `ldpVFE`. -/
lemma ldpVFE_def [Fintype X] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (n : ℕ) (S_w : Matrix L L ℝ) (S_b : Matrix B B ℝ) (ε_w : L → ℝ) (ε_b : B → ℝ)
    (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) :
    ldpVFE n S_w S_b ε_w ε_b ρ π ν P T =
      ((2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n - 1)) * Real.log (2 * Real.pi) +
        (1 / 2) * Real.log (S_w.det * S_b.det) +
        (1 / 2) * gaussianPrecisionQuadForm S_w ε_w +
        (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
        ldpInfo ρ π ν P T := by rfl

/-- **LDP Variational Free Energy as an L2-regularized MaxCal deviation log-loss**
(Section 5.5.5), guarded by positive-definite covariances. -/
theorem ldpVFE_eq_ldpRegularizer_add_ldpInfo
    [Fintype X] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (n : ℕ) {S_w : Matrix L L ℝ} {S_b : Matrix B B ℝ} (hS_w : S_w.PosDef) (hS_b : S_b.PosDef)
    (ε_w : L → ℝ) (ε_b : B → ℝ) (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) :
    ldpVFE n S_w S_b ε_w ε_b ρ π ν P T =
      ldpRegularizer S_w S_b ε_w ε_b +
        ldpInfo ρ π ν P T +
        (((2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n - 1)) * Real.log (2 * Real.pi) +
          (1 / 2) * (Real.log S_w.det + Real.log S_b.det)) := by
  rw [ldpVFE_def, ldpRegularizer_def, Real.log_mul hS_w.det_pos.ne' hS_b.det_pos.ne']
  ring

/-- The constant-reduced LDP Variational Free Energy functional (Section 5.5.4, line 1211),
omitting the $(2\pi)$ parameter-dimension baseline. -/
def ldpReducedVFE [Fintype X] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (S_w : Matrix L L ℝ) (S_b : Matrix B B ℝ) (ε_w : L → ℝ) (ε_b : B → ℝ)
    (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) : ℝ :=
  (1 / 2) * Real.log (S_w.det * S_b.det) +
    (1 / 2) * gaussianPrecisionQuadForm S_w ε_w +
    (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
    ldpInfo ρ π ν P T

/-- Unfolding lemma for `ldpReducedVFE`. -/
lemma ldpReducedVFE_def [Fintype X] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (S_w : Matrix L L ℝ) (S_b : Matrix B B ℝ) (ε_w : L → ℝ) (ε_b : B → ℝ)
    (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) :
    ldpReducedVFE S_w S_b ε_w ε_b ρ π ν P T =
      (1 / 2) * Real.log (S_w.det * S_b.det) +
        (1 / 2) * gaussianPrecisionQuadForm S_w ε_w +
        (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
        ldpInfo ρ π ν P T := by rfl

/-- LDP integration across a bipartition (`\label{integration_as_dev_ldp}`, `5_IIT_FEP.tex:1130`):
$\phi_{\mathrm{ldp}} = \psi_{\mathrm{ldp}}(\nu) - \psi_{\mathrm{ldp}}(\nu_y) -
\psi_{\mathrm{ldp}}(\nu_z)$. -/
def ldpIntegration [Fintype X] [Fintype X_y] [Fintype X_z]
    (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ)
    (ρ_y π_y : X_y → ℝ) (ν_y : X_y × X_y → ℝ) (P_y : Matrix X_y X_y ℝ)
    (ρ_z π_z : X_z → ℝ) (ν_z : X_z × X_z → ℝ) (P_z : Matrix X_z X_z ℝ) (T : ℕ) : ℝ :=
  ldpInfo ρ π ν P T - ldpInfo ρ_y π_y ν_y P_y T - ldpInfo ρ_z π_z ν_z P_z T

/-- Unfolding lemma for `ldpIntegration`. -/
lemma ldpIntegration_def [Fintype X] [Fintype X_y] [Fintype X_z]
    (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ)
    (ρ_y π_y : X_y → ℝ) (ν_y : X_y × X_y → ℝ) (P_y : Matrix X_y X_y ℝ)
    (ρ_z π_z : X_z → ℝ) (ν_z : X_z × X_z → ℝ) (P_z : Matrix X_z X_z ℝ) (T : ℕ) :
    ldpIntegration ρ π ν P ρ_y π_y ν_y P_y ρ_z π_z ν_z P_z T =
      ldpInfo ρ π ν P T - ldpInfo ρ_y π_y ν_y P_y T - ldpInfo ρ_z π_z ν_z P_z T := by rfl

/-- **Partitioned constant-reduced LDP Variational Free Energy difference identity**
(Section 5.5.4, Eq. 5.29), guarded by positive-definite covariances and genuine probability,
stochastic-matrix, and absolute-continuity hypotheses (together with nonnegativity of the
constituent LDP rates):
$$\Delta_{\mathcal{P}} \mathcal{F}^{\mathrm{ldp}}_V =
\frac{1}{2} \Delta_{\mathcal{P}} \log(|\Sigma_\lambda||\Sigma_b|) +
\frac{1}{2} \Delta_{\mathcal{P}}(\epsilon_\lambda) +
\frac{1}{2} \Delta_{\mathcal{P}}(\epsilon_b) + \phi_{\mathrm{ldp}}.$$ -/
theorem ldpReducedVFE_sub_partition_eq
    [Fintype X] [Fintype X_y] [Fintype X_z]
    [Fintype L] [DecidableEq L] [Fintype L_y] [DecidableEq L_y] [Fintype L_z] [DecidableEq L_z]
    [Fintype B] [DecidableEq B] [Fintype B_y] [DecidableEq B_y] [Fintype B_z] [DecidableEq B_z]
    {S_w : Matrix L L ℝ} {S_wy : Matrix L_y L_y ℝ} {S_wz : Matrix L_z L_z ℝ}
    {S_b : Matrix B B ℝ} {S_by : Matrix B_y B_y ℝ} {S_bz : Matrix B_z B_z ℝ}
    (hS_w : S_w.PosDef) (hS_wy : S_wy.PosDef) (hS_wz : S_wz.PosDef)
    (hS_b : S_b.PosDef) (hS_by : S_by.PosDef) (hS_bz : S_bz.PosDef)
    (ε_w : L → ℝ) (ε_wy : L_y → ℝ) (ε_wz : L_z → ℝ)
    (ε_b : B → ℝ) (ε_by : B_y → ℝ) (ε_bz : B_z → ℝ)
    {ρ π : X → ℝ} {ν : X × X → ℝ} {P : Matrix X X ℝ}
    {ρ_y π_y : X_y → ℝ} {ν_y : X_y × X_y → ℝ} {P_y : Matrix X_y X_y ℝ}
    {ρ_z π_z : X_z → ℝ} {ν_z : X_z × X_z → ℝ} {P_z : Matrix X_z X_z ℝ}
    (hρ : IsProbDist ρ) (hπ : IsProbDist π) (hν : IsProbDist ν) (hP : IsStochasticMatrix P)
    (hπ_supp : ∀ x, π x = 0 → ρ x = 0)
    (hP_supp : ∀ p, pathEnsemble ρ P p = 0 → ν p = 0)
    (hρy : IsProbDist ρ_y) (hπy : IsProbDist π_y) (hνy : IsProbDist ν_y)
    (hPy : IsStochasticMatrix P_y)
    (hπy_supp : ∀ x, π_y x = 0 → ρ_y x = 0)
    (hPy_supp : ∀ p, pathEnsemble ρ_y P_y p = 0 → ν_y p = 0)
    (hρz : IsProbDist ρ_z) (hπz : IsProbDist π_z) (hνz : IsProbDist ν_z)
    (hPz : IsStochasticMatrix P_z)
    (hπz_supp : ∀ x, π_z x = 0 → ρ_z x = 0)
    (hPz_supp : ∀ p, pathEnsemble ρ_z P_z p = 0 → ν_z p = 0)
    (T : ℕ) :
    ldpReducedVFE S_w S_b ε_w ε_b ρ π ν P T -
      ldpReducedVFE S_wy S_by ε_wy ε_by ρ_y π_y ν_y P_y T -
      ldpReducedVFE S_wz S_bz ε_wz ε_bz ρ_z π_z ν_z P_z T =
    (1 / 2) * Real.log ((S_w.det * S_b.det) /
      ((S_wy.det * S_by.det) * (S_wz.det * S_bz.det))) +
    (1 / 2) * (gaussianPrecisionQuadForm S_w ε_w -
      gaussianPrecisionQuadForm S_wy ε_wy - gaussianPrecisionQuadForm S_wz ε_wz) +
    (1 / 2) * (gaussianPrecisionQuadForm S_b ε_b -
      gaussianPrecisionQuadForm S_by ε_by - gaussianPrecisionQuadForm S_bz ε_bz) +
    ldpIntegration ρ π ν P ρ_y π_y ν_y P_y ρ_z π_z ν_z P_z T ∧
    0 ≤ ldpInfo ρ π ν P T ∧
    0 ≤ ldpInfo ρ_y π_y ν_y P_y T ∧
    0 ≤ ldpInfo ρ_z π_z ν_z P_z T := by
  have hfull_pos : 0 < S_w.det * S_b.det := mul_pos hS_w.det_pos hS_b.det_pos
  have hy_pos : 0 < S_wy.det * S_by.det := mul_pos hS_wy.det_pos hS_by.det_pos
  have hz_pos : 0 < S_wz.det * S_bz.det := mul_pos hS_wz.det_pos hS_bz.det_pos
  have hyz_pos : 0 < (S_wy.det * S_by.det) * (S_wz.det * S_bz.det) := mul_pos hy_pos hz_pos
  refine ⟨?_, ldpInfo_nonneg T hρ hπ hν hP hπ_supp hP_supp,
    ldpInfo_nonneg T hρy hπy hνy hPy hπy_supp hPy_supp,
    ldpInfo_nonneg T hρz hπz hνz hPz hπz_supp hPz_supp⟩
  simp only [ldpReducedVFE_def, ldpIntegration_def]
  rw [Real.log_div hfull_pos.ne' hyz_pos.ne', Real.log_mul hy_pos.ne' hz_pos.ne']
  ring

/-- **Exact Gaussian LDP Variational Free Energy partition difference** (`5_IIT_FEP.tex:1213-1227`),
including the exact $(2\pi)$ parameter-dimension difference between full and partitioned models and
nonnegativity of all three LDP rate terms. -/
theorem ldpVFEGaussian_sub_partition_eq
    [Fintype X] [Fintype X_y] [Fintype X_z]
    [Fintype L] [DecidableEq L] [Fintype L_y] [DecidableEq L_y] [Fintype L_z] [DecidableEq L_z]
    [Fintype B] [DecidableEq B] [Fintype B_y] [DecidableEq B_y] [Fintype B_z] [DecidableEq B_z]
    {S_w : Matrix L L ℝ} {S_wy : Matrix L_y L_y ℝ} {S_wz : Matrix L_z L_z ℝ}
    {S_b : Matrix B B ℝ} {S_by : Matrix B_y B_y ℝ} {S_bz : Matrix B_z B_z ℝ}
    (hS_w : S_w.PosDef) (hS_wy : S_wy.PosDef) (hS_wz : S_wz.PosDef)
    (hS_b : S_b.PosDef) (hS_by : S_by.PosDef) (hS_bz : S_bz.PosDef)
    (ε_w : L → ℝ) (ε_wy : L_y → ℝ) (ε_wz : L_z → ℝ)
    (ε_b : B → ℝ) (ε_by : B_y → ℝ) (ε_bz : B_z → ℝ)
    {ρ π : X → ℝ} {ν : X × X → ℝ} {P : Matrix X X ℝ}
    {ρ_y π_y : X_y → ℝ} {ν_y : X_y × X_y → ℝ} {P_y : Matrix X_y X_y ℝ}
    {ρ_z π_z : X_z → ℝ} {ν_z : X_z × X_z → ℝ} {P_z : Matrix X_z X_z ℝ}
    (hρ : IsProbDist ρ) (hπ : IsProbDist π) (hν : IsProbDist ν) (hP : IsStochasticMatrix P)
    (hπ_supp : ∀ x, π x = 0 → ρ x = 0)
    (hP_supp : ∀ p, pathEnsemble ρ P p = 0 → ν p = 0)
    (hρy : IsProbDist ρ_y) (hπy : IsProbDist π_y) (hνy : IsProbDist ν_y)
    (hPy : IsStochasticMatrix P_y)
    (hπy_supp : ∀ x, π_y x = 0 → ρ_y x = 0)
    (hPy_supp : ∀ p, pathEnsemble ρ_y P_y p = 0 → ν_y p = 0)
    (hρz : IsProbDist ρ_z) (hπz : IsProbDist π_z) (hνz : IsProbDist ν_z)
    (hPz : IsStochasticMatrix P_z)
    (hπz_supp : ∀ x, π_z x = 0 → ρ_z x = 0)
    (hPz_supp : ∀ p, pathEnsemble ρ_z P_z p = 0 → ν_z p = 0)
    (T : ℕ) :
    ldpVFEGaussian S_w S_b ε_w ε_b ρ π ν P T -
      ldpVFEGaussian S_wy S_by ε_wy ε_by ρ_y π_y ν_y P_y T -
      ldpVFEGaussian S_wz S_bz ε_wz ε_bz ρ_z π_z ν_z P_z T =
    (((Fintype.card L : ℝ) + (Fintype.card B : ℝ) -
      (Fintype.card L_y : ℝ) - (Fintype.card B_y : ℝ) -
      (Fintype.card L_z : ℝ) - (Fintype.card B_z : ℝ)) / 2) * Real.log (2 * Real.pi) +
    (1 / 2) * (Real.log (S_w.det * S_b.det) -
      Real.log (S_wy.det * S_by.det) - Real.log (S_wz.det * S_bz.det)) +
    (1 / 2) * (gaussianPrecisionQuadForm S_w ε_w -
      gaussianPrecisionQuadForm S_wy ε_wy - gaussianPrecisionQuadForm S_wz ε_wz) +
    (1 / 2) * (gaussianPrecisionQuadForm S_b ε_b -
      gaussianPrecisionQuadForm S_by ε_by - gaussianPrecisionQuadForm S_bz ε_bz) +
    ldpIntegration ρ π ν P ρ_y π_y ν_y P_y ρ_z π_z ν_z P_z T ∧
    0 ≤ ldpInfo ρ π ν P T ∧
    0 ≤ ldpInfo ρ_y π_y ν_y P_y T ∧
    0 ≤ ldpInfo ρ_z π_z ν_z P_z T := by
  refine ⟨?_, ldpInfo_nonneg T hρ hπ hν hP hπ_supp hP_supp,
    ldpInfo_nonneg T hρy hπy hνy hPy hπy_supp hPy_supp,
    ldpInfo_nonneg T hρz hπz hνz hPz hπz_supp hPz_supp⟩
  rw [ldpVFEGaussian_eq hS_w hS_b, ldpVFEGaussian_eq hS_wy hS_by,
    ldpVFEGaussian_eq hS_wz hS_bz, ldpRegularizer_def, ldpRegularizer_def, ldpRegularizer_def,
    ldpIntegration_def]
  ring

/-- **Zero LDP integration for cut neuronal Ising networks on product ensembles**
(`5_IIT_FEP.tex:1127-1142`): when cross-partition synaptic weights vanish
($W = \mathrm{cutIsingWeights}\;W_{yy}\;W_{zz}$), `isingTransitionMatrix b W` tensorizes across
`(Y → Bool) × (Z → Bool)` via `Equiv.sumArrowEquivProdArrow`; consequently, for any product input,
reference, and empirical transition distributions with $\rho_y \ll \pi_y$ and $\rho_z \ll \pi_z$,
`ldpIntegration` vanishes identically while the subsystem LDP rates are nonnegative. -/
theorem ldpIntegration_cutIsingWeights_prod {Y Z : Type*} [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] (b : Y ⊕ Z → ℝ)
    (W_yy : Matrix Y Y ℝ) (W_zz : Matrix Z Z ℝ)
    {ρ_y π_y : (Y → Bool) → ℝ} {ρ_z π_z : (Z → Bool) → ℝ}
    {Q_y : Matrix (Y → Bool) (Y → Bool) ℝ} {Q_z : Matrix (Z → Bool) (Z → Bool) ℝ}
    (hρ_y : IsProbDist ρ_y) (hρ_z : IsProbDist ρ_z)
    (hπ_y : IsProbDist π_y) (hπ_z : IsProbDist π_z)
    (hQ_y : IsStochasticMatrix Q_y) (hQ_z : IsStochasticMatrix Q_z)
    (hπ_y_supp : ∀ y, π_y y = 0 → ρ_y y = 0) (hπ_z_supp : ∀ z, π_z z = 0 → ρ_z z = 0)
    (T : ℕ) :
    let e := Equiv.sumArrowEquivProdArrow Y Z Bool
    let P_y := isingTransitionMatrix (b ∘ Sum.inl) W_yy
    let P_z := isingTransitionMatrix (b ∘ Sum.inr) W_zz
    let P : Matrix (Y ⊕ Z → Bool) (Y ⊕ Z → Bool) ℝ :=
      isingTransitionMatrix b (cutIsingWeights W_yy W_zz)
    let ρ : (Y ⊕ Z → Bool) → ℝ := prodDist ρ_y ρ_z ∘ e
    let π : (Y ⊕ Z → Bool) → ℝ := prodDist π_y π_z ∘ e
    let Q : Matrix (Y ⊕ Z → Bool) (Y ⊕ Z → Bool) ℝ :=
      fun x x' ↦ tensorMatrix Q_y Q_z (e x) (e x')
    ldpIntegration ρ π (pathEnsemble ρ Q) P
      ρ_y π_y (pathEnsemble ρ_y Q_y) P_y
      ρ_z π_z (pathEnsemble ρ_z Q_z) P_z T = 0 ∧
      0 ≤ ldpInfo ρ_y π_y (pathEnsemble ρ_y Q_y) P_y T ∧
      0 ≤ ldpInfo ρ_z π_z (pathEnsemble ρ_z Q_z) P_z T := by
  intro e P_y P_z P ρ π Q
  have hP_y := isStochasticMatrix_isingTransitionMatrix (b ∘ Sum.inl) W_yy
  have hP_z := isStochasticMatrix_isingTransitionMatrix (b ∘ Sum.inr) W_zz
  have hP_ten : ∀ x x' : Y ⊕ Z → Bool, P x x' = tensorMatrix P_y P_z (e x) (e x') :=
    fun x x' ↦ by
      rw [tensorMatrix_apply]
      exact isingTransitionMatrix_cutIsingWeights b W_yy W_zz x x'
  have hKL_marg : discreteKLDiv ρ π = discreteKLDiv ρ_y π_y + discreteKLDiv ρ_z π_z := by
    rw [discreteKLDiv_eq_sum, ← Equiv.sum_comp e.symm
      (fun x ↦ ρ x * Real.log (ρ x / π x)), Fintype.sum_prod_type]
    have hcomp : ∀ y z, ρ (e.symm (y, z)) = ρ_y y * ρ_z z := fun y z ↦ by
      change prodDist ρ_y ρ_z (e (e.symm (y, z))) = _
      rw [e.apply_symm_apply, prodDist_apply]
    have hcomp_π : ∀ y z, π (e.symm (y, z)) = π_y y * π_z z := fun y z ↦ by
      change prodDist π_y π_z (e (e.symm (y, z))) = _
      rw [e.apply_symm_apply, prodDist_apply]
    simp_rw [hcomp, hcomp_π]
    have hrow : ∀ y : Y → Bool,
        (∑ z : Z → Bool, (ρ_y y * ρ_z z) * Real.log ((ρ_y y * ρ_z z) / (π_y y * π_z z))) =
          ρ_y y * Real.log (ρ_y y / π_y y) + ρ_y y * discreteKLDiv ρ_z π_z := fun y ↦ by
      by_cases hy : ρ_y y = 0
      · simp [hy]
      · have hπy0 : π_y y ≠ 0 := fun h0 ↦ hy (hπ_y_supp y h0)
        have hterm : ∀ z : Z → Bool,
            (ρ_y y * ρ_z z) * Real.log ((ρ_y y * ρ_z z) / (π_y y * π_z z)) =
              (ρ_y y * Real.log (ρ_y y / π_y y)) * ρ_z z +
                ρ_y y * (ρ_z z * Real.log (ρ_z z / π_z z)) := fun z ↦ by
          by_cases hz : ρ_z z = 0
          · simp [hz]
          · have hπz0 : π_z z ≠ 0 := fun h0 ↦ hz (hπ_z_supp z h0)
            rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hy hπy0) (div_ne_zero hz hπz0)]
            ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hρ_z.sum_eq_one, mul_one,
          ← discreteKLDiv_eq_sum]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, hρ_y.sum_eq_one, one_mul,
      ← discreteKLDiv_eq_sum]
  have hKL_pair :
      discreteKLDiv (pathEnsemble ρ Q) (pathEnsemble ρ P) =
        discreteKLDiv (pathEnsemble ρ_y Q_y) (pathEnsemble ρ_y P_y) +
          discreteKLDiv (pathEnsemble ρ_z Q_z) (pathEnsemble ρ_z P_z) := by
    let e2 : ((Y ⊕ Z → Bool) × (Y ⊕ Z → Bool)) ≃
        ((Y → Bool) × (Y → Bool)) × ((Z → Bool) × (Z → Bool)) :=
      (Equiv.prodCongr e e).trans
        { toFun := fun ⟨⟨y, z⟩, ⟨y', z'⟩⟩ ↦ ⟨⟨y, y'⟩, ⟨z, z'⟩⟩
          invFun := fun ⟨⟨y, y'⟩, ⟨z, z'⟩⟩ ↦ ⟨⟨y, z⟩, ⟨y', z'⟩⟩
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [discreteKLDiv_eq_sum, ← Equiv.sum_comp e2.symm
      (fun p ↦ pathEnsemble ρ Q p * Real.log (pathEnsemble ρ Q p / pathEnsemble ρ P p)),
      Fintype.sum_prod_type]
    have hcomp_Q : ∀ (p_y : (Y → Bool) × (Y → Bool)) (p_z : (Z → Bool) × (Z → Bool)),
        pathEnsemble ρ Q (e2.symm (p_y, p_z)) =
          pathEnsemble ρ_y Q_y p_y * pathEnsemble ρ_z Q_z p_z := fun ⟨y, y'⟩ ⟨z, z'⟩ ↦ by
      have hx : e (e.symm (y, z)) = (y, z) := e.apply_symm_apply _
      have hx' : e (e.symm (y', z')) = (y', z') := e.apply_symm_apply _
      change (prodDist ρ_y ρ_z (e (e.symm (y, z)))) *
          tensorMatrix Q_y Q_z (e (e.symm (y, z))) (e (e.symm (y', z'))) = _
      rw [hx, hx', prodDist_apply, tensorMatrix_apply, pathEnsemble_apply, pathEnsemble_apply]
      ring
    have hcomp_P : ∀ (p_y : (Y → Bool) × (Y → Bool)) (p_z : (Z → Bool) × (Z → Bool)),
        pathEnsemble ρ P (e2.symm (p_y, p_z)) =
          pathEnsemble ρ_y P_y p_y * pathEnsemble ρ_z P_z p_z := fun ⟨y, y'⟩ ⟨z, z'⟩ ↦ by
      have hx : e (e.symm (y, z)) = (y, z) := e.apply_symm_apply _
      have hx' : e (e.symm (y', z')) = (y', z') := e.apply_symm_apply _
      change (prodDist ρ_y ρ_z (e (e.symm (y, z)))) *
          P (e.symm (y, z)) (e.symm (y', z')) = _
      rw [hP_ten, hx, hx', prodDist_apply, tensorMatrix_apply, pathEnsemble_apply,
        pathEnsemble_apply]
      ring
    simp_rw [hcomp_Q, hcomp_P]
    have hEy := isProbDist_pathEnsemble hρ_y hQ_y
    have hrow : ∀ p_y : (Y → Bool) × (Y → Bool),
        (∑ p_z : (Z → Bool) × (Z → Bool),
          (pathEnsemble ρ_y Q_y p_y * pathEnsemble ρ_z Q_z p_z) *
            Real.log ((pathEnsemble ρ_y Q_y p_y * pathEnsemble ρ_z Q_z p_z) /
              (pathEnsemble ρ_y P_y p_y * pathEnsemble ρ_z P_z p_z))) =
          pathEnsemble ρ_y Q_y p_y *
            Real.log (pathEnsemble ρ_y Q_y p_y / pathEnsemble ρ_y P_y p_y) +
          pathEnsemble ρ_y Q_y p_y *
            discreteKLDiv (pathEnsemble ρ_z Q_z) (pathEnsemble ρ_z P_z) := fun p_y ↦ by
      by_cases hy : pathEnsemble ρ_y Q_y p_y = 0
      · simp [hy]
      · have hPy0 : pathEnsemble ρ_y P_y p_y ≠ 0 := fun h0 ↦ by
          rw [pathEnsemble_apply] at h0
          rcases mul_eq_zero.mp h0 with hρ0 | hP0
          · exact hy (by rw [pathEnsemble_apply, hρ0, zero_mul])
          · exact (isingTransitionMatrix_pos (b ∘ Sum.inl) W_yy p_y.1 p_y.2).ne' hP0
        have hterm : ∀ p_z : (Z → Bool) × (Z → Bool),
            (pathEnsemble ρ_y Q_y p_y * pathEnsemble ρ_z Q_z p_z) *
              Real.log ((pathEnsemble ρ_y Q_y p_y * pathEnsemble ρ_z Q_z p_z) /
                (pathEnsemble ρ_y P_y p_y * pathEnsemble ρ_z P_z p_z)) =
              (pathEnsemble ρ_y Q_y p_y *
                Real.log (pathEnsemble ρ_y Q_y p_y / pathEnsemble ρ_y P_y p_y)) *
                pathEnsemble ρ_z Q_z p_z +
              pathEnsemble ρ_y Q_y p_y *
                (pathEnsemble ρ_z Q_z p_z *
                  Real.log (pathEnsemble ρ_z Q_z p_z / pathEnsemble ρ_z P_z p_z)) := fun p_z ↦ by
          by_cases hz : pathEnsemble ρ_z Q_z p_z = 0
          · simp [hz]
          · have hPz0 : pathEnsemble ρ_z P_z p_z ≠ 0 := fun h0 ↦ by
              rw [pathEnsemble_apply] at h0
              rcases mul_eq_zero.mp h0 with hρ0 | hP0
              · exact hz (by rw [pathEnsemble_apply, hρ0, zero_mul])
              · exact (isingTransitionMatrix_pos (b ∘ Sum.inr) W_zz p_z.1 p_z.2).ne' hP0
            rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hy hPy0) (div_ne_zero hz hPz0)]
            ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          (isProbDist_pathEnsemble hρ_z hQ_z).sum_eq_one, mul_one, ← discreteKLDiv_eq_sum]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, hEy.sum_eq_one, one_mul,
      ← discreteKLDiv_eq_sum]
  have hsupp_Py : ∀ p, pathEnsemble ρ_y P_y p = 0 → pathEnsemble ρ_y Q_y p = 0 := fun p h0 ↦ by
    rw [pathEnsemble_apply] at h0 ⊢
    rcases mul_eq_zero.mp h0 with hρ0 | hP0
    · rw [hρ0, zero_mul]
    · exact absurd hP0 (isingTransitionMatrix_pos (b ∘ Sum.inl) W_yy p.1 p.2).ne'
  have hsupp_Pz : ∀ p, pathEnsemble ρ_z P_z p = 0 → pathEnsemble ρ_z Q_z p = 0 := fun p h0 ↦ by
    rw [pathEnsemble_apply] at h0 ⊢
    rcases mul_eq_zero.mp h0 with hρ0 | hP0
    · rw [hρ0, zero_mul]
    · exact absurd hP0 (isingTransitionMatrix_pos (b ∘ Sum.inr) W_zz p.1 p.2).ne'
  refine ⟨?_,
    ldpInfo_nonneg T hρ_y hπ_y (isProbDist_pathEnsemble hρ_y hQ_y) hP_y hπ_y_supp hsupp_Py,
    ldpInfo_nonneg T hρ_z hπ_z (isProbDist_pathEnsemble hρ_z hQ_z) hP_z hπ_z_supp hsupp_Pz⟩
  rw [ldpIntegration_def, ldpInfo_def, ldpInfo_def, ldpInfo_def, hKL_marg, hKL_pair]
  ring

/-- **Gaussian LDP VFE partition difference on cut neuronal Ising networks**
(`5_IIT_FEP.tex:1127-1142, 1213-1227`): when cross-partition synaptic weights vanish across
`Y ⊕ Z` (`cutIsingWeights W_yy W_zz`), `ldpIntegration` vanishes and the parameter-dimension
$(2\pi)$ baseline simplifies to $|Y| \cdot |Z| \log(2\pi)$ (half of the $2|Y||Z|$ cut synapses). -/
theorem ldpVFEGaussian_sub_cutIsing_eq {Y Z : Type*} [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] (b : Y ⊕ Z → ℝ)
    (W_yy : Matrix Y Y ℝ) (W_zz : Matrix Z Z ℝ)
    {S_w : Matrix ((Y ⊕ Z) × (Y ⊕ Z)) ((Y ⊕ Z) × (Y ⊕ Z)) ℝ}
    {S_wy : Matrix (Y × Y) (Y × Y) ℝ} {S_wz : Matrix (Z × Z) (Z × Z) ℝ}
    {S_b : Matrix (Y ⊕ Z) (Y ⊕ Z) ℝ} {S_by : Matrix Y Y ℝ} {S_bz : Matrix Z Z ℝ}
    (hS_w : S_w.PosDef) (hS_wy : S_wy.PosDef) (hS_wz : S_wz.PosDef)
    (hS_b : S_b.PosDef) (hS_by : S_by.PosDef) (hS_bz : S_bz.PosDef)
    (ε_w : (Y ⊕ Z) × (Y ⊕ Z) → ℝ) (ε_wy : Y × Y → ℝ) (ε_wz : Z × Z → ℝ)
    (ε_b : Y ⊕ Z → ℝ) (ε_by : Y → ℝ) (ε_bz : Z → ℝ)
    {ρ_y π_y : (Y → Bool) → ℝ} {ρ_z π_z : (Z → Bool) → ℝ}
    {Q_y : Matrix (Y → Bool) (Y → Bool) ℝ} {Q_z : Matrix (Z → Bool) (Z → Bool) ℝ}
    (hρ_y : IsProbDist ρ_y) (hρ_z : IsProbDist ρ_z)
    (hπ_y : IsProbDist π_y) (hπ_z : IsProbDist π_z)
    (hQ_y : IsStochasticMatrix Q_y) (hQ_z : IsStochasticMatrix Q_z)
    (hπ_y_supp : ∀ y, π_y y = 0 → ρ_y y = 0) (hπ_z_supp : ∀ z, π_z z = 0 → ρ_z z = 0)
    (T : ℕ) :
    let e := Equiv.sumArrowEquivProdArrow Y Z Bool
    let P_y := isingTransitionMatrix (b ∘ Sum.inl) W_yy
    let P_z := isingTransitionMatrix (b ∘ Sum.inr) W_zz
    let P : Matrix (Y ⊕ Z → Bool) (Y ⊕ Z → Bool) ℝ :=
      isingTransitionMatrix b (cutIsingWeights W_yy W_zz)
    let ρ : (Y ⊕ Z → Bool) → ℝ := prodDist ρ_y ρ_z ∘ e
    let π : (Y ⊕ Z → Bool) → ℝ := prodDist π_y π_z ∘ e
    let Q : Matrix (Y ⊕ Z → Bool) (Y ⊕ Z → Bool) ℝ :=
      fun x x' ↦ tensorMatrix Q_y Q_z (e x) (e x')
    ldpVFEGaussian S_w S_b ε_w ε_b ρ π (pathEnsemble ρ Q) P T -
      ldpVFEGaussian S_wy S_by ε_wy ε_by ρ_y π_y (pathEnsemble ρ_y Q_y) P_y T -
      ldpVFEGaussian S_wz S_bz ε_wz ε_bz ρ_z π_z (pathEnsemble ρ_z Q_z) P_z T =
    ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) * Real.log (2 * Real.pi) +
    (1 / 2) * (Real.log (S_w.det * S_b.det) -
      Real.log (S_wy.det * S_by.det) - Real.log (S_wz.det * S_bz.det)) +
    (1 / 2) * (gaussianPrecisionQuadForm S_w ε_w -
      gaussianPrecisionQuadForm S_wy ε_wy - gaussianPrecisionQuadForm S_wz ε_wz) +
    (1 / 2) * (gaussianPrecisionQuadForm S_b ε_b -
      gaussianPrecisionQuadForm S_by ε_by - gaussianPrecisionQuadForm S_bz ε_bz) := by
  intro e P_y P_z P ρ π Q
  have hcut := (ldpIntegration_cutIsingWeights_prod b W_yy W_zz hρ_y hρ_z hπ_y hπ_z hQ_y hQ_z
    hπ_y_supp hπ_z_supp T).1
  rw [ldpVFEGaussian_eq hS_w hS_b, ldpVFEGaussian_eq hS_wy hS_by,
    ldpVFEGaussian_eq hS_wz hS_bz, ldpRegularizer_def, ldpRegularizer_def, ldpRegularizer_def]
  have hdim :
      (((Fintype.card ((Y ⊕ Z) × (Y ⊕ Z)) : ℝ) + (Fintype.card (Y ⊕ Z) : ℝ) -
        (Fintype.card (Y × Y) : ℝ) - (Fintype.card Y : ℝ) -
        (Fintype.card (Z × Z) : ℝ) - (Fintype.card Z : ℝ)) / 2) * Real.log (2 * Real.pi) =
        ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) * Real.log (2 * Real.pi) := by
    have hcard :
        (((Fintype.card ((Y ⊕ Z) × (Y ⊕ Z)) : ℝ) + (Fintype.card (Y ⊕ Z) : ℝ) -
          (Fintype.card (Y × Y) : ℝ) - (Fintype.card Y : ℝ) -
          (Fintype.card (Z × Z) : ℝ) - (Fintype.card Z : ℝ)) / 2) =
          (Fintype.card Y : ℝ) * (Fintype.card Z : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_sum, Nat.cast_mul, Nat.cast_add]
      ring
    rw [hcard]
  have hinfo : ldpInfo ρ π (pathEnsemble ρ Q) P T -
      ldpInfo ρ_y π_y (pathEnsemble ρ_y Q_y) P_y T -
      ldpInfo ρ_z π_z (pathEnsemble ρ_z Q_z) P_z T = 0 := by
    simpa [ldpIntegration_def] using hcut
  linear_combination hdim + hinfo

end LDPVariationalFreeEnergy

end Papers.arxiv_2605_12536

end
