module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sambit Mishra, Urbashi Mitra, "On the
   Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric
   Models", arXiv:2609.17942 (v1), https://arxiv.org/abs/2609.17942v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Linear Parametric Models, Ordered-Logit Conditionals, and One-Parameter Exponential Families

This module formalizes the foundational notation, causal directed acyclic graph (DAG) setup,
Linear Parametric Model (LPM) framework, ordered-logit ordinal node conditionals, and regular
one-parameter exponential-family node conditionals of `arXiv:2609.17942v1` under standard Lean
axioms:

1. **Causal DAGs, parent sets, weighted adjacency matrices, and linear predictors**:
   the parent set `parentSet` (`Digraph.inNeighborSet`), edge-compatible weighted adjacency matrix
   predicate `IsWeightedAdjMatrix`, and parent-weighted linear predictor `linearPredictor`, together
   with simplifications for weighted adjacency matrices, source (root) nodes, and single-parent
   nodes.
2. **Normalized probability densities, Linear Parametric Models (LPMs), and Gaussian SEM recovery**:
   the normalized probability density predicate `IsProbDensityOn` with respect to a dominating
   measure on $\mathbb{R}$ (`Measurable`, strict positivity on the support, and unit Lebesgue
   integral `∫⁻ x in Y, ENNReal.ofReal (p x) ∂μ = 1` inducing a `MeasureTheory.IsProbabilityMeasure`
   via `withDensity`); the structure `LinearParametricModel` combining an acyclic digraph, node
   supports, dominating measures, an edge-compatible weighted adjacency matrix, deterministic
   parameter link functions, and normalized conditional density families; node parameters
   `LinearParametricModel.nodeParam`, node conditionals `LinearParametricModel.nodeCond`, joint
   support `LinearParametricModel.jointSupport`, and Markov-factorized joint distribution
   `LinearParametricModel.jointDist`; and the exact equivalence between a Gaussian LPM node with
   mean equal to the linear predictor and fixed variance $\sigma_i^2 > 0$ (`gaussianLPM`, defined
   via `ProbabilityTheory.gaussianPDFReal`) and the additive-noise linear Gaussian structural
   equation model $X_i = z_i + \varepsilon_i$ with $\varepsilon_i \sim \mathcal{N}(0, \sigma_i^2)$.
3. **Ordered-logit ordinal model and logistic calculus**:
   shifted and quotient algebraic identities for `Real.sigmoid`
   (`Mathlib.Analysis.SpecialFunctions.Sigmoid`), strict convexity of the log-partition primitive
   $z \mapsto \log(1 + e^z)$, categorical root distributions `IsCategoricalDist`, strictly ordered
   cutpoints `IsOrderedCutpoints`, cumulative probabilities `ordinalCumProb` and category
   probabilities `orderedLogitProb` / `orderedLogitCondProb`, strict positivity, telescoping
   normalization to $1$, and closed-form exponential expressions for categories $1$, $2$, $s - 1$,
   and $s$.
4. **Regular one-parameter exponential-family node conditionals**:
   strictly monotone parameter links `IsStrictlyMonotoneLink`, regular one-parameter
   exponential-family distributions `OneParamExpFamily` equipped with support, dominating measure,
   base measure, non-constant sufficient statistic, strictly monotone link, log-partition function,
   and unit conditional density normalization (`lintegral_condDensity_eq_one`), together with the
   log-partition characterization `OneParamExpFamily.logPartition_link_eq` proving
   $a(\eta(z)) = \log \int_{\mathcal{Y}} H(y) \exp(\eta(z) T(y)) \, d\mu(y)$ and the unit-variance
   Gaussian instance `OneParamExpFamily.unitGaussian`.

## Main declarations

- `Papers.arxiv_2609_17942.parentSet`,
  `Papers.arxiv_2609_17942.IsWeightedAdjMatrix`,
  `Papers.arxiv_2609_17942.linearPredictor`
- `Papers.arxiv_2609_17942.IsProbDensityOn`,
  `Papers.arxiv_2609_17942.IsProbDensityOn.isProbabilityMeasure_withDensity`,
  `Papers.arxiv_2609_17942.LinearParametricModel`,
  `Papers.arxiv_2609_17942.LinearParametricModel.nodeParam`,
  `Papers.arxiv_2609_17942.LinearParametricModel.nodeCond`,
  `Papers.arxiv_2609_17942.LinearParametricModel.jointSupport`,
  `Papers.arxiv_2609_17942.LinearParametricModel.jointDist`,
  `Papers.arxiv_2609_17942.gaussianCondDensity`,
  `Papers.arxiv_2609_17942.gaussianNoiseDensity`,
  `Papers.arxiv_2609_17942.gaussianLPM`
- `Papers.arxiv_2609_17942.sigmoid_eq_exp_div`,
  `Papers.arxiv_2609_17942.sigmoid_sub_eq_exp_div`,
  `Papers.arxiv_2609_17942.sigmoid_sub_sigmoid_sub`,
  `Papers.arxiv_2609_17942.strictConvexOn_log_one_add_exp`
- `Papers.arxiv_2609_17942.IsCategoricalDist`,
  `Papers.arxiv_2609_17942.IsOrderedCutpoints`,
  `Papers.arxiv_2609_17942.ordinalCumProb`,
  `Papers.arxiv_2609_17942.orderedLogitProb`,
  `Papers.arxiv_2609_17942.orderedLogitCondProb`
- `Papers.arxiv_2609_17942.IsStrictlyMonotoneLink`,
  `Papers.arxiv_2609_17942.OneParamExpFamily`,
  `Papers.arxiv_2609_17942.OneParamExpFamily.condDensity`,
  `Papers.arxiv_2609_17942.OneParamExpFamily.isProbDensityOn_condDensity`,
  `Papers.arxiv_2609_17942.OneParamExpFamily.logPartition_link_eq`,
  `Papers.arxiv_2609_17942.OneParamExpFamily.unitGaussian`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 1.1, `\label{eq1}`–`\label{eq2}`:
    `parentSet`, `IsWeightedAdjMatrix`, `linearPredictor`.
  - Section 2.1–2.2, Definition 1,
    `\label{eq6}`–`\label{eq7}`, Figure 1, and the Gaussian SEM recovery
    prose (line 227):
    `IsProbDensityOn`, `LinearParametricModel`, `LinearParametricModel.nodeParam`,
    `LinearParametricModel.nodeCond`, `LinearParametricModel.jointSupport`,
    `LinearParametricModel.jointDist`, `gaussianCondDensity`, `gaussianNoiseDensity`,
    `gaussianCondDensity_eq_gaussianNoiseDensity_sub`, `gaussianLPM`.
  - Section 2.3.1 and Appendix A.1 & Appendix A.3 (lines 1014–1025):
    `IsCategoricalDist`, `IsOrderedCutpoints`, `ordinalCumProb`, `orderedLogitProb`,
    `orderedLogitCondProb`, `orderedLogitProb_pos`, `sum_orderedLogitProb`,
    `orderedLogitProb_one_eq_exp_div`, `orderedLogitProb_two_eq_exp_div`,
    `orderedLogitProb_last_eq_exp_div`, `orderedLogitProb_pred_last_eq_exp_div`.
  - Section 2.3.2 (`\label{eq:ef_root}` and line 327):
    `IsStrictlyMonotoneLink`, `OneParamExpFamily`, `OneParamExpFamily.condDensity`,
    `OneParamExpFamily.isProbDensityOn_condDensity`, `OneParamExpFamily.logPartition_link_eq`,
    `OneParamExpFamily.unitGaussian`.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_17942

/-! ### 1. Causal DAGs, Parent Sets, Weighted Adjacency Matrices, and Linear Predictors -/

section CausalDAGAndLinearPredictor
variable {V : Type*}

/-- The parent set $\mathcal{P}_{\mathcal{G}}(j) = \{i \in \mathcal{V} : (i, j) \in \mathcal{E}\}$
of a node `j` in a directed graph `D`, defined as `D.inNeighborSet j`. -/
def parentSet (D : Digraph V) (j : V) : Set V :=
  D.inNeighborSet j

/-- Definitional unfolding of `parentSet`. -/
lemma parentSet_def (D : Digraph V) (j : V) :
    parentSet D j = D.inNeighborSet j := rfl

/-- A vertex `i` belongs to `parentSet D j` if and only if there is a directed edge `D.Adj i j`. -/
@[simp, grind =] theorem mem_parentSet_iff {D : Digraph V} {i j : V} :
    i ∈ parentSet D j ↔ D.Adj i j := .rfl

/-- Every vertex has empty parent set in the empty digraph `⊥`. -/
@[simp] theorem parentSet_bot (j : V) :
    parentSet (⊥ : Digraph V) j = ∅ := rfl

/-- A node `j` has empty parent set if and only if `j` is a source (root) node of `D`. -/
theorem parentSet_eq_empty_iff_isSource {D : Digraph V} {j : V} :
    parentSet D j = ∅ ↔ D.IsSource j :=
  Digraph.isSource_iff_inNeighborSet_eq_empty.symm

/-- Predicate asserting that `W : V → V → ℝ` is a weighted adjacency matrix compatible with the
directed graph `D`: entry `W i j` vanishes when `(i, j)` is not an arc of `D` and is nonzero when
`(i, j)` is an arc of `D`. -/
def IsWeightedAdjMatrix (D : Digraph V) (W : V → V → ℝ) : Prop :=
  ∀ i j : V, (¬ D.Adj i j → W i j = 0) ∧ (D.Adj i j → W i j ≠ 0)

/-- Definitional unfolding of `IsWeightedAdjMatrix`. -/
lemma isWeightedAdjMatrix_def (D : Digraph V) (W : V → V → ℝ) :
    IsWeightedAdjMatrix D W =
      ∀ i j : V, (¬ D.Adj i j → W i j = 0) ∧ (D.Adj i j → W i j ≠ 0) := rfl

/-- Characterization of `IsWeightedAdjMatrix`. -/
@[simp, grind =] theorem isWeightedAdjMatrix_iff {D : Digraph V} {W : V → V → ℝ} :
    IsWeightedAdjMatrix D W ↔
      ∀ i j : V, (¬ D.Adj i j → W i j = 0) ∧ (D.Adj i j → W i j ≠ 0) := .rfl

/-- If `W` is a weighted adjacency matrix for `D` and `¬ D.Adj i j`, then `W i j = 0`. -/
theorem IsWeightedAdjMatrix.eq_zero_of_not_adj {D : Digraph V} {W : V → V → ℝ}
    (h : IsWeightedAdjMatrix D W) {i j : V} (hij : ¬ D.Adj i j) :
    W i j = 0 :=
  (h i j).1 hij

/-- If `W` is a weighted adjacency matrix for `D` and `D.Adj i j`, then `W i j ≠ 0`. -/
theorem IsWeightedAdjMatrix.ne_zero_of_adj {D : Digraph V} {W : V → V → ℝ}
    (h : IsWeightedAdjMatrix D W) {i j : V} (hij : D.Adj i j) :
    W i j ≠ 0 :=
  (h i j).2 hij

/-- Under `IsWeightedAdjMatrix D W`, an entry `W i j` is nonzero if and only if `D.Adj i j`. -/
theorem IsWeightedAdjMatrix.ne_zero_iff_adj {D : Digraph V} {W : V → V → ℝ}
    (h : IsWeightedAdjMatrix D W) {i j : V} :
    W i j ≠ 0 ↔ D.Adj i j :=
  ⟨fun hne ↦ by_contra fun hnadj ↦ hne (h.eq_zero_of_not_adj hnadj), h.ne_zero_of_adj⟩

/-- Under `IsWeightedAdjMatrix D W`, an entry `W i j` vanishes if and only if `¬ D.Adj i j`. -/
theorem IsWeightedAdjMatrix.eq_zero_iff_not_adj {D : Digraph V} {W : V → V → ℝ}
    (h : IsWeightedAdjMatrix D W) {i j : V} :
    W i j = 0 ↔ ¬ D.Adj i j :=
  ⟨fun h0 hadj ↦ h.ne_zero_of_adj hadj h0, h.eq_zero_of_not_adj⟩

/-- Every diagonal entry of a weighted adjacency matrix of a loopless digraph vanishes. -/
theorem IsWeightedAdjMatrix.diag_eq_zero_of_isLoopless {D : Digraph V} {W : V → V → ℝ}
    (h : IsWeightedAdjMatrix D W) (hD : D.IsLoopless) (i : V) :
    W i i = 0 :=
  h.eq_zero_of_not_adj (hD.not_adj_self i)

/-- Every diagonal entry of a weighted adjacency matrix of an acyclic digraph vanishes. -/
theorem IsWeightedAdjMatrix.diag_eq_zero_of_isAcyclic {D : Digraph V} {W : V → V → ℝ}
    (h : IsWeightedAdjMatrix D W) (hD : D.IsAcyclic) (i : V) :
    W i i = 0 :=
  h.diag_eq_zero_of_isLoopless hD.isLoopless i

/-- The zero matrix is a weighted adjacency matrix for the empty digraph `⊥`. -/
theorem isWeightedAdjMatrix_bot_zero :
    IsWeightedAdjMatrix (⊥ : Digraph V) (fun _ _ ↦ (0 : ℝ)) :=
  fun _ _ ↦ ⟨fun _ ↦ rfl, False.elim⟩

/-- The parent-weighted linear predictor
$z_j = \mathbf{w}_j^{\mathsf{T}} \mathbf{x}_{\mathcal{P}(j)} =
\sum_{i \in \mathcal{P}_{\mathcal{G}}(j)} W_{i, j} x_i$ at node `j`. -/
noncomputable def linearPredictor [Fintype V] (D : Digraph V) (W : V → V → ℝ) (j : V)
    (x : V → ℝ) : ℝ := by
  classical exact ∑ i : V, if i ∈ D.inNeighborSet j then W i j * x i else 0

/-- Definitional unfolding of `linearPredictor` with classical decidability. -/
lemma linearPredictor_def [Fintype V] (D : Digraph V) (W : V → V → ℝ) (j : V) (x : V → ℝ) :
    linearPredictor D W j x =
      ∑ i : V, @ite ℝ (i ∈ D.inNeighborSet j) (Classical.propDecidable _) (W i j * x i) 0 := rfl

/-- When `W` is a weighted adjacency matrix for `D`, the linear predictor at node `j` equals the
full sum `∑ i : V, W i j * x i` since non-parent weights vanish. -/
theorem linearPredictor_eq_sum [Fintype V] {D : Digraph V} {W : V → V → ℝ}
    (hW : IsWeightedAdjMatrix D W) (j : V) (x : V → ℝ) :
    linearPredictor D W j x = ∑ i : V, W i j * x i := by
  classical
  rw [linearPredictor_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · rw [hW.eq_zero_of_not_adj hi, zero_mul]

/-- At a root node (`D.inNeighborSet j = ∅`), the linear predictor vanishes identically. -/
theorem linearPredictor_eq_zero_of_inNeighborSet_eq_empty [Fintype V] {D : Digraph V}
    (W : V → V → ℝ) {j : V} (hj : D.inNeighborSet j = ∅) (x : V → ℝ) :
    linearPredictor D W j x = 0 := by
  classical
  rw [linearPredictor_def, hj]
  simp

/-- At a source (root) node `D.IsSource j`, the linear predictor vanishes identically. -/
theorem linearPredictor_eq_zero_of_isSource [Fintype V] {D : Digraph V}
    (W : V → V → ℝ) {j : V} (hj : D.IsSource j) (x : V → ℝ) :
    linearPredictor D W j x = 0 :=
  linearPredictor_eq_zero_of_inNeighborSet_eq_empty W
    (Digraph.isSource_iff_inNeighborSet_eq_empty.mp hj) x

/-- At a node `j` with a single parent `i` (`D.inNeighborSet j = {i}`), the linear predictor
reduces to `W i j * x i`. -/
theorem linearPredictor_eq_single_of_inNeighborSet_eq_singleton [Fintype V] {D : Digraph V}
    (W : V → V → ℝ) {i j : V} (hj : D.inNeighborSet j = {i}) (x : V → ℝ) :
    linearPredictor D W j x = W i j * x i := by
  classical
  rw [linearPredictor_def, hj]
  simp

end CausalDAGAndLinearPredictor

/-! ### 2. Normalized Densities, Linear Parametric Models, and Gaussian SEM Recovery -/

section LinearParametricModel

/-- Predicate asserting that `p : ℝ → ℝ` is a strictly positive, Borel-measurable probability
density (or probability mass function) on `Y : Set ℝ` with respect to dominating measure
`μ : Measure ℝ`: `p` is measurable, strictly positive at every `y ∈ Y`, and integrates to `1` over
`Y` (`∫⁻ y in Y, ENNReal.ofReal (p y) ∂μ = 1`). -/
def IsProbDensityOn (Y : Set ℝ) (μ : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  Measurable p ∧ (∀ y ∈ Y, 0 < p y) ∧ (∫⁻ y in Y, ENNReal.ofReal (p y) ∂μ) = 1

/-- Definitional unfolding of `IsProbDensityOn`. -/
lemma isProbDensityOn_def (Y : Set ℝ) (μ : Measure ℝ) (p : ℝ → ℝ) :
    IsProbDensityOn Y μ p =
      (Measurable p ∧ (∀ y ∈ Y, 0 < p y) ∧ (∫⁻ y in Y, ENNReal.ofReal (p y) ∂μ) = 1) := rfl

/-- Characterization of `IsProbDensityOn`. -/
@[simp, grind =] theorem isProbDensityOn_iff {Y : Set ℝ} {μ : Measure ℝ} {p : ℝ → ℝ} :
    IsProbDensityOn Y μ p ↔
      Measurable p ∧ (∀ y ∈ Y, 0 < p y) ∧ (∫⁻ y in Y, ENNReal.ofReal (p y) ∂μ) = 1 := .rfl

/-- Measurability of a probability density `p` satisfying `IsProbDensityOn Y μ p`. -/
theorem IsProbDensityOn.measurable {Y : Set ℝ} {μ : Measure ℝ} {p : ℝ → ℝ}
    (h : IsProbDensityOn Y μ p) : Measurable p := h.1

/-- Strict positivity on `Y` of a probability density `p` satisfying `IsProbDensityOn Y μ p`. -/
theorem IsProbDensityOn.pos {Y : Set ℝ} {μ : Measure ℝ} {p : ℝ → ℝ}
    (h : IsProbDensityOn Y μ p) {y : ℝ} (hy : y ∈ Y) : 0 < p y := h.2.1 y hy

/-- Unit Lebesgue integral `∫⁻ y in Y, ENNReal.ofReal (p y) ∂μ = 1` of `p`. -/
theorem IsProbDensityOn.lintegral_eq_one {Y : Set ℝ} {μ : Measure ℝ} {p : ℝ → ℝ}
    (h : IsProbDensityOn Y μ p) : (∫⁻ y in Y, ENNReal.ofReal (p y) ∂μ) = 1 := h.2.2

/-- Every `p` satisfying `IsProbDensityOn Y μ p` induces a genuine
`MeasureTheory.IsProbabilityMeasure` on `ℝ` via
`(μ.restrict Y).withDensity (fun y ↦ ENNReal.ofReal (p y))`. -/
theorem IsProbDensityOn.isProbabilityMeasure_withDensity {Y : Set ℝ} {μ : Measure ℝ} {p : ℝ → ℝ}
    (h : IsProbDensityOn Y μ p) :
    IsProbabilityMeasure ((μ.restrict Y).withDensity (fun y ↦ ENNReal.ofReal (p y))) :=
  isProbabilityMeasure_iff.mpr (by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact h.lintegral_eq_one)

/-- A Linear Parametric Model (LPM) on a finite vertex type `V` with node parameter types
`Param : V → Type*`, consisting of a directed acyclic graph `graph`, node supports
`support : V → Set ℝ`, node dominating measures `domMeasure : V → Measure ℝ`, an edge-compatible
weighted adjacency matrix `weight`, deterministic parameter link functions `paramLink`, and regular
parametric conditional density or mass functions `condFamily` satisfying `IsProbDensityOn` on each
node's support. -/
structure LinearParametricModel (V : Type*) [Fintype V] (Param : V → Type*) where
  /-- The underlying directed graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$. -/
  graph : Digraph V
  /-- Directed acyclicity of `graph`. -/
  isAcyclic : graph.IsAcyclic
  /-- The support $\mathcal{X}_i \subseteq \mathbb{R}$ of node $i \in \mathcal{V}$. -/
  support : V → Set ℝ
  /-- The dominating measure $\mu_i$ on $\mathbb{R}$ (counting or Lebesgue) for node $i$. -/
  domMeasure : V → Measure ℝ
  /-- The deterministic weighted adjacency matrix $\mathbf{W}_{\mathcal{G}}$. -/
  weight : V → V → ℝ
  /-- Compatibility of `weight` with the edge set of `graph`. -/
  isWeightedAdj : IsWeightedAdjMatrix graph weight
  /-- The deterministic parameter link $\boldsymbol{\theta}_i : \mathbb{R} \to \mathrm{Param}(i)$
  mapping the linear predictor $z_i = \mathbf{w}_i^{\mathsf{T}} \mathbf{x}_{\mathcal{P}(i)}$ to node
  parameters. -/
  paramLink : ∀ i : V, ℝ → Param i
  /-- The regular parametric conditional distribution family $p_i(x_i \mid \boldsymbol{\theta}_i)$
  at node $i$. -/
  condFamily : ∀ i : V, Param i → ℝ → ℝ
  /-- Measurability, strict positivity on `support i`, and unit normalization with respect to
  `domMeasure i` of $p_i(\cdot \mid \boldsymbol{\theta}_i)$. -/
  isProbDensity_condFamily :
    ∀ (i : V) (θ : Param i), IsProbDensityOn (support i) (domMeasure i) (condFamily i θ)

namespace LinearParametricModel
variable {V : Type*} [Fintype V] {Param : V → Type*}

/-- Strict positivity of `S.condFamily i θ` on `S.support i`. -/
theorem condFamily_pos (S : LinearParametricModel V Param) (i : V) (θ : Param i) {x : ℝ}
    (hx : x ∈ S.support i) :
    0 < S.condFamily i θ x :=
  (S.isProbDensity_condFamily i θ).pos hx

/-- The node parameter $\boldsymbol{\theta}_i(z_i)$ evaluated at the parent-weighted linear
predictor $z_i = \mathbf{w}_i^{\mathsf{T}} \mathbf{x}_{\mathcal{P}(i)}$ in an LPM `S`. -/
noncomputable def nodeParam (S : LinearParametricModel V Param) (i : V) (x : V → ℝ) : Param i :=
  S.paramLink i (linearPredictor S.graph S.weight i x)

/-- Definitional unfolding of `LinearParametricModel.nodeParam`. -/
lemma nodeParam_def (S : LinearParametricModel V Param) (i : V) (x : V → ℝ) :
    S.nodeParam i x = S.paramLink i (linearPredictor S.graph S.weight i x) := rfl

/-- Evaluation of `LinearParametricModel.nodeParam`. -/
@[simp, grind =] theorem nodeParam_apply (S : LinearParametricModel V Param) (i : V) (x : V → ℝ) :
    S.nodeParam i x = S.paramLink i (linearPredictor S.graph S.weight i x) := rfl

/-- The conditional density or probability mass $p_i(x_i \mid \boldsymbol{\theta}_i(z_i))$ of node
`i` given its parent values in `x`. -/
noncomputable def nodeCond (S : LinearParametricModel V Param) (i : V) (x : V → ℝ) : ℝ :=
  S.condFamily i (S.nodeParam i x) (x i)

/-- Definitional unfolding of `LinearParametricModel.nodeCond`. -/
lemma nodeCond_def (S : LinearParametricModel V Param) (i : V) (x : V → ℝ) :
    S.nodeCond i x = S.condFamily i (S.nodeParam i x) (x i) := rfl

/-- Evaluation of `LinearParametricModel.nodeCond`. -/
@[simp, grind =] theorem nodeCond_apply (S : LinearParametricModel V Param) (i : V) (x : V → ℝ) :
    S.nodeCond i x = S.condFamily i (S.paramLink i (linearPredictor S.graph S.weight i x)) (x i) :=
  rfl

/-- Strict positivity of `S.nodeCond i x` when `x i ∈ S.support i`. -/
theorem nodeCond_pos (S : LinearParametricModel V Param) (i : V) {x : V → ℝ}
    (hx : x i ∈ S.support i) :
    0 < S.nodeCond i x :=
  S.condFamily_pos i (S.nodeParam i x) hx

/-- For every parent configuration `x`, the conditional distribution `y ↦ S.condFamily i
(S.nodeParam i x) y` is a normalized probability density on `(S.support i, S.domMeasure i)`. -/
theorem isProbDensityOn_nodeParam (S : LinearParametricModel V Param) (i : V) (x : V → ℝ) :
    IsProbDensityOn (S.support i) (S.domMeasure i) (S.condFamily i (S.nodeParam i x)) :=
  S.isProbDensity_condFamily i (S.nodeParam i x)

/-- The Cartesian-product joint support $\prod_{i \in \mathcal{V}} \mathcal{X}_i$ of a linear
parametric model `S`. -/
def jointSupport (S : LinearParametricModel V Param) : Set (V → ℝ) :=
  {x | ∀ i : V, x i ∈ S.support i}

/-- Definitional unfolding of `LinearParametricModel.jointSupport`. -/
lemma jointSupport_def (S : LinearParametricModel V Param) :
    S.jointSupport = {x | ∀ i : V, x i ∈ S.support i} := rfl

/-- Membership characterization for `LinearParametricModel.jointSupport`. -/
@[simp, grind =] theorem mem_jointSupport_iff {S : LinearParametricModel V Param} {x : V → ℝ} :
    x ∈ S.jointSupport ↔ ∀ i : V, x i ∈ S.support i := .rfl

/-- The Markov-factorized joint distribution $p(\mathbf{x}) = \prod_{i \in \mathcal{V}}
p_i(x_i \mid \mathbf{x}_{\mathcal{P}(i)})$ induced by a linear parametric model `S`. -/
noncomputable def jointDist (S : LinearParametricModel V Param) (x : V → ℝ) : ℝ :=
  ∏ i : V, S.nodeCond i x

/-- Definitional unfolding of `LinearParametricModel.jointDist`. -/
lemma jointDist_def (S : LinearParametricModel V Param) (x : V → ℝ) :
    S.jointDist x = ∏ i : V, S.nodeCond i x := rfl

/-- The Markov-factorized joint distribution `S.jointDist x` is strictly positive on
`S.jointSupport`. -/
theorem jointDist_pos (S : LinearParametricModel V Param) {x : V → ℝ}
    (hx : x ∈ S.jointSupport) :
    0 < S.jointDist x :=
  Finset.prod_pos fun i _ ↦ S.nodeCond_pos i (hx i)

end LinearParametricModel

/-- The one-dimensional Gaussian conditional density
$(2\pi \sigma^2)^{-1/2} \exp(-(x - z)^2 / (2\sigma^2))$ with mean $z$ and scale parameter $\sigma$,
defined via `ProbabilityTheory.gaussianPDFReal`. -/
noncomputable def gaussianCondDensity (σ z x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal z ⟨σ ^ 2, sq_nonneg σ⟩ x

/-- Definitional unfolding of `gaussianCondDensity`. -/
lemma gaussianCondDensity_def (σ z x : ℝ) :
    gaussianCondDensity σ z x =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * σ ^ 2)) := rfl

/-- The centered Gaussian noise density $(2\pi \sigma^2)^{-1/2} \exp(-\varepsilon^2 / (2\sigma^2))$
of an exogenous additive noise term $\varepsilon \sim \mathcal{N}(0, \sigma^2)$. -/
noncomputable def gaussianNoiseDensity (σ ε : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ ε

/-- Definitional unfolding of `gaussianNoiseDensity`. -/
lemma gaussianNoiseDensity_def (σ ε : ℝ) :
    gaussianNoiseDensity σ ε =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  change gaussianCondDensity σ 0 ε = _
  simpa [sub_zero] using gaussianCondDensity_def σ 0 ε

/-- For $\sigma \ne 0$, the Gaussian conditional density `gaussianCondDensity σ z x` is strictly
positive for all $z, x \in \mathbb{R}$. -/
theorem gaussianCondDensity_pos {σ : ℝ} (hσ : σ ≠ 0) (z x : ℝ) :
    0 < gaussianCondDensity σ z x :=
  ProbabilityTheory.gaussianPDFReal_pos z _ x fun h0 ↦
    pow_ne_zero 2 hσ (congrArg NNReal.toReal h0)

/-- For $\sigma \ne 0$ and any mean $z \in \mathbb{R}$, `gaussianCondDensity σ z` is a normalized
probability density on `Set.univ` with respect to Lebesgue `volume`. -/
theorem isProbDensityOn_gaussianCondDensity {σ : ℝ} (hσ : σ ≠ 0) (z : ℝ) :
    IsProbDensityOn Set.univ volume (gaussianCondDensity σ z) := by
  refine ⟨ProbabilityTheory.measurable_gaussianPDFReal z _,
    fun x _ ↦ gaussianCondDensity_pos hσ z x, ?_⟩
  rw [Measure.restrict_univ]
  exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one z fun h0 ↦
    pow_ne_zero 2 hσ (congrArg NNReal.toReal h0)

/-- The Gaussian LPM node conditional density with mean equal to the linear predictor $z$ and
variance $\sigma^2$ coincides identically with the density of the additive-noise linear Gaussian
structural equation model $X = z + \varepsilon$ evaluated at the residual $\varepsilon = x - z$. -/
@[simp, grind =] theorem gaussianCondDensity_eq_gaussianNoiseDensity_sub (σ z x : ℝ) :
    gaussianCondDensity σ z x = gaussianNoiseDensity σ (x - z) := by
  rw [gaussianCondDensity_def, gaussianNoiseDensity_def]

/-- The canonical linear Gaussian structural equation model with acyclic graph `D`, weighted
adjacency matrix `W`, and node standard deviations `σ : V → ℝ` ($\sigma_i \ne 0$) realized as a
`LinearParametricModel` with full real support $\mathcal{X}_i = \mathbb{R}$, Lebesgue dominating
measure `volume`, and identity parameter link $\theta_i(z_i) = z_i$. -/
noncomputable def gaussianLPM {V : Type*} [Fintype V] (D : Digraph V) (hD : D.IsAcyclic)
    (W : V → V → ℝ) (hW : IsWeightedAdjMatrix D W) (σ : V → ℝ) (hσ : ∀ i, σ i ≠ 0) :
    LinearParametricModel V (fun _ ↦ ℝ) where
  graph := D
  isAcyclic := hD
  support _ := Set.univ
  domMeasure _ := volume
  weight := W
  isWeightedAdj := hW
  paramLink _ := id
  condFamily i z x := gaussianCondDensity (σ i) z x
  isProbDensity_condFamily i z := isProbDensityOn_gaussianCondDensity (hσ i) z

/-- In `gaussianLPM`, the node conditional at node `i` equals the centered Gaussian noise density
evaluated at the linear-SEM residual $x_i - \mathbf{w}_i^{\mathsf{T}} \mathbf{x}_{\mathcal{P}(i)}$.
-/
theorem gaussianLPM_nodeCond_eq_gaussianNoiseDensity {V : Type*} [Fintype V] (D : Digraph V)
    (hD : D.IsAcyclic) (W : V → V → ℝ) (hW : IsWeightedAdjMatrix D W) (σ : V → ℝ)
    (hσ : ∀ i, σ i ≠ 0) (i : V) (x : V → ℝ) :
    (gaussianLPM D hD W hW σ hσ).nodeCond i x =
      gaussianNoiseDensity (σ i) (x i - linearPredictor D W i x) := by
  simp [gaussianLPM]

end LinearParametricModel

/-! ### 3. Ordered-Logit Ordinal Model and Logistic Calculus -/

section OrderedLogitModel

/-- Strict positivity of $1 + e^z$ for every $z \in \mathbb{R}$. -/
private lemma one_add_exp_pos (z : ℝ) : 0 < 1 + Real.exp z := by positivity

/-- Strict positivity of $e^a + e^b$ for all $a, b \in \mathbb{R}$. -/
private lemma exp_add_exp_pos (a b : ℝ) : 0 < Real.exp a + Real.exp b := by positivity

/-- Exponential quotient representation $\sigma(z) = e^z / (1 + e^z)$. -/
theorem sigmoid_eq_exp_div (z : ℝ) :
    Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
  rw [Real.sigmoid_def, Real.exp_neg, ← one_div]
  have h1 : 0 < Real.exp z := Real.exp_pos z
  have h2 : 0 < 1 + Real.exp z := one_add_exp_pos z
  field_simp
  ring

/-- Shifted exponential quotient representation $\sigma(\gamma - z) = e^\gamma / (e^\gamma + e^z)$.
-/
theorem sigmoid_sub_eq_exp_div (γ z : ℝ) :
    Real.sigmoid (γ - z) = Real.exp γ / (Real.exp γ + Real.exp z) := by
  rw [Real.sigmoid_def, neg_sub, Real.exp_sub, ← one_div]
  have h1 : 0 < Real.exp γ := Real.exp_pos γ
  have h2 : 0 < Real.exp γ + Real.exp z := exp_add_exp_pos γ z
  field_simp

/-- Shifted complement exponential representation
$1 - \sigma(\gamma - z) = e^z / (e^\gamma + e^z)$. -/
theorem one_sub_sigmoid_sub_eq_exp_div (γ z : ℝ) :
    1 - Real.sigmoid (γ - z) = Real.exp z / (Real.exp γ + Real.exp z) := by
  rw [sigmoid_sub_eq_exp_div]
  have h : 0 < Real.exp γ + Real.exp z := exp_add_exp_pos γ z
  field_simp
  ring

/-- Difference of two shifted sigmoids in common-denominator exponential form:
$\sigma(\gamma_2 - z) - \sigma(\gamma_1 - z) =
(e^{\gamma_2} - e^{\gamma_1}) e^z / ((e^{\gamma_1} + e^z)(e^{\gamma_2} + e^z))$. -/
theorem sigmoid_sub_sigmoid_sub (γ₁ γ₂ z : ℝ) :
    Real.sigmoid (γ₂ - z) - Real.sigmoid (γ₁ - z) =
      (Real.exp γ₂ - Real.exp γ₁) * Real.exp z /
        ((Real.exp γ₁ + Real.exp z) * (Real.exp γ₂ + Real.exp z)) := by
  rw [sigmoid_sub_eq_exp_div γ₂ z, sigmoid_sub_eq_exp_div γ₁ z]
  have h1 : 0 < Real.exp γ₁ + Real.exp z := exp_add_exp_pos γ₁ z
  have h2 : 0 < Real.exp γ₂ + Real.exp z := exp_add_exp_pos γ₂ z
  field_simp
  ring

/-- Difference of two shifted sigmoids with reversed denominator factor order:
$\sigma(\gamma_2 - z) - \sigma(\gamma_1 - z) =
(e^{\gamma_2} - e^{\gamma_1}) e^z / ((e^{\gamma_2} + e^z)(e^{\gamma_1} + e^z))$. -/
private lemma sigmoid_sub_sigmoid_sub' (γ₁ γ₂ z : ℝ) :
    Real.sigmoid (γ₂ - z) - Real.sigmoid (γ₁ - z) =
      (Real.exp γ₂ - Real.exp γ₁) * Real.exp z /
        ((Real.exp γ₂ + Real.exp z) * (Real.exp γ₁ + Real.exp z)) := by
  rw [sigmoid_sub_sigmoid_sub, mul_comm (Real.exp γ₁ + Real.exp z)]

/-- The logistic log-partition function $z \mapsto \log(1 + e^z)$ is strictly convex on
$\mathbb{R}$. -/
theorem strictConvexOn_log_one_add_exp :
    StrictConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.log (1 + Real.exp z)) := by
  have hdiff : Differentiable ℝ (fun z : ℝ ↦ Real.log (1 + Real.exp z)) :=
    fun z ↦ (Real.hasDerivAt_log_one_add_exp z).differentiableAt
  have hderiv : deriv (fun z : ℝ ↦ Real.log (1 + Real.exp z)) = Real.sigmoid := by
    ext z
    exact (Real.hasDerivAt_log_one_add_exp z).deriv
  apply StrictMono.strictConvexOn_univ_of_deriv hdiff.continuous
  rw [hderiv]
  exact Real.sigmoid_strictMono

/-- Predicate asserting that $\pi : \mathbb{N} \to \mathbb{R}$ is a strictly positive categorical
probability distribution on $\{1, \dots, s\}$ with $s \ge 2$. -/
def IsCategoricalDist (s : ℕ) (π : ℕ → ℝ) : Prop :=
  2 ≤ s ∧ (∀ x ∈ Finset.Icc 1 s, 0 < π x) ∧ ∑ x ∈ Finset.Icc 1 s, π x = 1

/-- Definitional unfolding of `IsCategoricalDist`. -/
lemma isCategoricalDist_def (s : ℕ) (π : ℕ → ℝ) :
    IsCategoricalDist s π =
      (2 ≤ s ∧ (∀ x ∈ Finset.Icc 1 s, 0 < π x) ∧ ∑ x ∈ Finset.Icc 1 s, π x = 1) := rfl

/-- Characterization of `IsCategoricalDist`. -/
@[simp, grind =] theorem isCategoricalDist_iff {s : ℕ} {π : ℕ → ℝ} :
    IsCategoricalDist s π ↔
      2 ≤ s ∧ (∀ x ∈ Finset.Icc 1 s, 0 < π x) ∧ ∑ x ∈ Finset.Icc 1 s, π x = 1 := .rfl

/-- A categorical distribution has at least $2$ categories. -/
theorem IsCategoricalDist.two_le {s : ℕ} {π : ℕ → ℝ} (h : IsCategoricalDist s π) :
    2 ≤ s := h.1

/-- Category probabilities of a categorical distribution are strictly positive on
$\{1, \dots, s\}$. -/
theorem IsCategoricalDist.pos {s : ℕ} {π : ℕ → ℝ} (h : IsCategoricalDist s π) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 s) :
    0 < π x := h.2.1 x hx

/-- Category probabilities of a categorical distribution sum to $1$ over $\{1, \dots, s\}$. -/
theorem IsCategoricalDist.sum_eq_one {s : ℕ} {π : ℕ → ℝ} (h : IsCategoricalDist s π) :
    ∑ x ∈ Finset.Icc 1 s, π x = 1 := h.2.2

/-- Predicate asserting that $\gamma : \mathbb{N} \to \mathbb{R}$ is a sequence of strictly ordered
cutpoints $\gamma_1 < \gamma_2 < \dots < \gamma_{s-1}$ for an $s$-category ordinal model with
$s \ge 2$. -/
def IsOrderedCutpoints (s : ℕ) (γ : ℕ → ℝ) : Prop :=
  2 ≤ s ∧ StrictMonoOn γ (Set.Icc 1 (s - 1))

/-- Definitional unfolding of `IsOrderedCutpoints`. -/
lemma isOrderedCutpoints_def (s : ℕ) (γ : ℕ → ℝ) :
    IsOrderedCutpoints s γ = (2 ≤ s ∧ StrictMonoOn γ (Set.Icc 1 (s - 1))) := rfl

/-- Characterization of `IsOrderedCutpoints`. -/
@[simp, grind =] theorem isOrderedCutpoints_iff {s : ℕ} {γ : ℕ → ℝ} :
    IsOrderedCutpoints s γ ↔ 2 ≤ s ∧ StrictMonoOn γ (Set.Icc 1 (s - 1)) := .rfl

/-- An ordered cutpoint sequence has $s \ge 2$ categories. -/
theorem IsOrderedCutpoints.two_le {s : ℕ} {γ : ℕ → ℝ} (h : IsOrderedCutpoints s γ) :
    2 ≤ s := h.1

/-- Strict monotonicity of $\gamma$ on $\{1, \dots, s - 1\}$. -/
theorem IsOrderedCutpoints.strictMonoOn {s : ℕ} {γ : ℕ → ℝ} (h : IsOrderedCutpoints s γ) :
    StrictMonoOn γ (Set.Icc 1 (s - 1)) := h.2

/-- Under `IsOrderedCutpoints s γ`, $\gamma_i < \gamma_j$ whenever $1 \le i < j \le s - 1$. -/
theorem IsOrderedCutpoints.lt_of_lt {s : ℕ} {γ : ℕ → ℝ} (h : IsOrderedCutpoints s γ)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ s - 1) :
    γ i < γ j :=
  h.2 ⟨hi, hij.le.trans hj⟩ ⟨hi.trans hij.le, hj⟩ hij

/-- Under `IsOrderedCutpoints s γ`, $\gamma_i \le \gamma_j$ whenever $1 \le i \le j \le s - 1$. -/
theorem IsOrderedCutpoints.le_of_le {s : ℕ} {γ : ℕ → ℝ} (h : IsOrderedCutpoints s γ)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ s - 1) :
    γ i ≤ γ j :=
  h.2.monotoneOn ⟨hi, hij.trans hj⟩ ⟨hi.trans hij, hj⟩ hij

/-- Under `IsOrderedCutpoints s γ`, adjacent cutpoints satisfy $\gamma_k < \gamma_{k+1}$ for
$1 \le k$ and $k + 1 \le s - 1$. -/
theorem IsOrderedCutpoints.lt_succ {s : ℕ} {γ : ℕ → ℝ} (h : IsOrderedCutpoints s γ)
    {k : ℕ} (hk1 : 1 ≤ k) (hks : k + 1 ≤ s - 1) :
    γ k < γ (k + 1) :=
  h.lt_of_lt hk1 (Nat.lt_succ_self k) hks

/-- Cumulative probability $\sigma(\gamma_k - z)$ in the $s$-category ordered-logit model with
boundary conventions $\sigma(\gamma_0 - z) = 0$ and $\sigma(\gamma_k - z) = 1$ for $k \ge s$. -/
noncomputable def ordinalCumProb (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k < s then Real.sigmoid (γ k - z) else 1

/-- Definitional unfolding of `ordinalCumProb`. -/
lemma ordinalCumProb_def (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    ordinalCumProb s γ z k =
      if k = 0 then 0 else if k < s then Real.sigmoid (γ k - z) else 1 := rfl

/-- Boundary convention $\sigma(\gamma_0 - z) = 0$ at $k = 0$. -/
@[simp, grind =] theorem ordinalCumProb_zero (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) :
    ordinalCumProb s γ z 0 = 0 := rfl

/-- For $0 < k < s$, `ordinalCumProb s γ z k` equals $\sigma(\gamma_k - z)$. -/
theorem ordinalCumProb_of_pos_of_lt {s : ℕ} (γ : ℕ → ℝ) (z : ℝ) {k : ℕ}
    (hk0 : 0 < k) (hks : k < s) :
    ordinalCumProb s γ z k = Real.sigmoid (γ k - z) := by
  rw [ordinalCumProb_def]
  split_ifs <;> first | rfl | omega

/-- For $0 < s \le k$, `ordinalCumProb s γ z k = 1` (boundary convention $\gamma_s = +\infty$). -/
theorem ordinalCumProb_of_ge {s : ℕ} (γ : ℕ → ℝ) (z : ℝ) {k : ℕ}
    (hs : 0 < s) (hks : s ≤ k) :
    ordinalCumProb s γ z k = 1 := by
  rw [ordinalCumProb_def]
  split_ifs <;> first | rfl | omega

/-- At $k = s > 0$, `ordinalCumProb s γ z s = 1`. -/
@[simp] theorem ordinalCumProb_self {s : ℕ} (γ : ℕ → ℝ) (z : ℝ) (hs : 0 < s) :
    ordinalCumProb s γ z s = 1 :=
  ordinalCumProb_of_ge γ z hs le_rfl

/-- Category probability $p(X = x \mid z) = \sigma(\gamma_x - z) - \sigma(\gamma_{x-1} - z)$ in the
$s$-category ordered-logit cumulative link model at linear predictor $z$. -/
noncomputable def orderedLogitProb (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) (x : ℕ) : ℝ :=
  ordinalCumProb s γ z x - ordinalCumProb s γ z (x - 1)

/-- Definitional unfolding of `orderedLogitProb`. -/
lemma orderedLogitProb_def (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) (x : ℕ) :
    orderedLogitProb s γ z x = ordinalCumProb s γ z x - ordinalCumProb s γ z (x - 1) := rfl

/-- Ordered-logit conditional probability $p(X = x \mid Y = y) = \sigma(\gamma_x - wy) -
\sigma(\gamma_{x-1} - wy)$ given a scalar parent value $y$ with edge weight $w$. -/
noncomputable def orderedLogitCondProb (s : ℕ) (γ : ℕ → ℝ) (w : ℝ) (y : ℝ) (x : ℕ) : ℝ :=
  orderedLogitProb s γ (w * y) x

/-- Definitional unfolding of `orderedLogitCondProb`. -/
lemma orderedLogitCondProb_def (s : ℕ) (γ : ℕ → ℝ) (w : ℝ) (y : ℝ) (x : ℕ) :
    orderedLogitCondProb s γ w y x = orderedLogitProb s γ (w * y) x := rfl

/-- Evaluation of `orderedLogitCondProb`. -/
@[simp, grind =] theorem orderedLogitCondProb_apply (s : ℕ) (γ : ℕ → ℝ) (w : ℝ) (y : ℝ) (x : ℕ) :
    orderedLogitCondProb s γ w y x = orderedLogitProb s γ (w * y) x := rfl

/-- For $s \ge 2$, the category-$1$ ordered-logit probability is $\sigma(\gamma_1 - z)$. -/
theorem orderedLogitProb_one {s : ℕ} (hs : 2 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    orderedLogitProb s γ z 1 = Real.sigmoid (γ 1 - z) := by
  rw [orderedLogitProb_def, Nat.sub_self, ordinalCumProb_zero, sub_zero,
    ordinalCumProb_of_pos_of_lt γ z Nat.one_pos (by omega)]

/-- For $s \ge 2$, the category-$1$ ordered-logit probability has the exponential closed form
$e^{\gamma_1} / (e^{\gamma_1} + e^z)$. -/
theorem orderedLogitProb_one_eq_exp_div {s : ℕ} (hs : 2 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    orderedLogitProb s γ z 1 = Real.exp (γ 1) / (Real.exp (γ 1) + Real.exp z) := by
  rw [orderedLogitProb_one hs, sigmoid_sub_eq_exp_div]

/-- For interior categories $2 \le x < s$, `orderedLogitProb s γ z x` equals
$\sigma(\gamma_x - z) - \sigma(\gamma_{x-1} - z)$. -/
theorem orderedLogitProb_of_lt {s : ℕ} (γ : ℕ → ℝ) (z : ℝ) {x : ℕ}
    (hx : 2 ≤ x) (hxs : x < s) :
    orderedLogitProb s γ z x = Real.sigmoid (γ x - z) - Real.sigmoid (γ (x - 1) - z) := by
  rw [orderedLogitProb_def, ordinalCumProb_of_pos_of_lt γ z (by omega) hxs,
    ordinalCumProb_of_pos_of_lt γ z (by omega) (by omega)]

/-- For $s \ge 3$, the category-$2$ ordered-logit probability is
$\sigma(\gamma_2 - z) - \sigma(\gamma_1 - z)$. -/
theorem orderedLogitProb_two {s : ℕ} (hs : 3 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    orderedLogitProb s γ z 2 = Real.sigmoid (γ 2 - z) - Real.sigmoid (γ 1 - z) :=
  orderedLogitProb_of_lt γ z le_rfl hs

/-- For $s \ge 3$, the category-$2$ ordered-logit probability has the exponential closed form
$(e^{\gamma_2} - e^{\gamma_1}) e^z / ((e^{\gamma_1} + e^z)(e^{\gamma_2} + e^z))$. -/
theorem orderedLogitProb_two_eq_exp_div {s : ℕ} (hs : 3 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    orderedLogitProb s γ z 2 =
      (Real.exp (γ 2) - Real.exp (γ 1)) * Real.exp z /
        ((Real.exp (γ 1) + Real.exp z) * (Real.exp (γ 2) + Real.exp z)) := by
  rw [orderedLogitProb_two hs, sigmoid_sub_sigmoid_sub]

/-- For $s \ge 2$, the top-category ($x = s$) ordered-logit probability is
$1 - \sigma(\gamma_{s-1} - z)$. -/
theorem orderedLogitProb_last {s : ℕ} (hs : 2 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    orderedLogitProb s γ z s = 1 - Real.sigmoid (γ (s - 1) - z) := by
  rw [orderedLogitProb_def, ordinalCumProb_self γ z (by omega),
    ordinalCumProb_of_pos_of_lt γ z (by omega) (by omega)]

/-- For $s \ge 2$, the top-category ($x = s$) ordered-logit probability has the exponential closed
form $e^z / (e^{\gamma_{s-1}} + e^z)$. -/
theorem orderedLogitProb_last_eq_exp_div {s : ℕ} (hs : 2 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    orderedLogitProb s γ z s = Real.exp z / (Real.exp (γ (s - 1)) + Real.exp z) := by
  rw [orderedLogitProb_last hs, one_sub_sigmoid_sub_eq_exp_div]

/-- For $s \ge 3$, the penultimate-category ($x = s - 1$) ordered-logit probability is
$\sigma(\gamma_{s-1} - z) - \sigma(\gamma_{s-2} - z)$. -/
theorem orderedLogitProb_pred_last {s : ℕ} (hs : 3 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    orderedLogitProb s γ z (s - 1) =
      Real.sigmoid (γ (s - 1) - z) - Real.sigmoid (γ (s - 2) - z) := by
  have hsub : s - 1 - 1 = s - 2 := by omega
  rw [orderedLogitProb_of_lt γ z (by omega) (by omega), hsub]

/-- For $s \ge 3$, the penultimate-category ($x = s - 1$) ordered-logit probability has the
exponential closed form
$(e^{\gamma_{s-1}} - e^{\gamma_{s-2}}) e^z / ((e^{\gamma_{s-1}} + e^z)(e^{\gamma_{s-2}} + e^z))$.
-/
theorem orderedLogitProb_pred_last_eq_exp_div {s : ℕ} (hs : 3 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    orderedLogitProb s γ z (s - 1) =
      (Real.exp (γ (s - 1)) - Real.exp (γ (s - 2))) * Real.exp z /
        ((Real.exp (γ (s - 1)) + Real.exp z) * (Real.exp (γ (s - 2)) + Real.exp z)) := by
  rw [orderedLogitProb_pred_last hs, sigmoid_sub_sigmoid_sub']

/-- When `IsOrderedCutpoints s γ` holds, every category probability `orderedLogitProb s γ z x` for
$x \in \{1, \dots, s\}$ is strictly positive. -/
theorem orderedLogitProb_pos {s : ℕ} {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ) (z : ℝ)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 s) :
    0 < orderedLogitProb s γ z x := by
  have hs : 2 ≤ s := hγ.two_le
  rcases Finset.mem_Icc.mp hx with ⟨hx1, hxs⟩
  rcases eq_or_lt_of_le hx1 with rfl | hx2
  · rw [orderedLogitProb_one hs]
    exact Real.sigmoid_pos _
  · rcases eq_or_lt_of_le hxs with rfl | hxlt
    · rw [orderedLogitProb_last hs, sub_pos]
      exact Real.sigmoid_lt_one _
    · rw [orderedLogitProb_of_lt γ z hx2 hxlt, sub_pos]
      apply Real.sigmoid_strictMono
      have hcut : γ (x - 1) < γ x := hγ.lt_of_lt (by omega) (by omega) (by omega)
      linarith

/-- Telescoping sum of `orderedLogitProb s γ z x` over $x \in \{1, \dots, k\}$. -/
theorem sum_Icc_orderedLogitProb (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    ∑ x ∈ Finset.Icc 1 k, orderedLogitProb s γ z x = ordinalCumProb s γ z k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotMem, ih, orderedLogitProb_def, Nat.add_sub_cancel,
      sub_add_cancel]

/-- For $s \ge 1$, the ordered-logit probabilities `orderedLogitProb s γ z x` sum to $1$ over
$x \in \{1, \dots, s\}$. -/
theorem sum_orderedLogitProb {s : ℕ} (hs : 1 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    ∑ x ∈ Finset.Icc 1 s, orderedLogitProb s γ z x = 1 := by
  rw [sum_Icc_orderedLogitProb, ordinalCumProb_self γ z hs]

/-- Under `IsOrderedCutpoints s γ`, `orderedLogitProb s γ z` forms a valid categorical probability
distribution on $\{1, \dots, s\}$ for every linear predictor $z \in \mathbb{R}$. -/
theorem isCategoricalDist_orderedLogitProb {s : ℕ} {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ)
    (z : ℝ) :
    IsCategoricalDist s (orderedLogitProb s γ z) :=
  ⟨hγ.two_le, fun _ hx ↦ orderedLogitProb_pos hγ z hx,
    sum_orderedLogitProb (by linarith [hγ.two_le]) γ z⟩

/-- Under `IsOrderedCutpoints s γ`, `orderedLogitCondProb s γ w y x > 0` for all
$x \in \{1, \dots, s\}$ and $y \in \mathbb{R}$. -/
theorem orderedLogitCondProb_pos {s : ℕ} {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ) (w y : ℝ)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 s) :
    0 < orderedLogitCondProb s γ w y x :=
  orderedLogitProb_pos hγ (w * y) hx

/-- For $s \ge 1$, `∑ x ∈ Finset.Icc 1 s, orderedLogitCondProb s γ w y x = 1`. -/
theorem sum_orderedLogitCondProb {s : ℕ} (hs : 1 ≤ s) (γ : ℕ → ℝ) (w y : ℝ) :
    ∑ x ∈ Finset.Icc 1 s, orderedLogitCondProb s γ w y x = 1 :=
  sum_orderedLogitProb hs γ (w * y)

/-- Under `IsOrderedCutpoints s γ`, `orderedLogitCondProb s γ w y` is a categorical distribution on
$\{1, \dots, s\}$ for every $w, y \in \mathbb{R}$. -/
theorem isCategoricalDist_orderedLogitCondProb {s : ℕ} {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ)
    (w y : ℝ) :
    IsCategoricalDist s (orderedLogitCondProb s γ w y) :=
  isCategoricalDist_orderedLogitProb hγ (w * y)

end OrderedLogitModel

/-! ### 4. Regular One-Parameter Exponential-Family Node Conditionals -/

section OneParamExponentialFamily

/-- Predicate asserting that a natural-parameter link function $\eta : \mathbb{R} \to \mathbb{R}$ is
strictly monotone (either strictly increasing or strictly decreasing). -/
def IsStrictlyMonotoneLink (η : ℝ → ℝ) : Prop :=
  StrictMono η ∨ StrictAnti η

/-- Definitional unfolding of `IsStrictlyMonotoneLink`. -/
lemma isStrictlyMonotoneLink_def (η : ℝ → ℝ) :
    IsStrictlyMonotoneLink η = (StrictMono η ∨ StrictAnti η) := rfl

/-- Characterization of `IsStrictlyMonotoneLink`. -/
@[simp, grind =] theorem isStrictlyMonotoneLink_iff {η : ℝ → ℝ} :
    IsStrictlyMonotoneLink η ↔ StrictMono η ∨ StrictAnti η := .rfl

/-- The canonical identity link $\eta(z) = z$ is strictly monotone. -/
theorem isStrictlyMonotoneLink_id : IsStrictlyMonotoneLink (id : ℝ → ℝ) :=
  .inl strictMono_id

/-- Every strictly monotone link function $\eta : \mathbb{R} \to \mathbb{R}$ is injective. -/
theorem IsStrictlyMonotoneLink.injective {η : ℝ → ℝ} (hη : IsStrictlyMonotoneLink η) :
    Injective η :=
  hη.elim StrictMono.injective StrictAnti.injective

/-- For a strictly monotone link $\eta$ and $a \ne b$, $\eta(a) - \eta(b) \ne 0$. -/
theorem IsStrictlyMonotoneLink.sub_ne_zero {η : ℝ → ℝ} (hη : IsStrictlyMonotoneLink η)
    {a b : ℝ} (hab : a ≠ b) :
    η a - η b ≠ 0 :=
  _root_.sub_ne_zero.mpr (hη.injective.ne hab)

/-- For a strictly monotone link $\eta$, nonzero weight $w \ne 0$, and $u_1 < v_1$, $u_2 < v_2$, the
increments $\eta(w v_1) - \eta(w u_1)$ and $\eta(w v_2) - \eta(w u_2)$ share the same strict sign,
so their product is strictly positive. -/
theorem IsStrictlyMonotoneLink.mul_sub_pos {η : ℝ → ℝ} (hη : IsStrictlyMonotoneLink η)
    {w u₁ v₁ u₂ v₂ : ℝ} (hw : w ≠ 0) (h₁ : u₁ < v₁) (h₂ : u₂ < v₂) :
    0 < (η (w * v₁) - η (w * u₁)) * (η (w * v₂) - η (w * u₂)) := by
  rcases lt_or_gt_of_ne hw with hwlt | hwgt
  · have h1 : w * v₁ < w * u₁ := mul_lt_mul_of_neg_left h₁ hwlt
    have h2 : w * v₂ < w * u₂ := mul_lt_mul_of_neg_left h₂ hwlt
    rcases hη with hmono | hanti
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hmono h1)) (sub_neg.mpr (hmono h2))
    · exact mul_pos (sub_pos.mpr (hanti h1)) (sub_pos.mpr (hanti h2))
  · have h1 : w * u₁ < w * v₁ := mul_lt_mul_of_pos_left h₁ hwgt
    have h2 : w * u₂ < w * v₂ := mul_lt_mul_of_pos_left h₂ hwgt
    rcases hη with hmono | hanti
    · exact mul_pos (sub_pos.mpr (hmono h1)) (sub_pos.mpr (hmono h2))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hanti h1)) (sub_neg.mpr (hanti h2))

/-- A regular one-parameter exponential-family conditional distribution
$p(y \mid z) = H(y) \exp(\eta(z) T(y) - a(\eta(z)))$ on Borel support
$\mathcal{Y} \subseteq \mathbb{R}$ with dominating measure $\mu$, strictly positive measurable base
measure $H$, minimal (non-constant on $\mathcal{Y}$) measurable sufficient statistic $T$, strictly
monotone natural-parameter link $\eta$, and log-partition function $a$ normalizing the conditional
density to $1$ on $\mathcal{Y}$ with respect to $\mu$ for every linear predictor $z \in \mathbb{R}$.
-/
structure OneParamExpFamily where
  /-- The Borel support $\mathcal{Y} \subseteq \mathbb{R}$ of the exponential-family node. -/
  support : Set ℝ
  /-- Borel measurability of `support`. -/
  measurableSet_support : MeasurableSet support
  /-- The dominating measure $\mu$ on $\mathbb{R}$ (counting measure or Lebesgue `volume`). -/
  domMeasure : Measure ℝ
  /-- The base measure density or weight $H : \mathbb{R} \to \mathbb{R}$. -/
  baseMeasure : ℝ → ℝ
  /-- Measurability of `baseMeasure`. -/
  measurable_baseMeasure : Measurable baseMeasure
  /-- Strict positivity of the base measure $H$ on `support`. -/
  baseMeasure_pos : ∀ y ∈ support, 0 < baseMeasure y
  /-- The sufficient statistic $T : \mathbb{R} \to \mathbb{R}$. -/
  suffStat : ℝ → ℝ
  /-- Measurability of `suffStat`. -/
  measurable_suffStat : Measurable suffStat
  /-- Minimality of the sufficient statistic: $T$ is not constant on `support`. -/
  suffStat_nonconst : ∃ y₁ ∈ support, ∃ y₂ ∈ support, suffStat y₁ ≠ suffStat y₂
  /-- The deterministic link $\eta : \mathbb{R} \to \mathbb{R}$ mapping the linear predictor to the
  natural parameter. -/
  link : ℝ → ℝ
  /-- Strict monotonicity of the natural-parameter link $\eta$. -/
  isStrictlyMonotone_link : IsStrictlyMonotoneLink link
  /-- The log-partition function $a : \mathbb{R} \to \mathbb{R}$. -/
  logPartition : ℝ → ℝ
  /-- Unit conditional normalization: for every linear predictor $z \in \mathbb{R}$,
  $\int_{\mathcal{Y}} H(y) \exp(\eta(z) T(y) - a(\eta(z))) \, d\mu(y) = 1$. -/
  lintegral_condDensity_eq_one :
    ∀ z : ℝ,
      (∫⁻ y in support,
        ENNReal.ofReal (baseMeasure y * Real.exp (link z * suffStat y - logPartition (link z)))
        ∂domMeasure) = 1

namespace OneParamExpFamily

/-- The conditional density or probability mass
$p(y \mid z) = H(y) \exp(\eta(z) T(y) - a(\eta(z)))$ of a one-parameter exponential-family node at
linear predictor $z$ and observation $y$. -/
noncomputable def condDensity (E : OneParamExpFamily) (z y : ℝ) : ℝ :=
  E.baseMeasure y * Real.exp (E.link z * E.suffStat y - E.logPartition (E.link z))

/-- Definitional unfolding of `OneParamExpFamily.condDensity`. -/
lemma condDensity_def (E : OneParamExpFamily) (z y : ℝ) :
    E.condDensity z y =
      E.baseMeasure y * Real.exp (E.link z * E.suffStat y - E.logPartition (E.link z)) := rfl

/-- Evaluation of `OneParamExpFamily.condDensity`. -/
@[simp, grind =] theorem condDensity_apply (E : OneParamExpFamily) (z y : ℝ) :
    E.condDensity z y =
      E.baseMeasure y * Real.exp (E.link z * E.suffStat y - E.logPartition (E.link z)) := rfl

/-- Measurability of `E.condDensity z` for every linear predictor $z \in \mathbb{R}$. -/
theorem measurable_condDensity (E : OneParamExpFamily) (z : ℝ) :
    Measurable (E.condDensity z) := by
  unfold condDensity
  have h1 := E.measurable_baseMeasure
  have h2 := E.measurable_suffStat
  fun_prop

/-- Strict positivity of `E.condDensity z y` for every $y \in E.\mathrm{support}$ and
$z \in \mathbb{R}$. -/
theorem condDensity_pos (E : OneParamExpFamily) (z : ℝ) {y : ℝ} (hy : y ∈ E.support) :
    0 < E.condDensity z y :=
  mul_pos (E.baseMeasure_pos y hy) (Real.exp_pos _)

/-- For every linear predictor $z \in \mathbb{R}$, `E.condDensity z` is a normalized probability
density on `(E.support, E.domMeasure)`. -/
theorem isProbDensityOn_condDensity (E : OneParamExpFamily) (z : ℝ) :
    IsProbDensityOn E.support E.domMeasure (E.condDensity z) :=
  ⟨E.measurable_condDensity z, fun _ hy ↦ E.condDensity_pos z hy, E.lintegral_condDensity_eq_one z⟩

/-- Partition-function identity: for every $z \in \mathbb{R}$,
$\int_{\mathcal{Y}} H(y) \exp(\eta(z) T(y)) \, d\mu(y) = \exp(a(\eta(z)))$. -/
theorem lintegral_unnormalized_eq_exp_logPartition (E : OneParamExpFamily) (z : ℝ) :
    (∫⁻ y in E.support,
      ENNReal.ofReal (E.baseMeasure y * Real.exp (E.link z * E.suffStat y)) ∂E.domMeasure) =
    ENNReal.ofReal (Real.exp (E.logPartition (E.link z))) := by
  let a := E.logPartition (E.link z)
  have hnorm := E.lintegral_condDensity_eq_one z
  have hcongr :
      (∫⁻ y in E.support,
        ENNReal.ofReal
          (E.baseMeasure y * Real.exp (E.link z * E.suffStat y - a)) ∂E.domMeasure) =
      (∫⁻ y in E.support,
        ENNReal.ofReal (E.baseMeasure y * Real.exp (E.link z * E.suffStat y)) *
          ENNReal.ofReal (Real.exp (-a)) ∂E.domMeasure) := by
    refine setLIntegral_congr_fun E.measurableSet_support fun y hy ↦ ?_
    have hpos : 0 ≤ E.baseMeasure y * Real.exp (E.link z * E.suffStat y) :=
      mul_nonneg (E.baseMeasure_pos y hy).le (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul hpos, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [hcongr, lintegral_mul_const] at hnorm
  · have hexp_mul : ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp a) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    calc
      (∫⁻ y in E.support,
          ENNReal.ofReal (E.baseMeasure y * Real.exp (E.link z * E.suffStat y)) ∂E.domMeasure)
        = (∫⁻ y in E.support,
            ENNReal.ofReal (E.baseMeasure y * Real.exp (E.link z * E.suffStat y)) ∂E.domMeasure) *
          (ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp a)) := by
          rw [hexp_mul, mul_one]
      _ = ((∫⁻ y in E.support,
            ENNReal.ofReal (E.baseMeasure y * Real.exp (E.link z * E.suffStat y)) ∂E.domMeasure) *
          ENNReal.ofReal (Real.exp (-a))) * ENNReal.ofReal (Real.exp a) := by rw [mul_assoc]
      _ = ENNReal.ofReal (Real.exp a) := by rw [hnorm, one_mul]
  · have h1 := E.measurable_baseMeasure
    have h2 := E.measurable_suffStat
    fun_prop

/-- Log-partition formula: for every $z \in \mathbb{R}$, $a(\eta(z))$ is uniquely determined as
$\log \int_{\mathcal{Y}} H(y) \exp(\eta(z) T(y)) \, d\mu(y)$. -/
theorem logPartition_link_eq (E : OneParamExpFamily) (z : ℝ) :
    E.logPartition (E.link z) =
      Real.log (ENNReal.toReal (∫⁻ y in E.support,
        ENNReal.ofReal (E.baseMeasure y * Real.exp (E.link z * E.suffStat y)) ∂E.domMeasure)) := by
  rw [E.lintegral_unnormalized_eq_exp_logPartition z, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_exp]

/-- The unit-variance Gaussian regular one-parameter exponential-family distribution on
$\mathbb{R}$ with Lebesgue dominating measure `volume`, base measure
$H(y) = (2\pi)^{-1/2} \exp(-y^2 / 2)$, sufficient statistic $T(y) = y$, canonical link
$\eta(z) = z$, and log-partition function $a(\theta) = \theta^2 / 2$. -/
noncomputable def unitGaussian : OneParamExpFamily where
  support := Set.univ
  measurableSet_support := MeasurableSet.univ
  domMeasure := volume
  baseMeasure y := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)
  measurable_baseMeasure := by fun_prop
  baseMeasure_pos y _ := by positivity
  suffStat y := y
  measurable_suffStat := measurable_id
  suffStat_nonconst := ⟨0, trivial, 1, trivial, zero_ne_one⟩
  link := id
  isStrictlyMonotone_link := isStrictlyMonotoneLink_id
  logPartition θ := θ ^ 2 / 2
  lintegral_condDensity_eq_one z := by
    rw [Measure.restrict_univ]
    have heq (y : ℝ) :
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
          Real.exp (id z * y - (id z) ^ 2 / 2) =
        ProbabilityTheory.gaussianPDFReal z 1 y := by
      simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, id_eq]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp_rw [heq]
    exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one z one_ne_zero

/-- Support of `unitGaussian`. -/
@[simp] theorem unitGaussian_support : unitGaussian.support = Set.univ := rfl

/-- Dominating measure of `unitGaussian`. -/
@[simp] theorem unitGaussian_domMeasure : unitGaussian.domMeasure = volume := rfl

/-- Base measure of `unitGaussian`. -/
@[simp] theorem unitGaussian_baseMeasure (y : ℝ) :
    unitGaussian.baseMeasure y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := rfl

/-- Sufficient statistic of `unitGaussian`. -/
@[simp] theorem unitGaussian_suffStat (y : ℝ) : unitGaussian.suffStat y = y := rfl

/-- Link function of `unitGaussian`. -/
@[simp] theorem unitGaussian_link : unitGaussian.link = id := rfl

/-- Log-partition function of `unitGaussian`. -/
@[simp] theorem unitGaussian_logPartition (θ : ℝ) : unitGaussian.logPartition θ = θ ^ 2 / 2 := rfl

end OneParamExpFamily

end OneParamExponentialFamily

end Papers.arxiv_2609_17942
