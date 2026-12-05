module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rick Manzanares, Jay-Anne Bulauan, "A
   Probabilistic Interpretation of the Ball Mapper Graph", arXiv:2608.11397 (v1),
   https://arxiv.org/abs/2608.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11397.OverlapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Ball Mapper: Graph Tuples, Vertex Features, and Wasserstein Comparison

Formalizes probabilistic Ball Mapper graph tuples, local vertex descriptors, weighted feature
spaces, pushforward feature measures, finite transport couplings, and $p$-Wasserstein vertex
comparison from Section 3.1 of Manzanares and Bulauan, *A Probabilistic Interpretation of the Ball
Mapper Graph* (`arXiv:2608.11397v1`).

## Main declarations

- **Probabilistic Ball Mapper graph tuple and local vertex descriptors** (Section 3.1):
  `ProbBallMapperGraph`, `ProbBallMapperGraph.edgeGraph`, `ProbBallMapperGraph.vertexDist`,
  `ProbBallMapperGraph.vertexWeight`, `ProbBallMapperGraph.softOverlap`,
  `ProbBallMapperGraph.normalizedDegree`, `ProbBallMapperGraph.normalizedOverlapSpread`,
  `ProbBallMapperGraph.uniform`, `ProbBallMapperGraph.radial`, `ProbBallMapperGraph.gaussian`.
- **Vertex feature vectors and pushforward feature measures** (Section 3.1):
  `VertexFeature`, `IntrinsicVertexFeature`, `ProbBallMapperGraph.vertexFeature`,
  `ProbBallMapperGraph.intrinsicFeature`, `vertexFeatureCost`, `WeightedVertexFeature`,
  `ProbBallMapperGraph.featureMeasure`, `ProbBallMapperGraph.featureMeasure_eq_map`,
  `intrinsicFeatureCost`.
- **Couplings and $p$-Wasserstein vertex comparison** (Section 3.1):
  `FinProbCoupling`, `GraphCoupling`, `couplingPlanSet`, `isCompact_couplingPlanSet`,
  `finProbCouplingEquivTransportMatrix`, `featureTransportCost`, `vertexWassersteinDistPow`,
  `vertexWassersteinDist`, `exists_min_featureTransportCost`, `wassersteinEDist_featureMeasure_eq`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2608.11397v1`), Section 3.1:
probabilistic Ball Mapper graph $\mathsf{G}_X = (V_X, E_X, c_X, \nu_X, Q_X)$
(`ProbBallMapperGraph`), normalized degree $\overline{d}_X$ (`normalizedDegree`), normalized
soft-overlap spread $r_X$ (`normalizedOverlapSpread`), vertex features $\phi_X(i)$
(`VertexFeature`, `IntrinsicVertexFeature`, `WeightedVertexFeature`), pushforward measures
$\alpha_X = \sum_i \nu_X(i) \delta_{\phi_X(i)}$ (`featureMeasure`, `featureMeasure_eq_map`),
couplings $\Gamma(\nu_X, \nu_Y)$ (`FinProbCoupling`, `GraphCoupling`,
`finProbCouplingEquivTransportMatrix`), and $p$-Wasserstein distance (`vertexWassersteinDist`,
`exists_min_featureTransportCost`, `wassersteinEDist_featureMeasure_eq`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2608_11397

/-! ### 1. Probabilistic Ball Mapper Graph Tuple and Local Vertex Invariants -/

section ProbBallMapperGraphTuple

/-- A probabilistic Ball Mapper graph $\mathsf{G}_X = (V_X, E_X, c_X, \nu_X, Q_X)$ built from a
finite pseudometric dataset $X$, an indexed $\varepsilon$-net landmark family $c_X : V_X \to X$, a
data probability measure $\mu_X$, and a cover-subordinate Markov kernel $\kappa_X$. -/
@[ext]
structure ProbBallMapperGraph (X V : Type*) [PseudoMetricSpace X] [Fintype X] [Fintype V] where
  /-- Cover scale parameter $\varepsilon > 0$. -/
  radius : ℝ
  /-- Strict positivity of the cover radius. -/
  radius_pos : 0 < radius
  /-- Landmark map $c_X : V \to X$ associating a data point to each vertex. -/
  landmark : V → X
  /-- Landmark family condition (injectivity and $\varepsilon$-net property). -/
  isLandmarkFamily : IsLandmarkFamily radius landmark
  /-- Probability distribution $\mu_X$ on the finite dataset $X$. -/
  dataMeasure : FinProbMeasure X
  /-- Cover-subordinate probabilistic assignment $\kappa_X : X \to \mathrm{FinProbMeasure}\,V$. -/
  kernel : X → FinProbMeasure V
  /-- Subordination of $\kappa_X$ to the Ball Mapper cover. -/
  isSubordinate : IsSubordinate landmark radius kernel

namespace ProbBallMapperGraph

variable {X V : Type*} [PseudoMetricSpace X] [Fintype X] [Fintype V]

/-- The Ball Mapper cover $\{B(c_X(i), \varepsilon)\}_{i \in V}$ covers $X$. -/
lemma isCover (G : ProbBallMapperGraph X V) : IsCover (coverBall G.landmark G.radius) :=
  G.isLandmarkFamily.isCover

/-- The underlying dataset $X$ of a probabilistic Ball Mapper graph is nonempty. -/
lemma nonemptyData (G : ProbBallMapperGraph X V) : Nonempty X := by
  by_contra! h
  have hsum : ∑ x : X, G.dataMeasure {x} = 0 := by simp
  linarith [G.dataMeasure.sum_singleton_univ]

/-- The vertex set $V$ of a probabilistic Ball Mapper graph is nonempty. -/
lemma nonemptyVertex (G : ProbBallMapperGraph X V) : Nonempty V := by
  obtain ⟨x⟩ := G.nonemptyData
  obtain ⟨i, _⟩ := isCover_iff.mp G.isCover x
  exact ⟨i⟩

/-- The Ball Mapper $1$-skeleton graph $E_X$ on vertex set $V$. -/
def edgeGraph (G : ProbBallMapperGraph X V) : SimpleGraph V :=
  ballMapperGraph G.landmark G.radius G.radius_pos

/-- Unfolding formula for `ProbBallMapperGraph.edgeGraph`. -/
lemma edgeGraph_def (G : ProbBallMapperGraph X V) :
    G.edgeGraph = ballMapperGraph G.landmark G.radius G.radius_pos := rfl
/-- Adjacency characterization for `ProbBallMapperGraph.edgeGraph`. -/
@[simp, grind =]
theorem edgeGraph_adj_iff (G : ProbBallMapperGraph X V) {i k : V} :
    G.edgeGraph.Adj i k ↔
      i ≠ k ∧ (coverBall G.landmark G.radius i ∩ coverBall G.landmark G.radius k).Nonempty := by
  rw [edgeGraph_def, ballMapperGraph_adj_iff]
/-- Pointwise overlap characterization for `ProbBallMapperGraph.edgeGraph`. -/
theorem edgeGraph_adj_iff_exists (G : ProbBallMapperGraph X V) {i k : V} :
    G.edgeGraph.Adj i k ↔
      i ≠ k ∧ ∃ x : X, dist (G.landmark i) x < G.radius ∧ dist (G.landmark k) x < G.radius := by
  rw [edgeGraph_def, ballMapperGraph_adj_iff_exists]

/-- The pushforward vertex probability distribution $\nu_X$ on $V$. -/
def vertexDist (G : ProbBallMapperGraph X V) : FinProbMeasure V :=
  vertexDistribution G.dataMeasure G.kernel
/-- Unfolding formula for `ProbBallMapperGraph.vertexDist`. -/
lemma vertexDist_def (G : ProbBallMapperGraph X V) :
    G.vertexDist = vertexDistribution G.dataMeasure G.kernel := rfl
/-- Subset evaluation of `ProbBallMapperGraph.vertexDist`. -/
@[simp, grind =]
theorem vertexDist_apply (G : ProbBallMapperGraph X V) (E : Finset V) :
    G.vertexDist E = ∑ x : X, G.kernel x E * G.dataMeasure {x} := by
  rw [vertexDist_def, vertexDistribution_apply]

/-- The induced vertex weight $\nu_X(i) = \nu_X(\{i\})$ for $i \in V$. -/
def vertexWeight (G : ProbBallMapperGraph X V) (i : V) : ℝ :=
  Papers.arxiv_2608_11397.vertexWeight G.dataMeasure G.kernel i
/-- Unfolding formula for `ProbBallMapperGraph.vertexWeight`. -/
lemma vertexWeight_def (G : ProbBallMapperGraph X V) :
    G.vertexWeight = Papers.arxiv_2608_11397.vertexWeight G.dataMeasure G.kernel := rfl
/-- Singleton evaluation of `ProbBallMapperGraph.vertexWeight`. -/
@[simp, grind =]
theorem vertexWeight_apply (G : ProbBallMapperGraph X V) (i : V) :
    G.vertexWeight i = G.vertexDist {i} := by
  rw [vertexWeight_def, Papers.arxiv_2608_11397.vertexWeight_apply, vertexDist_def]
/-- Expansion of `G.vertexWeight i` as a sum over $x \in X$. -/
theorem vertexWeight_eq_sum (G : ProbBallMapperGraph X V) (i : V) :
    G.vertexWeight i = ∑ x : X, G.kernel x {i} * G.dataMeasure {x} := by
  rw [vertexWeight_def, Papers.arxiv_2608_11397.vertexWeight_eq_sum]
/-- Nonnegativity of `G.vertexWeight i`. -/
lemma vertexWeight_nonneg (G : ProbBallMapperGraph X V) (i : V) : 0 ≤ G.vertexWeight i := by
  rw [vertexWeight_def]
  exact Papers.arxiv_2608_11397.vertexWeight_nonneg G.dataMeasure G.kernel i
/-- Upper bound `G.vertexWeight i ≤ 1`. -/
lemma vertexWeight_le_one (G : ProbBallMapperGraph X V) (i : V) : G.vertexWeight i ≤ 1 := by
  rw [vertexWeight_def]
  exact Papers.arxiv_2608_11397.vertexWeight_le_one G.dataMeasure G.kernel i
/-- Unit interval membership `G.vertexWeight i ∈ [0, 1]`. -/
lemma vertexWeight_mem_Icc (G : ProbBallMapperGraph X V) (i : V) :
    G.vertexWeight i ∈ Set.Icc 0 1 := ⟨G.vertexWeight_nonneg i, G.vertexWeight_le_one i⟩
/-- Total vertex mass conservation $\sum_{i \in V} \nu_X(i) = 1$. -/
theorem sum_vertexWeight_eq_one (G : ProbBallMapperGraph X V) :
    ∑ i : V, G.vertexWeight i = 1 := by
  rw [vertexWeight_def]
  exact Papers.arxiv_2608_11397.sum_vertexWeight_eq_one G.dataMeasure G.kernel

/-- The soft overlap matrix $Q_X \in \mathbb{R}^{V \times V}$ associated with `G`. -/
def softOverlap (G : ProbBallMapperGraph X V) : Matrix V V ℝ :=
  softOverlapMatrix G.dataMeasure G.kernel
/-- Unfolding formula for `ProbBallMapperGraph.softOverlap`. -/
lemma softOverlap_def (G : ProbBallMapperGraph X V) :
    G.softOverlap = softOverlapMatrix G.dataMeasure G.kernel := rfl
/-- Entrywise evaluation of `ProbBallMapperGraph.softOverlap`. -/
@[simp, grind =]
theorem softOverlap_apply (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlap i k = ∑ x : X, G.kernel x {i} * G.kernel x {k} * G.dataMeasure {x} := by
  rw [softOverlap_def, softOverlapMatrix_apply]
/-- Symmetry of `ProbBallMapperGraph.softOverlap`. -/
theorem softOverlap_symm (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlap i k = G.softOverlap k i := by rw [softOverlap_def, softOverlapMatrix_symm]
/-- Nonnegativity of `ProbBallMapperGraph.softOverlap`. -/
theorem softOverlap_nonneg (G : ProbBallMapperGraph X V) (i k : V) :
    0 ≤ G.softOverlap i k := by
  rw [softOverlap_def]; exact softOverlapMatrix_nonneg G.dataMeasure G.kernel i k
/-- Upper bound `G.softOverlap i k ≤ 1`. -/
theorem softOverlap_le_one (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlap i k ≤ 1 := by
  rw [softOverlap_def]; exact softOverlapMatrix_le_one G.dataMeasure G.kernel i k
/-- Row marginal of `G.softOverlap`: $\sum_k Q_X(i, k) = \nu_X(i)$. -/
theorem sum_softOverlap_row (G : ProbBallMapperGraph X V) (i : V) :
    ∑ k : V, G.softOverlap i k = G.vertexWeight i := by
  rw [softOverlap_def, vertexWeight_def, sum_softOverlapMatrix_row]
/-- Column marginal of `G.softOverlap`: $\sum_i Q_X(i, k) = \nu_X(k)$. -/
theorem sum_softOverlap_col (G : ProbBallMapperGraph X V) (k : V) :
    ∑ i : V, G.softOverlap i k = G.vertexWeight k := by
  rw [softOverlap_def, vertexWeight_def, sum_softOverlapMatrix_col]
/-- Unit total mass of `G.softOverlap`: $\sum_{i, k} Q_X(i, k) = 1$. -/
theorem sum_softOverlap_eq_one (G : ProbBallMapperGraph X V) :
    ∑ i : V, ∑ k : V, G.softOverlap i k = 1 := by rw [softOverlap_def, sum_softOverlapMatrix_eq_one]
/-- Positive semidefiniteness of `G.softOverlap`. -/
theorem softOverlap_posSemidef (G : ProbBallMapperGraph X V) :
    G.softOverlap.PosSemidef := by
  rw [softOverlap_def]; exact softOverlapMatrix_posSemidef G.dataMeasure G.kernel
/-- Diagonal bound $Q_X(i, i) \le \nu_X(i)$ for every $i \in V$. -/
theorem softOverlap_diag_le_vertexWeight (G : ProbBallMapperGraph X V) (i : V) :
    G.softOverlap i i ≤ G.vertexWeight i := by
  rw [softOverlap_def, vertexWeight_def]
  exact softOverlapMatrix_diag_le_vertexWeight G.dataMeasure G.kernel i

/-- Construct a probabilistic Ball Mapper graph using the uniform-on-support rule. -/
noncomputable def uniform (ε : ℝ) (hε : 0 < ε) (c : V → X) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) : ProbBallMapperGraph X V :=
  ⟨ε, hε, c, hc, μ, uniformKernelOfLandmark c ε hc, isSubordinate_uniformKernel c ε hc.isCover⟩
/-- Unfolding formula for `ProbBallMapperGraph.uniform`. -/
lemma uniform_def (ε : ℝ) (hε : 0 < ε) (c : V → X) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) :
    uniform ε hε c hc μ =
      ⟨ε, hε, c, hc, μ, uniformKernelOfLandmark c ε hc,
        isSubordinate_uniformKernel c ε hc.isCover⟩ := rfl

/-- Construct a probabilistic Ball Mapper graph using a localized radial-basis rule. -/
noncomputable def radial (ε : ℝ) (hε : 0 < ε) (c : V → X) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (ρ : ℝ → ℝ) (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r) : ProbBallMapperGraph X V :=
  ⟨ε, hε, c, hc, μ, radialKernel c ε hc.isCover ρ hρ0 hρ1,
    isSubordinate_radialKernel c ε hc.isCover ρ hρ0 hρ1⟩

/-- Construct a probabilistic Ball Mapper graph using a Gaussian radial-basis rule. -/
noncomputable def gaussian (ε : ℝ) (hε : 0 < ε) (c : V → X) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (γ : ℝ) : ProbBallMapperGraph X V :=
  radial ε hε c hc μ (gaussianProfile γ) (gaussianProfile_nonneg γ) (gaussianProfile_pos γ)

/-- The normalized degree $\overline{d}_X(i) = \deg_X(i) / (|V_X| - 1)$ for $|V_X| > 1$, and
$0$ for $|V_X| = 1$. -/
noncomputable def normalizedDegree (G : ProbBallMapperGraph X V) (i : V) : ℝ := by
  classical
  exact if 1 < Fintype.card V then (G.edgeGraph.degree i : ℝ) / ((Fintype.card V : ℝ) - 1) else 0
/-- Unfolding formula for `ProbBallMapperGraph.normalizedDegree`. -/
lemma normalizedDegree_def (G : ProbBallMapperGraph X V) (i : V) :
    G.normalizedDegree i = by
      classical
      exact if 1 < Fintype.card V then
        (G.edgeGraph.degree i : ℝ) / ((Fintype.card V : ℝ) - 1) else 0 := rfl
/-- Evaluation of `ProbBallMapperGraph.normalizedDegree` using any `DecidableRel` instance. -/
@[simp, grind =]
theorem normalizedDegree_apply (G : ProbBallMapperGraph X V) (i : V)
    [DecidableRel G.edgeGraph.Adj] :
    G.normalizedDegree i =
      if 1 < Fintype.card V then
        (G.edgeGraph.degree i : ℝ) / ((Fintype.card V : ℝ) - 1) else 0 := by
  rw [normalizedDegree_def]; split_ifs
  · congr 4; exact Subsingleton.elim _ _
  · rfl
/-- When $|V_X| \le 1$, the normalized degree $\overline{d}_X(i)$ vanishes. -/
theorem normalizedDegree_eq_zero_of_card_le_one (G : ProbBallMapperGraph X V)
    (hcard : Fintype.card V ≤ 1) (i : V) : G.normalizedDegree i = 0 := by
  classical rw [normalizedDegree_apply, ite_eq_right]; exact fun h ↦ ((not_lt.mpr hcard) h).elim

/-- Nonnegativity of the normalized degree: $0 \le \overline{d}_X(i)$. -/
theorem normalizedDegree_nonneg (G : ProbBallMapperGraph X V) (i : V) :
    0 ≤ G.normalizedDegree i := by
  classical
  rw [normalizedDegree_apply]
  split_ifs with hcard
  · have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have h1 : (1 : ℝ) < (Fintype.card V : ℝ) := Nat.one_lt_cast.mpr hcard
      linarith
    exact div_nonneg (Nat.cast_nonneg _) hden.le
  · exact le_rfl

/-- Upper bound on the normalized degree: $\overline{d}_X(i) \le 1$. -/
theorem normalizedDegree_le_one (G : ProbBallMapperGraph X V) (i : V) :
    G.normalizedDegree i ≤ 1 := by
  classical
  rw [normalizedDegree_apply]
  split_ifs with hcard
  · have hdeg_lt : G.edgeGraph.degree i < Fintype.card V := G.edgeGraph.degree_lt_card_verts i
    have hdeg_le : G.edgeGraph.degree i ≤ Fintype.card V - 1 := Nat.le_pred_of_lt hdeg_lt
    have hcast : (G.edgeGraph.degree i : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      rw [← Nat.cast_pred (by omega)]
      exact Nat.cast_le.mpr hdeg_le
    have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have h1 : (1 : ℝ) < (Fintype.card V : ℝ) := Nat.one_lt_cast.mpr hcard
      linarith
    exact (div_le_one hden).mpr hcast
  · exact zero_le_one

/-- Unit interval membership $\overline{d}_X(i) \in [0, 1]$. -/
theorem normalizedDegree_mem_Icc (G : ProbBallMapperGraph X V) (i : V) :
    G.normalizedDegree i ∈ Set.Icc 0 1 :=
  ⟨G.normalizedDegree_nonneg i, G.normalizedDegree_le_one i⟩

/-- The normalized soft-overlap spread $r_X(i) = 1 - Q_X(i, i) / \nu_X(i)$ when $\nu_X(i) > 0$,
and $0$ when $\nu_X(i) = 0$. -/
noncomputable def normalizedOverlapSpread (G : ProbBallMapperGraph X V) (i : V) : ℝ :=
  if 0 < G.vertexWeight i then 1 - G.softOverlap i i / G.vertexWeight i else 0

/-- Unfolding formula for `ProbBallMapperGraph.normalizedOverlapSpread`. -/
lemma normalizedOverlapSpread_def (G : ProbBallMapperGraph X V) (i : V) :
    G.normalizedOverlapSpread i =
      if 0 < G.vertexWeight i then 1 - G.softOverlap i i / G.vertexWeight i else 0 := rfl

/-- Evaluation of `ProbBallMapperGraph.normalizedOverlapSpread`. -/
@[simp, grind =]
lemma normalizedOverlapSpread_apply (G : ProbBallMapperGraph X V) (i : V) :
    G.normalizedOverlapSpread i =
      if 0 < G.vertexWeight i then 1 - G.softOverlap i i / G.vertexWeight i else 0 := rfl

/-- When $\nu_X(i) = 0$, the normalized soft-overlap spread $r_X(i)$ is $0$. -/
theorem normalizedOverlapSpread_eq_zero_of_weight_eq_zero (G : ProbBallMapperGraph X V) {i : V}
    (hzero : G.vertexWeight i = 0) : G.normalizedOverlapSpread i = 0 := by
  rw [normalizedOverlapSpread_apply, hzero, ite_eq_right_iff]
  exact fun h ↦ False.elim ((lt_irrefl 0) h)

/-- Nonnegativity of the normalized soft-overlap spread: $0 \le r_X(i)$. -/
theorem normalizedOverlapSpread_nonneg (G : ProbBallMapperGraph X V) (i : V) :
    0 ≤ G.normalizedOverlapSpread i := by
  rw [normalizedOverlapSpread_apply]
  split_ifs with hpos
  · have hle : G.softOverlap i i / G.vertexWeight i ≤ 1 :=
      (div_le_one hpos).mpr (G.softOverlap_diag_le_vertexWeight i)
    linarith
  · exact le_rfl

/-- Upper bound on the normalized soft-overlap spread: $r_X(i) \le 1$. -/
theorem normalizedOverlapSpread_le_one (G : ProbBallMapperGraph X V) (i : V) :
    G.normalizedOverlapSpread i ≤ 1 := by
  rw [normalizedOverlapSpread_apply]
  split_ifs with hpos
  · have hnonneg : 0 ≤ G.softOverlap i i / G.vertexWeight i :=
      div_nonneg (G.softOverlap_nonneg i i) hpos.le
    linarith
  · exact zero_le_one

/-- Unit interval membership $r_X(i) \in [0, 1]$. -/
theorem normalizedOverlapSpread_mem_Icc (G : ProbBallMapperGraph X V) (i : V) :
    G.normalizedOverlapSpread i ∈ Set.Icc 0 1 :=
  ⟨G.normalizedOverlapSpread_nonneg i, G.normalizedOverlapSpread_le_one i⟩

/-- Off-diagonal ratio identity: for $\nu_X(i) > 0$,
$r_X(i) = \left(\sum_{k \ne i} Q_X(i, k)\right) / \nu_X(i)$. -/
theorem normalizedOverlapSpread_eq_sum_offDiag_div (G : ProbBallMapperGraph X V) [DecidableEq V]
    {i : V} (hpos : 0 < G.vertexWeight i) :
    G.normalizedOverlapSpread i =
      (∑ k ∈ Finset.univ.erase i, G.softOverlap i k) / G.vertexWeight i := by
  rw [normalizedOverlapSpread_apply, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hpos)]
  have hrow : G.softOverlap i i + ∑ k ∈ Finset.univ.erase i, G.softOverlap i k =
      G.vertexWeight i := by
    rw [Finset.add_sum_erase Finset.univ (fun k ↦ G.softOverlap i k) (Finset.mem_univ i),
      G.sum_softOverlap_row i]
  have hsub : G.vertexWeight i - G.softOverlap i i =
      ∑ k ∈ Finset.univ.erase i, G.softOverlap i k := by linarith
  rw [← hsub, sub_div, div_self hpos.ne']

end ProbBallMapperGraph

end ProbBallMapperGraphTuple

/-! ### 2. Vertex Feature Vectors, Weighted Feature Space, and Pushforward Measures -/

section VertexFeaturesAndMeasures

/-- Vertex feature vector $\phi_X(i) = (c_X(i), \overline{d}_X(i), r_X(i))$ combining the
ambient landmark coordinate, normalized degree, and normalized soft-overlap spread. -/
@[ext]
structure VertexFeature (M : Type*) where
  /-- Ambient landmark coordinate $c_X(i) \in M$. -/
  landmark : M
  /-- Normalized graph degree $\overline{d}_X(i)$. -/
  normDegree : ℝ
  /-- Normalized soft-overlap spread $r_X(i)$. -/
  overlapSpread : ℝ

namespace VertexFeature

/-- Unfolding formula for `VertexFeature.mk` projections. -/
lemma mk_def {M : Type*} (c : M) (d r : ℝ) :
    (⟨c, d, r⟩ : VertexFeature M).landmark = c ∧
      (⟨c, d, r⟩ : VertexFeature M).normDegree = d ∧
      (⟨c, d, r⟩ : VertexFeature M).overlapSpread = r :=
  ⟨rfl, rfl, rfl⟩

end VertexFeature

/-- Intrinsic vertex descriptor $(\overline{d}_X(i), r_X(i))$ when no common ambient metric space
is available. -/
@[ext]
structure IntrinsicVertexFeature where
  /-- Normalized graph degree $\overline{d}_X(i)$. -/
  normDegree : ℝ
  /-- Normalized soft-overlap spread $r_X(i)$. -/
  overlapSpread : ℝ

namespace ProbBallMapperGraph

variable {X M V : Type*} [PseudoMetricSpace X] [Fintype X] [Fintype V]

/-- Canonical vertex feature vector $\phi_X(i) = (\iota(c_X(i)), \overline{d}_X(i), r_X(i))$
associated with an ambient embedding $\iota : X \to M$. -/
noncomputable def vertexFeature (G : ProbBallMapperGraph X V) (emb : X → M) (i : V) :
    VertexFeature M where
  landmark := emb (G.landmark i)
  normDegree := G.normalizedDegree i
  overlapSpread := G.normalizedOverlapSpread i

/-- Unfolding formula for `ProbBallMapperGraph.vertexFeature`. -/
lemma vertexFeature_def (G : ProbBallMapperGraph X V) (emb : X → M) (i : V) :
    G.vertexFeature emb i =
      ⟨emb (G.landmark i), G.normalizedDegree i, G.normalizedOverlapSpread i⟩ := rfl

/-- Evaluation of `ProbBallMapperGraph.vertexFeature`. -/
@[simp, grind =]
lemma vertexFeature_apply (G : ProbBallMapperGraph X V) (emb : X → M) (i : V) :
    G.vertexFeature emb i =
      ⟨emb (G.landmark i), G.normalizedDegree i, G.normalizedOverlapSpread i⟩ := rfl

/-- Landmark coordinate of `G.vertexFeature emb i`. -/
@[simp]
lemma vertexFeature_landmark (G : ProbBallMapperGraph X V) (emb : X → M) (i : V) :
    (G.vertexFeature emb i).landmark = emb (G.landmark i) := rfl

/-- Normalized degree coordinate of `G.vertexFeature emb i`. -/
@[simp]
lemma vertexFeature_normDegree (G : ProbBallMapperGraph X V) (emb : X → M) (i : V) :
    (G.vertexFeature emb i).normDegree = G.normalizedDegree i := rfl

/-- Normalized overlap spread coordinate of `G.vertexFeature emb i`. -/
@[simp]
lemma vertexFeature_overlapSpread (G : ProbBallMapperGraph X V) (emb : X → M) (i : V) :
    (G.vertexFeature emb i).overlapSpread = G.normalizedOverlapSpread i := rfl

/-- Canonical intrinsic vertex descriptor $(\overline{d}_X(i), r_X(i))$. -/
noncomputable def intrinsicFeature (G : ProbBallMapperGraph X V) (i : V) :
    IntrinsicVertexFeature where
  normDegree := G.normalizedDegree i
  overlapSpread := G.normalizedOverlapSpread i

/-- Unfolding formula for `ProbBallMapperGraph.intrinsicFeature`. -/
lemma intrinsicFeature_def (G : ProbBallMapperGraph X V) (i : V) :
    G.intrinsicFeature i = ⟨G.normalizedDegree i, G.normalizedOverlapSpread i⟩ := rfl

/-- Evaluation of `ProbBallMapperGraph.intrinsicFeature`. -/
@[simp, grind =]
lemma intrinsicFeature_apply (G : ProbBallMapperGraph X V) (i : V) :
    G.intrinsicFeature i = ⟨G.normalizedDegree i, G.normalizedOverlapSpread i⟩ := rfl

end ProbBallMapperGraph

/-- Weighted $p$-power feature ground cost
$d_\Phi(u, v)^p = \lambda_{\mathrm{geo}} d(u_c, v_c)^p + \lambda_{\mathrm{deg}} |u_d - v_d|^p +
\lambda_{\mathrm{ov}} |u_r - v_r|^p$. -/
noncomputable def vertexFeatureCost {M : Type*} [PseudoMetricSpace M]
    (wGeo wDeg wOv p : ℝ) (u v : VertexFeature M) : ℝ :=
  wGeo * dist u.landmark v.landmark ^ p +
    wDeg * |u.normDegree - v.normDegree| ^ p +
    wOv * |u.overlapSpread - v.overlapSpread| ^ p

/-- Unfolding formula for `vertexFeatureCost`. -/
lemma vertexFeatureCost_def {M : Type*} [PseudoMetricSpace M]
    (wGeo wDeg wOv p : ℝ) (u v : VertexFeature M) :
    vertexFeatureCost wGeo wDeg wOv p u v =
      wGeo * dist u.landmark v.landmark ^ p +
        wDeg * |u.normDegree - v.normDegree| ^ p +
        wOv * |u.overlapSpread - v.overlapSpread| ^ p := rfl

/-- Evaluation of `vertexFeatureCost`. -/
@[simp, grind =]
lemma vertexFeatureCost_apply {M : Type*} [PseudoMetricSpace M]
    (wGeo wDeg wOv p : ℝ) (u v : VertexFeature M) :
    vertexFeatureCost wGeo wDeg wOv p u v =
      wGeo * dist u.landmark v.landmark ^ p +
        wDeg * |u.normDegree - v.normDegree| ^ p +
        wOv * |u.overlapSpread - v.overlapSpread| ^ p := rfl

/-- Nonnegativity of `vertexFeatureCost` for nonnegative weights. -/
theorem vertexFeatureCost_nonneg {M : Type*} [PseudoMetricSpace M]
    {wGeo wDeg wOv : ℝ} (hgeo : 0 ≤ wGeo) (hdeg : 0 ≤ wDeg) (hov : 0 ≤ wOv)
    (p : ℝ) (u v : VertexFeature M) :
    0 ≤ vertexFeatureCost wGeo wDeg wOv p u v := by
  rw [vertexFeatureCost_apply]
  have h1 : 0 ≤ dist u.landmark v.landmark ^ p := Real.rpow_nonneg dist_nonneg p
  have h2 : 0 ≤ |u.normDegree - v.normDegree| ^ p := Real.rpow_nonneg (abs_nonneg _) p
  have h3 : 0 ≤ |u.overlapSpread - v.overlapSpread| ^ p := Real.rpow_nonneg (abs_nonneg _) p
  nlinarith

/-- Self-vanishing of `vertexFeatureCost` for $p > 0$. -/
theorem vertexFeatureCost_self {M : Type*} [PseudoMetricSpace M]
    (wGeo wDeg wOv : ℝ) {p : ℝ} (hp : 0 < p) (u : VertexFeature M) :
    vertexFeatureCost wGeo wDeg wOv p u u = 0 := by
  rw [vertexFeatureCost_apply, dist_self, sub_self, sub_self, abs_zero, Real.zero_rpow hp.ne']
  ring

/-- Symmetry of `vertexFeatureCost`. -/
theorem vertexFeatureCost_comm {M : Type*} [PseudoMetricSpace M]
    (wGeo wDeg wOv p : ℝ) (u v : VertexFeature M) :
    vertexFeatureCost wGeo wDeg wOv p u v = vertexFeatureCost wGeo wDeg wOv p v u := by
  rw [vertexFeatureCost_apply, vertexFeatureCost_apply, dist_comm, abs_sub_comm u.normDegree,
    abs_sub_comm u.overlapSpread]

/-- Type wrapper equipping `VertexFeature M` with the weighted $\ell^p$ pseudometric induced by
hyperparameters $\lambda_{\mathrm{geo}}, \lambda_{\mathrm{deg}}, \lambda_{\mathrm{ov}} \ge 0$ and
exponent $p \ge 1$. -/
@[ext]
structure WeightedVertexFeature (M : Type*) {wGeo wDeg wOv p : ℝ}
    (hgeo : 0 ≤ wGeo) (hdeg : 0 ≤ wDeg) (hov : 0 ≤ wOv) (hp : 1 ≤ p) where
  /-- Underlying vertex feature tuple. -/
  toFeature : VertexFeature M

namespace WeightedVertexFeature

section MetricInstance

variable {M : Type*} [PseudoMetricSpace M] {wGeo wDeg wOv p : ℝ}
  {hgeo : 0 ≤ wGeo} {hdeg : 0 ≤ wDeg} {hov : 0 ≤ wOv} {hp : 1 ≤ p}

private noncomputable def coordGap
    (u v : WeightedVertexFeature M hgeo hdeg hov hp) : Fin 3 → ℝ
  | ⟨0, _⟩ => wGeo ^ (1 / p) * dist u.toFeature.landmark v.toFeature.landmark
  | ⟨1, _⟩ => wDeg ^ (1 / p) * |u.toFeature.normDegree - v.toFeature.normDegree|
  | ⟨2, _⟩ => wOv ^ (1 / p) * |u.toFeature.overlapSpread - v.toFeature.overlapSpread|

private lemma coordGap_nonneg (u v : WeightedVertexFeature M hgeo hdeg hov hp) (k : Fin 3) :
    0 ≤ coordGap u v k := by
  fin_cases k
  · exact mul_nonneg (Real.rpow_nonneg hgeo _) dist_nonneg
  · exact mul_nonneg (Real.rpow_nonneg hdeg _) (abs_nonneg _)
  · exact mul_nonneg (Real.rpow_nonneg hov _) (abs_nonneg _)

private lemma sum_coordGap_rpow (u v : WeightedVertexFeature M hgeo hdeg hov hp) :
    (∑ k : Fin 3, coordGap u v k ^ p) =
      vertexFeatureCost wGeo wDeg wOv p u.toFeature v.toFeature := by
  have hp0 : p ≠ 0 := by linarith
  have hinv : (1 / p) * p = 1 := one_div_mul_cancel hp0
  have h0 : (wGeo ^ (1 / p) * dist u.toFeature.landmark v.toFeature.landmark) ^ p =
      wGeo * dist u.toFeature.landmark v.toFeature.landmark ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hgeo _) dist_nonneg, ← Real.rpow_mul hgeo, hinv,
      Real.rpow_one]
  have h1 : (wDeg ^ (1 / p) * |u.toFeature.normDegree - v.toFeature.normDegree|) ^ p =
      wDeg * |u.toFeature.normDegree - v.toFeature.normDegree| ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hdeg _) (abs_nonneg _), ← Real.rpow_mul hdeg, hinv,
      Real.rpow_one]
  have h2 : (wOv ^ (1 / p) * |u.toFeature.overlapSpread - v.toFeature.overlapSpread|) ^ p =
      wOv * |u.toFeature.overlapSpread - v.toFeature.overlapSpread| ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hov _) (abs_nonneg _), ← Real.rpow_mul hov, hinv,
      Real.rpow_one]
  rw [Fin.sum_univ_three, vertexFeatureCost_apply]
  simp only [coordGap]
  rw [h0, h1, h2]

private lemma coordGap_triangle (u v w : WeightedVertexFeature M hgeo hdeg hov hp) (k : Fin 3) :
    coordGap u w k ≤ coordGap u v k + coordGap v w k := by
  fin_cases k
  · simp only [coordGap]; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (dist_triangle u.toFeature.landmark v.toFeature.landmark w.toFeature.landmark)
      (Real.rpow_nonneg hgeo _)
  · simp only [coordGap]; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_le u.toFeature.normDegree v.toFeature.normDegree w.toFeature.normDegree)
      (Real.rpow_nonneg hdeg _)
  · simp only [coordGap]; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_le u.toFeature.overlapSpread v.toFeature.overlapSpread w.toFeature.overlapSpread)
      (Real.rpow_nonneg hov _)

/-- Pseudometric space instance on `WeightedVertexFeature M hgeo hdeg hov hp` with
$d_\Phi(u, v) = (\lambda_{\mathrm{geo}} d(u_c, v_c)^p + \lambda_{\mathrm{deg}} |u_d - v_d|^p +
\lambda_{\mathrm{ov}} |u_r - v_r|^p)^{1/p}$. -/
noncomputable instance instPseudoMetricSpace :
    PseudoMetricSpace (WeightedVertexFeature M hgeo hdeg hov hp) where
  dist u v := (vertexFeatureCost wGeo wDeg wOv p u.toFeature v.toFeature) ^ (1 / p)
  dist_self u := by
    have hp_pos : 0 < p := by linarith
    have hinv_ne : (1 / p : ℝ) ≠ 0 := one_div_ne_zero hp_pos.ne'
    rw [vertexFeatureCost_self wGeo wDeg wOv hp_pos, Real.zero_rpow hinv_ne]
  dist_comm u v := by rw [vertexFeatureCost_comm]
  dist_triangle u v w := by
    have hp_pos : 0 < p := by linarith
    rw [← sum_coordGap_rpow u w, ← sum_coordGap_rpow u v, ← sum_coordGap_rpow v w]
    calc (∑ k : Fin 3, coordGap u w k ^ p) ^ (1 / p)
        ≤ (∑ k : Fin 3, (coordGap u v k + coordGap v w k) ^ p) ^ (1 / p) := by
          refine Real.rpow_le_rpow
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (coordGap_nonneg u w k) p)
            (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (coordGap_nonneg u w k)
              (coordGap_triangle u v w k) hp_pos.le)
            (one_div_nonneg.mpr hp_pos.le)
      _ ≤ (∑ k : Fin 3, coordGap u v k ^ p) ^ (1 / p) +
            (∑ k : Fin 3, coordGap v w k ^ p) ^ (1 / p) :=
          Real.Lp_add_le_of_nonneg (s := Finset.univ) hp (fun k _ ↦ coordGap_nonneg u v k)
            (fun k _ ↦ coordGap_nonneg v w k)

/-- Unfolding formula for `dist` on `WeightedVertexFeature`. -/
lemma dist_def (u v : WeightedVertexFeature M hgeo hdeg hov hp) :
    dist u v = (vertexFeatureCost wGeo wDeg wOv p u.toFeature v.toFeature) ^ (1 / p) := rfl

/-- The $p$-th power of the distance on `WeightedVertexFeature` equals `vertexFeatureCost`. -/
@[simp, grind =]
theorem dist_rpow_eq_cost (u v : WeightedVertexFeature M hgeo hdeg hov hp) :
    dist u v ^ p = vertexFeatureCost wGeo wDeg wOv p u.toFeature v.toFeature := by
  have hp0 : p ≠ 0 := by linarith
  rw [dist_def, ← Real.rpow_mul (vertexFeatureCost_nonneg hgeo hdeg hov p u.toFeature v.toFeature),
    one_div_mul_cancel hp0, Real.rpow_one]

end MetricInstance

end WeightedVertexFeature

namespace ProbBallMapperGraph

variable {X V Φ : Type*} [PseudoMetricSpace X] [Fintype X] [Fintype V]

/-- The pushforward probability measure $\alpha_X = \sum_{i \in V_X} \nu_X(i) \delta_{\phi_X(i)}$
on the feature space $\Phi$. -/
noncomputable def featureMeasure [MeasurableSpace Φ]
    (G : ProbBallMapperGraph X V) (φ : V → Φ) : MeasureTheory.Measure Φ :=
  ∑ i : V, ENNReal.ofReal (G.vertexWeight i) • MeasureTheory.Measure.dirac (φ i)

/-- Unfolding formula for `ProbBallMapperGraph.featureMeasure`. -/
lemma featureMeasure_def [MeasurableSpace Φ] (G : ProbBallMapperGraph X V) (φ : V → Φ) :
    G.featureMeasure φ =
      ∑ i : V, ENNReal.ofReal (G.vertexWeight i) • MeasureTheory.Measure.dirac (φ i) := rfl

/-- Subset evaluation of `ProbBallMapperGraph.featureMeasure`. -/
@[simp, grind =]
theorem featureMeasure_apply [MeasurableSpace Φ] (G : ProbBallMapperGraph X V) (φ : V → Φ)
    (s : Set Φ) :
    G.featureMeasure φ s =
      ∑ i : V, ENNReal.ofReal (G.vertexWeight i) * MeasureTheory.Measure.dirac (φ i) s := by
  classical
  rw [featureMeasure_def]
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
    simp [smul_eq_mul]

/-- `G.featureMeasure φ` is a probability measure on $\Phi$. -/
instance instIsProbabilityMeasureFeatureMeasure [MeasurableSpace Φ]
    (G : ProbBallMapperGraph X V) (φ : V → Φ) :
    MeasureTheory.IsProbabilityMeasure (G.featureMeasure φ) where
  measure_univ := by
    rw [featureMeasure_apply]
    simp only [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ G.vertexWeight_nonneg i),
      G.sum_vertexWeight_eq_one, ENNReal.ofReal_one]

/-- Lebesgue integration against `G.featureMeasure φ`. -/
theorem lintegral_featureMeasure [MeasurableSpace Φ] [MeasurableSingletonClass Φ]
    (G : ProbBallMapperGraph X V) (φ : V → Φ) (f : Φ → ℝ≥0∞) :
    ∫⁻ z, f z ∂(G.featureMeasure φ) = ∑ i : V, ENNReal.ofReal (G.vertexWeight i) * f (φ i) := by
  classical
  rw [featureMeasure_def]
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [Finset.sum_insert ha, MeasureTheory.lintegral_add_measure, ih, Finset.sum_insert ha,
      MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac, smul_eq_mul]

/-- Measure pushforward characterization $\alpha_X = (\phi_X)_* \nu_X$. -/
theorem featureMeasure_eq_map [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace Φ] (G : ProbBallMapperGraph X V) {φ : V → Φ} (hφ : Measurable φ) :
    G.featureMeasure φ = G.vertexDist.toMeasure.map φ := by
  classical
  refine MeasureTheory.Measure.ext fun s hs ↦ ?_
  rw [MeasureTheory.Measure.map_apply hφ hs, featureMeasure_apply]
  have hdecomp : (φ ⁻¹' s) =
      ((Finset.univ.filter fun i : V ↦ φ i ∈ s : Finset V) : Set V) := by ext i; simp
  rw [hdecomp, FinProbMeasure.toMeasure_apply_finset, G.vertexDist.eq_sum_singleton,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ G.vertexDist.nonneg {i}), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← G.vertexWeight_apply i, MeasureTheory.Measure.dirac_apply' _ hs]
  split_ifs with hi
  · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hi, mul_zero]

end ProbBallMapperGraph

end VertexFeaturesAndMeasures

/-! ### 3. Couplings and $p$-Wasserstein Vertex Comparison -/

section WassersteinComparison

/-- Intrinsic $p$-power feature ground cost
$\lambda_{\mathrm{deg}} |u_d - v_d|^p + \lambda_{\mathrm{ov}} |u_r - v_r|^p$. -/
noncomputable def intrinsicFeatureCost (wDeg wOv p : ℝ) (u v : IntrinsicVertexFeature) : ℝ :=
  wDeg * |u.normDegree - v.normDegree| ^ p + wOv * |u.overlapSpread - v.overlapSpread| ^ p
/-- Unfolding formula for `intrinsicFeatureCost`. -/
lemma intrinsicFeatureCost_def (wDeg wOv p : ℝ) (u v : IntrinsicVertexFeature) :
    intrinsicFeatureCost wDeg wOv p u v =
      wDeg * |u.normDegree - v.normDegree| ^ p + wOv * |u.overlapSpread - v.overlapSpread| ^ p :=
  rfl
/-- Evaluation of `intrinsicFeatureCost`. -/
@[simp, grind =]
lemma intrinsicFeatureCost_apply (wDeg wOv p : ℝ) (u v : IntrinsicVertexFeature) :
    intrinsicFeatureCost wDeg wOv p u v =
      wDeg * |u.normDegree - v.normDegree| ^ p + wOv * |u.overlapSpread - v.overlapSpread| ^ p :=
  rfl
/-- Nonnegativity of `intrinsicFeatureCost` for nonnegative weights. -/
theorem intrinsicFeatureCost_nonneg {wDeg wOv : ℝ} (hdeg : 0 ≤ wDeg) (hov : 0 ≤ wOv)
    (p : ℝ) (u v : IntrinsicVertexFeature) :
    0 ≤ intrinsicFeatureCost wDeg wOv p u v :=
  add_nonneg (mul_nonneg hdeg (Real.rpow_nonneg (abs_nonneg _) p))
    (mul_nonneg hov (Real.rpow_nonneg (abs_nonneg _) p))
/-- Self-vanishing of `intrinsicFeatureCost` for $p > 0$. -/
theorem intrinsicFeatureCost_self (wDeg wOv : ℝ) {p : ℝ} (hp : 0 < p)
    (u : IntrinsicVertexFeature) :
    intrinsicFeatureCost wDeg wOv p u u = 0 := by
  rw [intrinsicFeatureCost_apply, sub_self, sub_self, abs_zero, Real.zero_rpow hp.ne']; ring
/-- Symmetry of `intrinsicFeatureCost`. -/
theorem intrinsicFeatureCost_comm (wDeg wOv p : ℝ) (u v : IntrinsicVertexFeature) :
    intrinsicFeatureCost wDeg wOv p u v = intrinsicFeatureCost wDeg wOv p v u := by
  rw [intrinsicFeatureCost_apply, intrinsicFeatureCost_apply, abs_sub_comm u.normDegree,
    abs_sub_comm u.overlapSpread]
/-- Agreement of `intrinsicFeatureCost` with `vertexFeatureCost` on coinciding landmarks. -/
theorem intrinsicFeatureCost_eq_vertexFeatureCost {M : Type*} [PseudoMetricSpace M]
    (c : M) (wGeo wDeg wOv : ℝ) {p : ℝ} (hp : 0 < p) (u v : IntrinsicVertexFeature) :
    intrinsicFeatureCost wDeg wOv p u v =
      vertexFeatureCost wGeo wDeg wOv p
        ⟨c, u.normDegree, u.overlapSpread⟩ ⟨c, v.normDegree, v.overlapSpread⟩ := by
  rw [intrinsicFeatureCost_apply, vertexFeatureCost_apply, dist_self, Real.zero_rpow hp.ne',
    mul_zero, zero_add]

/-- A finite coupling $\pi \in \Gamma(\mu, \nu)$ between two finite probability measures. -/
@[ext]
structure FinProbCoupling {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (μ : FinProbMeasure V₁) (ν : FinProbMeasure V₂) where
  /-- Mass transported from $i \in V_1$ to $j \in V_2$. -/
  entry : V₁ → V₂ → ℝ
  /-- Nonnegativity of coupling entries. -/
  nonneg' : ∀ i j, 0 ≤ entry i j
  /-- Row marginal constraint $\sum_j \pi_{ij} = \mu(\{i\})$. -/
  row_sum' : ∀ i, ∑ j, entry i j = μ {i}
  /-- Column marginal constraint $\sum_i \pi_{ij} = \nu(\{j\})$. -/
  col_sum' : ∀ j, ∑ i, entry i j = ν {j}

/-- Function coercion from `FinProbCoupling μ ν` to `V₁ → V₂ → ℝ`. -/
instance instCoeFunFinProbCoupling {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (μ : FinProbMeasure V₁) (ν : FinProbMeasure V₂) :
    CoeFun (FinProbCoupling μ ν) (fun _ ↦ V₁ → V₂ → ℝ) := ⟨FinProbCoupling.entry⟩

namespace FinProbCoupling

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {μ : FinProbMeasure V₁} {ν : FinProbMeasure V₂}

/-- Evaluation of a constructed `FinProbCoupling` on $(i, j)$. -/
@[simp]
lemma coe_mk (e : V₁ → V₂ → ℝ) (h1 : ∀ i j, 0 ≤ e i j)
    (h2 : ∀ i, ∑ j, e i j = μ {i}) (h3 : ∀ j, ∑ i, e i j = ν {j}) (i : V₁) (j : V₂) :
    (⟨e, h1, h2, h3⟩ : FinProbCoupling μ ν) i j = e i j := rfl
/-- Extensionality equivalence for `FinProbCoupling` via entrywise evaluation. -/
lemma ext_apply_iff {π₁ π₂ : FinProbCoupling μ ν} :
    π₁ = π₂ ↔ ∀ i j, π₁ i j = π₂ i j :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ FinProbCoupling.ext (funext fun i ↦ funext (h i))⟩
/-- Every entry $\pi_{ij}$ of a coupling is nonnegative. -/
lemma nonneg (π : FinProbCoupling μ ν) (i : V₁) (j : V₂) : 0 ≤ π i j := π.nonneg' i j
/-- Row marginal sum $\sum_{j \in V_2} \pi_{ij} = \mu(\{i\})$. -/
@[simp]
lemma row_sum (π : FinProbCoupling μ ν) (i : V₁) : ∑ j : V₂, π i j = μ {i} := π.row_sum' i
/-- Column marginal sum $\sum_{i \in V_1} \pi_{ij} = \nu(\{j\})$. -/
@[simp]
lemma col_sum (π : FinProbCoupling μ ν) (j : V₂) : ∑ i : V₁, π i j = ν {j} := π.col_sum' j
/-- Every entry $\pi_{ij}$ is bounded above by its row marginal $\mu(\{i\})$. -/
lemma le_row (π : FinProbCoupling μ ν) (i : V₁) (j : V₂) : π i j ≤ μ {i} := by
  rw [← π.row_sum i]; exact Finset.single_le_sum (fun k _ ↦ π.nonneg i k) (Finset.mem_univ j)
/-- Every entry $\pi_{ij}$ is bounded above by its column marginal $\nu(\{j\})$. -/
lemma le_col (π : FinProbCoupling μ ν) (i : V₁) (j : V₂) : π i j ≤ ν {j} := by
  rw [← π.col_sum j]; exact Finset.single_le_sum (fun k _ ↦ π.nonneg k j) (Finset.mem_univ i)
/-- Every entry $\pi_{ij}$ is at most $1$. -/
lemma le_one (π : FinProbCoupling μ ν) (i : V₁) (j : V₂) : π i j ≤ 1 :=
  (π.le_row i j).trans (μ.le_one {i})
/-- Every entry $\pi_{ij}$ lies in $[0, 1]$. -/
lemma mem_Icc (π : FinProbCoupling μ ν) (i : V₁) (j : V₂) : π i j ∈ Set.Icc 0 1 :=
  ⟨π.nonneg i j, π.le_one i j⟩
/-- Total mass conservation $\sum_{i, j} \pi_{ij} = 1$. -/
theorem sum_eq_one (π : FinProbCoupling μ ν) : ∑ i : V₁, ∑ j : V₂, π i j = 1 := by simp

/-- The independent product coupling $\pi_{ij} = \mu(\{i\}) \nu(\{j\})$. -/
def productCoupling (μ : FinProbMeasure V₁) (ν : FinProbMeasure V₂) :
    FinProbCoupling μ ν where
  entry i j := μ {i} * ν {j}
  nonneg' i j := mul_nonneg (μ.nonneg {i}) (ν.nonneg {j})
  row_sum' i := by rw [← Finset.mul_sum, ν.sum_singleton_univ, mul_one]
  col_sum' j := by rw [← Finset.sum_mul, μ.sum_singleton_univ, one_mul]
/-- Entrywise evaluation of `productCoupling`. -/
@[simp, grind =]
lemma productCoupling_apply (μ : FinProbMeasure V₁) (ν : FinProbMeasure V₂) (i : V₁) (j : V₂) :
    productCoupling μ ν i j = μ {i} * ν {j} := rfl
/-- Any two finite probability measures admit a coupling via `productCoupling`. -/
instance instNonemptyFinProbCoupling (μ : FinProbMeasure V₁) (ν : FinProbMeasure V₂) :
    Nonempty (FinProbCoupling μ ν) := ⟨productCoupling μ ν⟩

/-- Transpose a coupling $\pi \in \Gamma(\mu, \nu)$ to $\pi^\top \in \Gamma(\nu, \mu)$. -/
def transpose (π : FinProbCoupling μ ν) : FinProbCoupling ν μ where
  entry j i := π i j
  nonneg' j i := π.nonneg i j
  row_sum' j := π.col_sum j
  col_sum' i := π.row_sum i
/-- Entrywise evaluation of `FinProbCoupling.transpose`. -/
@[simp, grind =]
lemma transpose_apply (π : FinProbCoupling μ ν) (j : V₂) (i : V₁) :
    π.transpose j i = π i j := rfl

end FinProbCoupling

/-- Couplings $\Gamma(\nu_X, \nu_Y)$ between the vertex distributions of two probabilistic Ball
Mapper graphs. -/
abbrev GraphCoupling {X₁ X₂ V₁ V₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    [Fintype X₁] [Fintype X₂] [Fintype V₁] [Fintype V₂]
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :=
  FinProbCoupling G₁.vertexDist G₂.vertexDist

section PlanSetAndBridges

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  (μ : FinProbMeasure V₁) (ν : FinProbMeasure V₂)

/-- The set of nonnegative real arrays on $V_1 \times V_2$ with marginals $\mu$ and $\nu$. -/
def couplingPlanSet : Set (V₁ × V₂ → ℝ) :=
  {f | (∀ q, 0 ≤ f q) ∧ (∀ i, ∑ j, f (i, j) = μ {i}) ∧ (∀ j, ∑ i, f (i, j) = ν {j})}
/-- Unfolding formula for `couplingPlanSet`. -/
lemma couplingPlanSet_def :
    couplingPlanSet μ ν =
      {f | (∀ q, 0 ≤ f q) ∧ (∀ i, ∑ j, f (i, j) = μ {i}) ∧ (∀ j, ∑ i, f (i, j) = ν {j})} :=
  rfl
/-- Membership characterization for `couplingPlanSet`. -/
lemma mem_couplingPlanSet_iff {f : V₁ × V₂ → ℝ} :
    f ∈ couplingPlanSet μ ν ↔
      (∀ q, 0 ≤ f q) ∧ (∀ i, ∑ j, f (i, j) = μ {i}) ∧ (∀ j, ∑ i, f (i, j) = ν {j}) := Iff.rfl
/-- Identification of `couplingPlanSet μ ν` with `TauCeti.RealPlans μ.toPMF ν.toPMF`. -/
theorem couplingPlanSet_eq_realPlans :
    couplingPlanSet μ ν = TauCeti.RealPlans μ.toPMF ν.toPMF := by
  ext f; simp [couplingPlanSet, TauCeti.RealPlans, FinProbMeasure.nonneg]
/-- Compactness of `couplingPlanSet μ ν`. -/
theorem isCompact_couplingPlanSet : IsCompact (couplingPlanSet μ ν) := by
  rw [couplingPlanSet_eq_realPlans]; exact TauCeti.isCompact_realPlans
/-- Convexity of `couplingPlanSet μ ν`. -/
theorem convex_couplingPlanSet : Convex ℝ (couplingPlanSet μ ν) := by
  rintro f ⟨hf0, hfr, hfc⟩ g ⟨hg0, hgr, hgc⟩ a b ha hb hab
  refine ⟨fun q ↦ add_nonneg (mul_nonneg ha (hf0 q)) (mul_nonneg hb (hg0 q)), fun i ↦ ?_,
    fun j ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hfr i, hgr i, ← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hfc j, hgc j, ← add_mul, hab, one_mul]

private def toPlan {μ : FinProbMeasure V₁} {ν : FinProbMeasure V₂}
    (π : FinProbCoupling μ ν) : V₁ × V₂ → ℝ := fun q ↦ π q.1 q.2
private lemma toPlan_mem {μ : FinProbMeasure V₁} {ν : FinProbMeasure V₂}
    (π : FinProbCoupling μ ν) : toPlan π ∈ couplingPlanSet μ ν :=
  ⟨fun q ↦ π.nonneg q.1 q.2, π.row_sum, π.col_sum⟩
private def ofPlan {μ : FinProbMeasure V₁} {ν : FinProbMeasure V₂}
    {f : V₁ × V₂ → ℝ} (hf : f ∈ couplingPlanSet μ ν) : FinProbCoupling μ ν :=
  ⟨fun i j ↦ f (i, j), fun i j ↦ hf.1 (i, j), hf.2.1, hf.2.2⟩

/-- Convert `FinProbCoupling μ ν` to a `TauCeti.TransportMatrix μ.toPMF ν.toPMF`. -/
noncomputable def toTransportMatrix {μ : FinProbMeasure V₁} {ν : FinProbMeasure V₂}
    (π : FinProbCoupling μ ν) : TauCeti.TransportMatrix μ.toPMF ν.toPMF where
  matrix i j := ENNReal.ofReal (π i j)
  row_sum i := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ π.nonneg i j), π.row_sum i,
      FinProbMeasure.toPMF_apply]
  col_sum j := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ π.nonneg i j), π.col_sum j,
      FinProbMeasure.toPMF_apply]

/-- Entrywise evaluation of `toTransportMatrix`. -/
@[simp, grind =]
lemma toTransportMatrix_apply {μ : FinProbMeasure V₁} {ν : FinProbMeasure V₂}
    (π : FinProbCoupling μ ν) (i : V₁) (j : V₂) :
    toTransportMatrix π i j = ENNReal.ofReal (π i j) := rfl

/-- Convert a `TauCeti.TransportMatrix μ.toPMF ν.toPMF` to `FinProbCoupling μ ν`. -/
noncomputable def ofTransportMatrix {μ : FinProbMeasure V₁} {ν : FinProbMeasure V₂}
    (A : TauCeti.TransportMatrix μ.toPMF ν.toPMF) : FinProbCoupling μ ν where
  entry i j := (A i j).toReal
  nonneg' _ _ := ENNReal.toReal_nonneg
  row_sum' i := by
    rw [← ENNReal.toReal_sum (fun j _ ↦ A.apply_ne_top i j), A.row_sum i,
      FinProbMeasure.toPMF_apply, ENNReal.toReal_ofReal (μ.nonneg {i})]
  col_sum' j := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ A.apply_ne_top i j), A.col_sum j,
      FinProbMeasure.toPMF_apply, ENNReal.toReal_ofReal (ν.nonneg {j})]

/-- Entrywise evaluation of `ofTransportMatrix`. -/
@[simp, grind =]
lemma ofTransportMatrix_apply {μ : FinProbMeasure V₁} {ν : FinProbMeasure V₂}
    (A : TauCeti.TransportMatrix μ.toPMF ν.toPMF) (i : V₁) (j : V₂) :
    ofTransportMatrix A i j = (A i j).toReal := rfl

/-- Canonical equivalence between `FinProbCoupling μ ν` and
`TauCeti.TransportMatrix μ.toPMF ν.toPMF`. -/
noncomputable def finProbCouplingEquivTransportMatrix :
    FinProbCoupling μ ν ≃ TauCeti.TransportMatrix μ.toPMF ν.toPMF where
  toFun := toTransportMatrix
  invFun := ofTransportMatrix
  left_inv π := FinProbCoupling.ext_apply_iff.mpr fun i j ↦
    ENNReal.toReal_ofReal (π.nonneg i j)
  right_inv A := TauCeti.TransportMatrix.ext fun i j ↦
    ENNReal.ofReal_toReal (A.apply_ne_top i j)

end PlanSetAndBridges

section FeatureTransport

variable {V₁ V₂ Φ₁ Φ₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Feature transport cost of a real plan $f : V_1 \times V_2 \to \mathbb{R}$. -/
def featureTransportPlanCost (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (f : V₁ × V₂ → ℝ) : ℝ :=
  ∑ i : V₁, ∑ j : V₂, cost (φ₁ i) (φ₂ j) * f (i, j)

/-- Unfolding formula for `featureTransportPlanCost`. -/
lemma featureTransportPlanCost_def (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (f : V₁ × V₂ → ℝ) :
    featureTransportPlanCost cost φ₁ φ₂ f =
      ∑ i : V₁, ∑ j : V₂, cost (φ₁ i) (φ₂ j) * f (i, j) := rfl

/-- Evaluation of `featureTransportPlanCost`. -/
@[simp, grind =]
lemma featureTransportPlanCost_apply (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (f : V₁ × V₂ → ℝ) :
    featureTransportPlanCost cost φ₁ φ₂ f =
      ∑ i : V₁, ∑ j : V₂, cost (φ₁ i) (φ₂ j) * f (i, j) := rfl

private lemma continuous_featureTransportPlanCost (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) :
    Continuous (featureTransportPlanCost cost φ₁ φ₂) := by
  simp_rw [funext (featureTransportPlanCost_def cost φ₁ φ₂)]
  fun_prop

/-- Feature transport cost $\sum_{i, j} c(\phi_1(i), \phi_2(j)) \pi_{ij}$ of a coupling $\pi$. -/
def featureTransportCost {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (π : FinProbCoupling μ₁ μ₂) : ℝ :=
  ∑ i : V₁, ∑ j : V₂, cost (φ₁ i) (φ₂ j) * π i j

/-- Unfolding formula for `featureTransportCost`. -/
lemma featureTransportCost_def {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (π : FinProbCoupling μ₁ μ₂) :
    featureTransportCost cost φ₁ φ₂ π =
      ∑ i : V₁, ∑ j : V₂, cost (φ₁ i) (φ₂ j) * π i j := rfl

/-- Evaluation of `featureTransportCost`. -/
@[simp, grind =]
lemma featureTransportCost_apply {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (π : FinProbCoupling μ₁ μ₂) :
    featureTransportCost cost φ₁ φ₂ π =
      ∑ i : V₁, ∑ j : V₂, cost (φ₁ i) (φ₂ j) * π i j := rfl

/-- Nonnegativity of `featureTransportCost` for nonnegative ground costs. -/
theorem featureTransportCost_nonneg {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    {cost : Φ₁ → Φ₂ → ℝ} {φ₁ : V₁ → Φ₁} {φ₂ : V₂ → Φ₂}
    (hcost : ∀ i j, 0 ≤ cost (φ₁ i) (φ₂ j)) (π : FinProbCoupling μ₁ μ₂) :
    0 ≤ featureTransportCost cost φ₁ φ₂ π :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hcost i j) (π.nonneg i j)

end FeatureTransport

section VertexWasserstein

variable {X₁ X₂ V₁ V₂ Φ₁ Φ₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
  [Fintype X₁] [Fintype X₂] [Fintype V₁] [Fintype V₂]

/-- Minimum feature transport cost $\inf_{\pi \in \Gamma(\nu_1, \nu_2)} \sum_{i,j}
c(\phi_1(i), \phi_2(j)) \pi_{ij}$. -/
noncomputable def vertexWassersteinDistPow (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) : ℝ :=
  sInf (Set.range fun π : GraphCoupling G₁ G₂ ↦ featureTransportCost cost φ₁ φ₂ π)

/-- Unfolding formula for `vertexWassersteinDistPow`. -/
lemma vertexWassersteinDistPow_def (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    vertexWassersteinDistPow cost φ₁ φ₂ G₁ G₂ =
      sInf (Set.range fun π : GraphCoupling G₁ G₂ ↦ featureTransportCost cost φ₁ φ₂ π) := rfl

/-- Attainment of the minimum feature transport cost over `GraphCoupling G₁ G₂`. -/
theorem exists_min_featureTransportCost (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    ∃ π : GraphCoupling G₁ G₂, ∀ σ : GraphCoupling G₁ G₂,
      featureTransportCost cost φ₁ φ₂ π ≤ featureTransportCost cost φ₁ φ₂ σ := by
  obtain ⟨f, hf, hmin⟩ := (isCompact_couplingPlanSet G₁.vertexDist G₂.vertexDist).exists_isMinOn
    ⟨_, toPlan_mem (FinProbCoupling.productCoupling G₁.vertexDist G₂.vertexDist)⟩
    (continuous_featureTransportPlanCost cost φ₁ φ₂).continuousOn
  exact ⟨ofPlan hf, fun σ ↦ isMinOn_iff.1 hmin _ (toPlan_mem σ)⟩

private lemma bddBelow_range_featureTransportCost (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    BddBelow (Set.range fun π : GraphCoupling G₁ G₂ ↦ featureTransportCost cost φ₁ φ₂ π) := by
  obtain ⟨π₀, hπ₀⟩ := exists_min_featureTransportCost cost φ₁ φ₂ G₁ G₂
  exact ⟨featureTransportCost cost φ₁ φ₂ π₀, by rintro r ⟨σ, rfl⟩; exact hπ₀ σ⟩

/-- Every coupling bounds `vertexWassersteinDistPow` from above. -/
theorem vertexWassersteinDistPow_le (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    (π : GraphCoupling G₁ G₂) :
    vertexWassersteinDistPow cost φ₁ φ₂ G₁ G₂ ≤ featureTransportCost cost φ₁ φ₂ π :=
  csInf_le (bddBelow_range_featureTransportCost cost φ₁ φ₂ G₁ G₂) ⟨π, rfl⟩

/-- A lower bound valid on every coupling bounds `vertexWassersteinDistPow` from below. -/
theorem le_vertexWassersteinDistPow (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂} {r : ℝ}
    (h : ∀ π : GraphCoupling G₁ G₂, r ≤ featureTransportCost cost φ₁ φ₂ π) :
    r ≤ vertexWassersteinDistPow cost φ₁ φ₂ G₁ G₂ :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨π, rfl⟩; exact h π)

/-- Nonnegativity of `vertexWassersteinDistPow` for nonnegative costs. -/
theorem vertexWassersteinDistPow_nonneg {cost : Φ₁ → Φ₂ → ℝ} {φ₁ : V₁ → Φ₁} {φ₂ : V₂ → Φ₂}
    (hcost : ∀ i j, 0 ≤ cost (φ₁ i) (φ₂ j))
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    0 ≤ vertexWassersteinDistPow cost φ₁ φ₂ G₁ G₂ :=
  le_vertexWassersteinDistPow cost φ₁ φ₂ fun π ↦ featureTransportCost_nonneg hcost π

/-- The $p$-Wasserstein vertex distance
$W_p(\alpha_1, \alpha_2) = (\min_{\pi \in \Gamma(\nu_1, \nu_2)} \sum_{i,j}
d(\phi_1(i), \phi_2(j))^p \pi_{ij})^{1/p}$ on a pseudometric feature space $\Phi$. -/
noncomputable def vertexWassersteinDist (p : ℝ) {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) : ℝ :=
  (vertexWassersteinDistPow (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ G₁ G₂) ^ (1 / p)

/-- Unfolding formula for `vertexWassersteinDist`. -/
lemma vertexWassersteinDist_def (p : ℝ) {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    vertexWassersteinDist p φ₁ φ₂ G₁ G₂ =
      (vertexWassersteinDistPow (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ G₁ G₂) ^ (1 / p) := rfl

/-- Nonnegativity of `vertexWassersteinDist`. -/
theorem vertexWassersteinDist_nonneg (p : ℝ) {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    0 ≤ vertexWassersteinDist p φ₁ φ₂ G₁ G₂ := by
  have h0 : 0 ≤ vertexWassersteinDistPow (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ G₁ G₂ :=
    vertexWassersteinDistPow_nonneg (φ₁ := φ₁) (φ₂ := φ₂)
      (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) G₁ G₂
  rw [vertexWassersteinDist_def]; exact Real.rpow_nonneg h0 (1 / p)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → MeasureTheory.Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma finset_sum_lintegral_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → MeasureTheory.Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ z, f z ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫⁻ z, f z ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [Finset.sum_insert ha, MeasureTheory.lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma finset_sum_lintegral_fun {α ι : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ z, (∑ i ∈ s, f i z) ∂μ = ∑ i ∈ s, ∫⁻ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a E)
    have hfE : ∀ i ∈ E, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.lintegral_add_left hfa, ih hfE]

private noncomputable def discreteFeatureCoupling {Φ : Type*} [MeasurableSpace Φ]
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    (π : GraphCoupling G₁ G₂) (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) :
    MeasureTheory.Measure (Φ × Φ) :=
  ∑ i : V₁, ∑ j : V₂, ENNReal.ofReal (π i j) • MeasureTheory.Measure.dirac (φ₁ i, φ₂ j)

private lemma discreteFeatureCoupling_apply {Φ : Type*} [MeasurableSpace Φ]
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    (π : GraphCoupling G₁ G₂) (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (s : Set (Φ × Φ)) :
    discreteFeatureCoupling π φ₁ φ₂ s =
      ∑ i : V₁, ∑ j : V₂, ENNReal.ofReal (π i j) *
        MeasureTheory.Measure.dirac (φ₁ i, φ₂ j) s := by
  rw [discreteFeatureCoupling, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finset_sum_measure_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]

private lemma isCoupling_discreteFeatureCoupling {Φ : Type*} [MeasurableSpace Φ]
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    (π : GraphCoupling G₁ G₂) (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) :
    TauCeti.IsCoupling (discreteFeatureCoupling π φ₁ φ₂)
      (G₁.featureMeasure φ₁) (G₂.featureMeasure φ₂) where
  fst_eq := by
    refine MeasureTheory.Measure.ext fun s hs ↦ ?_
    rw [MeasureTheory.Measure.fst_apply hs, ← Set.prod_univ, discreteFeatureCoupling_apply,
      G₁.featureMeasure_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdir : ∀ j : V₂, MeasureTheory.Measure.dirac (φ₁ i, φ₂ j) (s ×ˢ Set.univ) =
        MeasureTheory.Measure.dirac (φ₁ i) s := fun j ↦ by
      rw [MeasureTheory.Measure.dirac_apply' _ (hs.prod MeasurableSet.univ),
        MeasureTheory.Measure.dirac_apply' _ hs]
      by_cases hi : φ₁ i ∈ s <;> simp [hi]
    simp_rw [hdir, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ π.nonneg i j), π.row_sum i,
      G₁.vertexWeight_apply i]
  snd_eq := by
    refine MeasureTheory.Measure.ext fun t ht ↦ ?_
    rw [MeasureTheory.Measure.snd_apply ht, ← Set.univ_prod, discreteFeatureCoupling_apply,
      G₂.featureMeasure_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdir : ∀ i : V₁, MeasureTheory.Measure.dirac (φ₁ i, φ₂ j) (Set.univ ×ˢ t) =
        MeasureTheory.Measure.dirac (φ₂ j) t := fun i ↦ by
      rw [MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.univ.prod ht),
        MeasureTheory.Measure.dirac_apply' _ ht]
      by_cases hj : φ₂ j ∈ t <;> simp [hj]
    simp_rw [hdir, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ π.nonneg i j), π.col_sum j,
      G₂.vertexWeight_apply j]

private lemma eLpNorm_discreteFeatureCoupling {Φ : Type*} [PseudoMetricSpace Φ]
    [MeasurableSpace Φ] [MeasurableSingletonClass Φ]
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    (π : GraphCoupling G₁ G₂) (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) {p : ℝ} (hp : 0 < p) :
    MeasureTheory.eLpNorm (fun z : Φ × Φ ↦ edist z.1 z.2) (ENNReal.ofReal p)
        (discreteFeatureCoupling π φ₁ φ₂) =
      ENNReal.ofReal ((featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ π) ^ (1 / p)) := by
  classical
  set S : Finset (Φ × Φ) := (Finset.univ.image φ₁) ×ˢ (Finset.univ.image φ₂)
  let g : Φ × Φ → ℝ≥0∞ := fun z ↦ ∑ w ∈ S, if z = w then edist w.1 w.2 else 0
  have hg_meas : Measurable g :=
    Finset.measurable_sum S fun w _ ↦
      Measurable.ite (measurableSet_singleton w) measurable_const measurable_const
  have hS_null : discreteFeatureCoupling π φ₁ φ₂ (S : Set (Φ × Φ))ᶜ = 0 := by
    rw [discreteFeatureCoupling_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [MeasureTheory.Measure.dirac_apply' _ (Finset.measurableSet S).compl,
      Set.indicator_of_notMem (by simp [S]), mul_zero]
  have hae : (fun z : Φ × Φ ↦ edist z.1 z.2) =ᵐ[discreteFeatureCoupling π φ₁ φ₂] g := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun z hz ↦ ?_) hS_null
    rw [Set.mem_compl_iff, Finset.mem_coe]; intro hmem; apply hz; simp [g, hmem]
  have haem : AEMeasurable (fun z : Φ × Φ ↦ edist z.1 z.2)
      (discreteFeatureCoupling π φ₁ φ₂) := hg_meas.aemeasurable.congr hae.symm
  rw [TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_ne_zero_iff.2 hp)
    ENNReal.ofReal_ne_top haem, ENNReal.toReal_ofReal hp.le]
  have hint : ∫⁻ z, edist z.1 z.2 ^ p ∂(discreteFeatureCoupling π φ₁ φ₂) =
      ENNReal.ofReal (featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ π) := by
    rw [discreteFeatureCoupling, finset_sum_lintegral_measure, featureTransportCost_apply,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Real.rpow_nonneg dist_nonneg p) (π.nonneg i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finset_sum_lintegral_measure, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg p) (π.nonneg i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac, smul_eq_mul,
      edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg p), mul_comm]
  rw [hint]
  have hcost0 : 0 ≤ featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ π :=
    featureTransportCost_nonneg (φ₁ := φ₁) (φ₂ := φ₂)
      (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) π
  exact ENNReal.ofReal_rpow_of_nonneg hcost0 (one_div_nonneg.mpr hp.le)

private lemma measure_singleton_prod_finset_eq {Φ Ψ : Type*}
    [MeasurableSpace Φ] [MeasurableSingletonClass Φ]
    [MeasurableSpace Ψ] [MeasurableSingletonClass Ψ]
    {γ : MeasureTheory.Measure (Φ × Ψ)} {U : Finset Ψ}
    (hU : γ (Set.univ ×ˢ (U : Set Ψ)ᶜ) = 0) (u : Φ) :
    ∑ v ∈ U, γ {(u, v)} = γ.fst {u} := by
  classical
  have hbi : (⋃ v ∈ U, ({(u, v)} : Set (Φ × Ψ))) = ({u} : Set Φ) ×ˢ (U : Set Ψ) := by
    ext ⟨a, b⟩; simp [eq_comm]
  have hsum_eq : ∑ v ∈ U, γ {(u, v)} = γ (({u} : Set Φ) ×ˢ (U : Set Ψ)) := by
    rw [← hbi]
    exact (MeasureTheory.measure_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      (fun v _ ↦ measurableSet_singleton (u, v))).symm
  have hunion : (({u} : Set Φ) ×ˢ Set.univ) =
      (({u} : Set Φ) ×ˢ (U : Set Ψ)) ∪ (({u} : Set Φ) ×ˢ (U : Set Ψ)ᶜ) := by
    ext ⟨a, b⟩
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, Set.mem_union,
      Finset.mem_coe, Set.mem_compl_iff]; tauto
  have hdisj : Disjoint (({u} : Set Φ) ×ˢ (U : Set Ψ)) (({u} : Set Φ) ×ˢ (U : Set Ψ)ᶜ) :=
    Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
  have hnull : γ (({u} : Set Φ) ×ˢ (U : Set Ψ)ᶜ) = 0 :=
    MeasureTheory.measure_mono_null (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl) hU
  have hmU : MeasurableSet (U : Set Ψ) := Finset.measurableSet U
  rw [hsum_eq, ← add_zero (γ (({u} : Set Φ) ×ˢ (U : Set Ψ))), ← hnull,
    ← MeasureTheory.measure_union hdisj ((measurableSet_singleton u).prod hmU.compl),
    ← hunion, MeasureTheory.Measure.fst_apply (measurableSet_singleton u), Set.prod_univ]

private lemma sum_fiberwise_split {V Φ : Type*} [Fintype V] [DecidableEq Φ]
    (φ : V → Φ) (w : V → ℝ) (f : Φ → ℝ)
    (hf : ∀ u ∈ Finset.univ.image φ,
      (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = u), w j) = 0 → f u = 0) :
    (∑ j : V,
      if (∑ k ∈ Finset.univ.filter (fun k ↦ φ k = φ j), w k) = 0 then 0
      else f (φ j) * (w j / (∑ k ∈ Finset.univ.filter (fun k ↦ φ k = φ j), w k))) =
      ∑ u ∈ Finset.univ.image φ, f u := by
  let α : Φ → ℝ := fun u ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ φ k = u), w k
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun j _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ j))]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  by_cases h0 : α u = 0
  · rw [hf u hu h0]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hφj : φ j = u := (Finset.mem_filter.mp hj).2; simp [α, hφj, h0]
  · have hcongr : ∀ j ∈ Finset.univ.filter (fun j ↦ φ j = u),
        (if α (φ j) = 0 then 0 else f (φ j) * (w j / α (φ j))) =
          (f u / α u) * w j := fun j hj ↦ by
      have hφj : φ j = u := (Finset.mem_filter.mp hj).2
      rw [hφj, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    exact div_mul_cancel₀ (f u) h0

private lemma le_eLpNorm_of_isCoupling {Φ : Type*} [PseudoMetricSpace Φ]
    [MeasurableSpace Φ] [MeasurableSingletonClass Φ]
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) {p : ℝ} (hp : 0 < p)
    (γ : MeasureTheory.Measure (Φ × Φ))
    (hγ : TauCeti.IsCoupling γ (G₁.featureMeasure φ₁) (G₂.featureMeasure φ₂)) :
    ENNReal.ofReal (vertexWassersteinDist p φ₁ φ₂ G₁ G₂) ≤
      MeasureTheory.eLpNorm (fun z : Φ × Φ ↦ edist z.1 z.2) (ENNReal.ofReal p) γ := by
  classical
  by_cases hmeas : MeasureTheory.AEStronglyMeasurable (fun z : Φ × Φ ↦ edist z.1 z.2) γ
  · set U₁ : Finset Φ := Finset.univ.image φ₁
    set U₂ : Finset Φ := Finset.univ.image φ₂
    have hmU₁ : MeasurableSet (U₁ : Set Φ) := Finset.measurableSet U₁
    have hmU₂ : MeasurableSet (U₂ : Set Φ) := Finset.measurableSet U₂
    have hU₁_null : γ ((U₁ : Set Φ)ᶜ ×ˢ Set.univ) = 0 := by
      rw [hγ.measure_prod_univ hmU₁.compl, G₁.featureMeasure_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [MeasureTheory.Measure.dirac_apply' _ hmU₁.compl,
          Set.indicator_of_notMem (by simp [U₁]), mul_zero]
    have hU₂_null : γ (Set.univ ×ˢ (U₂ : Set Φ)ᶜ) = 0 := by
      rw [hγ.measure_univ_prod hmU₂.compl, G₂.featureMeasure_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [MeasureTheory.Measure.dirac_apply' _ hmU₂.compl,
          Set.indicator_of_notMem (by simp [U₂]), mul_zero]
    have hprod_null : γ ((U₁ ×ˢ U₂ : Finset (Φ × Φ)) : Set (Φ × Φ))ᶜ = 0 := by
      refine MeasureTheory.measure_mono_null (fun z hz ↦ ?_)
        (MeasureTheory.measure_union_null hU₁_null hU₂_null)
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product, not_and] at hz
      by_cases hz1 : z.1 ∈ U₁
      · exact Or.inr ⟨Set.mem_univ _, hz hz1⟩
      · exact Or.inl ⟨hz1, Set.mem_univ _⟩
    let h : Φ × Φ → ℝ≥0∞ := fun z ↦
      ∑ q ∈ U₁ ×ˢ U₂, Set.indicator {q} (fun _ ↦ edist q.1 q.2 ^ p) z
    have hae : (fun z : Φ × Φ ↦ edist z.1 z.2 ^ p) =ᵐ[γ] h := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (fun z hz ↦ ?_) hprod_null
      rw [Set.mem_compl_iff, Finset.mem_coe]; intro hmem; apply hz
      have hsum : h z = ∑ q ∈ U₁ ×ˢ U₂, if z = q then edist q.1 q.2 ^ p else 0 :=
        Finset.sum_congr rfl fun q _ ↦ by simp [Set.indicator]
      rw [hsum, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hnot ↦ (hnot hmem).elim]
    have hint : ∫⁻ z, edist z.1 z.2 ^ p ∂γ =
        ∑ u ∈ U₁, ∑ v ∈ U₂, edist u v ^ p * γ {(u, v)} := by
      rw [MeasureTheory.lintegral_congr_ae hae, finset_sum_lintegral_fun _ _ _
        (fun q _ ↦ measurable_const.indicator (measurableSet_singleton q))]
      have hterm : ∀ q : Φ × Φ,
          ∫⁻ z, Set.indicator {q} (fun _ ↦ edist q.1 q.2 ^ p) z ∂γ =
            edist q.1 q.2 ^ p * γ {q} := fun q ↦ by
        rw [MeasureTheory.lintegral_indicator (measurableSet_singleton q),
          MeasureTheory.setLIntegral_const]
      simp_rw [hterm, Finset.sum_product]
    let α₁ : Φ → ℝ := fun u ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ φ₁ i = u), G₁.vertexWeight i
    let α₂ : Φ → ℝ := fun v ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ φ₂ j = v), G₂.vertexWeight j
    have hα₁_nn : ∀ u, 0 ≤ α₁ u := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ G₁.vertexWeight_nonneg _
    have hα₂_nn : ∀ v, 0 ≤ α₂ v := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ G₂.vertexWeight_nonneg _
    have hα₁_eq : ∀ u, (G₁.featureMeasure φ₁) {u} = ENNReal.ofReal (α₁ u) := fun u ↦ by
      rw [G₁.featureMeasure_apply,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ G₁.vertexWeight_nonneg _), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton u)]
      split_ifs with hi <;> simp [hi]
    have hα₂_eq : ∀ v, (G₂.featureMeasure φ₂) {v} = ENNReal.ofReal (α₂ v) := fun v ↦ by
      rw [G₂.featureMeasure_apply,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ G₂.vertexWeight_nonneg _), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton v)]
      split_ifs with hj <;> simp [hj]
    have hrow_γ : ∀ u, ∑ v ∈ U₂, γ {(u, v)} = ENNReal.ofReal (α₁ u) := fun u ↦ by
      rw [measure_singleton_prod_finset_eq hU₂_null u, hγ.fst_eq, hα₁_eq u]
    have hcol_γ : ∀ v, ∑ u ∈ U₁, γ {(u, v)} = ENNReal.ofReal (α₂ v) := fun v ↦ by
      have hswapU₁ : (γ.map Prod.swap) (Set.univ ×ˢ (U₁ : Set Φ)ᶜ) = 0 := by
        rw [MeasureTheory.Measure.map_apply measurable_swap (MeasurableSet.univ.prod hmU₁.compl)]
        have hpre : Prod.swap ⁻¹' ((Set.univ : Set Φ) ×ˢ (U₁ : Set Φ)ᶜ) =
            (U₁ : Set Φ)ᶜ ×ˢ (Set.univ : Set Φ) := by
          ext ⟨a, b⟩; simp
        rwa [hpre]
      have hsum_swap : ∑ u ∈ U₁, γ {(u, v)} = ∑ u ∈ U₁, (γ.map Prod.swap) {(v, u)} := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [MeasureTheory.Measure.map_apply measurable_swap (measurableSet_singleton (v, u))]
        congr 1; ext ⟨a, b⟩; simp [Prod.swap, eq_comm, and_comm]
      rw [hsum_swap, measure_singleton_prod_finset_eq hswapU₁ v, MeasureTheory.Measure.fst_map_swap,
        hγ.snd_eq, hα₂_eq v]
    have hγ_ne_top : ∀ u v, γ {(u, v)} ≠ ∞ := fun u v ↦
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (calc
        γ {(u, v)} ≤ γ ({u} ×ˢ Set.univ) := MeasureTheory.measure_mono (by simp [Set.subset_def])
        _ = ENNReal.ofReal (α₁ u) := by
          rw [hγ.measure_prod_univ (measurableSet_singleton u), hα₁_eq u])
    let g : Φ → Φ → ℝ := fun u v ↦ (γ {(u, v)}).toReal
    have hg_row : ∀ u, ∑ v ∈ U₂, g u v = α₁ u := fun u ↦ by
      rw [← ENNReal.toReal_sum (fun v _ ↦ hγ_ne_top u v), hrow_γ u,
        ENNReal.toReal_ofReal (hα₁_nn u)]
    have hg_col : ∀ v, ∑ u ∈ U₁, g u v = α₂ v := fun v ↦ by
      rw [← ENNReal.toReal_sum (fun u _ ↦ hγ_ne_top u v), hcol_γ v,
        ENNReal.toReal_ofReal (hα₂_nn v)]
    have hw_le_α₁ : ∀ i : V₁, G₁.vertexWeight i ≤ α₁ (φ₁ i) := fun i ↦
      Finset.single_le_sum (f := G₁.vertexWeight) (fun _ _ ↦ G₁.vertexWeight_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
    have hw_le_α₂ : ∀ j : V₂, G₂.vertexWeight j ≤ α₂ (φ₂ j) := fun j ↦
      Finset.single_le_sum (f := G₂.vertexWeight) (fun _ _ ↦ G₂.vertexWeight_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
    have hg_le_α₁ : ∀ u, ∀ v ∈ U₂, g u v ≤ α₁ u := fun u v hv ↦
      (Finset.single_le_sum (f := g u) (fun _ _ ↦ ENNReal.toReal_nonneg) hv).trans_eq (hg_row u)
    have hg_le_α₂ : ∀ u ∈ U₁, ∀ v, g u v ≤ α₂ v := fun u hu v ↦
      (Finset.single_le_sum (f := fun x ↦ g x v) (fun _ _ ↦ ENNReal.toReal_nonneg) hu).trans_eq
        (hg_col v)
    let π : GraphCoupling G₁ G₂ :=
      { entry := fun i j ↦
          if α₁ (φ₁ i) = 0 ∨ α₂ (φ₂ j) = 0 then 0
          else g (φ₁ i) (φ₂ j) * (G₁.vertexWeight i / α₁ (φ₁ i)) *
            (G₂.vertexWeight j / α₂ (φ₂ j))
        nonneg' := fun i j ↦ by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
              (div_nonneg (G₁.vertexWeight_nonneg i) (hα₁_nn _)))
              (div_nonneg (G₂.vertexWeight_nonneg j) (hα₂_nn _))
        row_sum' := fun i ↦ by
          rw [← G₁.vertexWeight_apply i]
          by_cases h1 : α₁ (φ₁ i) = 0
          · rw [le_antisymm ((hw_le_α₁ i).trans_eq h1) (G₁.vertexWeight_nonneg i)]; simp [h1]
          · have hcongr : ∀ j : V₂,
                (if α₁ (φ₁ i) = 0 ∨ α₂ (φ₂ j) = 0 then 0
                 else g (φ₁ i) (φ₂ j) * (G₁.vertexWeight i / α₁ (φ₁ i)) *
                   (G₂.vertexWeight j / α₂ (φ₂ j))) =
                if α₂ (φ₂ j) = 0 then 0
                else (g (φ₁ i) (φ₂ j) * (G₁.vertexWeight i / α₁ (φ₁ i))) *
                  (G₂.vertexWeight j / α₂ (φ₂ j)) := fun j ↦ by
              by_cases h2 : α₂ (φ₂ j) = 0 <;> simp [h1, h2]
            simp_rw [hcongr]
            rw [sum_fiberwise_split φ₂ G₂.vertexWeight
              (fun v ↦ g (φ₁ i) v * (G₁.vertexWeight i / α₁ (φ₁ i))) (fun v _ h0 ↦ by
                have hg0 : g (φ₁ i) v = 0 := le_antisymm
                  ((hg_le_α₂ (φ₁ i) (Finset.mem_image_of_mem φ₁ (Finset.mem_univ i)) v).trans_eq h0)
                  ENNReal.toReal_nonneg
                rw [hg0, zero_mul]),
              ← Finset.sum_mul, hg_row (φ₁ i), mul_div_cancel₀ _ h1]
        col_sum' := fun j ↦ by
          rw [← G₂.vertexWeight_apply j]
          by_cases h2 : α₂ (φ₂ j) = 0
          · rw [le_antisymm ((hw_le_α₂ j).trans_eq h2) (G₂.vertexWeight_nonneg j)]; simp [h2]
          · have hcongr : ∀ i : V₁,
                (if α₁ (φ₁ i) = 0 ∨ α₂ (φ₂ j) = 0 then 0
                 else g (φ₁ i) (φ₂ j) * (G₁.vertexWeight i / α₁ (φ₁ i)) *
                   (G₂.vertexWeight j / α₂ (φ₂ j))) =
                if α₁ (φ₁ i) = 0 then 0
                else (g (φ₁ i) (φ₂ j) * (G₂.vertexWeight j / α₂ (φ₂ j))) *
                  (G₁.vertexWeight i / α₁ (φ₁ i)) := fun i ↦ by
              by_cases h1 : α₁ (φ₁ i) = 0 <;> simp [h1, h2]; ring
            simp_rw [hcongr]
            rw [sum_fiberwise_split φ₁ G₁.vertexWeight
              (fun u ↦ g u (φ₂ j) * (G₂.vertexWeight j / α₂ (φ₂ j))) (fun u _ h0 ↦ by
                have hg0 : g u (φ₂ j) = 0 := le_antisymm
                  ((hg_le_α₁ u (φ₂ j) (Finset.mem_image_of_mem φ₂ (Finset.mem_univ j))).trans_eq h0)
                  ENNReal.toReal_nonneg
                rw [hg0, zero_mul]),
              ← Finset.sum_mul, hg_col (φ₂ j), mul_div_cancel₀ _ h2] }
    have hcost_eq : featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ π =
        ∑ u ∈ U₁, ∑ v ∈ U₂, dist u v ^ p * g u v := by
      rw [featureTransportCost_apply, ← Finset.sum_fiberwise_of_maps_to
        (fun i _ ↦ Finset.mem_image_of_mem φ₁ (Finset.mem_univ i))]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hswap : (∑ i ∈ Finset.univ with φ₁ i = u,
          ∑ j : V₂, dist (φ₁ i) (φ₂ j) ^ p * π i j) =
          ∑ j : V₂, ∑ i ∈ Finset.univ with φ₁ i = u, dist (φ₁ i) (φ₂ j) ^ p * π i j :=
        Finset.sum_comm
      rw [hswap, ← Finset.sum_fiberwise_of_maps_to
        (fun j _ ↦ Finset.mem_image_of_mem φ₂ (Finset.mem_univ j))]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      by_cases h1 : α₁ u = 0
      · rw [le_antisymm ((hg_le_α₁ u v hv).trans_eq h1) ENNReal.toReal_nonneg, mul_zero]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i hi ↦ ?_
        simp [π, (Finset.mem_filter.mp hi).2, h1]
      · by_cases h2 : α₂ v = 0
        · rw [le_antisymm ((hg_le_α₂ u hu v).trans_eq h2) ENNReal.toReal_nonneg, mul_zero]
          refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ ?_
          simp [π, (Finset.mem_filter.mp hj).2, h2]
        · have hterm : ∀ j ∈ Finset.univ.filter (fun j ↦ φ₂ j = v),
              ∀ i ∈ Finset.univ.filter (fun i ↦ φ₁ i = u),
                dist (φ₁ i) (φ₂ j) ^ p * π i j =
                  (dist u v ^ p * g u v / (α₁ u * α₂ v)) *
                    (G₁.vertexWeight i * G₂.vertexWeight j) := fun j hj i hi ↦ by
            have hφi : φ₁ i = u := (Finset.mem_filter.mp hi).2
            have hφj : φ₂ j = v := (Finset.mem_filter.mp hj).2
            have hnot : ¬ (α₁ u = 0 ∨ α₂ v = 0) := not_or.mpr ⟨h1, h2⟩
            simp only [π, hφi, hφj, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]; ring
          have hsum_ij :
              (∑ j ∈ Finset.univ with φ₂ j = v, ∑ i ∈ Finset.univ with φ₁ i = u,
                dist (φ₁ i) (φ₂ j) ^ p * π i j) =
              (dist u v ^ p * g u v / (α₁ u * α₂ v)) * (α₁ u * α₂ v) := by
            rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl (hterm j hj)]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
            rfl
          rw [hsum_ij, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]
    rw [TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_ne_zero_iff.2 hp)
      ENNReal.ofReal_ne_top hmeas.aemeasurable, ENNReal.toReal_ofReal hp.le, hint]
    have hpow_le :
        ENNReal.ofReal (vertexWassersteinDistPow (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ G₁ G₂) ≤
          ∑ u ∈ U₁, ∑ v ∈ U₂, edist u v ^ p * γ {(u, v)} := by
      calc ENNReal.ofReal (vertexWassersteinDistPow (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ G₁ G₂)
          ≤ ENNReal.ofReal (featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ π) :=
            ENNReal.ofReal_le_ofReal (vertexWassersteinDistPow_le _ φ₁ φ₂ π)
        _ = ENNReal.ofReal (∑ u ∈ U₁, ∑ v ∈ U₂, dist u v ^ p * g u v) := by rw [hcost_eq]
        _ = ∑ u ∈ U₁, ∑ v ∈ U₂, edist u v ^ p * γ {(u, v)} := by
            rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
              mul_nonneg (Real.rpow_nonneg dist_nonneg p) ENNReal.toReal_nonneg]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [ENNReal.ofReal_sum_of_nonneg fun v _ ↦
              mul_nonneg (Real.rpow_nonneg dist_nonneg p) ENNReal.toReal_nonneg]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg p),
              ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le, ← edist_dist,
              ENNReal.ofReal_toReal (hγ_ne_top u v)]
    have h0pow : 0 ≤ vertexWassersteinDistPow (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ G₁ G₂ :=
      vertexWassersteinDistPow_nonneg (φ₁ := φ₁) (φ₂ := φ₂)
        (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) G₁ G₂
    rw [vertexWassersteinDist_def, ← ENNReal.ofReal_rpow_of_nonneg h0pow (one_div_nonneg.mpr hp.le)]
    exact ENNReal.rpow_le_rpow hpow_le (one_div_nonneg.mpr hp.le)
  · rw [MeasureTheory.eLpNorm_of_not_aestronglyMeasurable hmeas]; exact le_top

/-- Bridge between `TauCeti.wassersteinEDist` on pushforward feature measures and
`vertexWassersteinDist` for $p > 0$. -/
theorem wassersteinEDist_featureMeasure_eq {Φ : Type*} [PseudoMetricSpace Φ]
    [MeasurableSpace Φ] [MeasurableSingletonClass Φ] {p : ℝ} (hp : 0 < p)
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) (G₁.featureMeasure φ₁) (G₂.featureMeasure φ₂) =
      ENNReal.ofReal (vertexWassersteinDist p φ₁ φ₂ G₁ G₂) := by
  refine le_antisymm ?_ (TauCeti.le_wassersteinEDist (le_eLpNorm_of_isCoupling φ₁ φ₂ hp))
  obtain ⟨π₀, hπ₀⟩ :=
    exists_min_featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ G₁ G₂
  have hpow_eq :
      vertexWassersteinDistPow (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ G₁ G₂ =
        featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ π₀ :=
    le_antisymm (vertexWassersteinDistPow_le _ φ₁ φ₂ π₀)
      (le_vertexWassersteinDistPow _ φ₁ φ₂ hπ₀)
  calc TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (G₁.featureMeasure φ₁) (G₂.featureMeasure φ₂)
      ≤ MeasureTheory.eLpNorm (fun z : Φ × Φ ↦ edist z.1 z.2) (ENNReal.ofReal p)
          (discreteFeatureCoupling π₀ φ₁ φ₂) :=
        TauCeti.wassersteinEDist_le (isCoupling_discreteFeatureCoupling π₀ φ₁ φ₂) _
    _ = ENNReal.ofReal (vertexWassersteinDist p φ₁ φ₂ G₁ G₂) := by
        rw [eLpNorm_discreteFeatureCoupling π₀ φ₁ φ₂ hp, vertexWassersteinDist_def, hpow_eq]

end VertexWasserstein

end WassersteinComparison

end Papers.arxiv_2608_11397
