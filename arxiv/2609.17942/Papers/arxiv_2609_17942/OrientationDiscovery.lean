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

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Probability.GraphicalModel.DSeparation
public import Papers.arxiv_2609_17942.OrientationIdentifiability

/-!
# Score-Based Orientation Discovery, Three-Node MECs, and Softplus Cutpoint Reparametrization

This module formalizes the score-based causal orientation discovery framework, orientation error
rate (normalized structural Hamming distance), three-node bipartite Markov equivalence class (MEC)
structures, softplus cutpoint reparametrization for unconstrained ordinal maximum likelihood, and
BIC orientation optimization / greedy single-arc reversal search (`alg:greedy_bic`) from
`arXiv:2609.17942v1` under standard Lean axioms:

1. **Bipartite skeleton mask, parameter counts, BIC score, and local reversal decomposition**:
   the bipartite adjacency mask `bipartiteMask`, per-node and total fitted parameter counts
   `nodeParamCount` and `totalParamCount`, single-arc reversal parameter invariance off the reversed
   endpoints `nodeParamCount_reverseArc_of_ne`, node-wise and total Bayesian Information Criterion
   scores `nodeBicScore` and `bicScore`, node-wise additive decomposability
   `bicScore_eq_sum_nodeBicScore`, and the two-endpoint score difference identity
   `bicScore_sub_of_eq_off_pair` underlying greedy single-arc reversal search.
2. **Orientation error rate (normalized structural Hamming distance $\rho$)**:
   `reversedEdgeCount` and `orientationErrorRate`, self-vanishing `reversedEdgeCount_self` and
   `orientationErrorRate_self` on oriented digraphs, symmetry `reversedEdgeCount_comm` and
   `orientationErrorRate_comm`, arc-count equality `arcCount_eq_of_isOrientationOf` across
   orientations of a common skeleton, bounds $0 \le \rho \le 1$ (`orientationErrorRate_nonneg`,
   `orientationErrorRate_le_one`), and exact faithfulness
   $\rho = 0 \leftrightarrow \mathcal{G}_{\mathrm{est}} = \mathcal{G}$ on non-empty skeletons
   (`orientationErrorRate_eq_zero_iff`).
3. **Three-node bipartite MEC structures ($\mathcal{G}_1$ chain, $\mathcal{G}_2$ inverse fork,
   $\mathcal{G}_3$ fork)**:
   the 3-node path skeleton `pathThreeSkeleton` on `Fin 3` and its four acyclic orientations
   `chainDAGFin3` ($0 \to 1 \to 2$), `invForkDAGFin3` ($0 \to 1 \leftarrow 2$), `forkDAGFin3`
   ($0 \leftarrow 1 \to 2$), and `revChainDAGFin3` ($0 \leftarrow 1 \leftarrow 2$); proofs of
   orientation and acyclicity for all four; equality of moral graphs
   `moralGraph_chainDAGFin3_eq_moralGraph_forkDAGFin3` (confirming that the chain $\mathcal{G}_1$
   and fork $\mathcal{G}_3$ have no immoralities and belong to the same Markov equivalence class)
   versus the immorality `isImmorality_invForkDAGFin3` of the inverse fork $\mathcal{G}_2$; strict
   positivity of the within-MEC orientation error rate
   `orientationErrorRate_forkDAGFin3_chainDAGFin3` ($\rho(\mathcal{G}_3, \mathcal{G}_1) = 1/2$); and
   the parameter-count asymmetry `totalParamCount_forkDAGFin3` ($2s + 1$ for the fork versus $2s$
   for the chain, inverse fork, and reverse chain).
4. **Softplus cutpoint reparametrization**:
   the canonical `Real.softplus` increment (`PaperLib.Analysis.Matrix.DissipativeExponential`),
   recursive cutpoint map `softplusCutpoints`, universal strict ordering
   `isOrderedCutpoints_softplusCutpoints`, and exact bijective recovery
   `exists_softplusCutpoints_eq_of_isOrderedCutpoints` via `invSoftplusCutpoints`.
5. **Global BIC optimization and Algorithm 1 (`alg:greedy_bic`)**:
   node-local conditional MLE predicate `IsNodeLocalLogLik` and two-endpoint reversal BIC delta
   `bicScore_reverseArc_sub`, finiteness and nonemptiness of `acyclicOrientations G` guaranteeing a
   global minimizer `exists_isMinOn_acyclicOrientations`, candidate reversal neighborhood
   `acyclicReversalNeighbors`, exact argmin reversal step `greedyReversalStep`, and terminating
   greedy search `greedyBicSearch` reaching a local optimum `IsGreedyLocalOpt` with non-increasing
   score.

## Main declarations

- `Papers.arxiv_2609_17942.bipartiteMask`, `Papers.arxiv_2609_17942.bipartiteMask_eq_zero_iff`,
  `Papers.arxiv_2609_17942.bipartiteMask_eq_one_iff`,
  `Papers.arxiv_2609_17942.nodeParamCount`, `Papers.arxiv_2609_17942.totalParamCount`,
  `Papers.arxiv_2609_17942.nodeBicScore`, `Papers.arxiv_2609_17942.bicScore`,
  `Papers.arxiv_2609_17942.bicScore_eq_sum_nodeBicScore`,
  `Papers.arxiv_2609_17942.bicScore_sub_of_eq_off_pair`
- `Papers.arxiv_2609_17942.reversedEdgeCount`,
  `Papers.arxiv_2609_17942.orientationErrorRate`,
  `Papers.arxiv_2609_17942.reversedEdgeCount_self`,
  `Papers.arxiv_2609_17942.orientationErrorRate_self`,
  `Papers.arxiv_2609_17942.reversedEdgeCount_comm`,
  `Papers.arxiv_2609_17942.orientationErrorRate_nonneg`,
  `Papers.arxiv_2609_17942.orientationErrorRate_le_one`,
  `Papers.arxiv_2609_17942.orientationErrorRate_eq_zero_iff`
- `Papers.arxiv_2609_17942.pathThreeSkeleton`, `Papers.arxiv_2609_17942.chainDAGFin3`,
  `Papers.arxiv_2609_17942.invForkDAGFin3`, `Papers.arxiv_2609_17942.forkDAGFin3`,
  `Papers.arxiv_2609_17942.revChainDAGFin3`,
  `Papers.arxiv_2609_17942.moralGraph_chainDAGFin3_eq_moralGraph_forkDAGFin3`,
  `Papers.arxiv_2609_17942.isImmorality_invForkDAGFin3`,
  `Papers.arxiv_2609_17942.orientationErrorRate_forkDAGFin3_chainDAGFin3`,
  `Papers.arxiv_2609_17942.totalParamCount_chainDAGFin3`,
  `Papers.arxiv_2609_17942.totalParamCount_invForkDAGFin3`,
  `Papers.arxiv_2609_17942.totalParamCount_revChainDAGFin3`,
  `Papers.arxiv_2609_17942.totalParamCount_forkDAGFin3`
- `Papers.arxiv_2609_17942.softplusCutpoints`,
  `Papers.arxiv_2609_17942.isOrderedCutpoints_softplusCutpoints`,
  `Papers.arxiv_2609_17942.invSoftplusCutpoints`,
  `Papers.arxiv_2609_17942.exists_softplusCutpoints_eq_of_isOrderedCutpoints`
- `Papers.arxiv_2609_17942.IsNodeLocalLogLik`,
  `Papers.arxiv_2609_17942.bicScore_reverseArc_sub`,
  `Papers.arxiv_2609_17942.exists_isMinOn_acyclicOrientations`,
  `Papers.arxiv_2609_17942.acyclicReversalNeighbors`,
  `Papers.arxiv_2609_17942.IsGreedyLocalOpt`,
  `Papers.arxiv_2609_17942.greedyReversalStep`,
  `Papers.arxiv_2609_17942.greedyBicSearch`,
  `Papers.arxiv_2609_17942.greedyBicSearch_mem_acyclicOrientations`,
  `Papers.arxiv_2609_17942.score_greedyBicSearch_le`,
  `Papers.arxiv_2609_17942.isGreedyLocalOpt_greedyBicSearch`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 4 and Appendix B (`\label{app:alg}`, Algorithm 1 `\label{alg:greedy_bic}`, lines
    1685–1748):
    `bipartiteMask`, `bipartiteMask_eq_zero_iff`, `bipartiteMask_eq_one_iff`, `nodeParamCount`,
    `totalParamCount`, `nodeParamCount_reverseArc_of_ne`, `nodeBicScore`, `bicScore`,
    `bicScore_eq_sum_nodeBicScore`, `bicScore_sub_of_eq_off_pair`, `IsNodeLocalLogLik`,
    `bicScore_reverseArc_sub`, `exists_isMinOn_acyclicOrientations`, `acyclicReversalNeighbors`,
    `IsGreedyLocalOpt`, `greedyReversalStep`, `greedyBicSearch`.
  - Section 4:
    `reversedEdgeCount`, `orientationErrorRate`, `reversedEdgeCount_self`,
    `orientationErrorRate_self`, `reversedEdgeCount_comm`, `arcCount_eq_of_isOrientationOf`,
    `orientationErrorRate_nonneg`, `orientationErrorRate_le_one`,
    `orientationErrorRate_eq_zero_iff`.
  - Section 4 (`\label{sec:three_node}`, Figure 2 `\label{fig:three_node_nshd}`, lines 812–830) and
    Appendix E.2:
    `pathThreeSkeleton`, `chainDAGFin3`, `invForkDAGFin3`, `forkDAGFin3`, `revChainDAGFin3`,
    `moralGraph_chainDAGFin3_eq_moralGraph_forkDAGFin3`, `isImmorality_invForkDAGFin3`,
    `orientationErrorRate_forkDAGFin3_chainDAGFin3`,
    `orientationErrorRate_revChainDAGFin3_chainDAGFin3`, `totalParamCount_chainDAGFin3`,
    `totalParamCount_invForkDAGFin3`, `totalParamCount_revChainDAGFin3`,
    `totalParamCount_forkDAGFin3`.
  - Appendix C.2:
    `softplusCutpoints`, `isOrderedCutpoints_softplusCutpoints`,
    `invSoftplusCutpoints`, `exists_softplusCutpoints_eq_of_isOrderedCutpoints`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2609_17942

/-! ### 1. Bipartite Skeleton Mask, Parameter Count, BIC Score, and Reversal Decomposition -/

section BipartiteMaskAndBIC
variable {V : Type*}

/-- Bipartite adjacency mask $[\mathbf{M}]_{i, j} \in \{0, 1\}$ permitting edges only between nodes
of unlike type (one ordinal and one exponential-family): returns `0` if `isOrd i == isOrd j` and
`1` otherwise. -/
def bipartiteMask (isOrd : V → Bool) (i j : V) : ℕ :=
  if isOrd i == isOrd j then 0 else 1

/-- Definitional unfolding of `bipartiteMask`. -/
lemma bipartiteMask_def (isOrd : V → Bool) (i j : V) :
    bipartiteMask isOrd i j = if isOrd i == isOrd j then 0 else 1 := rfl

/-- The bipartite mask `bipartiteMask isOrd i j` vanishes if and only if nodes `i` and `j` share
the same node type (`isOrd i = isOrd j`). -/
@[simp, grind =] theorem bipartiteMask_eq_zero_iff {isOrd : V → Bool} {i j : V} :
    bipartiteMask isOrd i j = 0 ↔ isOrd i = isOrd j := by
  rw [bipartiteMask_def]
  split_ifs with h
  · exact ⟨fun _ ↦ beq_iff_eq.mp h, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun heq ↦ (h (beq_iff_eq.mpr heq)).elim⟩

/-- The bipartite mask `bipartiteMask isOrd i j` equals `1` if and only if nodes `i` and `j` have
unlike node types (`isOrd i ≠ isOrd j`). -/
@[simp, grind =] theorem bipartiteMask_eq_one_iff {isOrd : V → Bool} {i j : V} :
    bipartiteMask isOrd i j = 1 ↔ isOrd i ≠ isOrd j := by
  rw [bipartiteMask_def]
  split_ifs with h
  · exact ⟨False.elim, fun hne ↦ (hne (beq_iff_eq.mp h)).elim⟩
  · exact ⟨fun _ ↦ beq_eq_false_iff_ne.mp (Bool.eq_false_of_ne_true h), fun _ ↦ rfl⟩

/-- Every diagonal entry of `bipartiteMask` vanishes. -/
@[simp] theorem bipartiteMask_self (isOrd : V → Bool) (i : V) :
    bipartiteMask isOrd i i = 0 :=
  bipartiteMask_eq_zero_iff.mpr rfl

/-- The bipartite adjacency mask is symmetric in its two node arguments. -/
theorem bipartiteMask_comm (isOrd : V → Bool) (i j : V) :
    bipartiteMask isOrd i j = bipartiteMask isOrd j i := by
  rw [bipartiteMask_def, bipartiteMask_def, Bool.beq_comm]

/-- Number of fitted conditional parameters $k_i$ at node `i` under candidate digraph `D`:
$|\mathcal{P}_D(i)| + s_i - 1$ when `i` is an ordinal node with $s_i = \mathrm{numCat}(i)$
categories, and $\max(|\mathcal{P}_D(i)|, 1)$ when `i` is an exponential-family node (counting
$1$ free natural parameter for a root exponential-family node). -/
noncomputable def nodeParamCount [Fintype V] (isOrd : V → Bool) (numCat : V → ℕ)
    (D : Digraph V) (i : V) : ℕ :=
  if isOrd i then D.inDegree i + numCat i - 1 else max (D.inDegree i) 1

/-- Definitional unfolding of `nodeParamCount`. -/
lemma nodeParamCount_def [Fintype V] (isOrd : V → Bool) (numCat : V → ℕ)
    (D : Digraph V) (i : V) :
    nodeParamCount isOrd numCat D i =
      if isOrd i then D.inDegree i + numCat i - 1 else max (D.inDegree i) 1 := rfl

/-- At an ordinal node (`isOrd i = true`), `nodeParamCount` equals `D.inDegree i + numCat i - 1`. -/
@[simp] theorem nodeParamCount_of_isOrd [Fintype V] {isOrd : V → Bool} (numCat : V → ℕ)
    (D : Digraph V) {i : V} (hi : isOrd i = true) :
    nodeParamCount isOrd numCat D i = D.inDegree i + numCat i - 1 := by
  simp [nodeParamCount_def, hi]

/-- At an exponential-family node (`isOrd i = false`), `nodeParamCount` equals
`max (D.inDegree i) 1`. -/
@[simp] theorem nodeParamCount_of_not_isOrd [Fintype V] {isOrd : V → Bool} (numCat : V → ℕ)
    (D : Digraph V) {i : V} (hi : isOrd i = false) :
    nodeParamCount isOrd numCat D i = max (D.inDegree i) 1 := by
  simp [nodeParamCount_def, hi]

/-- Reversing the single vertex pair `{u, v}` in `D` leaves the parameter count `nodeParamCount` of
every node `i` outside `{u, v}` unchanged. -/
theorem nodeParamCount_reverseArc_of_ne [Fintype V] (isOrd : V → Bool) (numCat : V → ℕ)
    (D : Digraph V) {u v i : V} (hiu : i ≠ u) (hiv : i ≠ v) :
    nodeParamCount isOrd numCat (D.reverseArc u v) i = nodeParamCount isOrd numCat D i := by
  rw [nodeParamCount_def, nodeParamCount_def, Digraph.inDegree_reverseArc_of_ne hiu hiv]

/-- Total number of fitted conditional parameters $\sum_{i \in \mathcal{V}} k_i$ of a candidate
digraph `D`. -/
noncomputable def totalParamCount [Fintype V] (isOrd : V → Bool) (numCat : V → ℕ)
    (D : Digraph V) : ℕ :=
  ∑ i : V, nodeParamCount isOrd numCat D i

/-- Definitional unfolding of `totalParamCount`. -/
lemma totalParamCount_def [Fintype V] (isOrd : V → Bool) (numCat : V → ℕ)
    (D : Digraph V) :
    totalParamCount isOrd numCat D = ∑ i : V, nodeParamCount isOrd numCat D i := rfl

/-- Node-wise Bayesian Information Criterion (BIC) contribution
$-\sum_{j = 1}^{n} \ln p(X_{j, i} \mid X_{j, \mathcal{P}(i)}) + \frac{\log n}{2} k_i$ at node `i`
for sample size `n`, per-sample node log-likelihoods `logLik`, and node parameter counts `k`. -/
noncomputable def nodeBicScore (n : ℕ) (logLik : Fin n → V → ℝ) (k : V → ℕ) (i : V) : ℝ :=
  -(∑ j : Fin n, logLik j i) + (Real.log (n : ℝ) / 2) * (k i : ℝ)

/-- Definitional unfolding of `nodeBicScore`. -/
lemma nodeBicScore_def (n : ℕ) (logLik : Fin n → V → ℝ) (k : V → ℕ) (i : V) :
    nodeBicScore n logLik k i =
      -(∑ j : Fin n, logLik j i) + (Real.log (n : ℝ) / 2) * (k i : ℝ) := rfl

/-- Evaluation of `nodeBicScore`. -/
@[simp, grind =] theorem nodeBicScore_apply (n : ℕ) (logLik : Fin n → V → ℝ) (k : V → ℕ)
    (i : V) :
    nodeBicScore n logLik k i =
      -(∑ j : Fin n, logLik j i) + (Real.log (n : ℝ) / 2) * (k i : ℝ) := rfl

/-- Total Bayesian Information Criterion (BIC) score
$\mathrm{BIC}(\mathcal{G}_{\mathrm{est}}; \mathbf{X}) = -\sum_{j = 1}^{n} \sum_{i \in \mathcal{V}}
\ln p(X_{j, i} \mid X_{j, \mathcal{P}(i)}) + \frac{\log n}{2} \sum_{i \in \mathcal{V}} k_i$. -/
noncomputable def bicScore [Fintype V] (n : ℕ) (logLik : Fin n → V → ℝ) (k : V → ℕ) : ℝ :=
  -(∑ j : Fin n, ∑ i : V, logLik j i) + (Real.log (n : ℝ) / 2) * (∑ i : V, (k i : ℝ))

/-- Definitional unfolding of `bicScore`. -/
lemma bicScore_def [Fintype V] (n : ℕ) (logLik : Fin n → V → ℝ) (k : V → ℕ) :
    bicScore n logLik k =
      -(∑ j : Fin n, ∑ i : V, logLik j i) + (Real.log (n : ℝ) / 2) * (∑ i : V, (k i : ℝ)) := rfl

/-- Additive decomposability of the total BIC score over nodes:
$\mathrm{BIC}(\mathcal{G}_{\mathrm{est}}; \mathbf{X}) = \sum_{i \in \mathcal{V}}
\mathrm{nodeBicScore}(n, \mathrm{logLik}, k, i)$. -/
theorem bicScore_eq_sum_nodeBicScore [Fintype V] (n : ℕ) (logLik : Fin n → V → ℝ)
    (k : V → ℕ) :
    bicScore n logLik k = ∑ i : V, nodeBicScore n logLik k i := by
  rw [bicScore_def, Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rfl

/-- Local score difference decomposition for greedy single-arc reversal search: if two candidate
orientations agree on all nodes outside the reversed edge endpoints $\{u, v\}$ ($u \ne v$) in both
their fitted per-sample conditional log-likelihoods and parameter counts, then their total BIC score
difference reduces to the sum of the node-wise BIC score differences at `u` and `v` alone. -/
theorem bicScore_sub_of_eq_off_pair [Fintype V] (n : ℕ) (logLik' logLik : Fin n → V → ℝ)
    (k' k : V → ℕ) {u v : V} (huv : u ≠ v)
    (hlog : ∀ i : V, i ∉ ({u, v} : Set V) → ∀ j : Fin n, logLik' j i = logLik j i)
    (hk : ∀ i : V, i ∉ ({u, v} : Set V) → k' i = k i) :
    bicScore n logLik' k' - bicScore n logLik k =
      (nodeBicScore n logLik' k' u + nodeBicScore n logLik' k' v) -
        (nodeBicScore n logLik k u + nodeBicScore n logLik k v) := by
  classical
  rw [bicScore_eq_sum_nodeBicScore, bicScore_eq_sum_nodeBicScore, ← Finset.sum_sub_distrib]
  have hsub : ∑ i : V, (nodeBicScore n logLik' k' i - nodeBicScore n logLik k i) =
      ∑ i ∈ ({u, v} : Finset V), (nodeBicScore n logLik' k' i - nodeBicScore n logLik k i) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hi' : i ∉ ({u, v} : Set V) := by simpa using hi
    have hsum_eq : ∑ j : Fin n, logLik' j i = ∑ j : Fin n, logLik j i :=
      Finset.sum_congr rfl fun j _ ↦ hlog i hi' j
    rw [nodeBicScore_def, nodeBicScore_def, hsum_eq, hk i hi', sub_self]
  rw [hsub, Finset.sum_pair huv]
  ring

end BipartiteMaskAndBIC

/-! ### 2. Orientation Error Rate (Normalized Structural Hamming Distance $\rho$) -/

section OrientationErrorRate
variable {V : Type*}

/-- Number of edges oriented oppositely by an estimated digraph `D_est` and a ground-truth digraph
`D_true`: counts ordered pairs `(u, v)` such that `D_est.Adj u v` and `D_true.Adj v u`. -/
def reversedEdgeCount (D_est D_true : Digraph V) [Fintype V]
    [DecidableRel D_est.Adj] [DecidableRel D_true.Adj] : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun e ↦ D_est.Adj e.1 e.2 ∧ D_true.Adj e.2 e.1)).card

/-- Definitional unfolding of `reversedEdgeCount`. -/
lemma reversedEdgeCount_def (D_est D_true : Digraph V) [Fintype V]
    [DecidableRel D_est.Adj] [DecidableRel D_true.Adj] :
    reversedEdgeCount D_est D_true =
      ((Finset.univ : Finset (V × V)).filter
        (fun e ↦ D_est.Adj e.1 e.2 ∧ D_true.Adj e.2 e.1)).card := rfl

/-- Orientation error rate (normalized structural Hamming distance)
$\rho(\mathcal{G}_{\mathrm{est}}, \mathcal{G}) = \mathrm{reversedEdgeCount}(D_{\mathrm{est}},
D_{\mathrm{true}}) / |E(D_{\mathrm{true}})|$. -/
noncomputable def orientationErrorRate (D_est D_true : Digraph V) [Fintype V]
    [DecidableRel D_est.Adj] [DecidableRel D_true.Adj] : ℝ :=
  (reversedEdgeCount D_est D_true : ℝ) / (D_true.arcCount : ℝ)

/-- Definitional unfolding of `orientationErrorRate`. -/
lemma orientationErrorRate_def (D_est D_true : Digraph V) [Fintype V]
    [DecidableRel D_est.Adj] [DecidableRel D_true.Adj] :
    orientationErrorRate D_est D_true =
      (reversedEdgeCount D_est D_true : ℝ) / (D_true.arcCount : ℝ) := rfl

/-- On any oriented (asymmetric) digraph `D`, `reversedEdgeCount D D = 0`. -/
@[simp] theorem reversedEdgeCount_self {D : Digraph V} [Fintype V] [DecidableRel D.Adj]
    (hD : D.IsOriented) :
    reversedEdgeCount D D = 0 := by
  rw [reversedEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨u, v⟩ _ ⟨huv, hvu⟩
  exact hD.not_adj_symm huv hvu

/-- On any oriented (asymmetric) digraph `D`, the self-comparison orientation error rate vanishes:
`orientationErrorRate D D = 0`. -/
@[simp] theorem orientationErrorRate_self {D : Digraph V} [Fintype V] [DecidableRel D.Adj]
    (hD : D.IsOriented) :
    orientationErrorRate D D = 0 := by
  rw [orientationErrorRate_def, reversedEdgeCount_self hD, Nat.cast_zero, zero_div]

/-- Symmetry of `reversedEdgeCount` in its two digraph arguments. -/
theorem reversedEdgeCount_comm (D_est D_true : Digraph V) [Fintype V]
    [DecidableRel D_est.Adj] [DecidableRel D_true.Adj] :
    reversedEdgeCount D_est D_true = reversedEdgeCount D_true D_est := by
  rw [reversedEdgeCount_def, reversedEdgeCount_def]
  refine Finset.card_bij (fun e _ ↦ e.swap)
    (fun e he ↦ by
      rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun e he ↦ ⟨e.swap, by
      rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩, Prod.swap_swap e⟩)

/-- The number of reversed edges between `D_est` and `D_true` never exceeds `D_true.arcCount`. -/
theorem reversedEdgeCount_le_arcCount (D_est D_true : Digraph V) [Fintype V]
    [DecidableRel D_est.Adj] [DecidableRel D_true.Adj] :
    reversedEdgeCount D_est D_true ≤ D_true.arcCount := by
  rw [reversedEdgeCount_comm, reversedEdgeCount_def, Digraph.arcCount_eq_card_filter]
  exact Finset.card_le_card fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩

/-- Any two orientations `D_est` and `D_true` of the same simple graph `G` have equal arc counts. -/
theorem arcCount_eq_of_isOrientationOf [Fintype V] {G : SimpleGraph V}
    {D_est D_true : Digraph V} (h_est : D_est.IsOrientationOf G)
    (h_true : D_true.IsOrientationOf G) :
    D_est.arcCount = D_true.arcCount := by
  classical
  rw [h_est.arcCount_eq_card_edgeFinset, h_true.arcCount_eq_card_edgeFinset]

/-- Symmetry of `orientationErrorRate` across any two orientations of the same simple graph `G`. -/
theorem orientationErrorRate_comm [Fintype V] {G : SimpleGraph V}
    {D_est D_true : Digraph V} [DecidableRel D_est.Adj] [DecidableRel D_true.Adj]
    (h_est : D_est.IsOrientationOf G) (h_true : D_true.IsOrientationOf G) :
    orientationErrorRate D_est D_true = orientationErrorRate D_true D_est := by
  rw [orientationErrorRate_def, orientationErrorRate_def, reversedEdgeCount_comm,
    arcCount_eq_of_isOrientationOf h_est h_true]

/-- Non-negativity of the orientation error rate: $0 \le \rho(D_{\mathrm{est}}, D_{\mathrm{true}})$.
-/
theorem orientationErrorRate_nonneg (D_est D_true : Digraph V) [Fintype V]
    [DecidableRel D_est.Adj] [DecidableRel D_true.Adj] :
    0 ≤ orientationErrorRate D_est D_true := by
  rw [orientationErrorRate_def]
  positivity

/-- Upper bound $\rho(D_{\mathrm{est}}, D_{\mathrm{true}}) \le 1$ on the orientation error rate. -/
theorem orientationErrorRate_le_one (D_est D_true : Digraph V) [Fintype V]
    [DecidableRel D_est.Adj] [DecidableRel D_true.Adj] :
    orientationErrorRate D_est D_true ≤ 1 := by
  rw [orientationErrorRate_def]
  rcases eq_or_lt_of_le (Nat.zero_le D_true.arcCount) with hzero | hpos
  · rw [← hzero, Nat.cast_zero, div_zero]
    exact zero_le_one
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (reversedEdgeCount_le_arcCount D_est D_true)

/-- For two orientations `D_est` and `D_true` of the same simple graph `G`,
`reversedEdgeCount D_est D_true = 0` if and only if `D_est = D_true`. -/
theorem reversedEdgeCount_eq_zero_iff [Fintype V] {G : SimpleGraph V}
    {D_est D_true : Digraph V} [DecidableRel D_est.Adj] [DecidableRel D_true.Adj]
    (h_est : D_est.IsOrientationOf G) (h_true : D_true.IsOrientationOf G) :
    reversedEdgeCount D_est D_true = 0 ↔ D_est = D_true := by
  constructor
  · intro hzero
    rw [reversedEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    ext u v
    have hnot : ∀ a b : V, ¬ (D_est.Adj a b ∧ D_true.Adj b a) :=
      fun a b ↦ hzero (Finset.mem_univ (a, b))
    constructor
    · intro huv
      rcases h_true.adj_or_adj_of_adj (h_est.adj_of_adj huv) with htu | htv
      · exact htu
      · exact (hnot u v ⟨huv, htv⟩).elim
    · intro huv
      rcases h_est.adj_or_adj_of_adj (h_true.adj_of_adj huv) with heu | hev
      · exact heu
      · exact (hnot v u ⟨hev, huv⟩).elim
  · intro heq
    rw [reversedEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ _ ⟨huv, hvu⟩
    rw [heq] at huv
    exact h_true.isOriented.not_adj_symm huv hvu

/-- For two orientations `D_est` and `D_true` of a common simple graph `G` with at least one edge
(`0 < D_true.arcCount`), the orientation error rate vanishes if and only if `D_est = D_true`. -/
theorem orientationErrorRate_eq_zero_iff [Fintype V] {G : SimpleGraph V}
    {D_est D_true : Digraph V} [DecidableRel D_est.Adj] [DecidableRel D_true.Adj]
    (h_est : D_est.IsOrientationOf G) (h_true : D_true.IsOrientationOf G)
    (hpos : 0 < D_true.arcCount) :
    orientationErrorRate D_est D_true = 0 ↔ D_est = D_true := by
  rw [orientationErrorRate_def, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr hpos.ne'), Nat.cast_eq_zero]
  exact reversedEdgeCount_eq_zero_iff h_est h_true

end OrientationErrorRate

/-! ### 3. Three-Node Bipartite MEC Structures $\mathcal{G}_1$, $\mathcal{G}_2$, $\mathcal{G}_3$ -/

section ThreeNodeBipartiteMEC

/-- The three-node path skeleton $0 - 1 - 2$ on `Fin 3`, with edges $\{0, 1\}$ and $\{1, 2\}$
joining the outer ordinal nodes $0, 2$ to the central exponential-family node $1$. -/
def pathThreeSkeleton : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun v h ↦ by revert v h; decide⟩

/-- Decidability of adjacency in `pathThreeSkeleton`. -/
instance instDecidableRelPathThreeSkeletonAdj : DecidableRel pathThreeSkeleton.Adj :=
  fun u v ↦ by
    change Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
    infer_instance

/-- The three-node chain DAG $\mathcal{G}_1 : 0 \to 1 \to 2$ on `Fin 3`. -/
def chainDAGFin3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Decidability of adjacency in `chainDAGFin3`. -/
instance instDecidableRelChainDAGFin3Adj : DecidableRel chainDAGFin3.Adj :=
  fun u v ↦ by
    change Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
    infer_instance

/-- The three-node inverse-fork (collider / v-structure) DAG
$\mathcal{G}_2 : 0 \to 1 \leftarrow 2$ on `Fin 3`. -/
def invForkDAGFin3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)

/-- Decidability of adjacency in `invForkDAGFin3`. -/
instance instDecidableRelInvForkDAGFin3Adj : DecidableRel invForkDAGFin3.Adj :=
  fun u v ↦ by
    change Decidable ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1))
    infer_instance

/-- The three-node fork DAG $\mathcal{G}_3 : 0 \leftarrow 1 \to 2$ on `Fin 3`. -/
def forkDAGFin3 : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)

/-- Decidability of adjacency in `forkDAGFin3`. -/
instance instDecidableRelForkDAGFin3Adj : DecidableRel forkDAGFin3.Adj :=
  fun u v ↦ by
    change Decidable ((u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2))
    infer_instance

/-- The three-node reverse-chain DAG $0 \leftarrow 1 \leftarrow 2$ on `Fin 3`. -/
def revChainDAGFin3 : Digraph (Fin 3) where
  Adj u v := (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

/-- Decidability of adjacency in `revChainDAGFin3`. -/
instance instDecidableRelRevChainDAGFin3Adj : DecidableRel revChainDAGFin3.Adj :=
  fun u v ↦ by
    change Decidable ((u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
    infer_instance

private instance instDecidableIsImmorality {V : Type*} [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (u w v : V) : Decidable (D.IsImmorality u w v) := by
  change Decidable (u ≠ v ∧ D.Adj u w ∧ D.Adj v w ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u)
  infer_instance

/-- `chainDAGFin3` is an orientation of `pathThreeSkeleton`. -/
theorem isOrientationOf_chainDAGFin3 : chainDAGFin3.IsOrientationOf pathThreeSkeleton := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨by decide, ?_⟩
  ext u v
  change (u ≠ v ∧ (chainDAGFin3.Adj u v ∨ chainDAGFin3.Adj v u)) ↔ pathThreeSkeleton.Adj u v
  revert u v; decide

/-- `invForkDAGFin3` is an orientation of `pathThreeSkeleton`. -/
theorem isOrientationOf_invForkDAGFin3 : invForkDAGFin3.IsOrientationOf pathThreeSkeleton := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨by decide, ?_⟩
  ext u v
  change (u ≠ v ∧ (invForkDAGFin3.Adj u v ∨ invForkDAGFin3.Adj v u)) ↔ pathThreeSkeleton.Adj u v
  revert u v; decide

/-- `forkDAGFin3` is an orientation of `pathThreeSkeleton`. -/
theorem isOrientationOf_forkDAGFin3 : forkDAGFin3.IsOrientationOf pathThreeSkeleton := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨by decide, ?_⟩
  ext u v
  change (u ≠ v ∧ (forkDAGFin3.Adj u v ∨ forkDAGFin3.Adj v u)) ↔ pathThreeSkeleton.Adj u v
  revert u v; decide

/-- `revChainDAGFin3` is an orientation of `pathThreeSkeleton`. -/
theorem isOrientationOf_revChainDAGFin3 : revChainDAGFin3.IsOrientationOf pathThreeSkeleton := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨by decide, ?_⟩
  ext u v
  change (u ≠ v ∧ (revChainDAGFin3.Adj u v ∨ revChainDAGFin3.Adj v u)) ↔ pathThreeSkeleton.Adj u v
  revert u v; decide

/-- The chain digraph $\mathcal{G}_1$ (`chainDAGFin3`) is acyclic. -/
theorem isAcyclic_chainDAGFin3 : chainDAGFin3.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 3), by decide⟩

/-- The inverse-fork digraph $\mathcal{G}_2$ (`invForkDAGFin3`) is acyclic. -/
theorem isAcyclic_invForkDAGFin3 : invForkDAGFin3.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.swap (1 : Fin 3) 2, by decide⟩

/-- The fork digraph $\mathcal{G}_3$ (`forkDAGFin3`) is acyclic. -/
theorem isAcyclic_forkDAGFin3 : forkDAGFin3.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.swap (0 : Fin 3) 1, by decide⟩

/-- The reverse-chain digraph (`revChainDAGFin3`) is acyclic. -/
theorem isAcyclic_revChainDAGFin3 : revChainDAGFin3.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.swap (0 : Fin 3) 2, by decide⟩

/-- The chain DAG $\mathcal{G}_1$ (`chainDAGFin3`) has no immoralities (v-structures). -/
theorem not_exists_isImmorality_chainDAGFin3 :
    ¬ ∃ u w v : Fin 3, chainDAGFin3.IsImmorality u w v := by
  decide

/-- The fork DAG $\mathcal{G}_3$ (`forkDAGFin3`) has no immoralities (v-structures). -/
theorem not_exists_isImmorality_forkDAGFin3 :
    ¬ ∃ u w v : Fin 3, forkDAGFin3.IsImmorality u w v := by
  decide

/-- The reverse-chain DAG (`revChainDAGFin3`) has no immoralities (v-structures). -/
theorem not_exists_isImmorality_revChainDAGFin3 :
    ¬ ∃ u w v : Fin 3, revChainDAGFin3.IsImmorality u w v := by
  decide

/-- The moral graph of the chain DAG $\mathcal{G}_1$ equals `pathThreeSkeleton`. -/
theorem moralGraph_chainDAGFin3 : chainDAGFin3.moralGraph = pathThreeSkeleton :=
  (chainDAGFin3.moralGraph_eq_toSimpleGraphInclusive_iff.mpr
    not_exists_isImmorality_chainDAGFin3).trans
    isOrientationOf_chainDAGFin3.toSimpleGraphInclusive_eq

/-- The moral graph of the fork DAG $\mathcal{G}_3$ equals `pathThreeSkeleton`. -/
theorem moralGraph_forkDAGFin3 : forkDAGFin3.moralGraph = pathThreeSkeleton :=
  (forkDAGFin3.moralGraph_eq_toSimpleGraphInclusive_iff.mpr
    not_exists_isImmorality_forkDAGFin3).trans
    isOrientationOf_forkDAGFin3.toSimpleGraphInclusive_eq

/-- The chain $\mathcal{G}_1$ (`chainDAGFin3`) and fork $\mathcal{G}_3$ (`forkDAGFin3`) share the
exact same moral graph (`pathThreeSkeleton`), as neither has a v-structure. -/
theorem moralGraph_chainDAGFin3_eq_moralGraph_forkDAGFin3 :
    chainDAGFin3.moralGraph = forkDAGFin3.moralGraph :=
  moralGraph_chainDAGFin3.trans moralGraph_forkDAGFin3.symm

/-- The inverse-fork DAG $\mathcal{G}_2$ (`invForkDAGFin3`) has an immorality (v-structure)
$0 \to 1 \leftarrow 2$ at the central node $1$. -/
theorem isImmorality_invForkDAGFin3 : invForkDAGFin3.IsImmorality 0 1 2 := by
  decide

/-- Because of the immorality at node $1$, the moral graph of $\mathcal{G}_2$ (`invForkDAGFin3`)
differs from `pathThreeSkeleton` (and from the moral graph of $\mathcal{G}_1$ and $\mathcal{G}_3$).
-/
theorem moralGraph_invForkDAGFin3_ne_pathThreeSkeleton :
    invForkDAGFin3.moralGraph ≠ pathThreeSkeleton := by
  intro heq
  rw [← isOrientationOf_invForkDAGFin3.toSimpleGraphInclusive_eq,
    Digraph.moralGraph_eq_toSimpleGraphInclusive_iff] at heq
  exact heq ⟨0, 1, 2, isImmorality_invForkDAGFin3⟩

/-- `chainDAGFin3` has `2` directed arcs. -/
@[simp] theorem arcCount_chainDAGFin3 : chainDAGFin3.arcCount = 2 := by
  rw [Digraph.arcCount_eq_card_filter]
  decide

/-- The fork $\mathcal{G}_3$ reverses exactly `1` of the `2` arcs of the chain $\mathcal{G}_1$. -/
@[simp] theorem reversedEdgeCount_forkDAGFin3_chainDAGFin3 :
    reversedEdgeCount forkDAGFin3 chainDAGFin3 = 1 := by
  decide

/-- The reverse chain reverses both (`2`) of the arcs of the chain $\mathcal{G}_1$. -/
@[simp] theorem reversedEdgeCount_revChainDAGFin3_chainDAGFin3 :
    reversedEdgeCount revChainDAGFin3 chainDAGFin3 = 2 := by
  decide

/-- Although the fork $\mathcal{G}_3$ and chain $\mathcal{G}_1$ lie in the same Markov equivalence
class, the orientation error rate between them is strictly positive:
$\rho(\mathcal{G}_3, \mathcal{G}_1) = 1 / 2$. -/
theorem orientationErrorRate_forkDAGFin3_chainDAGFin3 :
    orientationErrorRate forkDAGFin3 chainDAGFin3 = 1 / 2 := by
  rw [orientationErrorRate_def, reversedEdgeCount_forkDAGFin3_chainDAGFin3, arcCount_chainDAGFin3]
  norm_num

/-- The orientation error rate between `revChainDAGFin3` and `chainDAGFin3` is $1$. -/
theorem orientationErrorRate_revChainDAGFin3_chainDAGFin3 :
    orientationErrorRate revChainDAGFin3 chainDAGFin3 = 1 := by
  rw [orientationErrorRate_def, reversedEdgeCount_revChainDAGFin3_chainDAGFin3,
    arcCount_chainDAGFin3]
  norm_num

private lemma inDegree_chainDAGFin3 :
    chainDAGFin3.inDegree 0 = 0 ∧ chainDAGFin3.inDegree 1 = 1 ∧ chainDAGFin3.inDegree 2 = 1 := by
  simp only [Digraph.inDegree_eq_card_filter]
  decide

private lemma inDegree_invForkDAGFin3 :
    invForkDAGFin3.inDegree 0 = 0 ∧ invForkDAGFin3.inDegree 1 = 2 ∧
      invForkDAGFin3.inDegree 2 = 0 := by
  simp only [Digraph.inDegree_eq_card_filter]
  decide

private lemma inDegree_revChainDAGFin3 :
    revChainDAGFin3.inDegree 0 = 1 ∧ revChainDAGFin3.inDegree 1 = 1 ∧
      revChainDAGFin3.inDegree 2 = 0 := by
  simp only [Digraph.inDegree_eq_card_filter]
  decide

private lemma inDegree_forkDAGFin3 :
    forkDAGFin3.inDegree 0 = 1 ∧ forkDAGFin3.inDegree 1 = 0 ∧ forkDAGFin3.inDegree 2 = 1 := by
  simp only [Digraph.inDegree_eq_card_filter]
  decide

/-- For two outer $s$-category ordinal nodes ($0, 2$) and a central exponential-family node ($1$)
with $s \ge 2$, the chain DAG $\mathcal{G}_1$ has total fitted parameter count $2s$. -/
theorem totalParamCount_chainDAGFin3 {s : ℕ} (hs : 2 ≤ s) :
    totalParamCount ![true, false, true] ![s, 0, s] chainDAGFin3 = 2 * s := by
  rcases inDegree_chainDAGFin3 with ⟨h0, h1, h2⟩
  rw [totalParamCount_def, Fin.sum_univ_three]
  change (chainDAGFin3.inDegree 0 + s - 1) + max (chainDAGFin3.inDegree 1) 1 +
    (chainDAGFin3.inDegree 2 + s - 1) = 2 * s
  rw [h0, h1, h2]
  omega

/-- For two outer $s$-category ordinal nodes ($0, 2$) and a central exponential-family node ($1$)
with $s \ge 2$, the inverse-fork DAG $\mathcal{G}_2$ has total fitted parameter count $2s$. -/
theorem totalParamCount_invForkDAGFin3 {s : ℕ} (hs : 2 ≤ s) :
    totalParamCount ![true, false, true] ![s, 0, s] invForkDAGFin3 = 2 * s := by
  rcases inDegree_invForkDAGFin3 with ⟨h0, h1, h2⟩
  rw [totalParamCount_def, Fin.sum_univ_three]
  change (invForkDAGFin3.inDegree 0 + s - 1) + max (invForkDAGFin3.inDegree 1) 1 +
    (invForkDAGFin3.inDegree 2 + s - 1) = 2 * s
  rw [h0, h1, h2]
  omega

/-- For two outer $s$-category ordinal nodes ($0, 2$) and a central exponential-family node ($1$)
with $s \ge 2$, the reverse-chain DAG has total fitted parameter count $2s$. -/
theorem totalParamCount_revChainDAGFin3 {s : ℕ} (hs : 2 ≤ s) :
    totalParamCount ![true, false, true] ![s, 0, s] revChainDAGFin3 = 2 * s := by
  rcases inDegree_revChainDAGFin3 with ⟨h0, h1, h2⟩
  rw [totalParamCount_def, Fin.sum_univ_three]
  change (revChainDAGFin3.inDegree 0 + s - 1) + max (revChainDAGFin3.inDegree 1) 1 +
    (revChainDAGFin3.inDegree 2 + s - 1) = 2 * s
  rw [h0, h1, h2]
  omega

/-- For two outer $s$-category ordinal nodes ($0, 2$) and a central exponential-family node ($1$)
with $s \ge 2$, the fork DAG $\mathcal{G}_3$ has total fitted parameter count $2s + 1$ (one more
parameter than the other three acyclic orientations because the exponential-family root node $1$ has
$\max(0, 1) = 1$ free natural parameter). -/
theorem totalParamCount_forkDAGFin3 {s : ℕ} (hs : 2 ≤ s) :
    totalParamCount ![true, false, true] ![s, 0, s] forkDAGFin3 = 2 * s + 1 := by
  rcases inDegree_forkDAGFin3 with ⟨h0, h1, h2⟩
  rw [totalParamCount_def, Fin.sum_univ_three]
  change (forkDAGFin3.inDegree 0 + s - 1) + max (forkDAGFin3.inDegree 1) 1 +
    (forkDAGFin3.inDegree 2 + s - 1) = 2 * s + 1
  rw [h0, h1, h2]
  omega

end ThreeNodeBipartiteMEC

/-! ### 4. Softplus Cutpoint Reparametrization -/

section SoftplusCutpoints

/-- Exact inversion of `Real.softplus` on $(0, \infty)$: for every $d > 0$,
$\mathrm{softplus}(\log(e^d - 1)) = d$. -/
theorem softplus_log_exp_sub_one {d : ℝ} (hd : 0 < d) :
    Real.softplus (Real.log (Real.exp d - 1)) = d := by
  have hexp : 0 < Real.exp d - 1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hd)
  rw [Real.softplus_def, Real.exp_log hexp, add_sub_cancel, Real.log_exp]

/-- Recursive softplus cutpoint reparametrization mapping an unconstrained sequence
$\alpha : \mathbb{N} \to \mathbb{R}$ to cutpoints $\gamma_1 = \alpha_1$ and
$\gamma_k = \gamma_{k-1} + \log(1 + \exp(\alpha_k))$ for $k \ge 2$ (with sentinel $\gamma_0 = 0$).
-/
noncomputable def softplusCutpoints (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => α 1
  | k + 2 => softplusCutpoints α (k + 1) + Real.softplus (α (k + 2))

/-- Value of `softplusCutpoints` at $k = 0$. -/
@[simp, grind =] theorem softplusCutpoints_zero (α : ℕ → ℝ) :
    softplusCutpoints α 0 = 0 := rfl

/-- Value of `softplusCutpoints` at $k = 1$: $\gamma_1 = \alpha_1$. -/
@[simp, grind =] theorem softplusCutpoints_one (α : ℕ → ℝ) :
    softplusCutpoints α 1 = α 1 := rfl

/-- Recursive step of `softplusCutpoints` at $k + 2$:
$\gamma_{k+2} = \gamma_{k+1} + \mathrm{softplus}(\alpha_{k+2})$. -/
@[simp, grind =] theorem softplusCutpoints_add_two (α : ℕ → ℝ) (k : ℕ) :
    softplusCutpoints α (k + 2) = softplusCutpoints α (k + 1) + Real.softplus (α (k + 2)) := rfl

/-- For every $k \ge 1$, $\gamma_{k+1} = \gamma_k + \mathrm{softplus}(\alpha_{k+1})$. -/
theorem softplusCutpoints_succ_of_pos (α : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    softplusCutpoints α (k + 1) = softplusCutpoints α k + Real.softplus (α (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- For every $k \ge 1$, `softplusCutpoints α k < softplusCutpoints α (k + 1)`. -/
theorem softplusCutpoints_lt_succ (α : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    softplusCutpoints α k < softplusCutpoints α (k + 1) := by
  rw [softplusCutpoints_succ_of_pos α hk]
  linarith [Real.softplus_pos (α (k + 1))]

/-- For every unconstrained parameter sequence $\alpha : \mathbb{N} \to \mathbb{R}$,
`softplusCutpoints α` is strictly increasing on $\{k \in \mathbb{N} : 1 \le k\}$. -/
theorem strictMonoOn_softplusCutpoints (α : ℕ → ℝ) :
    StrictMonoOn (softplusCutpoints α) (Set.Ici 1) := by
  intro i hi j hj hij
  change 1 ≤ i at hi
  clear hj
  induction j, hij using Nat.le_induction with
  | base => exact softplusCutpoints_lt_succ α hi
  | succ k hik ih => exact ih.trans (softplusCutpoints_lt_succ α (by omega))

/-- For every $s \ge 2$ and every unconstrained parameter sequence
$\alpha : \mathbb{N} \to \mathbb{R}$, `softplusCutpoints α` satisfies `IsOrderedCutpoints s`. -/
theorem isOrderedCutpoints_softplusCutpoints {s : ℕ} (hs : 2 ≤ s) (α : ℕ → ℝ) :
    IsOrderedCutpoints s (softplusCutpoints α) :=
  ⟨hs, (strictMonoOn_softplusCutpoints α).mono fun _ hk ↦ hk.1⟩

/-- Inverse softplus reparametrization recovering unconstrained parameters $\alpha_1 = \gamma_1$ and
$\alpha_k = \log(e^{\gamma_k - \gamma_{k-1}} - 1)$ for $k \ge 2$ from an ordered cutpoint sequence
$\gamma$. -/
noncomputable def invSoftplusCutpoints (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 1 then γ 1 else Real.log (Real.exp (γ k - γ (k - 1)) - 1)

/-- Definitional unfolding of `invSoftplusCutpoints`. -/
lemma invSoftplusCutpoints_def (γ : ℕ → ℝ) (k : ℕ) :
    invSoftplusCutpoints γ k =
      if k = 1 then γ 1 else Real.log (Real.exp (γ k - γ (k - 1)) - 1) := rfl

/-- At $k = 1$, `invSoftplusCutpoints γ 1 = γ 1`. -/
@[simp, grind =] theorem invSoftplusCutpoints_one (γ : ℕ → ℝ) :
    invSoftplusCutpoints γ 1 = γ 1 := rfl

/-- For $k \ge 2$, `invSoftplusCutpoints γ k = Real.log (Real.exp (γ k - γ (k - 1)) - 1)`. -/
theorem invSoftplusCutpoints_of_two_le (γ : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    invSoftplusCutpoints γ k = Real.log (Real.exp (γ k - γ (k - 1)) - 1) := by
  rw [invSoftplusCutpoints_def]
  split_ifs <;> first | rfl | omega

/-- Right-inverse property of `invSoftplusCutpoints`: for any cutpoint sequence $\gamma$ satisfying
`IsOrderedCutpoints s γ`, `softplusCutpoints (invSoftplusCutpoints γ) k = γ k` for all
$k \in \{1, \dots, s - 1\}$. -/
theorem softplusCutpoints_invSoftplusCutpoints {s : ℕ} {γ : ℕ → ℝ}
    (hγ : IsOrderedCutpoints s γ) {k : ℕ} (hk : k ∈ Set.Icc 1 (s - 1)) :
    softplusCutpoints (invSoftplusCutpoints γ) k = γ k := by
  rcases hk with ⟨hk1, hks⟩
  revert hks
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro _
    rfl
  | succ m hm1 ih =>
    intro hms
    rw [softplusCutpoints_succ_of_pos _ hm1, ih (by omega),
      invSoftplusCutpoints_of_two_le γ (by omega)]
    have hdiff : 0 < γ (m + 1) - γ m :=
      sub_pos.mpr (hγ.lt_succ hm1 hms)
    rw [Nat.add_sub_cancel, softplus_log_exp_sub_one hdiff, add_sub_cancel]

/-- Surjectivity of the softplus cutpoint reparametrization onto strictly ordered cutpoints: every
$\gamma$ satisfying `IsOrderedCutpoints s γ` is recovered on `Set.Icc 1 (s - 1)` by
$\alpha = \mathrm{invSoftplusCutpoints}\ \gamma$ with $\alpha_1 = \gamma_1$ and
$\alpha_k = \log(e^{\gamma_k - \gamma_{k-1}} - 1)$ for $k \ge 2$. -/
theorem exists_softplusCutpoints_eq_of_isOrderedCutpoints {s : ℕ} {γ : ℕ → ℝ}
    (hγ : IsOrderedCutpoints s γ) :
    ∃ α : ℕ → ℝ,
      α 1 = γ 1 ∧
      (∀ k ≥ 2, α k = Real.log (Real.exp (γ k - γ (k - 1)) - 1)) ∧
      ∀ k ∈ Set.Icc 1 (s - 1), softplusCutpoints α k = γ k :=
  ⟨invSoftplusCutpoints γ, rfl, fun _ hk ↦ invSoftplusCutpoints_of_two_le γ hk,
    fun _ hk ↦ softplusCutpoints_invSoftplusCutpoints hγ hk⟩

end SoftplusCutpoints
end Papers.arxiv_2609_17942
end

public section

open Finset Function

namespace Papers.arxiv_2609_17942

/-! ### 5. BIC Orientation Optimization and Algorithm 1 (Greedy Single-Arc Reversal Search) -/

section GreedyBicSearch
variable {V : Type*}

/-- Node-local log-likelihood condition modeling per-node conditional MLE: for every node `i`,
the fitted sample log-likelihoods at `i` depend on a candidate digraph `D` solely through its parent
set `D.inNeighborSet i`. -/
@[expose] def IsNodeLocalLogLik {n : ℕ} (logLik : Digraph V → Fin n → V → ℝ) : Prop :=
  ∀ D₁ D₂ : Digraph V, ∀ i : V,
    D₁.inNeighborSet i = D₂.inNeighborSet i → ∀ j : Fin n, logLik D₁ j i = logLik D₂ j i

/-- Definitional unfolding of `IsNodeLocalLogLik`. -/
lemma isNodeLocalLogLik_def {n : ℕ} (logLik : Digraph V → Fin n → V → ℝ) :
    IsNodeLocalLogLik logLik =
      (∀ D₁ D₂ : Digraph V, ∀ i : V,
        D₁.inNeighborSet i = D₂.inNeighborSet i → ∀ j : Fin n, logLik D₁ j i = logLik D₂ j i) :=
  rfl

/-- Endpoint-only BIC score difference under reversing a directed arc `D.Adj u v` (`u ≠ v` for any
acyclic `D`): when per-node conditional log-likelihoods are node-local (`IsNodeLocalLogLik`), the
difference `BIC(D.reverseArc u v) - BIC(D)` equals the sum of the node-wise BIC score differences
at the two endpoints `u` and `v` alone (`alg:greedy_bic`, line 6). -/
theorem bicScore_reverseArc_sub [Fintype V] {n : ℕ} (isOrd : V → Bool) (numCat : V → ℕ)
    {logLik : Digraph V → Fin n → V → ℝ} (hloc : IsNodeLocalLogLik logLik)
    {D : Digraph V} (hD : D.IsAcyclic) {u v : V} (hadj : D.Adj u v) :
    bicScore n (logLik (D.reverseArc u v)) (nodeParamCount isOrd numCat (D.reverseArc u v)) -
        bicScore n (logLik D) (nodeParamCount isOrd numCat D) =
      (nodeBicScore n (logLik (D.reverseArc u v))
          (nodeParamCount isOrd numCat (D.reverseArc u v)) u +
        nodeBicScore n (logLik (D.reverseArc u v))
          (nodeParamCount isOrd numCat (D.reverseArc u v)) v) -
      (nodeBicScore n (logLik D) (nodeParamCount isOrd numCat D) u +
        nodeBicScore n (logLik D) (nodeParamCount isOrd numCat D) v) := by
  have huv : u ≠ v := hD.isLoopless.ne_of_adj hadj
  refine bicScore_sub_of_eq_off_pair n _ _ _ _ huv (fun i hi j ↦ ?_) (fun i hi ↦ ?_)
  · have hiu : i ≠ u := fun h ↦ hi (by simp [h])
    have hiv : i ≠ v := fun h ↦ hi (by simp [h])
    exact hloc (D.reverseArc u v) D i (inNeighborSet_reverseArc_of_ne hiu hiv) j
  · have hiu : i ≠ u := fun h ↦ hi (by simp [h])
    have hiv : i ≠ v := fun h ↦ hi (by simp [h])
    exact nodeParamCount_reverseArc_of_ne isOrd numCat D hiu hiv

/-- The set `acyclicOrientations G` of acyclic orientations of a simple graph `G` on a finite
vertex type is finite. -/
theorem finite_acyclicOrientations [Finite V] (G : SimpleGraph V) :
    (acyclicOrientations G).Finite :=
  G.finite_orientations.subset fun _ h ↦ h.1

/-- Every simple graph `G` on a finite vertex type admits at least one acyclic orientation, so the
feasible search space $\mathcal{O}(\mathcal{G}_u)$ is nonempty. -/
theorem nonempty_acyclicOrientations [Finite V] (G : SimpleGraph V) :
    (acyclicOrientations G).Nonempty := by
  classical
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D : Digraph V := ⟨fun u v ↦ G.Adj u v ∧ e u < e v⟩
  refine ⟨D, ?_, ?_⟩
  · rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
    refine ⟨fun u v huv hvu ↦ lt_asymm huv.2 hvu.2, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, ⟨hadj, _⟩ | ⟨hadj, _⟩⟩
      · exact hadj
      · exact hadj.symm
    · intro hadj
      have hne : u ≠ v := G.ne_of_adj hadj
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne (e.injective.ne hne) with hlt | hgt
      · exact .inl ⟨hadj, hlt⟩
      · exact .inr ⟨hadj.symm, hgt⟩
  · exact Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨e, fun _ _ huv ↦ huv.2⟩

/-- Existence of a global BIC-minimizing acyclic orientation solving the exact optimization problem
$\mathcal{G}^*_{\mathrm{est}} = \arg\min_{\mathcal{G} \in \mathcal{O}(\mathcal{G}_u)}
\mathrm{BIC}(\mathcal{G}; \mathbf{X})$ on a finite vertex type (`eq:opt_problem`). -/
theorem exists_isMinOn_acyclicOrientations [Finite V] (G : SimpleGraph V)
    (score : Digraph V → ℝ) :
    ∃ D_star ∈ acyclicOrientations G,
      ∀ D ∈ acyclicOrientations G, score D_star ≤ score D := by
  classical
  let O : Finset (Digraph V) := (finite_acyclicOrientations G).toFinset
  have hne : O.Nonempty := by
    obtain ⟨D, hD⟩ := nonempty_acyclicOrientations G
    exact ⟨D, (Set.Finite.mem_toFinset _).mpr hD⟩
  obtain ⟨D_star, hD_star, hmin⟩ := O.exists_min_image score hne
  exact ⟨D_star, (Set.Finite.mem_toFinset _).mp hD_star,
    fun D hD ↦ hmin D ((Set.Finite.mem_toFinset _).mpr hD)⟩

/-- Finite set of acyclicity-preserving single-arc reversals of `D` within `acyclicOrientations G`.
-/
noncomputable def acyclicReversalNeighbors [Finite V] (G : SimpleGraph V) (D : Digraph V) :
    Finset (Digraph V) := by
  classical
  exact (finite_acyclicOrientations G).toFinset.filter fun D' ↦
    ∃ u v : V, D.Adj u v ∧ D' = D.reverseArc u v

/-- Membership characterization for `acyclicReversalNeighbors`. -/
theorem mem_acyclicReversalNeighbors_iff [Finite V] {G : SimpleGraph V} {D D' : Digraph V} :
    D' ∈ acyclicReversalNeighbors G D ↔
      D' ∈ acyclicOrientations G ∧ ∃ u v : V, D.Adj u v ∧ D' = D.reverseArc u v := by
  classical
  simp only [acyclicReversalNeighbors, Finset.mem_filter, Set.Finite.mem_toFinset]

/-- A digraph `D` is a greedy local minimum for `score` on `acyclicOrientations G` when `D` is an
acyclic orientation of `G` and no acyclicity-preserving single-arc reversal strictly reduces
`score` (the stopping criterion of Algorithm 1, `alg:greedy_bic`). -/
@[expose] def IsGreedyLocalOpt (G : SimpleGraph V) (score : Digraph V → ℝ) (D : Digraph V) : Prop :=
  D ∈ acyclicOrientations G ∧
    ∀ u v : V, D.Adj u v → (D.reverseArc u v).IsAcyclic → score D ≤ score (D.reverseArc u v)

/-- Definitional unfolding of `IsGreedyLocalOpt`. -/
lemma isGreedyLocalOpt_def (G : SimpleGraph V) (score : Digraph V → ℝ) (D : Digraph V) :
    IsGreedyLocalOpt G score D =
      (D ∈ acyclicOrientations G ∧
        ∀ u v : V, D.Adj u v → (D.reverseArc u v).IsAcyclic →
          score D ≤ score (D.reverseArc u v)) := rfl

/-- One iteration of Algorithm 1 (`alg:greedy_bic`): inspects all acyclicity-preserving single-edge
reversals of `D` in `acyclicReversalNeighbors G D` that strictly reduce `score`, and returns an
improving neighbor minimizing `score` (`some D'`), or `none` if no improving reversal exists. -/
noncomputable def greedyReversalStep [Finite V] (G : SimpleGraph V) (score : Digraph V → ℝ)
    (D : Digraph V) : Option (Digraph V) := by
  classical
  let C := (acyclicReversalNeighbors G D).filter fun D' ↦ score D' < score D
  exact if hC : C.Nonempty then some (Classical.choose (C.exists_min_image score hC)) else none

/-- Any digraph `D'` returned by `greedyReversalStep` belongs to `acyclicOrientations G`, strictly
reduces `score`, is obtained by reversing a single directed edge of `D`, and minimizes `score` over
all `acyclicReversalNeighbors G D`. -/
theorem greedyReversalStep_some_spec [Finite V] {G : SimpleGraph V} {score : Digraph V → ℝ}
    {D D' : Digraph V} (h : greedyReversalStep G score D = some D') :
    D' ∈ acyclicOrientations G ∧ score D' < score D ∧
      (∃ u v : V, D.Adj u v ∧ D' = D.reverseArc u v) ∧
      ∀ E ∈ acyclicReversalNeighbors G D, score D' ≤ score E := by
  classical
  dsimp only [greedyReversalStep] at h
  split_ifs at h with hC
  have hD' := Option.some.inj h
  have hspec := Classical.choose_spec
    (((acyclicReversalNeighbors G D).filter fun E ↦ score E < score D).exists_min_image
      score hC)
  rw [hD'] at hspec
  rcases Finset.mem_filter.mp hspec.1 with ⟨hN, hlt⟩
  rcases mem_acyclicReversalNeighbors_iff.mp hN with ⟨hA, hrev⟩
  refine ⟨hA, hlt, hrev, fun E hE ↦ ?_⟩
  by_cases hElt : score E < score D
  · exact hspec.2 E (Finset.mem_filter.mpr ⟨hE, hElt⟩)
  · exact (hlt.trans_le (not_lt.mp hElt)).le

/-- If `D ∈ acyclicOrientations G` and `greedyReversalStep G score D = none`, then `D` is a greedy
local minimum (`IsGreedyLocalOpt G score D`). -/
theorem isGreedyLocalOpt_of_greedyReversalStep_eq_none [Finite V] {G : SimpleGraph V}
    {score : Digraph V → ℝ} {D : Digraph V} (hD : D ∈ acyclicOrientations G)
    (hnone : greedyReversalStep G score D = none) :
    IsGreedyLocalOpt G score D := by
  classical
  refine ⟨hD, fun u v hadj hacyc ↦ ?_⟩
  dsimp only [greedyReversalStep] at hnone
  split_ifs at hnone with hC
  have hnot : D.reverseArc u v ∉
      (acyclicReversalNeighbors G D).filter fun E ↦ score E < score D :=
    fun hmem ↦ hC ⟨D.reverseArc u v, hmem⟩
  have hmemN : D.reverseArc u v ∈ acyclicReversalNeighbors G D :=
    mem_acyclicReversalNeighbors_iff.mpr ⟨⟨hD.1.reverseArc u v, hacyc⟩, u, v, hadj, rfl⟩
  rw [Finset.mem_filter] at hnot
  exact not_lt.mp fun hlt ↦ hnot ⟨hmemN, hlt⟩

/-- Number of strictly score-improving acyclic orientations of `G`, used as the well-founded
termination measure for `greedyBicSearch`. -/
private noncomputable def greedyMeasure [Finite V] (G : SimpleGraph V) (score : Digraph V → ℝ)
    (D : Digraph V) : ℕ := by
  classical
  exact ((finite_acyclicOrientations G).toFinset.filter fun D' ↦ score D' < score D).card

private lemma greedyMeasure_lt_of_step [Finite V] {G : SimpleGraph V} {score : Digraph V → ℝ}
    {D D' : Digraph V} (hD' : D' ∈ acyclicOrientations G) (hlt : score D' < score D) :
    greedyMeasure G score D' < greedyMeasure G score D := by
  classical
  refine Finset.card_lt_card ⟨fun E hE ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter] at hE ⊢
    exact ⟨hE.1, hE.2.trans hlt⟩
  · have hmem : D' ∈ (finite_acyclicOrientations G).toFinset.filter fun E ↦ score E < score D :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hD', hlt⟩
    exact lt_irrefl (score D') (Finset.mem_filter.mp (hsub hmem)).2

/-- Terminating greedy orientation search with BIC score (Algorithm 1, `alg:greedy_bic`),
repeatedly applying `greedyReversalStep` until no single-arc acyclicity-preserving reversal strictly
improves `score`. -/
noncomputable def greedyBicSearch [Finite V] (G : SimpleGraph V) (score : Digraph V → ℝ)
    (D : Digraph V) : Digraph V :=
  match _h : greedyReversalStep G score D with
  | none => D
  | some D' => greedyBicSearch G score D'
termination_by greedyMeasure G score D
decreasing_by
  exact greedyMeasure_lt_of_step
    (greedyReversalStep_some_spec _h).1 (greedyReversalStep_some_spec _h).2.1

/-- One-step unfolding equation for `greedyBicSearch`. -/
theorem greedyBicSearch_eq [Finite V] (G : SimpleGraph V) (score : Digraph V → ℝ)
    (D : Digraph V) :
    greedyBicSearch G score D =
      match greedyReversalStep G score D with
      | none => D
      | some D' => greedyBicSearch G score D' := by
  conv_lhs => rw [greedyBicSearch]
  split <;> simp_all

private lemma greedyBicSearch_spec_aux [Finite V] (G : SimpleGraph V) (score : Digraph V → ℝ) :
    ∀ k (D : Digraph V), greedyMeasure G score D = k →
      score (greedyBicSearch G score D) ≤ score D ∧
      (D ∈ acyclicOrientations G →
        greedyBicSearch G score D ∈ acyclicOrientations G ∧
        IsGreedyLocalOpt G score (greedyBicSearch G score D)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro D hk
    rw [greedyBicSearch_eq]
    cases h : greedyReversalStep G score D with
    | none => exact ⟨le_rfl, fun hD ↦ ⟨hD, isGreedyLocalOpt_of_greedyReversalStep_eq_none hD h⟩⟩
    | some D' =>
      have hspec := greedyReversalStep_some_spec h
      have hlt : greedyMeasure G score D' < k :=
        hk ▸ greedyMeasure_lt_of_step hspec.1 hspec.2.1
      obtain ⟨hle, hopt⟩ := ih _ hlt D' rfl
      exact ⟨hle.trans hspec.2.1.le, fun _ ↦ hopt hspec.1⟩

/-- `greedyBicSearch` preserves membership in `acyclicOrientations G`. -/
theorem greedyBicSearch_mem_acyclicOrientations [Finite V] (G : SimpleGraph V)
    (score : Digraph V → ℝ) {D : Digraph V} (hD : D ∈ acyclicOrientations G) :
    greedyBicSearch G score D ∈ acyclicOrientations G :=
  ((greedyBicSearch_spec_aux G score _ D rfl).2 hD).1

/-- Monotonicity of `greedyBicSearch`: the returned orientation never worsens `score`. -/
theorem score_greedyBicSearch_le [Finite V] (G : SimpleGraph V) (score : Digraph V → ℝ)
    (D : Digraph V) :
    score (greedyBicSearch G score D) ≤ score D :=
  (greedyBicSearch_spec_aux G score _ D rfl).1

/-- Soundness of Algorithm 1 (`alg:greedy_bic`): starting from any `D ∈ acyclicOrientations G`,
`greedyBicSearch G score D` terminates at a greedy local minimum `IsGreedyLocalOpt G score`. -/
theorem isGreedyLocalOpt_greedyBicSearch [Finite V] (G : SimpleGraph V) (score : Digraph V → ℝ)
    {D : Digraph V} (hD : D ∈ acyclicOrientations G) :
    IsGreedyLocalOpt G score (greedyBicSearch G score D) :=
  ((greedyBicSearch_spec_aux G score _ D rfl).2 hD).2

end GreedyBicSearch

end Papers.arxiv_2609_17942
