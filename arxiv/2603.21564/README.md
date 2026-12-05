# Toward a Theory of Hierarchical Memory for Language Agents (`arXiv:2603.21564v1`)

Lean 4 formalization of the mathematical definitions, information-theoretic bounds, traversal algorithms, partition coherence properties, and task-agent routing monotonicity results from Yashar Talebirad, Ali Parsaee, Csongor Y. Szepesvari, Amirhossein Nadiri, and Osmar Zaiane, *Toward a Theory of Hierarchical Memory for Language Agents* (`arXiv:2603.21564v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Uniform-prior hypothesis in Fano's routing inequality (`workshop_paper.tex`, Appendix B, lines 181–184)**:
   - **Preprint statement**: Theorem (Fano) states that for a group index $Z \in \{1, \ldots, n_k\}$, observable routing evidence $O$, and any estimator $\hat{Z} = g(O)$ with error probability $p_e = P[\hat{Z} \neq Z]$,
     $$p_e \ge 1 - \frac{I(Z; O) + 1}{\log_2 n_k},$$
     without explicitly stating that $Z$ is uniformly distributed on $\{1, \ldots, n_k\}$ (so that $H_2(Z) = \log_2 n_k$) and that $n_k \ge 2$.
   - **Counterexample without uniformity**: For non-uniform $Z$, the inequality as written does not hold in general. In `Papers/arxiv_2603_21564/FanoAndBranching.lean`, `fano_nonuniform_counterexample` constructs a deterministic random variable $Z : \mathrm{Unit} \to \mathrm{Fin}\ 4$ ($n_k = 4$, $P(Z = 0) = 1$) with constant observation $O$ and estimator $g(O) = 0$, yielding $p_e = 0$ whereas $1 - (I_{P,2}(Z; O) + 1) / \log_2 4 = 1/2 > 0$.
   - **Formalization repair**: `fano_general_lower_bound` proves the general inequality valid for any distribution on $\iota$ (`2 ≤ Fintype.card ι`),
     $$p_e \ge \frac{H_{P,2}(Z) - I_{P,2}(Z; O) - 1}{\log_2 |\iota|},$$
     and `fano_routing_lower_bound` (together with `xmemory_branching_cap`) includes the explicit uniform-prior hypothesis `∀ z : ι, (P.map Z) {z} = ((Fintype.card ι : ℝ≥0∞))⁻¹` to recover the exact formula of Appendix B.

## Source & Attribution

- **Title**: *Toward a Theory of Hierarchical Memory for Language Agents*
- **Author(s)**: Yashar Talebirad, Ali Parsaee, Csongor Y. Szepesvari, Amirhossein Nadiri, Osmar Zaiane
- **Copyright**: Copyright © 2026 Yashar Talebirad, Ali Parsaee, Csongor Y. Szepesvari, Amirhossein Nadiri, Osmar Zaiane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.21564 (`arXiv:2603.21564v1`); arXiv cs.IR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All formal results are proved unconditionally under standard Lean axioms using canonical Mathlib and `PaperLib` carriers (`Digraph`, `Finset`, `Measure`, `PMF`, `InformationTheory.shannonEntropyRVReal`, `InformationTheory.condEntropyRVReal`, `InformationTheory.mutualInfoRV`, `InformationTheory.condMutualInfoRVReal`). Qualitative design observations and empirical LLM evaluation discussions in the preprint (such as Table 1 system comparisons) are captured structurally via the $(\alpha, C, \tau)$ decomposition, likelihood-proxy bounds for $\mathrm{SS}_\theta$, and constructive finite-unit witnesses; empirical model benchmarks lie outside the formal scope.

### Module Map

- **`Papers/arxiv_2603_21564.lean`**: Root umbrella module re-exporting all formalization leaves.
- **`Papers/arxiv_2603_21564/Defs.lean`** (Section 2.1, Appendix C, Appendix E):
  - `InfoUnit`, `UnitGraph`, `Extraction`, `Coarsening`, and `MemoryHierarchy`: the $(\alpha, C, \tau)$ pipeline, layer vertex sets $V_\ell$, strict layer size reduction $|V_{\ell+1}| < |V_\ell|$, parent-child fibers, and recursive leaf atom expansion $V_\ell \to 2^{V_0}$.
  - `Affinity` and `IsWCoherent`: symmetric nonnegative pairwise affinity $W$ and within-group vs. between-group coherence gap $\gamma$.
  - `Digraph.IsAcyclic` (imported from `PaperLib`), `IsAncestor`, and `IsMonotoneRouting`: task dependency DAGs and capability-monotone routing $R : V_{\mathrm{task}} \to A$.
- **`Papers/arxiv_2603_21564/MultiResolution.lean`** (Section 2.2):
  - `shannonEntropyRVReal_eq_comp_add_condEntropy` and `multires_entropy_antitone`: $H_P(f \circ V) \le H_P(V)$ for deterministic measurable coarsenings.
  - `IsInformationLosing`, `isInformationLosing_iff_not_exists_ae_inv`, `isInformationLosing_of_two_pos_fibers`, `multires_entropy_strict_lt`, `multires_hierarchy_entropy_strictAnti`, and `multires_extraction_hierarchy_entropy_strictAnti`: strict entropy decrease $H_P(V_0) > H_P(V_1) > \cdots > H_P(V_L)$ under positive-probability information loss (equivalently, non-existence of an almost-sure inverse).
  - `multires_mutualInfo_antitone`, `multires_hierarchy_mutualInfo_antitone`, `multires_extraction_hierarchy_mutualInfo_antitone`, `multires_markov_condMutualInfo_eq_zero`, and `multires_markov_condMutualInfoRVReal_eq_zero`: query-agnostic Data Processing Inequality $I_P(Q; V_0) \ge I_P(Q; V_1) \ge \cdots \ge I_P(Q; V_L)$ and Markov condition $I_P(Q; V_{\ell+1} \mid V_\ell) = 0$.
- **`Papers/arxiv_2603_21564/SelfSufficiency.lean`** (Section 2.3, Appendix A):
  - `selfSufficiency`, `selfSufficiency_eq_one_sub`, `selfSufficiency_mem_Icc`, `selfSufficiency_eq_one_iff`, and `selfSufficiency_eq_zero_iff`: construction-time self-sufficiency $\mathrm{SS}(\rho, G_j) \in [0, 1]$ and characterization of lossless ($\mathrm{SS} = 1$) and uninformative ($\mathrm{SS} = 0$) regimes.
  - `query_mutualInfo_sub_le_condEntropy` and `query_mutualInfo_sub_le_selfSufficiency`: query information-loss bound $(I_P(Q; G_j))_{\mathbb{R}} - (I_P(Q; \rho(G_j)))_{\mathbb{R}} \le H_P(G_j \mid \rho(G_j)) = (1 - \mathrm{SS}(\rho, G_j)) H_P(G_j)$.
  - `modelSelfSufficiencyProxy`: LLM likelihood proxy $\mathrm{SS}_\theta$, $[0, 1]$ bounds under likelihood-improving summaries, and negative values under hallucination ($0 < p_{\mathrm{cond}} < p_{\mathrm{marg}} < 1$).
  - `querySelfSufficiency`, `queryRelevance`, `querySelfSufficiency_mem_Icc`, `querySelfSufficiency_ge_one_sub_div`, and `exists_low_selfSufficiency_high_querySelfSufficiency`: query-dependent $\mathrm{SS}_Q \in [0, 1]$ and relevance lower bound $\mathrm{SS}_Q \ge 1 - (1 - \mathrm{SS}) / r_Q$.
- **`Papers/arxiv_2603_21564/FanoAndBranching.lean`** (Appendix B):
  - `fano_general_lower_bound`, `fano_routing_lower_bound`, and `xmemory_branching_cap`: Fano routing error lower bound and branching capacity cap $n_k \le 2^{(B + 1)/(1 - \varepsilon)}$ (see `## Formalization Notes` for the uniform-prior hypothesis).
  - `multi_level_routing_union_bound`: multi-level routing failure union bound $\sum_{\ell < L} \varepsilon_\ell$.
  - `branchingCostRatio`, `treeTraversalCost`, `optimal_branching_ge_exp_one`, `optimal_branching_eq_iff`, `optimal_branching_strictAntiOn`, `optimal_branching_strictMonoOn`, `optimal_branching_constrained_min`, and `fano_constrained_optimal_branching`: proof that $b / \ln b \ge e$ with unique minimum at $b = e$ and Fano-constrained optimum $\min(e, 2^{(B+1)/(1-\varepsilon)})$.
  - `depth_bound_iff` and `nat_depth_bound_iff`: minimum depth $L \ge \lceil \log_r(N / C) \rceil$ for top-layer budget compliance $N / r^L \le C$.
- **`Papers/arxiv_2603_21564/TraversalAndCoherence.lean`** (Section 2.4, Section 3, Appendices C–E):
  - `topK`, `topK_card_eq_min`, `topK_mem_score_le`, `topDownRefinement`, `collapsedSearch`, `reasoningNavigation` (via iterative `reasoningNavLoop`), and `multiViewRetrieval`: formal definitions of Algorithms 1–4 with score-optimality, atom containment (`*_subset_atoms`), and token budget compliance (`*_budget_le`).
  - `multiView_union_recall`, `multiView_inter_falsePositives_le`, `multiView_inter_topK_score`, and `dualCoarsening_mispartition_iff`: multi-view union recall dominance, intersection false-positive reduction, and dual-coarsening mis-partition characterization.
  - `within_add_between_card`, `within_add_between_sum`, and `wCoherent_mean_sandwich`: affinity decomposition and global mean sandwich $\mathbb{E}[W_{\mathrm{between}}] < \overline{W} < \mathbb{E}[W_{\mathrm{within}}]$.
  - `IsMonotoneRouting.iff_edge_antitone`, `IsMonotoneRouting.comp`, `isAncestor_isPartialOrder`, and `exists_monotoneRouting_of_isAcyclic`: local-to-global criterion, composition invariance, and topological existence for task-agent routing monotonicity.
  - `sampleHierarchy`, `exists_dualCoarsening_recovered_pair`, `exists_wCoherent_partition`, and `exists_acyclic_monotone_routing`: non-degenerate finite system witnesses.
