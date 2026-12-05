# Dynamic $(\Delta + 1)$ Vertex Coloring (`arXiv:2601.07566v1`)

Lean 4 (`v4.36.0`) formalization of Noam Benson-Tilsen, *Dynamic $(\Delta + 1)$ Vertex Coloring*
(`arXiv:2601.07566v1`, 12 January 2026). Every formal environment (Invariants 3.1, 3.2, 3.4, 4.1
and Lemma 3.3), Algorithms 1–8, Tables 1–2, and the probabilistic and combinatorial proof
ingredients explicitly presented in the survey preprint are formalized unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2601_07566` (end-to-end asymptotic runtime theorems from externally cited
papers whose proofs are deferred to the literature are outside the scope of `main.tex`).

## Source & Attribution

- **Title**: *Dynamic $(\Delta + 1)$ Vertex Coloring*
- **Author(s)**: Noam Benson-Tilsen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2601.07566v1 (`arXiv:2601.07566v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Section | Summary |
|---|---|---|
| `Papers/arxiv_2601_07566.lean` | Umbrella | Re-exports all seven submodules |
| `Papers/arxiv_2601_07566/Preliminaries.lean` | §1, §3.1 | Graph coloring, dynamic updates, trivial $O(\Delta)$ colorer |
| `Papers/arxiv_2601_07566/Warmup.lean` | §2 | Barba et al. (2017) bucket algorithms $\mathcal{A}_1$ and $\mathcal{A}_2$ |
| `Papers/arxiv_2601_07566/LevelDataStructure.lean` | §3.1 | Table 2, Invariants 3.1–3.2, Lemma 3.3, source counterexamples |
| `Papers/arxiv_2601_07566/LogDynamicColoring.lean` | §3.1 | Algorithms 1–3, level-update potential, expected work analysis |
| `Papers/arxiv_2601_07566/ConstantDynamicColoring.lean` | §3.2 | Invariant 3.4, Algorithms 4–7, epochs, pseudo-duration analysis |
| `Papers/arxiv_2601_07566/AdaptiveSparse.lean` | §4 | Invariant 4.1, HSS decomposition, Algorithm 8, $\Omega(\epsilon^2 \Delta)$ surplus |
| `Papers/arxiv_2601_07566/AdaptiveDense.lean` | §4 | Non-edge matchings, heavy/light colors, Hall matching, augmenting paths |

## Coverage

All public declarations live in `namespace Papers.arxiv_2601_07566`.

| Paper Item (`main.tex`) | Lean Declaration(s) |
|---|---|
| §1 Graph coloring ($\chi(G) \le \Delta + 1$) | `colorable_maxDegree_add_one`, `colorable_of_maxDegree_le`, `chromaticNumber_le_maxDegree_add_one`, `IsProperColoring` |
| §1 Dynamic model & deletions | `insertEdge`, `EdgeUpdate`, `applyEdgeUpdate`, `applyUpdates`, `UpdatesDegreeLe`, `coloringOfDeleteEdges`, `coloringOfInduce` |
| §3.1 Trivial $O(\Delta)$ colorer | `blankColors`, `blankColors_nonempty`, `trivialEdgeInsertColor`, `trivialEdgeInsertColor_valid`, `trivialDynamicColor`, `trivialDynamicColor_correct` |
| §2 Bucket capacities & high points | `bucketCapacitySum`, `bucketCapacitySum_eq`, `bucketCapacitySum_isBigO`, `highPoint`, `sum_highPoint_eq`, `highPoint_zero_gt_one` |
| §2 Algorithm $\mathcal{A}_1$ (1-level buckets) | `OneLevelState`, `OneLevelInv`, `oneLevelPotential`, `oneLevelInsert`, `oneLevelInsert_correct`, `oneLevelInsertList_correct` |
| §2 Algorithm $\mathcal{A}_2$ (2-level buckets) | `TwoLevelState`, `TwoLevelInv`, `twoLevelPotential`, `twoLevelInsert`, `twoLevelInsert_correct`, `twoLevelInsertList_correct` |
| §3.1 Table 2 & Fig. 1 (`fig:LDSlog`) | `downNeighbors`, `upNeighbors`, `sameLevelNeighbors`, `sameLevelNeighbors_subset_upNeighbors`, `upColors`, `downColorPreimage`, `uniqueDownColors`, `multiDownColors`, `subpalette`, `subpalette_eq_blank_union_unique` |
| §3.1 Invariant 3.1 (`inv:down`) | `InvDown`, `InvDownLiteral`, `not_invDownLiteral_of_nonempty` |
| §3.1 Invariant 3.2 (`inv:up`) | `InvUp`, `invUp_iff` |
| §3.1 Lemma 3.3 (`lemma:subpalette`) | `two_mul_card_subpalette_ge`, `card_subpalette_ge_half_down_add_one`, `subpalette_nonempty`, `fanout_le_one_of_mem_subpalette`, `lemma_subpalette_of_invDown`, `lemma_subpalette_top_level` |
| §3.1 Algorithm 1 (`alg:insert_log`) | `edgeInsertLog`, `edgeInsertLog_valid` |
| §3.1 Algorithm 2 (`alg:UL`) | `LevelRange`, `levelPotential`, `levelPotential_lt_of_upMove`, `levelPotential_lt_of_downMove`, `updateLevelsStep`, `updateLevels`, `updateLevels_spec` |
| §3.1 Algorithm 3 (`alg:recolor_log`) & analysis | `recolorLog`, `recolorLog_valid`, `recolorLog_conflictProb_le`, `recolorLog_expected_work_le` |
| §3.2 Invariant 3.4 (`inv:palette_size`) | `ConstLevelRange`, `phiCount`, `constThreshold`, `raiseLevel`, `raiseLevel_spec`, `invPaletteSize_of_raiseLevel` |
| §3.2 Algorithms 4–7 (`alg:insert_const`, `alg:recolor_const`, `alg:det_recolor`, `alg:rand_recolor`) | `detRecolor`, `detRecolor_valid`, `constMeasure`, `recolorConst`, `recolorConst_valid`, `edgeInsertConst`, `edgeInsertConst_valid` |
| §3.2 Fig. 2–4 (`fig:LDSconst`, `fig:epochs`, `fig:psdur`) & epoch analysis | `EpochType`, `LevelKind`, `classifyLevel`, `originalHeavy_original_fraction_gt`, `epochPrefix`, `epochDuration`, `epochPseudoDuration`, `epochPseudoDuration_le_duration`, `oblivious_short_pseudoDuration_prob_le`, `adaptive_adversary_pseudoDuration_eq_one`, `constAmortizedWork`, `constTime_amortized_bound` |
| §4 Invariant 4.1 (`inv:all_colors`) | `colorClass`, `InvAllColors`, `feasibleColorCheck`, `feasibleColorCheck_iff_mem_blankColors`, `feasibleColorCheck_cost_le`, `sum_card_colorClass_eq` |
| §4 HSS decomposition & Fig. 5 (`fig:hss`) | `nbrEdgePairs`, `nbrNonEdgePairs`, `IsSparseVertex`, `HSSDecomposition`, `HSSDecomposition.card_sparse_add_sum_cliques`, `HSSDecomposition.printed_internal_bound` |
| §4 Algorithm 8 (`alg:one_shot`) & sparse analysis | `IsPartialProperColoring`, `oneShotSequential`, `oneShotSequential_valid`, `oneShotRetained`, `oneShotPartialColoring_valid`, `oneShot_retentionProb_eq`, `oneShot_retentionProb_ge`, `oneShotExpectedSurplus`, `oneShot_expected_surplus_ge`, `oneShot_expected_surplus_linear_ge`, `surplus_after_batch_updates`, `sparse_uniform_sample_hitProb_ge` |
| §4 Dense almost-cliques, Hall & length-5 paths | `NonEdgeMatching`, `availColors`, `coloringOfNonEdgeAndBipartiteMatching_valid`, `externalBlockingEdges`, `heavyColors`, `lightColors`, `card_heavyColors_le`, `lightAvailColors`, `exists_lightColor_matching`, `unusedInClique`, `card_unusedInClique_ge`, `smallClique_sample_conflictProb_le`, `augmentFive`, `augmentFive_valid`, `augmentFive_recolorCount_le_three` |
| Non-vacuity witnesses | `witness_trivialDynamicColor`, `witness_warmup_algorithms`, `witness_logDynamicColoring`, `witness_constantDynamicColoring`, `witness_adaptiveColoring` |

Note on `main.tex:1073`: the prose defining heavy colors in an almost-clique $C_i$ writes
$\chi^*(a_i) = c$ for external edges $(a_i, b_i)$ with $a_i \in V(C_i)$ and $b_i \notin V(C_i)$;
to match the bipartite availability graph $\mathcal{H}$ (`main.tex:1071`, blocking colors assigned
to external neighbors $b_i \notin C_i$), `externalBlockingEdges` and `heavyColors` count external
edges with $\chi(b_i) = c$.

## Upstream Reuse

- `PaperLib.Combinatorics.SimpleGraph.Degeneracy`: `isSubgraphDegenerate_maxDegree`,
  `IsSubgraphDegenerate.colorable_of_finite` (used to establish `colorable_maxDegree_add_one`).
- `Cslib.Probability.PMF` and `CslibFrontier.Probability.PMF.Uniform`:
  `Cslib.Probability.PMF.uniformOfFinset`, `Cslib.Probability.PMF.uniformOfFintype`,
  `toOuterMeasure_uniformOfFinset_toReal`, and `toOuterMeasure_uniformOfFintype_toReal`
  (used in `LogDynamicColoring`, `ConstantDynamicColoring`, `AdaptiveSparse`, and `AdaptiveDense`).
- `Mathlib.Combinatorics.SimpleGraph.{Coloring.Vertex,Finite,CycleGraph}`,
  `Mathlib.Combinatorics.Hall.Finite` (`Finset.all_card_le_biUnion_card_iff_existsInjective'`),
  `Mathlib.Analysis.Complex.Exponential` (`Real.add_one_le_exp`),
  `Mathlib.Algebra.Field.GeomSum` (`geom_sum_eq`), and `Mathlib.Analysis.Asymptotics.Defs`.

## Formalization Notes

The following discrepancies in `main.tex` (`arXiv:2601.07566v1`) are documented with compiling
counterexamples and repaired statements under standard Lean axioms:

1. **Bucket capacity vs. high-point indexing (`main.tex:259` vs. `main.tex:265-266`, `arXiv:2601.07566v1`)**:
   Line 259 states that bucket $V_i$ has capacity $N_R^{(i-1)/d}$, whereas lines 265–266 define
   high point $h_i = N_R^{i/d} - N_R^{(i-1)/d}$ and $N_R^{1/d} - 1$ sub-buckets of capacity
   $N_R^{(i-1)/d}$ each. In `Warmup.lean`, `Papers.arxiv_2601_07566.highPoint_zero_gt_one` proves
   that for $N_R > 2^d$ we have $h_1 > 1 = N_R^0$, so $N_R^{(i-1)/d}$ is the *sub-bucket* capacity
   while $V_i$ has total capacity $N_R^{i/d}$. Both algorithms $\mathcal{A}_1$ and $\mathcal{A}_2$
   are formalized with the consistent capacities in `oneLevelInsertList_correct` and
   `twoLevelInsertList_correct`.

2. **Table 2 Footnote 2 identity for $\mathcal{M}_{\mathcal{L}(v)}$ (`main.tex:457`, `arXiv:2601.07566v1`)**:
   Footnote 2 states
   $\mathcal{M}_{\mathcal{L}(v)} = \mathcal{C} \setminus \mathcal{B}_{N(v)} \setminus \mathcal{C}_{\mathcal{H}(v)} \setminus \mathcal{U}_{\mathcal{L}(v)}$.
   Because a color can appear on both an up-neighbor and two down-neighbors, the left-hand side can
   intersect $\mathcal{C}_{\mathcal{H}(v)}$ while the right-hand side cannot. In
   `LevelDataStructure.lean`, `Papers.arxiv_2601_07566.counterexample_footnote2_multiDownColors`
   disproves the literal equality on `Fin 4`, while `multiDownColors_sdiff_upColors` and
   `subpalette_eq_blank_union_unique` prove the sharp repaired identities
   $\mathcal{M}_{\mathcal{L}(v)} \setminus \mathcal{C}_{\mathcal{H}(v)} = \mathcal{C} \setminus \mathcal{B}_{N(v)} \setminus \mathcal{C}_{\mathcal{H}(v)} \setminus \mathcal{U}_{\mathcal{L}(v)}$
   and $\mathcal{D}_{N(v)} = \mathcal{B}_{N(v)} \cup (\mathcal{U}_{\mathcal{L}(v)} \setminus \mathcal{C}_{\mathcal{H}(v)})$.

3. **Invariant 3.1 base-level exemption and Lemma 3.3 level dependence (`main.tex:320-323`, `main.tex:467-477`, `main.tex:546`, `arXiv:2601.07566v1`)**:
   - The statement of Invariant 3.1 (`inv:down`, `main.tex:320-323`) omits the base-level
     $\ell(v) = 4$ exemption used in Algorithm 2 (`main.tex:513`). In `LevelDataStructure.lean`,
     `Papers.arxiv_2601_07566.not_invDownLiteral_of_nonempty` proves that the unexempted form
     (`InvDownLiteral`) is unsatisfiable on every nonempty finite graph (a minimum-level vertex
     has $|\mathcal{L}(v)| = 0 < \beta^{\ell(v)-5}$). The repaired `InvDown` exempts $\ell(v) = 4$
     and is restored by Algorithm 2 (`updateLevels_spec`).
   - Lemma 3.3 (`lemma:subpalette`, `main.tex:467-470`) states $|\mathcal{D}_{N(v)}| \in \Omega(\Delta)$
     uniformly across all vertices, and its proof display (`main.tex:474`) reverses the inequality
     direction (`=` and `\le \phi/2 + 1` in place of `\ge` and `\ge \phi/2 + 1`). In
     `LevelDataStructure.lean`, `Papers.arxiv_2601_07566.counterexample_subpalette_not_omega_delta`
     constructs for every $\beta \ge 2$ and $L \ge 5$ a valid graph with $\Delta = \beta^L$
     satisfying both `InvDown` and `InvUp` that contains a vertex with $|\mathcal{D}_{N(v)}| = 1$.
     The repaired theorems `card_subpalette_ge_half_down_add_one`, `lemma_subpalette_of_invDown`,
     and `lemma_subpalette_top_level` establish
     $|\mathcal{D}_{N(v)}| \ge |\mathcal{L}(v)|/2 + 1 \ge \beta^{\ell(v)-5}/2 + 1 = \Omega(\beta^{\ell(v)})$,
     recovering $\Omega(\Delta)$ at the top level and yielding the expected work bound
     $\Pr[\text{conflict}] \cdot \beta^{\ell(v)} \le 2\beta^5$ (`recolorLog_expected_work_le`,
     repairing the inverted ratio in `main.tex:546`).

4. **Invariant 3.4 palette-size inequality direction (`main.tex:556-559`, `arXiv:2601.07566v1`)**:
   Invariant 3.4 (`inv:palette_size`, `main.tex:556-559`) states that the recoloring used a palette
   of size *at most* $(3^{\ell(v)} + 1)/2$ (and mentions $\ell(v) = 1$ for palette size $1$). In
   BGKLS (2022) and Algorithms 5–7 (`main.tex:709-760`), the random-recolor palette lower bound is
   *at least* $(3^{\ell(v)} + 1)/2$ for $\ell(v) \ge 0$, while deterministic recoloring uses
   $\ell(v) = -1$. In `ConstantDynamicColoring.lean`,
   `Papers.arxiv_2601_07566.counterexample_invPaletteSize_literal_atMost` refutes the literal
   "at most" bound on a concrete graph produced by `raiseLevel`, while
   `invPaletteSize_of_raiseLevel` and `detRecolor_valid` prove the sharp lower bound and
   deterministic base case.

5. **HSS internal almost-clique adjacency bound (`main.tex:943`, `arXiv:2601.07566v1`)**:
   Line 943 writes $|V(C_i)| - |N(v)| \le \epsilon\Delta$ alongside the gloss "$v$ is adjacent to
   almost all of $C_i$". In `AdaptiveSparse.lean`,
   `Papers.arxiv_2601_07566.counterexample_hss_printed_internal_degree` shows on `Fin 5` that
   $|V(C_i)| - |N(v)| \le \epsilon\Delta$ and $|N(v) \setminus C_i| \le \epsilon\Delta$ do not
   imply $|V(C_i)| - |N(v) \cap C_i| \le \epsilon\Delta$ (yielding factor-of-2 slack
   $2\epsilon\Delta$, proved sharp in `internal_missing_le_two_mul_of_printed`).
   `HSSDecomposition` records the faithful internal-degree condition
   $|C_i| - |N(v) \cap C_i| \le \epsilon\Delta$, which implies the printed inequality
   (`HSSDecomposition.printed_internal_bound`).
