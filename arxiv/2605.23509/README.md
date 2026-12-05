# Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs

Lean 4 formalization of Akash Kumar, Abhiruk Lahiri, and C. Seshadhri,
*"Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs"*
(`arXiv:2605.23509`).

Every compiled definition, observation, fact, claim, proposition, corollary, and theorem of the
paper — including the Ramsey-theoretic $\Omega(\log n)$ randomness lower bound in the
`General-Label-Model`, the minor-free isoperimetric guarantee (`thm:enough_h_t`), the $b$-wise
independent analysis of `findr` and `globalPartition`, and the full local `OnlyDiscovered`
`QueryTree` partition oracles for both the `General-Label-Model` (`thm:main:huge-label`) and the
standard `[n]`-labeled Goldreich–Ron model (`thm:main`) — is formalized in
`namespace Papers.arxiv_2605_23509` and proved unconditionally under standard Lean axioms, with
six local source-statement discrepancies (with compiling counterexamples) and three
parameter/constant adjustments documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs*
- **Author(s)**: Akash Kumar, Abhiruk Lahiri, C. Seshadhri
- **Copyright**: Copyright © 2026 Akash Kumar, Abhiruk Lahiri, C. Seshadhri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23509 (`arXiv:2605.23509`); arXiv:2605.23509
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

The umbrella module `Papers/arxiv-2605.23509.lean` publicly exports 17 submodules under
`Papers/arxiv-2605.23509/`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `GeneralLabelInstance`, adaptive `QueryTree`, `OnlyDiscovered`, `crossingEdgeCount`, `IsProperMinorClosedFamily`, `IsPartitionOracleOn`, `IsGeneralLabelPartitionOracle`, `IsStandardPartitionOracle`, `IsCutPartitionOracle`, `CanonicalTree`, `CanonicalTree.obs_trees_are_funcs`, `simulateByCanonical`, and `nonvacuity_partition_oracle`. |
| `RamseyCore.lean` | `SameOrderType`, `IsComparisonBasedOn`, `IsComparisonBased`, `inducedPerm`, `hypergraphRamsey`, `towerExp`, `fact_ramsey_tower_bound`, `claim_simultaneous_ramsey`, `hypergraphRamsey_le_shifted`, and `simultaneous_ramsey_max_bound_counterexample`. |
| `Ramsey.lean` | `theorem_finite_ramsey_comparison`, `finite_ramsey_constant_ordered_counterexample`, `infinite_hypergraph_ramsey`, and `theorem_infinite_ramsey_comparison`. |
| `LowerBound.lean` | `claim_index_bound`, `IsChunk`, `claim_dist_chunk`, `dist_chunk_literal_dist_q_counterexample`, `claim_chunk_coverage`, `theorem_lower_bound_v2`, `partitionToCutTree`, `theorem_main_lower_bound`, and `nonvacuity_cut_partition_oracle`. |
| `TruncatedDiffusion.lean` | Lazy random walk (`lazyWalkMatrix`, `lazyWalk`), truncated diffusion (`truncVec`, `truncWalk`, `truncSupp`), `inverseBall`, `claim_ball_size`, restricted walk `ℓ¹` comparison, level sets (`levelSet`), cut conductance (`cutConductance`), `cluster`, and `clusterLiteral`. |
| `LocalDiffusion.lean` | Local `OnlyDiscovered` query-tree implementation of truncated diffusion (`queryAllNeighbors`, `queryNeighborhoodList`, `localTruncStep`, `truncWalkTree`, `OnlyDiscoveredWith`, `truncWalkTree_onlyDiscovered`, `truncWalkTree_eval`). |
| `LimitedIndependence.lean` | Explicit $b$-wise independent hash bit generators (`polyHashBits`, `kwiseBer`, `kwiseUnif`), `remark_s1_randomness`, `fact_kwise_chernoff`, `corollary_kwise_subset_exact`, `corollary_kwise_subset_lower`, `cor_kwise_literal_ge_counterexample`, `claim_prg_sampling`, and `fact_phase_prob`. |
| `BalancedSeparator.lean` | Self-contained Alon–Seymour–Thomas-style balanced separator theorem for $K_r$-minor-free graphs (`IsBalancedSep`, `exists_finset_isBalancedSep_of_not_isMinor`). |
| `Hyperfinite.lean` | Recursive separator hyperfinite partitioning (`hyperfinite_partition_of_not_isMinor`), lazy-walk return probability in parts (`sum_truncWalk_return_in_part_ge`), Huber-loss potential (`clipFun`, `huberFun`, `dirichletEnergy`), and Dirichlet-energy telescoping bound (`sum_dirichletEnergy_huber_le`). |
| `Isoperimetric.lean` | Cheeger sweep-cut lemma (`cheeger_sweep_cut_levelSet`), explicit parameter schedules (`isoSteps`, `isoScaleCount`, `isoRho`), and unconditional proof of `theorem_isoperimetric_guarantee` (`thm:enough_h_t`). |
| `UpperBoundParams.lean` | Explicit `poly_r(1/ε)` parameter schedules (`ubBeta`, `ubPhi`, `ubSteps`, `ubRho`, `ubDelta`, `ubBwise`, `ubHBar`, `ubSamples`, `ubMinN`, `ubFindIBRho`), analytic threshold inequalities, and polynomial-growth proof `ub_params_poly_bound`. |
| `UpperBoundGlobal.lean` | `IsViable`, `findrPhase`, `globpartFree`, `globpartK`, `globpartCluster`, `globpartPart` (mem-self, consistency, connectivity, card bound, crossing-edge upper bound), plus counterexamples `prop_bwise_basic_empty_graph_counterexample` and `globpart_literal_singleton_counterexample`. |
| `UpperBoundAnalysis.lean` | Structured seed space (`UbSeed`, `ubDecodeH`, `ubDecodeT`, `ubDecodeS2`), expectation API, `proposition_bwise_basic_repaired`, `GoodPhase`, and `theorem_findr_v2`. |
| `UpperBoundCut.lean` | Double-counting charging bound `claim_new_charging`, phasewise cut bound `claim_cut_val_bound`, expected cut bound `theorem_edge_cut_bound`, and Markov `≥ 2/3` success guarantee `globpart_cut_bound_two_thirds`. |
| `UpperBoundLocal.lean` | Generic `foldListTree` combinator and local `OnlyDiscovered` query trees `findIBTree`, `clusterTree`, and `isFreeBeforeKeyTree` with exact equivalence proofs against `inverseBall`, `cluster`, and `globpartFreeBeforeKey`. |
| `UpperBoundLocalPart.lean` | Local `OnlyDiscovered` query trees `isViableTree`, `findrPhaseTree`, `findrPrefixTree`, `globpartTree` (matching `globpartPart`), and `smallGraphBFSTree` (exact connected components for `n < ubMinN r ε`). |
| `UpperBound.lean` | Seed packing (`ubSeedBits`, `ubSeedMult`, `ubSeedLen`), `ubQueryDepth`, `ub_queryDepth_and_seedMult_poly`, `ubOracleAlg`, `ubOracle_isPartitionOracleOn`, `theorem_main_huge_label`, `theorem_main`, and `nonvacuity_minor_closed_oracle`. |

## Upstream Library Reuse

This formalization directly reuses canonical carriers and theorems from `PaperLib`, `Cslib`, and
`Mathlib`:

- **`PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor`**:
  `SimpleGraph.IsMinor`, `SimpleGraph.IsMinorModel`, `SimpleGraph.IsMinor.of_injective_of_adj`,
  `SimpleGraph.IsMinor.trans`, `SimpleGraph.IsWagnerPlanar`,
  `SimpleGraph.isWagnerPlanar_of_card_le_four`, and
  `SimpleGraph.IsWagnerPlanar.not_isMinor_completeGraph_fin5`.
- **`Cslib.Probability.KWiseIndependence`**:
  `Cslib.Probability.IsKWiseIndependentHash`,
  `Cslib.Probability.IsKWiseIndependentHash.polynomialHash`,
  `Cslib.Probability.IsKWiseIndependentHash.even_moment_bound`,
  `Cslib.Probability.IsKWiseIndependentHash.expect_prod`,
  `Cslib.Probability.IsKWiseIndependentHash.dens_filter_restrict_eq`,
  `Cslib.Probability.IsKWiseIndependentHash.comp`,
  `Cslib.Probability.IsKWiseIndependentHash.comp_seedEquiv`, and
  `Cslib.Probability.IsKWiseIndependentHash.map_equiv`.
- **`Cslib.Probability.PMF`**:
  `Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le` (Hoeffding concentration for
  `findr`).
- **`Mathlib`**:
  `SimpleGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.completeGraph`, `SimpleGraph.Walk`,
  `SimpleGraph.Connected`, `SimpleGraph.induce`, `Fintype.expect`, `Finset.dens`,
  `Finset.orderEmbOfFin`, `GaloisField`, `Polynomial`, `Nat.clog`, and `Nat.nth`.

## Formalized Statements

Every compiled mathematical statement in `main.tex` is mapped below
to its Lean declaration(s) in `namespace Papers.arxiv_2605_23509`:

| Paper Item (`main.tex` lines) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition `def:oracle` (`498–509`) | `IsPartitionOracleOn`, `IsStandardPartitionOracle` | `Defs.lean` |
| Theorem `thm:main` (`523–525`) | `theorem_main` | `UpperBound.lean` |
| Theorem `thm:main:v3` (`535–537`) | `theorem_main_lower_bound` | `LowerBound.lean` |
| Definition `def:huge` (`632–639`) | `GeneralLabelInstance`, `QueryTree`, `QueryTree.OnlyDiscovered`, `IsGeneralLabelPartitionOracle` | `Defs.lean` |
| Definition `def:cut` (`659–662`) | `IsCutPartitionOracle` | `Defs.lean` |
| Observation `obs:trees-are-funcs` (`704–706`) | `CanonicalTree`, `CanonicalTree.obs_trees_are_funcs`, `simulateByCanonical`, `simulateByCanonical_eval` | `Defs.lean` |
| Theorem `thm:lb:v2` (`716–719`) | `theorem_lower_bound_v2` | `LowerBound.lean` |
| Definition `def:comp` (`727–732`) | `SameOrderType`, `IsComparisonBasedOn`, `IsComparisonBased`, `inducedPerm`, `isComparisonBasedOn_exists_perm_factor` | `RamseyCore.lean` |
| Ramsey number definition (`740–745`) | `IsHypergraphRamsey`, `hypergraphRamsey`, `hypergraphRamsey_spec`, `hypergraphRamsey_le` | `RamseyCore.lean` |
| Fact `fact:ramsey` (`747–751`) | `towerExp`, `fact_ramsey_tower_bound` | `RamseyCore.lean` |
| Claim `clm:SRT` (`754–771`) | `claim_simultaneous_ramsey`, `hypergraphRamsey_le_shifted` (see Note 1) | `RamseyCore.lean` |
| Theorem `thm:ramsey2` (`781–784`) | `theorem_infinite_ramsey_comparison` | `Ramsey.lean` |
| Theorem `thm:finite-ramsey` (`789–797`) | `theorem_finite_ramsey_comparison` (see Note 2) | `Ramsey.lean` |
| Claim `clm:indexv2` (`805–807`) | `claim_index_bound` | `LowerBound.lean` |
| Definition `def:chunk` (`832–836`) | `IsChunk` (see Note 3) | `LowerBound.lean` |
| Claim `clm:chunk` (`840–841`) | `claim_chunk_coverage` | `LowerBound.lean` |
| Claim `clm:dist-chunk` (`857–859`) | `claim_dist_chunk` (see Note 3) | `LowerBound.lean` |
| Theorem `thm:main:huge-label` (`883–885`) | `theorem_main_huge_label` | `UpperBound.lean` |
| Definition `def:trundiff` (`908–910`) | `lazyWalkMatrix`, `lazyWalk`, `truncWalk`, `truncSupp`, `truncWalkTree`, `truncWalkTree_eval` | `TruncatedDiffusion.lean`, `LocalDiffusion.lean` |
| Definition `def:ball` (`916–922`) | `inverseBall`, `findIBTree`, `inverseBall_image_subset_findIBTree_eval` | `TruncatedDiffusion.lean`, `UpperBoundLocal.lean` |
| Claim `clm:ballsize` (`924–927`) | `claim_ball_size` | `TruncatedDiffusion.lean` |
| Remark `rem:s1-randomness` (`954–961`) | `polyHashBits`, `kwiseBer`, `kwiseUnif`, `remark_s1_randomness` | `LimitedIndependence.lean` |
| Definition `def:viable` (`996–998`) | `IsViable`, `isViableTree` | `UpperBoundGlobal.lean`, `UpperBoundLocalPart.lean` |
| Theorem `thm:enough_h_t` (`1009–1017`) | `theorem_isoperimetric_guarantee` (see Note 7) | `Isoperimetric.lean` |
| Theorem `thm:findrv2` (`1023–1026`) | `theorem_findr_v2` (see Note 8) | `UpperBoundAnalysis.lean` |
| Theorem `thm:edgecut:bnd` (`1028–1031`) | `theorem_edge_cut_bound`, `globpart_cut_bound_two_thirds` | `UpperBoundCut.lean` |
| Fact `fact:kwise:chernoff` (`1045–1051`) | `fact_kwise_chernoff` | `LimitedIndependence.lean` |
| Corollary `cor:kwise` (`1055–1060`) | `corollary_kwise_subset_exact`, `corollary_kwise_subset_lower` (see Note 4) | `LimitedIndependence.lean` |
| PRG sampling claim (`1070–1076`) | `claim_prg_sampling` | `LimitedIndependence.lean` |
| Fact `fact:phase-prob` (`1079–1082`) | `fact_phase_prob` | `LimitedIndependence.lean` |
| Proposition `prop:bwise:basic` (`1169–1171`) | `proposition_bwise_basic_repaired` (see Note 5) | `UpperBoundAnalysis.lean` |
| Claim `clm:cutvalbnd` (`1186–1188`) | `claim_cut_val_bound` (see Note 9) | `UpperBoundCut.lean` |
| Claim `clm:newcharging` (`1192–1194`) | `claim_new_charging` | `UpperBoundCut.lean` |
| Subroutines `cluster`, `globpart` (`75–160`) | `cluster`, `globpartPart`, `clusterTree`, `globpartTree`, `ubOracleAlg` (see Note 6) | `TruncatedDiffusion.lean`, `UpperBoundGlobal.lean`, `UpperBoundLocal.lean`, `UpperBoundLocalPart.lean`, `UpperBound.lean` |

Non-vacuity witnesses on concrete intended-domain graphs (`cycleGraph 4` and bounded-degree
Wagner-planar graphs excluding `K_5`) are proved in `nonvacuity_partition_oracle` (`Defs.lean`),
`nonvacuity_cut_partition_oracle` (`LowerBound.lean`), and `nonvacuity_minor_closed_oracle`
(`UpperBound.lean`).

## Formalization Notes

During formalization of `arXiv:2605.23509`, six local statements required minor repairs so that
they hold as stated without breaking any downstream theorem. For each item, the literal compiled
statement is refuted by a public counterexample theorem proved under standard Lean axioms, and
the sharp repair is proved and used downstream in full:

1. **Second inequality in Claim `clm:SRT` (`main.tex:754–758`, `arXiv:2605.23509`)**:
   The claim writes $r_t(r_{t'}(c, w'), w) \le r_a(r_a(c, b), b)$ with $a = \max(t, t')$ and
   $b = \max(w, w')$. Because the hypergraph Ramsey number $r_t(s, w)$ is not monotone in the
   arity $t$ when $s = t$, this second inequality can fail — for instance, at
   $(t, t', c, w, w') = (2, 3, 3, 2, 2)$ one has $r_2(3, 2) = 6$ while $r_3(3, 2) = 3$, giving
   $r_2(r_3(3, 2), 2) = 6 > 3 = r_3(r_3(3, 2), 2)$.
   - Counterexample: `Papers.arxiv_2605_23509.simultaneous_ramsey_max_bound_counterexample`
     (`RamseyCore.lean`).
   - Repair: The first bound $N \le r_t(r_{t'}(c, w'), w)$ holds unconditionally
     (`Papers.arxiv_2605_23509.claim_simultaneous_ramsey`), and shifting the target size to
     $s + (a - t)$ restores arity monotonicity (`Papers.arxiv_2605_23509.hypergraphRamsey_le_shifted`).

2. **Ordered-tuple conclusion in Theorem `thm:finite-ramsey` (`main.tex:789–797`, `arXiv:2605.23509`)**:
   The second bullet states that each $f_i : \mathbb{N}^{k_i} \to [n]$ restricted to ordered
   $k_i$-tuples from $C$ is constant, whereas the proof of `clm:indexv2` (`main.tex:810`) uses
   the intended property that $f_i|_C$ is comparison-based (constant on each order type /
   equality-and-ordering pattern). Indeed, for $k = 2$ and $n = 2$, the comparison function
   $f(x, y) = \mathbf{1}[x < y]$ takes both values $0$ and $1$ on ordered pairs from any subset
   $C$ with $|C| \ge 2$.
   - Counterexample: `Papers.arxiv_2605_23509.finite_ramsey_constant_ordered_counterexample`
     (`Ramsey.lean`).
   - Repair: `Papers.arxiv_2605_23509.theorem_finite_ramsey_comparison` proves the existence of
     a finite $N$ and $C \subseteq [N]$ with $|C| \ge n$ on which every $f_i$ is comparison-based,
     which directly yields `claim_index_bound` (`clm:indexv2`) and the full lower bound
     (`theorem_lower_bound_v2`, `theorem_main_lower_bound`).

3. **Chunk separation threshold in Definition `def:chunk` and Claim `clm:dist-chunk` (`main.tex:832–836, 857–859`, `arXiv:2605.23509`)**:
   Definition `def:chunk` requires chunk vertices to lie at distance at least $q$ from every seed
   vertex, and the proof of `clm:dist-chunk` (`main.tex:864`) asserts that $B_q(m)$ is therefore
   disjoint from $B_q(s)$ for every seed $s$. Since $B_q(m)$ and $B_q(s)$ each have radius $q$,
   distance $q$ allows $B_q(m)$ and $B_q(s)$ to overlap (at distance $\le 2q$), which lets a
   comparison-based canonical tree distinguish two vertices inside a distance-$q$ chunk.
   - Counterexample: `Papers.arxiv_2605_23509.dist_chunk_literal_dist_q_counterexample`
     (`LowerBound.lean`).
   - Repair: Requiring distance $> 2q$ from the augmented seed set in `IsChunk` ensures disjoint
     radius-$q$ balls with identical relative label order (`Papers.arxiv_2605_23509.claim_dist_chunk`)
     while removing at most $(4q + 1)$ vertices per seed, leaving at least $(1 - 1/q^2)n$ chunk
     vertices (`Papers.arxiv_2605_23509.claim_chunk_coverage`) and preserving `thm:lb:v2` and
     `thm:main:v3`.

4. **Lower-bound vs. exact-size hypothesis in Corollary `cor:kwise` (`main.tex:1055–1060`, `arXiv:2605.23509`)**:
   The statement assumes $|F| \ge c n$ while asserting the two-sided deviation bound
   $\bigl||V_h \cap F| - \delta c n\bigr| \le \delta c n / 2$ centered at $\delta c n$ rather than
   $\delta |F|$. When $|F|$ is strictly larger than $c n$ (for example $c = 1/4$, $|F| = n$),
   $|V_h \cap F|$ concentrates around $\delta n = 4 \delta c n$, violating the upper half
   $|V_h \cap F| \le \frac{3}{2} \delta c n$ with high probability.
   - Counterexample: `Papers.arxiv_2605_23509.cor_kwise_literal_ge_counterexample`
     (`LimitedIndependence.lean`).
   - Repair: We prove both the exact-mean two-sided bound centered at $\delta |F|$
     (`Papers.arxiv_2605_23509.corollary_kwise_subset_exact`) and the one-sided lower bound
     $|V_h \cap F| \ge \frac{1}{2} \delta c n$ under $|F| \ge c n$
     (`Papers.arxiv_2605_23509.corollary_kwise_subset_lower`), which suffice for all downstream
     uses in `UpperBoundAnalysis.lean` and `UpperBoundCut.lean`.

5. **Cutoff horizon and empty-graph behavior in Proposition `prop:bwise:basic` (`main.tex:1169–1181`, `arXiv:2605.23509`)**:
   The statement asserts that with probability at least $1 - n^{-b/4}$, some phase
   $1 \le h_c \le h^* = \lceil 2 / \delta \rceil$ satisfies $|F_{h_c}| \le \beta n$. The proof
   only bounds the number of vertices assigned to each phase $V_h$ (not the number actually
   removed from $F_h$), and on an empty graph where each vertex in $V_h$ removes only itself,
   taking $\delta = 1/2$, $\beta = 1/20$, $h^* = \lceil 2/\delta \rceil = 4$, and independent
   $\mathrm{Ber}(1/2)$ phase indicators gives $(1 - \delta)^4 = 1/16 > 1/20 = \beta$, so
   $\Pr[|F_4| > \beta n] \ge 1/80 > 1/n$ for every $n \ge 100$.
   - Counterexample: `Papers.arxiv_2605_23509.prop_bwise_basic_empty_graph_counterexample`
     (`UpperBoundGlobal.lean`).
   - Repair: Taking the slightly longer $O(\delta^{-1} \log(1 / \beta))$ horizon `ubHBar r ε`
     (still `poly_r(1 / ε)`) and tracking actual viability/capture progress yields the repaired
     cutoff guarantee `Papers.arxiv_2605_23509.proposition_bwise_basic_repaired`
     (`UpperBoundAnalysis.lean`), which implies `theorem_findr_v2`, `claim_cut_val_bound`, and
     `theorem_edge_cut_bound`.

6. **Fallback return value of `cluster(v, t, k)` (`main.tex:83, 1227–1236`, `arXiv:2605.23509`)**:
   Line 83 of the `cluster` pseudocode returns the singleton $\{v\}$ when no low-conductance
   level set exists; however, line 1227 assumes every returned cluster satisfies the conductance
   bound $|E(C_v, \overline{C_v})| \le 2 \phi k_h d + d = 4 \phi k_h d^2$ (note that
   $2 \phi k_h d + d > 4 \phi k_h d^2$ whenever $4 \phi k_h d < 1$). On any cycle $C_n$
   ($n \ge 3$, $d = 2$) with $\phi < 1/2$, when no qualifying level set exists (`k = 0`),
   `clusterLiteral` returns $\{v\}$ with $|E(\{v\}, \overline{\{v\}})| = 2 > 2 \phi |\{v\}|$.
   - Counterexample: `Papers.arxiv_2605_23509.globpart_literal_singleton_counterexample`
     (`UpperBoundGlobal.lean`).
   - Repair: Having `cluster` return `∅` when no level set meets the conductance threshold
     (`TruncatedDiffusion.lean`) ensures every nonempty cluster produced during the phases obeys
     the conductance bound $|E(C_v, \overline{C_v})| \le \phi d |C_v|$ while any vertices still
     free after phase $\overline{h}$ (at most $\beta n$ of them with high probability) become
     singletons in `globpartPart`, matching `claim_cut_val_bound`, `theorem_edge_cut_bound`, and
     the full local query-tree oracle `globpartTree` (`UpperBoundLocalPart.lean`,
     `UpperBound.lean`).

Additionally, three parameter/constant adjustments were made in the upper-bound analysis while
preserving the $\mathrm{poly}_r(d/\varepsilon)$ query complexity and
$\mathrm{poly}_r(d/\varepsilon) \cdot \log N$ seed length of `thm:main` and `thm:main:huge-label`:

7. **Threshold and density schedules in Theorem `thm:enough_h_t` (`main.tex:1009–1017`, `arXiv:2605.23509`)**:
   - The paper writes $k \le \rho$, which is a typo for $k \le 1/\rho$ (since $k \ge 1$ is a
     level-set size and $\rho < 1/2$); `Papers.arxiv_2605_23509.theorem_isoperimetric_guarantee`
     (`Isoperimetric.lean`) proves the existence of a power-of-two threshold $k = 2^q$ with
     $q < L_k = \mathrm{isoRhoExp}(r, \beta, \phi)$ and $\rho = 2^{-L_k}$, so $k < 1/\rho$ (and
     $2k \le 1/\rho$).
   - The conductance condition is evaluated directly on `levelSet G d ρ L v (t.1 + 1) k'` rather
     than `levelSet ∪ {v}`, matching `cluster`.
   - Using our self-contained Plotkin–Rao–Smith balanced separator and Huber–Bregman Cheeger sweep
     proof, the vertex, timestep, and intersection density bounds are formalized with explicit
     $r$-dependent schedules $\frac{3 \beta^2}{16 L_k} n$, $\frac{3 \beta}{16 L_k} \ell$, and
     $\frac{\beta^2}{512 J^2} k$ (where $J = \mathrm{isoScaleCount}(r, \beta, \phi)$ and
     $L_k = \mathrm{isoRhoExp}(r, \beta, \phi)$ are $\mathrm{polylog}_r(1/\varepsilon)$), which
     suffice for `theorem_findr_v2` and `theorem_main`.

8. **Failure probability and viable-vertex density in Theorem `thm:findrv2` (`main.tex:1023–1026`, `arXiv:2605.23509`)**:
   - The paper's statement writes "probability at least $1 - \exp(1/\varepsilon)$" (missing a
     minus sign in the exponent, since $1 - \exp(1/\varepsilon) < 0$).
   - `Papers.arxiv_2605_23509.theorem_findr_v2` (`UpperBoundAnalysis.lean`) repairs the success
     probability to $1 - \varepsilon / 24$ (which is positive and suffices for the $2/3$ Markov
     cut bound in `globpart_cut_bound_two_thirds`) and expresses the viable-vertex density in
     $V_h$ as $(\mathrm{ubCv}(r, \varepsilon) / 8) \cdot \delta n$, matching the schedule from
     `theorem_isoperimetric_guarantee`.

9. **Explicit coefficients in Claim `clm:cutvalbnd` (`main.tex:1186–1188`, `arXiv:2605.23509`)**:
   - Using the empty-set fallback for `cluster` (Note 6) and the explicit `ubPhi` / `ubHBar`
     parameter schedule, `Papers.arxiv_2605_23509.claim_cut_val_bound` (`UpperBoundCut.lean`)
     proves
     $$\mathbb{E}[\text{crossingEdgeCount}] \le \frac{\varepsilon}{48} d \sum_h \mathbb{E}\!\left[\sum_{v \in V_h} |C_{h,v} \cap F_h|\right] + \frac{\varepsilon}{12} d n,$$
     using $(\varepsilon / 48) d$ in place of $4096 \phi \beta^{-8} d^2$ and $(\varepsilon / 12) d n = \beta n d$
     (rather than $\beta n d / 2$) after absorbing the low-probability failure events and final
     unassigned singletons.
