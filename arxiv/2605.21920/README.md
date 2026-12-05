# Minimum Sum Set Cover: Structures and Algorithm (`arXiv:2605.21920`)

Lean 4 (`v4.36.0`) formalization of Zhongyi Zhang and Yixin Cao, *Minimum Sum Set Cover: Structures and Algorithm* (`arXiv:2605.21920`), verified under standard Lean axioms. All declarations live in `namespace Papers.arxiv_2605_21920` and are re-exported by [Papers/arxiv-2605.21920.lean](Papers/arxiv_2605_21920/).

## Source & Attribution

- **Title**: *Minimum Sum Set Cover: Structures and Algorithm*
- **Author(s)**: Zhongyi Zhang, Yixin Cao
- **Copyright**: Copyright © 2026 Zhongyi Zhang, Yixin Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21920 (`arXiv:2605.21920`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every theorem, lemma, proposition, observation, and corollary in Sections 1–5 of `main.tex` is formalized under standard Lean axioms (`0` `sorry`, `0` custom axioms). Two boundary/algorithmic discrepancies in the preprint—the strict inequality at `|E(H)| = 2` in Theorem 1.1 and the Step-3 isolated-vertex deletion in `Figure alg:main` (Section 5)—are accompanied by compiling counterexamples and proved repairs (see `## Formalization Notes` below).

The formalization builds directly on canonical upstream libraries rather than duplicating definitions:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsVertexCover`, `SimpleGraph.vertexCoverNum`, `SimpleGraph.IsBipartite` (`Mathlib.Combinatorics.SimpleGraph.VertexCover`, `Mathlib.Combinatorics.SimpleGraph.Bipartite`), `Real.logb`, and `Real.log`.
- **PaperLib**: `Hypergraph`, `V(H)`, `E(H)`, `Hypergraph.HasNonemptyEdges`, `Hypergraph.order`, `Hypergraph.size`, `Hypergraph.maxRank`, `Hypergraph.degree`, `Hypergraph.incEdges`, `SimpleGraph.toHypergraph` (`PaperLib.Combinatorics.Hypergraph.TreeLike`), and `Hypergraph.IsVertexCover`, `Hypergraph.vertexCoverNum` (`PaperLib.Combinatorics.Hypergraph.Transversal`).
- **CSLib**: `Cslib.Algorithms.Lean.TimeM` (`TimeM.bind`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`) for verified running-time bounds on executable algorithms.
- **cslib-frontier**: `Cslib.IsSunflower`, `Cslib.ContainsSunflower`, and `Cslib.containsSunflower_of_forall_card_le` (`CslibFrontier.Foundations.Combinatorics.Sunflower`) for the Sunflower Lemma.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2605_21920/Defs.lean) | Core MSSC definitions (`VertexOrdering`, `deleteVertices`, `tau`, `edgeCoverPos`, `coveredAt`, `effCov`, `prefixSet`, `sumCoverCost`, `minSumCost`, `IsMinSumSetCover`, `coverSize`, `tauPlus`), tail/concatenation orderings, `HypergraphIso`, and `SimpleGraph.toHypergraph` bridges. |
| [UpperBounds.lean](Papers/arxiv_2605_21920/UpperBounds.lean) | Section 2 & Theorem 1.1 (`thm:mssc-rank`): Observation 2.1, Lemmas 2.2–2.3, Proposition 2.4, Corollary 2.5, hypergraph upper bounds, `2K_2` strict-bound boundary witness, and the graph upper bound. |
| [HypergraphLowerBound.lean](Papers/arxiv_2605_21920/HypergraphLowerBound.lean) | Section 3 & Theorem 1.2 (`thm:main-1`): lower-bound hypergraph `lowerBoundHypergraph`, Propositions 3.1–3.2, Lemma 3.3, and `thm_main_1`. |
| [GraphLowerBound/Defs.lean](Papers/arxiv_2605_21920/GraphLowerBound/Defs.lean) | Section 4 setup: `geomSum`, `BVertex`, `BGraph`, Proposition 4.1, disjoint copies `disjointCopies`, Observation 4.2, and `EdgeBijectiveEmbedding`. |
| [GraphLowerBound/Prefix.lean](Papers/arxiv_2605_21920/GraphLowerBound/Prefix.lean) | Lemma 4.7 (`lem:prefix-1`): prefix structure of each copy's subsequence in an optimal ordering of `G_{p, q}`. |
| [GraphLowerBound/Structure.lean](Papers/arxiv_2605_21920/GraphLowerBound/Structure.lean) | Lemma 4.3 (`lem:main`): every copy begins with either `R_q^i` or `L^i`, with `R_q`-copies preceding `L`-copies. |
| [GraphLowerBound/DynamicProgramming.lean](Papers/arxiv_2605_21920/GraphLowerBound/DynamicProgramming.lean) | Base cases, `prefixBlockCost` / `blockChoiceCost`, one-layer DP recurrence, strict submodularity, and monotonicity `disjointCopies_tauPlus_mono_p`. |
| [GraphLowerBound/Asymptotics.lean](Papers/arxiv_2605_21920/GraphLowerBound/Asymptotics.lean) | Lemmas 4.4–4.6 and Theorem 1.3 (`thm:msvc`), with explicit constant `c = 1 / 40` for `n ≥ 7`. |
| [Sunflower.lean](Papers/arxiv_2605_21920/Sunflower.lean) | Decision feasibility `IsFeasibleMSSC`, equivalence with subset-permutation feasibility, Sunflower Lemma (`sunflower_lemma_paper_bound`), core-hitting lemma, and constructive polynomial-time Erdős–Rado finder `findSunflowerM` in `TimeM ℕ`. |
| [FigureAlgCounterexample.lean](Papers/arxiv_2605_21920/FigureAlgCounterexample.lean) | Exact formalization of `Figure alg:main` (`main.tex:885-920`) and 3-uniform counterexample `cexHypergraph` (`figure_alg_main_counterexample`). |
| [MisraGries.lean](Papers/arxiv_2605_21920/MisraGries.lean) | Executable Misra–Gries heavy-hitter routine `misraGriesM` in `TimeM ℕ` with verified correctness and time bound `misraGriesM_spec`. |
| [Algorithm.lean](Papers/arxiv_2605_21920/Algorithm.lean) | List MSSC bridge `isFeasibleMSSC_iff_list`, `heavy_first_vertex`, repaired executable FPT algorithm `msscFPT` (`thm_alg`, `thm_alg_within_paper_bound`), exact rank-1 linear-time solver `msscRankOneM` (`thm_alg_rank_one`), and joint non-vacuity witnesses for Theorems 1.1–1.4. |

## Theorem Correspondence

All declaration names below live in `namespace Papers.arxiv_2605_21920`.

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:mssc-rank`, graph, `:117`) | `thm_mssc_rank_graph` | Faithful |
| Theorem 1.1 (`thm:mssc-rank`, hypergraph, `:118`) | `thm_mssc_rank_hypergraph_le`, `thm_mssc_rank_hypergraph_lt`, `thm_mssc_rank_hypergraph_strict_counterexample` | Repaired at `\|E(H)\| = 2` (see Formalization Notes) |
| Theorem 1.2 (`thm:main-1`, `:129-130`) | `thm_main_1` | Faithful |
| Theorem 1.3 (`thm:msvc`, `:136-138`) | `BGraph_tauPlus_ge_const_tau_log_div_log_log`, `thm_msvc` | Faithful (explicit constant `1 / 40`) |
| Theorem 1.4 (`thm:alg`, `:169-174`) | `msscFPT`, `thm_alg`, `thm_alg_within_paper_bound`, `thm_alg_rank_one` | Repaired executable FPT algorithm (see Formalization Notes) |
| Observation 2.1 (`lem:remaining`, `:212`) | `isMinSumSetCover_tailOrdering` | Faithful |
| Lemma 2.2 (`lem:fix position`, `:221`) | `sumCoverCost_swap_lt`, `effCov_antitone_of_isMinSumSetCover` | Faithful |
| Lemma 2.3 (`lem:initial`, `:238`) | `size_le_tau_mul_effCov_zero`, `div_tau_le_effCov_zero` | Faithful |
| Proposition 2.4 (`lem:bettersort`, `:301`) | `weighted_sum_le_of_prefix_sum_ge`, `weighted_sum_ge_of_prefix_le_suffix_ge`, `weighted_sum_gt_of_prefix_le_suffix_ge_of_ne` | Faithful |
| Corollary 2.5 (`cor:switching`, `:341`) | `weighted_sum_gt_of_prefix_le_suffix_ge_of_ne` (applied via `effCov`) | Faithful |
| Proposition 3.1 (`lem:construction-msc`, `:386`) | `minimal_isVertexCover_lowerBoundHypergraph`, `tau_lowerBoundHypergraph` | Faithful |
| Proposition 3.2 (`lem:a-to-b`, `:412`) | `effCov_and_cost_B_first`, `effCov_and_coverSize_A_before_B`, `sumCoverCost_A_before_B_lt` | Faithful |
| Lemma 3.3 (`lem:construction-mssc`, `:464`) | `isMinSumSetCover_lowerBoundHypergraph_A_before_B` | Faithful |
| Proposition 4.1 (`lem:vertex-cover`, `:559`) | `BGraph_tau`, `BGraph_vertexCover_not_superset_leftSet` | Faithful |
| Observation 4.2 (`lem:subgraph`, `:574`) | `deleteTopLayerIso`, `deleteCopiesPrefixEmbedding`, `EdgeBijectiveEmbedding.tauPlus_eq` | Faithful |
| Lemma 4.3 (`lem:main`, `:589`) | `isMinSumSetCover_disjointCopies_main`, `disjointCopies_opt_prefix_blocks` | Faithful (repaired proof; see Formalization Notes) |
| Lemma 4.4 (`eq:msvc_cost_bound`, `:601`) | `disjointCopies_minSumCost_gt`, `disjointCopies_minSumCost_bounds` | Faithful |
| Lemma 4.5 (`eq:msvc_multiparts`, `:641`) | `disjointCopies_tauPlus_step` | Faithful |
| Lemma 4.6 (`lem:msvc-bound`, `:698`) | `BGraph_tauPlus_lower_bound` | Faithful |
| Lemma 4.7 (`lem:prefix-1`, `:732`) | `isMinSumSetCover_disjointCopies_prefix` | Faithful (repaired proof; see Formalization Notes) |
| Sunflower Lemma (`:874-876`) | `sunflower_lemma_paper_bound`, `exists_mem_core_of_isVertexCover_of_sunflower`, `sunflower_lemma_constructive` | Faithful (bridged to `cslib-frontier` + verified `TimeM` finder) |
| `Figure alg:main` (`:885-920`) | `FigureAlgMainStep`, `FigureAlgMainAccepts`, `figure_alg_main_counterexample` | Counterexample to Step 3 (see Formalization Notes) |
| Non-vacuity witnesses | `witness_thm_mssc_rank_K3`, `witness_thm_main_1`, `witness_thm_msvc`, `witness_thm_alg_K3` | Joint intended-domain witnesses |

## Formalization Notes

### 1. Boundary case `|E(H)| = 2` in Theorem 1.1 (`main.tex:118`, `arXiv:2605.21920`)

In Theorem 1.1 (`thm:mssc-rank`, `main.tex:118`), the hypergraph bound is stated with a strict inequality:
$$\overrightarrow{\tau}(H) < \tau(H) \log_2 |E(H)| \le r(H) \tau(H) \log_2 |V(H)| \quad (\tau(H) \ge 2).$$
When `|E(H)| = 2` and `τ(H) = 2`—for example, the matching `2K_2` consisting of two disjoint edges on four vertices—every minimum sum set cover has size `2`, giving `\overrightarrow{τ}(H) = 2 = τ(H) \log_2 |E(H)|`, so the strict inequality does not hold (the proof at `main.tex:290` uses `(1 - 1/τ)^k · m < 1`, which at `k = τ = m = 2` yields `2 · (1/2)^2 = 1/2 < 1` and therefore gives `\overrightarrow{τ}(H) ≤ 2 = τ \log_2 m`, not `< 2`).

- **Counterexample**: `Papers.arxiv_2605_21920.thm_mssc_rank_hypergraph_strict_counterexample` (in [UpperBounds.lean](Papers/arxiv_2605_21920/UpperBounds.lean)) constructs `H = 2K_2` with `V(H).Finite`, `H.HasNonemptyEdges`, `τ(H) = 2`, `|E(H)| = 2`, `\overrightarrow{τ}(H) = 2`, and proves `¬ ((tauPlus H : ℝ) < (tau H : ℝ) * Real.logb 2 (H.size : ℝ))`.
- **Sharp repair**: `thm_mssc_rank_hypergraph_le` proves the non-strict inequality `\overrightarrow{τ}(H) ≤ τ(H) \log_2 |E(H)| ≤ r(H) τ(H) \log_2 |V(H)|` for all finite hypergraphs with nonempty edges and `τ(H) ≥ 2`, and `thm_mssc_rank_hypergraph_lt` proves the strict inequality `\overrightarrow{τ}(H) < τ(H) \log_2 |E(H)|` for all `|E(H)| ≥ 3` (where `τ = 2` gives `2 \log_2 m > 3` and the sharper bound `tauPlus_le_sub_one_mul_logb_add_one` closes every `τ ≥ 2, m ≥ 3`). The graph bound `thm_mssc_rank_graph` (`\overrightarrow{τ}(G) ≤ 2 τ(G) \log_2 τ(G)`) holds verbatim for all `τ(G) ≥ 2`.

### 2. Section 4 proof clarifications (`main.tex:589-785`, `arXiv:2605.21920`)

All statements in Section 4 (Proposition 4.1, Observation 4.2, Lemmas 4.3–4.7, and Theorem 1.3) hold as stated and are proved unconditionally in `GraphLowerBound/*.lean`, with three proof-level adjustments:

- **Lemma 4.7 (`lem:prefix-1`, `main.tex:755`)**: In the second case (`u <_\sigma v`), swapping a vertex `x ∈ R_q^i` with `u ∈ L^i` when `u <_\sigma x <_\sigma v` can strictly decrease the effective coverage of `L^i`-vertices appearing between `u` and `x`, so Corollary 2.5 does not directly apply as written. In [GraphLowerBound/Prefix.lean](Papers/arxiv_2605_21920/GraphLowerBound/Prefix.lean), we instead shift `x` directly in front of `u` (rotating the interval `[u, x]` by one step) or replace the block via the global prefix-dominance criterion (Proposition 2.4), establishing `isMinSumSetCover_disjointCopies_prefix`.
- **Lemma 4.3 (`lem:main`, `main.tex:785-862`)**: For the two-copy ordering between an `L`-copy and an `R_q`-copy, [GraphLowerBound/Structure.lean](Papers/arxiv_2605_21920/GraphLowerBound/Structure.lean) proves `isMinSumSetCover_disjointCopies_main` directly by block-rotation comparisons using Proposition 2.4 without assuming auxiliary single-swap monotonicity.
- **Monotonicity of `\overrightarrow{τ}(G_{p, q})` in `p` (used in Lemma 4.5, `main.tex:641`)**: [GraphLowerBound/DynamicProgramming.lean](Papers/arxiv_2605_21920/GraphLowerBound/DynamicProgramming.lean) establishes the one-layer DP recurrence (`disjointCopies_succ_dp`) and proves strict submodularity of the block-choice cost (`blockChoiceCost_strict_submodular`), yielding `disjointCopies_tauPlus_mono_p` cleanly.

### 3. Section 5: `Figure alg:main` Step-3 counterexample and repaired FPT algorithm (`main.tex:885-944`, `arXiv:2605.21920`)

In `Figure alg:main` (`main.tex:885-920`), the algorithm maintains a set `S` of chosen vertices and branches on sunflower cores in `H - S`; once `|E(H - S)| ≤ r · r! · (k - |S|)^r`, Step 3 removes all isolated vertices of `H - S` (`V(H - S)` containing no edges of `H - S`), and Steps 4–5 only search for the remaining `k - |S|` vertices among the non-isolated vertices of `H - S`.

However, an optimal MSSC ordering can require a vertex `v ∉ S` that has become isolated in `H - S` because `v` covers many edges *earlier* in the ordering (before vertices of `S`), strictly lowering the total sum-cover cost even though `S` alone already covers all edges incident to `v`.

- **Counterexample to `Figure alg:main`**: `Papers.arxiv_2605_21920.figure_alg_main_counterexample` (in [FigureAlgCounterexample.lean](Papers/arxiv_2605_21920/FigureAlgCounterexample.lean)) constructs a 3-uniform finite hypergraph `cexHypergraph` with `508` edges (`150` edges `{v_0, v_1, a_i}`, `350` edges `{v_0, v_2, b_j}`, `4` edges `{v_1, p_t, q_t}`, and `4` edges `{v_2, c_t, d_t}`), budget `k = 3`, cost bound `w = 550`, and a valid sunflower oracle `cexOracle` satisfying every condition of `Figure alg:main`. The instance is a YES-instance: the ordering `⟨v_0, v_1, v_2⟩` covers `500` edges at position `1`, `4` at position `2`, and `4` at position `3`, achieving total cost `520 ≤ 550`. Yet the valid sunflower branches force `S = {v_1, v_2}`, after which `v_0` becomes isolated in `H - S` and is deleted by Step 3; every remaining ordering of `S` plus any surviving non-isolated vertex has cost `≥ 662 > 550`, so `FigureAlgMainAccepts` rejects.
- **Running-time accounting note (`main.tex:939-942`)**: The Step-4/Step-5 analysis in `main.tex:939-942` bounds the subset enumeration by `(r^2 · r! · (k - 1)^r)^k` (which exceeds `(r k)^{r k}` by `2^k` for `r ∈ {2, 3}` and `(3/2)^k` for `r = 4`) and evaluates Step 5 in `O(k!)` without explicitly accounting for edge-cost evaluation unless edges are compressed onto the candidate set.
- **Repaired executable FPT algorithm (`thm_alg`)**: In [MisraGries.lean](Papers/arxiv_2605_21920/MisraGries.lean) and [Algorithm.lean](Papers/arxiv_2605_21920/Algorithm.lean), we implement and verify an executable FPT algorithm `msscFPT` in `Cslib.Algorithms.Lean.TimeM ℕ` based on the heavy-first-vertex property (`heavy_first_vertex`: in any minimum-cost cover sequence of length `≤ k`, the first vertex covers at least `|E(H)| / k` edges) paired with the streaming Misra–Gries heavy-hitter routine (`misraGriesM` at capacity `r · k`). `thm_alg` proves exact soundness and completeness (`(msscFPT r k w edges).ret = true ↔ IsFeasibleMSSC H k w`) and a verified step bound
  $$(\mathrm{msscFPT}\ r\ k\ w\ \mathrm{edges}).\mathrm{time} \le 10 \cdot r^{k+1} (k+1)! \cdot (|E(H)| + 1),$$
  which is linear in `|E(H)|`, completely independent of `|V(H)|`, and strictly within `40 · (r^{r+k} k^r (|E(H)| + 1) + (r k)^{r k})` whenever `k ≤ r` or `|E(H)| ≤ r^{k-1} k^k` (`thm_alg_within_paper_bound`). For rank `1`, `thm_alg_rank_one` additionally provides an exact `|E(H)| + 1`-step linear-time solver `msscRankOneM`.
