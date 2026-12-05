# Space-Efficient Hierholzer for Undirected Graphs (`arXiv:2608.19081`)

Lean 4 (`v4.36.0`) formalization of:

> Elena Grigorescu, Ziad Ismaili Alaoui, Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, and
> Sebastian Wild, *Space-Efficient Hierholzer for Undirected Graphs*, `arXiv:2608.19081` (2026).

Every theorem, lemma, algorithm phase, and non-degenerate witness in `main.tex` is formally verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations isolated in `namespace Papers.arxiv_2608_19081` and bridged to canonical `PaperLib` / `Mathlib` / `TauCeti` multigraph carriers (`Graph`, `Graph.Walk.IsEulerianCircuit`, `Graph.Walk.IsEulerianTrail`, `Graph.HasEulerianCircuit`, `Graph.IsForest`).

## Source & Attribution

- **Title**: *Space-Efficient Hierholzer for Undirected Graphs*
- **Author(s)**: Elena Grigorescu, Ziad Ismaili Alaoui, Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild
- **Copyright**: Copyright © 2026 Elena Grigorescu, Ziad Ismaili Alaoui, Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19081 (`arXiv:2608.19081`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & Source Correspondence

All declarations below live in `namespace Papers.arxiv_2608_19081` and are re-exported by `Papers/arxiv_2608_19081.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 1, Main Theorem (`L146–148`, proved Section 3 `L378–483`) | `hierholzerTourMachine`, `main_theorem` | Read-only, append-only Word-RAM streaming machine outputting an Eulerian tour of any `n ≥ 2` undirected Eulerian multigraph (unsorted adjacency arrays, no edge IDs, parallel edges & self-loops) in `≤ 460 * m` steps and `≤ 100 * n` words, lifting to a canonical `Graph.Walk.IsEulerianCircuit`. |
| Section 2, Preliminaries & Multigraph Model (`L340–358`) | `AdjArrayGraph`, `AdjArrayGraph.toGraph`, `AdjArrayGraph.sum_degree_eq_two_mul_numEdges`, `AdjArrayGraph.isEulerianMultigraph_iff_hasEulerianCircuit`, `IsSkeleton`, `IsEulerianTourStream.exists_toGraph_circuit`, `StepMachine` | Read-only unsorted adjacency-array multigraphs (self-loops stored once and counted twice in degree), canonical bridge to `PaperLib` `Graph`, Handshake Lemma, Euler characterization, skeleton predicate, and first-order Word-RAM model. |
| Section 2, Multigraph Subtraction (`L360–366`) | `reorderRow`, `diffRow`, `diffGraph`, `reorderMachine`, `reorderMachine_executesWithin` | Frequency-table subsequence reordering with automatic zero-reset and two-pointer streaming of `G - H` in `O(m + n + |E(H)|)` steps and `O(n + |E(H)|)` words. |
| Section 2, Forest Lemma (`L368–376`) | `IsForestEdges`, `IsForestEdges.toGraph_isForest`, `forestLemmaEdges_spec`, `forestLemmaMachine`, `forest_lemma_machine`, `forest_lemma`, `sparseForestMachine` | Read-only DFS + postorder parity pass finding a forest `F ⊆ G` (verified via `Graph.IsForest`) with `G - F` even in `≤ 20 * m` steps and `≤ 18 * n` words (plus in-memory `sparseForestMachine` for sparse edge lists). |
| Section 3.1, Setup Phase & Eq. (1) Invariant (`L386–422`) | `firstVisitSplitMachine`, `SetupInvariant`, `setupPhaseMachine`, `setupPhaseMachine_executesWithin` | Computes spanning tree `T`, Forest-Lemma forest `F ⊆ G - T`, Eulerian skeleton `S` of `T + F` (`|S| ≤ 2n`), first-visit ordering `(order, rank, W)`, and reordered subsequence `S_sub` in `≤ 52n + 10m + 19` steps and `≤ 28n + 19` words. |
| Section 3.2, Naive Single-Vertex Implementation (`L425–442`) | `naive_phase_step`, `circuit_touches_batch` | Single-vertex step partitioning `F_{k-1} + N_k` into `F_k` and an even graph whose component circuits all touch `v_k` and rotate to circuits rooted at `v_k`. |
| Section 3.3, Linear-Time Batched Virtual-Edge Implementation (`L444–483`) | `compressMult`, `expandEdge`, `batchScanMachine`, `weightedForestSplitMachine`, `hierholzerMachine`, `batchAnchorEmitMachine`, `batchStepMachine`, `mainPhaseMachine`, `mainPhaseMachine_executesWithin` | Batches vertices until `≥ n` distinct edges are gathered, compresses parallel edges/self-loops into `≤ 2` odd-weight virtual edges, splits `F_{i-1} + batch` into `(F_j, H_even)`, decomposes `H_even` via linear-time iterative Hierholzer, anchors circuits into rank buckets, and streams expanded edges interleaved with `W_k` in `≤ 259m + 127n` steps and `≤ 85n + 25` words. |
| Section 4, Extension to Open Eulerian Walks (`L150`, `L494`) | `openTrailExtractMachine`, `openSetupPhaseMachine`, `hierholzerOpenWalkMachine`, `eulerian_walk_extension` | Adds a dummy edge between the two odd-degree vertices `src ≠ dst`, extracts a spanning skeleton walk `src → dst`, and streams an open Eulerian walk in `≤ 685 * m` steps and `≤ 105 * n` words, lifting to `Graph.Walk.IsEulerianTrail`. |
| Figure 1 & Joint Non-Vacuity Witnesses (`L156–239`) | `figureOneGraph`, `figureOneGraph_isEulerianMultigraph`, `loopedFigureOneGraph`, `loopedFigureOneGraph_isEulerianMultigraph`, `openWalkWitnessGraph`, `openWalkWitnessGraph_spec` | Concrete unsorted adjacency-array witnesses: the 4-vertex, 15-edge multigraph of Figure 1; a 16-edge variant with parallel edges and a self-loop; and a 4-vertex, 6-edge connected multigraph with exact odd-degree vertices `0` and `3`. |

## Module Overview

- `Papers/arxiv_2608_19081/Defs.lean`: `AdjArrayGraph`, canonical `PaperLib` `Graph` bridge, walk streams, prefix-free word encodings, and `StepMachine` semantics (`comp`, `loopUnit`, `carry`, `preMap`, `postMap`).
- `Papers/arxiv_2608_19081/Subtraction.lean`: Section 2 multigraph subtraction (`reorderMachine`, `diffGraph`) and `IsForestEdges` (bridged to `Graph.IsForest`).
- `Papers/arxiv_2608_19081/ForestCore.lean`, `ForestMachine.lean`, `SparseForestMachine.lean`: Section 2 Forest Lemma (pure correctness, read-only streaming machine on `G - H`, and in-memory sparse variant).
- `Papers/arxiv_2608_19081/WeightedEdges.lean`, `SparseHierholzer.lean`, `HierholzerProps.lean`, `FirstVisitSplit.lean`: Section 3.3 virtual-edge compression/expansion, linear-time iterative Hierholzer decomposition (`hierholzerMachine`), connected single-circuit theorem, Section 4 open-trail extraction, and Section 3.1 first-visit segmentation.
- `Papers/arxiv_2608_19081/SetupHelpers.lean`, `SetupPhase.lean`: Section 3.1 Setup Phase (`setupPhaseMachine`) and Section 4 open-walk Setup Phase (`openSetupPhaseMachine`).
- `Papers/arxiv_2608_19081/BatchScan.lean`, `WeightedSplit.lean`, `BatchEmit.lean`, `MainPhase.lean`: Section 3.2 naive step, Section 3.3 batched scanning, weighted forest splitting, rank-bucket anchoring and on-the-fly streaming emission, and full Main Phase loop (`mainPhaseMachine`).
- `Papers/arxiv_2608_19081/Algorithm.lean`: End-to-end machines (`hierholzerTourMachine`, `hierholzerOpenWalkMachine`), headline theorems (`forest_lemma`, `main_theorem`, `eulerian_walk_extension`), and unconditional non-degenerate witnesses.
- `Papers/arxiv_2608_19081.lean`: Root export module re-exporting all submodules.

## Computational Model & Upstream Carriers

- **Canonical Graph Carriers**: Imports `PaperLib.Combinatorics.Graph.{Biadjacency,Eulerian,Tree}` (and transitively `TauCeti.Combinatorics.Graph.*` and `Mathlib.Combinatorics.Graph.*`) to ground every multigraph, vertex degree, forest, Eulerian trail, and Eulerian circuit directly on `Graph α β`, `Graph.IsForest`, `Graph.Walk.IsEulerianTrail`, and `Graph.Walk.IsEulerianCircuit`.
- **First-Order Word-RAM Semantics**: Every algorithm phase is formalized as a `StepMachine n In Out` issuing at most one read-only `InputQuery n` (`.none`, `.adjLen v`, or `.adjEntry v idx`) per step, emitting at most one oriented edge `Option (Fin n × Fin n)` to an unreadable append-only output stream per step, and accounting for all working memory via an explicit injective word serialization `encode : State → List ℕ` (`wordSize s := (encode s).length`).
- **Indexing & Constants**: Vertices are indexed over `Fin n` (`0`-based) rather than `1..n`; all asymptotic `O(m)` time and `O(n)` word bounds are proved with explicit universal constants (`20`/`18` for `forest_lemma`, `460`/`100` for `main_theorem`, `685`/`105` for `eulerian_walk_extension`).
