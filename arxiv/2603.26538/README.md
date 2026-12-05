# Finding Minimal Clusters in st-DAGs

Lean 4 formalization of Ulrich Vogl and Markus Siegle, *Finding Minimal Clusters in st-DAGs* (`arXiv:2603.26538`).

All 10 definitions, 4 lemmas, 5 algorithms, Theorem 1 (`thm:complexity`), and the Appendix A summation identity (`eq:bigcomplex`) from the compiled paper (`main.tex`) are formalized with zero `sorry`s and verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 2's standing non-redundancy hypothesis (`main.tex:142`) and nontriviality (`s ≠ t`) are stated explicitly on Lemmas 3–4 and Theorem 1, and Algorithm 1 (`findAllMSPs`) includes opposite-border twin guards ensuring exactness (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Finding Minimal Clusters in st-DAGs*
- **Author(s)**: Ulrich Vogl, Markus Siegle
- **Copyright**: Copyright © 2026 Ulrich Vogl, Markus Siegle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26538 (`arXiv:2603.26538`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Mathlib.Combinatorics.Digraph.Basic`: `Digraph` for directed graphs (`StDAG.digraph`, `StDAG.mspDigraph`).
- `Cslib.Foundations.Relation.Defs`: `Relation.Acyclic` for DAG acyclicity (`StDAG.acyclic`, `StDAG.mspDigraph_acyclic`).
- `Cslib.Algorithms.Lean.TimeM`: `TimeM` and `TimeM.tick` for operation-counted execution of Algorithms 2–5.
- `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort`: `Cslib.Algorithms.Lean.DFS.IsTopologicalOrder`, `topologicalSort`, and `isTopologicalOrder_topologicalSort_iff` for topological ordering of finite acyclic digraphs.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_26538.lean` | Umbrella module re-exporting all submodules. |
| `Papers/arxiv_2603_26538/Defs.lean` | Definitions 1–10: `StDAG`, paths, non-redundancy, twins, serial/parallel reductions, clusters, syncpoints (FSP/FHSP/BHSP/11SP/MSP/SSP), MSP precedence, and `mspDigraph`. |
| `Papers/arxiv_2603_26538/Syncpoints.lean` | Lemmas 1–4 (`lemma_clust_SP`, `lemma_maxsp`, `lemma_sp_front_end`, `lemma_msp_dag_stDAG`) and the MSP count bound `N < k · n²` (`mspCount_lt_width_mul_sq`). |
| `Papers/arxiv_2603_26538/FindMSPs.lean` | Algorithm 1 (`findAllMSPsLiteral`, guarded repair `findAllMSPs`) and exact characterization (`mem_findAllMSPs_iff_isMSP`). |
| `Papers/arxiv_2603_26538/VertexPaths.lean` | Appendix A Equation (3) (`eq_bigcomplex_identity`), topological-sort bridge, and Algorithm 5 (`computeAllVertexPathsTimed`) with completeness, path-count bounds, and `O(N · 2^N)` runtime bound. |
| `Papers/arxiv_2603_26538/Algorithms.lean` | Algorithms 2–4 (`findAllMinClustersTimed`, `clusterCheckTimed`, `closedCheckTimed`), soundness/completeness results, and Theorem 1 (`theorem_complexity`, `theorem_complexity_bigO`). |
| `Papers/arxiv_2603_26538/Witnesses.lean` | Concrete non-degenerate finite witnesses (`seriesParallelDiamondStDAG`, `fig1StDAG`, `nonDisjointMSPsStDAG`) and compiling counterexamples (`oneVertexStDAG`, `redundantThreeVertexStDAG`, `alg1CounterexampleStDAG`). |

## Statement Mapping

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`def:DAG`, L127–130) | `Papers.arxiv_2603_26538.StDAG` |
| Definition 2 (`def:path`, L134–140) | `Papers.arxiv_2603_26538.StDAG.IsEdgePath`, `IsEdgePathBetween`, `IsStPath`, `IsRedundantEdge`, `IsNonRedundant` |
| Definition 3 (`def:twins`, L145–148) | `Papers.arxiv_2603_26538.StDAG.IsInTwins`, `IsOutTwins` |
| Definition 4 (`def:serpar`, L150–157) | `Papers.arxiv_2603_26538.StDAG.IsSerialPair`, `IsParallelSet`, `serialReduceDigraph`, `parallelReduceDigraph`, `IsSeriesParallel` |
| Definition 5 (`def:subgraph`, L160–165) | `Papers.arxiv_2603_26538.StDAG.Subgraph`, `inducedSubgraph`, `entrySet`, `exitSet` |
| Definition 6 (`def:cluster`, L167–170) | `Papers.arxiv_2603_26538.StDAG.IsCluster`, `IsCluster.four_le_card`, `IsComplexCluster`, `IsMinimalCluster` |
| Definition 7 (`def:syncpoint`, L192–202) | `Papers.arxiv_2603_26538.StDAG.startVerts`, `endVerts`, `IsCompleteEdgeBlock`, `SyncCondA`, `SyncCondB`, `IsFSP`, `IsFHSP`, `IsBHSP`, `IsSyncpoint` |
| Lemma 1 (`lem:clust_SP`, L206–209) | `Papers.arxiv_2603_26538.StDAG.lemma_clust_SP` |
| Definition 8 (L215–217) | `Papers.arxiv_2603_26538.StDAG.Is11SP`, `IsMSP`, `IsSSP` |
| Lemma 2 (`lem:maxsp`, L219–222) | `Papers.arxiv_2603_26538.StDAG.lemma_maxsp` |
| Lemma 3 (`lem:sp_front_end`, L228–231) | `Papers.arxiv_2603_26538.StDAG.lemma_sp_front_end` |
| Algorithm 1 (`alg:findMSPs`, L271–306) | `Papers.arxiv_2603_26538.StDAG.findAllMSPsLiteral`, `findAllMSPs`, `mem_findAllMSPs_iff_isMSP` |
| Definition 9 (`def:sp_prec`, L313–328) | `Papers.arxiv_2603_26538.StDAG.mspPrecedes`, `mspImmPrecedes` |
| Definition 10 (`def:msp_dag`, L338–341) | `Papers.arxiv_2603_26538.StDAG.MSP`, `mspFinset`, `mspDigraph` |
| Lemma 4 (L345–347) | `Papers.arxiv_2603_26538.StDAG.mspStDAG`, `lemma_msp_dag_stDAG` |
| Algorithm 2 (`alg:findallminclust`, L417–446) | `Papers.arxiv_2603_26538.StDAG.findAllMinClustersTimed`, `findAllMinClustersTimed_sound` |
| Algorithm 3 (`alg:clustercheck`, L459–498) | `Papers.arxiv_2603_26538.StDAG.clusterCheckTimed`, `clusterCheckTimed_sound`, `clusterCheckTimed_time_le` |
| Algorithm 4 (`alg:closedcheck`, L500–521) | `Papers.arxiv_2603_26538.StDAG.closedCheckTimed`, `closedCheckTimed_sound`, `closedCheckTimed_complete`, `closedCheckTimed_time_le` |
| Theorem 1 (`thm:complexity`, L655–665) | `Papers.arxiv_2603_26538.StDAG.theorem_complexity`, `theorem_complexity_bigO` |
| Algorithm 5 (`alg:computeallvpaths`, L1073–1096) | `Papers.arxiv_2603_26538.computeAllVertexPathsTimed`, `mem_computeAllVertexPaths_iff`, `length_allNontrivialVertexPaths_le`, `computeAllVertexPathsTimed_time_le` |
| Appendix A Equation (3) (`eq:bigcomplex`, L1106–1111) | `Papers.arxiv_2603_26538.vertexPathInnerSum_eq`, `eq_bigcomplex_identity`, `vertexPathWorstCaseOps_le` |

## Formalization Notes

1. **Nontriviality (`s ≠ t`) and non-redundancy in Lemmas 3 and 4 (`main.tex:132, 142, 228–231, 345–347`, `arXiv:2603.26538`):**
   - Section 2 (`main.tex:132`) explicitly allows the degenerate 1-vertex st-DAG (`s = t`, `E = ∅`), whereas Definition 7 (`main.tex:194`) requires syncpoints to be nonempty edge sets. On the 1-vertex st-DAG (`Papers.arxiv_2603_26538.oneVertexStDAG`), `sourceOutEdges` and `targetInEdges` are empty and `V^M` is empty, so neither is an FSP and `G^M` has no source or target MSP; this is formally verified in `Papers.arxiv_2603_26538.oneVertexStDAG_not_sourceFSP`.
   - Lemma 3 also depends on Section 2's standing non-redundancy assumption (`main.tex:142`): on the 3-vertex st-DAG with redundant edge `(0, 2)` (`Papers.arxiv_2603_26538.redundantThreeVertexStDAG`), `s ≠ t` holds yet neither `sourceOutEdges` nor `targetInEdges` is an FSP; this is formally verified in `Papers.arxiv_2603_26538.redundantThreeVertexStDAG_not_sourceFSP`.
   - Accordingly, `lemma_sp_front_end`, `mspStDAG`, `lemma_msp_dag_stDAG`, `mspCount_lt_width_mul_sq`, and `theorem_complexity` explicitly carry `(hnr : G.IsNonRedundant)` and `(hst : G.s ≠ G.t)`.

2. **Opposite-border maximality guard in Algorithm 1 (`alg:findMSPs`, `main.tex:271–306`, `arXiv:2603.26538`):**
   - In the literal pseudocode of Algorithm 1 (`findAllMSPsLiteral`), the `else` branch of the in-twin loop (`main.tex:296–298`) outputs `inEdgesOf S` as a "maximum FHSP" whenever `P = Pred(S)` fails the FSP condition `out-degree(v) = |S|`. However, if `P` is itself an out-twin class with common successor set strictly larger than `S`, then `inEdgesOf S` is a proper subsyncpoint (`IsSSP`) of the BHSP `outEdgesOf P` (and symmetrically in the out-twin loop at `main.tex:284–286`).
   - `Papers.arxiv_2603_26538.alg1Counterexample_literal_emits_ssp` constructs an explicit 8-vertex non-redundant st-DAG (`alg1CounterexampleStDAG`) on which `X = {1, 2} × {4, 5}` is emitted by `findAllMSPsLiteral` despite being a proper subsyncpoint of `Y = {1, 2} × {4, 5, 6}`.
   - Adding the opposite-border guards `¬ G.IsInTwins (endVerts X)` (BHSP branch) and `¬ G.IsOutTwins (startVerts X)` (FHSP branch) gives the repaired algorithm `Papers.arxiv_2603_26538.StDAG.findAllMSPs`, proved both sound and complete in `Papers.arxiv_2603_26538.StDAG.mem_findAllMSPs_iff_isMSP`.

3. **Minor typographical and proof-step remarks (no impact on main statements):**
   - In Algorithm 4 (`ClosedCheck`, `main.tex:514`), `NonExits := Vertices \ Yset` is intended as `VertexSet \ Yset` (symmetric to `NonEntries := VertexSet \ Xset` on line 509); `closedCheckTimed` uses `betweenVerts Xset Yset \ Yset` and is verified sound and complete (`closedCheckTimed_sound`, `closedCheckTimed_complete`).
   - In the proof of Theorem 1 (`main.tex:697`), the worst-case count of forward-backward iterations across the outer loop of `ClusterCheck` is stated as `2k - 1` steps; in Algorithm 3's literal loop, `k` single-element components can each take 2 iterations (`2k` iterations total), which remains `O(k)` and preserves the `O(k · n² · 2^N)` bound in `theorem_complexity`.
   - In `main.tex:709`, `2^N - (n + 2)` is a typographical slip for `2^N - (N + 2)` (matching `length_allNontrivialVertexPaths_le`, which proves at most `2^N - (N + 1)` nontrivial paths in `G^M`).
   - In Appendix A (`main.tex:1101`), `l ≥ k` is a typographical slip for `l > k` (a DAG has no self-loops, and line 1103 uses `n - k` successors as reflected in `vertexPathWorstCaseOps` and `eq_bigcomplex_identity`).
