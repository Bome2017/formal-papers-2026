# Recoverable Robust Representatives Selection Under Interval Continuous Budgeted Uncertainty

Lean 4 formalization of *Recoverable robust representatives selection problem under interval continuous budgeted uncertainty* by Marcel Jackiewicz, Adam Kasperski, and Pawel Zielinski (`arXiv:2608.15836`).

## Source & Attribution

- **Title**: *Recoverable robust representatives selection problem under interval continuous budgeted uncertainty*
- **Author(s)**: Marcel Jackiewicz, Adam Kasperski, Pawel Zielinski
- **Copyright**: Copyright © 2026 Marcel Jackiewicz, Adam Kasperski, Pawel Zielinski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15836 (`arXiv:2608.15836`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All structural theorems and arithmetic algorithms are formalized over an arbitrary ordered field `[Field K] [LinearOrder K] [IsStrictOrderedRing K]` (instantiating simultaneously to `ℝ` and `ℚ`). Binary multi-tape Turing-machine polynomial-time complexity is additionally certified over `ℚ` using `Turing.MultiTapeTM.ComputableInPolyTime`.

| Paper Reference (`main.tex`) | Description | Lean Declaration (`Papers.arxiv_2608_15836.*`) |
| --- | --- | --- |
| Section 1 (`main.tex:96–115`) | Neighborhood reductions ($N_k^I$, $N_k^E$, $N_k^S$ to $\mathbb{X}(\mathbf{x}, r)$) | `inclusionNeighborhood_eq`, `exclusionNeighborhood_eq`, `symmDiffNeighborhood_eq` |
| Section 2 (`main.tex:153–169`) | Ghouila-Houri total unimodularity and exact LP relaxation of the incremental problem | `incrementalConstraintMatrix_isTotallyUnimodular`, `incremental_relaxation_eq` |
| Section 2 (`main.tex:170–195`) | Minimax interchange, inner strong duality, and MIP reformulation | `inner_max_eq_dual_min`, `adversarial_eq_minimax_and_lp`, `rrrs_eq_mip_min` |
| Lemma 1 (`\label{lrank}`, `main.tex:214–228`) | Rank Lemma characterization of positive variables and tight linear system | `lemma_rank` |
| Observation 1 (`\label{obsbeta}`, `main.tex:259–263`) | At most one group has all positive variables fixed to $\beta$ | `obs_at_most_one_all_fixed` |
| Lemma 2 (`\label{lemvar}`, `main.tex:239–247`) | Vertex characterization of $y_{ij}$ and $\beta$, plus $O(n^2 m)$ candidate set $\mathcal{B}$ | `lemma_vertex_characterization`, `betaCandidates_length_le`, `vertex_beta_mem_betaCandidates` |
| Section 4 (`main.tex:364–395`) | Local subproblem reduction to continuous knapsack and $O(m^2)$ sliding-window sweep | `subproblem_eq_knapsack`, `groupArcCost_spec`, `computeGroupArcCostsTime_spec`, `computeGroupArcCostsTime_time_le` |
| Section 4 (`main.tex:397–421`) | Layered digraph $G^\beta$ (`Cslib.LayeredDigraph`) with $O(n^3 m)$ nodes and $O(n^3 m^2)$ arcs | `layeredDigraph`, `layer_card_le`, `total_vertices_card_le`, `out_degree_le`, `total_arcs_card_le` |
| Lemma 3 (`\label{lsp}`, `main.tex:424–427`) | Layered-graph shortest-path equivalence (see Formalization Notes below) | `lsp_of_path`, `lsp_of_vertex`, `lsp_iff_exists_beta` |
| Theorem 1 (`main.tex:442–450`) | Exact $O(n^5 m^3)$ strongly polynomial algorithm across all three neighborhoods | `solveRRRSTime_optimal`, `solveRRRSTime_time_le`, `theorem_strongly_poly_rrrs` |
| Theorem 1 (Turing-machine bit complexity) | Multi-tape TM `ComputableInPolyTime` + exact optimality over binary-encoded `ℚ` and `k : ℕ` | `solveRRRSFlat_computableInPolyTime`, `solveRRRSFlat_optimal`, `theorem_strongly_poly_rrrs_turing` |
| Section 5 (`main.tex:452–476`) | Unbounded-deviation MIP/LP reformulation ($\Delta_{ij} = \infty$) | `unboundedAdversarial_eq_lp`, `unboundedRRRS_eq_mip_min` |
| Lemma 4 (`\label{lemvaru}`, `main.tex:478–486`) | Unbounded vertex characterization with $\ell^\beta = \lfloor 1/\beta \rfloor$ and $O(n^2 \underline{m})$ candidate set | `lemma_unbounded_vertex_characterization`, `unboundedBetaCandidates_length_le`, `unbounded_vertex_beta_mem_candidates` |
| Section 5 (`main.tex:564–569`) | Unbounded layered digraph ($O(n^3)$ vertices/arcs, out-degree $\le 3$) and $O(n^5 \underline{m})$ DP | `unboundedLayeredDigraph`, `utotal_vertices_card_le`, `utotal_arcs_card_le`, `ulsp_iff_exists_beta`, `solveUnboundedRRRSTime_optimal`, `solveUnboundedDPTime_time_le`, `solveUnboundedRRRSTime_time_le` |
| Non-vacuity witness | Concrete non-degenerate rational instance verifying joint executability and optimality | `nonvacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2608.15836`, two statements in `main.tex` were found to require minor mathematical refinements while preserving Theorem 1 and all downstream results in full:

1. **Symmetric-difference neighborhood threshold (`main.tex:113`, `arXiv:2608.15836`)**:
   Section 1 states that the element-symmetric difference neighborhood (allowing $\mathbf{x}$ and $\mathbf{y}$ to differ in at most $k$ items, i.e. $|\mathbf{x} \triangle \mathbf{y}| \le k$) equals $\mathbb{X}(\mathbf{x}, r)$ with $r = n - 2k$. Because every feasible representative selection has cardinality $|\mathbf{x}| = |\mathbf{y}| = n$, swapping one group changes two entries of the binary indicator vector, so $|\mathbf{x} \triangle \mathbf{y}| = 2(n - \mathbf{x}^\top \mathbf{y})$. Thus $|\mathbf{x} \triangle \mathbf{y}| \le k$ is equivalent to $\mathbf{x}^\top \mathbf{y} \ge n - \lfloor k/2 \rfloor$, not $n - 2k$.
   - Counterexample witness: `Papers.arxiv_2608_15836.symmDiffNeighborhood_ne_sub_two_mul_counterexample` ($n = 2$, $m_i = 2$, $k = 1$, where $n - 2k = 0$ permits differing in $4 > 1$ items).
   - Repaired reduction: `Papers.arxiv_2608_15836.symmDiffNeighborhood_eq` ($r = n - \lfloor k/2 \rfloor$), used throughout `theorem_strongly_poly_rrrs` and `theorem_strongly_poly_rrrs_turing`.

2. **Fixed-$\beta$ direction of Lemma 3 (`\label{lsp}`, `main.tex:424–427`, `arXiv:2608.15836`)**:
   Lemma 3 states that for a fixed $\beta$, there exists a feasible solution to the MIP with total cost at most $c^\beta + \beta\Gamma$ if and only if there exists an $s$-$t$ path in $G^\beta$ with cost at most $c^\beta$. The backward direction $(\Leftarrow)$ holds unconditionally (`Papers.arxiv_2608_15836.lsp_of_path`), and the forward direction $(\Rightarrow)$ holds for every vertex solution of the adversarial LP (`Papers.arxiv_2608_15836.lsp_of_vertex`). However, the literal fixed-$\beta$ $(\Rightarrow)$ statement does not hold for arbitrary non-vertex feasible solutions, even when $\beta \in \mathcal{B}$: the proof invokes Lemma 2 on an arbitrary feasible point $(\mathbf{x}, \mathbf{y}, \boldsymbol{\alpha})$ with fixed $\beta$, whereas an optimal solution at a fixed $\beta$ can lie strictly between candidate values $\{0, \beta, 1 - \ell\beta\}$ when that $\beta$ is suboptimal overall.
   - Counterexample witness: `Papers.arxiv_2608_15836.lsp_fixed_beta_counterexample` ($n = 4$, $m_i = 2$, $r = 1$, $\Gamma = 1$, $\beta = 1/4 \in \mathcal{B}$, with a feasible point of objective at most $5 + \beta\Gamma$ while every $s$-$t$ path in $G^{1/4}$ has cost strictly greater than $5$).
   - Sharp repairs: `Papers.arxiv_2608_15836.lsp_of_path` (unconditional $(\Leftarrow)$), `Papers.arxiv_2608_15836.lsp_of_vertex` (vertex $(\Rightarrow)$), and `Papers.arxiv_2608_15836.lsp_iff_exists_beta` (exact global equivalence across $\beta \in \mathcal{B}$), which cleanly establish Theorem 1 without modifying the algorithm.

## Module Overview & Upstream Dependencies

- **`Papers/arxiv_2608_15836/Defs.lean`** — Problem formulation, neighborhoods, uncertainty sets, MIP/LP polyhedra (`TauCeti.polyhedron`), and semantic API.
- **`Papers/arxiv_2608_15836/Integrality.lean`** — Total unimodularity via Ghouila-Houri (`Matrix.IsTotallyUnimodular.iff_ghouila_houri`) and LP relaxation integrality.
- **`Papers/arxiv_2608_15836/Reformulation.lean`** — Strong LP duality, minimax interchange, and MIP reformulations (bounded and unbounded).
- **`Papers/arxiv_2608_15836/AdversarialRank.lean`** — Lemma 1 (`lemma_rank`) and Observation 1 (`obs_at_most_one_all_fixed`).
- **`Papers/arxiv_2608_15836/Adversarial.lean`** — Lemma 2 (`lemma_vertex_characterization`) and discrete candidate set `betaCandidates`.
- **`Papers/arxiv_2608_15836/Knapsack.lean`** — Greedy continuous knapsack, two-pointer prefix sweep, and sorting primitives in `Cslib.Algorithms.Lean.TimeM ℕ`.
- **`Papers/arxiv_2608_15836/Subproblem.lean`** — Local group subproblems and $O(m^2)$ arc-cost table computation.
- **`Papers/arxiv_2608_15836/LayeredGraph.lean`** — Layered digraph `layeredDigraph` (`Cslib.LayeredDigraph`), size bounds, Lemma 3 repairs, and fixed-$\beta$ counterexample.
- **`Papers/arxiv_2608_15836/Algorithm.lean`** — $O(n^5 m^3)$ backward DP solver, Theorem 1 (`theorem_strongly_poly_rrrs`), and `nonvacuity_witness`.
- **`Papers/arxiv_2608_15836/UnboundedLemma.lean`** — Lemma 4 (`lemma_unbounded_vertex_characterization`) and $O(n^2 \underline{m})$ candidate set.
- **`Papers/arxiv_2608_15836/UnboundedGraph.lean`** — Unbounded layered digraph (`Cslib.LayeredDigraph`), $O(n^3)$ size bounds, and path equivalence.
- **`Papers/arxiv_2608_15836/Unbounded.lean`** — $O(n^5 \underline{m})$ backward DP algorithm for unbounded second-stage deviations.
- **`Papers/arxiv_2608_15836/PolyTimeEnc.lean`** — Binary encoding `FlatRRRS`, common-denominator bit-length bounds, and `ComputableInPolyTime` sorting and greedy knapsack (`CslibFrontier`).
- **`Papers/arxiv_2608_15836/PolyTimeBase.lean`** — List-based exact DP solver `solveRRRSFlat` and proof of `ComputableInPolyTime` in binary encoding length.
- **`Papers/arxiv_2608_15836/PolyTime.lean`** — Exact optimality of `solveRRRSFlat` and Theorem 1 Turing-machine certification (`theorem_strongly_poly_rrrs_turing`) across all three neighborhoods.
- **`Papers/arxiv_2608_15836.lean`** — Package umbrella re-exporting all 15 submodules.

### Upstream Reuse
- **`Mathlib`**: Ordered fields, linear algebra, convex extreme points, `Matrix.IsTotallyUnimodular`, finite sums, and list permutations.
- **`TauCeti`**: `TauCeti.polyhedron` and polyhedral vertex/duality infrastructure.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (cost-instrumented monadic algorithms) and `Cslib.LayeredDigraph` (layered directed graphs and shortest-path structure).
- **`CslibFrontier`**: `Turing.MultiTapeTM.ComputableInPolyTime`, binary encodings (`encRat`, `encNat`, `encIntBin`, `encUnary`, `encList`, `encPair`, `encOption`), and bounded-length fold/iterate composition theorems.
