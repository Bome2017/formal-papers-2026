# Hybrid Topology Control: A Dynamic Leader-Based Distributed Edge-Addition and Deletion Mechanism (`arXiv:2603.13529`)

Lean 4 formalization of the mathematical theory, state-estimation bounds, cost/risk scoring, greedy topology reconfiguration algorithm, and Brandes dynamic eccentricity updates from Kunal Garg and Xi Yu, *"Hybrid topology control: a dynamic leader-based distributed edge-addition and deletion mechanism"* (`arXiv:2603.13529v1`, submitted 2026-03-13, updated 2026-03-17).

## Formalization Notes

Reference source: `IROS_main.tex` (`arXiv:2603.13529v1`, submitted 2026-03-13, updated 2026-03-17).

### 1. Theorem 1 Disturbance Error Bound Display (Section 4.2, line 416)

- **Compiled statement**: Theorem 1 (lines 413–417) states that under uniform disturbance bound $\|d(t, x)\| \le d_M$ ($d_M \ge 0$), initial condition $\phi_{i,0}(0) = \phi_{i,d}(0) = x_{i,r}(0)$, and Assumption 1 ($\lambda > 1/2$), the deviation $e_d(t) := \|\phi_{i,0}(t) - \phi_{i,d}(t)\|$ satisfies
  $$e_d(t) \le \frac{\sqrt{2}}{2\lambda - 1} d_M^2 \bigl(1 - e^{-(\lambda - \frac{1}{2})t}\bigr) \quad \forall t \ge 0.$$
- **Note**: For $0 < d_M < 1$, the quadratic factor $d_M^2$ underestimates the true linear scaling in $d_M$. On the 1-dimensional linear system $\dot{x} = -x + d$ ($\lambda = 1 > 1/2$, $x_r \equiv 0$, $x(0) = 0$) with constant disturbance $d(t, x) = d_M = 1/10$ at $t = 1$, all hypotheses of Assumption 1 and Theorem 1 hold, yet
  $$e_d(1) = \frac{1}{10}(1 - e^{-1}) > \frac{\sqrt{2}}{2(1) - 1}\left(\frac{1}{10}\right)^2\bigl(1 - e^{-1/2}\bigr).$$
  The proof's conclusion at line 445 and eq. (5) at line 455 give the intended bound $\sqrt{\frac{2(1 - e^{-(\lambda - \frac{1}{2})t})}{2\lambda - 1}}\,d_M$. In addition, Assumption 1 (line 401) states the quadratic contraction inequality along the nominal trajectory $\phi_{i,0}$, whereas the proof of Theorem 1 (line 424) applies it to both $\phi_{i,0}$ and the disturbed trajectory $\phi_{i,d}$; `Papers.arxiv_2603_13529.error_bound_le` therefore makes both contraction hypotheses (`IsExpStablePolicy F x_r φ₀ lam` and `IsExpStablePolicy F x_r φd lam`) explicit, while `Papers.arxiv_2603_13529.IsContractingAlongRef` provides a uniform contraction condition implying both.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2603_13529.erratum_thm1_square_dM_counterexample` in [`PositionEstimation.lean`](Papers/arxiv_2603_13529/PositionEstimation.lean).
  - Amended theorem: `Papers.arxiv_2603_13529.error_bound_le` in [`PositionEstimation.lean`](Papers/arxiv_2603_13529/PositionEstimation.lean).

### 2. Eccentricity Recomputation Criterion Under Edge Deletion (Section 4.6, lines 697–698)

- **Compiled statement**: Section 4.6 ("New central node selection", lines 697–698) states that after deleting an edge $e$, *"only vertices $u$ for which at least one farthest vertex is affected by the removal of $e$ require further processing. For each such vertex $u$, the updated eccentricity $e_{\mathcal{G}'}(u)$ can be computed by recomputing single-source shortest paths from $u$ in $\mathcal{G}'$, while all other eccentricities remain unchanged."*
- **Note**: The claim that $e_{\mathcal{G}\setminus\{e\}}(u) = e_{\mathcal{G}}(u)$ whenever every pre-deletion farthest vertex from $u$ has unchanged distance does not hold as stated. A vertex $v$ that is not farthest from $u$ ($d_{\mathcal{G}}(u, v) < e_{\mathcal{G}}(u)$) can have every shortest $u$--$v$ path traverse $e$, causing $d_{\mathcal{G}\setminus\{e\}}(u, v) > e_{\mathcal{G}}(u)$ and strictly increasing $e_{\mathcal{G}\setminus\{e\}}(u)$ even while all pre-deletion farthest vertices keep their original distances.
- **Concrete counterexample**: On the connected $4$-cycle $C_4 = (\{0, 1, 2, 3\}, \{\{0,1\}, \{1,2\}, \{2,3\}, \{3,0\}\})$ with base vertex $u = 0$ and deleted edge $e = \{0, 3\}$:
  1. $e_{C_4}(0) = 2$, and $v = 2$ is the unique farthest vertex from $0$ in $C_4$.
  2. In $C_4 \setminus \{\{0, 3\}\} \cong P_4$, the graph remains connected and the unique farthest vertex $v = 2$ retains $d_{P_4}(0, 2) = 2 = d_{C_4}(0, 2)$.
  3. However, $d_{P_4}(0, 3) = 3 > 2$, so $e_{P_4}(0) = 3 \ne 2 = e_{C_4}(0)$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2603_13529.erratum_farthest_unaffected_eccent_counterexample` and `Papers.arxiv_2603_13529.erratum_cycleGraph_four_affected_nonfarthest` in [`CentralNodeSelection.lean`](Papers/arxiv_2603_13529/CentralNodeSelection.lean).
  - Amended criterion: `Papers.arxiv_2603_13529.eccent_deleteEdges_singleton_eq_of_forall_affected_le` in [`CentralNodeSelection.lean`](Papers/arxiv_2603_13529/CentralNodeSelection.lean) (and the full equivalence `SimpleGraph.eccent_deleteEdges_singleton_eq_iff` in [`PaperLib/Combinatorics/SimpleGraph/BrandesBetweenness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/BrandesBetweenness.lean)).

### 3. Explicit Formalization Conventions

Several routine mathematical conventions left implicit in the preprint are stated explicitly in Lean signatures:
- **Section 2 ([`Preliminaries.lean`](Papers/arxiv_2603_13529/Preliminaries.lean))**: Line 266 swaps the symbols $\lceil \cdot \rceil$ and $\lfloor \cdot \rfloor$ in prose, while line 289 uses $\lceil D(\mathcal{G})/2 \rceil$ with its standard mathematical ceiling meaning; the formalization uses the standard ceiling `Nat.ceil` and `(G.diam + 1) / 2`. Indexing the second smallest Laplacian eigenvalue $\lambda_2(L(G))$ requires at least two vertices (`[Nontrivial V]` / `2 ≤ N`).
- **Section 3 ([`DynamicsAndCosts.lean`](Papers/arxiv_2603_13529/DynamicsAndCosts.lean), [`ProblemFormulation.lean`](Papers/arxiv_2603_13529/ProblemFormulation.lean))**: In eq. (3) (lines 325–330), the condition $\rho_m R \le R$ (implied by $R \ge 0$ and $\rho_m \le 1$) is made explicit in `edgeCost_lt_top_iff` and `totalGraphCost_lt_top_iff`. The missing closing parenthesis in $\mathbb{I}[\lambda_2(L(\mathcal{E}(t)) > 0]$ (line 349) is formalized as the spectral connectivity indicator on `[Nontrivial V]`. In Problem 1 (lines 361–371), `IsProblem1FeasibleAt` makes loop-freeness of $\mathcal{E}_f$ (`Disjoint E_f Sym2.diagSet`) and connectivity of $\mathcal{G}'(t)$ (commented out in line 366 of the LaTeX, implied by finite diameter and cost) explicit.
- **Sections 4.4–4.6 ([`CostAndDecision.lean`](Papers/arxiv_2603_13529/CostAndDecision.lean), [`CentralNodeSelection.lean`](Papers/arxiv_2603_13529/CentralNodeSelection.lean))**: In Algorithm 1, finite diameter bound `τD ≠ ⊤` ensures connectivity of `G.deleteEdges E_d`, and `hybridTopologyControl_solves_problem1` makes explicit the cost-upper-bound and zero-cost new-edge hypotheses needed for Problem 1 feasibility. In `CentralNodeSelection.lean`, `[Finite V]`, `G.Connected`, and `(G.deleteEdges E_d).Reachable u v` guard against Mathlib's `ENat.toNat ⊤ = 0` truncation and `dist = 0` default on disconnected pairs.

## Source & Attribution

- **Title**: *Hybrid topology control: a dynamic leader-based distributed edge-addition and deletion mechanism*
- **Author(s)**: Kunal Garg, Xi Yu
- **Copyright**: Copyright © 2026 Kunal Garg, Xi Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.13529 (`arXiv:2603.13529v1`, submitted 2026-03-13, updated 2026-03-17); arXiv `math.OC`, `cs.MA`, `cs.SY`, `eess.SY` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical definitions, assumptions, theorems, algorithm invariants, and discrepancy repairs in Sections 2–4 of `IROS_main.tex`:
  - **Section 2 (`Preliminaries`)**: Combinatorial Laplacian $L = \mathcal{D} - \mathcal{A}$, Mesbahi–Egerstedt spectral connectivity $0 < \lambda_2(L(G)) \iff G\text{ connected}$, eccentricity, diameter, radius, Diestel sandwich $\mathrm{rad}(G) \le D(G) \le 2\,\mathrm{rad}(G)$, and central node existence.
  - **Section 3 (`Problem formulation`)**: Closed-loop robot dynamics $\dot{x}_i = F(x_i) + d(t, x_i)$, $R$-disk communication graph, pairwise edge maintenance cost $c_{ij}$, total network cost $c_T(G)$, reconfigured graph $(G \setminus E_d) \cup E_f$, and instantaneous / global-in-time Problem 1 feasibility.
  - **Sections 4.1–4.2 (`Communication protocol` & `Position estimation`)**: Propagation delay $\delta T = d/v + \delta T_l$, latest-timestamp selection $t_i^l = \max_{k \in \mathcal{N}_l} t_i^k$, Assumption 1 exponential contraction, amended Theorem 1 disturbance error bound $\epsilon_{\delta t} = \sqrt{\frac{2(1 - e^{-(\lambda - 1/2)\delta t})}{2\lambda - 1}}\,d_M$ (together with an explicit 1D counterexample to the $d_M^2$ display typo at line 416), and 1-hop / multi-hop / connectivity-refined position uncertainty sets.
  - **Sections 4.3–4.4 (`Cost estimation` & `Decision-making`)**: Estimated distance sets $D_{ij}^l(t)$, 1D Lebesgue volume risk score $P_{ij}^>(\alpha)$, upper-bound edge cost $c_{ij}^l(\rho_m, t)$, confidence score $P_{ij}^<[\rho_M]$, and Algorithm 1 (`algoPartA`, `hybridTopologyControl_solves_problem1`) proving connectivity, diameter, and Problem 1 feasibility preservation.
  - **Sections 4.5–4.6 (`Decision implementation` & `New central node selection`)**: Confirmation round-trip delay bound $2\,\mathrm{rad}(G)\,\delta T$, Brandes shortest-path edge-traversal decomposition and edge-dependency test, repaired eccentricity stability criterion (together with a connected $C_4$ counterexample to farthest-only eccentricity updates at line 697), and post-reconfiguration central node re-election.
  - **Empirical simulations boundary**: Section 5 (`Simulation results`, lines 707–887) reports numerical Monte Carlo runtime and cumulative-cost experiments rather than mathematical theorems and is outside the theorem formalization scope.

## Module Map

- [`Papers/arxiv_2603_13529.lean`](Papers/arxiv_2603_13529/): Root umbrella importing all six paper modules.
- [`Papers/arxiv_2603_13529/Preliminaries.lean`](Papers/arxiv_2603_13529/Preliminaries.lean): Section 2 graph Laplacians, spectral connectivity, eccentricity, diameter, radius, and central nodes.
- [`Papers/arxiv_2603_13529/DynamicsAndCosts.lean`](Papers/arxiv_2603_13529/DynamicsAndCosts.lean): Section 3.1–3.2 closed-loop ODE trajectories, communication neighborhoods, and maintenance costs.
- [`Papers/arxiv_2603_13529/ProblemFormulation.lean`](Papers/arxiv_2603_13529/ProblemFormulation.lean): Section 3.3 topology reconfiguration and Problem 1 feasibility predicates and geometric witnesses.
- [`Papers/arxiv_2603_13529/PositionEstimation.lean`](Papers/arxiv_2603_13529/PositionEstimation.lean): Sections 4.1–4.2 broadcast timestamp protocol, Theorem 1 disturbance error bound, line 416 counterexample, and 1-hop / multi-hop position uncertainty regions.
- [`Papers/arxiv_2603_13529/CostAndDecision.lean`](Papers/arxiv_2603_13529/CostAndDecision.lean): Sections 4.3–4.4 risk/confidence scores and Algorithm 1 invariants and Problem 1 feasibility theorems.
- [`Papers/arxiv_2603_13529/CentralNodeSelection.lean`](Papers/arxiv_2603_13529/CentralNodeSelection.lean): Sections 4.5–4.6 confirmation delay bound, Brandes dynamic shortest-path updates, line 697 counterexample, and central node re-election.
- [`PaperLib/Combinatorics/SimpleGraph/BrandesBetweenness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/BrandesBetweenness.lean): Reusable Brandes shortest-walk counting, edge-traversal product decomposition, and single-edge deletion distance/eccentricity stability on `SimpleGraph`.

See `## Formalization Notes` for detailed formalization notes and statement discrepancies resolved during verification.
