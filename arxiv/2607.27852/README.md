# Strong Structural Controllability of Matrix-Weighted Networks (`arXiv:2607.27852v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified in `0729djhf.tex` (`arXiv:2607.27852v1`, Lanhao Zhao, *On the Strong Structural Controllability of Matrix-Weighted Networks*) during formalization, together with their sharp amended statements and compiling counterexamples in [ExamplesAndErrata.lean](Papers/arxiv_2607_27852/ExamplesAndErrata.lean).

### 1. Layer-Specific Squeeze Theorem (`Theorem 3`, `0729djhf.tex:179-183`)

- **Compiled statement**: `Theorem 3` assumes only that the internal state dynamics are driven by $d$ mutually orthogonal basis layers $\mathcal{D} = \{1, \dots, d\}$ and claims $\sum_{m \in \mathcal{D}} |\pi_{\mathrm{LDP}}^{(m)}| \le \dim(\mathcal{W}') \le |\pi_{jm}| \times d$.
- **Note**: Orthogonality in the Frobenius inner product on $\mathbb{R}^{d \times d}$ (used throughout the paper, e.g. $B_1 = I_2$ and $B_2 = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ in `Example 3`, `0729djhf.tex:413`) does not prevent distinct layers from coupling state directions or cancelling across layers; likewise, signed scalar weights can cancel along parallel paths of equal length.
- **Counterexample (`ExamplesAndErrata.lean`)**: On a 2-node network ($v_1$ leader, $v_2$ follower, $d = 2$, $A = 0$) with Frobenius-orthogonal basis matrices $B_1 = \mathrm{diag}(1, 1)$ and $B_2 = \mathrm{diag}(1, -1)$ ($\langle B_1, B_2 \rangle_F = 0$) and nonzero layer weights $w_{21}^{(1)} = w_{21}^{(2)} = 1$, the resulting block weight is $\mathcal{A}_{21} = B_1 + B_2 = \mathrm{diag}(2, 0)$. Each layer subgraph has $|\pi_{\mathrm{LDP}}^{(1)}| = |\pi_{\mathrm{LDP}}^{(2)}| = 2$ (sum $4$), whereas the controllable subspace has dimension $3 < 4$.
- **Amended formalization**: `squeeze_theorem_sscs` in [SqueezeAndBasis.lean](Papers/arxiv_2607_27852/SqueezeAndBasis.lean) assumes orthonormal rank-one eigenspace decoupling $\mathcal{A}_{ij} = \sum_m w_{ij}^{(m)} v_m v_m^T$ with $A v_m = \lambda_m v_m$ and nonnegative layer weights $w_{ij}^{(m)} \ge 0$ supported on $D_m$.

### 2. BFS Shortcut Criterion (`Algorithm 1` Step 4, `0729djhf.tex:268-276`, `480`)

- **Compiled statement**: Step 4 of `Algorithm 1` (multi-layer WL refinement) computes unweighted BFS shortest-path levels $l(v)$ from $V_L$ in $G = (V, E)$ and collects directed edges $(u, v) \in E$ satisfying $l(v) > l(u) + 1$ into $E_{\mathrm{short}}$ (and `Example 5`, `0729djhf.tex:480`, asserts that $(v_1, v_4)$ satisfies $l(v_4) = 2 > l(v_1) + 1 = 1$ in a graph containing the edge $(v_1, v_4)$).
- **Note**: For shortest-path distances $l(v)$ from $V_L$ in $G$, every directed edge $(u, v) \in E$ with $u$ reachable satisfies the triangle inequality $l(v) \le l(u) + 1$. Consequently, the literal condition $l(v) > l(u) + 1$ is never satisfied and always outputs $E_{\mathrm{short}} = \emptyset$.
- **Counterexample (`ExamplesAndErrata.lean`)**: On the 4-node graph $V = \{v_1, v_2, v_3, v_4\}$ with $V_L = \{v_1\}$ and $E = \{(v_1, v_2), (v_2, v_3), (v_3, v_4), (v_1, v_4)\}$, BFS from $v_1$ assigns $l(v_4) = 1 \le l(v_1) + 1$, so the Step 4 filter yields $\emptyset$.
- **Amended formalization**: [DiscoveryAndObservability.lean](Papers/arxiv_2607_27852/DiscoveryAndObservability.lean) proves both `wlStep4Shortcuts_eq_empty` (for the literal BFS condition) and two repaired shortcut characterizations: edge-deletion distance increase (`IsShortcutEdge`) and backbone-relative distance jump (`backboneShortcuts`).

### 3. Dual Equitable Partition Condition (`Theorem 8`, `0729djhf.tex:310-313`)

- **Compiled statement**: `Theorem 8` states that constructing an equitable partition $\pi_{\mathrm{dual}}$ on the transposed adjacency structure $\mathcal{A}^T$ bounds the strong structural observable subspace dimension by $|\pi_{\mathrm{dual}}| \times d$.
- **Note**: In the closed-loop system matrix $L = (I_n \otimes A) - L_{\mathrm{orig}}$, the diagonal block at vertex $r$ is $A - d_r^{\mathrm{in}}$, where $d_r^{\mathrm{in}} = \sum_t \mathcal{A}_{rt}$ is the in-degree of $r$ in $G$. Equitability of $\pi_{\mathrm{dual}}$ with respect to $\mathcal{A}^T$ equalizes out-degree sums $\sum_{t \in V_j} \mathcal{A}_{tr}^T$ across each cell $V_i$, which does not equalize the diagonal terms $(d_r^{\mathrm{in}})^T$ in $L^T$ unless $d_r^{\mathrm{in}}$ is also constant on each cell of $\pi_{\mathrm{dual}}$.
- **Counterexample (`ExamplesAndErrata.lean`)**: On the 3-node directed network $V = \{v_1, v_2, v_3\}$ ($d = 1$, $A = 0$, sensor at $v_3$) with unit-weight directed edges $v_1 \to v_3$, $v_2 \to v_3$, and $v_3 \to v_1$, the partition $\pi_{\mathrm{dual}} = \{\{v_1, v_2\}, \{v_3\}\}$ ($|\pi_{\mathrm{dual}}| = 2$) is equitable for $\mathcal{A}^T$, yet $d_1^{\mathrm{in}} = 1 \ne 0 = d_2^{\mathrm{in}}$; hence $L^T P_{\pi_{\mathrm{dual}}}$ does not factor through $P_{\pi_{\mathrm{dual}}}$ and $\mathrm{rank}\,\mathcal{O}(L, M^T) = 3 > 2$.
- **Amended formalization**: `exists_quotientMatrix_systemMatrix_transpose` and `observabilityRank_le_of_dual_equitable` in [DiscoveryAndObservability.lean](Papers/arxiv_2607_27852/DiscoveryAndObservability.lean) include the sharp cellwise in-degree constancy hypothesis `∀ r s, π r = π s → G.inDegree r = G.inDegree s` (which holds in `Example 1`).

### 4. Lossless WL Color Count in Example 5 (`Example 5`, `0729djhf.tex:472-478`)

- **Compiled statement**: `Example 5` (`0729djhf.tex:472-478`) applies `Algorithm 1` to the 4-node, 5-edge graph with directed edges $(v_1, v_2), (v_1, v_3), (v_2, v_3), (v_1, v_4), (v_3, v_4)$ and claims that at $t = 1$ the hash collapses $v_2$ and $v_3$ ($c_2^{(1)} = c_3^{(1)} = 3$), yielding $|C^{(1)}| = |C^{(2)}| = 3$.
- **Note**: Under lossless multi-layer WL refinement (`wlColorIter`), $v_2$ has one incoming edge $(v_1, v_2)$ whereas $v_3$ has two incoming edges $(v_1, v_3)$ and $(v_2, v_3)$. Because their incoming neighbor multisets have different cardinalities ($1$ vs. $2$), lossless WL refinement separates all $4$ vertices at $t = 1$.
- **Formalization (`ExamplesAndErrata.lean`)**: `ex5_wlClassCount_one` and `ex5_wlClassCount_two` prove `wlClassCount {0} ex5Digraph ex5Pat 1 = 4` and `wlClassCount {0} ex5Digraph ex5Pat 2 = 4`, with stabilization at $T = 1$ (`ex5_wlStabilized_one`).

## Source & Attribution

- **Title**: *On the Strong Structural Controllability of Matrix-Weighted Networks*
- **Author(s)**: Lanhao Zhao
- **Copyright**: Copyright © 2026 Lanhao Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27852 (`arXiv:2607.27852v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, algorithmic convergence claims, and numerical examples in `0729djhf.tex` (`arXiv:2607.27852v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Higher-order matrix-weighted network dynamics & equitable partitions** (`Definitions 1–2`, `Lemmas 1–2`, `Theorems 1–2`): closed-loop dynamics $\dot{x} = Lx + My$ with $L = (I_n \otimes A) - L_{\mathrm{orig}}$, quotient matrix intertwining $L P_\pi = P_\pi L_\pi$, upper bound $\dim(\mathcal{W}') \le |\pi_{jm}| d$ on the strong structural controllable subspace (SSCS), and layered evaluation over matrix space bases $\mathcal{B} = \{B_1, \dots, B_{d^2}\}$.
- **Layer-specific distance partitions & Squeeze Theorem** (`Definition 3`, `Theorem 3`): shortest-path layer partitions $\pi_{\mathrm{LDP}}^{(m)}$, tightness comparison $|\mu|\,|\pi_{\mathrm{DP}}| \le \sum_m |\pi_{\mathrm{LDP}}^{(m)}|$, and the sharp decoupled squeeze inequality $\sum_{m \in \mu} |\pi_{\mathrm{LDP}}^{(m)}| \le \dim(\mathcal{W}') \le |\pi_{jm}| d$.
- **Optimal basis selection & generic rank** (`Definition 4`, `Theorems 4–5`): characterization of optimal projection vectors $\bm{p}_m \in \mathrm{Null}(H^T)$ via $\mathrm{rank}(H) < d^2$ for $H = [S_\pi \mid W_{\mathrm{short}}]$, symbolic pattern matrices $\bar{H}(\lambda)$ over `MvPolynomial`, universal/Lebesgue-a.e. existence when $\mathrm{g\text{-}rank}(\bar{H}) < d^2$, and Lebesgue-nullity of rank-drop loci when $\mathrm{g\text{-}rank}(\bar{H}) = d^2$.
- **Multi-layer Weisfeiler–Lehman refinement & observability duality** (`Algorithm 1`, `Definition 5`, `Lemma 3`, `Theorems 6–8`): lossless multi-layer WL color refinement converging in $\le |V| - 1$ steps to the unique coarsest structural equitable partition refining $\{V_L, V \setminus V_L\}$, invariant uncontrollable orthogonal complements $(\mathcal{W}')^\perp$, Kalman controllability–observability transpose duality, and strong structural observability bounds.
- **Numerical benchmarks & formalization notes counterexamples** (`Examples 1–5`): explicit formal verification of all five worked examples on the 8-node and 4-node topologies together with compiling counterexamples for the three source discrepancies documented in `## Formalization Notes`.

## Module Map

- [Papers/arxiv-2607.27852.lean](Papers/arxiv_2607_27852/): root umbrella module exporting the formalization.
- [NetworkDynamics.lean](Papers/arxiv_2607_27852/NetworkDynamics.lean): `MatrixWeightedNetwork`, `IsMatrixEquitable`, `charMatrix`, `sscsSubspace`, `sscsMinDim`, `Lemma 1`–`Lemma 2`, `Theorem 1`–`Theorem 2`.
- [SqueezeAndBasis.lean](Papers/arxiv_2607_27852/SqueezeAndBasis.lean): `ldpDist`, `ldpCell`, `ldpPartitionCard`, `Definition 3`, `Theorem 3`, `intersectionMatrix`, `Theorem 4`, `genericRank`, `Definition 4`, `Theorem 5`.
- [DiscoveryAndObservability.lean](Papers/arxiv_2607_27852/DiscoveryAndObservability.lean): `wlSameColor`, `WLColor`, `wlQuotient`, `Algorithm 1`, `Theorem 6`, `Definition 5`, `Theorem 7`, `Lemma 3`, `Theorem 8`.
- [ExamplesAndErrata.lean](Papers/arxiv_2607_27852/ExamplesAndErrata.lean): `Examples 1`–`5` and compiling counterexamples for `Theorem 3`, `Algorithm 1` Step 4, and `Theorem 8`.
- `## Formalization Notes`: formalization notes on mathematical discrepancies in `arXiv:2607.27852v1`.
