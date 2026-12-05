# On Leader Selection for Strong Structural Controllability in Matrix-Weighted Networks (`arXiv:2607.28168`)

Lean 4 formalization of Lanhao Zhao, *On Leader Selection for Strong Structural Controllability in Matrix-Weighted Networks* (`arXiv:2607.28168`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the formalization of Lanhao Zhao, *On Leader Selection for Strong Structural Controllability in Matrix-Weighted Networks* (`0730ldzxz.tex`, `arXiv:2607.28168`), two theorem statements in Sections III.B and IV were found to require additional structural hypotheses in general matrix-weighted networks, and a degenerate unit-weight point was noted in Section V.C. All counterexamples and adjusted formulations below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Cross-Layer Coupling via Internal Dynamics in Lemma 2 and Theorem 1 (Section III.B)

- **Source location**: `0730ldzxz.tex`, Lemma 2 (`Basis Disconnection Trapping`, lines 150–155) and Theorem 1 (`Strict Reachability Condition`, lines 167–172).
- **Note**: Lemma 2 asserts that if a node $v_k \in V$ has no directed path from any leader in $V_L$ within a single basis-layer subgraph $G_m = (V, E_m)$, then $\dim(\mathcal{W}') < nd$, and Theorem 1 concludes that $V_L$ must intersect every structural source component (`SSC-m`) of every layer $G_m$. In higher-order dynamics $\bar{L} = (I_n \otimes A) - L$, however, off-diagonal entries of the internal dynamics matrix $A \in \mathbb{R}^{d \times d}$ couple different internal coordinates at the same node. Thus, an input signal entering layer $G_1$ can propagate into coordinate $2$ through $A$ even when layer $G_2$ has no edges at all.
- **Counterexample (`Bottlenecks.lean`)**: `Papers.arxiv_2607_28168.exists_unreachable_layer_yet_full_sscs` constructs $n = 2$ nodes, $d = 2$, $A = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$, diagonal orthogonal basis $B_1 = E_{11}$, $B_2 = E_{22}$, single edge $\mathcal{A}_{21} = B_1$, and leader set $V_L = \{0\}$. In layer $G_2$, node $1$ has no directed path from $V_L$ and $\{1\}$ is an unseeded `SSC-2`, yet every same-layer-support realization $G'$ has $\dim(\mathcal{W}_{w'}) = 4 = nd$ and full controllability.
- **Adjusted formulations (`Bottlenecks.lean`)**:
  1. `Papers.arxiv_2607_28168.union_digraph_reachable_of_controllable`: For arbitrary $A \in \mathbb{R}^{d \times d}$ ($d > 0$), controllability requires every vertex to be reachable from $V_L$ in the union support digraph $G = (V, E)$ and every structural source component of $G$ to intersect $V_L$.
  2. `Papers.arxiv_2607_28168.basis_disconnection_trapping_of_scalar_dynamics` and `Papers.arxiv_2607_28168.strict_reachability_condition_of_scalar_dynamics`: Under scalar internal dynamics $A = c I_d$ and coordinate-aligned basis matrices, coordinate layers decouple and both Lemma 2 and Theorem 1 hold verbatim.

### 2. Rank Deficiency of Diagonal Blocks $A - d_i$ in Theorem 5 (Section IV)

- **Source location**: `0730ldzxz.tex`, Theorem 5 (`Immunity to Structural Dilation`, lines 336–343).
- **Note**: Theorem 5 states that executing Phase I and any Phase II algorithm (driving $|\pi| = n$) establishes a strictly sufficient condition for full strong structural controllability, arguing from the generic non-vanishing of the diagonal blocks $\bar{L}_{ii} = A - d_i \neq 0_{d \times d}$. Even when every $d \times d$ block $A - d_i$ is nonzero, an individual block $A - d_i$ can be singular (rank $< d$), creating a zero row in the $nd \times nd$ matrix $\bar{L}$ and an unobservable left eigenvector.
- **Counterexample (`Bottlenecks.lean`)**: `Papers.arxiv_2607_28168.exists_phase1_phase2_yet_not_sscs` constructs $n = 2$, $d = 2$, $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$, $\mathcal{A}_{21} = E_{11}$, and $V_L = \{0\}$. Here $V_L$ covers the unique structural source component of every non-empty layer (Phase I), $\pi = \{\{0\}, \{1\}\}$ is a generalized equitable partition with $|\pi| = 2 = n$ trivial cells (Phase II), and $A - d_i \neq 0$ for both $i \in \{0, 1\}$, yet row $(1, 1)$ of $\bar{L}$ and $M$ vanishes identically, so $\dim(\mathcal{W}_w) \le 3 < 4$ and the network is not strongly structurally controllable.
- **Adjusted formulation (`Bottlenecks.lean`)**: `Papers.arxiv_2607_28168.isControllable_stateMatrix_iff_pbh` and `Papers.arxiv_2607_28168.isStronglyStructurallyControllable_iff_pbh` characterize exact controllability and strong structural controllability via the Popov–Belevitch–Hautus (PBH) spectral condition: no nonzero complex left eigenvector of $\bar{L}(w)$ may vanish across all leader vertices and internal coordinates.

### 3. Degenerate Unit-Weight Point in Topology C (Section V.C)

- **Source location**: `0730ldzxz.tex`, Section V.C (`Topology C: Asymmetric Cascaded Grid`, lines 455–460).
- **Note**: For Topology C with $V_L = \{0, 1\}$ (1-based $\{1, 2\}$), the equitable partition has $8$ singleton cells ($|\pi| \cdot d = 16 = nd$), and full strong structural controllability holds for generic same-support realizations (verified on `topologyCGenericGraph` in `Examples.lean`, `topologyCGeneric_isControllable`). At the specific unit-weight point where every active edge carries scalar weight $1$ (`topologyCGraph`), the diagonal blocks $A - d_2$ and $A - d_3$ coincide with $A - I_2$ and share the left eigenvector $(1, 1)$ at $\lambda = -2$, yielding a non-controllable realization (`topologyCGraph_not_isControllable_unit`).

## Source & Attribution

- **Title**: *On Leader Selection for Strong Structural Controllability in Matrix-Weighted Networks*
- **Author(s)**: Lanhao Zhao
- **Copyright**: Copyright © 2026 Lanhao Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28168 (`arXiv:2607.28168`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, algorithms, theorems, and numerical topologies in `0730ldzxz.tex` (`arXiv:2607.28168`) are formalized under standard Lean axioms:

- **Sections II & III.B (`Defs.lean`)**: Matrix-weighted directed graphs (`MatrixWeightedGraph`), structural support digraphs, generalized block in-degrees and block Laplacians, higher-order state evolution matrices $\bar{L} = (I_n \otimes A) - L$, leader input matrices $M$, controllable subspaces $\mathcal{W}_w$, strong structural controllability (`IsStronglyStructurallyControllable`) and minimum SSCS dimension $\mathcal{W}' = nd$, partition characteristic matrices $P_\pi$ with $\mathrm{rank}(P_\pi) \le |\pi|\cdot d$, matrix-space basis decompositions, layer-specific digraphs $G_m$, and structural source components (`SSC-m`).
- **Sections III.A, III.B & IV (`Bottlenecks.lean`)**:
  - *Topological symmetry bottleneck (Section III.A)*: Generalized equitable partitions (`IsGenEquitablePartition`), quotient state matrix intertwining $\bar{L} P_\pi = P_\pi \bar{L}_\pi$, invariant subspace trapping $\mathcal{W}_w \subseteq \mathrm{im}(P_\pi)$, and dimension upper bounds $\dim(\mathcal{W}_w) \le |\pi|\cdot d$ and $\mathcal{W}' \le |\pi|\cdot d$ (Lemma 1).
  - *Layer-specific reachability & Phase I (Section III.B–III.C)*: Explicit counterexample showing that under general non-scalar internal dynamics $A$, an unseeded `SSC-m` in a single basis layer $G_m$ need not prevent full strong structural controllability (`exists_unreachable_layer_yet_full_sscs`), paired with two adjusted formulations: union-digraph reachability for arbitrary $A$ (`union_digraph_reachable_of_controllable`) and exact layer disconnection trapping / `SSC-m` necessity under scalar internal dynamics $A = c I_d$ (`basis_disconnection_trapping_of_scalar_dynamics`, `strict_reachability_condition_of_scalar_dynamics`), together with Phase I root leader selection (`phase1RootSet`, `phase1RootSet_intersects_ssc`).
  - *Structural dilation immunity & PBH criterion (Section IV)*: Explicit counterexample showing that Phase I root coverage, singleton-cell separation $|\pi| = n$, and nonzero diagonal blocks $A - d_i \neq 0$ do not imply full strong structural controllability when $A - d_i$ has rank deficiency (`exists_phase1_phase2_yet_not_sscs`), paired with the exact Popov–Belevitch–Hautus characterization (`isControllable_stateMatrix_iff_pbh`, `isStronglyStructurallyControllable_iff_pbh`).
- **Sections III.C–III.E (`Refinement.lean`)**: Multi-layer Weisfeiler–Lehman (`WL`) color refinement stabilizing in at most $|V|$ rounds to the maximal generalized equitable partition (`wlPartition_isEquitable`), Greedy WL-Based Selection (`GWLS`, Algorithm 1, Theorem 2 `gwls_completeness`), Submodular Bound Maximization (`SBM`, Algorithm 2, Theorem 3 `sbm_monotonicity`), and Partition Entropy Maximization (`PEM`, Definition 3, Algorithm 3, Theorem 4 `pem_strict_convergence`).
- **Section V (`Examples.lean`)**: Full parameterization and verification of Topology A (4-node disconnected layers), Topology B (6-node symmetric ring with Shannon entropy calculations and symmetry-breaking trace), and Topology C (8-node asymmetric cascaded grid, including the degenerate unit-weight spectral coincidence at $\lambda = -2$ and generic same-support controllability).

See `## Formalization Notes` for detailed statements, counterexamples, and adjusted formulations of the two mathematical statement discrepancies identified in Sections III.B and IV of `arXiv:2607.28168`.

## Module Map

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_28168.lean` | Umbrella export | Imports all modules below |
| `Papers/arxiv_2607_28168/Defs.lean` | Sections II, III.B | `MatrixWeightedGraph`, `blockLaplacian`, `stateMatrix`, `leaderInputMatrix`, `controllableSubspace`, `IsStronglyStructurallyControllable`, `sscsDim`, `characteristicMatrix`, `BasisDecomp`, `layerDigraph`, `IsStructuralSourceComponent` |
| `Papers/arxiv_2607_28168/Bottlenecks.lean` | Sections III.A–III.C, IV | `IsGenEquitablePartition`, `quotientStateMatrix`, `stateMatrix_mul_characteristicMatrix`, `invariant_subspace_trapping`, `exists_unreachable_layer_yet_full_sscs`, `union_digraph_reachable_of_controllable`, `strict_reachability_condition_of_scalar_dynamics`, `phase1RootSet`, `exists_phase1_phase2_yet_not_sscs`, `isStronglyStructurallyControllable_iff_pbh` |
| `Papers/arxiv_2607_28168/Refinement.lean` | Sections III.C–III.E | `wlColor`, `wlPartition`, `wlPartition_isEquitable`, `gwlsSelect`, `gwls_completeness`, `epUpperBound`, `sbmSelect`, `sbm_monotonicity`, `partitionEntropy`, `pemSelect`, `pem_strict_convergence` |
| `Papers/arxiv_2607_28168/Examples.lean` | Section V | `exampleDynMatrix`, `exampleBasisDecomp`, `topologyAGraph`, `topologyBGraph`, `topologyBEntropy_singleLeader`, `topologyBEntropy_adjacentLeaders`, `topologyCGraph`, `topologyCGenericGraph` |
