# A Graph-Based Advection Framework for Climate-Driven Species Distribution

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the mathematical framework and persistence criteria of:

> **Pranali Roy Chowdhury and Soumyendu Raha**, *A graph based advection framework for
> climate-driven species distribution*, `arXiv:2604.05423` (`v1`, `math.DS`), April 2026.

## Formalization Notes

Notes on statement discrepancies identified while formalizing Pranali Roy Chowdhury and Soumyendu
Raha, *A graph based advection framework for climate-driven species distribution*,
`arXiv:2604.05423` (`Main_Manuscript.tex`).

### 1. Theorem 3.1 (`Global Persistence`, Section 3.1, line 408): All-Node Persistence Under $\lambda_1(M) > 0$

- **Compiled statement**: Theorem 3.1 states that if $\lambda_1(\Theta, d, \alpha) < 0$, the
  extinction state $\mathbf{u} = 0$ of the reaction-diffusion-advection system is globally
  asymptotically stable, and *"if $\lambda_1(\Theta, d, \alpha) > 0$ extinction state is unstable
  and the population persists in all nodes at $\mathbf{u}_*$."*
- **Note**:
  1. Without irreducibility / strong connectivity of the dispersal operator (for instance when
     $d = 0$ and a thermally unsuitable source node has zero incoming directed edges, or when the
     graph is disconnected), $\lambda_1(M(\Theta, d, \alpha)) > 0$ implies linear instability of
     $\mathbf{u} = 0$, but does **not** guarantee persistence in all nodes.
  2. Furthermore, the local uncoupled density $u_{*,i} = 1 - \delta / \gamma(\Theta_i)$ from line
     386 is a spatial equilibrium of the coupled system `rdaField` when $d = \alpha = 0$, or when
     $\Theta$ is constant across all patches and either $\alpha = 0$ or the directed flow is
     balanced at every node ($d_i^{\mathrm{out}} = d_i^{\mathrm{in}}$ for all $i$). When
     $\alpha > 0$, constant $\Theta$ alone makes the diffusive term $L \mathbf{u}_* = 0$, but does
     not make the advective term $A_u^{\mathrm{up}} \mathbf{u}_* = 0$ (and hence does not make
     uniform $\mathbf{u}_*$ a spatial equilibrium of `rdaField`) unless
     $d_i^{\mathrm{out}} = d_i^{\mathrm{in}}$ at every node.
- **Lean counterexample & formalized repair**:
  - `Papers.arxiv_2604_05423.pathThree_pos_principalEigenvalue_not_all_nodes_persist`
    (`Papers/arxiv_2604_05423/SpatialHabitat.lean`) constructs the 3-node path graph $0 — 1 — 2$
    (`pathThreeGraph`) with $\Theta = [0, 25, 25]$, $\theta_{\mathrm{opt}} = 25$, $\gamma_{\mathrm{opt}} = 3$,
    $s = 2$, $\delta = 1$, $d = 0$, and $\alpha = 1$. The directed edges are $0 \to 1$ and
    $1 \leftrightarrow 2$, giving $\lambda_1(M) \ge 2 > 0$, while node $0$ has $r_0 < 0$ and zero
    inflow so every nonnegative trajectory satisfies $u_0(t) \le e^{-t} u_0(0) \to 0$ as
    $t \to \infty$.
  - For $\lambda_1(M) < 0$, `globalExtinction_tendsto_zero_of_principalEigenvalue_neg` proves full
    nonlinear global asymptotic stability of $\mathbf{u} = 0$ on nonnegative trajectories
    ($0 \le u_i(t)$ for $t \ge 0$, assumed along the trajectory rather than derived from
    $0 \le u_i(0)$); for $\lambda_1(M) > 0$, `globalExtinction_unstable_of_principalEigenvalue_pos`
    establishes linearized exponential instability (unboundedness of $e^{t M} v_0$) rather than
    nonlinear Lyapunov instability of $\mathbf{u} = 0$ for `rdaField`, and Theorem 3.2
    (`pureAdvection_node_equilibrium_of_pos_inflow`) identifies the exact positive-inflow condition
    for persistence at an individual patch.

### 2. Algorithm 1 vs. Theorem 3.2 (lines 280–284 and 433, 456): Skew-Symmetric vs. Upwind Advection Operator

- **Compiled statement**: Algorithm 1 (lines 280–284) defines $A_u^{\mathrm{adv}}$ with off-diagonal
  entries $v_{ij} - v_{ji}$ and diagonal entries $\sum_k (v_{ik} - v_{ki})$, i.e.,
  $A^{\mathrm{dir}} - (A^{\mathrm{dir}})^\top + \mathrm{diag}(d^{\mathrm{out}} - d^{\mathrm{in}})$.
  In the proof of Theorem 3.2 (lines 433 and 456), the node-level pure-advection ODE is written as
  $$\dot u_i = u_i(r_i - \alpha) - \gamma_i u_i^2 + \alpha \sum_{j \to i} u_j,$$
  and line 456 writes $(A_u^{\mathrm{adv}} \mathbf{u})_i = \sum_{j \to i} u_j - \sum_{i \to k} u_i$.
- **Note**:
  1. Substituting $(A_u^{\mathrm{adv}} \mathbf{u})_i = \sum_{j \to i} u_j - \sum_{i \to k} u_i$ into
     $\dot{\mathbf{u}} = \mathbf{F} - \alpha A_u^{\mathrm{adv}} \mathbf{u}$ reverses the sign of the
     advective term; the node ODE in line 433 corresponds to the upwind out-Laplacian
     $(A_u^{\mathrm{up}} \mathbf{u})_i = \sum_{i \to k} u_i - \sum_{j \to i} u_j$, i.e.,
     $A_u^{\mathrm{up}} = D^{\mathrm{out}} - (A_u^{\mathrm{dir}})^\top$.
  2. Unlike $A_u^{\mathrm{up}}$ (for which $-d L - \alpha A_u^{\mathrm{up}}$ is Metzler for all
     $d, \alpha \ge 0$), Algorithm 1's $A_u^{\mathrm{adv}}$ has off-diagonal entries $v_{ij} - v_{ji}$,
     so $- \alpha A_u^{\mathrm{adv}}$ has negative off-diagonal entries $-\alpha$ whenever $v_{ij} = 1$
     and $v_{ji} = 0$, which does not preserve the nonnegative orthant $\mathbb{R}_{\ge 0}^V$.
- **Formalized comparison**: Both operators are formalized in `Papers/arxiv_2604_05423/GraphAdvection.lean`
  (`advectionMatrix` and `upwindAdvectionMatrix`), and their exact difference is established in
  `advectionMatrix_sub_upwindAdvectionMatrix_mulVec_apply` and
  `advectionMatrix_eq_zero_of_isSymm` (`Papers/arxiv_2604_05423/SpatialHabitat.lean`).

## Source & Attribution

- **Title**: *A graph based advection framework for climate-driven species distribution*
- **Author(s)**: Pranali Roy Chowdhury, Soumyendu Raha
- **Copyright**: Copyright © 2026 Pranali Roy Chowdhury, Soumyendu Raha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.05423 (`arXiv:2604.05423`, `v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundary Disclosures

Every formalizable definition, construction, lemma, and theorem in the compiled source
`Main_Manuscript.tex` (Sections 2 and 3.1–3.4) is formalized in
`Papers.arxiv_2604_05423` atop `Mathlib` under standard Lean axioms. Three scope and statement
clarifications are documented upfront:

1. **All-node persistence when $\lambda_1(M) > 0$ (Theorem 3.1)**: When
   $\lambda_1(M(\Theta, d, \alpha)) < 0$, we prove full nonlinear global asymptotic stability of
   the extinction equilibrium $\mathbf{u} = 0$ on nonnegative population trajectories (with
   $0 \le u_i(t)$ assumed for $t \ge 0$) via Metzler exponential comparison
   (`globalExtinction_tendsto_zero_of_principalEigenvalue_neg`). When
   $\lambda_1(M(\Theta, d, \alpha)) > 0$, we prove linearized exponential instability of
   $\mathbf{u} = 0$ (`globalExtinction_unstable_of_principalEigenvalue_pos`) and exhibit a 3-node
   counterexample (`pathThree_pos_principalEigenvalue_not_all_nodes_persist`) showing that without
   network irreducibility, $\lambda_1(M) > 0$ does not guarantee persistence in every node (see
   `## Formalization Notes`).
2. **Discrete advection operator conventions (Algorithm 1 vs. Theorem 3.2)**: Algorithm 1 constructs
   the skew-symmetric-plus-divergence matrix `advectionMatrix` ($A^{\mathrm{dir}} - (A^{\mathrm{dir}})^\top + \mathrm{diag}(d^{\mathrm{out}} - d^{\mathrm{in}})$), whereas the node-level balance equations in Theorem 3.2 use the upwind out-Laplacian `upwindAdvectionMatrix` ($D^{\mathrm{out}} - (A^{\mathrm{dir}})^\top$). Both operators are formalized and compared in `advectionMatrix_sub_upwindAdvectionMatrix_mulVec_apply` (see `## Formalization Notes`).
3. **Simulation experiments (Sections 3.2–3.4)**: The numerical ODE integrations and figures on
   synthetic Watts–Strogatz, Erdős–Rényi, and grid networks in Sections 3.2–3.4 are computational
   illustrations rather than mathematical theorems; we formalize their exact mathematical
   ingredients (`gaussianFieldCovMatrix`, `rescaleField`, `corridorLossFraction`, and the
   isolated-node reduction `rdaField_eq_localReaction_of_isolated`).

## Module Overview & Source Correspondence

| Source section & item | Module (`Papers/arxiv_2604_05423/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 2, Definitions 2.1–2.3 & Laplacian | `GraphAdvection.lean` | `rowSumDegree`, `colSumDegree`, `mem_neighborFinset_iff_adjMatrix_eq_one`, `degree_eq_rowSumDegree_adjMatrix`, `neg_smul_lapMatrix_mulVec_apply`, `lapMatrix_colSum_eq_zero` |
| Section 2, Environmental gradient & Algorithm 1 | `GraphAdvection.lean` | `thermalDeviation`, `IsOptimalNeighbor`, `optimalTarget`, `IsDirectedFlowEdge`, `directedAdjacencyMatrix`, `advectionMatrix`, `upwindAdvectionMatrix`, `advectionMatrix_mulVec_apply`, `upwindAdvectionMatrix_mulVec_apply` |
| Section 2, Lemma 2.1 (Mass conservation) | `GraphAdvection.lean` | `advectionMatrix_colSum_eq_zero`, `upwindAdvectionMatrix_colSum_eq_zero`, `totalMass_deriv_eq_zero_of_pureAdvection`, `totalMass_eq_of_pureAdvection` |
| Section 2, Lemma 2.2 (Asymmetry & non-normality) | `GraphAdvection.lean` | `advectionMatrix_commutator_apply`, `isSymm_advectionMatrix_iff`, `advectionMatrix_normal_iff`, `not_normal_advectionMatrix_of_entry_ne`, `pathThreeGraph`, `pathThreeTheta`, `pathThree_advectionMatrix_not_isSymm_and_not_normal` |
| Section 2, Definition 2.4 & Metzler spectral theory | `SpectralStability.lean` | `principalEigenvalue`, `exists_mem_spectrum_re_eq_principalEigenvalue`, `exists_eigenvector_principalEigenvalue`, `exists_real_eigenvector_principalEigenvalue_of_isSymm`, `IsMetzler`, `exp_smul_nonneg_of_isMetzler`, `exists_exp_smul_norm_le_of_principalEigenvalue_neg`, `exists_linear_orbit_unbounded_of_principalEigenvalue_pos` |
| Section 3, Eq. (10) & Section 3.1, Eqs. (11)–(13) | `SpatialHabitat.lean` | `thermalBirthRate`, `intrinsicGrowthRate`, `localReaction`, `rdaField`, `algoRdaField`, `advectionMatrix_sub_upwindAdvectionMatrix_mulVec_apply`, `linearizedOperator`, `linearizedOperator_isMetzler` |
| Section 3.1, Theorem 3.1 (Global Persistence) | `SpatialHabitat.lean` | `nonlinearRDA_le_exp_linearized`, `globalExtinction_exp_decay_of_principalEigenvalue_neg`, `globalExtinction_tendsto_zero_of_principalEigenvalue_neg`, `globalExtinction_unstable_of_principalEigenvalue_pos`, `pathThree_pos_principalEigenvalue_not_all_nodes_persist` |
| Section 3.1, Theorem 3.2 (Node-specific Persistence) | `SpatialHabitat.lean` | `nodeInflow`, `pureAdvection_rdaField_apply_of_nonempty_neighbors`, `nodeEquilibriumDensity`, `nodeEquilibriumDensity_pos`, `nodeEquilibriumDensity_solves_balance`, `nodeEquilibriumDensity_unique_pos`, `not_exists_pos_balance_of_inflow_eq_zero`, `pureAdvection_node_equilibrium_of_pos_inflow` |
| Sections 3.2 & 3.4 (GRF rescaling & corridor loss) | `SpatialHabitat.lean` | `gaussianFieldCovMatrix`, `gaussianFieldCovMatrix_isSymm`, `rescaleField`, `rescaleField_mem_Icc`, `corridorLossFraction`, `corridorLossFraction_mem_Icc`, `equalDiffusivityAdvection_op`, `rdaField_eq_localReaction_of_isolated` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2604_05423`
- `lake exe axioms --module Papers.arxiv_2604_05423`
