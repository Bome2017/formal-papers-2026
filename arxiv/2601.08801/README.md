# Extinction in Reaction Network Models (`arXiv:2601.08801v1`)

Lean 4 formalization of:

- **Title**: *Extinction in Reaction Network Models*
- **Authors**: Pranav Agarwal, Gheorghe Craciun, Abhishek Deshpande, Jiaxin Jin
- **Source**: [`arXiv:2601.08801v1`](https://arxiv.org/abs/2601.08801) (`math.DS`, submitted 2026-01-13)
- **Root module**: `Papers.arxiv_2601_08801` (`Papers/arxiv_2601_08801/`)

## Scope

All theorems, lemmas, and counterexamples in this formalization live inside `namespace Papers.arxiv_2601_08801` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every formalizable definition, lemma, proposition, theorem, corollary, and worked example in the compiled manuscript (`final.tex`, `arXiv:2601.08801v1`) is formalized. In Example 3.9 (`ModifiedIvanova.lean`), the conservation law, complete classification of boundary and interior equilibria, non-existence of periodic orbits inside $\mathcal{S}_{\mathbf{x}_0}$ via the Bendixson–Dulac criterion, and unstable spiral eigenvalues of the planar Jacobian at the interior equilibrium are proved under standard Lean axioms; the numerical trajectory observation $\omega(\mathbf{x}_0) = \partial \mathcal{S}_{\mathbf{x}_0}$ from phase-portrait simulation is stated as an explicit hypothesis in `modifiedIvanova_boundary_omega_consequences` to deduce weak extinction of all species, failure of strong extinction, vanishing of $\dot{\mathcal{V}}$ along $\partial \mathcal{S}_{\mathbf{x}_0}$, and non-existence of a strict Lyapunov function on $\operatorname{cl}(\mathcal{S}_{\mathbf{x}_0})$.

## Section-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2601_08801.*`) |
| :--- | :--- | :--- |
| Section 2 (Def. 2.1, Def. 2.2) | `ReactionNetworks.lean` | `ReactionNetwork`, `ReactionNetwork.reactionVec`, `ReactionNetwork.toDigraph`, `ReactionNetwork.LinkageClass`, `ReactionNetwork.linkageClassCount`, `ReactionNetwork.SCC`, `ReactionNetwork.IsTerminalSCC`, `ReactionNetwork.IsWeaklyReversible`, `ReactionNetwork.IsConsistent` |
| Section 2 (Def. 2.3, Example 2.4, Def. 2.5) | `ReactionNetworks.lean` | `ReactionNetwork.massActionDrift`, `ReactionNetwork.HasNatComplexes`, `ReactionNetwork.toMassActionNetwork`, `ReactionNetwork.stoichiometricSubspace`, `ReactionNetwork.stoichiometricCompatibilityClass`, `ReactionNetwork.IsPosEquilibrium`, `ReactionNetwork.IsComplexBalancedEquilibrium`, `ReactionNetwork.example2_4Network` |
| Section 2 (Def. 2.6, Lem. 2.7) | `ReactionNetworks.lean` | `ReactionNetwork.stoichiometricDim`, `ReactionNetwork.deficiency`, `ReactionNetwork.stoichiometricDim_add_linkageClassCount_le_card`, `ReactionNetwork.deficiency_eq_zero_iff` |
| Section 2.2 & 3.1 (Invariance, `ω`-limit sets, extinction, Lyapunov functions) | `MassActionDynamics.lean` | `IsGlobalForwardTrajectory`, `ReactionNetwork.posOrthant_forwardInvariant_of_hasNatComplexes`, `ReactionNetwork.closure_stoichiometricCompatibilityClass_forwardInvariant`, `ReactionNetwork.existsUnique_globalForward_of_bounded_compatibilityClass`, `omegaLimitSet`, `mem_omegaLimitSet_iff_exists_strictMono_seq`, `ExhibitsWeakExtinction`, `ExhibitsStrongExtinction`, `liminf_coord_eq_zero_iff_exists_omegaLimitSet_coord_eq_zero`, `lieDeriv`, `IsLyapunovFunctionOn`, `IsStrictLyapunovFunctionOn` |
| Section 3.1 (Thm. 3.4, Thm. 3.5, Prop. 3.7) | `LaSalleExtinction.lean` | `largestInvariantSubset`, `lasalle_invariance_principle`, `ReactionNetwork.tendsto_equilibrium_of_strictLyapunov`, `ReactionNetwork.weak_extinction_of_forall_compatibilityClass_lyapunov` |
| Section 3.1 (Example 3.8) | `LaSalleExtinction.lean` | `example3_6Rate`, `example3_6Lyapunov`, `lieDeriv_example3_6Lyapunov`, `example3_6_erratum_counterexample`, `example3_6_strictLyapunov`, `example3_6_tendsto_alpha_zero_zero` |
| Section 3.1 (Example 3.9, Remark 3.10) | `ModifiedIvanova.lean` | `modifiedIvanovaNetwork`, `modifiedIvanova_massActionDrift_apply`, `modifiedIvanova_erratum_counterexample`, `modifiedIvanova_equilibria_iff`, `modifiedIvanova_exists_unique_interiorEquilibrium`, `modifiedIvanovaPlanar_eq_massActionDrift`, `modifiedIvanova_not_simpleClosed_orbit`, `modifiedIvanova_interior_unstable_spiral`, `modifiedIvanova_boundary_omega_consequences` |
| Section 3.2 (Thm. 3.11, Thm. 3.12, Rmk. 3.13) | `ConsistentLyapunov.lean` | `stiemke_xor`, `ReactionNetwork.not_isConsistent_iff_exists_dotProduct_nonpos_lt`, `ReactionNetwork.tfae_not_isConsistent`, `ReactionNetwork.exists_linear_lyapunov_iff_exists_lyapunov` |
| Section 3.2 (Prop. 1.1, Lem. 3.14, Thm. 3.15, Thm. 1.2) | `DeficiencyZeroExtinction.lean` | `ReactionNetwork.exists_terminal_and_nonterminal_scc_of_not_stronglyConnected`, `ReactionNetwork.exists_dotProduct_nonpos_lt_of_deficiency_zero_of_not_weaklyReversible`, `ReactionNetwork.exists_linear_lyapunov_of_deficiency_zero_of_not_weaklyReversible`, `ReactionNetwork.not_exists_isPosEquilibrium_of_deficiency_zero_of_not_weaklyReversible`, `ReactionNetwork.weak_extinction_of_deficiency_zero_of_not_weaklyReversible_of_trajectory`, `ReactionNetwork.exhibitsWeakExtinction_of_deficiency_zero_of_not_weaklyReversible` |
| Section 3.3 (Lem. 3.17, Thm. 1.3) | `LinearNetworkExtinction.lean` | `barbalat_lemma`, `ReactionNetwork.IsLinearReactionNetwork`, `ReactionNetwork.IsLinearReactionNetwork.existsUnique_globalForward`, `ReactionNetwork.strong_extinction_of_linear_of_not_weaklyReversible_of_trajectory`, `ReactionNetwork.exists_globalForward_strong_extinction_of_linear`, `ReactionNetwork.exhibitsStrongExtinction_of_linear_of_not_weaklyReversible` |

## Formalization Notes

Two minor algebraic/numerical typos in `final.tex` (`arXiv:2601.08801v1`) were identified during formalization, verified with explicit counterexamples under standard Lean axioms, and repaired in the formalized statements without affecting any downstream conclusions:

1. **Example 3.8 (`final.tex:597`, Eq. (6), `arXiv:2601.08801v1`)**: For $\mathcal{V}(\mathbf{x}) = -x_1 + \frac{1}{2}(x_2 + x_3)$ along the mass-action system Eq. (5), differentiation gives $\dot{\mathcal{V}}(\mathbf{x}) = -\frac{3}{2}(k_1 x_1 x_2 + k_2 x_2 x_3 + k_3 x_1 x_3)$, whereas Eq. (6) prints $-\frac{3}{2}(k_1 x_1 x_2 + k_2 x_2 x_3) - \frac{1}{2} k_3 x_1 x_3$ for the third term. At $(k_1, k_2, k_3) = (1, 1, 1)$ and $\mathbf{x} = (1, 0, 1) \in \mathbb{R}_{\ge 0}^3$, `Papers.arxiv_2601_08801.example3_6_erratum_counterexample` proves $\dot{\mathcal{V}}(\mathbf{x}) = -3/2 \neq -1/2$. `Papers.arxiv_2601_08801.lieDeriv_example3_6Lyapunov` establishes the exact identity, and `Papers.arxiv_2601_08801.example3_6_strictLyapunov` and `Papers.arxiv_2601_08801.example3_6_tendsto_alpha_zero_zero` prove all downstream conclusions of Example 3.8.
2. **Example 3.9 (`final.tex:695`, `arXiv:2601.08801v1`)**: On $\mathcal{S}_{\mathbf{x}_0} = \{\mathbf{x} \in \mathbb{R}_{>0}^3 \mid x + y + z = 1\}$ of the modified Ivanova network (Eq. (8)), line 695 lists $(0.32, 0.34, 0.32)$ as the interior equilibrium in $\operatorname{cl}(\mathcal{S}_{\mathbf{x}_0})$. However, $0.32 + 0.34 + 0.32 = 0.98 \neq 1$ and the mass-action drift does not vanish at $(0.32, 0.34, 0.32)$ (`Papers.arxiv_2601_08801.modifiedIvanova_erratum_counterexample`). Solving $\dot{x} = \dot{y} = \dot{z} = 0$ with $x + y + z = 1$ and $x, y, z > 0$ gives $x = z$, $y = 1 - 2x$, and $2x^3 - x^2 - 3x + 1 = 0$, whose unique root in $(0, 1/2)$ satisfies $x^* \in (0.31, 0.33)$ ($x^* \approx 0.32103687$). `Papers.arxiv_2601_08801.modifiedIvanova_equilibria_iff` and `Papers.arxiv_2601_08801.modifiedIvanova_exists_unique_interiorEquilibrium` classify all equilibria in $\operatorname{cl}(\mathcal{S}_{\mathbf{x}_0})$ and establish existence and uniqueness of $(x^*, 1 - 2x^*, x^*)$.

**Explicit hypotheses and identifier naming**:

- Theorem 1.2 (`DeficiencyZeroExtinction.lean`) and Proposition 3.7 (`LaSalleExtinction.lean`) explicitly carry the hypothesis `G.HasNatComplexes` ($V \subset \mathbb{Z}_{\ge 0}^n$), making explicit Sontag's forward-invariance hypothesis stated in Definition 2.3(b) of `arXiv:2601.08801v1`.
- The Lean declarations corresponding to Example 3.8 in `LaSalleExtinction.lean` use `example3_6*` identifier names (`example3_6Rate`, `example3_6Lyapunov`, `lieDeriv_example3_6Lyapunov`, `example3_6_erratum_counterexample`, `example3_6_strictLyapunov`, `example3_6_tendsto_alpha_zero_zero`).

## Source & Attribution

- **Original work**: Pranav Agarwal, Gheorghe Craciun, Abhishek Deshpande, Jiaxin Jin, *"Extinction in Reaction Network Models"*, `arXiv:2601.08801v1`, <https://arxiv.org/abs/2601.08801>, copyright (c) 2026 the author(s).
- **License**: Distributed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see Section 5 of CC BY 4.0).
- **Adaptation notice**: This AI-generated Lean 4 formalization and accompanying documentation is an adapted work translating the definitions, theorem statements, and proofs of `arXiv:2601.08801v1` into Lean 4; no endorsement by the original authors is implied.
