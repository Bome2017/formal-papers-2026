# Approximate Simulation-Based Verification of Compatibility of the Friedkin–Johnsen Model with Binary Observations

Lean 4 formalization of **Yu Xing, Aneesh Raghavan, Michael T. Schaub, and Karl H. Johansson**, *Approximate Simulation-Based Verification of Compatibility of the Friedkin–Johnsen Model with Binary Observations*, `arXiv:2604.05196v3` (2026).

## Source & Attribution

- **Title**: *Approximate Simulation-Based Verification of Compatibility of the Friedkin–Johnsen Model with Binary Observations*
- **Author(s)**: Yu Xing, Aneesh Raghavan, Michael T. Schaub, Karl H. Johansson
- **Copyright**: Copyright © 2026 Yu Xing, Aneesh Raghavan, Michael T. Schaub, Karl H. Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.05196 (`arXiv:2604.05196v3`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, assumptions, lemmas, theorems, propositions, and analytical formulations in Sections I–IV of `arXiv:2604.05196v3` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems. Empirical Z3 solver execution timings and random graph sample plots in Section IV are experimental illustrations; their underlying mathematical constructions (linear convex interpolation between abstract and concrete configurations, stubbornness-constrained solution set monotonicity in $\varepsilon_\Lambda$, and exact trajectory stationarity of totally stubborn agents with $\lambda_i = 1$) are formalized and proved.

## Section-to-Module Mapping

| Paper Section | Module | Mathematical Content |
|:--- |:--- |:--- |
| Section I (Notation) & Section II (Preliminaries) | `Papers/arxiv_2604_05196/Defs.lean` | Euclidean vector spaces $\mathbb{R}^n$ and $\mathbb{R}^{2n}$, unit cubes $\mathcal{I}^n$ and $\mathcal{I}^{2n}$, vector stacking and duplication $\mathrm{dup}$, row-stochastic matrices $\mathcal{S}_n$, Friedkin–Johnsen opinion dynamics (Equations (1)–(2)), threshold quantization $\mathcal{Q}_\gamma$ (Equation (3)), transition systems $\mathcal{T} = (\mathcal{X}, X_0, \theta, \to, Y, H)$ (Definition 1) and unique execution path theorem, normalized Hamming distance $\|\cdot\|_{\mathrm{H}}$, $\delta$-approximate simulation $\mathcal{T}_a \preceq_\delta \mathcal{T}_b$ (Definition 2 and Remark 1), and Signal Temporal Logic (STL) observation compatibility $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \models \Phi^\kappa$. |
| Section III (Main Results, Part 1) | `Papers/arxiv_2604_05196/Abstraction.lean` | Finite discretized initial-opinion grid $\mathcal{X}^{\mathrm{ab}}_0(d_x)$ and stubbornness grid $\mathcal{L}(d_\lambda)^n$, metric-net covering theorems and Assumption 1 (`AbsDiscretization`), per-step state error $\varepsilon_x$ (Equation (8)), one-step and uniform all-time trajectory error bounds (Lemma 1), near-threshold agent set $\mathcal{V}(x, \eta)$ and Assumption 2, and forward and reverse $\delta$-approximate simulation (Theorem 1). |
| Section III (Main Results, Part 2) & Section IV (Numerical Experiments) | `Papers/arxiv_2604_05196/Verification.lean` | Configuration sets $\Pi_1$, $\Pi_2(\delta)$, $\Pi_3(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$, and $\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$, refutation transfer from $\Phi^{\kappa + \delta}$ to $\Phi^\kappa$ (Proposition 1), finite abstract covering set $[\Pi_*]_{(d_x, d_\lambda)}$ and two-way verification transfer (Proposition 2), Section IV analytical formulations (`interpState`, `interpStubborn`, `finite_constrainedSolutionSet`, `constrainedSolutionSet_mono`, `constrainedSolutionSet_ncard_mono`, `fjTrajectory_apply_eq_init_of_stubborn_eq_one`), and a concrete non-stationary interacting 2-agent polarized Friedkin–Johnsen non-vacuity witness (`concrete_intended_domain_nonvacuity`). |
| Umbrella | `Papers/arxiv_2604_05196.lean` | Re-exports `Defs`, `Abstraction`, and `Verification`. |
