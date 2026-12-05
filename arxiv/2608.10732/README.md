# Formalization of Panov, *On a multi-phase Stefan problem in the half-line with different boundary conditions at the fixed boundary* (`arXiv:2608.10732`)

## Formalization Notes

### 1. Diffusivity Parameter in `Example 2.1` (`EPanov1.tex`, line 493, `arXiv:2608.10732`)

- **Source location**: `EPanov1.tex`, lines 491–496 (`\begin{example}`, `arXiv:2608.10732`).
- **Note**: In `Example 2.1`, the parameter list prints $a_i \equiv 0$ alongside $u_i = i$, $k_i = 2^{-i}$, and $d_i \equiv 0$, and immediately sets $\alpha_i = F^{-1}(2^{-i})$ and $v(\xi) = i + 2 - 2^{i+1} F(\xi)$. However, the standing assumptions of Section 1 (`EPanov1.tex`, line 54) require $a_i > 0$ (`StefanParams.a_pos`), and the self-similar ansatz divides by $a_i$ ($F(\xi / a_i)$). With $a_i = 0$, the standing positivity assumption $a_i > 0$ fails and the similarity variable $\xi / a_i$ is undefined; the subsequent formulas $v(\xi) = i + 2 - 2^{i+1} F(\xi)$ and $K(v)(\xi) = 2 - 2 F(\xi)$ correspond to unit diffusivity $a_i \equiv 1$ ($F(\xi / 1) = F(\xi)$).
- **Lean verification & repair (`Papers/arxiv_2608_10732/NeumannExistence.lean`)**:
  - `example21_zero_diffusivity_invalid`: proves that no `StefanParams` instance can satisfy `∀ i, p.a i = 0`.
  - `example21Params`, `dirichletMinimizer_example21Params`, `neumannThreshold_example21Params`, and `neumannThresholdSup_example21Params`: formalize `Example 2.1` with $a_i \equiv 1$, establishing $\gamma_n = (2 - 2^{1-n}) / \sqrt{\pi}$ and $\gamma_\infty = 2 / \sqrt{\pi} < +\infty$.

## Source & Attribution

- **Title**: *On a multi-phase Stefan problem in the half-line with different boundary conditions at the fixed boundary*
- **Author(s)**: E. Yu. Panov (St. Petersburg Department of V. A. Steklov Institute of Mathematics of the Russian Academy of Sciences, St. Petersburg, Russia; Yaroslav-the-Wise Novgorod State University, Veliky Novgorod, Russia)
- **Copyright**: Copyright © 2026 E. Yu. Panov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10732 (`arXiv:2608.10732`, submitted 2026-08-11); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, variational potentials, propositions, lemmas, theorems, corollaries, and the explicit example in Sections 1–3 of E. Yu. Panov's preprint (`EPanov1.tex`, `arXiv:2608.10732`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Section 1 (Self-Similar Multi-Phase Stefan–Dirichlet Problem)**:
  - Self-similar error-function profile $F(x) = \operatorname{erf}(x)$, parameter structure `StefanParams` ($u_i < u_{i+1}$, $u_i \to +\infty$, $a_i > 0$, $k_i > 0$, $d_i \ge 0$), phase-type index $n$ with $u_n < u_D \le u_{n+1}$, and phase-insertion refinement `StefanParams.insertPhase`.
  - Piecewise self-similar temperature profiles, algebraic Stefan jump equations, and ODE/jump characterization (`IsSelfSimilarDirichletSol`, `selfSimilarTemp_heatODE`).
  - Variational potential $E_n(\xi)$ (`dirichletPotential`): directional derivatives, sublevel compactness / coercivity (`Proposition 1.1` / `isCompact_dirichletSublevel`), strict convexity (`Lemma 1.1`, `Remark 1.1`, `Proposition 1.2` / `strictConvexOn_dirichletPotential`), and existence and uniqueness of self-similar Dirichlet solutions (`Theorem 1.1` / `exists_selfSimilarDirichletSol`, `Theorem 1.2` / `existsUnique_selfSimilarDirichletSol`).
  - Continuous dependence of free boundaries (`Corollary 1.1` / `continuousOn_dirichletMinimizer`) and uniform continuity of self-similar temperature profiles in boundary data (`Proposition 1.3` / `dirichletSolution_uniform_continuous`).
  - Strict monotonicity of self-similar Dirichlet solutions with respect to boundary temperature $u_D > u_0$ (`Proposition 1.4` / `dirichletSolution_strictMono`).
- **Section 2 (Stefan–Neumann Problem)**:
  - Modified variational potential $\tilde{E}_n(\xi)$ (`neumannPotential`) on the closed cone $\{\xi_1 > \cdots > \xi_n \ge 0\}$: directional derivatives, convexity and strict convexity, sublevel compactness (`Proposition 2.1` / `isCompact_neumannSublevel`), and unique global minimizer (`neumannMinimizer`).
  - Threshold fluxes $\gamma_n$ (`neumannThreshold`), boundary-contact characterization $\xi_n = 0 \iff -b_N \le \gamma_n$, and reduction to Dirichlet minimizers when $-b_N > \gamma_n$.
  - Phasewise and global Dirichlet-to-Neumann maps $\Phi^{DN}_n$ and $\Phi^{DN}$ (`Lemma 2.1` / `continuousOn_dirichletToNeumannPhase`, `strictMonoOn_dirichletToNeumannPhase`, `neumannThreshold_strictMono`) and existence and uniqueness for any $-b_N \in (0, \gamma_\infty)$ (`Theorem 2.1` / `existsUnique_selfSimilarNeumannSol`).
  - `Example 2.1` (`example21Params`, with repaired diffusivity $a_i \equiv 1$; see `## Formalization Notes`): explicit free boundaries $\xi_i = F^{-1}(2^{-i})$, threshold fluxes $\gamma_n = (2 - 2^{1-n})/\sqrt{\pi}$, and finite threshold supremum $\gamma_\infty = 2/\sqrt{\pi} < +\infty$.
- **Section 3 (Stefan–Robin Problem)**:
  - Positive connection coefficient $\beta > 0$: bijection property of $\Phi^{DR}(r) = \Phi^{DN}(r) + \beta(r - u_0)$ (`bijOn_dirichletToRobin`) and existence, uniqueness, and phase-type characterization for any $b_R > 0$ (`Theorem 3.1` / `existsUnique_selfSimilarRobinSol`).
  - Negative connection coefficient: variational potential $E(\bar\xi)$ (`robinNegPotential`) on $\{\xi_1 > \cdots > \xi_n > \xi_n^*\}$, strict convexity (`strictConvexOn_robinNegPotential`), sublevel compactness (`isCompact_robinNegSublevel`), uniqueness (`unique_selfSimilarRobinNegSol`), necessity of $F_n < F(\xi_n^{n+1}/a_n)$ (`robinNegNecessityCond_of_sol`), and existence and uniqueness on $(u_n, u_n + \varepsilon)$ (`Theorem 3.2` / `existsUnique_selfSimilarRobinNegSol`).

## Module Structure

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2608_10732.lean`](Papers/arxiv_2608_10732/) | Umbrella export | Re-exports all modules in `namespace Papers.arxiv_2608_10732` |
| [`Basic.lean`](Papers/arxiv_2608_10732/Basic.lean) | Section 1 (`EPanov1.tex:48–103`) | `stefanF`, `stefanFInv`, `StefanParams`, `StefanParams.dirichletType`, `StefanParams.insertPhase` |
| [`Ansatz.lean`](Papers/arxiv_2608_10732/Ansatz.lean) | Sections 1–3 (`\eqref{3}`–`\eqref{4}`, `\eqref{sysi}`–`\eqref{sysn}`, `\eqref{stri}`–`\eqref{strn}`) | `stefanCone`, `nonnegStefanCone`, `decreasingCone`, `robinCone`, `selfSimilarTemp`, `dirichletJumpEqs`, `neumannJumpEqs`, `robinNegJumpEqs`, `IsSelfSimilarDirichletSol`, `IsSelfSimilarNeumannSol`, `IsSelfSimilarRobinSol`, `IsSelfSimilarRobinNegSol` |
| [`DirichletExistence.lean`](Papers/arxiv_2608_10732/DirichletExistence.lean) | Section 1.1 (`Proposition 1.1`, `Theorem 1.1`) | `dirichletPotential`, `isCompact_dirichletSublevel`, `exists_selfSimilarDirichletSol`, `selfSimilarTemp_heatODE` |
| [`DirichletUniqueness.lean`](Papers/arxiv_2608_10732/DirichletUniqueness.lean) | Section 1.2 (`Lemma 1.1`, `Remark 1.1`, `Proposition 1.2`, `Theorem 1.2`) | `strictConvexOn_negLogDiffErf`, `strictConvexOn_dirichletPotential`, `existsUnique_selfSimilarDirichletSol`, `dirichletMinimizer`, `dirichletSolution` |
| [`DirichletDependence.lean`](Papers/arxiv_2608_10732/DirichletDependence.lean) | Section 1.3 (`Corollary 1.1`) | `continuousOn_dirichletMinimizer`, `tendsto_dirichletMinimizer_right_u` |
| [`DirichletContinuity.lean`](Papers/arxiv_2608_10732/DirichletContinuity.lean) | Section 1.3 (`Proposition 1.3`) | `dirichletSolution_uniform_continuous` |
| [`DirichletMonotonicity.lean`](Papers/arxiv_2608_10732/DirichletMonotonicity.lean) | Section 1.3 (`Proposition 1.4`) | `dirichletSolution_strictMono` |
| [`NeumannPotential.lean`](Papers/arxiv_2608_10732/NeumannPotential.lean) | Section 2 (`Proposition 2.1`) | `neumannPotential`, `strictConvexOn_neumannPotential`, `isCompact_neumannSublevel`, `neumannMinimizer`, `neumannThreshold` |
| [`NeumannExistence.lean`](Papers/arxiv_2608_10732/NeumannExistence.lean) | Section 2 (`Lemma 2.1`, `Theorem 2.1`, `Example 2.1`) | `dirichletToNeumannPhase`, `neumannToDirichletPhase`, `dirichletToNeumann`, `neumannThresholdSup`, `existsUnique_selfSimilarNeumannSol`, `example21Params`, `neumannThresholdSup_example21Params` |
| [`Robin.lean`](Papers/arxiv_2608_10732/Robin.lean) | Section 3 (`Theorem 3.1`, `Theorem 3.2`) | `dirichletToRobin`, `existsUnique_selfSimilarRobinSol`, `robinNegPotential`, `strictConvexOn_robinNegPotential`, `isCompact_robinNegSublevel`, `robinNegNecessityCond_of_sol`, `existsUnique_selfSimilarRobinNegSol` |
