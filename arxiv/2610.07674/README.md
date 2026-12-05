# Belief-Informed Hybrid Control with Almost-Sure Target-Set Convergence

Lean 4 formalization of Clinton Enwerem, Saleh Kemal, John S. Baras, and Calin Belta, *"Belief-Informed Hybrid Control with Almost-Sure Target-Set Convergence"* (`arXiv:2610.07674v1`).

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2610_07674`.

## Formalization Notes

Source paper: Clinton Enwerem, Saleh Kemal, John S. Baras, and Calin Belta, *"Belief-Informed Hybrid Control with Almost-Sure Target-Set Convergence"*, `arXiv:2610.07674v1`.

None.

## Source & Attribution

- **Title**: *Belief-Informed Hybrid Control with Almost-Sure Target-Set Convergence*
- **Author(s)**: Clinton Enwerem, Saleh Kemal, John S. Baras, Calin Belta
- **Copyright**: Copyright © 2026 Clinton Enwerem, Saleh Kemal, John S. Baras, Calin Belta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07674 (`arXiv:2610.07674v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2610_07674.lean`](Papers/arxiv_2610_07674/): Umbrella module importing all components below.
- [`Papers/arxiv_2610_07674/Basic.lean`](Papers/arxiv_2610_07674/Basic.lean): Belief-averaged endpoint/observation kernel $P_b(\mathrm{d}s', \mathrm{d}o \mid s, a)$ (`predictiveMeasure`), Bayes posterior update $\tau(b, s, a, s', o)$ (`bayesUpdate`) and atomic noiseless likelihood specialization (`atomicLikelihood`, `bayesUpdate_atomicLikelihood_unique`), target-set class $\mathcal{K}_\infty$ comparison specification (`IsTargetProgress`), posterior mean $\mu(s, b, a)$ (`postMean`), required slack $e(s, b, a) = [\mu(s, b, a) - (1 - c) V(s)]_+$ (`reqSlack`), admissible action set $\mathcal{K}(s, b, B)$ (`admissibleSet`), cumulative slack budget (`slackBudget`), closed-loop admissibility (`IsClosedLoopAdmissible`), second-stage cost-to-go $H$ (`secondStageCostToGo`), two-step objective $J_2$ (`twoStepObjective`), and receding-horizon selector (`recedingHorizonStep`, Algorithm 1).
- [`Papers/arxiv_2610_07674/ExactConvergence.lean`](Papers/arxiv_2610_07674/ExactConvergence.lean): Theorem 1 (`thm:exact`), establishing the supermartingale drift inequality for $W_k = V(s_k) + B_k$, the finite-horizon expectation sum bound $c \sum_{k=0}^{N-1} \mathbb{E}[V(s_k)] \le \mathbb{E}[V(s_0)] + B_0$, monotone-convergence summability, almost-sure and mean convergence $V(s_k) \to 0$, almost-sure target-set convergence $d_{\mathcal{A}}(s_k) \to 0$, the expected neighborhood-entry time bound $\mathbb{E}[T_r] \le (\mathbb{E}[V(s_0)] + B_0) / (c \alpha_1(r))$, the physical entry time bound $\mathbb{E}[t_{T_r}] \le h_+ \mathbb{E}[T_r]$, and intersample excursion convergence.
- [`Papers/arxiv_2610_07674/FiniteSample.lean`](Papers/arxiv_2610_07674/FiniteSample.lean): Section 4.1 (`prop:sample`), formalizing the total-variation posterior expectation shift bound, empirical sample mean and upper confidence bound $U_{k,a,n}$, Hoeffding and union-bound anytime coverage $\mathbb{P}(\mu_k(a) \le U_{k,a,n}\ \forall a, n \mid \mathcal{F}_k) \ge 1 - \delta_k$, the noisy supermartingale drift inequality $\mathbb{E}[W_{k+1} \mid \mathcal{F}_k] \le W_k - c V(s_k) + V_{\max} \delta_k$, Proposition 1 (`c \sum_{k \ge 0} \mathbb{E}[V(s_k)] \le \mathbb{E}[V(s_0)] + B_0 + V_{\max} \Delta`, $d_{\mathcal{A}}(s_k) \to 0$ a.s., and expected entry-time bound), and the canonical schedule $\delta_k = \Delta / [(k + 1)(k + 2)]$.
- [`Papers/arxiv_2610_07674/PlanarRegulation.lean`](Papers/arxiv_2610_07674/PlanarRegulation.lean): Section 5.1 (`sec:planar`), proving the exact continuous-time solution $x(t) = e^{\theta g t} R(\omega t) x_0$ of $\dot x = \omega J x + \theta u$, target-progress comparison for $V(x, q) = \|x\|^2$, single-step identifiability of $\theta \in \{-1, +1\}$, exact means and required slacks at $(p, \beta) = (0.5, 0.12)$, failure of one-step selection at decision $1$, recursive feasibility and closed-loop trajectory $x_k = e^{-0.05 \theta - 0.5(k-1)} R(0.4 k) x_0$ of two-step selection, infinite expected progress sum bound, first entry into $\|x\| \le 0.01$ at decision $11$, and the $(p, \beta) = (0.6, 0.13)$ comparison.
- [`Papers/arxiv_2610_07674/AssemblyProgress.lean`](Papers/arxiv_2610_07674/AssemblyProgress.lean): Section 5.2 (`sec:assembly`), formalizing the bimanual assembly state, supervisory modes $q = (q_c, \chi_H, \chi_P, \chi_L)$, mode rank $r(q) = 9 - q_c$, relative pose $p_{HP}, R_{HP}$, rotation error $e_R$, all ten completion residuals and normalization scales, insertion and completion predicates $g_{\mathrm{ins}}, g$, target set $\mathcal{A}$, mode residuals $Z_q$, rank-based progress function $V(x, q) = r(q) + Z_q(x) / (1 + Z_q(x))$, range $0 \le V(x, q) < 10$, zero-set characterization $V^{-1}(0) = \mathcal{A}$, and strict rank-reducing reset drop $V(x^+, q^+) < r(q^+) + 1 \le r(q) \le V(x, q)$.

## Scope Notes

- All theorems, propositions, algorithms, and analytical benchmark derivations in `arXiv:2610.07674v1` are formalized unconditionally under standard Lean axioms.
- Empirical trajectories and numerical summary metrics generated by the external C++ Drake hydroelastic physics simulator in Section 5.2 (Tables III–IV and Figures 1, 3, and 5) are simulation outputs rather than formal mathematical claims; the mathematical definitions and structural theorems of Section 5.2 (target set $\mathcal{A}$, completion predicates, mode residuals, and rank-based progress function bounds) are formalized in [`AssemblyProgress.lean`](Papers/arxiv_2610_07674/AssemblyProgress.lean).
