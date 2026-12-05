# Continuum Dynamics from Quantised Interaction Rules (`arXiv:2604.06947`)

Lean 4 formalization of the mathematical framework and theorems in Park Junhu, Youngsoo Ha, and
Myungjoo Kang, *"Continuum dynamics from quantised interaction rules"* (`arXiv:2604.06947`, 2026).

## Source & Attribution

- **Title**: *Continuum dynamics from quantised interaction rules*
- **Author(s)**: Park Junhu, Youngsoo Ha, Myungjoo Kang
- **Copyright**: Copyright © 2026 Park Junhu, Youngsoo Ha, Myungjoo Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06947 (`arXiv:2604.06947`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal mathematical definitions, propositions, lemmas, and theorems in Section 2 (*Method*)
and the *Supplementary Information* (*Entropy and Statistical Structure*) of `arXiv:2604.06947` are
formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Formalized**: Monotone flux splittings and Lax–Friedrichs splitting (`eq:flux_splitting`),
  quantised integer transfer maps (`eq:flux_table`), conservative 1D updates on periodic grids
  `ZMod N` (`eq:update_rule`, `eq:update_rule_conservative_form`), observable reconstruction
  $\mathcal{R}_\delta$ (`eq:reconstruction_operator`), update- and operator-level $\mathcal{O}(\delta)$
  and $\mathcal{O}(\delta/\Delta x)$ correspondence (Proposition 2.1), consistency as
  $\delta/\Delta x \to 0$ (Theorem 2.3), transfer-operator equivalence under quantisation
  (Theorem 2.5 and Remark 2.6 witness), counterexamples to unmodified Lemma 2.2 (both at $\nu = 1$
  and for the unshifted Lax–Friedrichs splitting at $\nu = 4/5 < 1$) together with the sharp
  repaired CFL monotonicity, discrete maximum principle, TVD, and Crandall–Tartar $\ell^1$
  contraction (Lemma 2.2), 1D telescoping conservation and coarse-grained aggregation invariance
  (Lemma 2.8), $d$-dimensional Cartesian directional extension with conservation, linear operation
  count, and $\mathcal{O}(\delta)$ consistency (Theorem 2.12), full continuum convergence via
  discrete Kružkov entropy inequalities, space-time Helly compactness, discrete-to-continuum
  summation by parts, and Kružkov uniqueness to the unique global Cauchy-problem 1D Kružkov
  entropy solution (Theorem 2.7), and discrete Shannon entropy, uniform log-count structure,
  empirical level-transition Markov matrix, and weak/strict entropy increase under doubly
  stochastic mixing (Proposition S1, Definition S2, Theorem S5, Definition S6).
- **Out of scope**: Empirical numerical experiments, Gaussian wave-packet transport plots, Burgers
  and Sod shock-tube simulations, and wall-clock prototype timing measurements in Section 3.
- **Source discrepancies**: See [Formalization Notes](#formalization-notes) for a discrepancy in Lemma 2.2 under $\nu \le 1$
  (with counterexamples at $\nu = 1$ and $\nu = 4/5 < 1$) and its sharp repaired discrete CFL
  condition.

## Module Structure

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 (`\label{eq:quantisation}`–`\label{eq:classical_operator_definition}`) | [`Defs.lean`](Papers/arxiv_2604_06947/Defs.lean) | `quantise`, `IsMonotoneFluxSplitting`, `laxFriedrichsPosFlux`, `laxFriedrichsNegFlux`, `transferPos`, `transferNeg`, `countFlux`, `fqnmStep1D`, `fqnmTraj1D`, `reconstruct`, `classicalSplitOp1D`, `discreteMass`, `l1DistInt`, `tvInt` |
| Section 2.1–2.2 | [`ConsistencyAndEquivalence.lean`](Papers/arxiv_2604_06947/ConsistencyAndEquivalence.lean) | `operator_quantisation_error_step`, `operator_quantisation_error_rate`, `operator_quantisation_error_cfl`, `fqnm_consistency_tendsto_zero`, `quantisedFluxFromClassical`, `transfer_operator_equivalence`, `godunov_laxFriedrichs_collapse_witness` |
| Section 2.2 | [`StabilityAndErrata.lean`](Papers/arxiv_2604_06947/StabilityAndErrata.lean) | `erratum_lemma_cfl_monotone_counterexample`, `erratum_lemma_cfl_laxFriedrichs_counterexample`, `HasDiscreteCFLSlope`, `hasDiscreteCFLSlope_of_right_upwind`, `monotone_fqnmStep1D`, `fqnmStep1D_le_sup'`, `inf'_le_fqnmStep1D`, `crandall_tartar_l1_contraction`, `l1DistInt_fqnmStep1D_le`, `tvInt_fqnmStep1D_le` |
| Section 2.3 | [`ConservationAndDimension.lean`](Papers/arxiv_2604_06947/ConservationAndDimension.lean) | `discrete_stokes_1d`, `discrete_stokes_1d_traj`, `coarse_grained_mass_conservation`, `fqnmStepND`, `discrete_stokes_nd`, `fqnm_nd_work_count`, `operator_quantisation_error_nd` |
| Section 2.2 (`\label{thm:convergence}`, discrete Kružkov & a priori bounds) | [`KruzkovEntropy.lean`](Papers/arxiv_2604_06947/KruzkovEntropy.lean) | `kruzkovCountFlux`, `discrete_kruzkov_entropy_ineq`, `reconstructed_kruzkov_entropy_ineq`, `l1DistInt_fqnmStep1D_self_le`, `fqnmSpaceTimeField`, `fqnmSpaceTimeField_l1_local_time_le` |
| Section 2.2 (`\label{thm:convergence}`, space-time compactness) | [`Compactness.lean`](Papers/arxiv_2604_06947/Compactness.lean) | `fqnmSpaceTimeField_exists_subseq_tendsto_l1_loc` |
| Section 2.2 (`\label{thm:convergence}`, discrete-to-continuum passage) | [`DiscreteToContinuum.lean`](Papers/arxiv_2604_06947/DiscreteToContinuum.lean) | `classicalKruzkovFlux_self_eq_kruzkovFlux`, `satisfiesKruzkovEntropy1DOn_of_fqnm_ae_limit` |
| Section 2.2 (`\label{thm:convergence}`, global Kružkov convergence & uniqueness) | [`Convergence.lean`](Papers/arxiv_2604_06947/Convergence.lean) | `fqnm_convergence_to_kruzkov_entropy_solution`, `fqnm_convergence_full_sequence`, `fqnm_laxFriedrichs_convergence_of_contDiff`, `fqnm_convergence_nonvacuity_witness` |
| Supplementary Information (`\label{prop:log_count}`–`\label{def:entropy_rate}`) | [`DiscreteEntropy.lean`](Papers/arxiv_2604_06947/DiscreteEntropy.lean) | `levelProb`, `discreteLevelEntropy`, `effectiveLevelCount`, `discreteLevelEntropy_uniform`, `levelTransitionMatrix`, `levelTransitionMatrix_col_sum_eq_one`, `levelProb_succ_eq_mul`, `discreteLevelEntropy_mono_of_doublyStochastic`, `discreteLevelEntropy_strict_mono_of_doublyStochastic`, `discreteLevelEntropy_mono_of_levelTransitionMatrix`, `discreteEntropyRate` |
| Top-level import | [`../arxiv-2604.06947.lean`](Papers/arxiv_2604_06947/) | Re-exports all modules in `Papers.arxiv_2604_06947` |

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
Park Junhu, Youngsoo Ha, and Myungjoo Kang, *"Continuum dynamics from quantised interaction
rules"* (`arXiv:2604.06947`, `main.tex`).

### 1. Classical CFL Condition ($\nu \le 1$) in Lemma 2.2

- **Compiled source location**: `main.tex`, Section 2.2
  (*CFL Condition, Stability, and Consistency*), Lemma 2.2 (`\label{lem:cfl_monotone}`,
  lines 276–317).
- **Statement discrepancy**: Lemma 2.2 states that whenever $f(u) = f^+(u) + f^-(u)$ is a
  monotone flux splitting with $(f^+)' \ge 0$, $(f^-)' \le 0$, $\alpha \ge \max |f'(u)|$, and
  $\nu := \alpha \Delta t / \Delta x \le 1$, the quantised conservative scheme
  $$q_i^{n+1} = q_i^n - \bigl(\phi^+(q_i^n) + \phi^-(q_{i+1}^n) - \phi^+(q_{i-1}^n) - \phi^-(q_i^n)\bigr), \qquad \phi^\pm(q) = \mathrm{round}\!\left(f^\pm(\delta q)\frac{\Delta t}{\Delta x}\delta^{-1}\right),$$
  is monotone and satisfies (i) the discrete maximum principle, (ii) total-variation diminishing
  (TVD), and (iii) $\ell^1$ contraction on a periodic grid.

  While the unquantised split scheme has diagonal derivative
  $1 - \frac{\Delta t}{\Delta x}\bigl((f^+)'(u_i) - (f^-)'(u_i)\bigr) \ge 1 - \nu \ge 0$,
  independent rounding of $\phi^+$ and $\phi^-$ allows both $\phi^+$ and $-\phi^-$ to jump by
  $+1$ across a single quantum step $q \mapsto q + 1$ even when the unrounded variation satisfies
  $\nu \le 1$ (and in fact even when $\nu < 1$ strictly, for the canonical unshifted
  Lax–Friedrichs splitting). When both jump simultaneously, the diagonal map
  $q \mapsto q - \phi^+(q) + \phi^-(q)$ decreases by $1$, violating monotonicity, the discrete
  maximum principle, TVD, and $\ell^1$ contraction.
- **Compiling Lean counterexamples**:
  1. **Shifted splitting at $\nu = 1$**:
     `Papers.arxiv_2604_06947.erratum_lemma_cfl_monotone_counterexample` in
     `Papers/arxiv_2604_06947/StabilityAndErrata.lean` instantiates every hypothesis of Lemma 2.2
     on a 3-cell periodic grid (`ZMod 3`) with physical flux $f(u) = 0$, monotone splitting
     $f^\pm(u) = \pm(\frac{1}{2}u + \frac{2}{5})$, wave-speed bound $\alpha = 1 \ge \sup |f'| = 0$,
     mesh parameters $\Delta x = \Delta t = \delta = 1$ ($\nu = 1 \le 1$), and initial profiles
     $q^0 = (0, 0, 0) \le \tilde{q}^0 = (0, 1, 0)$. One quantised step produces
     $q^1 = (0, 0, 0)$ and $\tilde{q}^1 = (1, -1, 1)$, so monotonicity ($\tilde{q}_1^1 = -1 < 0$),
     the discrete maximum principle ($\tilde{q}_1^1 = -1 < \min_i \tilde{q}_i^0$), TVD
     ($\mathrm{TV}(\tilde{q}^1) = 4 > 2 = \mathrm{TV}(\tilde{q}^0)$), and $\ell^1$ contraction
     ($\|\tilde{q}^1 - q^1\|_{\ell^1} = 3 > 1 = \|\tilde{q}^0 - q^0\|_{\ell^1}$) all fail.
  2. **Canonical unshifted Lax–Friedrichs splitting at $\nu = 4/5 < 1$**:
     `Papers.arxiv_2604_06947.erratum_lemma_cfl_laxFriedrichs_counterexample` in
     `Papers/arxiv_2604_06947/StabilityAndErrata.lean` shows the same failure strictly inside the
     CFL stability region ($\nu = 4/5 < 1$) for the canonical unshifted Lax–Friedrichs splitting
     $f^\pm(u) = \frac{1}{2}(f(u) \pm \alpha u) = \pm \frac{1}{2}u$ of $f(u) = 0$ with
     $\alpha = 1$, $\Delta t = 4/5$, $\Delta x = \delta = 1$ on `ZMod 3`: here
     $\phi^\pm(1) = \mathrm{round}(\pm 2/5) = 0$ and $\phi^\pm(2) = \mathrm{round}(\pm 4/5) = \pm 1$,
     so starting from $q_{\mathrm{LF}}^0 = (1, 1, 1) \le \tilde{q}_{\mathrm{LF}}^0 = (1, 2, 1)$
     yields $q_{\mathrm{LF}}^1 = (1, 1, 1)$ and $\tilde{q}_{\mathrm{LF}}^1 = (2, 0, 2)$, again
     violating monotonicity, the discrete maximum principle, TVD, and $\ell^1$ contraction.
- **Sharp repaired formulation**:
  In `Papers/arxiv_2604_06947/StabilityAndErrata.lean`, the exact discrete diagonal CFL condition
  `HasDiscreteCFLSlope ϕPos ϕNeg`,
  $$\bigl(\phi^+(q + 1) - \phi^+(q)\bigr) - \bigl(\phi^-(q + 1) - \phi^-(q)\bigr) \le 1 \qquad \forall q \in \mathbb{Z},$$
  is both necessary and sufficient for monotonicity of the diagonal stencil map
  $q \mapsto q - \phi^+(q) + \phi^-(q)$. Under `Monotone ϕPos`, `Antitone ϕNeg`, and
  `HasDiscreteCFLSlope ϕPos ϕNeg`, `monotone_fqnmStep1D`, `fqnmStep1D_le_sup'`,
  `inf'_le_fqnmStep1D`, `tvInt_fqnmStep1D_le`, and `l1DistInt_fqnmStep1D_le` prove monotonicity,
  the discrete maximum principle, TVD, and Crandall–Tartar $\ell^1$ contraction in full. Moreover,
  `hasDiscreteCFLSlope_of_right_upwind` and `hasDiscreteCFLSlope_of_left_upwind` prove that
  `HasDiscreteCFLSlope` holds automatically under the classical condition $\nu \le 1$ whenever the
  flux is one-sided ($f^- = 0$ or $f^+ = 0$), and the downstream convergence theorem
  `fqnm_convergence_to_kruzkov_entropy_solution` (Theorem 2.7) in `Convergence.lean` is proved
  under this sharp discrete CFL condition (and instantiated on a non-constant Lax–Friedrichs
  transport problem in `fqnm_convergence_nonvacuity_witness`).
