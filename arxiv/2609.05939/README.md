# Lean 4 Formalization of `arXiv:2609.05939`

## Formalization Notes

This document records two statement discrepancies identified during the Lean 4 formalization of Rahul Barthwal and Rahuldev Ghorai, *"A structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order PDEs"* (`arXiv:2609.05939`, `main.tex`). All referenced counterexamples and amended theorems are formalized and verified in Lean 4 under standard Lean axioms.

---

### 1. Non-strict positivity CFL and strict positivity in `\label{lemma: positivity}`

- **Source location**: `main.tex` (`arXiv:2609.05939`), Lemma `\label{lemma: positivity}` (L1324–1438) and `\label{eq:suff_tstep_positivity}` (L1327–1343).
- **Note**: The lemma statement (L1326) claims strict positivity $u_{\mathbf{j}}^{n+1} > 0$ for all $\mathbf{j}$ assuming $u_{\mathbf{j}}^n > 0$ and the non-strict inequality
  $$\frac{\Delta t}{\Delta x} \max_\alpha \left( |\mathbf{q}_{\mathbf{j}}^{*,\alpha}| + |\mathbf{q}_{\mathbf{j}-\mathbf{e}_\alpha}^{*,\alpha}| + \sqrt{2|\Pi^*_{\mathbf{j}+\mathbf{e}_\alpha} - 2\Pi^*_{\mathbf{j}} + \Pi^*_{\mathbf{j}-\mathbf{e}_\alpha}|} \right) \le \frac{1}{d}\min\{1, u^*_{\mathbf{j}}\}.$$
  The proof in `main.tex` (L1427–1437) only establishes the non-strict lower bound $u_{\mathbf{j}}^{n+1} \ge 0$, and strict positivity fails when the inequality is achieved with equality.
- **Formal counterexample**: `Papers.arxiv_2609_05939.positivity_strict_counterexample` (`Papers/arxiv_2609_05939/ConcreteModels.lean`). Taking $d = 1$, $N = 2$, $\Delta x = 1$, $\Delta t = 1/16$, $\epsilon = 1$, $\gamma = 1$, quadratic potential ($\mathcal{M} \equiv 1$, $\Pi = \mathrm{id}$, $W(u) = u^2/2$, satisfying `AssumptionA P 2 2 (1/2)`), $u^n \equiv u^* \equiv 1/8 > 0$, $q^*_0 = 1$, $q^*_1 = -1$ (with $q^n_j = \frac{21}{16}q^*_j$ and $\psi^n = \psi^* = w^n = w^* = p^n = p^* = 0$), every hypothesis of `\label{lemma: positivity}` holds (with equality in `\label{eq:suff_tstep_positivity}`) together with `CflCondition` and `RepairedCflCondition` ($\theta = 1/2$), yet $u^{n+1}_0 = 0$.
- **Repairs formalized in `Papers/arxiv_2609_05939/Positivity.lean`**:
  1. `Papers.arxiv_2609_05939.scheme_u_nonneg` proves $0 \le u_{\mathbf{j}}^{n+1}$ verbatim under the stated non-strict `PositivityCfl` condition ($\le$).
  2. `Papers.arxiv_2609_05939.scheme_u_pos` proves strict positivity $0 < u_{\mathbf{j}}^{n+1}$ under the tightened strict inequality `StrictPositivityCfl` ($<$).

---

### 2. Missing $\sqrt{d}$ factor in the fifth CFL branch of `\label{thm:eng-stable}` for $d \ge 2$

- **Source location**: `main.tex` (`arXiv:2609.05939`), Theorem `\label{thm:eng-stable}` (`\label{eq:cfl_stability}`, L1052–1078) and proof lines L1305–1316.
- **Note**: In `\label{eq:cfl_stability}` (L1063), the fifth CFL branch reads
  $$4\sqrt{d\gamma}\,\frac{\Delta t}{\Delta x} \le 1 - \theta.$$
  In the proof (L1308–1315), substituting $r_3 = 2\epsilon d \gamma \Delta t$, the discrete inverse inequality $\|\Delta_h \mathbf{p}^*\|_{2,\Delta}^2 \le \frac{4d}{\Delta x^2}\|\nabla_h^+ \mathbf{p}^*\|_{2,\Delta}^2$, and $\|\nabla_h^- \cdot \mathbf{p}^*\|_{2,\Delta}^2 \le d\|\nabla_h^+ \mathbf{p}^*\|_{2,\Delta}^2$ gives
  $$R^{n+1}(\mathbf{p}) \le \epsilon d \gamma^2 \Delta t \left(\frac{16 d^2 \gamma \epsilon \Delta t^2}{\Delta x^2} - 1\right) \sum_{\mathbf{j}} |\nabla_h^+ \mathbf{p}^*|_{\mathbf{j}}^2$$
  (printed on L1315 with coefficient $\gamma^2 \epsilon \Delta t$ and $16 d^3 \gamma \Delta t^2 / \Delta x^2 - 1$ instead of $\epsilon d \gamma^2 \Delta t$ and $16 d^2 \gamma \epsilon \Delta t^2 / \Delta x^2 - 1$). Bounding $16 d^2 \gamma \epsilon (\Delta t / \Delta x)^2 \le 1$ for general $\epsilon \le 1$ requires $4 d \sqrt{\gamma}\,(\Delta t/\Delta x) \le 1 - \theta$ rather than $4\sqrt{d\gamma}\,(\Delta t/\Delta x) \le 1 - \theta$; when $d \ge 2$, the printed bound leaves an extra factor of $d$ inside the parenthesized remainder coefficient.
- **Formal counterexample**: `Papers.arxiv_2609_05939.energy_stability_cfl_counterexample` (`Papers/arxiv_2609_05939/ConcreteModels.lean`). Taking $d = 3$, $N = 2$, $\Delta x = 1$, $\Delta t = 3/160$, $\epsilon = 1$, $\gamma = 48$, $\theta = 1/10$, and quadratic model ($\mathcal{M} \equiv 1$, $\Pi = \mathrm{id}$, $W(u) = u^2/2$, satisfying `AssumptionA P 2 2 (1/2)`), all hypotheses of Theorem `\label{thm:eng-stable}` including `CflCondition` hold (with $4\sqrt{3 \cdot 48}\,\Delta t/\Delta x = 9/10 = 1 - \theta$), yet the left-hand side of `\label{eq:disc_energy-ineq}` is strictly positive.
- **Repairs formalized in `Papers/arxiv_2609_05939/Defs.lean` and `EnergyStability.lean`**:
  1. `RepairedCflCondition` (`Defs.lean`) replaces the fifth branch by $4 d \sqrt{\gamma}\,(\Delta t / \Delta x) \le 1 - \theta$, and `Papers.arxiv_2609_05939.discrete_energy_stability_repaired` (plus `discrete_energy_stability_repaired_normSq` and `discrete_energy_stability_of_contDiff`) establishes `\label{eq:disc_energy-ineq}` for every dimension $d \ge 1$.
  2. In dimension $d = 1$, `CflCondition` and `RepairedCflCondition` coincide, so `Papers.arxiv_2609_05939.discrete_energy_stability_1d` establishes the stated theorem verbatim under `CflCondition`.

## Source & Attribution

- **Title**: *A structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order PDEs*
- **Author(s)**: Rahul Barthwal, Rahuldev Ghorai
- **Copyright**: Copyright © 2026 Rahul Barthwal, Rahuldev Ghorai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05939 (`arXiv:2609.05939`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Formalization Scope

This directory formalizes the numerical analysis results of `arXiv:2609.05939` (`main.tex`) strictly inside `namespace Papers.arxiv_2609_05939`, built on `Mathlib` and the reusable periodic finite-difference foundation `PaperLib.NumericalAnalysis.FiniteDifference.PeriodicGridExt`. Every declaration is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, hypotheses for cited theorems, or `sorry`s.

Two source statement discrepancies were identified and verified with formal counterexamples in `Papers/arxiv_2609_05939/ConcreteModels.lean` alongside adjusted formulations (see `## Formalization Notes` for full details):
- **Positivity**: `Papers.arxiv_2609_05939.positivity_strict_counterexample` refutes strict positivity $u_{\mathbf{j}}^{n+1} > 0$ under the non-strict CFL inequality (`PositivityCfl`). We formalize nonnegativity verbatim (`scheme_u_nonneg`) and strict positivity under the strict inequality `StrictPositivityCfl` (`scheme_u_pos`).
- **Discrete energy stability**: `Papers.arxiv_2609_05939.energy_stability_cfl_counterexample` refutes `\label{eq:disc_energy-ineq}` in $d = 3$ under the printed fifth CFL branch $4\sqrt{d\gamma}\,\Delta t/\Delta x \le 1 - \theta$ (`CflCondition`). We formalize the dimension-repaired CFL condition (`RepairedCflCondition`, $4 d \sqrt{\gamma}\,\Delta t/\Delta x \le 1 - \theta$) for all $d \ge 1$ (`discrete_energy_stability_repaired`), as well as the verbatim 1D theorem under `CflCondition` (`discrete_energy_stability_1d`).

In Section `\label{sec:numerics}`, the analytical regularized mobility (`regMobility`) and 1D test initial profiles (`u0First`–`u0Fourth`) are verified, while the empirical PDE simulation runs and comparison plots (`Figures/*.jpg`) are experimental benchmarks outside the theorem-proving scope.

---

## Module Structure

- `Papers/arxiv_2609_05939.lean` — root module exporting all formalization leaves.
- `Papers/arxiv_2609_05939/Defs.lean` — `ModelParams`, `AssumptionA`, `GridState`, `SchemeParams`, `PredictorStep`, `CorrectorStep`, `ImexStep`, `localEnergy`, `discreteEnergy`, `CflCondition`, `RepairedCflCondition`, `WellPreparedDiscreteFamily`, and `WellPreparedFamily`.
- `Papers/arxiv_2609_05939/Existence.lean` — Lemma `\label{lemma: num_existence}` (homogeneous kernel triviality and unique predictor/corrector solvability).
- `Papers/arxiv_2609_05939/Solvability.lean` — Section `\label{sec:solvability}` ($w^*$ elimination via $L_w$, positive definiteness of $L_w, L_w^{-1}, A_{\psi^*}, A_{\mathbf{q}^*}$, and the reduced coupled $(\psi^*, \mathbf{q}^*)$ system).
- `Papers/arxiv_2609_05939/CombinedScheme.lean` — combined IMEX equations, finite-difference bounds, Lipschitz bounds from `AssumptionA`, `SchemeParams.withEps`, and `AsymptoticExpansion`.
- `Papers/arxiv_2609_05939/AsymptoticLimits.lean` — formal relaxation-limit equations (`\label{eq:limit_scheme_tog}`–`\label{eq:q_updt_tog-lim1}`) and $\psi^*, w^*$ eliminations.
- `Papers/arxiv_2609_05939/AsymptoticFlux.lean` — weighted SBP coercivity, invertibility (`apFluxEquiv`), and $\mathcal{O}(\Delta x) + \mathcal{O}(\epsilon)$ flux consistency.
- `Papers/arxiv_2609_05939/AsymptoticPreserving.lean` — discrete gradient defect propagation and Theorem `[AP property]` (`asymptotic_preserving_property`).
- `Papers/arxiv_2609_05939/LocalEnergy.lean` — Taylor remainder formula for $W$ and Lemma `\label{lemma: local_energy_id}` (`local_energy_id`).
- `Papers/arxiv_2609_05939/EnergyStability.lean` — five remainder non-positivity bounds (`remainderU`–`remainderP`) and Theorem `\label{thm:eng-stable}` (`discrete_energy_stability_repaired`, `discrete_energy_stability_1d`).
- `Papers/arxiv_2609_05939/Positivity.lean` — Lemma `\label{lemma: positivity}` (`scheme_u_nonneg`, `scheme_u_pos`).
- `Papers/arxiv_2609_05939/ConcreteModels.lean` — formalization notes counterexamples (`positivity_strict_counterexample`, `energy_stability_cfl_counterexample`), joint nonlinear witness (`joint_stability_positivity_witness`), and `\label{sec:numerics}` profile checks.
- Reusable foundation: `PaperLib/NumericalAnalysis/FiniteDifference/PeriodicGridExt.lean` (`PeriodicDiffGrid`, `gradFwd`, `divBwd`, `laplacian`, `vecLaplacian`, discrete inner products/norms, summation by parts, and inverse estimates).

---

## Mapping of Source Results

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2609_05939`) | Status |
|:--- |:--- |:--- |
| `\label{assumption.A}`, `\label{def:well-prepared_init}` | `AssumptionA`, `WellPreparedDiscreteFamily`, `WellPreparedFamily` | Formalized (`Defs.lean`) |
| `\label{eq:semi-imp}`, `\label{eq:eng_id}` | `PredictorStep`, `CorrectorStep`, `ImexStep`, `localEnergy`, `discreteEnergy` | Formalized (`Defs.lean`) |
| `\label{lemma: num_existence}` | `HomogeneousPredictorStep`, `predictorStep_existsUnique`, `imexStep_existsUnique`, `imexStep_next_existsUnique` | Formalized (`Existence.lean`) |
| Theorem `[AP property]` | `CombinedImexStep`, `AsymptoticExpansion`, `limit_scheme_*`, `apFluxEquiv`, `limit_flux_consistency_O_dx_eps`, `limit_p_sub_grad_u_*`, `asymptotic_preserving_property` | Formalized (`CombinedScheme`, `AsymptoticLimits`, `AsymptoticFlux`, `AsymptoticPreserving`) |
| `\label{lemma: local_energy_id}` | `exists_potential_taylor_uMid`, `localRemainder`, `local_energy_id` | Formalized (`LocalEnergy.lean`) |
| `\label{thm:eng-stable}` | `remainderU`–`remainderP`, `discrete_energy_stability_repaired`, `discrete_energy_stability_1d`, `energy_stability_cfl_counterexample` | Repaired for $d \ge 1$; verbatim for $d = 1$; $d = 3$ counterexample in `## Formalization Notes` |
| `\label{lemma: positivity}` | `PositivityCfl`, `StrictPositivityCfl`, `scheme_u_nonneg`, `scheme_u_pos`, `positivity_strict_counterexample` | Repaired (`≥ 0` under `PositivityCfl`; `> 0` under `StrictPositivityCfl`); counterexample in `## Formalization Notes` |
| `\label{sec:solvability}` | `L_w_posDef`, `L_w_inv_posDef`, `wstar_recovery`, `A_psi_posDef`, `A_q_posDef`, `predictorStep_iff_coupledSystem`, `coupledSystem_existsUnique` | Formalized (`Solvability.lean`) |
| `\label{sec:numerics}` initial profiles & mobility | `regMobility_pos`, `regMobility_le`, `u0First_*`–`u0Fourth_*` | Analytic profiles verified (`ConcreteModels.lean`) |
