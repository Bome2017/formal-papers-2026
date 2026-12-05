# Formalization of `arXiv:2604.10265v1`

## Formalization Notes

Source file: `20260330_Rezounenko_SDD-nonuniq_5-preprint.tex` (`arXiv:2604.10265v1`, Alexander Rezounenko, *On the non-uniqueness of continuous solutions to differential equations with a discrete state-dependent delay*, March 30, 2026).

### 1. Local vs. Global Scope of Proposition 2 (Section 3, Eq. (23))

- **Location in preprint**: Section 3, Proposition 2 (Eq. (23), lines 781–793) and Proof of Proposition 2 (lines 808–849).
- **Statement in preprint**: Proposition 2 assumes that $F : D \times D \to \mathbb{R}^n$ is locally Lipschitz continuous, $g : D \to \mathbb{R}^+$ has a locally Lipschitz continuous derivative, and
  $$\langle g'(\varphi(0)), F(\varphi(0), \varphi(-g(\varphi(0)))) \rangle \neq 1 \quad (23)$$
  at $t = 0$, and concludes globally without horizon restriction that *"solutions of (1) with continuous initial functions $\varphi$ are unique."*
- **Mathematical issue**: Condition (23) is imposed only at the initial state $(\varphi(0), \varphi(-g(\varphi(0))))$ at $t = 0$. Consequently, the proof in lines 808–849 establishes strict monotonicity of $s(t) = t - g(x(t))$ and uniqueness via the inverse-delay ODE $\frac{dw}{ds} = G(s, w)$ only on a small initial interval $[0, \widehat{\alpha}]$ (with $\widehat{\alpha} \in (0, \widetilde{\alpha}]$) where $1 - \langle g'(x(t)), F(x(t), \varphi(s(t))) \rangle$ remains bounded away from $0$. At a later time $t_1 > 0$, a solution can enter the locus where $\langle g'(x(t_1)), F(x(t_1), \varphi(s(t_1))) \rangle = 1$ (so $\dot{s}(t_1) = 0$) and undergo waiting-time branching (cf. Section 4, Item 2(c), line 884).
- **Counterexample (`Papers.arxiv_2604_10265.MonotoneDelayCounterexample`)**:
  - Take $E = \mathbb{R}$, $D = (-1, 1)$ (`prop2CounterDomain`), $h = 2$, globally affine $F(x, y) = -1 + 2y$ (`prop2CounterRHS`), globally affine $g(x) = 1 - x$ (`prop2CounterDelay`, $g'(x) = -1$, mapping $D$ into $[0, 2]$), and continuous initial history $\varphi : [-2, 0] \to D$ (`prop2CounterIC`) defined by $\varphi(\theta) = 1/2$ on $[-2, -1]$, $\varphi(\theta) = \sqrt{-3/4 - \theta}$ on $[-1, -3/4]$, $\varphi(\theta) = \sqrt{\theta + 3/4}$ on $[-3/4, -1/2]$, and $\varphi(\theta) = -\theta$ on $[-1/2, 0]$.
  - At $t = 0$, $\varphi(0) = 0$, $g(\varphi(0)) = 1$, $\varphi(-g(\varphi(0))) = 1/2$, and $\langle g'(\varphi(0)), F(\varphi(0), \varphi(-g(\varphi(0)))) \rangle = (-1)\cdot 0 = 0 \neq 1$ (`prop2Counter_cond15`).
  - Both $x_{\mathrm{red}}$ (`prop2CounterRed`) and $x_{\mathrm{yel}}$ (`prop2CounterYellow`) satisfy `IsSDDSolOn` on $[-2, 3/4]$ (`prop2CounterRed_isSDDSolOn`, `prop2CounterYellow_isSDDSolOn`), follow $-t^2$ on $[0, 1/2]$ (reaching $x(1/2) = -1/4$ and $s(1/2) = -3/4$ with $\dot{s}(1/2) = 0$), and bifurcate for $t \in [1/2, 3/4]$ into $x_{\mathrm{red}}(t) = -1/4 - (t - 1/2)$ (with constant $s_{\mathrm{red}}(t) \equiv -3/4$) and $x_{\mathrm{yel}}(t) = -1/4 - (t - 1/2) + (t - 1/2)^2$ (with $s_{\mathrm{yel}}(t) = -3/4 + (t - 1/2)^2$), giving $x_{\mathrm{red}}(3/4) = -1/2 \neq -7/16 = x_{\mathrm{yel}}(3/4)$ (`prop2Counter_nonunique`).
- **Amended statements**:
  1. `Papers.arxiv_2604_10265.proposition2_local_uniqueness` (`Papers/arxiv_2604_10265/BallUniqueness.lean`): under the exact hypotheses of Proposition 2, there exists $\widehat{\alpha} > 0$ such that any two continuous SDD solutions $x_1, x_2$ on $[-h, T_1]$ and $[-h, T_2]$ coincide on $[-h, \min(\widehat{\alpha}, T_1, T_2)]$.
  2. `Papers.arxiv_2604_10265.uniqueness_of_delayedArg_in_ball` and `Papers.arxiv_2604_10265.uniqueness_of_trajectories_in_ball` (`Papers/arxiv_2604_10265/BallUniqueness.lean`): global uniqueness holds on $[-h, \min(T_1, T_2)]$ whenever delayed values (or trajectories) stay inside a region $U \subseteq D$ on which $\langle g'(x), F(x, y) \rangle \neq 1$ for all $x \in D$ and $y \in U$ (specializing to Proposition 1 `proposition1_winston_uniqueness` and Remark 8 `remark17_extended_winston_uniqueness`).

## Source & Attribution

- **Title**: *On the non-uniqueness of continuous solutions to differential equations with a discrete state-dependent delay*
- **Author(s)**: Alexander Rezounenko
- **Copyright**: Copyright © 2026 Alexander Rezounenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10265 (`arXiv:2604.10265v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Complete Lean 4 formalization of the definitions, examples, color classification, extended-graph geometry, red-solution rigidity and uniqueness theorems, local Schauder existence, strictly monotone delay ODE reduction, local uniqueness criteria, and Winston ball-uniqueness theorems in Alexander Rezounenko's `arXiv:2604.10265v1` (`20260330_Rezounenko_SDD-nonuniq_5-preprint.tex`).

All declarations reside strictly inside `namespace Papers.arxiv_2604_10265` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

- [`Papers/arxiv_2604_10265.lean`](Papers/arxiv_2604_10265/) — Top-level barrel module re-exporting all submodules.
- [`Papers/arxiv_2604_10265/Defs.lean`](Papers/arxiv_2604_10265/Defs.lean) — Core definitions (`sddDelayedArg`, `IsSDDSolOn`, `IsSDDSolIci`, `IsSimpleSDDSolOn`, `IsSimpleSDDSolIci`), integral equivalence (`isSDDSolOn_iff_integral`), regularity (`IsSDDSolOn.hasDerivAt_Ioo`, `IsSDDSolOn.contDiffOn_Ioo`), red/yellow/blue delay classifications (`IsRedDelayOn`, `IsYellowDelayOn`, `IsBlueDelayOn`) and Section 2.4, Remark 2, and extended graphs (`sddExtendedGraph`, `sddExtendedGraph_mem_surface`, and **Theorem 1** `sddExtendedGraph_mem_plane_of_affineOn`).
- [`Papers/arxiv_2604_10265/ClassicalExamples.lean`](Papers/arxiv_2604_10265/ClassicalExamples.lean) — Section 2.1 Driver (1963) example (`driverRHS`, `driverIC`, `driverYr`, `driverYy`, `driver_nonunique`, `driver_not_isBlueDelayOn`) and Section 2.2 Rezounenko (2010) three-color example (`rez2010RHS`, `rez2010IC`, `rez2010Xr`, `rez2010Xy`, `rez2010Xb`, `rez2010_three_solutions`).
- [`Papers/arxiv_2604_10265/KeyExample.lean`](Papers/arxiv_2604_10265/KeyExample.lean) — Section 2.3 Example 3 (`keyExampleRHS`, `keyExampleIC`, `keyExampleRed`, `keyExampleYellowTau`, `keyExampleBlueTau`, `keyExample_uncountable_solutions`), Section 2.4 color theorems, Section 2.6 **Corollary 1** (`keyExampleRed_extendedGraph_mem_plane`, `keyExampleYellowTau_extendedGraph_mem_plane`, `keyExampleBlueTau_extendedGraph_mem_plane`), and Section 4 Item 1 (`keyExample_immediate_nonuniqueness`, `keyExample_waitingTime_nonuniqueness`).
- [`Papers/arxiv_2604_10265/RedSolutions.lean`](Papers/arxiv_2604_10265/RedSolutions.lean) — Section 2.5 **Lemma RS** (`isRedDelayOn_iff_const_and_linear`, `not_isRedDelayOn_of_not_affineOn`), **Corollaries RS** (`linRedSol_unique`), Remarks 3–6, multi-delay red-profile rigidity (`multiDelay_red_profile_and_linear`), and **Lemma 1** general-system uniqueness of red solutions (`eqOn_of_isSDDSolOn_isRedDelayOn_of_locallyLipschitzOn`, `eqOn_Ici_of_isSDDSolIci_isRedDelayOn_of_locallyLipschitzOn`).
- [`Papers/arxiv_2604_10265/LocalExistence.lean`](Papers/arxiv_2604_10265/LocalExistence.lean) — Uniform local horizon and Schauder fixed-point existence for continuous initial histories (`exists_uniform_horizon_of_continuousOn`, `exists_isSDDSolOn_local`, `exists_isSDDSolOn_and_ball_confinement`).
- [`Papers/arxiv_2604_10265/MonotoneDelay.lean`](Papers/arxiv_2604_10265/MonotoneDelay.lean) — Section 3 Equation (25) (`IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici`, `IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici_of_nonpos`), strict monotonicity and barrier lemmas (`strictMonoOn_delayedArg_of_deriv_ge`, `strictAntiOn_delayedArg_of_deriv_le`, `nonpos_of_deriv_right_neg_when_nonpos`, `nonneg_of_deriv_right_pos_when_nonneg`), and inverse-delay ODE local uniqueness (`local_uniqueness_via_inverse_delay`).
- [`Papers/arxiv_2604_10265/BallUniqueness.lean`](Papers/arxiv_2604_10265/BallUniqueness.lean) — Zero-delay yellow local uniqueness (`local_uniqueness_of_zero_delay_yellow`), **Proposition 2** local uniqueness (`proposition2_local_uniqueness`), trajectory-confinement uniqueness (`uniqueness_of_delayedArg_in_ball`, `uniqueness_of_trajectories_in_ball`), **Remark 8** (`remark17_extended_winston_local_uniqueness`, `remark17_extended_winston_uniqueness`), and **Proposition 1** / Winston (1974) Theorem 3.1 (`proposition1_winston_local_uniqueness`, `proposition1_winston_uniqueness`).
- [`Papers/arxiv_2604_10265/MonotoneDelayCounterexample.lean`](Papers/arxiv_2604_10265/MonotoneDelayCounterexample.lean) — Explicit scalar counterexample (`prop2Counter_nonunique`) showing that Proposition 2 holds locally (`proposition2_local_uniqueness`) rather than globally on arbitrary intervals $[0, T]$; see `## Formalization Notes`.

## Source-to-Formalization Correspondence

| Preprint Reference | Lean 4 Declaration(s) | Module |
|---|---|---|
| Section 1, Eq. (1)–(3) | `sddDelayedArg`, `IsSDDSolOn`, `IsSDDSolIci`, `IsSimpleSDDSolOn`, `IsSimpleSDDSolIci` | `Defs.lean` |
| Section 2.1, Eq. (4)–(6) (Driver 1963) | `driverRHS`, `driverIC`, `driverYr`, `driverYy`, `driver_nonunique`, `driver_not_isBlueDelayOn` | `ClassicalExamples.lean` |
| Section 2.2, Eq. (7)–(9), Remark 1 (Rezounenko 2010) | `rez2010RHS`, `rez2010IC`, `rez2010Xr`, `rez2010Xy`, `rez2010Xb`, `rez2010_three_solutions` | `ClassicalExamples.lean` |
| Section 2.3, Example 3, Eq. (10)–(15) | `keyExampleRHS`, `keyExampleIC`, `keyExampleRed`, `keyExampleYellowTau`, `keyExampleBlueTau`, `keyExample_uncountable_solutions` | `KeyExample.lean` |
| Section 2.4, Remark 2 | `IsYellowDelayOn`, `IsBlueDelayOn`, `IsRedDelayOn` (and mutual exclusivity / constant-delay lemmas) | `Defs.lean`, `KeyExample.lean` |
| Section 2.5, Lemma RS, Corollaries RS, Remarks 3–6, Eq. (16)–(18), and Lemma 1 | `isRedDelayOn_iff_const_and_linear`, `not_isRedDelayOn_of_not_affineOn`, `linRedSol_unique`, `multiDelay_red_profile_and_linear`, `eqOn_of_isSDDSolOn_isRedDelayOn_of_locallyLipschitzOn`, `eqOn_Ici_of_isSDDSolIci_isRedDelayOn_of_locallyLipschitzOn` | `RedSolutions.lean` |
| Section 2.6, Theorem 1 | `sddExtendedGraph`, `sddExtendedGraph_mem_surface`, `sddExtendedGraph_mem_plane_of_affineOn` | `Defs.lean` |
| Section 2.6, Corollary 1, Eq. (19)–(21) | `keyExampleRed_extendedGraph_mem_plane`, `keyExampleYellowTau_extendedGraph_mem_plane`, `keyExampleBlueTau_extendedGraph_mem_plane` | `KeyExample.lean` |
| Section 3, Proposition 1, Eq. (22) (Winston 1974 Thm 3.1) | `proposition1_winston_local_uniqueness`, `proposition1_winston_uniqueness` | `BallUniqueness.lean` |
| Section 3, Proposition 2, Eq. (23) | `proposition2_local_uniqueness`, `prop2Counter_nonunique` | `BallUniqueness.lean`, `MonotoneDelayCounterexample.lean` |
| Section 3, Remark 8, Eq. (24) | `remark17_extended_winston_local_uniqueness`, `remark17_extended_winston_uniqueness` | `BallUniqueness.lean` |
| Section 3, Eq. (25) | `IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici`, `IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici_of_nonpos`, `local_uniqueness_via_inverse_delay` | `MonotoneDelay.lean` |
| Section 4, Items 1 & 2(c) | `keyExample_immediate_nonuniqueness`, `keyExample_waitingTime_nonuniqueness`, `uniqueness_of_delayedArg_in_ball`, `uniqueness_of_trajectories_in_ball` | `KeyExample.lean`, `BallUniqueness.lean` |
