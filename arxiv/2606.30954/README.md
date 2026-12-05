# Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces

Lean 4 formalization of Mujahid Abbas, Alemayehu G. Negash, and Meaza F. Bogale, *"Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces"* (`arXiv:2606.30954`).

## Formalization Notes

Formalization notes for Mujahid Abbas, Alemayehu G. Negash, and Meaza F. Bogale, *"Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces"* (`arXiv:2606.30954`, `Perimetric_Contractions_and_Their_Iterates.tex`).

### 1. Exact Graphic Contraction Constant and Threshold in Theorem `thm:main_nonperiodic`

- **Source location**: `Perimetric_Contractions_and_Their_Iterates.tex`, Section 3, Theorem `\label{thm:main_nonperiodic}` (lines 438–479; also summarized in the Abstract, line 48, and Introduction, line 96).
- **Note**: The theorem states that if $(X, d)$ is a complete $b$-metric space with constant $s \ge 1$ and $|X| \ge 3$, and $f : X \to X$ is an MCPT with constant $q \in [0, 1)$ having no periodic points of prime period $2$, then there exists $n_0 \in \mathbb{N}$ such that for all $n \ge n_0$ with $s q^n < 1$, the iterate $f^n$ is a continuous graphic contraction with exact coefficient
  $$\lambda_n = \frac{s q^n}{1 - s q^n} < 1.$$
  In Step 2 of the proof (lines 460–465), when $(x, f^n x, f^{2n} x)$ are mutually distinct, the proof applies the perimeter contraction inequality $n$ times to the consecutive triples $(f^k x, f^{k+n} x, f^{k+2n} x)$ for $0 \le k < n$. However, an orbit starting at $x$ can reach a fixed point $x^*$ at an intermediate iterate $T \in (n, 2n)$, in which case $f^k(f^n x) = f^{k+n} x = x^* = f^{k+2n} x = f^k(f^{2n} x)$ for $k = T - n \in (0, n)$, so the triple $(f^k x, f^{k+n} x, f^{k+2n} x)$ is no longer mutually distinct. As a consequence, both the exact formula $\lambda_n = \frac{s q^n}{1 - s q^n}$ and the threshold condition $s q^n < 1$ alone can fail.
- **Compiling counterexamples** (`Papers/arxiv_2606_30954/ErrataCounterexamples.lean`):
  1. `not_isGraphicContractionWith_lambda_fourPtShiftMap_sq`: On `Fin 4` ($|X| = 4 \ge 3$) equipped with the complete metric `fourPtSharpDist` ($s = 1$; $d(2, 3) = 1$, $d(1, 2) = d(1, 3) = 5 / 2$, $d(0, 1) = d(0, 2) = d(0, 3) = 31 / 4$), the map `fourPtShiftMap` ($0 \mapsto 1 \mapsto 2 \mapsto 3 \mapsto 3$) has unique fixed point $3$, no periodic points of prime period $2$, and satisfies the MCPT condition with $q = 1 / 3$ (`isMCPTWith_fourPtSharpDist`). At $n = 2$, $s q^2 = 1 / 9 < 1 / 2 < 1$, yet
     $$d(f^2(0), f^4(0)) = d(2, 3) = 1 > \frac{31}{32} = \frac{s q^2}{1 - s q^2}\, d(0, f^2(0)).$$
  2. `not_isGraphicContraction_fourPtShiftMap_sq`: On `Fin 4` equipped with the complete metric `fourPtThresholdDist` ($s = 1$; $d(2, 3) = 1$, $d(1, 2) = d(1, 3) = 3 / 4$, $d(0, 1) = d(0, 2) = d(0, 3) = 1$), `fourPtShiftMap` is an MCPT with $q = 10 / 11$ (`isMCPTWith_fourPtThresholdDist`), so $s q^2 = 100 / 121 < 1$, yet
     $$d(f^2(0), f^4(0)) = d(2, 3) = 1 = d(0, 2) = d(0, f^2(0)),$$
     so $f^2$ is not a graphic contraction for any constant $\lambda \in [0, 1)$.
- **Amended formalization**: `exists_threshold_graphicContraction_iterate_of_isMCPT` (`Papers/arxiv_2606_30954/Iterates.lean`) splits the analysis according to whether the orbit hits a fixed point before $2n$ (`dist_iterate_two_mul_le_of_fixedPt_between` vs. `dist_iterate_two_mul_le_of_no_fixedPt_below`), proving that there exists $n_0 \ge 1$ such that for all $n \ge n_0$ (specifically whenever $2 s (s + 1)^3 q^n < 1$), $s q^n < 1$ and $f^n$ is a continuous graphic contraction with constant
  $$\mu_n = \frac{(s + 1)^3 q^n}{2 - (s + 1)^3 q^n} \in [0, 1) \quad \text{satisfying} \quad s \mu_n < 1,$$
  which suffices to deduce `exists_isFixedPt_and_convergesTo_of_isMCPT` and `exists_isFixedPt_of_isMCPT`.

### 2. Exponent Range in Example `ex:shift_map`, Claim 3

- **Source location**: `Perimetric_Contractions_and_Their_Iterates.tex`, Section 3, Example `\label{ex:shift_map}`, Claim 3 (lines 513–576).
- **Note**: Claim 3 states that for every fixed $p \ge 1$, the shift map $f(x_0) = x_0$, $f(x_n) = x_{n - 1}$ ($n \ge 1$) is an MCPT on $(X, d_b)$ where $d_b(x, y) = (d(x, y))^p$. In the verification of the core case $k \le 4$ (lines 566–571), the proof evaluates the triple $(x_0, x_1, x_4)$ and states that all $\binom{5}{3} = 10$ triples in $\{x_0, \ldots, x_4\}$ have perimeter ratio strictly less than $1$. However, on the triple $(x_0, x_1, x_3)$ with image $(x_0, x_0, x_2)$, the perimeter ratio is
  $$R(0, 1, 3) = \frac{P(x_0, x_0, x_2)}{P(x_0, x_1, x_3)} = \frac{2 \cdot 14^p}{2 \cdot 10^p + 15^p},$$
  which is strictly less than $1$ if and only if $2 \cdot 14^p < 2 \cdot 10^p + 15^p$. For $p = 3$,
  $$P(f(x_0), f(x_1), f(x_3)) = 2 \cdot 14^3 = 5488 > 5375 = 2 \cdot 10^3 + 15^3 = P(x_0, x_1, x_3).$$
- **Compiling counterexample**: `not_isMCPT_shiftBMetric_three` (`Papers/arxiv_2606_30954/ErrataCounterexamples.lean`) proves `¬ IsMCPT (shiftBMetric 3) shiftMap`.
- **Amended formalization**: `isMCPT_shiftBMetric_of_lt` (`Papers/arxiv_2606_30954/ShiftExample.lean`) proves that `shiftMap` is an MCPT on $(\mathbb{N}, \mathrm{shiftBMetric}\ p)$ for every $p \ge 1$ satisfying $2 \cdot 14^p < 2 \cdot 10^p + 15^p$, and `isMCPT_shiftBMetric_of_mem_Icc` deduces that this holds for all $p \in [1, 2]$ (including $s = 1$ at $p = 1$ and $s = 2$ at $p = 2$, where the standard triangle inequality fails).

## Source & Attribution

- **Title**: *Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces*
- **Author(s)**: Mujahid Abbas, Alemayehu G. Negash, Meaza F. Bogale
- **Copyright**: Copyright © 2026 Mujahid Abbas, Alemayehu G. Negash, Meaza F. Bogale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30954 (`arXiv:2606.30954`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, propositions, lemmas, theorems, corollaries, and examples in `Perimetric_Contractions_and_Their_Iterates.tex` (`arXiv:2606.30954`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using the canonical $b$-metric carriers `BMetric.IsBMetric`, `BMetric.IsComplete`, `BMetric.ConvergesTo`, and `BMetric.inducedTopology` (`PaperLib.Topology.BMetricSpace`) together with `Mathlib.Dynamics.FixedPoints` and `Mathlib.Dynamics.PeriodicPts`.

Two statement discrepancies in the source preprint are documented with compiling counterexamples in `## Formalization Notes` and [`Papers/arxiv_2606_30954/ErrataCounterexamples.lean`](Papers/arxiv_2606_30954/ErrataCounterexamples.lean) and proved in sharp amended form:

1. **Threshold and graphic-contraction coefficient for higher iterates without 2-cycles (`thm:main_nonperiodic`)**: When a Picard orbit enters a fixed point at an intermediate index $n < T < 2n$, both the exact formula $\lambda_n = \frac{s q^n}{1 - s q^n}$ and the threshold $s q^n < 1$ alone can fail (`not_isGraphicContractionWith_lambda_fourPtShiftMap_sq`, `not_isGraphicContraction_fourPtShiftMap_sq`). Theorem `exists_threshold_graphicContraction_iterate_of_isMCPT` proves that for all $n \ge n_0$ with $2 s (s + 1)^3 q^n < 1$, $f^n$ is a continuous graphic contraction with constant $\mu_n = \frac{(s+1)^3 q^n}{2 - (s+1)^3 q^n}$ satisfying $s \mu_n < 1$.
2. **Exponent range in the discrete-growth shift example (`ex:shift_map`, Claim 3)**: At $p = 3$, the shift map fails the perimeter contraction inequality on the triple $(0, 1, 3)$ (`not_isMCPT_shiftBMetric_three`). Theorem `isMCPT_shiftBMetric_of_lt` establishes the sharp condition $2 \cdot 14^p < 2 \cdot 10^p + 15^p$ (which holds in particular for all $p \in [1, 2]$, `isMCPT_shiftBMetric_of_mem_Icc`).

## Module Map

| Module | Paper Sections & Labels | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2606_30954/Definitions.lean`](Papers/arxiv_2606_30954/Definitions.lean) | §2 (`def:bmetric`, `lem:tracking`, `def:wpo`, `def:graphic`, `thm:graphic_basic`, `eq:cauchy_estimate`, `def:mcpT`, `lem:perimeter_relations`) | `t2Space_inducedTopology`, `continuous_iff_convergesTo`, `IsWeaklyPicard`, `IsGraphicContractionWith`, `IsGraphicContraction`, `HasClosedGraph`, `dist_iterate_add_le_sq_of_graphic`, `graphicContraction_fixedPt_and_convergesTo`, `bTrianglePerimeter`, `IsMCPTWith`, `IsMCPT`, `dist_lt_bTrianglePerimeter`, `bTrianglePerimeter_le_mul_add` |
| [`Papers/arxiv_2606_30954/ContinuityAndPeriods.lean`](Papers/arxiv_2606_30954/ContinuityAndPeriods.lean) | §2 (`lem:no_period_gt2`), §3 (`prop:continuity`, `lem:atmost2fixed`, `rem:fix_iter`, `thm:no_fixed_with_2cycle`, `cor:dichotomy`, `cor:exactly_two_periodic`) | `minimalPeriod_le_two_of_isMCPT`, `seqContinuous_of_isMCPT`, `continuous_of_isMCPT`, `encard_fixedPoints_le_two_of_isMCPT`, `ncard_fixedPoints_le_two_of_isMCPT`, `fixedPoints_iterate_eq_of_isMCPT`, `not_isFixedPt_and_minimalPeriod_eq_two_of_isMCPT`, `periodicPts_dichotomy_of_isMCPT`, `periodicPts_eq_pair_of_minimalPeriod_eq_two`, `ncard_periodicPts_eq_two_of_minimalPeriod_eq_two` |
| [`Papers/arxiv_2606_30954/Iterates.lean`](Papers/arxiv_2606_30954/Iterates.lean) | §3 (`thm:main_nonperiodic` repaired, `cor:fixedpoint`, `cor:periodic_atmost2`, `thm:even_iterates`) | `exists_threshold_graphicContraction_iterate_of_isMCPT`, `exists_isFixedPt_and_convergesTo_of_isMCPT`, `exists_isFixedPt_of_isMCPT`, `one_le_ncard_fixedPoints_and_le_two_of_isMCPT`, `exists_periodicPt_minimalPeriod_le_two_of_isMCPT`, `exists_threshold_graphicContraction_even_iterate_of_isMCPT` |
| [`Papers/arxiv_2606_30954/Examples.lean`](Papers/arxiv_2606_30954/Examples.lean) | §2 (`ex:identity`, `ex:not_graphic`), §3 (`rem:optimal_fixed`, `ex:2cycle`, `ex:even_iterates`) | `id_isGraphicContraction`, `not_isMCPT_iterate_id`, `threePtBMetric`, `isBMetric_two_threePtBMetric`, `notGraphicMap`, `isMCPTWith_notGraphicMap`, `not_isGraphicContraction_notGraphicMap`, `twoFixedMap`, `ncard_fixedPoints_twoFixedMap`, `twoCycleMap`, `not_isGraphicContraction_twoCycleMap_odd`, `isGraphicContractionWith_twoCycleMap_even` |
| [`Papers/arxiv_2606_30954/ShiftExample.lean`](Papers/arxiv_2606_30954/ShiftExample.lean) | §3 (`ex:shift_map`, Claims 1–5) | `shiftDist`, `isBMetric_one_shiftDist`, `shiftBMetric`, `isBMetric_shiftBMetric`, `isComplete_shiftBMetric`, `shiftMap`, `isMCPT_shiftBMetric_of_lt`, `isMCPT_shiftBMetric_of_mem_Icc`, `not_isGraphicContraction_shiftMap`, `not_isGraphicContraction_shiftMap_sq`, `isGraphicContractionWith_shiftMap_cube` |
| [`Papers/arxiv_2606_30954/ErrataCounterexamples.lean`](Papers/arxiv_2606_30954/ErrataCounterexamples.lean) | §3 (`thm:main_nonperiodic` & `ex:shift_map` Claim 3 counterexamples) | `fourPtSharpDist`, `not_isGraphicContractionWith_lambda_fourPtShiftMap_sq`, `fourPtThresholdDist`, `not_isGraphicContraction_fourPtShiftMap_sq`, `not_isMCPT_shiftBMetric_three` |
| [`Papers/arxiv_2606_30954.lean`](Papers/arxiv_2606_30954/) | Root entry point | Re-exports all modules in `Papers.arxiv_2606_30954` |
