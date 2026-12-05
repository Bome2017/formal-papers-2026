# Ermakov–Painlevé II Symmetry Reduction of a Class of Moving Boundary Problems for a Reciprocal Extended mKdV Equation

## Formalization Notes

1. **Omitted source-term contribution in Equation `(2.8)` (`Colin-San-22ago.tex`, lines 98–100)**:
   - **Statement in source**: Substituting the similarity ansatz $x(y, t) = (t + a)^m \Psi(\xi)$ with $\xi = y / (t + a)^n$ (Equation `(2.7)`) into the extended mKdV equation `(2.6)` with $\nu = -12$ and $\mu = -2$,
     $$x_t + x_{yyy} - 6 x^2 x_y + \lambda (t + a)^{-2} x^{-4} x_y = 0,$$
     the source writes Equation `(2.8)` as
     $$(t + a)^{-3n + 1} \Psi''' - 6 (t + a)^{2m - n + 1} \Psi^2 \Psi' + m \Psi - n \xi \Psi' = 0.$$
   - **Note**: Substituting $x = (t + a)^m \Psi(\xi)$ and $x_y = (t + a)^{m - n} \Psi'(\xi)$ into $\lambda (t + a)^{-2} x^{-4} x_y$ gives
     $$\lambda (t + a)^{-2} \bigl((t + a)^m \Psi(\xi)\bigr)^{-4} (t + a)^{m - n} \Psi'(\xi) = \lambda (t + a)^{-3m - n - 2} \Psi(\xi)^{-4} \Psi'(\xi).$$
     Dividing the PDE by $(t + a)^{m - 1}$ therefore produces the additional term $+\,\lambda (t + a)^{-4m - n - 1} \Psi(\xi)^{-4} \Psi'(\xi)$ on the left-hand side of Equation `(2.8)`, which vanishes identically only when $\lambda = 0$ or $\Psi' \equiv 0$.
   - **Impact on Equation `(2.9)`**: For $m = -1/3$ and $n = 1/3$, the exponent simplifies to $-4m - n - 1 = 0$, so the omitted term becomes $+\,\lambda \Psi(\xi)^{-4} \Psi'(\xi) = \frac{d}{d\xi}\bigl(-\frac{\lambda}{3} \Psi(\xi)^{-3}\bigr)$. Multiplying by $3$ and integrating with respect to $\xi$ recovers Equation `(2.9)` with the term $-\frac{\lambda}{3}\Psi^{-3}$ intact.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2608_00681.eq2_8_printed_form_counterexample` in [`SymmetryReduction.lean`](Papers/arxiv_2608_00681/SymmetryReduction.lean) evaluates the smooth non-vanishing profile $\Psi(\xi) = 1 + \xi$ at $a = 0$, $m = -1/3$, $n = 1/3$, $\lambda = 1$, $t = 1$, $y = 0$, showing that the left-hand side of `(2.6)` equals $-16/3$ while the printed left-hand side of `(2.8)` (multiplied by $(t + a)^{m - 1}$) equals $-19/3$.
     - Amended identity and ODE: `Papers.arxiv_2608_00681.general_similarity_reduction_identity` and `Papers.arxiv_2608_00681.third_order_similarity_ode` in [`SymmetryReduction.lean`](Papers/arxiv_2608_00681/SymmetryReduction.lean) include the exact term $+\,\lambda (t + a)^{-4m - n - 1} \Psi(\xi)^{-4} \Psi'(\xi)$.

## Source & Attribution

- **Title**: *Ermakov-Painleve' II Symmetry Reduction of a Class of Moving Boundary Problems for a Reciprocal Extended mKdV Equation*
- **Author(s)**: Colin Rogers, Sandra Carillo
- **Copyright**: Copyright © 2026 Colin Rogers, Sandra Carillo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00681 (`arXiv:2608.00681v1`); arXiv nlin.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2608.00681v1` (`Colin-San-22ago.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2608_00681` and build directly on `Mathlib` and `PaperLib.Analysis.ODE.Ermakov`.

## Module Map

- [`Papers/arxiv_2608_00681.lean`](Papers/arxiv_2608_00681/): Top-level export module re-exporting all submodules.
- [`Equations.lean`](Papers/arxiv_2608_00681/Equations.lean): Partial derivative operators (`dt`, `dy`, `dyy`, `dyyy`, `dx`, `dxx`, `dxxx`), the nonlinear source term `Δ` (`sourceTerm`), classical solution predicates for the reciprocal extended mKdV equation `(2.1)` (`IsReciprocalExtendedMKdVSolOn`) and extended mKdV equation `(2.6)` (`IsExtendedMKdVSolOn`, `IsSpecializedExtendedMKdVSolOn`), and the Ermakov–Painlevé II ODEs `(2.9)`–`(2.10)` (`IsErmakovPainleveIIProfileOn`, `IsCanonicalWaveErmakovPainleveIIOn`) with equivalences to `ODE.IsErmakovSolOn`.
- [`Reciprocal.lean`](Papers/arxiv_2608_00681/Reciprocal.lean): The reciprocal transformation `(2.3)`–`(2.5)` (`IsReciprocalPotentialOn`, `reciprocalDensity`) and bidirectional equivalence theorems (`forward_reciprocal_extended_mkdv`, `converse_reciprocal_extended_mkdv`) between classical solutions of `(2.1)` and `(2.6)`.
- [`SymmetryReduction.lean`](Papers/arxiv_2608_00681/SymmetryReduction.lean): Similarity reduction `(2.7)` (`similarityVar`, `similarityAnsatz`), general reduction identity `(2.8)` including the missing source contribution when `λ ≠ 0` (`general_similarity_reduction_identity`, `third_order_similarity_ode`), first integral to the Ermakov–Painlevé II ODE `(2.9)` (`similarityAnsatz_solves_specialized_mkdv_of_ermakovPainleveII`, `ermakovPainleveIIProfile_of_similarityAnsatz_sol`), scaling equivalence `(2.10)` (`isErmakovPainleveIIProfileOn_zero_iff_canonicalWave`), counterexample `eq2_8_printed_form_counterexample`, and induced reciprocal similarity profile `(3.4)`–`(3.5)` (`reciprocalSimilarityProfile_solves_pde`).
- [`MovingBoundary.lean`](Papers/arxiv_2608_00681/MovingBoundary.lean): Stefan-type moving boundary problems `(3.1)` and `(3.2)`–`(3.3)` (`movingBoundaryCurve`, `IsExtendedMKdVMovingBoundarySol`, `IsReciprocalMovingBoundarySol`), reciprocal transformation of the boundary conditions (`reciprocalStefanOperator_eq_stefanBoundaryOperator`), exact Ermakov–Painlevé II moving boundary solutions `(3.6)`–`(3.9)` (`ermakovPainleveII_solves_extendedMKdVMovingBoundary`, `ermakovPainleveII_solves_reciprocalMovingBoundary`), exponent/parameter uniqueness (`movingBoundary_exponents_and_params_unique`), and joint non-vacuity witness (`movingBoundary_consistent_parameter_witness`).
- `## Formalization Notes`: Documentation of the omitted source-term contribution in Equation `(2.8)` of `arXiv:2608.00681v1`.

## Correspondence with Compiled Source (`Colin-San-22ago.tex`)

| Paper Equation / Derivation | Lean Declaration(s) |
|:--- |:--- |
| `(2.1)`–`(2.2)` Reciprocal extended mKdV PDE & source `Δ` | `sourceTerm`, `dx_sourceTerm`, `IsReciprocalExtendedMKdVSolOn` |
| `(2.3)`–`(2.6)` Reciprocal transformation to extended mKdV | `IsReciprocalPotentialOn`, `forward_reciprocal_extended_mkdv`, `converse_reciprocal_extended_mkdv` |
| `(2.7)`–`(2.8)` Similarity ansatz & reduced third-order ODE | `similarityVar`, `similarityAnsatz`, `general_similarity_reduction_identity`, `third_order_similarity_ode`, `eq2_8_printed_form_counterexample` |
| `(2.9)` First integral to Ermakov–Painlevé II ODE | `hasDerivAt_ermakovPainleveIIIntegral`, `similarityAnsatz_solves_specialized_mkdv_of_ermakovPainleveII`, `ermakovPainleveIIProfile_of_similarityAnsatz_sol` |
| `(2.10)` Scaling to canonical wave Ermakov–Painlevé II | `IsCanonicalWaveErmakovPainleveIIOn`, `isErmakovPainleveIIProfileOn_zero_iff_canonicalWave`, `isCanonicalWaveErmakovPainleveIIOn_iff_isErmakovSolOn` |
| `(3.1)`–`(3.3)` Extended & reciprocal moving boundary problems | `movingBoundaryCurve`, `IsExtendedMKdVMovingBoundarySol`, `IsReciprocalMovingBoundarySol`, `reciprocalStefanOperator_eq_stefanBoundaryOperator` |
| `(3.4)`–`(3.5)` Induced reciprocal similarity profile | `reciprocalSimilarityProfile`, `reciprocalSimilarityProfile_solves_pde` |
| `(3.6)`–`(3.9)` Exact moving boundary solutions & parameter determination | `ermakovPainleveII_solves_extendedMKdVMovingBoundary`, `ermakovPainleveII_solves_reciprocalMovingBoundary`, `movingBoundary_exponents_and_params_unique`, `movingBoundary_consistent_parameter_witness` |
