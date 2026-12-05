# Ellipsoid Separation in Data-Dependent Time via Infimal Displacement Vectors

Lean 4 formalization of Matthew Hough and Stephen A. Vavasis, *Ellipsoid Separation in Data-Dependent Time via Infimal Displacement Vectors* (`arXiv:2610.33902`).

## Formalization Notes

Source: Matthew Hough and Stephen A. Vavasis, *Ellipsoid Separation in Data-Dependent Time via Infimal Displacement Vectors*, `arXiv:2610.33902` (`esp.tex`).

None.

## Source & Attribution

- **Title**: *Ellipsoid Separation in Data-Dependent Time via Infimal Displacement Vectors*
- **Author(s)**: Matthew Hough, Stephen A. Vavasis
- **Copyright**: Copyright © 2026 Matthew Hough, Stephen A. Vavasis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33902 (`arXiv:2610.33902`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, constructions, lemmas, theorems, and corollaries in `esp.tex` (`arXiv:2610.33902`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Optimization.Conic.SecondOrderCone` and `PaperLib.Optimization.FirstOrder.RestartedFastGradient`):

1. **SOCP formulation of the ellipsoid separation problem**:
   - Affine-image ellipsoids `C_i = {z | ‖A_i⁻¹ (z - c_i)‖ ≤ 1}` and `D_i = {z | ‖B_i⁻¹ (z - d_i)‖ ≤ 1}` in `EuclideanSpace ℝ (Fin d)`, support-function characterizations, and Lorentz second-order cone polar equivalences.
   - Data normalization `(A)` (`IsNormalizedData`), strict separability (`StrictlySeparable`), candidate hyperplane margin `m = (-s + t) / 2` (`candidateMargin`), and convex-hull separation distance `δ_A` (`hullDist`).
   - Product Lorentz cone `C = (C₂^{d+1})^{j+l}` (`prodSOCCone`), self-duality, blockwise orthogonal projection, linear constraint operator `A` (`espOp`), its Hilbert adjoint, `ker A ∩ C = {0}`, coercivity `‖x‖² ≤ 2 ‖A x‖²`, and operator norm bound `‖A‖ ≤ √(3(j + l))`.
2. **PDHG infimal displacement vector & FISTA convergence**:
   - PDHG operator `T` (`pdhgOp`), positive-definite metric quadratic form (`pdhgMetricNormSq`), and characterization of `(0, v_D)` with `v_D = proj_{(A(C))^\circ}(b) = proj_{b - A(C)}(0)` (`espIdvDual`) as the minimum-norm element of `cl(range(Id - T))` (`pdhg_idv_characterization`).
   - FISTA iterates `x_k` (`espFistaX`) and residuals `v_k = b - A x_k` (`espFistaResidual`) for `min_{x ∈ C} (1/2) ‖A x - b‖²` with step size `γ = 1 / ‖A‖²`, proving `v_D = b - A x̄` for every minimizer `x̄` (`espIdvDual_eq_sub_of_isMinOn`), the `O(1 / k²)` residual convergence rate (`fista_residual_norm_sq_le`), and `v_k → v_D` (`tendsto_espFistaResidual`, ).
   - Strict separation by `v_D = (s^*, t^*, w^*)` (`espIdvDual_separates`, ), the approximate separation threshold `‖v_k - v_D‖ < ‖v_D‖² / √18` (`residual_approx_sep_bound`, ), and the support-function separation verification test (`isStrictSeparator_candidateMargin_iff`).
3. **Data-dependent iteration complexity**:
   - Euclidean projection onto the standard simplex (`simplexProj`) via water-filling and the `ℓ¹` residual identities `‖λ^* - λ̂‖₁ = |s^*|` and `‖μ^* - μ̂‖₁ = |t^*|` (`sum_abs_sub_simplexProj_eq`, ).
   - Conic rescaling `x̂ ∈ C` (`hatDualVar`) and `ℓ²` vector difference bounds `‖p̂_i - p^*_i‖ ≤ |λ̂_i - λ^*_i|` and `‖q̂_i - q^*_i‖ ≤ |μ̂_i - μ^*_i|` (`norm_hatP_sub_le`, `norm_hatQ_sub_le`, ).
   - Geometric slab-width lower bound `δ_A ≤ 3 ‖v_D‖` (`hullDist_le_three_mul_norm_espIdvDual`, ), data-dependent residual threshold `‖v_k - v_D‖ < δ_A² / (27 √2)` (`residual_data_sep_bound`, ), and the finite-time FISTA iteration complexity bound `⌈108 √(6(j + l)) / δ_A²⌉` (`fista_iteration_complexity`, `exists_fista_strictSeparator_le_ceil`).

All theorems assume the paper's standing non-degeneracy conditions (`0 < j`, `0 < l`, invertible `A_i, B_i`, normalization `(A)`, and strict separability).

## Module Map

- [`Papers/arxiv_2610_33902.lean`](Papers/arxiv_2610_33902/) (`Papers.arxiv_2610_33902`): Root module re-exporting all submodules.
- [`Papers/arxiv_2610_33902/Defs.lean`](Papers/arxiv_2610_33902/Defs.lean) (`Papers.arxiv_2610_33902.Defs`): Ellipsoids, support-function and Lorentz-cone polar equivalences, normalization `(A)`, strict separability, convex-hull distance `δ_A`, product second-order cones, and SOCP operators.
- [`Papers/arxiv_2610_33902/PDHGAndFISTA.lean`](Papers/arxiv_2610_33902/PDHGAndFISTA.lean) (`Papers.arxiv_2610_33902.PDHGAndFISTA`): PDHG operator and metric norm, dual infimal displacement vector `v_D`, FISTA convergence, IDV strict separation, approximate residual separation, and separation verification.
- [`Papers/arxiv_2610_33902/IterationComplexity.lean`](Papers/arxiv_2610_33902/IterationComplexity.lean) (`Papers.arxiv_2610_33902.IterationComplexity`): Standard simplex projection, conic rescaling, slab-width lower bound, data-dependent residual bound, and main `⌈108 √(6(j + l)) / δ_A²⌉` iteration complexity theorem.
