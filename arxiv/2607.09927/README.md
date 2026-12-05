# A λ-Resonance Theorem for Constrained QAOA: Spectral Structure and Recurrence Bounds

Lean 4 formalization of the mathematical theory (Sections 2–3 and the disjoint one-hot uniform-baseline identity of Section 5) of Krit Grover, *A λ-Resonance Theorem for Constrained QAOA: Spectral Structure and Recurrence Bounds* (`arXiv:2607.09927`, DOI `10.1088/2058-9565/aebe5b`).

## Scope

All 14 compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 2 and 3 of `arXiv:2607.09927`—including a self-contained proof of Bernstein's inequality for entire functions of exponential type (Lemma 2, Boas 1954)—are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Sections 4 and 5 report exact-statevector numerical simulations and shot-based empirical scheduling experiments on 20- and 28-qubit instances, which lie outside theorem formalization scope (the exact analytic formula `|ℱ| / 2^n = ∏_j (|G_j| + 1) / 2^{|G_j|}` cited in Section 5 is formalized in `Corollaries.lean`).

## Source & Attribution

- **Title**: *A λ-Resonance Theorem for Constrained QAOA: Spectral Structure and Recurrence Bounds*
- **Author(s)**: Krit Grover
- **Copyright**: Copyright © 2026 Krit Grover (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09927 (`arXiv:2607.09927`); DOI: https://doi.org/10.1088/2058-9565/aebe5b
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All public declarations live in `namespace Papers.arxiv_2607_09927` and are exported via `Papers/arxiv_2607_09927.lean`:

- `Papers/arxiv_2607_09927/Bernstein.lean` — Entire functions of exponential type and Bernstein's inequality (Lemma 2, `lem:bernstein`), proved via Phragmén–Lindelöf (reusing `TauCeti.PhragmenLindelof.upper_half_plane_of_isBounded`) and Riesz's interpolation formula.
- `Papers/arxiv_2607_09927/TrigPoly.lean` — Finite trigonometric polynomials (Definition 4, `def:trig`), exponential-type specialization, and Bohr mean orthogonality.
- `Papers/arxiv_2607_09927/Setting.lean` — Constrained binary optimization (Definition 1), one-hot penalty counts (`eq:onehot`), penalized QAOA circuits (Definition 2), transverse-field mixer matrix elements (Lemma 1, `lem:mixer`), unitarity, and feasible fraction (Definition 3, `def:F`, reusing `Cslib.Quantum.measureProb` from `CslibFrontier.Foundations.Quantum.Measurement`).
- `Papers/arxiv_2607_09927/Resonance.lean` — Path expansion and phase factorization (Lemma 3, `lem:path`), the λ-Resonance Theorem (Theorem 1, `thm:main`), spectral coefficient structure (Proposition 1, `prop:coeff`), and the `p`-torus Fourier representation (Lemma 4, `lem:torus`, using `Mathlib`'s `AddCircle` and `fourier`).
- `Papers/arxiv_2607_09927/Corollaries.lean` — Resonance width and quadratic peak shape (Corollary 1, `cor:width`), exact and partial revivals (Corollary 2, `cor:revivals`), instance-size and one-hot scaling (Corollary 3, `cor:vmax`), `γ = 0` uniform limit (Corollary 4, `cor:limits`), objective shift invariance, `β = 0` baseline, and concrete 2-qubit non-vacuity witnesses.

## Mapping from Paper to Lean

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2607_09927.*`) |
| :--- | :--- |
| Definition 1 (`def:violation`, `eq:onehot`) | `Bitstring`, `vMax`, `feasibleSet`, `oneHotViolation`, `vMax_oneHotViolation`, `card_feasibleSet_oneHotViolation` |
| Definition 2 (`def:penalty`, `eq:cost`, `eq:qaoa`) | `penalizedCost`, `pauliXOp`, `mixerGenerator`, `mixer`, `phaseSeparator`, `plusState`, `qaoaState` |
| Lemma 1 (`lem:mixer`, `eq:mixer`) | `mixer_apply` |
| Definition 3 (`def:F`, `eq:F`) | `subsetProjector`, `inner_subsetProjector_eq_measureProb`, `feasibleFraction`, `feasibleFraction_mem_Icc` |
| Definition 4 (`def:trig`) | `trigSum`, `trigPolyEval`, `maxAbsFreq`, `trigPolyMaxFreq`, `isExponentialType_trigPolyEval`, `trigPolyEval_real_iff` |
| Lemma 2 (`lem:bernstein`) | `IsExponentialType`, `bernstein_deriv_bound`, `bernstein_sSup_deriv_le`, `bernstein_iteratedDeriv_bound`, `trigPoly_bernstein_deriv` |
| Lemma 3 (`lem:path`, `eq:pathgroup`, `eq:Bv`) | `partialAmplitude`, `torusQaoaState_path_expansion`, `qaoaState_path_expansion` |
| Theorem 1 (`thm:main`, `eq:thm`, `eq:Aomega`) | `latticeBox`, `freqLattice`, `resonanceCoeff`, `resonanceTrigPoly`, `feasibleFraction_eq_trigSum`, `resonanceCoeff_neg`, `lambda_resonance_theorem` |
| Proposition 1 (`prop:coeff`) | `coeff_structure`, `latticeCoeff_eq_resonanceCoeff_of_injOn`, `coeff_structure_lattice` |
| Lemma 4 (`lem:torus`) | `latticeCoeff`, `torusFeasibleFraction`, `torusFeasibleFraction_coe`, `torus_representation` |
| Corollary 1 (`cor:width`, `eq:widthbound`) | `phaseBudget`, `peakCurvature`, `feasibleFraction_deriv_bound`, `resonance_lipschitz`, `resonance_width_lower_bound`, `resonance_width_lower_bound_of_pos_drop`, `peakCurvature_mem_Icc`, `resonance_local_quadratic_bound`, `resonance_local_quadratic_isBigO` |
| Corollary 2 (`cor:revivals`, `eq:partialrevival`) | `twoPiIntSet`, `exact_revival`, `torus_coord_deriv_bound`, `partial_revival`, `dominant_layer_near_revival` |
| Corollary 3 (`cor:vmax`) | `width_bound_oneHot`, `partial_revival_oneHot`, `vMax_oneHot_strict_mono_add_group`, `card_feasibleSet_oneHot_div_pow` |
| Corollary 4 (`cor:limits`) | `mixer_apply_plusState`, `qaoaState_gamma_zero`, `feasibleFraction_gamma_zero` |
| Remarks & Non-vacuity Witnesses | `feasibleFraction_add_const_objective`, `feasibleFraction_beta_zero`, `witness_depth1_nonvacuous`, `witness_depth2_partial_revival_nonvacuous` |
