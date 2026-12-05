# Response Theory at Low Temperature for Weakly Interacting Quantum Spin Systems (`arXiv:2610.25249v1`)

## Source & Attribution

- **Title**: *Response theory at low temperature for weakly interacting quantum spin systems*
- **Author(s)**: Joscha Henheik, Marius Lemm, Tom Wessel
- **Copyright**: Copyright © 2026 Joscha Henheik, Marius Lemm, Tom Wessel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.25249 (`arXiv:2610.25249v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Joscha Henheik, Marius Lemm, and Tom Wessel, *"Response theory at low temperature for weakly interacting quantum spin systems"* (`arXiv:2610.25249v1`). Every formalizable definition, proposition, lemma, theorem, and remark of the compiled manuscript is formalized inside `namespace Papers.arxiv_2610_25249` on top of `Mathlib`, `TauCeti.QuantumSpin`, and `PaperLib`, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All internal derivations and supporting estimates of the paper—including normalized partial-trace contractivity, spectral $\beta \to \infty$ convergence (Lemma A.1), non-interacting spin-$1/2$ asymptotics (Section 3, including the lower and upper trace-distance bounds), the `(LI) + (CLEDOS) → (CONV)` and `(LI) + (UGGS) → (CONV)` convergence theorems (Proposition 5.2), multicommutator locality (Lemma B.1), lattice volume growth, Loewner spectral comparison, verification of `(CLEDOS)` and `(UGGS)`, the Duhamel/Möbius cluster expansion and probabilistic swapping proof of uniform exponential local indistinguishability ([AHLW25, Theorem 2.3]), rapid ground-state convergence (Theorem 4.1), stretched-exponential Lieb–Robinson conditional-expectation tail bounds, Ingham filter realization (Remark 3.2), zero-temperature ground-state response theory (Theorem 6.1, via `QuantumSpin.neass_groundState_response_theory`), all-order positive-temperature response theory with Kubo's formula (Theorem 3.1), the main low-temperature response theorem (Theorem 1.1), the slow-transport improvement (Remark 1.2), and unconditional non-vacuity witnesses—are formalized completely in Lean.

## Formalization Notes

None.

## Module Structure & Source Correspondence

- **`Papers/arxiv_2610_25249.lean`**: top-level umbrella module re-exporting all formalization modules below.
- **`Papers/arxiv_2610_25249/Setup.lean`** (Section 2 and standing assumptions):
  - Spatial graph metric `graphDist`, metric balls `graphBall`, subset diameter `finsetDiam`, subset distance `setDist`, `r`-fattenings `fattening`, and polynomial volume-growth class `IsVolumeGrowthGraph` ($\mathcal{G}(D, C_{\mathrm{vol}})$, Eq. (7)).
  - Local observable algebras `LocalAlg S X`, canonical embeddings `localEmbed`, normalized partial-trace conditional expectations `condExp` ($\Pi_X$), and operator-norm contractivity `norm_condExp_le` ([HW2024, Lemma A.6(a)]).
  - Stretched exponentials `stretchedExp` (Eq. (10)), SLT interaction norm `sltNorm` (Eq. (11)), Gibbs density matrices `gibbsDensityMatrix` (Eq. (12)), ground-state projections `groundStateProj`, and standing assumptions `(UGGS)` (`HasUniqueGappedGroundState`, `HasUniformGappedGroundState`), `(CONV)` (`HasConvergingGibbsState`), `(LI)` (`HasLocalIndistinguishability`, `HasUniformLocalIndistinguishability`), and `(CLEDOS)` (`HasControlledLowEnergyDOS`).
- **`Papers/arxiv_2610_25249/GibbsConvergenceBasic.lean`** (Appendix A, Lemma A.1, and Section 5.3 ground-state `(LI)`):
  - Spectral decomposition of Gibbs states and `norm_gibbsDensity_sub_groundStateProj_le` (Lemma A.1, $2 (n - 1) e^{-g \beta}$), plus `localIndistinguishability_groundState` extending uniform `(LI)` to $\beta = \infty$.
- **`Papers/arxiv_2610_25249/NoninteractingSpinHalf.lean`** (Section 3):
  - Explicit non-interacting spin-$1/2$ Hamiltonian $H = \frac{g}{2} \sum_{x \in \Lambda} \sigma_x^3$ (`noninteracting_spinHalf_witness`) jointly inhabiting `(UGGS)`, `(CLEDOS)`, `(LI)`, and `(CONV)`, together with the sharp local trace-distance lower and upper bounds $\min(1, |X| e^{-\beta g}) \le 2 (1 - (1 + e^{-\beta g})^{-|X|}) \le 2 |X| e^{-\beta g}$ and attainment at unit-norm observables `P₀` and `2 P₀ - 1`.
- **`Papers/arxiv_2610_25249/GibbsConvergence.lean`** (Section 5.3, Proposition 5.2):
  - `niceCONV_of_CLEDOS` (Proposition 5.2(i)): derives `(CONV)` from uniform `(LI)` and `(CLEDOS)` with `m`-only constant $C_m$ and polynomial prefactor $2(f_{\mathrm{LI}}(|X|) + C_m (1 + |X|^m))$.
  - `niceCONV_of_UGGS` (Proposition 5.2(ii)): derives `(CONV)` from uniform `(LI)` and `(UGGS)` for every $\alpha \in (0, 1)$ via Young's inequality.
- **`Papers/arxiv_2610_25249/MultiCommutator.lean`** (Appendix B, Lemma B.1):
  - Nested commutators `iterComm`, disjoint-support vanishing `comm_localEmbed_eq_zero_of_disjoint` and `iterComm_localEmbed_eq_zero_of_disjoint`, stretched-exponential polynomial moment bounds `stretchedExp_moment_bound`, and `norm_comm_iterComm_le` (Lemma B.1).
- **`Papers/arxiv_2610_25249/MultiCommutatorNorm.lean`** (Section 6):
  - Multicommutator operator-norm bound `norm_iterComm_slt_le` and operator-norm / conditional-expectation localization bounds `neassResponseMap_bounds` (Theorem 6.1) for the `j`-th order NEASS response maps `QuantumSpin.neassResponseMap`.
- **`Papers/arxiv_2610_25249/WeaklyInteractingSpectral.lean`** (Section 5.2 spectral tools):
  - Induced hypercubic lattice subgraph `latticeInducedGraph` over canonical `SimpleGraph.intLatticeGraph` (`PaperLib.Combinatorics.Grid.IntLattice`), uniform volume growth `latticeInducedGraph_isVolumeGrowthGraph` ($\mathcal{G}(D, 3^D)$), Loewner eigenvalue monotonicity `eigenvalues₀_mono_of_le`, and non-interacting spectral counting `card_eigenvalues₀_lt_noninteracting_le` (Section 5.2; cf. Eq. (22)).
- **`Papers/arxiv_2610_25249/WeaklyInteracting.lean`** (Section 1.1 & Section 5.2):
  - Weakly interacting on-site gapped Hamiltonians `WeaklyInteractingSystem` (Eqs. (1)–(2)), Loewner bounds `weaklyInteracting_loewner_bounds`, and verification of `(CLEDOS)` (`weaklyInteracting_hasCLEDOS`) and `(UGGS)` (`weaklyInteracting_hasUGGS`).
- **`Papers/arxiv_2610_25249/WeaklyInteractingDuhamel.lean`** (Section 5.2 cluster expansion):
  - Single-time-slice spectral, Möbius, and Duhamel/Dyson cluster-expansion bounds (`norm_sliceDelta_le`) for `WeaklyInteractingSystem`.
- **`Papers/arxiv_2610_25249/WeaklyInteractingLI.lean`** (Section 5.2 cluster-expansion combinatorics):
  - Space-time cells `SpaceTimeCell`, connected polymer families `Polymers` and `compatPolymerSets`, polymer operators `polymerOp`, weight and kernel decay bounds (`norm_polymerWeight_le`, `norm_polymerKernel_le`), and Trotterized slice-product expansions (`sliceProd_exp_eq_sum_cells`).
- **`Papers/arxiv_2610_25249/WeaklyInteractingConvergence.lean`** (Section 5.2 trace factorization):
  - Trace factorization over compatible polymer families (`trace_sliceProd_eq_prod_polymerWeight`, `trace_sliceProd_mul_localEmbed_eq`, `trace_exp_eq_polymerPartitionZ`) and the polymer kernel ratio representation of local Gibbs expectations (`gibbs_trace_eq_sum_polymerKernel_ratio`).
- **`Papers/arxiv_2610_25249/RapidGroundStateConvergence.lean`** (Section 4 & Section 5.2, Theorem 4.1):
  - Unconditional proof (standard Lean axioms only) of uniform exponential local indistinguishability `weaklyInteracting_hasUniformExponentialLI` ([AHLW25, Theorem 2.3]) via cluster expansion and probabilistic swapping, together with Theorem 4.1 `rapid_ground_state_convergence`.
- **`Papers/arxiv_2610_25249/SwitchingWitness.lean`** (Section 1.1 & Section 1.2):
  - Explicit $C^\infty$ adiabatic switching function `smoothSwitch` and nontrivial interacting `WeaklyInteractingSystem` witness `exists_nontrivial_weaklyInteractingSystem`.
- **`Papers/arxiv_2610_25249/ResponseTheoryBasic.lean`** (Section 3 & Section 6 setup):
  - Smooth switching functions `IsSwitchingFunction`, time-dependent Hamiltonian `timeDependentHamiltonian`, adiabatic Schrödinger evolution `IsAdiabaticEvolution`, Heisenberg evolution `IsHeisenbergEvolution`, response functional `responseFunctional`, filter functions `IsFilterFunction` (Remark 3.2, Eq. (16), realized by `Fourier.inghamFilter`), inverse Liouvillian `inverseLiouvillian` (Remark 3.2), Kubo's formula `kuboCoefficient` (Eq. (15)), unitary evolutions `adiabaticEvolution` and `heisenbergEvolution`, and density-matrix trace norm bounds.
- **`Papers/arxiv_2610_25249/ResponseTheoryAllOrders.lean`** (Section 3 & Section 6):
  - `heisenbergEvolution_stretchedExp_tail_bound`: unconditional (standard Lean axioms only) stretched-exponential conditional-expectation localization tail for `heisenbergEvolution` proved via `QuantumSpin.l2_opNorm_sub_condExp_timeDepHeisenberg_le`.
  - `linear_response_ground_states` (Theorem 6.1): zero-temperature NEASS response expansion with explicit linear response maps $\mathcal{K}_j$ and localization bounds (via `QuantumSpin.neass_groundState_response_theory`, standard Lean axioms only).
  - `response_theory_all_orders` (Theorem 3.1): all-order positive-temperature response bound (Eq. (14)) and Kubo's formula (Eq. (15)) under `(UGGS)` and `(CONV)` (standard Lean axioms only).
- **`Papers/arxiv_2610_25249/ResponseTheory.lean`** (Section 1.1 & Section 4):
  - `response_theory_low_temperature` (Theorem 1.1): uniform low-temperature response bound (Eq. (5)) with temperature error $\exp(-c \beta^{(1 - \alpha) / D})$ for weakly interacting gapped spin systems on $\Lambda \Subset \mathbb{Z}^D$ (standard Lean axioms only).
  - `response_theory_slow_transport` (Remark 1.2): modular slow-transport improvement replacing $\exp(v_{\mathrm{LR}} (1 + t) / \eta)$ by $f_{\mathrm{LR}}((1 + t) / \eta)$ (standard Lean axioms only).
  - `exists_isSwitchingFunction_witness`, `exists_isFilterFunction_witness`, `exists_response_theory_all_orders_joint_witness`, and `exists_response_theory_low_temperature_joint_witness`: unconditional non-vacuity witnesses inhabiting all hypotheses of Theorem 3.1 and Theorem 1.1 (standard Lean axioms only).
