# Conditional preservation of chimera states under equitable network coarse-graining (`arXiv:2609.28733v1`)

Formalization in Lean 4 of the mathematical definitions, spectral characterizations, exact cluster-synchronous dynamical reductions, transverse stability analysis, and macroscopic diagnostics from Margherita Bertè, Thierry Njougouo, Paolo Sarti, and Tommaso Gili, *Conditional preservation of chimera states under equitable network coarse-graining* (`arXiv:2609.28733v1`).

## Source & Attribution

- **Title**: *Conditional preservation of chimera states under equitable network coarse-graining*
- **Author(s)**: Margherita Bertè, Thierry Njougouo, Paolo Sarti, Tommaso Gili
- **Copyright**: Copyright © 2026 Margherita Bertè, Thierry Njougouo, Paolo Sarti, Tommaso Gili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28733 (`arXiv:2609.28733v1`); arXiv physics.comp-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All analytical constructions, equations, spectral theorems, exact cluster-synchronous ODE reductions, transverse-stabilization invariance and variational eigenvalue/Lyapunov shifts, structural equitability defects, and macroscopic chimera/Wasserstein diagnostics in the main text (`Eqs. (1)–(6)`, Fig. 1) and Supplemental Material (`SM I`, `SM II`, `SM III`, `SM IV`, `SM VI`) are formalized and proved. Numerical Runge–Kutta integration experiments and hardware execution-time measurements (`SM V`) are outside the formal deductive scope.

## Module Map

- [`Papers/arxiv_2609_28733.lean`](Papers/arxiv_2609_28733/): Umbrella module re-exporting all four formalization modules.
- [`EquitableQuotient.lean`](Papers/arxiv_2609_28733/EquitableQuotient.lean):
  - Partition indicator matrix `indicatorMatrix` (`P`), cluster cardinalities `cellCard` (`|C_α|`), and quotient adjacency matrix `quotientAdj π A = (Pᵀ P)⁻¹ Pᵀ A P` (`Eqs. (2)–(5)`).
  - Equivalence `isEquitablePartition_iff_mul_indicator` between `Matrix.IsEquitablePartition π M A` and `A * P = P * M`, and eigenvector/diffusive-operator eigenvalue lifting (`mulVec_indicatorMatrix_of_mulVec_eq`, `diffusiveOperator_full_mulVec_of_mulVec_eq`).
  - Cluster-synchronous subspace `clusterSyncSubspace π` (`Δ_π`), state lifting `liftState`, invariance and exact bidirectional ODE reduction for coupled FitzHugh–Nagumo oscillators (`fhnVectorField`, `fhn_hasDerivAt_liftState_iff`, `Eq. (1)`) and Stuart–Landau oscillators (`slVectorField`, `sl_hasDerivAt_liftState_iff`, `SM II`, `Eq. (7)`).
  - Normalized structural equitability defect `equitabilityDefect π A = ‖A P - P A^π‖_F / ‖A P‖_F` (`SM VI`) and the `2p`-regular nonlocal ring `ringAdj N p`.
- [`ModularRing.lean`](Papers/arxiv_2609_28733/ModularRing.lean):
  - Modular equitable partition `modularProj` modulo `N_q` (`N_q ∣ N`), uniform cell cardinality `N / N_q`, and symmetric circulant quotient adjacency matrix `modularQuotientAdj` (`SM I.a`).
  - Exact Fourier mode lifting `indicatorMatrix_mulVec_modularFourierMode` and eigenvalue subsampling `modularFourierEig_eq_ringFourierEig` (`μ_η^{(N_q)} = λ_{c η}^{(N)}`).
  - Degenerate quotient spectra `(X - 124)(X + 1)^{N_q - 1}` for `N = 500, p = 62` at `N_q = 125` (`J_{125} - I_{125}`) and `N_q = 25` (`5 J_{25} - I_{25}`), plus the 4-cluster diamond quotient example (`N = 12, p = 2, N_q = 4`, Fig. 1(b)).
- [`NonOrbitalRing.lean`](Papers/arxiv_2609_28733/NonOrbitalRing.lean):
  - Residue-class equitable partition modulo `q = 2p + 1` (`residueProj`) with quotient `J_q - I_q`, and merged non-orbital partitions (`nonOrbitalProj`) with rank-1-minus-identity quotient `A^π = 1 sᵀ - I` (`nonOrbitalQuotientAdj`, `SM I.b`).
  - Complete characteristic polynomial `charpoly_nonOrbitalQuotientAdj` (`(X - 2p)(X + 1)^{|K| - 1}`), coincidence with the modular partition at `N_q = q`, and the 3-cluster quotient example (`N = 15, p = 2, N_q = 3`, Fig. 1(a) / `SM I.c`).
- [`TransverseStability.lean`](Papers/arxiv_2609_28733/TransverseStability.lean):
  - Cluster average `clusterMean`, orthogonal projection `clusterProj`, transverse component `transverseComponent` (`X_⊥`), orthogonality, Pythagorean decomposition, and relative transverse distance `relativeTransverseDist` (`d_⊥(X) = ‖X_⊥‖_2 / ‖X‖_2`, `SM IV`).
  - Transverse-stabilized vector field `stabilizedVectorField` (`F(X) - γ_⊥ X_⊥`), exact trajectory invariance on `Δ_π`, variational eigenvalue shift `stabilizedVariationalOp_eigenpair` (`λ_0 ↦ λ_0 - γ_⊥`), and finite-time growth-rate shift `finiteTimeGrowthRate_stabilized` (`λ_⊥(γ_⊥) = λ_⊥(0) - γ_⊥`).
  - Macroscopic incoherent percentage `incoherentPercentage` (`N_incoh`, `Eq. (6)`), 1D empirical first Wasserstein distance `empiricalWasserstein1` (`W_1`, `SM III`, `SM VI`), and coherent-reference-centered Wasserstein distance `centeredEmpiricalWasserstein1` (`W_1^{(Δω)}`, `SM VI`).
- `## Formalization Notes`: Formalization formalization notes (`None.`).
