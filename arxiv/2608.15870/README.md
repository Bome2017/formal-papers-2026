# Lean 4 Formalization of `arXiv:2608.15870`

Lean 4 (`v4.36.0`) formalization of Artus Krohn-Grimberghe, *"A certified lower bound on the quantum-capacity threshold of the depolarizing channel"* (`arXiv:2608.15870`). All declarations live in `namespace Papers.arxiv_2608_15870`, exported via `Papers/arxiv_2608_15870.lean`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *A certified lower bound on the quantum-capacity threshold of the depolarizing channel*
- **Author(s)**: Artus Krohn-Grimberghe
- **Copyright**: Copyright © 2026 Artus Krohn-Grimberghe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15870 (`arXiv:2608.15870`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization proves every mathematical proposition, lemma, theorem, and corollary in `arXiv:2608.15870` — including the full self-contained two-row Schur–Weyl block formula of Appendix E and the exact-arithmetic certificate soundness chain of Appendices A–C — under standard Lean axioms:

- **Channel algebra and monotonicity (Sections 2–4)**: Affine form (`Proposition 1`), semigroup composition and factorization on `[0, 1/4]` (`Proposition 2`), the non-monotonicity witness beyond `p = 1/4` (`Remark (scope)`), purification invariance of coherent information, the quantum data-processing inequality via `Cslib.Quantum.relativeEntropy_kraus_le`, and fixed-input monotonicity on `[0, 1/4]` (`Lemma 3`).
- **Self-contained Schur–Weyl block reduction (Appendix E)**: Dicke basis and symmetric-power representation, explicit Clebsch–Gordan intertwining, inductive two-row Schur–Weyl unitary and Specht multiplicities (`Lemma E1`), `S_n`-commutant span and multiplicity-weighted entropy covariance (`Lemma E2`), coherent transfer matrix (`Lemma E3`), exact rational sector kernel by roots-of-unity coefficient extraction (`Lemma E4`), reference-coupled blocks (`Lemma E5`), and the exact coherent-information block formula (`Theorem E`).
- **Exact-arithmetic certificate soundness (Appendices A–C)**: Inflated Gershgorin intervals with homotopy component counting (`Lemma A1`), polar-factor perturbation (`Lemma A2`), the assembled transform error bound (`Appendix A Corollary`), clipped entropy interval enclosure with `367879/10^6 < 1/e < 367880/10^6` and directed `atanh` logarithm series remainder bounds (`Lemma A3`), and the end-to-end `SpectralCertificate` / `EndpointCertificate` soundness theorems.
- **Main results (Section 6)**: General, `n = 45` exact-rational, and certificate-driven forms of confinement and separation (`Theorem 5`) and the certified capacity threshold lower bound (`Corollary 6`), paired with unconditional concrete quantum-state witnesses (`witness_endpointCertificate_bell`, `witness_confinement_and_separation`).

### External Artifact & Capacity Convention Scope

- **External Zenodo artifact (`Fact 4`)**: The two 1,472-byte `n = 45` state payloads (`R` and `A`) and four 17.4 MB exact-rational JSON endpoint certificates are distributed in a separate Zenodo archive (`DOI 10.5281/zenodo.21962925`) and are not present in the arXiv LaTeX source. Accordingly, `confinement_and_separation` (Theorem 5) and `threshold_lower_bound` (Corollary 6) take either the four real sign inequalities of Fact 4 as explicit hypotheses or four verified `EndpointCertificate` records (`confinement_and_separation_of_certificates`, `threshold_lower_bound_of_certificate`). End-to-end certificate verification soundness (`endpointCertificate_coherentInfo_bounds`) and concrete `n = 1` witnesses are proved unconditionally.
- **Quantum capacity (`Q(𝒟_p)`)**: Following Section 2 of the preprint, `quantumCapacity p` is defined by the Lloyd–Shor–Devetak regularized coherent-information expression `sup_{n ≥ 1} (sup_ρ I_c(ρ, 𝒟_p^{⊗ n})) / n` (in bits per channel use), giving the lower bound `I_c(ρ, 𝒟_p^{⊗ n}) / n ≤ Q(𝒟_p)` (`depolarizingCoherentInfo_div_le_quantumCapacity`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_15870/Channel.lean` | Single-qubit and `n`-copy depolarizing channels, Kraus representation, Propositions 1–2, continuity |
| `Papers/arxiv_2608_15870/CoherentInfo.lean` | Coherent information, purification invariance, quantum DPI, Lemma 3, scope remark witness, LSD capacity |
| `Papers/arxiv_2608_15870/DickeSym.lean` | Hamming weight, coordinate permutations, Dicke isometry, `Sym^d(T)`, Lemma E4 (part 1) |
| `Papers/arxiv_2608_15870/ClebschGordan.lean` | Explicit unitary Clebsch–Gordan matrix and `Sym^d(T) ⊗ T` intertwining |
| `Papers/arxiv_2608_15870/SchurWeyl.lean` | Two-row sectors, Specht dimensions, inductive Schur–Weyl unitary, Lemma E1 (part 1) |
| `Papers/arxiv_2608_15870/Covariance.lean` | `S_n`-action block form (Lemma E1, part 2), Fourier commutant span, Lemma E2 |
| `Papers/arxiv_2608_15870/BlockFormula.lean` | Transfer matrix (Lemma E3), exact kernel (Lemma E4), reference blocks (Lemma E5), Theorem E |
| `Papers/arxiv_2608_15870/Soundness.lean` | Inflated Gershgorin (Lemma A1), polar perturbation (Lemma A2), transform bound, entropy enclosure (Lemma A3) |
| `Papers/arxiv_2608_15870/MainResults.lean` | `SpectralCertificate`, `EndpointCertificate`, Theorem 5, Corollary 6, unconditional witnesses |
| `Papers/arxiv_2608_15870.lean` | Root re-export module |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_15870.*`) |
| :--- | :--- |
| Proposition 1 (`prop:affine`) | `depolarizingChannel_eq_affine` |
| Proposition 2 (`prop:composition`) | `depolarizingChannel_comp`, `depolarizingChannel_factor_explicit`, `depolarizingChannel_factor_of_le` |
| Remark (`scope`) | `depolarizingCoherentInfo_maximallyMixed`, `depolarizingCoherentInfo_maximallyMixed_nonmonotone_beyond_quarter` |
| Lemma 3 (`lem:monotone`) | `depolarizingCoherentInfo_antitone`, `depolarizingCoherentInfo_antitone_45` |
| Section 2 LSD bound | `quantumCapacity`, `depolarizingCoherentInfo_div_le_quantumCapacity` |
| Fact 4 (`fact:signs`) & Appendices B–C verifier | `SpectralCertificate`, `EndpointCertificate`, `spectralCertificate_entropy_bounds`, `endpointCertificate_coherentInfo_bounds`, `endpointCertificate_pos`, `endpointCertificate_neg` |
| Theorem 5 (`thm:confinement`) | `confinement_and_separation_general`, `confinement_and_separation`, `confinement_and_separation_of_certificates` |
| Corollary 6 (`cor:threshold`) | `threshold_lower_bound_general`, `threshold_lower_bound`, `threshold_lower_bound_of_certificate` |
| Lemma A1 (`lem:gershgorin`) | `eigenvalue_mem_iUnion_inflatedGershgorin`, `card_eigenvalues_mem_inflatedGershgorin_component`, `card_eigenvalues_mem_Icc_of_inflatedGershgorin` |
| Lemma A2 (`lem:polar`) | `polarRadiusBound`, `polar_factor_perturbation` |
| Appendix A Corollary (transform bound) | `transformErrorBound`, `transform_error_bound` |
| Lemma A3 (`lem:entropy`) | `invExpLower_lt_exp_neg_one`, `exp_neg_one_lt_invExpUpper`, `vonNeumannEntropy_enclosure`, `log_atanh_series_bounds`, `log_atanh_series_bounds_96` |
| Lemma E1 (`lem:schurweyl`) | `spechtDim`, `spechtDim_cast_real`, `schurWeylUnitary_unitary`, `schurWeyl_intertwines_kroneckerPower`, `schurWeyl_intertwines_permMatrix` |
| Lemma E2 (`lem:covariance`) | `schurWeyl_covariance`, `posSemidef_sectorBlockOfOp`, `vonNeumannEntropy_schurWeyl_covariance` |
| Lemma E3 (`lem:transfer`) | `transferMatrix`, `depolarizingChannel_coherentOuter`, `det_transferMatrix` |
| Lemma E4 (`lem:kernel`) | `symPowerMatrix_apply_eq`, `kernelCoeffR`, `sectorKernel`, `sectorExtract_depolarizingPower_dickeOuter` |
| Lemma E5 (`lem:reference`) | `dickePurification`, `dickeRankTwoState`, `sectorBlock`, `sectorBlockOfOp_idTensorDepolarizingPower_dickePurification`, `partialTraceLeft_sectorBlock_apply` |
| Theorem E (`exact block formula`) | `exact_block_formula` |
| Non-degenerate witnesses | `witness_endpointCertificate_bell`, `witness_confinement_and_separation` |

## Upstream Libraries Reused

- **`CslibFrontier`**: `CslibFrontier.Foundations.Quantum.DensityMatrix` and `CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo` (`Cslib.Quantum.{vonNeumannEntropy, partialTraceLeft, pureState, IsDensityMatrix, relativeEntropy_kraus_le, vonNeumannEntropy_conj_isometry, vonNeumannEntropy_diagonal, vonNeumannEntropy_maximallyMixed, vonNeumannEntropy_pureState, vonNeumannEntropy_le_logb_card}`) and `CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition` (`Matrix.exists_unitary_polar`).
- **`PaperLib`**: `PaperLib.LinearAlgebra.Matrix.Pauli` (`Matrix.{pauliXFin, pauliYFin, pauliZFin}`) and `PaperLib.LinearAlgebra.Matrix.GershgorinComponent` (`Matrix.card_roots_charpoly_filter_eq_of_isClosed_disjoint_cover`).
- **`TauCeti`**: `TauCeti.LinearAlgebra.Matrix.Kronecker.Power` (`Matrix.kroneckerPower`) and `TauCeti.Analysis.Matrix.{Entropy, Eigenvalues.OperatorNorm, Frobenius, L2OpNorm}`.
- **`Mathlib`**: Spectral theorem for Hermitian matrices, continuous functional calculus (`CFC.sqrt`), `L2Operator` and `Frobenius` matrix norms, `Real.negMulLog`, and the intermediate value theorem.

## Formalization Notes

- No mathematical discrepancies were encountered in the compiled statements of `arXiv:2608.15870`; every proposition, lemma, theorem, and corollary formalized directly as stated.
- As noted under *External Artifact & Capacity Convention Scope*, the binary payloads `R`, `A` and the four 17.4 MB exact-rational certificates of Fact 4 reside in the external Zenodo deposit (`DOI 10.5281/zenodo.21962925`) rather than the arXiv TeX source, so Theorem 5 and Corollary 6 are formalized both directly from Fact 4's four sign inequalities and directly from verified `EndpointCertificate` objects, alongside full soundness proofs for the verification chain and concrete unconditional `n = 1` witnesses.
- In Lemma E4 (`kernelCoeffR`), the selection condition `k - l = u - v` and the range constraint `0 ≤ h ≤ 2q`, `l = α + β + h + b` for `h = k - (α + β + c)` are written in `ℕ` without underflow as `k.1 + v = l.1 + u` and `α + β + c ≤ k.1 ∧ k.1 - (α + β + c) ≤ 2 * q ∧ l.1 = α + β + (k.1 - (α + β + c)) + b`, matching the integer conditions in Appendix E verbatim.
