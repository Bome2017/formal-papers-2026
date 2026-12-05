# Support Profiles of Full-Capacity Pareto Spectra of Order Three (`arXiv:2607.23320v1`)

Lean 4 formalization of **Samir Adly**, *"Support profiles of full-capacity Pareto spectra of order
three"*, `arXiv:2607.23320v1` (https://arxiv.org/abs/2607.23320).

All definitions, lemmas, propositions, theorems, corollaries, spectral tables, and mathematical
remarks of `arXiv:2607.23320v1` are formalized inside `namespace Papers.arxiv_2607_23320` and
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
external megatheorems and no unproved conjecture hypotheses. Indices `1, …, n` in the paper are
modeled by `0, …, n - 1 : Fin n`.

## Source & Attribution

- **Title**: *Support profiles of full-capacity Pareto spectra of order three*
- **Author(s)**: Samir Adly
- **Copyright**: Copyright © 2026 Samir Adly (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23320 (`arXiv:2607.23320v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Upstream Foundations

General paper-independent Pareto eigenvalue complementarity theory and supportwise stability live in:

- `PaperLib/Optimization/Complementarity/ParetoEigenvalue.lean`: Pareto eigenvalues
  `Matrix.IsParetoEigenvalue`, Pareto spectra `Matrix.paretoSpectrum`, supportwise Pareto
  production `Matrix.ProducesPareto` and `Matrix.paretoSupportSpectrum`, supportwise finiteness
  `Matrix.ncard_paretoSupportSpectrum_le_card`, and regular Pareto production
  `Matrix.RegularlyProducesPareto` / `Matrix.regularParetoSpectrum`.
- `PaperLib/Optimization/Complementarity/ParetoStability.lean`: permutation, positive diagonal
  scaling, and positive affine shift gauge invariances, the adjugate-column regularity criterion
  `Matrix.regularlyProducesPareto_of_adjugate`, and Baillon–Seeger supportwise lower stability
  `Matrix.exists_open_nhds_regularlyProducesPareto` proved via the parametric implicit function
  theorem.

## Module Map & Main Results

- `Papers/arxiv_2607_23320.lean`: top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2607_23320/Defs.lean` (Sections 1–2):
  - `paretoCapacity`, `IsFullCapacity`, `regularParetoCapacity`,
    `regularParetoCapacity_le_paretoCapacity`.
  - `AssignedSupportMap`, `nonempty_assignedSupportMap`, `assignedCount`, `assignedSizeCount`,
    `sum_Icc_assignedSizeCount`, `detailedAssignedProfile`, `aggregateAssignedProfile`,
    `classifiedAggregateProfiles`, `classifiedDetailedProfiles`.
  - Remark 2.3 (`exists_assignedSupportMap_one_fin_three_profiles`), Proposition 2.4
    (`producesPareto_gauge_permMatrix_iff`, `regularlyProducesPareto_gauge_permMatrix_iff`,
    `paretoSpectrum_gauge_permMatrix`, `regularParetoSpectrum_gauge_permMatrix`,
    `paretoSpectrum_gauge_isPermutationMatrix`,
    `regularParetoSpectrum_gauge_isPermutationMatrix`), spectral separability
    `IsSpectrallySeparable`, and `intrinsicDetailedProfile`.
- `Papers/arxiv_2607_23320/OrderTwo.lean` (Section 2.4, Proposition 2.5):
  - `paretoCapacity_two`, `regularParetoCapacity_two`,
    `exists_perm_detailedAssignedProfile2_of_isFullCapacity`,
    `isSpectrallySeparable_of_isFullCapacity_two`,
    `regularlyProducesPareto_of_producesPareto_of_isFullCapacity_two`, and explicit realizations
    `matrixOrderTwo102` and `matrixOrderTwo111`.
- `Papers/arxiv_2607_23320/Structure.lean` (Section 3):
  - Pair heredity `assignedCount_pair_heredity` and `two_mul_assignedSizeCount_one_add_two_le`
    (Lemma 3.1).
  - Rich pairs `IsRichPair`, off-diagonal sign criterion
    `mul_offDiag_neg_and_div_diag_pos_of_isRichPair` (Lemma 3.2), triangle-freeness of the rich-pair
    graph `cliqueFree_three_richPairGraph` and Mantel bound
    `assignedSizeCount_two_le_choose_add_sq_div_four` (Theorem 3.3), and
    `assignedSizeCount_two_le_five` (Corollary 3.4).
  - Full-support bounds `ncard_paretoSupportSpectrum_univ_le_one_of_forall_singleton` (Lemma 3.5),
    `paretoSupportSpectrum_pair_eq_empty_of_singleton_and_rich_pairs` (Lemma 3.6), and
    `ncard_paretoSupportSpectrum_univ_le_two_of_two_singletons` (Lemma 3.7).
- `Papers/arxiv_2607_23320/Classification.lean` (Sections 4–5):
  - Lemma 4.1 (`matrixA0`, `nine_le_ncard_paretoSpectrum_matrixA0`) and Theorem 4.2
    (`paretoCapacity_three : paretoCapacity 3 = 9`).
  - Theorem 5.1 (`aggregateAssignedProfile_mem_classified`,
    `not_aggregateAssignedProfile_mem_excluded`,
    `exists_perm_detailedAssignedProfile_of_isFullCapacity`,
    `exists_perm_detailedAssignedProfile_mem_classified`).
- `Papers/arxiv_2607_23320/Realizations/Profile153.lean` (Section 6.1):
  - Lemma 6.1 (`regularlyProducesPareto_of_adjugate_sign`), Proposition 6.2 (`matrixA153`,
    `ncard_regularParetoSpectrum_matrixA153`, `exists_assignedSupportMap_matrixA153`), and Table 1
    (`disjoint_complex_spectrum_submatrix_matrixA153`, `isSpectrallySeparable_matrixA153`,
    `intrinsicDetailedProfile_matrixA153`).
- `Papers/arxiv_2607_23320/Realizations/Profile243.lean` (Section 6.2):
  - Proposition 6.3 (`matrixA243`, `ncard_regularParetoSpectrum_matrixA243`,
    `exists_assignedSupportMap_matrixA243`) and Table 2
    (`disjoint_complex_spectrum_submatrix_matrixA243`, `isSpectrallySeparable_matrixA243`,
    `intrinsicDetailedProfile_matrixA243`).
- `Papers/arxiv_2607_23320/Realizations/Profile252.lean` (Section 6.3):
  - Proposition 6.4 (`matrixA252Family` for `s > 1 + √2`,
    `ncard_regularParetoSpectrum_matrixA252Family`,
    `exists_assignedSupportMap_matrixA252Family`, `isSpectrallySeparable_matrixA252Family`,
    `intrinsicDetailedProfile_matrixA252Family`), integer specialization `matrixA252`, and shared
    non-Pareto zero eigenvalue `zero_isRoot_charpoly_submatrix_pair_and_univ_matrixA252Family`.
- `Papers/arxiv_2607_23320/Stability.lean` (Section 7):
  - `regularParetoCapacity_three : regularParetoCapacity 3 = 9` and full-capacity corollaries.
  - Proposition 7.1 (`exists_open_nhds_same_detailedAssignedProfile`,
    `exists_open_regular_realization`) and Remark 7.2 (`exists_open_nhds_matrixA252Family`).
  - Proposition 7.3 (`principalResultantPoly`, `principalSpectrumSepSet`,
    `isOpen_zariski_principalSpectrumSepSet`, `isOpen_principalSpectrumSepSet`,
    `dense_principalSpectrumSepSet`, `disjoint_complex_spectrum_of_mem_principalSpectrumSepSet`,
    `isSpectrallySeparable_of_mem_principalSpectrumSepSet`,
    `exists_zariski_open_euclidean_open_dense_spectrally_separable`) and Remark 7.4
    (`matrixA252Family_notMem_principalSpectrumSepSet`).
  - Theorem 7.5 (`exists_intrinsic_open_profile_sets`).
