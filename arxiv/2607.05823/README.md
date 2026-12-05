# Large Sets of Integers with No Harmonic Triples

Lean 4 formalization of Samuel Korsky, *Large Sets of Integers with No Harmonic Triples* (`arXiv:2607.05823`, July 5, 2026; submitted `2026-07-07`, source file `HM_bounds.tex`).

## Source & Attribution

- **Title**: *Large Sets of Integers with No Harmonic Triples*
- **Author(s)**: Samuel Korsky
- **Copyright**: Copyright © 2026 Samuel Korsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05823 (`arXiv:2607.05823`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom cleanliness and conditional EHPS dependency**: All modules compile cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Because the Elsholtz, Hunter, Proske, and Sauermann (2024, `arXiv:2406.12290`, Theorem 1.1) bound on $r_3(N)$ is a cited preprint theorem, the sharp-exponent results using $C_{\mathrm{AP}} = 2\sqrt{\log(24/7)}$ (`exists_threeAPFree_zmod_ehps`, `exists_threeAPFree_zmod_ehps_o_bound`, `exists_harmonicTripleFree_Icc_ehps`, `exists_harmonicTripleFree_Icc_ehps_o_bound`, `maxHarmonicTripleFreeIcc_lower_bound_ehps`, `exists_const_maxHarmonicTripleFreeIcc_ehps`, and `exists_o_maxHarmonicTripleFreeIcc_ehps`) are proved conditionally on the explicit hypothesis predicate `Behrend.EHPSRothNumberHypothesis` (defined in `PaperLib.Combinatorics.ThreeAP.EHPSLowerBound`).
- **Unconditional core and Behrend counterpart**: Every definition, structural characterization, witness, odd harmonic triple parametrization (`lem:parametrization`), deterministic deletion sum bound $U_q(Y) \le 2 Y \log Y / q$, Bertrand prime choice, uniform affine-image probability calculation over $(\mathbb{Z}/q\mathbb{Z})^\times \times \mathbb{Z}/q\mathbb{Z}$, and the parallel Behrend-exponent ($2\sqrt{\log 4}$) theorems (`exists_threeAPFree_zmod_behrend`, `exists_harmonicTripleFree_Icc_behrend`, `exists_const_maxHarmonicTripleFreeIcc_behrend`, `exists_o_maxHarmonicTripleFreeIcc_behrend`) are proved unconditionally under standard Lean axioms.
- **Open question**: Question `ques:density-zero` ($f(N) = o(N)$) is formalized as the proposition `HarmonicTripleFreeDensityZeroQuestion` together with equivalent characterizations and basic density consequences.

## Section-to-Module Mapping

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1 (`\eqref{eq:harmonic-equation}`, `f(N)`) | `Papers/arxiv_2607_05823/Basic.lean` | `IsHarmonicTriple`, `HarmonicTripleFree`, `maxHarmonicTripleFreeIcc` |
| Sec. 1 (`\eqref{eq:EHPS-input}`) | `PaperLib/Combinatorics/ThreeAP/EHPSLowerBound.lean` | `Behrend.ehpsConstant`, `Behrend.EHPSRothNumberHypothesis`, `Behrend.ehps_rothNumberNat_lower_bound` |
| Sec. 1 (`thm:main`, `\eqref{eq:main-bound}`) | `Papers/arxiv_2607_05823/Main.lean` | `maxHarmonicTripleFreeIcc_lower_bound_ehps`, `exists_const_maxHarmonicTripleFreeIcc_ehps`, `exists_o_maxHarmonicTripleFreeIcc_ehps` |
| Sec. 1 (`ques:density-zero`) | `Papers/arxiv_2607_05823/Main.lean` | `HarmonicTripleFreeDensityZeroQuestion`, `harmonicTripleFreeDensityZeroQuestion_iff_forall` |
| Sec. 2 (`lem:finite-field-input`) | `Papers/arxiv_2607_05823/FiniteFieldInput.lean` | `threeAPFree_natCast_image_zmod`, `exists_threeAPFree_zmod_ehps`, `exists_threeAPFree_zmod_behrend` |
| Sec. 2 (`lem:parametrization`) | `Papers/arxiv_2607_05823/Basic.lean` | `odd_harmonicTriple_parametrization`, `parametrization_isHarmonicTriple`, `dvd_diffParam_of_modEq` |
| Sec. 3 (`U_q(Y)`, `V`, Bertrand choice) | `Papers/arxiv_2607_05823/HarmonicDeletionBound.lean` | `collapsedTriples`, `collapsedTripleCount_le`, `oddCoprimeFinset`, `exists_prime_between_mul_log` |
| Sec. 3 (`lem:cardinality-core`) | `Papers/arxiv_2607_05823/Construction.lean` | `affineImage`, `filteredSet`, `prunedSet`, `expectation_prunedSet_ge`, `exists_prunedSet_card_ge`, `exists_harmonicTripleFree_Icc_ehps` |
| Umbrella module | `Papers/arxiv_2607_05823.lean` | Re-exports all paper modules under `namespace Papers.arxiv_2607_05823` |
