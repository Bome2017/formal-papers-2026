# Recent progress in the construction of Hadamard matrices (`arXiv:2610.27175v1`)

Formalization in Lean 4 (`v4.36.0`, `module` system) of the definitions, constructions,
structural lemmas, theorems, corollaries, and open conjectures in Ronan Egan, Ilias S. Kotsireas,
Stephen London, and Pádraig Ó Catháin, *Recent progress in the construction of Hadamard matrices*,
`arXiv:2610.27175v1` (`surveyV1_Oct2026.tex`). All proved results
are established under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`); open
conjectures from Section 5 are stated as explicit named `Prop` predicates rather than axioms.

## Source & Attribution

- **Title**: *Recent progress in the construction of Hadamard matrices*
- **Author(s)**: Ronan Egan, Ilias S. Kotsireas, Stephen London, Pádraig Ó Catháin
- **Copyright**: Copyright © 2026 Ronan Egan, Ilias S. Kotsireas, Stephen London, Pádraig Ó Catháin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.27175 (`arXiv:2610.27175v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all main definitions, algebraic/combinatorial matrix constructions,
  autocorrelation and character-theoretic identities, maximal-determinant bounds, concrete
  non-degenerate witnesses, and named `Prop` statements of the open conjectures across Sections 1–5
  of `surveyV1_Oct2026.tex`. Large computer-search tables of
  specific sequences/matrices and deep existence classifications cited as external literature
  (e.g. Kharaghani–Tayfeh-Rezaie for order `428` and Alpöge–Voinov–Reynolds-Haertle for order
  `668`) are documented via the general algebraic frameworks (`goethalsSeidelArray`,
  `cosetBorderedGSArray`, `IsTMatrices`, `IsLegendrePair`) and Section 5 conjecture predicates
  rather than unproved axioms.

## Module & Section Correspondence

| Module | Source Section (`surveyV1_Oct2026.tex`, `arXiv:2610.27175v1`) | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_27175/HadamardDeterminant.lean` | Sections 1–2 (Theorem 1, Definition 1) | `IsSignMatrix`, `IsZeroOneSignMatrix`, `isHadamard_int_iff`, `IsComplexHadamard`, `IsButsonHadamard`, `isButsonHadamard_two_iff_isHadamard_int`, `hadamard_det_bound`, `hadamard_det_eq_iff`, `hadamard_det_eq_iff_isHadamard`, `hadamard_det_bound_complex`, `AreHadamardEquiv`, `exists_normalized_hadamardEquiv`, `hadamard_order_dvd_four_or_le_two`, `sylvesterMatrix`, `isHadamard_sylvesterMatrix` |
| `Papers/arxiv_2610_27175/PaleyConstruction.lean` | Section 2 (Theorem 2) | `jacobsthalMatrix`, `sum_quadraticChar_mul_shift`, `jacobsthalMatrix_mul_transpose`, `jacobsthalMatrix_mul_allOnes`, `IsSkewHadamard`, `IsConferenceMatrix`, `paleyTypeIMatrix`, `paleyTypeIIMatrix`, `paley_typeI_skew_hadamard`, `paley_typeII_hadamard` |
| `Papers/arxiv_2610_27175/ComplementarySequences.lean` | Section 4 (Table 4) | `naf`, `seqPaf`, `seqPaf_eq_naf_add_naf`, `IsGolayPair`, `IsComplexGolayPair`, `IsBaseSequences`, `IsTurynTypeSequences`, `IsTSequences`, `IsTMatrices`, `.toBaseSequences`, `.toTSequences`, `.toTMatrices`, `exists_isTMatrices_not_isTSequences` |
| `Papers/arxiv_2610_27175/GroupDevelopedAndGS.lean` | Sections 2.1, 3 (Theorem 3) | `groupDevMatrix`, `IsGroupDev`, `IsCirculant`, `negPermMatrix`, `backDiagMatrix`, `IsReversalInvol`, `paf`, `sum_paf_eq_sq`, `sum_rowSum_sq_eq_four_mul_add_sum_paf`, `IsWilliamsonType`, `IsWilliamson`, `williamsonArray`, `isHadamard_williamsonArray`, `goethalsSeidelArray`, `isHadamard_goethalsSeidelArray_groupDev`, `isHadamard_goethalsSeidelArray_circulant` |
| `Papers/arxiv_2610_27175/BorderedConstructions.lean` | Sections 2.1, 3 (Theorems 4, 5, and 7) | `fgsBorderedMatrix`, `isHadamard_fgsBorderedMatrix_groupDev`, `isHadamard_fgsBorderedMatrix`, `fgs_gram_rowSum_sq_and_odd`, `IsLegendrePair`, `IsLegendrePair.isHadamard_fgsBorderedMatrix`, `legendreSeq`, `seqPaf_legendreSeq`, `isLegendrePair_legendreSeq_self`, `borderedGSArray`, `isHadamard_borderedGSArray_groupDev`, `isHadamard_borderedGSArray_circulant`, `borderedGS_gram_rowSum_sq`, `cosetIncidenceMatrix`, `blockCosetIncidence`, `cosetBorderedGram_iff_paf`, `cosetBorderedGSArray`, `isHadamard_cosetBorderedGSArray` |
| `Papers/arxiv_2610_27175/MultipliersAndSpectra.lean` | Section 3 (Definition 2, Lemma 6, Tables 1–2) | `IsMultiplierInvariant`, `isMultiplierInvariant_iff_orbit`, `paf_apply_multiplier`, `paf_translate`, `exists_multiplierInvariant_translate`, `prime_multiplier_orbit_count`, `negOneSupport`, `diffCount`, `IsSupplementaryDiffSets`, `IsDivisibleDiffFamily`, `paf_eq_card_sub_four_mul_diffCount`, `paf_sum_iff_isSupplementaryDiffSets`, `paf_sum_iff_isDivisibleDiffFamily`, `charTransform`, `normSq_charTransform_eq_sum_paf`, `sum_normSq_charTransform_eq`, `spectralFlatness`, `parseval_spectralFlatness_b_zero`, `tableTwelve_prime_orbit_counts` |
| `Papers/arxiv_2610_27175/RecursiveConstructions.lean` | Sections 4, 5.3–5.4 | `cooperWallisBlocks`, `cooperWallisBlocks_mem_pm_one`, `cooperWallisBlocks_sum_mul_transpose`, `isHadamard_cooperWallis_williamson`, `IsCirculantBlockHadamard`, `seberryYamadaBlocks`, `seberryYamadaBlocks_groupDev`, `seberryYamadaBlocks_mem_pm_one`, `seberryYamadaBlocks_sum_mul_transpose`, `isHadamard_seberryYamada`, `bh4RealPart`, `bh4ImagPart`, `bh4ToRealMatrix`, `isHadamard_bh4ToRealMatrix`, `IsModularHadamard`, `IsModularHadamard.of_isHadamard`, `IsModularHadamard.isHadamard_of_card_lt`, `HadamardConjecture`, `MModularHadamardConjecture`, `hadamardConjecture_iff_infinitely_many_modular` |
| `Papers/arxiv_2610_27175/OpenProblems.lean` | Sections 1, 4–5 (Table 5, Problems 1–16) | `tableFiveOpenOrders`, `tableFiveOpenOrders_length`, `tableFiveOpenOrders_nodup`, `tableFiveOpenOrders_bounds`, `tableFiveAllPrimes_prime_and_mod_four`, `barbaBound`, `ehlichWojtasBound`, `barba_sq_le_hadamard_pow`, `ehlichWojtas_sq_le_hadamard_pow`, `cohn_ehlich_locus_mod_four_and_seven`, `isGroupDev_isHadamard_iff_normSq_charTransform`, `LegendrePairConjecture`, `KotsireasLegendreUncompressionConjecture`, `TurynTypeConjecture`, `SkewHadamardConjecture`, `BarbaBoundAttainmentConjecture`, `FourthRootButsonConjecture`, `fourthRootButsonConjecture_implies_hadamardConjecture`, `SixthRootButsonConjecture`, `Modular128HadamardConjecture`, `Modular7HadamardConjecture`, `ArithmeticProgressionHadamardConjecture`, `BoundedExponentHadamardConjecture`, `RyserCirculantConjecture`, `SkewHadamardDiffSetConjecture`, `CocyclicHadamardConjecture` |
| `Papers/arxiv_2610_27175.lean` | Root barrel | Publicly re-exports all eight modules above |

## Formalization Notes

- In `surveyV1_Oct2026.tex`, `lemma` shares the `theorem` counter (`\newtheorem{lemma}[theorem]{Lemma}`), so the seven numbered statements are Theorems 1–5, Lemma 6 (multiplier invariance of periodic autocorrelation, `paf_apply_multiplier`), and Theorem 7 (coset-bordered Goethals–Seidel construction, `isHadamard_cosetBorderedGSArray`).
