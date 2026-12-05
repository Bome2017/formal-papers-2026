module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.Defs
public import Papers.arxiv_2610_13556.Counterexamples
public import Papers.arxiv_2610_13556.WeakComposition
public import Papers.arxiv_2610_13556.OrdinaryComposition
public import Papers.arxiv_2610_13556.Steinitz
public import Papers.arxiv_2610_13556.WeakStabilization
public import Papers.arxiv_2610_13556.OrdinaryRepetition
public import Papers.arxiv_2610_13556.OrdinaryRepetitionGrowth
public import Papers.arxiv_2610_13556.OrdinaryRepetitionRecurrence
public import Papers.arxiv_2610_13556.StructuralDichotomy
public import Papers.arxiv_2610_13556.Presburger
public import Papers.arxiv_2610_13556.VertexCoverPresburger
public import Papers.arxiv_2610_13556.VertexCoverFPT
public import Papers.arxiv_2610_13556.CocoverChromatic
public import Papers.arxiv_2610_13556.CocoverCollapsed
public import Papers.arxiv_2610_13556.CocoverFPT
public import Papers.arxiv_2610_13556.CocoverPromotedSymm
public import Papers.arxiv_2610_13556.CocoverWeakFPT
public import Papers.arxiv_2610_13556.RecognitionMain

/-!
# Disjoint Unions and Fixed-Parameter Algorithms for Chromatic Villainy

Root aggregator module re-exporting all Lean 4 formalizations for Jiang Jiang, Yuhan Jiang,
Yiyang Li, Lujia Wang, and Aitao Zhang, *"Disjoint unions and fixed-parameter algorithms for
chromatic villainy"* (`arXiv:2610.13556v1`).

All declarations are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2610_13556`.

## Main declarations

- **Core definitions & invariants** (`Papers.arxiv_2610_13556.Defs`): `profile`,
  `allProfiles`, `feasibleProfilesOf`, `wordClass`, `properClassOf`, `minProperDist`,
  `minProperDistWithProfile`, `paletteRadius`, `paletteWeakVillainy`, `fixingNumber`,
  `paletteDefect`, `repairRadiusOf`, `villainy`, `weakVillainy`.
- **Disjoint union counterexamples** (`Papers.arxiv_2610_13556.Counterexamples`):
  `exists_weakVillainy_sum_completeGraph_fin3_lt`,
  `max_card_sub_hammingDist_ge_of_disjoint_fiber` (`\eqref{union:disjoint-class-bound}`), and
  `exists_villainy_self_sum_lt`.
- **Weak composition & repetition** (`Papers.arxiv_2610_13556.WeakComposition`,
  `Papers.arxiv_2610_13556.Steinitz`, `Papers.arxiv_2610_13556.WeakStabilization`):
  `transferSurplus`, `paletteWeakVillainy_sum_eq`,
  `weakVillainy_sum_eq_iff_equal_chromaticNumber`,
  `paletteWeakVillainy_repGraph_eq_of_dvd`,
  `effective_weak_repetition`, and
  `all_repetition_weakVillainy_tfae`.
- **Ordinary composition & repetition** (`Papers.arxiv_2610_13556.OrdinaryComposition`,
  `Papers.arxiv_2610_13556.OrdinaryRepetition`,
  `Papers.arxiv_2610_13556.OrdinaryRepetitionGrowth`,
  `Papers.arxiv_2610_13556.OrdinaryRepetitionRecurrence`):
  `responseFrontier`, `minPlusConv`, `responseFrontier_sum`, `villainy_sum_eq_add_iff`,
  `exists_optimal_fracSource_card_support_le`,
  `ordinary_repetition_linear_growth`, `fixingNumber_le_ordinaryRepSlope`,
  `ordinary_repetition_eventual_recurrence`, and
  `tendsto_ordinary_sub_weakVillainy_repGraph_atTop_of_ne`.
- **FPT recognition & exact computation** (`Papers.arxiv_2610_13556.StructuralDichotomy`,
  `Papers.arxiv_2610_13556.Presburger`, `Papers.arxiv_2610_13556.VertexCoverPresburger`,
  `Papers.arxiv_2610_13556.VertexCoverFPT`, `Papers.arxiv_2610_13556.CocoverChromatic`,
  `Papers.arxiv_2610_13556.CocoverCollapsed`, `Papers.arxiv_2610_13556.CocoverFPT`,
  `Papers.arxiv_2610_13556.CocoverPromotedSymm`, `Papers.arxiv_2610_13556.CocoverWeakFPT`,
  `Papers.arxiv_2610_13556.RecognitionMain`):
  `min_pairTokens_matchingNumber_le_weakVillainy`,
  `structural_dichotomy_of_weakVillainy_le`,
  `computeVillainyCover_eq`,
  `computeVillainyCocover_eq`, `computeWeakVillainyCocover_eq`,
  `recognizeVillainyBounded_eq`, `computeVillainyExact_eq`,
  `fixed_threshold_polytime_complexity`, and
  `polytime_of_polytime_reduction_to_fixed_threshold`.

## Source correspondence

- Source preprint: `chromatic_villainy_unions_recognition.tex`
  (`arXiv:2610.13556v1`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_13556

end Papers.arxiv_2610_13556
