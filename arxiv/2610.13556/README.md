# Disjoint Unions and Fixed-Parameter Algorithms for Chromatic Villainy

Lean 4 formalization of Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia Wang, and Aitao Zhang,
*"Disjoint unions and fixed-parameter algorithms for chromatic villainy"* (`arXiv:2610.13556v1`).

## Source & Attribution

- **Title**: Disjoint unions and fixed-parameter algorithms for chromatic villainy
- **Authors**: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia Wang, Aitao Zhang
- **Copyright**: Copyright © 2026 Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia Wang, Aitao Zhang
  (retained by the author(s) under the license below)
- **Source**: <https://arxiv.org/abs/2610.13556> (`arXiv:2610.13556v1`, 2026-10-09, `math.CO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in
  Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation
  (`Papers/arxiv_2610_13556.lean`, `Papers/arxiv_2610_13556/*.lean`, `README.md`) are
  an AI-generated formalization adapted from the source preprint. Mathematical definitions,
  constructions, and proofs were translated and formalized in Lean 4; no endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, counterexamples, structural theorems, linear/integer
  programming repetition asymptotics, Presburger quantifier elimination, and fixed-parameter
  tractable recognition and exact computation algorithms across Sections 2–5 of `arXiv:2610.13556v1`
  (`chromatic_villainy_unions_recognition.tex`).

## Section-to-Module Mapping

| Paper Section & Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, color profiles, repair radii, $B(G)$, $B_{\mathrm w}(G)$, $\beta_k(G)$, $F_k(G)$) | [`Defs.lean`](Papers/arxiv_2610_13556/Defs.lean) | `profile`, `allProfiles`, `feasibleProfilesOf`, `minProperDist`, `minProperDistWithProfile`, `paletteRadius`, `paletteWeakVillainy`, `fixingNumber`, `villainy`, `weakVillainy` |
| Section 3 (Double star $T_s$ & biclique-join $J_t$ strict superadditivity counterexamples) | [`Counterexamples.lean`](Papers/arxiv_2610_13556/Counterexamples.lean) | `exists_weakVillainy_sum_completeGraph_fin3_lt`, `max_card_sub_hammingDist_ge_of_disjoint_fiber`, `exists_villainy_self_sum_lt` |
| Section 4.1–4.2 (Transfer surplus, weak composition law, cyclic repetition, TFAE additivity) | [`WeakComposition.lean`](Papers/arxiv_2610_13556/WeakComposition.lean) | `transferSurplus`, `paletteWeakVillainy_sum_eq`, `weakVillainy_sum_eq_iff_equal_chromaticNumber`, `paletteWeakVillainy_repGraph_eq_of_dvd`, `all_repetition_weakVillainy_tfae` |
| Section 4.2 (Steinitz lemma & effective weak repetition stabilization / eventual periodicity) | [`Steinitz.lean`](Papers/arxiv_2610_13556/Steinitz.lean), [`WeakStabilization.lean`](Papers/arxiv_2610_13556/WeakStabilization.lean) | `steinitz_rearrangement`, `effective_weak_repetition`, `computeWeakRepetitionData` |
| Section 4.3 (Response antichains, min-plus convolution, ordinary disjoint union law, $2P_3$) | [`OrdinaryComposition.lean`](Papers/arxiv_2610_13556/OrdinaryComposition.lean) | `responseFrontier`, `minPlusConv`, `responseFrontier_sum`, `villainy_sum_eq_add_iff` |
| Section 4.4 (Fractional transport LP, slope $\Lambda(G) \ge F_{\chi(G)}(G)$, Graver IP proximity) | [`OrdinaryRepetition.lean`](Papers/arxiv_2610_13556/OrdinaryRepetition.lean), [`OrdinaryRepetitionGrowth.lean`](Papers/arxiv_2610_13556/OrdinaryRepetitionGrowth.lean) | `ordinaryRepSlope`, `exists_optimal_fracSource_card_support_le`, `intRepairCost_sub_fracRepairCost_bounds`, `ordinary_repetition_linear_growth`, `fixingNumber_le_ordinaryRepSlope` |
| Section 4.4 (Eventual periodic recurrence for $B(mG)$ & linear gap divergence) | [`OrdinaryRepetitionRecurrence.lean`](Papers/arxiv_2610_13556/OrdinaryRepetitionRecurrence.lean) | `ordinary_repetition_eventual_recurrence`, `computeOrdinaryRepRecurrence`, `tendsto_ordinary_sub_weakVillainy_repGraph_atTop_of_ne`, `decidable_ordinaryRepSlope_eq_fixingNumber` |
| Section 5.1–5.2 (Matching lower bound, structural dichotomy, type profiles & exact Hamming distance) | [`StructuralDichotomy.lean`](Papers/arxiv_2610_13556/StructuralDichotomy.lean) | `min_pairTokens_matchingNumber_le_weakVillainy`, `structural_dichotomy_of_weakVillainy_le`, `minProperDist_eq_minTypeCost` |
| Section 5.3 (Cooper Presburger QE & FPT algorithm parameterized by vertex cover size) | [`Presburger.lean`](Papers/arxiv_2610_13556/Presburger.lean), [`VertexCoverPresburger.lean`](Papers/arxiv_2610_13556/VertexCoverPresburger.lean), [`VertexCoverFPT.lean`](Papers/arxiv_2610_13556/VertexCoverFPT.lean) | `cooperQE`, `eval_cooperQE`, `coverParamFormula`, `computeVillainyCover_eq`, `computeWeakVillainyCover_eq`, `coverAlgorithmSteps_le` |
| Section 5.4 (Chromatic number via matchings, singleton color collapse, promoted symmetry, cocover FPT) | [`CocoverChromatic.lean`](Papers/arxiv_2610_13556/CocoverChromatic.lean), [`CocoverCollapsed.lean`](Papers/arxiv_2610_13556/CocoverCollapsed.lean), [`CocoverFPT.lean`](Papers/arxiv_2610_13556/CocoverFPT.lean), [`CocoverPromotedSymm.lean`](Papers/arxiv_2610_13556/CocoverPromotedSymm.lean), [`CocoverWeakFPT.lean`](Papers/arxiv_2610_13556/CocoverWeakFPT.lean) | `computeChromaticNumberCocover_eq`, `minProperDistWithProfile_eq_inf_collapseSingletons`, `computeVillainyCocover_eq`, `exists_promoted_symm_coloring`, `computeWeakVillainyCocover_eq` |
| Section 5.5 (Main FPT recognition & exact computation theorems, fixed-$t$ polynomial complexity) | [`RecognitionMain.lean`](Papers/arxiv_2610_13556/RecognitionMain.lean) | `recognizeVillainyBounded_eq`, `recognitionBoundedSteps_le`, `computeVillainyExact_eq`, `exactVillainySteps_le`, `fixed_threshold_polytime_complexity`, `polytime_of_polytime_reduction_to_fixed_threshold` |
