# Groupoid Homology and Classifying-Space Homology Are Not Isomorphic (`arXiv:2602.13375v3`)

This directory contains a complete, `sorry`-free Lean 4 formalization of Luciano Melodia's preprint
*Groupoid Homology and Classifying-Space Homology Are Not Isomorphic* (`arXiv:2602.13375v3`,
compiled source
`melodia-groupoid-homology-arxiv.tex`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Groupoid Homology and Classifying-Space Homology Are Not Isomorphic*
- **Author(s)**: Luciano Melodia
- **Copyright**: Copyright © 2026 Luciano Melodia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13375 (`arXiv:2602.13375v3`); arXiv math.AT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Fiberwise-sum pushforward, étale and ample groupoids, nerve, and Moore complex
  (`Pushforward.lean`, `GroupoidHomology.lean`)**:
  Formalizes compactly supported locally constant functions and fiberwise-sum pushforward
  functoriality and homeomorphism pullback (`fiberPushforward`, `fiberPushforwardHom`,
  `compactlySupported_int_locallyConstant_fiberSum`, `lem_pushforward`,
  `lem_pushforward_homeomorph`), topological, étale, and ample groupoids (`HasCompactOpenBasis`,
  `IsPaperEtaleGroupoid`, `IsPaperAmpleGroupoid`, bridged to `AmpleGroupoid.IsAmpleGroupoid`),
  all three cases of Example `\label{ex:unit}` (discrete groups, unit groupoids of locally compact
  Hausdorff spaces including the Cantor set, and the non-ample unit groupoid of `ℝ`), coface and
  nerve simplicial identities (`lem_coface`, `lem_nerve`), topological and local-homeomorphism
  properties of ample groupoid nerves (`lem_nervefacts`), and the Matui Moore complex and boundary
  identity (`matuiSimplicialObj`, `matuiMooreComplex`, `matuiHomology`,
  `mooreComplex_specification`, `lem_boundary`).
- **Matui groupoid homology of the Cantor unit groupoid (`Main.lean`)**:
  Identifies each nerve level of `Discrete X` with `X` (`unitNervePi`, `unitNerveIota`,
  `unitPushforwardEquiv`, `unitPushforwardIso`), shows every face pushforward conjugates to the
  identity on `C(X, ℤ)` (`lem_faces`), computes the alternating Moore differentials
  (`mooreDifferential_eq_sum_id`, `mooreDifferential_odd_eq_zero`, `mooreDifferential_even_eq_id`),
  establishes `H_0(Discrete X; ℤ) ≅ C(X, ℤ)` and `H_n(Discrete X; ℤ) = 0` for all `n ≥ 1`
  (`mooreHomologyZeroIso`, `mooreHomology_higher_isZero`), and formalizes the explicit contracting
  homotopy of Remark `\label{rem:homotopy}` (`unitMooreContractingHomotopy`, `rem_homotopy_pos`,
  `rem_homotopy_zero_fails`).
- **Classifying space and singular homology (`ClassifyingSpace.lean`)**:
  Defines `classifyingSpace` and `constSimplicialSpace`, proves the simplicial isomorphism
  `N_•(Discrete X) ≅ cX` (`lem_iso`), realization functoriality on isomorphisms (`lem_realfunct`),
  the canonical homeomorphism `|cY| ≃ₜ Y` (`lem_const`), and the resulting homeomorphism
  `B(Discrete X) ≃ₜ X` (`classifyingSpaceUnitGroupoidHomeomorph`). Identifies
  `H_0^{sing}(Y; ℤ) ≅ (ZerothHomotopy Y →₀ ℤ)` (`singularHomologyZeroIsoFinsupp`),
  `H_0^{sing}(B(Discrete X); ℤ) ≅ (X →₀ ℤ)` for totally disconnected `X`
  (`singularHomologyZeroClassifyingSpaceUnitGroupoid`), and higher-degree vanishing
  `H_n^{sing}(B(Discrete X); ℤ) = 0` for `n ≥ 1`
  (`singularHomology_higher_isZero_of_totallyDisconnected`,
  `singularHomology_higher_isZero_classifyingSpaceUnitGroupoid`, `rem_onlydeg0_agreement`).
- **Cantor cylinders, cardinality separation, and main non-isomorphism (`CantorCylinders.lean`,
  `Main.lean`)**:
  Establishes the cylinder basis, prefix dichotomy, and level-`N` clopen partition
  (`isTopologicalBasis_wordCylinder`, `finCylinder`, `finCylinder_dichotomy`,
  `finCylinder_partition`), uniform resolution (`lem_resolution`), the level-`N` subgroup
  exhaustion `R_N ≃+ ((Fin N → Bool) → ℤ)` (`levelSubgroup`, `levelSubgroupEvalEquiv`,
  `iSup_levelSubgroup_eq_top`), countable infinity `#C(X, ℤ) = ℵ₀` (`lem_countable`,
  `mk_continuous_nat_bool_int`), exact continuum cardinality `#(X →₀ ℤ) = 2^{ℵ_0}`
  (`mk_finsupp_int_nat_bool`), and the full statement of Proposition `\label{prop:main}` on
  `ℕ → Bool` (`prop_main_nat_bool`), the ternary Cantor set `cantorSet` (`prop_main_cantorSet`),
  and any Brouwer-Cantor space (`prop_main_brouwer_cantor`).

## Section-to-Module Mapping

| Source section / label | Lean module | Key declarations |
| :--- | :--- | :--- |
| `\label{def:groupoid}`, `\label{def:etale}` | `GroupoidHomology.lean` | `HasCompactOpenBasis`, `IsPaperEtaleGroupoid`, `IsPaperAmpleGroupoid`, `isPaperAmpleGroupoid_iff_ampleGroupoid` |
| `\label{ex:unit}` | `GroupoidHomology.lean` | `ex_unit_discrete_group`, `ex_unit_space`, `ex_unit_cantor`, `ex_unit_real` |
| `\label{lem:coface}`, `\label{lem:nerve}` | `GroupoidHomology.lean` | `lem_coface`, `simplicialSpace_iso_of_levelwise_homeo`, `lem_nerve` |
| `\label{lem:nervefacts}` | `GroupoidHomology.lean` | `lem_nervefacts_lch`, `lem_nervefacts_face`, `lem_nervefacts` |
| `\label{def:Cc}`, `\label{lem:pushforward}` | `Pushforward.lean` | `fiberPushforward`, `fiberPushforwardHom`, `compactlySupported_int_locallyConstant_fiberSum`, `lem_pushforward`, `lem_pushforward_homeomorph` |
| `\label{def:moore}`, `\label{def:homology}` | `GroupoidHomology.lean` | `matuiSimplicialObj`, `matuiMooreComplex`, `matuiHomology`, `mooreComplex_specification`, `lem_boundary` |
| `\label{sec:moore}`, `\label{rem:homotopy}` | `Main.lean` & `CantorCylinders.lean` | `isTopologicalBasis_wordCylinder`, `finCylinder`, `unitNervePi`, `unitNerveIota`, `unitPushforwardEquiv`, `unitPushforwardIso`, `lem_faces`, `mooreDifferential_eq_sum_id`, `mooreDifferential_odd_eq_zero`, `mooreDifferential_even_eq_id`, `mooreHomologyZeroIso`, `mooreHomology_higher_isZero`, `unitMooreContractingHomotopy`, `rem_homotopy_pos`, `rem_homotopy_zero_fails` |
| `\label{def:const}`, `\label{lem:const}` | `ClassifyingSpace.lean` | `classifyingSpace`, `constSimplicialSpace`, `lem_iso`, `lem_realfunct`, `lem_const`, `classifyingSpaceUnitGroupoidHomeomorph` |
| `\label{def:dirsum}`, `\label{rem:onlydeg0}` | `ClassifyingSpace.lean` & `Main.lean` | `coprodConstIntIsoFinsupp`, `singularHomologyZeroIsoFinsupp`, `zerothHomotopyEquivSelfOfTotallyDisconnected`, `singularHomologyZeroClassifyingSpaceUnitGroupoid`, `singularHomologyClassifyingSpaceUnitGroupoidIso`, `toSSetIsoConstOfTotallyDisconnected`, `singularHomology_higher_isZero_of_totallyDisconnected`, `singularHomology_higher_isZero_classifyingSpaceUnitGroupoid`, `rem_onlydeg0_agreement` |
| `\label{sec:cardinality}`, `\label{lem:countable}` | `CantorCylinders.lean` | `finCylinder_nonempty`, `finCylinder_dichotomy`, `finCylinder_partition`, `lem_resolution`, `levelSubgroup`, `levelSubgroupEvalEquiv`, `iSup_levelSubgroup_eq_top`, `lem_countable`, `mk_continuous_nat_bool_int`, `mk_finsupp_int_nat_bool`, `isEmpty_addCommGrpIso_continuous_nat_bool_finsupp`, `isEmpty_addCommGrpIso_continuous_cantorSet_finsupp`, `isEmpty_addCommGrpIso_continuous_brouwerCantor_finsupp` |
| `\label{prop:main}` | `Main.lean` | `prop_main_nat_bool`, `prop_main_cantorSet`, `prop_main_brouwer_cantor` |
| Top-level re-export | `Papers/arxiv_2602_13375.lean` | Re-exports `CantorCylinders`, `ClassifyingSpace`, `GroupoidHomology`, `Main`, and `Pushforward` |

## Formalization Notes

None.
