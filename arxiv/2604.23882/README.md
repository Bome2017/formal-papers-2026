# Pair-Trace Absorption Certificates for Regular Induced Subgraphs (`arXiv:2604.23882`)

Lean 4 formalization of Arthur F. Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz,
*Pair-Trace Absorption Certificates for Regular Induced Subgraphs* (`arXiv:2604.23882`).

Every compiled definition, lemma, proposition, theorem, corollary, conjecture statement, and worked
example in `paper.tex` is formalized in Lean 4 inside
`namespace Papers.arxiv_2604_23882` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Arthur F. Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz, *Pair-Trace Absorption
Certificates for Regular Induced Subgraphs* (`arXiv:2604.23882`, `paper.tex`).

## Source & Attribution

- **Title**: *Pair-Trace Absorption Certificates for Regular Induced Subgraphs*
- **Author(s)**: Arthur F. Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
- **Copyright**: Copyright © 2026 Arthur F. Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23882 (`arXiv:2604.23882`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2604_23882.lean`: Public umbrella re-exporting all modules below.
- `Papers/arxiv_2604_23882/Defs.lean`: Core definitions and API (`inducedDeg`, `IsRegularInduced`,
  `maxRegularInducedSize` $f(G)$, `minMaxRegularInducedSize` $F(n)$, `IsModular`,
  `modularWitnessThreshold` $M(q, m)$, `tailCount` $\rho_R$, `traceOn`, `traceMultiplicity` $n_B$,
  `indicatorVec`, `QuotConst`, `IsTopBitLabel`, `IsQFoldTwinTail`, `CoreSynchronized`,
  `IsDisjointEqualTraceTuplesCard`, `IsDisjointEqualTraceTuples`).
- `Papers/arxiv_2604_23882/ModularThreshold.lean`: Terminal modular criterion (§2), parity
  partition base (§3), conditional dyadic threshold theorem (§4), and polynomial dyadic lifting
  conjectures (§7).
- `Papers/arxiv_2604_23882/TailObstruction.lean`: Affine lift criterion (§5), exact
  complement-difference formula, next-bit obstruction $\Theta_m$, oriented orbit divisibility,
  complement-sum counterexample, and affine dyadic obstruction (§6).
- `Papers/arxiv_2604_23882/TwinTailAbsorption.lean`: $q$-fold twin-tail absorption, first-bit
  twin-pair lift, span certificate, complete core-correction criterion, self-layer completion,
  trace-multiplicity absorption, rank-rich reservoir absorption, connected and complete pair-trace
  reservoir absorption, and the 5-vertex path example (§8).
- `Papers/arxiv_2604_23882/DualCertificateAndRandom.lean`: Restricted lifting condition, decidable
  $\mathbb{F}_2$ linear-system verification, dual functional failure certificate, even parity-cut
  obstruction and algorithmic dual-vector construction, one-step certificate theorem, and random /
  uniform trace-reservoir absorption (§8 and §8.1).
- `Papers/arxiv_2604_23882/Calibrations.lean`: Singleton basis-tail absorption and first-bit
  specialization (§9.1), worked mod-2 to mod-4 lift (§9.2), perfect graph calibration including
  split, threshold, cograph, interval, chordal, and bipartite subclasses (§9.3), and neighborhood
  diversity calibration with necessary structure of hard graphs (§9.4).
- `Papers/arxiv_2604_23882/Package.lean`: Finite absorption-or-obstruction certificate package
  (§9.5).

## Correspondence to Source Paper

| Paper Item | Lean Declaration (`Papers.arxiv_2604_23882.*`) | Module |
|---|---|---|
| §2 Definition ($q$-modular) | `IsModular` | `Defs` |
| §2 Lemma (`lem:terminal`) | `terminal_modular_criterion` | `ModularThreshold` |
| §3 Lemma (`lem:parity`) | `parity_partition`, `parity_partition_div_two`, `exists_twoModular_card_ge_half` | `ModularThreshold` |
| §4 Theorem (`thm:conditional-threshold`) | `conditional_dyadic_threshold_bound`, `conditional_dyadic_threshold` | `ModularThreshold` |
| §5 Lemma (`lem:affine-lift`) | `affine_lift_criterion`, `affine_lift_criterion_zmod` | `TailObstruction` |
| §6 Proposition (`prop:complement-difference`) | `exact_complement_difference`, `exact_complement_difference_mod` | `TailObstruction` |
| §6 Corollary (`cor:next-bit`) | `isConstantMod_iff_quotMk_eq_zero`, `nextBitObstruction_indep`, `nextBitObstruction_eq_zero_iff` | `TailObstruction` |
| §6 Corollary (`cor:oriented-divisibility`) | `oriented_orbit_divisibility` | `TailObstruction` |
| §6 Example (`ex:sums-fail`) | `example_complement_sums_fail` | `TailObstruction` |
| §6 Corollary (`cor:affine-obstruction`) | `affine_dyadic_obstruction` | `TailObstruction` |
| §7 Conjectures (`conj:polynomial-lifting`, `conj:first-bit`, `conj:higher-bit`) | `PolynomialDyadicLiftingConjecture`, `FirstBitObstructionConjecture`, `HigherBitAffineObstructionConjecture`, `polynomialDyadicLifting_implies_superlog`, `polynomialDyadicLifting_iff_conj_parts` | `ModularThreshold` |
| §8 Definition (`def:q-fold-tail`) | `IsQFoldTwinTail` | `Defs` |
| §8 Theorem (`thm:twin-tail`) | `qFold_twin_tail_absorption` | `TwinTailAbsorption` |
| §8 Corollary (`cor:first-bit-pair`) | `first_bit_twin_pair` | `TwinTailAbsorption` |
| §8 Corollary (`cor:restricted-lifting`) | `restricted_lifting_step`, `restricted_lifting_superlog` | `DualCertificateAndRandom` |
| §8 Corollary (`cor:span-certificate`) | `span_certificate_core_correction`, `span_certificate_full_witness`, `span_certificate_exact_core` | `TwinTailAbsorption` |
| §8 Corollary (`cor:algorithmic-verification`) | `algorithmic_verification_span_certificate` | `DualCertificateAndRandom` |
| §8 Theorem (`thm:core-correction`) | `complete_core_correction_iff`, `exists_core_correction_iff_mem_span`, `all_blocks_core_correction_iff` | `TwinTailAbsorption` |
| §8 Corollary (`cor:self-layer`) | `self_layer_completion_iff` | `TwinTailAbsorption` |
| §8 Theorem (`thm:trace-multiplicity`) | `trace_multiplicity_absorption_iff`, `trace_multiplicity_exact_core_iff` | `TwinTailAbsorption` |
| §8 Theorem (`thm:rank-rich`) | `rank_rich_reservoir_absorption`, `rank_rich_reservoir_self_layer` | `TwinTailAbsorption` |
| §8 Theorem (`thm:pair-trace-connected`) | `connected_pair_trace_span`, `connected_pair_trace_absorption` | `TwinTailAbsorption` |
| §8 Corollary (`cor:complete-pair-trace`) | `complete_pair_trace_absorption` | `TwinTailAbsorption` |
| §8 Example (`ex:pair-trace-path`) | `example_pair_trace_path_vec`, `example_pair_trace_path` | `TwinTailAbsorption` |
| §8 Theorem (`thm:random-reservoir`) | `random_trace_reservoir_absorption` | `DualCertificateAndRandom` |
| §8 Corollary (`cor:uniform-random`) | `uniform_random_trace_reservoir` | `DualCertificateAndRandom` |
| §8 Corollary (`cor:polytime-fixed-core`) | `polytime_fixed_core_verification` | `DualCertificateAndRandom` |
| §8 Corollary (`cor:dual-certificate`) | `dual_certificate_failure_iff` | `DualCertificateAndRandom` |
| §8 Theorem (`thm:parity-cut`) | `parity_cut_obstruction_iff`, `absorption_xor_parity_cut` | `DualCertificateAndRandom` |
| §8 Theorem (`thm:certificate`) | `certificate_one_dyadic_step` | `DualCertificateAndRandom` |
| §8.1 Algorithmic certificate (`sec:algorithmic-certificate`) | `exists_dual_vector_of_not_solvable`, `algorithmic_parity_cut_of_dual_vector` | `DualCertificateAndRandom` |
| §9.1 Theorem (`thm:basis-tail`) | `singleton_basis_expansion`, `singleton_linearIndependent`, `singleton_span_top`, `basis_tail_absorption` | `Calibrations` |
| §9.1 Corollary (`cor:first-bit-basis`) | `first_bit_basis_pair_absorption` | `Calibrations` |
| §9.2 Worked example | `worked_example_mod2_to_mod4` | `Calibrations` |
| §9.3 Proposition (`prop:perfect`) | `perfect_graph_calibration`, `split_graph_calibration`, `threshold_graph_calibration`, `cograph_calibration`, `interval_graph_calibration`, `chordal_graph_calibration`, `bipartite_graph_calibration` | `Calibrations` |
| §9.4 Proposition (`prop:nd`) | `neighborhood_diversity_calibration` | `Calibrations` |
| §9.4 Corollary (`cor:hard-structure`) | `hard_graph_neighborhood_diversity_gt`, `hard_family_neighborhood_diversity_omega` | `Calibrations` |
| §9.5 Theorem (`thm:package`) | `absorption_or_obstruction_certificate`, `three_part_dyadic_certificate` | `Package` |

## Scope

- All proofs depend exclusively on standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- Sections 10 (*Scope and limitations*) and 11 (*Conclusion*) are prose-only discussion sections
  with no mathematical claims beyond the results proved in Sections 2–9.
- See `## Formalization Notes` for source-paper formalization notes status (`None.`).
