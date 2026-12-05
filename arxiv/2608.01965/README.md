# Isabelle/STARK: A Formalization of zk-STARK in Isabelle/HOL (`arXiv:2608.01965`)

This directory contains a complete, `sorry`-free Lean 4 formalization of the zk-STARK protocol,
honest completeness theorem, concrete staged random-oracle soundness theorem, syntactic ROM
adversary discharge, and finite-field instantiations from Diego Marmsoler,
*"Isabelle/STARK: A Formalization of zk-STARK in Isabelle/HOL"* (`arXiv:2608.01965`),
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Isabelle/STARK: A Formalization of zk-STARK in Isabelle/HOL*
- **Author(s)**: Diego Marmsoler
- **Copyright**: Copyright © 2026 Diego Marmsoler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01965 (`arXiv:2608.01965`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Architecture

Every declaration lives inside `namespace Papers.arxiv_2608_01965` and is exported by
`Papers/arxiv_2608_01965.lean`. The formalization models the same executable prover/verifier
programs as the single source of truth for both completeness and soundness, and directly reuses
upstream Reed–Solomon codes, Hamming distance, random-oracle collision definitions, uniform `PMF`
machinery, and unconditional unique-decoding binary 2-to-1 FRI proximity-gap theorems from
`Mathlib`, `Cslib`, and `CslibFrontier`.

### Modules

| Module | Role | Source anchors in `arXiv:2608.01965` |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_01965.lean` | Umbrella export of all formalization modules | `ROOT` |
| `Papers/arxiv_2608_01965/ProbMonad.lean` | Option-state probabilistic monad `ProbStateM`, monad laws, support lemmas, and WP calculus (`wpEvent`, `wpError`, `wpSuccess`) | `Core/Prob_Monad.thy` (§3.2) |
| `Papers/arxiv_2608_01965/OracleChannel.lean` | Domain-separated hash keys, lazy random-oracle log, channel state, transcript operations (`send`, `read`, `absorb`, `challenge`, `getQueryBatch`), freshness/collision reduction, causal precedence, sponge chain decoding, and single-call WP bounds | `Core/Hash_Monad.thy`, `Core/Channel_Core.thy`, `Core/Channel_Transcript.thy`, `Soundness/Soundness_Oracle_*.thy` (§3.3, §6.1, §7.2) |
| `Papers/arxiv_2608_01965/Merkle.lean` | Binary Merkle trees (`merkleCreateRec`, `merkleOpen`, `merkleCheck`), `TreeConsistent`, `AuthenticatedOpening`, collision reduction for inconsistent openings, and `extractTable` | `Core/Merkle_Tree.thy`, `Soundness/Soundness_Partial_Merkle.thy` (§3.4, §5.2, §7.4) |
| `Papers/arxiv_2608_01965/AlgebraicSpec.lean` | Power-of-two finite-field domain `StarkDomain`, `QuerySampler` preimage and exact uniformity theorems, `Constraint`, `StarkSpec`, `compositionPoly`, `verifierAirRhs`, `honestTraceValid`, `existsValidTrace`, `badAlphaSet`, and low-degree AIR disagreement bound | `Core/Stark.thy`, `Completeness/Completeness_Algebra.thy`, `Soundness/Soundness_Core_Base.thy` (§4, §5, §7.2–7.3) |
| `Papers/arxiv_2608_01965/Protocol.lean` | Executable 2-to-1 FRI (`friFoldLayer`, `friCommitProver`/`Verifier`, `friQueryProver`/`Verifier`), executable STARK (`proverMonad`, `verifyMonad`, `starkExec`), staged security experiment, and explicit verifier query budgets | `Core/Stark.thy`, `Soundness/Staged_Security_Experiment_Core.thy` (§3, §6) |
| `Papers/arxiv_2608_01965/Completeness.lean` | Honest FRI folding & Reed–Solomon membership, coupled prover–verifier replay, support exclusion `none_not_mem_support_starkExec`, `completeness_wp_reduction`, `completeness`, and `completeness_accept_prob_one` | `Completeness/Completeness_*.thy` (§5) |
| `Papers/arxiv_2608_01965/SoundnessFRI.lean` | Exact prefix Merkle table invariance, unconditional binary 2-to-1 per-round proximity gap via `CslibFrontier`, prefix-local FRI commit/query bad events (`BadFRICommitRoundPred`, `BadFRIQueryPred`), verifier FRI support extraction, and deterministic FRI soundness dichotomy `fri_extracted_close_or_bad_event` | `Soundness/Soundness_FRI_*.thy` (§7.5, Appendix C) |
| `Papers/arxiv_2608_01965/VerifierWP.lean` | Verifier query-loop support extraction and WP probability upper bounds for `verifyMonad` against freshness/collision, single-tag challenge prefix targets, and query-batch prefix targets | `Soundness/Soundness_Oracle_Verifier.thy`, `Soundness/Soundness_Execution_Query.thy` (§7) |
| `Papers/arxiv_2608_01965/Soundness.lean` | `SoundnessParams`, composition and AIR query bad events, 7-way deterministic bad-event decomposition `verifyMonad_accept_implies_bad_event`, staged budgets (`StagedBudgets`, `stagedBudgetWellformed`, `stagedAdversaryControlled`), explicit bound `concreteRestrictedTraceStarkSoundnessBoundFor`, headline `stark_soundness`, and syntactic ROM adversary instantiation (`OracleAdversary`, `stark_soundness_rom`) | `Soundness/Soundness_FRI_Trace_Restricted_Query_Endpoint.thy`, `Soundness/Staged_Security_Experiment_*.thy` (§6–8, Appendices B–C) |
| `Papers/arxiv_2608_01965/Examples.lean` | Concrete GF(5) square-sequence completeness example (`ZMod 5`, `ω = 2`, trace `[2, 4]`) and concrete GF(17) unsatisfiable soundness & adaptive ROM adversary witness (`ZMod 17`, `ω = 3`, `evalLen = 8`, `eT = eC = 1`) | `Core/Galois_Field_5.thy`, `Examples/Square_Sequence.thy` (§9) |

## Main Results and Source Correspondence

| Paper section / source anchor (`arXiv:2608.01965`) | Lean 4 declaration (`Papers.arxiv_2608_01965.*`) |
| :--- | :--- |
| §3.2 `Core/Prob_Monad.thy`: `wp_event`, `wp_error`, `wp_bind` | `wpEvent`, `wpError`, `wpSuccess`, `wpEvent_union_le`, `wpSuccess_bind_split_le` |
| §3.3 `Core/Channel_Transcript.thy`: `send`, `read` | `send`, `sendList`, `read`, `readList`, `absorb`, `challenge`, `getQueryBatch` |
| §3.4, §7.4 `Core/Merkle_Tree.thy`, `Soundness_Partial_Merkle.thy` | `merkleCreateRec`, `merkleOpen`, `merkleCheck`, `AuthenticatedOpening`, `hasOutputCollision_of_inconsistent_openings`, `extractTable_eq_of_authenticatedOpening` |
| §4 `Core/Stark.thy`: domain injectivity, coset disjointness, alignment, sampler preimages, composition polynomial | `StarkDomain.traceDomain_injective`, `StarkDomain.evalDomain_injective`, `StarkDomain.g_pow_mul_evalDomain`, `QuerySampler.card_rawPreimage_le`, `QuerySampler.map_projectQuery_uniformOfFintype`, `compositionPoly`, `natDegree_compositionPoly_le_maxDegree`, `eval_compositionPoly_eq_verifierAirRhs` |
| §5, Appendix B `Completeness/Completeness_Verifier.thy`: `completeness_wp_reduction`, `completeness` | `completeness_wp_reduction`, `completeness`, `completeness_accept_prob_one` |
| §6, §7.1 `Soundness/Soundness_Execution_Extraction.thy`: bad-event decomposition | `verifyMonad_accept_implies_bad_event` |
| §6, §7.2 `Soundness/Soundness_Bad_Events.thy`: `composition_randomization_bad` | `BadCompositionAlphaPred`, `card_badCompositionAlphaPred_le` |
| §6, §7.3 `Soundness/Soundness_Core_Base.thy`: `query_error_bound` | `BadQueryConsistencyPred`, `toOuterMeasure_badQueryConsistencyPred_le` |
| §6, §7.5 `Soundness/Soundness_FRI*.thy`: trace & composition FRI reductions | `weightedLineGapPerRound_of_unique`, `BadFRICommitRoundPred`, `card_badFRICommitRoundPred_le`, `BadFRIQueryPred`, `toOuterMeasure_badFRIQueryPred_le`, `fri_extracted_close_or_bad_event` |
| §6 `Soundness/Staged_Security_Experiment_Core.thy`: `staged_budget_wellformed`, `staged_adversary_controlled`, `checked_staged_adversary_acceptance_probability` | `StagedBudgets`, `stagedBudgetWellformed`, `stagedAdversaryControlled`, `checkedStagedSecurityExperiment`, `checkedStagedAdversaryAcceptanceProbability` |
| §6, Appendix B `Soundness/Soundness_FRI_Trace_Restricted_Query_Endpoint.thy`: `concrete_restricted_trace_stark_soundness_bound_for`, `stark_soundness` | `concreteRestrictedTraceStarkSoundnessBoundFor`, `stark_soundness` |
| §6.1 Syntactic ROM adversary grounding `staged_adversary_controlled` | `OracleAdversary`, `stagedAdversaryControlled_of_oracleAdversary`, `stark_soundness_rom` |
| §9 `Core/Galois_Field_5.thy`, `Examples/Square_Sequence.thy` | `gf5Domain`, `gf5SquareSpec`, `gf5HonestTrace`, `gf5_honestTraceValid`, `gf5_completeness`, `gf5_completeness_accept_prob_one` |
| Joint-hypothesis non-vacuity witness for `stark_soundness` and `stark_soundness_rom` | `gf17Domain`, `gf17UnsatSpec`, `gf17SoundnessParams`, `gf17SampleAdversary`, `gf17_not_existsValidTrace`, `gf17_adversary_controlled`, `gf17_soundness_bound` |

## Formalization Notes

The source preprint (`arXiv:2608.01965`) presents the Isabelle/HOL architecture and theorem
statements in prose while deferring the literal Isabelle theory definitions to the external
repository (referencing commit `cd584c69a8f86208ea110e849a49c59bc1d758bb`). Accordingly, this
Lean 4 formalization concretely instantiates the prose-specified protocol, random-oracle, and
domain interfaces as follows:

- **Atomic query-batch random oracle**: Fiat–Shamir query sampling is realized via an atomic
  `queryBatchOracle` returning the full batch of `numQueries` field elements per call, supporting
  both the semantic staged budget interface (`StagedBudgets`, `stagedAdversaryControlled`,
  `stark_soundness`) and an unconditional syntactic adaptive ROM adversary instantiation
  (`OracleAdversary`, `stagedAdversaryControlled_of_oracleAdversary`, `stark_soundness_rom`).
- **Unique-decoding FRI soundness parameters**: Trace and composition FRI proximity parameters
  are packaged in `SoundnessParams` with explicit unique-decoding radius bounds (`hUniqueT`,
  `hUniqueC`).
- **Prefix-log Merkle extraction bridged to `CslibFrontier` binary FRI**: Table extraction for
  soundness is defined deterministically from the prefix random-oracle log via `extractTable`
  (proved coherent with `AuthenticatedOpening` away from hash-output collisions) and bridged
  directly to the unconditional unique-decoding binary 2-to-1 FRI proximity-gap theorems in
  `CslibFrontier`.
- **Power-of-two finite-field domains**: `StarkDomain` generalizes Proth fields to arbitrary
  finite fields of characteristic `≠ 2` equipped with a primitive element of multiplicative order
  divisible by `2 ^ logEvalLen` and a disjoint shifted evaluation coset.

## Upstream Libraries Reused

The formalization builds directly on upstream declarations from `Mathlib`, `Cslib`, and
`CslibFrontier` without duplicating them:

- **`Cslib`**:
  - `Cslib.Code.reedSolomon`, `Cslib.Code.eval_mem_reedSolomon`, `Cslib.Code.mem_reedSolomon`,
    `Cslib.Code.eq_of_hammingDist_le_reedSolomon`, `Cslib.Code.card_filter_eval_eq_eval_le`
  - `Cslib.Crypto.Protocols.BCS.OracleTable`
  - `Cslib.Crypto.Protocols.FRI.cosetPoint`, `cosetPoint_injective`, `cosetPoint_ne_zero`,
    `cosetEval`, `cosetEval_half`, `cosetEval_step`, `fold2Fiber`, `FRIParams`, `FRIParams.dim`,
    `FRIParams.eval`, `FRIParams.initialCode`, `FRIParams.proximityLang`, `FRIParams.rsCode`,
    `friCommitDoomed`, `friPrefixPasses`, `friOracleFilterWeight`, `card_filter_friPrefixPasses_eq`,
    `sum_agree_friOracleFilterWeight_le`
  - `Cslib.RandomOracle.HasOutputCollision`
- **`CslibFrontier`**:
  - `CslibFrontier.Probability.PMF.Uniform` (`Cslib.Probability.PMF.toOuterMeasure_le_one`,
    `toOuterMeasure_ne_top`, `toOuterMeasure_uniformOfFintype_ofPred`, etc.)
  - `CslibFrontier.Foundations.Data.Hamming`
  - `CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness` (`weightedCurveGapPerRound_of_unique`)
  - `CslibFrontier.Crypto.Protocols.FRI.Soundness.BinaryBridge`
    (`weightedLineGapPerRound_iff_weightedCurveGapPerRound`)
- **`Mathlib`**:
  - `PMF` (`Mathlib.Probability.ProbabilityMassFunction.*`), `MvPolynomial`, `Polynomial`,
    `IsPrimitiveRoot`, `ZMod`, `hammingDist`, `Finset`, and `ENNReal` (`ℝ≥0∞`).
