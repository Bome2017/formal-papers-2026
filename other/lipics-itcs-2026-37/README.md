# New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String

Lean 4 (`v4.36.0`) formalization of **New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String** by Lijie Chen, Yang Hu, and Hanlin Ren (LIPIcs ITCS 2026, doi:10.4230/LIPIcs.ITCS.2026.37).

## Source & Attribution

- **Title**: *New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String*
- **Author(s)**: Lijie Chen, Yang Hu, and Hanlin Ren
- **Copyright**: Copyright © Lijie Chen, Yang Hu, and Hanlin Ren (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2026-37`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37; LIPIcs ITCS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every problem, definition, claim, lemma, theorem, and corollary in the paper — including both the proved results of Sections 2–3 (Theorem 15, Claim 18, Lemma 17, Claim 20, Theorem 4, Claim 21, Corollary 22, and Theorem 3 for `pr-PostBPE` and `pr-MA_E`) and the results whose proofs were deferred in the ITCS extended abstract (Lemma 8, Theorem 6, Theorem 5, and Theorem 7) — is proved from first principles.

## Overview of Modules

| Module | Contents |
| --- | --- |
| `Papers.lipics_itcs_2026_37.Defs` | Problems 1–2 (`MissingString`, `xorMissingString`), Definitions 10–14, 16, 19, finite-field multilinear extension oracle (`FiniteFieldSpec`, `MleQuery`, `mleOracle`), oracle wire-size classes, and relativized classes (`PromisePostBPEWithOracle`, `PromiseMAEWithOracle`, `BPEWithOracle`, `EWithOracle`, `RobustMAEWithOracle`). |
| `Papers.lipics_itcs_2026_37.RectangleBound` | Claim 18, Lemma 17 (informal Lemma 9) with arbitrary auxiliary finite spaces, and iterated list-solver rectangle bound. |
| `Papers.lipics_itcs_2026_37.PostBPPCommunication` | Claim 20 (`PostBPPProtocol` to `ApproxMajorityCover`), Theorem 4 (single-output and list-solver versions), Claim 21 (pseudodeterministic amplification), and Corollary 22. |
| `Papers.lipics_itcs_2026_37.RobustFMA` | Lemma 8 (robust FMA communication lower bound with auxiliary finite spaces). |
| `Papers.lipics_itcs_2026_37.MultilinearSimulation` | Multilinear extension uniqueness (Def 14), first-bit affine splitting, query-length locality, and Theorem 15 (deterministic and PostBPP communication simulations of `mleOracle`). |
| `Papers.lipics_itcs_2026_37.OracleSliceCircuits` | Bit-length oracle slice encodings, linear-size non-solution circuits (`xorNonSolCircuitBit`, `xorNonSolCircuitPad`), state relabelling invariance, and König's lemma (`koenig_infinite_branch`). |
| `Papers.lipics_itcs_2026_37.PostBPEStage` | Stage diagonalization lemma (`stage_diagonalize_postBPP`) and Han–Hemaspaandra–Thierauf single-input PostBPP simulation of `MA_E` verifiers (`maeToPostBPP_single`). |
| `Papers.lipics_itcs_2026_37.PostBPEBarrier` | Theorem 3 (`pr-PostBPE^{Ã₁} ⊆ i.o.-SIZE^{A₁}[O(n)]` and `pr-MA_E^{Ã₁} ⊆ i.o.-SIZE^{A₁}[O(n)]`). |
| `Papers.lipics_itcs_2026_37.WinWinCommunication` | Theorem 6 (win-win multi-instance BPP and list-solver communication lower bound via gap induction). |
| `Papers.lipics_itcs_2026_37.BPEBarrier` | Theorem 5 (`BPE^{Ã₂} ⊆ SIZE^{A₂}[O(n)]` on all input lengths via geometric schedule and König's lemma). |
| `Papers.lipics_itcs_2026_37.RobustMAEStage` | `IsSuperHalfExponential`, deterministic `E` rectangle-shrinking (`shrink_rect_det_E`), and robust `MA_E` rectangle-shrinking via Lemma 8 (`shrink_rect_robust_MAE`). |
| `Papers.lipics_itcs_2026_37.RobustMAEBarrier` | Theorem 7 (half-exponential algebrization barrier for `E^{Ã₃}` and `Rob_h-MA_E^{Ã₃}`). |
| `Papers.lipics_itcs_2026_37.Witnesses` | Non-vacuity witnesses on concrete intended-domain objects (parameters `(18, 360)`, `𝔽_2` multilinear query, `h(n) = 2 ^ √n` super-half-exponential witness, protocols, and oracle languages). |

## Claim-to-Formalization Correspondence

| Source Item | Lean Declaration | Module | Status |
| --- | --- | --- | --- |
| Problem 1 (`Missing-String(n, m)`) | `MissingString`, `missingString_total` | `Defs` | Proved |
| Problem 2 (`XOR-Missing-String(n, m)`) | `xorMissingString`, `xorMissingString_total` | `Defs` | Proved |
| Theorem 3 (`pr-PostBPE` & `pr-MA_E` barrier) | `theorem3_algebrization_barrier`, `theorem3_postBPE_algebrization_barrier`, `theorem3_maE_algebrization_barrier` | `PostBPEBarrier` | Proved |
| Theorem 4 (PostBPP lower bound) | `theorem4_postBPP_lower_bound`, `theorem4_postBPP_list_lower_bound` | `PostBPPCommunication` | Proved |
| Theorem 5 (`BPE` barrier) | `theorem5_bpe_algebrization_barrier` | `BPEBarrier` | Proved |
| Theorem 6 (Win-Win BPP lower bound) | `winwin_list_lower_bound`, `theorem6_winwin_bpp_lower_bound` | `WinWinCommunication` | Proved |
| Theorem 7 (Half-exponential `E ∪ Rob-MA_E` barrier) | `IsSuperHalfExponential`, `theorem7_robust_maE_half_exp_barrier` | `RobustMAEStage`, `RobustMAEBarrier` | Proved |
| Lemma 8 (Robust FMA lower bound) | `lemma8_robust_fma_lower_bound`, `lemma8_robust_fma_lower_bound_aux` | `RobustFMA` | Proved |
| Lemma 9 / Lemma 17 (Rectangle bound) | `lemma17_rectangle_bound`, `xorMissingString_rectangle_bound_aux`, `xorMissingString_rectangle_bound_list_aux` | `RectangleBound` | Proved |
| Definition 10 (Search problem) | `SearchProblem`, `SearchProblem.IsTotal` | `Defs` | Defined |
| Definition 11 (`pr-PostBPP`, `pr-PostBPE`) | `PostBPPAcceptsAt`, `PromisePostBPP`, `PromisePostBPEWithOracle` | `Defs` | Defined |
| Definition 12 (`pr-(MA ∩ coMA)`, `pr-MA_E`) | `PromiseMAInterCoMA`, `PromiseMAEWithOracle`, `MAEMachine`, `RobustMAEWithOracle` | `Defs` | Defined |
| Definition 13 (Oracle & halves) | `oracleHalf`, `combineOracleHalves` | `Defs` | Defined |
| Definition 14 (Multilinear extension oracle) | `FiniteFieldSpec`, `MleQuery`, `mleEval`, `mleOracle`, `multilinearExtension_unique` | `Defs`, `MultilinearSimulation` | Proved |
| Theorem 15 (Communication simulation of `Ã`) | `theorem15_det_simulation`, `theorem15_postBPP_simulation` | `MultilinearSimulation` | Proved |
| Definition 16 (PostBPP protocols) | `PostBPPProtocol`, `PostBPPProtocol.Solves`, `PostBPPProtocol.IsPseudodeterministic` | `Defs` | Defined |
| Claim 18 (Sorted occurrence bound) | `claim18_sorted_occurrence_bound`, `claim18_sorted_occurrence_bound_aux` | `RectangleBound` | Proved |
| Definition 19 (Approximate majority cover) | `LabeledRectangle`, `ApproxMajorityCover`, `ApproxMajorityCover.Solves` | `Defs` | Defined |
| Claim 20 (PostBPP to AMC) | `PostBPPProtocol.toApproxMajorityCover`, `claim20_postBPP_to_amc` | `PostBPPCommunication` | Proved |
| Claim 21 (Pseudodeterministic amplification) | `claim21_pseudodeterministic_amplification` | `PostBPPCommunication` | Proved |
| Corollary 22 (Pseudodeterministic PostBPP bound) | `corollary22_pseudodeterministic_lower_bound` | `PostBPPCommunication` | Proved |

## Formalization Notes

- **Canonical upstream reuse**: Boolean strings (`Cslib.BitString`), communication protocols and rectangle partitions (`Cslib.Communication.Protocol`, `Protocol.leafAlice`, `Protocol.leafBob`, `Protocol.runAll`, `Protocol.sum_eq_sum_leaves`), multilinear extensions (`Cslib.BitString.multilinearExtension`), De Morgan formulas and oracle circuits (`Cslib.Circuits.Circuit`, `Cslib.Circuits.Formula.exists_computes`, `Cslib.Circuits.Boolean.oracleSignature`, `oracleInterpretation`, `queryLayer`, `constLayer`), multi-tape probabilistic oracle Turing machines (`Turing.MultiTapePTM`), promise problems (`Cslib.Complexity.PromiseProblem`), and Hoeffding's inequality (`Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`, `PMF.pi_sum_ge_mean_add_card_mul`) are imported directly from `Cslib` and `CslibFrontier`.
- **Strengthened parameter domains**: In Lemma 17 (`lemma17_rectangle_bound`), Theorem 4 (`theorem4_postBPP_lower_bound`), Corollary 22 (`corollary22_pseudodeterministic_lower_bound`), and Lemma 8 (`lemma8_robust_fma_lower_bound`), the upper bound `m ^ 2 < 2 ^ n` is only needed for totality (`xorMissingString_total`) and is not used in the lower bound proofs; omitting it yields strictly more general statements while `witness_xorMissingString_params` verifies the joint totality regime `(n, m) = (18, 360)`.
- **Explicit quantitative forms of informal results**: Lemma 8 is proved with explicit bound `2 ^ (-m / (36 * C) + 3 * n + C + 5)`; Theorem 6 is formalized via gap induction with explicit complexity budget (`winwin_list_lower_bound` and `theorem6_winwin_bpp_lower_bound`); and Theorem 7 is formalized for every monotone super-linear function `h` satisfying `∀ c ≥ 1, ∀ K, ∀ᶠ n, 2 ^ (K * n) ≤ h (h n / c)` (`IsSuperHalfExponential`, witnessed by `h n = 2 ^ Nat.sqrt n`).
