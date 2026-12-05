# Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions (`arXiv:2605.21349`)

Lean 4 (`v4.36.0`) formalization of Tushin Mallick, Ashish Kundu, and Ramana Kompella, *Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions* (`arXiv:2605.21349v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions*
- **Author(s)**: Tushin Mallick, Ashish Kundu, Ramana Kompella
- **Copyright**: Copyright © 2026 Tushin Mallick, Ashish Kundu, Ramana Kompella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21349v1 (`arXiv:2605.21349v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, equations, propositions, protocol-correctness claims, and analytical caveats in `arXiv:2605.21349v1` under standard Lean axioms:

- **Tor onion-service model & Definition 1**: 3-hop halves, 6-hop onion-service rendezvous circuits, fixed relay surveillance set `S ⊆ R` with fraction `f = |S| / |R|`, and `AnonymityPreservingReconstruction` defined via `Cslib.Crypto.Negligible` over uniform endpoint-pair guessing.
- **Per-circuit and multi-circuit correlation bounds (Equations (1)–(2) & Proposition 1)**: exact equalities `Pr[corr₁] = f²` and `Pr[corr₁..ₙ] = f^(2n)` under independent uniform relay sampling (`Cslib.Probability.PMF.iid`), conservative upper bounds for simultaneous two-half correlation (`f⁴ ≤ f²`) and without-replacement distinct-guard sampling (`a(a - 1) / (P(P - 1)) ≤ f²`), heterogeneous independent circuits (`Cslib.Probability.PMF.piFin`), abstract probability spaces (`ProbabilityTheory.iIndepSet`), sequential conditional bounds (capturing approximate independence without full independence), geometric decay and negligibility in `n` when `f < 1`, and the `f = 0.05, n = 10` numerical benchmark (`0.05^20 < 10⁻²⁶`).
- **Linkability security & Section 8 operational caveats**: proof that Proposition 1 implies Definition 1 (`AnonymityPreservingReconstruction`) against all randomized adversaries whenever uncorrelated traffic hides endpoint identity and `|S| < |R|`, exact tightness (`1/|E| + (1 - 1/|E|) f^(2n)`) and converse failure at `f = 1`, single-side and two-side pinned guard reuse (`f^(n+1) > f^(2n)` for `n ≥ 2`; constant `f²` breaking negligibility under two-side pinning), and bandwidth-weighted relay selection (`f_w^(2n) > f^(2n)` whenever surveilled relays carry above-average bandwidth).
- **Multi-fragment key establishment protocol (§2.3, §5)**: arbitrary-partition `(n, n)` key fragmentation, permutation shuffling, per-fragment `Cslib.Crypto.PKE` encryption/decryption, client reassembly, two-party `tagname`-matched session agreement, and all-or-nothing uniform key secrecy (`≤ 2^(-∑_{j ∉ I} lens j)` against any unbounded adversary holding decrypted fragments on `I ⊆ Fin n`).
- **Non-vacuity witnesses**: unconditional joint-hypothesis witnesses on the paper's concrete parameters (`P = 20`, `f = 0.05`, `n = 10`, `M = 100`, `768`-bit key split into `10` fragments).

Empirical AWS EC2 prototype latency measurements in Section 7 (13–20 s average, ~88% Tor delay) are experimental systems measurements rather than mathematical theorems and are outside formal proof scope.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_21349.lean` | Public umbrella re-exporting all submodules under `namespace Papers.arxiv_2605_21349`. |
| `Papers/arxiv_2605_21349/Defs.lean` | `ThreeHopHalf`, `OnionCircuit`, `surveillanceFraction`, correlation events, `uniformCircuitPMF`, `multiCircuitPMF`, and Definition 1 (`AnonymityPreservingReconstruction`). |
| `Papers/arxiv_2605_21349/Correlation.lean` | Equation (1), Equation (2), Proposition 1, without-replacement bounds, measure-theoretic & conditional bounds, geometric decay/negligibility, and `f = 0.05, n = 10` benchmark. |
| `Papers/arxiv_2605_21349/Security.lean` | Linking-game upper bound (`Proposition 1 → Definition 1`), exact tightness, `f = 1` sharpness converse, guard-reuse analysis (`§8`), and bandwidth-weighted sampling bias (`§8`). |
| `Papers/arxiv_2605_21349/Protocol.lean` | `(n, n)` fragmentation, shuffling, `Cslib.Crypto.PKE` encrypted reconstruction, two-party tagname agreement, and all-or-nothing uniform key secrecy (`Cslib.BitString.uniformList`). |
| `Papers/arxiv_2605_21349/Witnesses.lean` | Unconditional non-degenerate intended-domain joint-hypothesis witnesses for all headline theorems. |

## Source-to-Lean Correspondence

| Source item (`arXiv:2605.21349v1`) | Lean declaration(s) (`Papers.arxiv_2605_21349.*`) |
| :--- | :--- |
| Definition 1 (Section 6.1): Anonymity-Preserving Reconstruction | `linkJointDist`, `linkSuccessProb`, `linkAdvantage`, `AnonymityPreservingReconstruction` |
| Equation (1) (Section 6.2): Single-circuit correlation bound `f²` | `singleCircuit_correlation_prob_ennreal`, `singleCircuit_correlation_prob`, `singleHalf_correlation_prob`, `bothHalves_correlation_prob_le`, `distinctGuards_correlation_prob_le` |
| Equation (2) (Section 6.3): Multi-circuit multiplicative composition `Pr[corr₁..ₙ] = (Pr[corr₁])ⁿ = f^(2n)` | `multiCircuit_correlation_prob_ennreal`, `multiCircuit_correlation_prob`, `multiCircuit_correlation_prob_eq_pow_single` |
| Proposition 1 (Section 6.3): Linkability decays geometrically in `n` (bounded by `f^(2n)`, negligible when `f < 1`) | `multiCircuit_correlation_prob_le_of_piFin`, `measure_iInter_correlation_le`, `measure_iInter_le_pow_of_cond_le`, `measure_iInter_correlation_le_of_cond`, `multiCircuit_bound_strictAnti`, `tendsto_multiCircuit_bound_zero`, `negligible_multiCircuit_bound`, `negligible_multiCircuit_correlation` |
| Section 6.3 Interpretation: `f = 0.05, n = 10 ⟹ f^(2n) < 10⁻²⁶` | `numerical_example_five_percent_ten_circuits` |
| Sections 6.1 & 6.3: Multi-circuit protocol satisfies Definition 1 when `f < 1` (plus sharpness at `f = 1`) | `linkSuccessProb_le_of_blind_outside_event`, `onionProtocol_linkSuccessProb_le`, `onionProtocol_anonymityPreservingReconstruction`, `onionSessionTraffic_optimal_linkSuccessProb`, `not_anonymityPreservingReconstruction_of_full_surveillance` |
| Section 5 & Section 2.3: `(n, n)` fragmentation, shuffling, PKE encryption/decryption, two-party agreement, and uniform key secrecy | `splitKey`, `shuffleFragments`, `reconstructKey`, `reconstructKey_of_perm`, `clientReceiveAndReconstruct_correct`, `twoParty_session_key_agreement`, `uniformList_map_splitPayloads`, `uniformList_splitPayloads_indep`, `partialFragments_keyGuess_prob_le`, `missingSingleFragment_keyGuess_prob_le` |
| Section 8: Guard reuse caveat | `pinnedGuard_correlation_prob`, `pinnedGuard_gt_independent`, `pinnedGuard_given_surveilled_prob`, `pinnedGuard_still_negligible`, `doublyPinned_correlation_prob_ennreal`, `doublyPinned_not_negligible` |
| Section 8: Bandwidth-weighted relay selection caveat | `weightedSurveillanceFraction`, `bandwidthSingleCircuit_correlation_prob`, `bandwidthMultiCircuit_correlation_prob`, `bandwidthBias_increases_correlation` |

## Formalization Notes

- In Sections 6.2–6.3, Equations (1)–(2) write `Pr[corr₁] ≈ f²` and `Pr[corr₁..ₙ] ≈ f^(2n)` to encompass both idealized independent uniform relay draws and operational Tor caveats (distinct-relay sampling, guard pinning, and bandwidth weighting). In the formalization, independent uniform sampling yields exact equalities (`= f²` and `= f^(2n)`), without-replacement distinct-guard sampling and simultaneous two-half correlation satisfy conservative upper bounds (`≤ f²`), approximate independence is captured by a sequential conditional bound (`measure_iInter_le_pow_of_cond_le`), and the operational departures discussed in Section 8 are proved separately as exact comparisons (`pinnedGuard_gt_independent`, `doublyPinned_not_negligible`, and `bandwidthBias_increases_correlation`).
- In Section 5.1 (Listing 2), the concrete request payload sets `key_type = 768` and `num_of_splits = 10` (`768` is not divisible by `10`). `splitKey` therefore accepts an arbitrary length partition `lens : Fin n → ℕ` summing to `key.length` (e.g., `lens768` with eight 77-bit fragments and two 76-bit fragments).
