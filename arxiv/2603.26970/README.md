# HFIPay: Privacy-Preserving, Cross-Chain Cryptocurrency Payments to Human-Friendly Identifiers

Lean 4 (`v4.36.0`) formalization of Jian Sheng Wang, *HFIPay: Privacy-Preserving, Cross-Chain
Cryptocurrency Payments to Human-Friendly Identifiers* (`arXiv:2603.26970`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `Cslib`, and
`CslibFrontier`.

## Source & Attribution

- **Title**: *HFIPay: Privacy-Preserving, Cross-Chain Cryptocurrency Payments to Human-Friendly Identifiers*
- **Author(s)**: Jian Sheng Wang
- **Copyright**: Copyright © 2026 Jian Sheng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26970 (`arXiv:2603.26970`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, algorithms, protocol relations, lifecycle
invariants, cross-chain n-VM settlement properties, and privacy/security claims in
`main.tex` (`arXiv:2603.26970`):

- **Canonical encodings & chain address derivations (`Defs.lean`)**: injective byte-stuffed field
  serialization matching Table 1 (`main.tex:289-305`), pairwise-distinct `hfipay:*` domain tags,
  EIP-1014 EVM `CREATE2` address derivation built on `Cslib.Crypto.Keccak.byteSponge`, Solana PDA
  search and n-VM address derivations (Eqs. 1–4) built on `Cslib.Crypto.SHA2.sha256Bytes`, all five
  system roles, $\Phi_{\mathsf{quote}}$ and $\Phi_{\mathsf{claim}}$, and observer views.
- **Protocol execution, Lemma 3.1, n-VM cross-chain flow, and end-to-end witness (`Protocol.lean`)**:
  executable state machines for Algorithms 1–3 and post-expiry refunds with exact-amount release,
  surplus preservation, single-use terminal lifecycle invariants, front-running destination binding,
  exact symbolic and game-based `Cslib.Crypto.CollisionResistantForOn` reductions for Lemma 3.1
  (`lem:quote-claim`), cross-chain wrap/claim supply conservation plus replay separation, and the
  unconditional intended-domain witness `hfipay_end_to_end_witness`.
- **Enumeration resistance G1 (`PrivacyG1.lean`)**: exact G1 metadata-conditioned bit-guessing
  challenge via `Cslib.Crypto.Game.guessingAdvantage`, Proposition 5.1 (`prop:enum`) in
  unconditional, finite-PRF (`Cslib.Crypto.PRF.Finite`), and adaptive Random Oracle
  (`Cslib.RandomOracle`) models with explicit `q / (2 * 2^κ)` bounds, plus the naive direct-mapping
  attack (`main.tex:755`).
- **Pre-claim unlinkability G2 (`PrivacyG2.lean`, `PrivacyG2Rom.lean`)**: exact G2
  metadata-conditioned challenge, a formal separation counterexample (`bitLeakBind`), and sharpened
  Proposition 5.2 (`prop:unlink`) proofs in both the finite-PRF (`Cslib.Crypto.PRF.Finite` +
  `Cslib.Crypto.PRF.MultiKey`) and adaptive Random Oracle (`Cslib.RandomOracle`) models with
  explicit bounds negligible in $\min(\lambda, \kappa)$.
- **Post-claim leakage, verified-quote cross-sender linkability, relay compromise, and privacy
  witness (`Linkability.lean`)**: exact quantitative formalizations of Propositions 5.3 and 5.4
  (stated in prose in `main.tex:794-805`), retrospective relay-compromise deanonymization and
  non-custodial root-preimage requirements (§5.4), and `g1_g2_nondegenerate_witness`.

Following the preprint's explicit interface boundary (`main.tex:266, 467-471`), claim authorization
is parameterized by the `zkAceAuth` predicate (and extraction soundness error in the computational
form of Lemma 3.1) rather than re-formalizing the separate companion preprints ZK-ACE and VA-DAR.
Section 6 contains qualitative EVM/Solana compatibility sketches with no quantitative benchmark
claims (`main.tex:908-909`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_26970.lean` | Public umbrella re-exporting all six submodules |
| `Papers/arxiv_2603_26970/Defs.lean` | Encodings, roles, address derivations, relations, and views |
| `Papers/arxiv_2603_26970/Protocol.lean` | Algorithms 1–3, lifecycle safety, Lemma 3.1, n-VM cross-chain, witness |
| `Papers/arxiv_2603_26970/PrivacyG1.lean` | G1 challenge, Proposition 5.1 (symmetry, PRF, ROM), naive attack |
| `Papers/arxiv_2603_26970/PrivacyG2.lean` | G2 challenge, separation counterexample, Proposition 5.2 (PRF) |
| `Papers/arxiv_2603_26970/PrivacyG2Rom.lean` | Proposition 5.2 (Random Oracle Model, `min(λ, κ)` bound) |
| `Papers/arxiv_2603_26970/Linkability.lean` | Propositions 5.3–5.4, relay compromise, privacy witness |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2603_26970` |
| :--- | :--- |
| Def. (Sender, L141–145) | `PaymentRequest` |
| Def. (Recipient, L147–159, L193) | `RecipientIdentity`, `identityCommitment`, `epochBindingHandle`, `bindingKeyCommitment`, `blindedBinding` |
| Def. (Relay Service, L161–168) | `DirectoryEntry`, `RelayDirectory` |
| Def. (Binding Layer, L170–179) | `BindingAttestation`, `BindingLayer`, `BindingLayer.isValidAttestation` |
| Def. (Observer, L181–184) & Def. (Observer View, L706–713) | `OnChainIntentView`, `ObserverView` |
| Table 1 (L289–305), $\Phi_{\mathsf{quote}}$ (L374–380), $\Phi_{\mathsf{claim}}$ (L481–487) | `encodeFields`, `encodeFields_injective`, `authorization_messages_domain_separated`, `QuoteRelation`, `ClaimRelation`, `CrossClaimRelation` |
| Def. (EVM Address Derivation, L414–421) | `keccak256Bytes`, `evmCreate2Address`, `length_evmCreate2Address` |
| Def. (Solana Address Derivation, L423–430) | `solanaPdaCandidate`, `solanaFindPDA`, `solanaFindPDA_spec` |
| Alg. 1 (Funding Phase, L444–460) | `ChainKind`, `fundIntent`, `fundIntent_sets_funded_and_tuple` |
| Lemma 3.1 (`lem:quote-claim`, L505–528) | `quote_to_claim_eq_or_collision`, `quote_to_claim_of_hash_inj_on_bind`, `quote_to_claim_mismatch_prob_le`, `quote_to_claim_mismatch_negligible` |
| Algs. 2–3 (Claim EVM/Solana, L530–554) & Lifecycle (L557–569) | `claimIntent`, `expireIntent`, `refundIntent`, `claimIntent_exact_release_and_surplus`, `refundIntent_exact_release_and_surplus`, `no_double_claim`, `no_refund_after_claim`, `no_claim_after_refund`, `claimMessageInput_binds_destination` |
| Sec. 4 (n-VM Eqs. 1–4 & Cross-Chain Flow, L572–652) | `nvmEvmAddress`, `nvmSvmAddress`, `nvmBvmAddress`, `nvmNativeAddress`, `crossChainDepositWrap`, `crossChainClaimUnwrap`, `crossChain_wrap_claim_conserves_supply`, `crossChain_quote_to_claim_eq_or_collision`, `crossChain_replay_domain_separation` |
| Def. (G1 Challenge, L715–737) & Prop. 5.1 (`prop:enum`, L739–755) | `g1ChallengeGame`, `g1Advantage`, `g1Advantage_eq_zero_of_same_handleDist`, `g1RealVsRandomAdvantage_eq_half_prf`, `g1RomAdvantage_le`, `g1RomAdvantage_negligible`, `naive_scheme_enumeration_advantage_eq_half` |
| Def. (Pre-Claim View, L760–763) & Def. (G2 Challenge, L765–777) | `PreClaimIntentView`, `preClaimView`, `g2ChallengeGame`, `g2Advantage` |
| Prop. 5.2 (`prop:unlink`, L779–792) | `g2Advantage_eq_zero_of_indep_epochs`, `g2Advantage_le_prf`, `g2Advantage_negligible_of_prf`, `g2RomAdvantage_le`, `g2RomAdvantage_negligible` (and separation `bitLeakBind_g2Advantage_eq_quarter`) |
| Prop. 5.3 (Post-Claim Leakage Bound, L794–798) | `post_claim_exposed_idcom_advantage`, `post_claim_exposed_idcom_not_negligible`, `post_claim_reused_dest_advantage`, `post_claim_hidden_idcom_fresh_dest_reduces_to_g2` |
| Prop. 5.4 (Cross-Sender Linkability, L800–805) | `verified_quote_same_epoch_key_eq`, `colluding_senders_same_epoch_advantage`, `verified_quote_onchain_view_invariant`, `different_epoch_quote_unlinkable` |
| Sec. 5.4 (Relay Compromise, L808–838) | `relay_compromise_epoch_deanonymization`, `relay_compromise_purged_epoch_preserved`, `relay_compromise_requires_root_preimage` |

## Upstream Cryptographic Carriers Reused

- `Cslib.Crypto.Negligible` (`Cslib.Crypto.Negligible`, `negligible_zero`, `negligible_of_le`,
  `negligible_const_div_two_pow`, `negligible_inv_two_pow_of_le`, `not_negligible_const`,
  `PolynomiallyBounded.negligible_div_two_pow`)
- `Cslib.Crypto.Game` & `Cslib.Crypto.Game.HiddenBit` (`Game`, `Game.succProbability`,
  `Game.advantage`, `Game.guessingAdvantage`,
  `Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq`, `Game.advantage_triangle`)
- `Cslib.Crypto.CollisionResistant` (`CollisionFinderFor`, `isCollisionFor`, `collisionGameFor`,
  `CollisionResistantForOn`)
- `Cslib.Crypto.PRF` (`PRF.Adversary`, `PRF.realExperiment`, `PRF.idealExperiment`,
  `PRF.advantage`, `PRF.multiKeyRealExperiment`, `PRF.multiKeyIdealExperiment`,
  `PRF.multiKeyReduction`, `PRF.multiKeyAdvantage_le_sum`)
- `Cslib.RandomOracle` & `Cslib.Probability.CloseTo` (`RandomOracle.Cache`, `RandomOracle.answer`,
  `RandomOracle.ofList`, `memoize`, `OracleComp.IdenticalUntilBad`,
  `RandomOracle.closeTo_run_interpret_memoize_cons`, `CloseTo.bind_right`, `CloseTo.bind_right_tsum`)
- `Cslib.Crypto.Keccak` & `Cslib.Crypto.SHA2` (`Keccak.byteSponge`, `Keccak.shake256Layout`,
  `SHA2.sha256Bytes`, `Byte`, `FixedBytes`, `bytesToBitsBE`, `natToFixedBytesBE`)

## Formalization Notes

1. **Hash pseudorandomness required for same-epoch G2 unlinkability (Proposition 5.2,
   `prop:unlink`, `main.tex:779-792`, `arXiv:2603.26970`)**:
   In Section 2.4 (`main.tex:267-270`), the preprint notes that its privacy propositions are
   presented as observer-model proof sketches appealing to collision resistance and preimage
   resistance of an abstract domain-separated hash $H$. In the same-epoch G2 challenge
   ($e_1 = e_2$), however, collision resistance and handle non-recoverability alone do not imply
   negligible unlinkability advantage: any domain-separated hash that preserves both collision
   resistance and preimage resistance while leaking even a single bit of the hidden handle $u$
   into its output allows an $O(1)$ observer to distinguish same-recipient pairs from
   independent-recipient pairs with constant advantage $1/4$. We prove this separation formally in
   `PrivacyG2.lean` via `bitLeakBind` (`bitLeakBind_collision_implies_base_collision`,
   `bitLeakBind_zero_tail_recovery_le`, `bitLeakBind_g2Advantage_eq_quarter`, and
   `bitLeakBind_g2Advantage_not_negligible`). To establish Proposition 5.2 rigorously with bounds
   negligible in $\min(\lambda, \kappa)$, we formalize two standard sharpened models:
   - **Standard-model PRF security (`PrivacyG2.lean`)**: modeling $u \mapsto (\texttt{intentId}
     \mapsto H(\texttt{"hfipay:bind"} \| u \| \texttt{intentId}))$ as a pseudorandom function yields
     `g2Advantage_le_prf` and `g2Advantage_negligible_of_prf` (with the `1 / 2^λ` `intentId`
     collision term explicit).
   - **Random Oracle Model (`PrivacyG2Rom.lean`)**: modeling $H$ as a lazy random oracle yields the
     concrete query-bounded estimate `2 * g2RomAdvantage ≤ 3 * q / 2^κ + 2 / 2^λ`
     (`g2RomAdvantage_le`) and asymptotic negligibility in $\min(\lambda, \kappa)$
     (`g2RomAdvantage_negligible`).
