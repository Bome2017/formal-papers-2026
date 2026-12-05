# Composable Attestation (`arXiv:2603.02451`)

Lean 4 formalization of the mathematical foundations, cryptographic constructions (Algorithms 1–4),
property and security analyses (Section IV), and algebraic composition / runtime incremental update
laws (Section V, Figures 1 and 3) from *Composable Attestation: A Generalized Framework for
Continuous and Incremental Trust in AI-Driven Distributed Systems* by Sheng Sun and Sarah Evans
(`arXiv:2603.02451v1`).

All definitions, theorems, counterexamples, and non-vacuity witnesses are formalized in
`Papers.arxiv_2603_02451` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`, building directly on upstream cryptographic primitives in `CslibFrontier`
(`MerkleTree.Binding`, `GUOAccumulator.Security`, `Pairing`, `Pairing.BLS`, `Pairing.BLSSecurity`)
and `Mathlib`.

## Source & Attribution

- **Title**: *Composable Attestation: A Generalized Framework for Continuous and Incremental Trust in AI-Driven Distributed Systems*
- **Author(s)**: Sheng Sun, Sarah Evans
- **Copyright**: Copyright © 2026 Sheng Sun, Sarah Evans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.02451 (`arXiv:2603.02451v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Correspondence with `main.tex`

All public declarations reside in `namespace Papers.arxiv_2603_02451` under
`Papers/arxiv_2603_02451/*.lean`.

| Source item (`main.tex`) | Module (`Papers/arxiv_2603_02451/`) | Lean declarations |
| :--- | :--- | :--- |
| §II.A Eqs. (1)–(2) (`L49-L62`) | `Foundations.lean` | `AttestationScheme`, `SetAttestationScheme`, `SetAttestationScheme.toListScheme` |
| §II.B Eqs. (3)–(7) (`L64-L98`) | `Foundations.lean` | `IsComposable`, `IsDisjointlyComposable`, `IsOrderIndependent`, `isOrderIndependent_iff_equivPerm`, `IsTransitive`, `isTransitive_of_isComplete`, `IsDeterministic`, `HasInclusion`, `HasFreshInclusion`, `HasIncrementalUpdate` |
| §II.B Eq. (3) algebraic structure (`L67-L71`) | `Foundations.lean` | `composable_op_idempotent`, `composable_op_comm`, `composable_op_assoc`, `not_isComposable_of_non_idempotent`, `isDisjointlyComposable_of_hasFreshInclusion` |
| §V.A LLM composition (`L336`) & §V.B Fig. 3 (`L340-L391`) | `Foundations.lean` | `llm_attestation_compose`, `fig3_incremental_step`, `incremental_update_foldl`, `incremental_attestation_foldl`, `incremental_attestation_valid`, `foundations_nonvacuity` |
| §III.A Algorithm 1 (Merkle Tree Proof Generation, `L167-L201`) | `MerkleAttestation.lean` | `merkleAlgStep`, `merkleAlgReduce`, `merkleAlgRoot`, `sortedMerkleAlgRoot`, `merkleAlgScheme`, `sortedMerkleAlgScheme`, `sortedMerkleAlgScheme_isOrderIndependent`, `merkleAlgRoot_append_pow_two`, `merkleAlgRoot_comm_two` |
| §III.A / §IV Merkle analysis (`L201, L291-L297`) | `MerkleAttestation.lean` | `merkleAlgRoot_eq_cslib_merkleRoot_of_pow_two`, `cslibSortedMerkleRoot`, `cslibSortedMerkleScheme_isOrderIndependent`, `cslibSortedMerkle_path_length`, `cslibSortedMerkle_inclusion_verify`, `cslibMerkle_collision_of_double_opening`, `cslibMerkle_positionBinding_of_collisionResistant`, `cslibMerkle_positionBinding_of_hashFamily`, `merkle_nonvacuity` |
| §III.B Algorithm 2 (Accumulator-Based Attestation) & §IV (`L204-L232, L291-L297`) | `AccumulatorAttestation.lean` | `accInit`, `accAdd`, `accAttestList`, `accAttest`, `accGenerateWitness`, `accVerifyInclusion`, `accAttestList_eq_guoCommit`, `accListScheme_isOrderIndependent`, `accSetScheme_hasIncrementalUpdate`, `acc_incremental_updates`, `acc_disjoint_batch_compose`, `acc_verifyInclusion_correct`, `acc_witness_update_valid`, `acc_subset_transitivity`, `acc_witness_aggregation`, `acc_proof_lt_modulus`, `acc_witness_lt_modulus`, `acc_secure_under_strongRSA`, `acc_nonvacuity` |
| §III.C Algorithm 3 (Multi-Signature Based Attestation) & §IV (`L234-L260, L291-L297`) | `MultiSigAttestation.lean` | `blsSignComponent`, `blsVerifyKey`, `blsAggSigList`, `blsAttestList`, `blsAttest`, `blsVerifyAgg`, `blsVerifyAgg_eq_true_iff`, `blsSetScheme_isComplete`, `blsVerifyAgg_masterKey_iff`, `blsSetScheme_isDisjointlyComposable`, `blsListScheme_isOrderIndependent`, `blsSetScheme_hasFreshInclusion`, `bls_incremental_updates`, `bls_llm_compose`, `bls_eufCma_of_coCDH`, `bls_sufCma_of_coCDH`, `zmod7PairingGroupFamily`, `bls_nonvacuity` |
| §III.D Algorithm 4 (Integrated Merkle-Accumulator-Signature Attestation), Fig. 1 & §IV (`L103-L162, L261-L298`) | `IntegratedAttestation.lean` | `IntegratedProof`, `integratedAttest`, `integratedBatchAttest`, `verifyIntegratedRootInBatch`, `verifyIntegratedSystem`, `verifyIntegratedComponent`, `integratedScheme_isComplete`, `integratedScheme_isOrderIndependent`, `integrated_selective_disclosure_verify`, `integratedBatch_verifySystem`, `integratedBatch_incremental_add_subsystem`, `integrated_merkle_binding`, `integrated_accumulator_strongRSA`, `integrated_bls_coCDH`, `integrated_nonvacuity` |

## Upstream Cryptographic Carriers Reused

- **Merkle Trees**: `Cslib.Crypto.merkleRoot`, `merklePath`, `merkleVerify`,
  `merkleVerify_merklePath`, `length_merklePath`, `isCollision_of_merkleVerify_merklePath`,
  `CollisionResistantOn.merklePositionBinding`, `merklePositionBinding_of_hashFamily`
  (`CslibFrontier.Crypto.Computational.MerkleTree.Binding`).
- **Cryptographic Accumulators**: `Cslib.Crypto.guoCommit`, `guoExponent`, `guoSubsetWitness`,
  `guoVerifySubset`, `guoVerifyNonMem`, `guoCommit_insert`, `guoVerifySubset_singleton`,
  `guoVerifySubset_split`, `guoVerifySubset_commonRoot`, `guoVerifyNonMem_guoCommit`,
  `StrongRSA.negligible_guoAccumulatorGame`
  (`CslibFrontier.Crypto.Computational.GUOAccumulator.Security`).
- **Bilinear Pairings & BLS Signatures**: `Cslib.Crypto.PrimeOrderGroupFamily`,
  `Cslib.Crypto.PairingGroupFamily`, `Cslib.Crypto.PairingGroupFamily.ofSmulGenerator`,
  `Cslib.Crypto.PairingGroupFamily.pair_right_generator_injective`,
  `Cslib.Crypto.DecodablePairingGroupFamily`, `blsNativeROMScheme`,
  `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`,
  `PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme`
  (`CslibFrontier.Crypto.Computational.Pairing.BLSSecurity`).

## Formalization Notes

The following mathematical clarifications and statement discrepancies relative to the compiled
preprint `arXiv:2603.02451v1` (`main.tex`) are accompanied by compiling standard-Lean-axioms
witnesses and sharp positive theorems:

1. **Overlapping vs. disjoint composability (`main.tex:67-71`, eq. (3))**:
   Equation (3) writes $A(S_1 \cup S_2) = A(S_1) \oplus A(S_2)$ for arbitrary subsets $S_1, S_2$
   without a disjointness precondition. Any set-level scheme satisfying eq. (3) on overlapping sets
   forces $\oplus$ to be idempotent, commutative, and associative on $\mathrm{range}(A)$
   (`composable_op_idempotent`, `composable_op_comm`, `composable_op_assoc`). For non-idempotent
   group aggregations such as BLS multi-signatures, literal eq. (3) fails on $S_1 = S_2 = \{c\}$
   whenever $\sigma(c) \ne 0$ (`blsSetScheme_not_overlapping_composable`). The sharp property
   satisfied by BLS multi-signatures is disjoint composability
   (`blsSetScheme_isDisjointlyComposable`) and fresh inclusion (`blsSetScheme_hasFreshInclusion`).

2. **Commutative hash functions do not guarantee Merkle order independence for $n \ge 3$
   (`main.tex:201`)**:
   Section III.A suggests commutative hashing $H(a \| b) = H(b \| a)$ as an alternative to sorted
   Merkle trees for achieving order independence. While commutativity guarantees order independence
   for $n = 2$ (`merkleAlgRoot_comm_two`), it does not guarantee order independence for $n = 3$ or
   even balanced power-of-two $n = 4$ (where no odd-node duplication occurs):
   `merkleAlgRoot_comm_not_orderIndependent_three` and
   `merkleAlgRoot_comm_not_orderIndependent_four` construct an explicit commutative binary function
   for which permuting components changes the Algorithm 1 Merkle root. Lexicographically sorting
   leaves before tree construction does guarantee order independence for all $n$ and all hash
   functions (`sortedMerkleAlgScheme_isOrderIndependent`,
   `cslibSortedMerkleScheme_isOrderIndependent`).

3. **Algorithm 1 odd-node duplication, empty-input indexing, and sorted root merging
   (`main.tex:167-199, 291`)**:
   - Lines 184–187 of Algorithm 1 use 1-based loop bounds while line 196 returns `N[0]` (leaving
     $S = \emptyset$ undefined); the formalization uses 0-based list indexing and returns `Option D`
     (`none` on `[]`).
   - Duplicating the trailing node on odd-length levels (`main.tex:186-190`) causes `[c₁, c₂, c₃]`
     and `[c₁, c₂, c₃, c₃]` to yield identical roots for every hash function
     (`merkleAlgRoot_odd_dup_collision`).
   - Direct root merging `hPair root₁ root₂` satisfies subtree composability for unsorted trees of
     equal power-of-two size (`merkleAlgRoot_append_pow_two`), but fails for sorted Merkle trees
     (`sortedMerkleAlgRoot_not_directMerge_composable`).

4. **Freshness precondition and action structure for accumulators
   (`main.tex:69, 93, 207-231, 291`)**:
   In the GUO/RSA accumulator, `AccAdd(acc, c) = acc ^ H(c) mod N` updates an accumulator using the
   fresh component $c \notin S$ (or a disjoint batch's exponent `guoExponent H S₂`), rather than
   combining two opaque accumulator values without knowing their exponents
   (`accSetScheme_hasIncrementalUpdate`, `acc_disjoint_batch_compose`). Adding an already-present
   component $c \in S$ alters the commitment (`acc_duplicate_add_ne`). Membership witnesses support
   $O(1)$ dynamic updates (`acc_witness_update_valid`), subset splitting
   (`acc_subset_transitivity`), and aggregation via Shamir's trick (`acc_witness_aggregation`).

5. **Scope of Section V prose applications (`main.tex:299-394`)**:
   Qualitative systems commentary in Section V (TPM/TEE workflow Figure 2, federated learning
   privacy overview, and Section VI future work) contains no formal mathematical theorems. The
   formal algebraic equations in Section V (LLM four-subsystem composition at `main.tex:336` and
   Figure 3 runtime incremental update $\pi' = \pi_0 \oplus \pi_4$ at `main.tex:340-391`) are
   formalized in `Foundations.lean`, `AccumulatorAttestation.lean`, and `MultiSigAttestation.lean`.
