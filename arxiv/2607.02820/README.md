# Git Hash Chain Malleability (`arXiv:2607.02820`)

Lean 4 (`v4.36.0`) formalization of Jacob Ginesin, *"Git Hash Chain Malleability"*
(`arXiv:2607.02820`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Git Hash Chain Malleability*
- **Author(s)**: Jacob Ginesin
- **Copyright**: Copyright © 2026 Jacob Ginesin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02820 (`arXiv:2607.02820`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Overview

The source note (`main.tex`, `arXiv:2607.02820`) has no formal
theorem environments; it presents cryptographic, data-format, and commit-DAG security claims in
prose together with Table 1, empirical observations of GitHub's live server-side verifier, and
Python/Nix proof-of-concept tooling. This formalization models and proves all mathematical,
cryptographic, wire-encoding, commit-DAG, security-impact, and mitigation claims on canonical
upstream `Mathlib` (`WeierstrassCurve`, `WeierstrassCurve.Affine.Point`, `ZMod`) and
`CslibFrontier` (`Cslib.Crypto.Byte`, `Cslib.Crypto.FixedBytes`, `Cslib.Crypto.SHA2.sha256`,
`Cslib.Crypto.Signature.Scheme`) carriers, while faithfully modeling GitHub's live server-side
verifier as a permissive verifier accepting non-canonical ECDSA scalars, OpenPGP unhashed
subpackets, and BER-encoded CMS envelopes (empirical measurements of third-party live services
and external Python scripts are outside formal proof scope).

### Module Map

| Module | Source sections (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2607_02820.Defs` | §1, §2, §4, §7 (`main.tex:89-136, 190, 318`) | `CommitPayload`, `GitCommit`, `serializeGitObject`, `commitHash`, `sha256CommitHash`, `serializeGitObject_injective_of_wellFormed`, `malleated_commit_hash_ne_or_collision`, `signedCommit_malleability`, `signedCommit_unbounded_family`, `malleatingForger`, `succProbability_sufCma_malleatingForger`, `sufCma_eq_eufCma_of_unique_canonical`, `IsRoundTripNonMalleable`, `parse_injective_of_isRoundTripNonMalleable` |
| `Papers.arxiv_2607_02820.ECDSA` | §3.1, §7 (`main.tex:143-148, 316`) | `shortWeierstrass`, `ECDSASignature`, `malleateECDSA`, `ecdsaVerifyPoint`, `ecdsaVerify`, `ecdsaVerifyPoint_malleate`, `ecdsaVerify_malleate`, `malleateECDSA_ne`, `ecdsaSign_verifies`, `encodeMPI`, `encodeMPI_injective`, `encodeECDSAMPISig_malleate_ne`, `nistOrders_odd`, `nistOrders_bitLengths`, `IsLowS`, `canonicalizeLowS`, `isLowS_xor_malleate`, `canonicalizeLowS_malleate`, `ecdsa_concrete_witness` |
| `Papers.arxiv_2607_02820.OpenPGP` | §3.2, §7 (`main.tex:149-155, 316`) | `OpenPGPSubpacket`, `privateExperimentalSubpacket`, `OpenPGPV4SigPacket`, `v4SignedInput`, `serializeV4Packet`, `parseV4Packet`, `parseV4Packet_serializeV4Packet`, `openPGPV4Verify`, `openPGPBytesVerify`, `appendUnhashedSubpacket`, `v4SignedInput_appendUnhashed`, `openPGPV4Verify_appendUnhashed`, `serializeV4Packet_appendUnhashed_ne`, `openPGP_structural_malleation_gitCommit`, `serializeV4Packet_appendUnhashed_inj_data`, `stripUnhashed`, `stripUnhashed_appendUnhashed`, `openPGPV4Verify_stripUnhashed`, `openPGP_concrete_witness` |
| `Papers.arxiv_2607_02820.SMIME` | §3.3, Table 1, §7 (`main.tex:156-163, 174, 316-318`) | `encodeDERLength`, `encodeBERLongLength`, `parseLength`, `der_vs_ber_length_32`, `ASN1Value`, `encodeDER`, `decodeDER`, `decodeBER`, `decodeDER_isRoundTripNonMalleable`, `decodeDER_injective`, `malleateCMSInterior`, `malleateCMSInterior_ber_accept`, `malleateCMSInterior_der_reject`, `smimeLocalVerify`, `smimeForgeVerify`, `smime_local_vs_forge_divergence`, `smime_concrete_witness` |
| `Papers.arxiv_2607_02820.HashChain` | Table 1, §4, §5, §6, §7 (`main.tex:164-325`) | `hexSha256`, `VerificationRecordStore`, `forge_record_duplication`, `refute_hash_uniqueness_invariant`, `table1_all_schemes_malleable`, `CommitDAG`, `dagCommit`, `dagHash`, `malleateDAGNode`, `malleateDAG_preserves_content`, `malleateDAG_nonDescendant_unchanged`, `malleateDAG_cascade`, `most_recent_signed_rewrite_valid`, `downstream_signed_invalidated`, `hash_blocklist_bypass`, `finite_hash_blocklist_bypass`, `full_sha_pin_integrity`, `content_hash_pin_integrity`, `release_immutability_bypass`, `canonicalPayloadHash`, `canonicalPayloadHash_withSig`, `witnessThreeCommitDAG_cascade` |
| `Papers.arxiv_2607_02820` | Umbrella re-export | Re-exports `Defs`, `ECDSA`, `OpenPGP`, `SMIME`, and `HashChain` |

## Modeling Scope and Concrete Witnesses

- **Wire-format capacity bounds**: In RFC 4880 §5.2.3 version-4 OpenPGP packets, the unhashed
  subpacket area uses a 2-octet length prefix (`< 65536` bytes), and in X.690 §8.1.3.5 definite
  long-form ASN.1 lengths, the length-of-length octet excludes `0xFF` (`1 ≤ k ≤ 126` length
  octets). The theorems in `OpenPGP.lean` and `SMIME.lean` enforce these exact RFC 4880 / X.690
  wire bounds explicitly, while `Defs.lean` (`signedCommit_unbounded_family`) and `HashChain.lean`
  (`finite_hash_blocklist_bypass`, `release_immutability_bypass`) also formalize the abstract
  unbounded-family consequences (`main.tex:190`).
- **Concrete non-degenerate witnesses**: Every technique and the commit-DAG cascade are paired
  with concrete kernel-verified witnesses: ECDSA on the prime-order-$19$ elliptic curve
  $y^2 = x^3 + 2x + 2$ over $\mathbb{F}_{17}$ (`ecdsa_concrete_witness`), OpenPGP v4 RSA and
  EdDSA packets (`openPGP_concrete_witness`), the paper's exact `0x20` vs. `0x81 0x20` length-32
  S/MIME CMS envelope (`der_vs_ber_length_32`, `smime_concrete_witness`), Table 1's four-row
  verdict matrix (`table1_all_schemes_malleable`), and a 3-commit DAG cascade
  (`witnessThreeCommitDAG_cascade`).
