# Pseudo-Formalization for Automatic Proof Verification (`arXiv:2605.20531`)

## Source & Attribution

- **Title**: *Pseudo-Formalization for Automatic Proof Verification*
- **Author(s)**: Slim Barkallah, Luke Bailey, Kaiyue Wen, Mohammed Abouzaid, Tengyu Ma
- **Copyright**: Copyright © 2026 Slim Barkallah, Luke Bailey, Kaiyue Wen, Mohammed Abouzaid, Tengyu Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20531 (`arXiv:2605.20531`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This Lean 4 (`v4.36.0`) package formalizes the complete theoretical framework and results of Barkallah, Bailey, Wen, Abouzaid, and Ma (`arXiv:2605.20531`), proving **Definitions 1–3**, **Theorem 1** (`thm:context-informal`), and **Theorem 2** (`thm:context-formal`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

In particular, rather than axiomatizing the cited external result of Merrill & Sabharwal (2023) Theorem 2 (simulating a deterministic single-tape Turing machine with a fixed-size decoder-only projected pre-norm Transformer with strict causal saturated attention), this package includes a complete, unconditional Lean 4 construction and proof (`tmSimulator` and `merrill_sabharwal_tm_simulation`) over `Cslib.Turing.SingleTapeTM`.

## Module Structure

- `Papers/arxiv_2605_20531.lean` — Top-level package re-exporting all submodules.
- `Papers/arxiv_2605_20531/Transformer.lean` — Fixed-size decoder-only projected pre-norm Transformers with strict causal saturated attention (`ProjectedPreNormTransformer`, `AttentionHead`, `FeedForwardBlock`, `TransformerLayer`, `layerNorm`, `phiVec`, `PredictsNext`, `Generates`).
- `Papers/arxiv_2605_20531/TuringTrace.lean` — Integer-indexed tape semantics for `Cslib.Turing.SingleTapeTM`, finite simulator vocabulary `SimVocab`, full execution trace `fullTrace`, telescoping tape-sum invariant (`ValidTrace.telescoping_tape_sum`), and next-token exactness (`ValidTrace.trace_next_token_spec`).
- `Papers/arxiv_2605_20531/TuringWeights.lean` — Write-once residual stream layout `SimSlot`, token embedding `simEmbed`, and Layers 1–5 (uniform causal averaging, spherical coordinate projection `phiSame`/`phiLeft`/`phiRight`/`phiIn`, and position-1 indicator `isPosOne`).
- `Papers/arxiv_2605_20531/TuringLayer6.lean` — Layer 6 (`tmLayer6`): exact constant-variance ReLU gating selecting `keyPhi` and `queryPhi`.
- `Papers/arxiv_2605_20531/TuringLayers7To11.lean` — Layers 7–11 (`layer7Head`, `tmLayer7`–`tmLayer11`): strict causal saturated tape-cell lookup via telescoping symbol deltas, `L¹` mismatch norm, `matchBit`, and zero-bias homogeneous scale-cancelling symbol recovery into `attSym`.
- `Papers/arxiv_2605_20531/TuringSimulation.lean` — Layers 12–13 (`tmLayer12`, `tmLayer13`), the complete 13-layer fixed-size simulator `tmSimulator`, and the unconditional proof of Merrill & Sabharwal (2023) Theorem 2 (`merrill_sabharwal_tm_simulation`).
- `Papers/arxiv_2605_20531/PseudoFormal.lean` — Definitions 1, 2, and 3 (`ProofModule`, `IsDAG` over `Mathlib.Combinatorics.Digraph.Basic`, `RootedForest` with proved `depth_lt_n` and canonical left-to-right `dfsOrder`, `PseudoFormalProof`, `IsGood`, `ModuleContext`, injective `serializeContext`, context-length bound `PseudoFormalProof.IsGood.serializeContext_length_le`, and `BlockWiseVerifier`).
- `Papers/arxiv_2605_20531/MainTheorems.lean` — Theorem 2 (`context_cost_of_block_wise_verification_formal`), Theorem 1 (`context_cost_of_block_wise_verification`), and concrete positive/negative non-vacuity witnesses (`scanHasTrueTM`, `hasTrueVerifier`, `witnessAcceptedProof`, `witnessRejectedProof`, `witness_joint_nonvacuity`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`namespace Papers.arxiv_2605_20531`) |
| :--- | :--- |
| Definition 1 (`def:pf-proof`, lines 332–344) | `ProofModule`, `IsDAG`, `RootedForest`, `PseudoFormalProof`, `PseudoFormalProof.availablePremises` |
| Theorem 1 (`thm:context-informal`, lines 386–392) | `context_cost_of_block_wise_verification` |
| Definition 2 (`def:good-pf-proof`, lines 874–881) | `PseudoFormalProof.IsGood` |
| Definition 3 (`def:block-wise-verifier`, lines 884–927) | `RootedForest.dfsOrder`, `ModuleContext`, `PseudoFormalProof.moduleContext`, `ContextSymbol`, `serializeContext`, `BlockWiseVerifier`, `BlockWiseVerifier.accepts` |
| Theorem 2 (`thm:context-formal`, lines 929–935) | `context_cost_of_block_wise_verification_formal` |
| Appendix A context-length bound (lines 968–973) | `PseudoFormalProof.IsGood.serializeContext_length_le` |
| Cited Merrill & Sabharwal (2023) Theorem 2 (lines 981–990) | `tmSimulator`, `merrill_sabharwal_tm_simulation` |

## Modeling Conventions

- **Canonical upstream carriers**: Invocation-dependency DAGs use Mathlib's `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), and module-verifier Turing machines use Cslib's `Cslib.Turing.SingleTapeTM` (`Cslib.Computability.Machines.Turing.SingleTape.Deterministic`).
- **Standard positivity convention `1 ≤ L`**: In Theorems 1 and 2, the length bound `L` on module premises, conclusions, and proofs is taken positive (`1 ≤ L`), reflecting that non-empty serialized contexts and Transformer runs (at least a BOS token, output verdict, and EOS token) have positive token length while the multiplicative bound `c_A * L * (L + D + 1)` vanishes at `L = 0`.
- **Explicit out-degree invariant**: Following Definition 1 (`main.tex:336–337`) and the Appendix A proof (`main.tex:969–970`, *"at least one character is needed to specify one invoked lemma in the proof"*), `PseudoFormalProof.dep_card_le_proof_length` records `|Dep_G(v)| ≤ |π_v|` directly in the `PseudoFormalProof` structure.
- **Concrete non-vacuity**: `MainTheorems.lean` instantiates `context_cost_of_block_wise_verification_formal` on a genuine 2-state linear-time scanning/erasing Turing machine (`scanHasTrueTM`, `hasTrueVerifier`) and two concrete 3-node depth-2 `(2, 3)`-good Pseudo-Formal proofs (`witnessAcceptedProof`, accepted; `witnessRejectedProof`, rejected) in `witness_joint_nonvacuity`.
