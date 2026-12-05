# A Space-space Trade-off for Directed st-Connectivity

Lean 4 (`v4.36.0`) formalization of Roman Edenhofer, *"A Space-space Trade-off for Directed st-Connectivity"* (`arXiv:2602.21088`).

## Source & Attribution

- **Title**: *A Space-space Trade-off for Directed st-Connectivity*
- **Author(s)**: Roman Edenhofer
- **Copyright**: Copyright © 2026 Roman Edenhofer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21088 (`arXiv:2602.21088`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Claim Map

All declarations live in `namespace Papers.arxiv_2602_21088`, exported through `Papers/arxiv_2602_21088.lean`. Canonical upstream carriers from `Cslib` and `CslibFrontier` (`Cslib.Complexity.STCON`, `Cslib.Complexity.encSTCON`, `Cslib.Complexity.NSPACE`, `Cslib.Complexity.DSPACE`, `Cslib.Complexity.NC`, `Turing.MultiTapeTM`, `Turing.MultiTapeNTM.ConfigurationGraph`) are used directly.

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2602_21088`) | Module |
| --- | --- | --- |
| Catalytic Turing machines, `CSPACE(S, C)`, `CL` (§1.1) | `ComputesCatalyticallyInTimeAndSpace`, `CSPACE`, `CL`, `DSPACE_subset_CSPACE`, `CSPACE_subset_DSPACE` | `CatalyticTM.lean`, `CatalyticQueryMachine.lean`, `CatalyticRAM.lean` |
| Walk count $N_\ell(u, v)$, concatenation, target self-loop (§2) | `walkCount`, `walkCount_add`, `walkCount_le_pow`, `withTargetLoop`, `mem_STCON_iff_walkCount_withTargetLoop_ne_zero` | `WalkPrograms.lean` |
| Programs $P^{(\ell)}$, $(P^{(\ell)})^{-1}$, Claim 2.1 | `progP`, `progPInv`, `progP_preserves_other_blocks`, `progPInv_progP`, `progP_progPInv` | `WalkPrograms.lean` |
| $\alpha_{\ell, v}(\tau)$, Claim 2.2 | `alpha`, `alpha_add_sub`, `alpha_add_single_sub` | `WalkPrograms.lean` |
| Algorithm 1 & Claim 2.3 ($N_\ell(s, t) \bmod q$ in $\mathsf{CSPACE}(O(\log n), O(n \log^2 n))$) | `alg1Run`, `alg1Run_eq`, `claim_2_3_alg1_cspace`, `claim_2_3_alg1_poly_modulus` | `WalkPrograms.lean`, `CatalyticModWalk.lean` |
| Lemma 2.4 (Chiu–Davida–Litow CRR-to-binary in $\mathsf{NC}^1$ and $\mathsf{L}$) | `crrToBinaryCircuit`, `val_eval_crrToBinaryCircuit`, `depth_crrToBinaryCircuit_le`, `size_crrToBinaryCircuit_le`, `crrBitLanguage_mem_NC1`, `crrToBinary_computableInLogSpace`, `crrBitLanguage_decidableInLogSpace`, `crrBitLanguage_mem_DSPACE_log` | `CRRMath.lean`, `CRRToBinaryNC1.lean`, `CRRLogSpaceArith.lean`, `CRRBitEngine.lean`, `CRRToBinaryLogSpaceQM.lean`, `CRRToBinaryLogSpace.lean` |
| Theorem 2.5 (Warmup exact $N_\ell(s, t)$ and $\mathrm{STCON} \in \mathsf{CSPACE}(O(\log n), O(n \log^2 n)) \subseteq \mathsf{CL}$) | `theorem_2_5_warmup_walkCount`, `theorem_2_5_stcon_tradeoff`, `theorem_2_5_stcon_cspace`, `theorem_2_5_stcon_mem_CL` | `CatalyticWalkCount.lean`, `CatalyticSavitch.lean` |
| Programs $P^{(\ell)}_{i, j}$, $(P^{(\ell)}_{i, j})^{-1}$, Claim 3.1 | `blockLen`, `progPMod`, `progPModInv`, `progPMod_preserves_other_blocks`, `progPModInv_progPMod`, `progPMod_progPModInv` | `WalkPrograms.lean`, `StackExecution.lean`, `ProgPModDef.lean`, `ProgPModEngine.lean` |
| $\alpha^{(i, j)}_{\ell, v}(\tau)$, Claim 3.2 | `alphaMod`, `alphaMod_add_sub`, `alphaMod_add_single_sub` | `WalkPrograms.lean` |
| Algorithm 2 & Claim 3.3 ($N_\ell(s, t) \bmod q$ in $\mathsf{CSPACE}(O(\log \ell \log k + \log n), O(\frac{n}{k} \log^2 n))$) | `alg2Run`, `alg2Run_eq`, `claim_3_3_alg2_cspace`, `claim_3_3_alg2_poly_modulus` | `WalkPrograms.lean`, `Alg2ModEngine.lean`, `CatalyticModWalk.lean` |
| Theorem 1.1 (Exact $N_\ell(s, t)$, $\mathrm{STCON}$ space-space trade-off, Savitch endpoint) | `theorem_1_1_walkCount_tradeoff`, `theorem_1_1_stcon_tradeoff`, `theorem_1_1_stcon_cspace`, `theorem_1_1_savitch_endpoint` | `CRRWalkEngine.lean`, `CatalyticCompiler.lean`, `CatalyticWalkCount.lean`, `CatalyticSavitch.lean` |
| Corollary 1.2 ($\mathsf{NSPACE}(S)$ catalytic trade-off) | `ImplicitConfigGraphFamily`, `corollary_1_2_configGraph_tradeoff`, `corollary_1_2_NSPACE_subset_CSPACE` | `NspaceTradeoff.lean` |
| Appendix A (Optimal $\lceil m \log_2 q \rceil$-bit base-$q$ register encoding, MSB flip, in-place reversible update in $O(\log q + \log m)$ workspace) | `baseQBits`, `baseQEncode`, `baseQDecode`, `baseQMsbFlip`, `appendixA_register_update_inPlace`, `appendixA_msbFlip_register_update_catalytic` | `BaseQMath.lean`, `BaseQPowLog.lean`, `BaseQEngine.lean`, `BaseQEncoding.lean`, `BaseQMsbFlip.lean` |
| Joint non-vacuity witnesses | `exampleCyclicSTCON`, `exampleCyclicSTCON_mem_STCON`, `exampleCyclicSTCON_walkCount`, `exampleSTCONModQuery`, `exampleSTCONWalkQuery`, `example_tradeoff_kParam_inhabited`, `example_corollary_1_2_nonvacuous` | `CatalyticSavitch.lean`, `NspaceTradeoff.lean` |

## Representation & Modeling Remarks

- **Corollary 1.2 and multi-tape `NSPACE` constant factors**: In `Cslib.Complexity.NSPACE enc S`, membership allows a machine-dependent linear space bound `c₁ * S n + c₂` across `k` work tapes, so `NSPACE enc S = NSPACE enc (c * S)` while `2 ^ (S n - K n)` is sensitive to constant factors inside the exponent. We therefore formalize Corollary 1.2 in both forms:
  1. `corollary_1_2_configGraph_tradeoff` proves the exact literal bound `A ∈ CSPACE enc (fun n => S n * K n) (fun n => 2 ^ (S n - K n) * (S n) ^ 2)` for every problem represented by an implicit configuration-graph family of size `O(2^{S(n)})` (matching the stated configuration-graph premise of Corollary 1.2).
  2. `corollary_1_2_NSPACE_subset_CSPACE` applies the same catalytic walk-counting engine directly to the compact multi-tape NTM configuration graph `Turing.MultiTapeNTM.ConfigurationGraph`, yielding for every `A ∈ Cslib.Complexity.NSPACE enc S` an explicit machine-dependent constant `D ≥ 1` with `A ∈ CSPACE enc (fun n => S n * K n) (fun n => 2 ^ (D * S n - K n) * (S n) ^ 2)`.
- **Encoding-length scaling for `STCON`**: Under `Cslib.Complexity.encSTCON`, an $n$-vertex adjacency matrix has bit-length $m = \Theta(n^2)$ (`stcon_n_le_sqrt_encode`), so $\sqrt{m} = \Theta(n)$ and $\log m = \Theta(\log n)$. Both the vertex-count form (`theorem_1_1_stcon_tradeoff`, `theorem_2_5_stcon_tradeoff`) and the input-length `CSPACE` class form (`theorem_1_1_stcon_cspace`, `theorem_2_5_stcon_cspace`, `theorem_2_5_stcon_mem_CL`, `theorem_1_1_savitch_endpoint`) are proved.

## Module Architecture

1. **Combinatorial & Register-Program Core**: `WalkPrograms.lean`, `StackExecution.lean`.
2. **Catalytic Turing Machine Infrastructure**: `CatalyticTM.lean`, `CatalyticQueryMachine.lean`, `CatalyticRAM.lean`, `CatalyticCompiler.lean`.
3. **CRR-to-Binary Conversion (`NC¹` and `L`)**: `CRRMath.lean`, `CRRToBinaryNC1.lean`, `CRRLogSpaceArith.lean`, `CRRBitEngine.lean`, `CRRToBinaryLogSpaceQM.lean`, `CRRToBinaryLogSpace.lean`.
4. **Appendix A Base-`q` Catalytic Registers**: `BaseQMath.lean`, `BaseQPowLog.lean`, `BaseQEngine.lean`, `BaseQEncoding.lean`, `BaseQMsbFlip.lean`.
5. **Reversible Walk-Propagation & CRR Engines**: `ProgPModDef.lean`, `ProgPModEngine.lean`, `Alg2ModEngine.lean`, `CRRWalkEngine.lean`.
6. **Headline Theorems & Corollary**: `CatalyticModWalk.lean`, `CatalyticWalkCount.lean`, `CatalyticSavitch.lean`, `NspaceTradeoff.lean`.
