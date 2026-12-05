# Wide Replacement Products Meet Gray Codes: Toward Optimal Small-Bias Sets

Lean 4 formalization of *Wide Replacement Products Meet Gray Codes: Toward Optimal Small-Bias Sets* by Gil Cohen and Itay Cohen (LIPIcs CCC 2026).

## Source & Attribution

- **Title**: *Wide Replacement Products Meet Gray Codes: Toward Optimal Small-Bias Sets*
- **Author(s)**: Gil Cohen, Itay Cohen
- **Copyright**: Copyright © Gil Cohen, Itay Cohen (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2026-21`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.21; LIPIcs CCC 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/lipics_ccc_2026_21.lean` — Umbrella re-export module.
- `Papers/lipics_ccc_2026_21/Defs.lean` — Local invertibility (`IsLocallyInvertible`), symmetric Cayley multigraphs (`cayleyRotationMap`), state space `WideSpace`, subspace decompositions (`V_S^⫫`, `V^‖`, `V^⊥`, `V_S^‖`, `V_S^⊥`, `V_{S ± i}^⊥`, `V_{-{σ, σ'}}^⫫`), and linear operators (`opH`, `opG`, `opPi`, `letterOp`, `wordOp`, Definitions 3–5).
- `Papers/lipics_ccc_2026_21/ConflictFree.lean` — Conflict-free and double-conflict-free words on intervals (Definitions 11–13, Lemmas 14 and 16, Remarks 15 and 17).
- `Papers/lipics_ccc_2026_21/Operators.lean` — Orthogonal direct-sum decomposition, explicit coordinate-averaging projections, and operator invariance and contraction bounds (Lemma 6, Corollary 7, Lemma 8, Lemma 9).
- `Papers/lipics_ccc_2026_21/PairProjection.lean` — Complementary pair projection `Q_{σ, σ'}`, commutation with operators outside `{σ, σ'}`, and `Q`-contraction along words.
- `Papers/lipics_ccc_2026_21/WalkBias.lean` — Rozenman–Wigderson bias reduction (Lemma 2), algebraic walk-bias identity for the wide replacement product (Claim 10), and local invertibility preservation for `Cslib.RotationMap` (`ofPerms`, `lazy`, `pow`, `reindexLabel`).
- `Papers/lipics_ccc_2026_21/NormBound.lean` — Two-step block norm bound (`lemma_18_two_step_norm_le`), explicit $P_{13}$ counterexample for `σ = σ'` (`lemma_18_counterexample_eq`), main norm contraction theorem (`theorem_19_norm_bound`, `theorem_19_norm_bound_zpow`), and unconditional non-vacuity witness (`theorem_19_nonvacuity`).
- `Papers/lipics_ccc_2026_21/ExpanderGadgets.lean` — Explicit outer small-bias space (`abnnrOuterExists`, `exists_abnnr_square_smallBias`), locally invertible lazy shear-translation power expander (`outerExpander`), and AGHP powering Cayley gadget (`exists_innerCayley_expander`).
- `Papers/lipics_ccc_2026_21/MainTheorem.lean` — Explicit $\varepsilon$-biased sets of size $n / \varepsilon^{2 + \alpha}$ with $\alpha = O(\log\log(1/\varepsilon) / \sqrt{\log(1/\varepsilon)})$ (`theorem_1`, `theorem_1_all_eps`).

## Claim-to-Formalization Map

| Paper Item | Lean Declaration | Module |
|---|---|---|
| Theorem 1 (`paper.md:96`) | `Papers.lipics_ccc_2026_21.theorem_1`, `theorem_1_all_eps` | `MainTheorem.lean` |
| Lemma 2 (`paper.md:146`) | `Papers.lipics_ccc_2026_21.lemma_2_rozenman_wigderson` | `WalkBias.lean` |
| Definition 3 (`paper.md:557`) | `Papers.lipics_ccc_2026_21.opH` | `Defs.lean` |
| Definition 4 (`paper.md:565`) | `Papers.lipics_ccc_2026_21.opG` | `Defs.lean` |
| Definition 5 (`paper.md:577`) | `Papers.lipics_ccc_2026_21.opPi`, `biasOf` | `Defs.lean` |
| Lemma 6 (`paper.md:596`) | `lemma_6_mapsTo_subspacePerpS`, `lemma_6_eq_self_on_empty`, `lemma_6_norm_le_of_ne_empty`, `lemma_6_mapsTo_subspacePar`, `lemma_6_mapsTo_subspacePerp` | `Operators.lean` |
| Corollary 7 (`paper.md:616`) | `corollary_7_mapsTo_subspaceParS`, `corollary_7_mapsTo_subspacePerpSG` | `Operators.lean` |
| Lemma 8 (`paper.md:622`) | `lemma_8_norm_projPar_opPi_le`, `lemma_8_mapsTo_subspacePerpS` | `Operators.lean` |
| Lemma 9 (`paper.md:649`) | `lemma_9_mapsTo_subspaceParS`, `lemma_9_mapsTo_subspacePMPerpG`, `lemma_9_norm_projPerpSG_opG_le` | `Operators.lean` |
| Claim 10 (`paper.md:698`) | `claim_10_bias_eq`, `abs_bias_wideWalkXor_le_norm`, `isSmallBias_wideWalkXor_of_norm_le` | `WalkBias.lean` |
| Definition 11 (`paper.md:710`) | `HasConflict`, `IsConflictFree` | `ConflictFree.lean` |
| Definition 12 (`paper.md:711`) | `IsDoubleConflictFree` | `ConflictFree.lean` |
| Definition 13 (`paper.md:712`) | `IsConflictFreeOnIntervals`, `IsDoubleConflictFreeOnIntervals` | `ConflictFree.lean` |
| Lemma 14 (`paper.md:713`) | `grayConflictFreeWord`, `lemma_14_grayConflictFreeWord`, `lemma_14` | `ConflictFree.lean` |
| Remark 15 (`paper.md:714`) | `remark_15_not_isConflictFreeOnIntervals`, `remark_15_whole_word_counterexample` | `ConflictFree.lean` |
| Lemma 16 (`paper.md:715`) | `doubleConflictFreeWord`, `lemma_16_doubleConflictFreeWord`, `lemma_16` | `ConflictFree.lean` |
| Remark 17 (`paper.md:716`) | `remark_17_not_isDoubleConflictFreeOnIntervals` | `ConflictFree.lean` |
| Lemma 18 (`paper.md:738`) | `lemma_18_two_step_norm_le`, `lemma_18_counterexample_eq` | `NormBound.lean` |
| Theorem 19 (`paper.md:746`) | `theorem_19_norm_bound`, `theorem_19_norm_bound_of_le`, `theorem_19_norm_bound_zpow`, `theorem_19_nonvacuity` | `NormBound.lean` |

## Formalization Notes

- **Lemma 18 (`paper.md:738`)**: In the source statement, the quantifier *"For every $\sigma, \sigma' \in [s]$"* omits the distinctness assumption $\sigma \neq \sigma'$ (intended from the preceding paragraph at `paper.md:722`, where $\sigma$ and $\sigma'$ are two consecutive letters appearing once) as well as the standing boundedness condition $|\pi(g)| \le 1$ (`paper.md:194,682`). When $\sigma = \sigma'$, the norm bound $2\omega_G + \varepsilon$ fails even for $|\pi(g)| \le 1$, as verified by `Papers.lipics_ccc_2026_21.lemma_18_counterexample_eq` on the $13$-vertex Paley graph $P_{13}$ ($\sigma = \sigma' = 0$, $\pi \in \{-1, 0, 1\}$, $\varepsilon = 0$). Adding `σ ≠ σ'` and `∀ g, |π g| ≤ 1` gives the sharp repaired bound `Papers.lipics_ccc_2026_21.lemma_18_two_step_norm_le`, which suffices for Theorem 19 and Theorem 1.
- **Remark 15 (`paper.md:714`)**: The statement *"every word of length $2^s$ over an alphabet of size $s$ has a conflict"* refers to having a conflicting interval (failing `IsConflictFreeOnIntervals`, parallel to Remark 17). As an isolated word, `[0, 1, 1, 1]` over `Fin 2` has length $4 = 2^2$ and is itself conflict-free (`remark_15_whole_word_counterexample`), while `remark_15_not_isConflictFreeOnIntervals` establishes optimality for conflict-freeness on intervals.
- **Theorem 19 (`paper.md:746`) and Theorem 1 (`paper.md:96`)**: The conference abstract defers the proofs of Lemmas 14, 16, 18 and Theorems 19 and 1 to the full version. All proofs are supplied in full here: Theorem 19 (`theorem_19_norm_bound`) holds for all double-conflict-free-on-intervals words of length at least $2$ (and for all lengths including $0$ and $1$ when $\omega_H > 0$, via `theorem_19_norm_bound_zpow`), and Theorem 1 (`theorem_1` for $\varepsilon \in (0, e^{-2}]$ and `theorem_1_all_eps` for all $\varepsilon \in (0, 1)$) is proved by combining ABNNR92 initial small-bias spaces, powers of the lazy shear-translation expander on $\mathbb{Z}_m^2$, the AGHP powering Cayley gadget, and the double-conflict-free words of Lemma 16.
