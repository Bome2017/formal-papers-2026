# The HyperFrog Cryptosystem (`arXiv:2603.23505`)

Lean 4 formalization of the mathematical definitions, secret-distribution semantics, noise
analysis, deterministic correctness, and Fujisaki–Okamoto (FO) random-oracle security reduction in
Victor Duarte Melo's preprint `arXiv:2603.23505` (revised v36.0 manuscript title in `main.tex`:
*The HyperFrog Cryptosystem: Connected Graph Cycle Rank as a Structured Secret Distribution for an
Experimental Post Quantum KEM*).

All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no additional axioms and no `sorry`.

## Source & Attribution

- **Title**: *The HyperFrog Cryptosystem: High-Genus Voxel Topology as a Trapdoor for Post-Quantum KEMs*
- **Author(s)**: Victor Duarte Melo
- **Copyright**: Copyright © 2026 Victor Duarte Melo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23505 (`arXiv:2603.23505`); DOI: https://doi.org/10.5281/zenodo.18502099
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

The compiled preprint (`main.tex`) is a prose-only cryptographic
specification and analysis (no formal `\begin{theorem}` environments). This formalization covers
all mathematical content in Sections 3–5 and 7–10:

- **Section 3 (System parameters and serialization):** parameter constants (`N = 4096`, `M = 2048`,
  `q = 65536`, `k = 256`, `W = 2048`, `|I_j| = 64`, `η = 4`) and serialized byte counts.
- **Section 4 (Voxel topology and exact cycle rank):** the `16 × 16 × 16` 6-neighbor voxel grid
  graph, binary occupancy bijection, rank-nullity proof of `dim_{𝔽₂} Z₁(G) = E - V + C`,
  positive-direction edge counting, and a constructive `8 × 16 × 16` slab witness (`|S| = 2048`,
  `β₁ = 3585`).
- **Section 5 (Formal secret distribution and Algorithm 1):** the connected frontier-growth
  Markov chain `P_grow` on the voxel grid, its exact support characterization `G_{conn,2048}`,
  proof that `P_grow` is non-uniform on `G_{conn,2048}`, the conditioned formal law `P_{formal,τ}`,
  and the bounded-budget rejection miner (Algorithm 1) without fallback.
- **Sections 7–10 (HyperFrog LWE core, noise analysis, branchless decoding, and FO KEM):**
  centered binomial noise `CBD_η` with exact mean `0` and variance `η / 2` (`Var(CBD_4) = 2`),
  exact bit-noise variance `Var(η_j) = 4226` and standard deviation `65.0 < √4226 < 65.01`,
  deterministic worst-case bound `|η_j| ≤ 8452 < 16384 = q/4`, general Chebyshev and
  McDiarmid/Hoeffding bounded-differences tail bounds, the 256-bit union bound, branchless
  `q/4`-threshold decoding (`ct_is_close_mask`), sparse row-subset LWE algebraic noise
  cancellation, deterministic `0`-correctness (`DeltaCorrect 0`) of the `ExplicitCoinPKE`,
  public-key-digest (`MLKEMTransform`) and transcript-tagged FO wrappers with honest recovery and
  implicit rejection, and the concrete ROM IND-CCA advantage bound for `FO-notbot`.

Sections 6, 10–13, and Appendices A–B document the engineering `practical` miner (explicitly
excluded from formal claims by the paper itself at `main.tex:211`), C++ implementation details,
empirical benchmark tables, and open research problems. Consistent with Section 9 (`main.tex:257`),
no LWE hardness theorem for the structured secret distribution is claimed or assumed: the ROM
IND-CCA theorem cleanly reduces chosen-ciphertext advantage to the two-stage IND-CPA advantage of
the structured-secret LWE core.

Upstream declarations reused from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `Mathlib.Combinatorics.SimpleGraph.CartesianProduct`, `Connected.Basic`, `Paths`: 3D voxel grid
  `((pathGraph 16 □ pathGraph 16) □ pathGraph 16)` and graph connectivity.
- `Mathlib.LinearAlgebra.Dimension.RankNullity`: exact `𝔽₂` cycle-space rank-nullity proof.
- `Mathlib.Probability.Moments.Variance`: exact variance linearity and Chebyshev inequality.
- `Cslib.ProbComp`, `Cslib.OracleComp.replicateFin`, `Cslib.ProbComp.sampleCenteredBinomial`:
  probabilistic program semantics and centered binomial noise.
- `Cslib.Probability.HasBoundedDifferences`, `Cslib.Probability.PMF.pi`: bounded-differences
  concentration inequality and finite product distributions.
- `Cslib.Crypto.Protocols.ExplicitCoinPKE` (`DeltaCorrect`, `deltaCorrect_zero_of_perfect`,
  `cpaAdvantage`), `Cslib.Crypto.Protocols.MLKEMTransform` (`keyGenWith`, `encapsWith`,
  `decapsWith`, `decapsWith_encT`, `decapsWith_of_reencrypt_ne`), and
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme` (`decapsNotBot`, `indCcaRomAdvantage_le`).

## Module & Theorem Map

All declarations live in `namespace Papers.arxiv_2603_23505` and are exported via
`Papers/arxiv_2603_23505.lean`.

### `Papers/arxiv_2603_23505/VoxelGraph.lean`

| Source location (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §3 (`main.tex:92–129`) | `gridSide`, `paramN`, `paramM`, `paramQ`, `paramKBits`, `formalWeight`, `rowSubsetWeight`, `cbdParam`, `ciphertextDominantBytes`, `publicKeySerializedBytes`, `publicKeySerializedBytes_ne_4132` | System parameters and serialized byte counts |
| §4 (`main.tex:133–149`) | `Voxel`, `voxelGridGraph`, `voxelGridGraph_adj_iff`, `voxelGridGraph_connected`, `voxelEquivFin`, `occupancyVector`, `voxelSubsetOfVector`, `hammingWeight_occupancyVector` | `16 × 16 × 16` 6-neighbor voxel lattice and occupancy bijection |
| §4 (`main.tex:137–148`) | `modTwoBoundary`, `graphCycleSpace`, `graphCycleRank`, `finrank_graphCycleSpace_eq_graphCycleRank`, `occupiedGraph`, `cycleRank`, `finrank_cycleSpace_eq_cycleRank`, `cycleRank_int_eq`, `cycleRank_eq_of_connected` | Exact cycle rank `β₁(S) = E - V + C = dim_{𝔽₂} Z₁(G[S])` |
| §4 (`main.tex:146`) | `posXEdges`, `posYEdges`, `posZEdges`, `card_edgeFinset_occupiedGraph_eq_posDir`, `cycleRank_le_of_connected` | Positive-direction edge counting and upper bound |
| §4–5 (`main.tex:141, 165`) | `halfGridSlab`, `card_halfGridSlab`, `halfGridSlab_connected`, `card_edgeFinset_halfGridSlab`, `cycleRank_halfGridSlab` | Constructive `8 × 16 × 16` slab witness (`|S| = 2048`, `β₁ = 3585`) |

### `Papers/arxiv_2603_23505/FrontierMiner.lean`

| Source location (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §5 (`main.tex:157–165, 183–190`) | `frontier`, `frontierStepComp`, `frontierGrowComp`, `frontierGrowLaw`, `mem_support_frontierGrowLaw_iff` | General connected frontier growth and exact support characterization |
| §5 (`main.tex:157–177`) | `connectedExactWeightShapes`, `pGrowComp`, `pGrow`, `mem_support_pGrow_iff`, `hammingWeight_occupancyVector_of_mem_support_pGrow`, `cycleRank_of_mem_support_pGrow`, `pGrow_ne_uniform` | HyperFrog `P_grow` law on `G_{conn,2048}` and non-uniformity |
| §5 (`main.tex:166–195`) | `acceptProb`, `rejectProb`, `pFormal`, `mem_support_pFormal_iff`, `exists_shape_cycleRank_ge`, `formalMinerComp`, `eval_formalMinerComp_none`, `eval_formalMinerComp_some`, `mem_support_formalMinerComp_some_iff` | Conditioned formal law `P_{formal,τ}` and bounded-budget Algorithm 1 |

### `Papers/arxiv_2603_23505/NoiseAnalysis.lean`

| Source location (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §7–8 (`main.tex:218, 238`) | `BoundedNoise`, `sampleBoundedCBD`, `cbdPMF`, `mean_sampleCenteredBinomial`, `variance_sampleCenteredBinomial`, `variance_cbd4` | `CBD_η` carrier, zero mean, and exact variance `η / 2` (`Var(CBD_4) = 2`) |
| §8 (`main.tex:236–242, 251–253`) | `totalNoise`, `natAbs_totalNoise_le`, `natAbs_totalNoise_hyperfrog_le`, `natAbs_totalNoise_hyperfrog_lt_quarter_q`, `variance_totalNoiseOn`, `variance_totalNoise_hyperfrog`, `stdDev_totalNoise_hyperfrog_bounds` | Deterministic bound `|η_j| ≤ 8452 < 16384`, exact `Var(η_j) = 4226`, `65.0 < √4226 < 65.01` |
| §8 (`main.tex:242`) | `chebyshev_totalNoise_hyperfrog`, `boundedDiff_tail_totalNoise`, `bitErrorProb_cbd4_eq_zero`, `union_bound_kbits`, `union_bound_hyperfrog_256bits` | Chebyshev and bounded-differences tails, zero `CBD_4` bit error, 256-bit union bound |

### `Papers/arxiv_2603_23505/KEM.lean`

| Source location (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §7–8, §10 (`main.tex:224, 236, 278`) | `modDist`, `decodeBit`, `decodeBit_eq_true_iff_modDist_half_lt`, `decodeBit_eq_true_iff_modDist_half_lt_zero`, `decodeBit_correct`, `decodeBit_hyperfrog_flips_above_quarter_q` | Branchless `q/4`-threshold decoder (`ct_is_close_mask`) and threshold sharpness |
| §7–8 (`main.tex:228–242`) | `pubKeyVec`, `encU`, `encV`, `decT`, `decT_eq_msg_add_totalNoise`, `decodeBit_decT_eq_of_natAbs_lt`, `decodeBit_decT_hyperfrog_eq` | Sparse row-subset LWE equations and exact algebraic noise cancellation |
| §7–8 (`main.tex:216–246`) | `RowSubset`, `HyperFrogPK`, `HyperFrogCoins`, `HyperFrogCT`, `hyperFrogPKE`, `hyperFrogDec_encDet`, `hyperFrogDec_encDet_of_mem_support_pFormal`, `hyperFrogPKE_deltaCorrect_zero`, `hyperFrogPKE_pGrow_deltaCorrect_zero` | `ExplicitCoinPKE` instantiation and deterministic `0`-correctness (`DeltaCorrect 0`) |
| §7–9 (`main.tex:220–225, 246, 265`) | `hyperFrogMLKEMKeyGen`, `hyperFrogMLKEMEncaps`, `hyperFrogMLKEMDecaps`, `hyperFrogMLKEM_decaps_encaps`, `hyperFrogMLKEM_decaps_of_reencrypt_ne`, `TaggedHyperFrogCT`, `hyperFrogTaggedEncaps`, `hyperFrogTaggedDecaps`, `hyperFrogTaggedDecaps_encaps`, `hyperFrogTaggedDecaps_of_tampered` | Public-key-digest (`MLKEMTransform`) and transcript-tagged FO wrappers |
| §8–9 (`main.tex:246, 257, 265`) | `hyperFrogFO`, `hyperFrogFO_decapsNotBot_encT`, `hyperFrogFO_decapsNotBot_of_reencrypt_ne`, `hyperFrogFO_indCcaRomAdvantage_le`, `hyperFrogFO_pGrow_indCcaRomAdvantage_le`, `hyperFrog_endToEnd_nondegenerate_witness` | HHK17 `FO-notbot` KEM, concrete ROM IND-CCA advantage bound, and end-to-end witness |

## Formalization Notes

1. **Serialized public-key byte length (`main.tex:106, 129`, `arXiv:2603.23505`):** Section 3
   records the public key size for `M = 2048` 16-bit entries plus a 32-byte seed as
   `32 + 2M = 4132` bytes. Exact arithmetic gives `32 + 2 · 2048 = 4128` bytes (a 4-byte
   arithmetic slip, likely reflecting a 4-byte header or formatting typo in the prose formula).
   The exact formula and its inequality with `4132` are formalized in
   `Papers.arxiv_2603_23505.publicKeySerializedBytes` (`= 4128`) and
   `Papers.arxiv_2603_23505.publicKeySerializedBytes_ne_4132` (`4128 ≠ 4132`).

2. **Deterministic zero decryption error under `CBD_4` (`main.tex:236–242`, `arXiv:2603.23505`):**
   Section 8 argues via variance (`Var(η_j) = 4226`) and subgaussian or bounded-differences tail
   bounds that the bit-decoding failure probability is negligible. Because every `CBD_4` sample
   has bounded support in `[-4, 4]`, at exact formal weight `wt(s) = 2048` and subset size
   `|I_j| = 64` the worst-case noise satisfies `|η_j| ≤ (64 + 1 + 2048) · 4 = 8452 < 16384 = q/4`
   deterministically (`Papers.arxiv_2603_23505.natAbs_totalNoise_hyperfrog_lt_quarter_q`).
   Consequently, the bit-decoding failure probability under `CBD_4` is identically `0`
   (`bitErrorProb_cbd4_eq_zero`), yielding exact `0`-correctness (`hyperFrogPKE_deltaCorrect_zero`)
   and eliminating the `δ`-error term in `hyperFrogFO_indCcaRomAdvantage_le`. For full fidelity
   to Section 8's general discussion (which also applies to unbounded or larger-support noise
   laws), we additionally formalize exact `Var(η_j) = 4226` (`variance_totalNoise_hyperfrog`),
   the general Chebyshev bound (`chebyshev_totalNoise_hyperfrog`), the bounded-differences tail
   bound (`boundedDiff_tail_totalNoise`), and the 256-bit union bound
   (`union_bound_hyperfrog_256bits`).
