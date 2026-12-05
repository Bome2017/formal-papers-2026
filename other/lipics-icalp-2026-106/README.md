# Spiky Rank and Its Applications to Rigidity and Circuits (`lipics-icalp-2026-106`)

Lean 4 (`v4.36.0`) formalization of the ICALP 2026 paper *"Spiky Rank and Its Applications to Rigidity and Circuits"* by Lianna Hambardzumyan, Konstantin Myasnikov, Artur Riazanov, Morgan Shirley, and Adi Shraibman.

## Source & Attribution

- **Title**: *Spiky Rank and Its Applications to Rigidity and Circuits*
- **Author(s)**: Lianna Hambardzumyan, Konstantin Myasnikov, Artur Riazanov, Morgan Shirley, and Adi Shraibman
- **Copyright**: Copyright © Lianna Hambardzumyan, Konstantin Myasnikov, Artur Riazanov, Morgan Shirley, and Adi Shraibman (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2026-106`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.106; LIPIcs ICALP 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.lipics_icalp_2026_106` and are re-exported by `Papers/lipics_icalp_2026_106.lean`.

| Paper Result | Formalized Declaration(s) | Module |
|---|---|---|
| Definitions 14–17 (Blocky & spiky matrices, `br`, `spr`) | `IsBlocky`, `IsSpiky`, `blockyRank`, `spikyRank`, `sparsity` | `Basic.lean` |
| Definitions 20 (Sign-blocky & sign-spiky rank) | `SameSign`, `signBlockyRank`, `signSpikyRank` | `Basic.lean` |
| Facts 18, 19, 21 (Basic rank inequalities & subadditivity) | `spikyRank_add_le`, `blockyRank_add_le`, `spikyRank_le_blockyRank`, `spikyRank_le_rank`, `signBlockyRank_le_blockyRank`, `signSpikyRank_le_spikyRank` | `Basic.lean` |
| Section 1.1 (Diagonal matrix separation) | `spikyRank_diagonal_le_one`, `card_le_two_pow_blockyRank_diagonal`, `blockyRank_diagonal_fin_three_le_two`, `blockyRank_diagonal_eq_card_of_linearIndependent` | `Basic.lean` |
| Lemma 29 (`spr(M) ≤ 2 √|M|`) | `spikyRank_le_two_mul_natSqrt_sparsity`, `spikyRank_sq_le_four_mul_sparsity`, `spikyRank_le_two_mul_sqrt_sparsity` | `Rigidity.lean` |
| Theorem 1 / Theorem 28 (Matrix rigidity lower bound) | `matrixRigidity` (wrapping `CslibFrontier`'s `Matrix.rigidity`), `spikyRank_sub_sq_le_four_mul_rigidity`, `rigidity_ge_spikyRank_sub_sq_div_four`, `real_rigidity_ge_spikyRank_sub_sq_div_four` | `Rigidity.lean` |
| Corollary 33 (Valiant rigidity regime) | `rigidity_ge_of_spikyRank_ge_div_exp_loglog` | `Rigidity.lean` |
| Definition 34 (ReLU gates & `Σ ∘ ReLU` circuits) | `boolToRealVec`, `reluGate`, `reluGateMatrix`, `IsReLUGateMatrix`, `HasSigmaReLUCircuit`, `ltf_eq_relu_sub_relu_of_int` | `Circuits.lean` |
| Claim 35 (`spr(ReLU) ≤ 2` via staircase decomposition) | `exists_blocky_sum_of_threshold`, `spikyRank_reluGate_le` | `Circuits.lean` |
| Proposition 4 / Proposition 36 (`Σ ∘ ReLU` lower bound) | `spikyRank_le_of_sigmaReLU`, `sigmaReLU_size_ge` | `Circuits.lean` |
| Fact 26 (Measure-zero polynomial images) | `volume_image_poly_eq_zero`, `exists_poly_image_measure_zero_ne_zero` | `RealRandom.lean` |
| Theorem 7 / Theorem 25 (Almost all real matrices have `spr ≥ N / 2`) | `volume_spikyRank_lt_half_eq_zero`, `measure_spikyRank_ge_half_eq_one`, `ae_spikyRank_ge_half` | `RealRandom.lean` |
| Lemma 23 (Counting sign matrices of bounded sign-spiky rank) | `card_commonZeros_le_prod_deg`, `card_strictSignPatterns_le`, `card_signMatrix_signSpikyRank_le` | `SignPatterns.lean` |
| Theorem 6 / Theorem 24 (Random sign matrices have `spr_± = Ω(N / log N)`) | `card_signMatrix_signSpikyRank_lt_le`, `prob_signMatrix_signSpikyRank_ge`, `exists_signMatrix_signSpikyRank_ge` | `SignPatterns.lean` |
| Proposition 42 (Inner Product & Disjointness `Ω(log N)`) | `signSpikyRank_ge_of_shatters`, `innerProductSignMatrix`, `disjointnessSignMatrix`, `signSpikyRank_innerProduct_ge`, `signSpikyRank_disjointness_ge` | `SignPatterns.lean` |
| Lemma 38 (Zero-diagonal `N / 4` submatrix lemma) | `exists_zero_principal_submatrix_of_diag_zero`, `exists_zero_principal_submatrix_of_family` | `Framework.lean` |
| Theorem 37 (General thinness + matching lower-bound framework) | `spikyRank_ge_of_thin_and_matching` | `Framework.lean` |
| Lemma 39 (Hypercube edge-isoperimetric bound) | `hd1Matrix`, `hypercube_ordered_edges_le` | `Hypercube.lean` |
| Theorem 8 (`spr(HD_1^n) ≥ √n / 12` and `≤ n`) | `blockyRank_hd1_le`, `spikyRank_hd1_le`, `spikyRank_hd1_ge` | `Hypercube.lean` |
| Theorem 10 (Spectral expander lower bound) | `exists_perm_submatrix_of_regular`, `spikyRank_adjMatrix_ge_of_rotationMap`, `spikyRank_adjMatrix_ge_of_spectralExpander` | `Expanders.lean` |
| Corollary 40 (Ramanujan & explicit Cayley expander `Ω(log N)`) | `spikyRank_adjMatrix_ge_of_ramanujan`, `spikyRank_adjMatrix_ge_log_of_ramanujan`, `vandermondeCayleyGraph`, `vandermondeCayleyGraph_regular_and_contraction`, `exists_explicit_expander_spikyRank_ge_log` | `Expanders.lean` |
| Theorem 41 (Vertex expander lower bound) | `spikyRank_adjMatrix_ge_of_vertexExpander`, `spikyRank_adjMatrix_ge_min_deg_log_of_vertexExpander` | `Expanders.lean` |

## Upstream Reuse

- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity` (`Matrix.rigidity`) is wrapped directly as `matrixRigidity`.
- `CslibFrontier.Foundations.Combinatorics.Expander.{Basic,SimpleGraph,Mixing}` (`Cslib.RotationMap`, `exists_isSimple_toSimpleGraph_eq`, `abs_card_interedges_sub_le_mul_sqrt`) powers the spectral expander mixing step in `Expanders.lean`.
- `PaperLib.Combinatorics.SimpleGraph.HammingGraph` (`SimpleGraph.hypercubeGraph`) is used for `HD_1^n` in `Hypercube.lean`.
- `Mathlib.Analysis.Matrix.Spectrum` (`Matrix.IsHermitian.eigenvalues₀`) bridges adjacency eigenvalues to `Cslib.RotationMap.spectralExpansion` in `Expanders.lean`.

## Formalization Notes

During formalization, we noted a few minor technical nuances in the source text and included compiling witnesses or clarified hypotheses where helpful:

1. **Blocky rank of `diag(1, 2, ..., n)` (Section 1.1):** The introductory discussion remarks that the diagonal matrix `diag(1, 2, ..., n)` has blocky rank `n`. Over `ℝ`, however, `diag(1, 2, 3) = 1 · diag(1, 0, 1) + 2 · diag(0, 1, 1)` is already a linear combination of two blocky matrices, as witnessed by `blockyRank_diagonal_fin_three_le_two`. More generally, any `n` distinct nonzero diagonal entries satisfy the sharp bound `n ≤ 2^(br(diag(w)))` (`card_le_two_pow_blockyRank_diagonal`), and equality `br(diag(w)) = n` holds whenever the diagonal entries are `ℚ`-linearly independent (`blockyRank_diagonal_eq_card_of_linearIndependent`).
2. **Factor of `2` in the sparsity bound (Section 1.2.5.3 vs. Lemma 29):** The informal summary in Section 1.2.5.3 writes `spr(M) ≤ √m` for an `m`-sparse matrix, omitting the factor of `2` proved in Lemma 29 (`spr(M) ≤ 2 √m`, formalized as `spikyRank_le_two_mul_sqrt_sparsity`). The witness `exists_spikyRank_gt_sqrt_sparsity` constructs a `2 × 2` matrix with `sparsity M = 3` and `spikyRank M = 2 > √3`, confirming that the factor cannot be dropped to `1`.
3. **Dimension condition in Fact 26 (Section 3.2):** Fact 26 states that polynomial maps `ℝ^m → ℝ^n` preserve Lebesgue measure zero; this requires `m ≤ n` (`volume_image_poly_eq_zero`), whereas a surjective projection `ℝ² → ℝ¹` maps a measure-zero line onto all of `ℝ` (`exists_poly_image_measure_zero_ne_zero`). In Theorem 25 (`volume_spikyRank_lt_half_eq_zero`), the ambient dimension bound `2 r N < N²` automatically ensures the required dimension inequality.
4. **Parameter typo in Theorem 8 proof (Section 6.2):** The proof sketch of Theorem 8 writes `k = 2 √N` alongside `s = 2^(√n)`, whereas the intended parameter matching Lemma 39 is `k = O(√n) = O(√(log₂ N))`. Our proof of `spikyRank_hd1_ge` uses `s = 2^(√n)` and `k = √n + 1`, yielding the explicit bound `spr(HD_1^n) ≥ √n / 12` for all `n : ℕ`.
5. **Degree hypothesis in Theorem 41 (Section 6.3):** Substituting the vertex-expander parameters `s = N^δ / 2`, `k = c + 1`, and `D = N / (4 d)` into Theorem 37 gives `spr(M_G) ≥ min(d / (4(c + 1)), (1/3) log₂(N^δ / (16 d)))` (`spikyRank_adjMatrix_ge_of_vertexExpander`), which simplifies to `Ω(min(d, log N))` when `16 d ≤ N^(δ / 2)` (`spikyRank_adjMatrix_ge_min_deg_log_of_vertexExpander`).
6. **Deferred results (Section 1.2.5, Theorems 13 and 14):** The paper notes that the proofs of Theorem 13 (`br(M) ≤ spr(M)^{O(spr(M))}`) and Theorem 14, along with the additional parameter relations discussed in Sections 1.2.5.3 and 1.2.5.4, are omitted from the ICALP 2026 proceedings version and deferred to the full version (`arXiv:2602.23503`), so they are outside the scope of this formalization.
