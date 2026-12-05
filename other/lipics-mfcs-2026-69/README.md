# On the Tension Between Full-Rankness and Self-Reducibility for Set-Multilinear Polynomials

Lean 4 (`v4.36.0`) formalization of `lipics-mfcs-2026-69` in `namespace Papers.lipics_mfcs_2026_69`.

## Source & Attribution

- **Title**: *On the Tension Between Full-Rankness and Self-Reducibility for Set-Multilinear Polynomials*
- **Author(s)**: Deepanshu Kush
- **Copyright**: Copyright © Deepanshu Kush (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2026-69`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2026.69; LIPIcs MFCS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Result Map

| Paper Item | Lean Declaration(s) | Module |
| --- | --- | --- |
| Eq. (1) (`IMM_{n, d}`) | Reuses `Cslib.Circuits.Arithmetic.imm` | `IMMRank.lean` |
| Eq. (2) (IMM midpoint decomposition) | `imm_midpoint_eq`, `imm_hasMidpointDecomposition` | `Propagation.lean` |
| Definition 2 (`S`-decomposition & width) | `HasSDecomposition`, `minSDecompWidth` | `Definitions.lean` |
| Lemma 4 (Contiguous midpoint rank/relrk of IMM) | `imm_contiguous_midpoint_rank`, `imm_contiguous_midpoint_relRank`, `immTrimmed_contiguous_midpoint_relRank`, `lemma4_relrk_exponent_witness` | `IMMRank.lean` |
| Definition 7 (Words, sub-word sums, balanced words) | `wordSum`, `IsBalancedWord`, `IsUniformWord`, `signWordOfSubset`, `balancedUniformWords` | `Definitions.lean` |
| Definition 8 (Coefficient matrix & relative rank) | `coeffMatrix`, `relrk` (wrapping `Cslib.Circuits.Arithmetic.relMatrix`, `relRank`) | `Definitions.lean` |
| Definition 9 (Full-rank & approx. full-rank) | `IsFullRank`, `IsApproxFullRank` | `Definitions.lean` |
| Claim 10 (Imbalance, sub-additivity, multiplicativity) | `relRank_le_imbalance_subset`, `relrk_le_imbalance`, `relrk_add_le`, `relrk_sum_le`, `relrk_prod`, `relRank_mul`, `relRank_prod` | `Definitions.lean` |
| Proposition 11 (Width = matrix rank) | `minSDecompWidth_eq_rank_relMatrix`, `minSDecompWidth_eq_rank_coeffMatrix` | `Definitions.lean` |
| Proposition 12 (Hardness propagation, Eqs. (5)–(6)) | `exists_smFormula_of_decomp`, `smFormulaSize_le_two_mul_width`, `smFormulaSize_propagation_nat`, `smFormulaSize_propagation` | `Propagation.lean` |
| Lemma 13 (Key rank inequality) | `key_rank_inequality_uniform`, `key_rank_inequality` | `Barrier.lean` |
| Theorem 14 (Strong barrier) | `strong_barrier_uniform`, `strong_barrier`, `strong_barrier_minWidth` | `Barrier.lean` |
| Theorem 15 (Robust barrier, repaired finite-`d` bound) | `robustBarrierConst`, `robustBarrierConst_pos`, `robust_barrier`, `theorem15_unguarded_counterexample` | `Barrier.lean` |
| Corollary 16 (Programmatic barrier) | `programmatic_barrier`, `programmatic_barrier_poly_midpoint` | `Barrier.lean` |
| Fact 17 (Nisan–Wigderson polynomial is full-rank) | `nwPoly`, `rank_relMatrix_nwPoly`, `relRank_nwPoly_eq_one`, `isFullRank_nwPoly` | `Examples.lean` |
| Proposition 18 (Exact midpoint width of `NW_{q, 2m}`) | `nwPoly_hasMidpointDecomposition`, `nwPoly_minSDecompWidth_midpoint` | `Examples.lean` |
| Fact 19 (Dyck polynomial over `K(Y)` is full-rank) | `dyckRec`, `dyckPolyRaw`, `dyckPoly`, `rank_relMatrix_dyckPoly`, `relRank_dyckPoly_eq_one`, `isFullRank_dyckPoly`, `dyckPoly_midpoint_width_ge`, `dyckPoly_minSDecompWidth_midpoint` | `Examples.lean` |
| Definition 20 (Run structure of a word) | `signChangeSet`, `runCountOfPos`, `runCount` | `IMMRank.lean` |
| Theorem 21 (Rank of IMM at general words) | `rank_relMatrix_imm_eq_pow_runCount`, `rank_coeffMatrix_imm`, `rank_relMatrix_immTrimmed_eq_pow_runCount` | `IMMRank.lean` |
| Remark 22 (Optimal `S`-decomposition width of IMM) | `imm_minSDecompWidth_eq_pow_runCount`, `immTrimmed_minSDecompWidth_eq_pow_runCount` | `IMMRank.lean` |

*Note on introductory citations*: Theorem 1 (Raz 2013) and Fact 3 (Kush–Saraf 2022/2023) appear in Section 1 purely as external background motivating the programme; every result proved in the paper itself (including Facts 17 and 19 from Appendix B, which are here proved unconditionally from scratch) is formalized above.

## Upstream Reuse

The formalization directly builds on `Cslib` and `CslibFrontier` carriers without duplicating definitions:
- `Cslib.Circuits.Arithmetic.SPFormula`, `Cslib.Circuits.Formula.leafSize`
- `Cslib.Circuits.Arithmetic.imm`, `immMatrix`, `MvPolynomial.IsSetMultilinear`, `BlockChoice`, `blockMonomial`
- `Cslib.Circuits.Arithmetic.wordPos`, `wordNeg`, `relMatrix`, `relRank`
- `Matrix.exists_eq_mul_rank`, `Matrix.list_prod_ofFn_apply`

## Formalization Notes

During formalization, two minor quantitative details in the source paper required clarification and refinement while preserving all qualitative conclusions (and Corollary 16 verbatim):

1. **Lemma 4 (Relative-rank normalization exponent for `IMM_{n, d}`)**:
   - The rank identity `rank(M_{u₀}(IMM_{n, d})) = n` is exact and holds in both the `n × n`-block model of Eq. (1) (`|X_i| = n²` for every `i`) and the trimmed-endpoint model of Appendix C (`|Y_1| = |Y_d| = n`, `|Y_i| = n²` for interior `i`), as formalized in `imm_contiguous_midpoint_rank` and `rank_relMatrix_immTrimmed_eq_pow_runCount`.
   - When normalizing by `√(|M_{P_{u₀}}| · |M_{N_{u₀}}|)` (Definition 8), the denominator is `n^d` in the `n × n`-block model and `n^(d-1)` in the trimmed-endpoint model, yielding exact relative ranks `n^(1 - d)` (`imm_contiguous_midpoint_relRank`) and `n^(2 - d)` (`immTrimmed_contiguous_midpoint_relRank`), respectively, rather than the `n^(1 - d/2)` written in Lemma 4 (which corresponds to normalizing as though each block had size `n` rather than `n²`).
   - At `d = 4, n = 2`, the witness `lemma4_relrk_exponent_witness` verifies that the true relative ranks are `1/8` and `1/4`, both strictly smaller than (and unequal to) `2^(1 - 4/2) = 1/2`. Thus the qualitative conclusion of Lemma 4 (that `IMM` is exponentially far from full-rank at `u₀`) holds even more strongly.

2. **Theorem 15 (Finite-`d` threshold in the robust barrier)**:
   - As literally stated, Theorem 15 asserts that if `g` is `(α, ρ)`-approximately full-rank and admits an `S`-decomposition of width `w` with `ε d ≤ |S| ≤ (1 - ε) d`, then `w ≥ α · n^(c(ρ, ε) √d)` with no lower bound on `d` in terms of `ρ` and `ε`.
   - For small finite `d`, a hypergeometric variable `Y ~ Hypergeom(d, d/2, |S|)` with even `|S|` places positive mass `Θ(1/√d)` at the exact mean `Y = |S|/2` (where `u_S = 0`), so the tail probability `Pr[|u_S| ≥ γ k √d]` cannot exceed `1 - Pr[Y = |S|/2]` for any `γ > 0`.
   - The compiling witness `theorem15_unguarded_counterexample` exhibits `d = 4, k = 1, n = 2, S = {0, 1}, α = 1, ρ = 2/3, ε = 1/2` and `g = (X_0 · X_1)(X_2 · X_3)`, which is `(1, 2/3)`-approximately full-rank (having `relrk_w(g) = 1` on `4` of the `6` balanced words) and has an `S`-decomposition of width `w = 1`, strictly violating `w ≥ 1 · 2^(c √4)` for every `c > 0`.
   - Adding the mild finite-`d` threshold `32 / (ρ · ε)² ≤ d` repairs Theorem 15 completely with the explicit positive constant `c(ρ, ε) = ρ · ε / (4 √2)` (`robust_barrier`), proved directly via elementary central-binomial hypergeometric anti-concentration (`card_balanced_small_imbalance_le`) without needing Paley–Zygmund. Because Corollary 16 is asymptotic in `d` (with `ρ = d^(-O(1))` and `d` sufficiently large), `programmatic_barrier` and `programmatic_barrier_poly_midpoint` hold unconditionally as stated.

## Build & Verification

```bash
lake build
lake exe module-system Papers.lipics_mfcs_2026_69
lake exe axioms --module Papers.lipics_mfcs_2026_69
lake exe runLinter --no-build
```
