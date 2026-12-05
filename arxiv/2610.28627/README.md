# Matrix Multiplication from Polynomial Packings: A Constructive Proof of $\omega \le 9/4$

Lean 4 formalization of every definition, observation, lemma, claim, theorem, corollary, and remark
of Rafael Pass, *"Matrix Multiplication from Polynomial Packings: A Constructive Proof of
$\omega \le 9/4$"* (`arXiv:2610.28627`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2610_28627` and exported via
`Papers/arxiv_2610_28627.lean`.

## Source & Attribution

- **Title**: *Matrix Multiplication from Polynomial Packings: A Constructive Proof of $\omega \le 9/4$* (PDF metadata title: *Matrix Multiplication from Polynomial Packings: A Constructive and Elementary Proof of $\omega \le 9/4$*)
- **Author(s)**: Rafael Pass
- **Date**: October 30, 2026 (`MM-rewritten-updated.tex`)
- **Copyright**: Copyright © 2026 Rafael Pass (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28627 (`arXiv:2610.28627`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper develops an elementary, constructive framework of *polynomial packings* (PPs) and
*same-left polynomial packings* (SL-PPs) over finite Laurent-monomial supports (`Shape m`,
`SelectedProd`), generalizing the three-for-one degeneration of OpenAI (2026) to a `(c + 2)`-for-`c`
same-left packing modulo a formal variable $\varepsilon$ of `c + 1` full products `Full_{a,b}[p,q,r]`
and one middle product `Mid_{a,b}[p,q,r]` into `c` full products `Full_{a,b+t}[p,q,r]` whenever
`a + 2 b - 1 ≤ c t` (Theorem 3.1). Tensoring the primal packing with its dual and filtering by
balanced words around the binomial mode (Claim 3.3) yields a symmetric same-left packing of paired
shapes `T^d_{a,b} = (Full_{a,b} ⊗ Mid_{a,b})^{⊗ d}` (Lemma 3.2), whose shared left inputs are
separated with factor `< 2` loss via univariate polynomial multiplication (Lemma 3.4).

Combining three role-permuted copies into the three-way symmetric round shape
`Q^d_{a,b} = T^d_{a,b} ⊗ (T^d_{a,b})^{12} ⊗ (T^d_{a,b})^{13}` (Lemma 4.1) and chaining two stages
gives a single round reducing `Q_{L,L}` to `Q_{L',L'}` with controlled degree growth (Lemma 4.2).
Iterating `k` rounds from `Q_{1,1}` (ordinary matrix multiplication), evaluating the residual
sources at scalar cost `eff` (Lemma 2.3), and eliminating $\varepsilon$ by Bini's Lagrange
interpolation argument (Lemma 2.4) constructs a fixed Strassen-style rational bilinear algorithm
for `v × v` matrix multiplication using `r < v^τ` multiplications for any `τ > 9 / 4` (Theorem 4.3,
Corollary 4.4, and the general dual-shape abstraction of Remark 4.5). Clearing denominators to a
fixed positive integer scale $\Delta$ and recursing on `v × v` block arrays with exact division by
$\Delta$ at every level yields both an explicit computable recursive integer matrix multiplication
algorithm and a verified family of exact-division integer arithmetic circuits of size
$O(n^{9/4 + \gamma})$ for every $\gamma > 0$, hence $\omega \le 9/4$ (Theorem 1.1).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2610_28627.lean` | Root umbrella exporting all modules of `Papers.arxiv_2610_28627`. |
| `Papers/arxiv_2610_28627/Shapes.lean` | Laurent-monomial supports, shapes (`fullShape`, `midShape`, `unitShape`), role exchanges (`σ ∈ S_3`), tensor products/powers, selected matrix-polynomial products (`SelectedProd`, Definition 2.1; Definition 2.6), `effort`, `totalEffort`, and `compressionRate` (§2.1, §2.3). |
| `Papers/arxiv_2610_28627/Defs.lean` | Exact and modulo-`ε` polynomial packings (`ExactPolyPacking`, `HasExactPP`, `PolyPackingModEps`, `HasModEpsPP`), same-left packings (`SameLeftWitness`, `ExactSameLeftPolyPacking`, `HasExactSLPP`, `SameLeftPolyPackingModEps`, `HasModEpsSLPP`, Definition 2.2), and rational bilinear algorithms (`HasRationalBilinearAlgo`, `HasMatMulBilinearAlgo`, `HasMatMulBilinearAlgoModEps`) (§2.2). |
| `Papers/arxiv_2610_28627/PackingBridge.lean` | Exact bidirectional equivalences between polynomial packings / same-left packings / rational bilinear algorithms and `Cslib.Tensor.{IsRestriction,IsDegen,IsSLDegen,Rank}`, plus input linearity (Lemma A.1, Appendix A). |
| `Papers/arxiv_2610_28627/BasicOps.lean` | Evaluation of bilinear forms (Lemma 2.3), Bini's conversion from modulo-`ε` to exact bilinear algorithms (Lemma 2.4), elementary operations (Observation 2.5), and composition of packings (Lemma 2.9) (§2.2, §2.4). |
| `Papers/arxiv_2610_28627/Operations.lean` | Tensor-product combination of PPs and SL-PPs with compression-rate multiplicativity and `ε`-degree additivity (Lemma 2.7), role exchanges on PPs and duality on SL-PPs (Lemma 2.8), and variable renaming / isomorphism invariance (Lemma 2.10) (§2.3, §2.4). |
| `Papers/arxiv_2610_28627/Constructions.lean` | The `(c + 2)`-for-`c` primal SL-PP modulo `ε` (Theorem 3.1), balanced-word lower bound `m^{2d} / (d + 1)` (Claim 3.3), and same-left amplification for general dual shapes and `Full`/`Mid` (Lemma 3.2) (§3.1, §3.2). |
| `Papers/arxiv_2610_28627/Conversion.lean` | Converting SL-PPs to standard PPs (Lemma 3.4), round shapes `generalRoundShape` and `roundShape` (Lemma 4.1), a round (Lemma 4.2), general dual shapes (Remark 4.5), from SL-PPs to a fixed identity (Theorem 4.3), and the `τ > 9 / 4` fixed matrix multiplication identity (Corollary 4.4) (§3.3, §4.1, §4.2). |
| `Papers/arxiv_2610_28627/MainTheorem.lean` | Cleared-denominator integer schemes (`ScaledIntBilinearScheme`), computable exact-division block recursion (`mulPow`, `mulMat`, `AllDivisionsExact`, `opsMat`), verified exact-division integer circuits over `Cslib.Circuits` (`ComputesIntMatMulExact`), Theorem 1.1 (`int_matmul_nine_quarters`, `int_matmul_exact_circuits_nine_quarters`, `admissibleExponent_rat_nine_quarters`, `omega_rat_le_nine_quarters`, `admissibleExponent_nine_quarters`, `omega_le_nine_quarters`), and unconditional non-degenerate witnesses (§1, §4.3). |

## Source-to-Lean Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2610_28627`.

| Paper item | Source location (`MM-rewritten-updated.tex`) | Lean declaration(s) |
| --- | --- | --- |
| Theorem 1.1 (`thm:main`) | L93, L1530 | `int_matmul_nine_quarters`, `int_matmul_exact_circuits_nine_quarters`, `admissibleExponent_rat_nine_quarters`, `omega_rat_le_nine_quarters`, `admissibleExponent_nine_quarters`, `omega_le_nine_quarters` |
| Definition 2.1 (Selected matrix-polynomial product) | L647 | `Shape`, `SelectedProd`, `SelectedProd.eval`, `Shape.roleExchange`, `SelectedProd.roleExchange`, `fullShape`, `midShape`, `matMulProd`, `Shape.effort`, `SelectedProd.effort` |
| Definition 2.2 (Polynomial packings, SL-PPs, compression rate) | L751 | `ExactPolyPacking`, `HasExactPP`, `PolyPackingModEps`, `HasModEpsPP`, `SameLeftWitness`, `ExactSameLeftPolyPacking`, `HasExactSLPP`, `SameLeftPolyPackingModEps`, `HasModEpsSLPP`, `totalEffort`, `compressionRate`, `HasRationalBilinearAlgo`, `HasMatMulBilinearAlgo`, `HasMatMulBilinearAlgoModEps` |
| Lemma 2.3 (`lem:evaluation`, Evaluation of bilinear forms) | L812 | `hasRationalBilinearAlgo_effort` |
| Lemma 2.4 (`lem:bini`, Bini's conversion) | L830 | `bini_approx_to_exact`, `one_le_of_hasMatMulBilinearAlgo` |
| Observation 2.5 (`obs:elementary`, Elementary operations) | L870 | `HasExactPP.padSource`, `HasModEpsPP.padSource`, `HasExactPP.deleteTargets`, `HasModEpsPP.deleteTargets`, `HasExactPP.addUnusedSources`, `HasModEpsPP.addUnusedSources`, `HasExactPP.repeat`, `HasModEpsPP.repeat`, `compressionRate_repeatFamily` |
| Definition 2.6 (`def:tensor`, Tensor product) | L903 | `Shape.tprod`, `Shape.tpow`, `SelectedProd.tprod`, `tprodFamily` |
| Lemma 2.7 (`lem:combine`, Combining polynomial packings) | L921 | `HasExactPP.tprod`, `HasModEpsPP.tprod`, `PolyPackingModEps.tprod_with_deg`, `HasExactSLPP.tprod`, `HasModEpsSLPP.tprod`, `SameLeftPolyPackingModEps.tprod_with_deg`, `compressionRate_tprodFamily` |
| Lemma 2.8 (`lem:role-exchanges`, Role exchanges) | L963 | `HasExactPP.roleExchange`, `HasModEpsPP.roleExchange`, `compressionRate_roleExchange`, `HasExactSLPP.dual`, `HasModEpsSLPP.dual` |
| Lemma 2.9 (`lem:composition`, Composition) | L1009 | `HasExactPP.comp`, `HasModEpsPP.comp`, `compressionRate_comp` |
| Lemma 2.10 (`lem:isomorphism`, Renaming of variables) | L1029 | `Shape.Iso`, `SelectedProd.Iso`, `HasExactPP.congr_iso`, `HasModEpsPP.congr_iso`, `compressionRate_congr_iso`, `HasExactSLPP.rename`, `HasModEpsSLPP.rename` |
| Theorem 3.1 (`lem:primal`, The primal packing) | L1068 | `primalTargetFamily`, `primalSourceFamily`, `primalTargetFamily_counts`, `primal_packing` |
| Lemma 3.2 (`lem:sl`, Same-left amplification) | L1120 | `pairedShape`, `effort_pairedShape`, `same_left_amplification_exact`, `same_left_amplification_modEps`, `generalPairedShape`, `same_left_amplification_general_exact`, `same_left_amplification_general_modEps` |
| Claim 3.3 (`lem:count-words`, Balanced word counting) | L1153 | `balancedWords`, `balanced_word_count_ge_nat`, `balanced_word_count_ge` |
| Lemma 3.4 (`lem:sl-to-pp`, From SL-PP to PP) | L1185 | `sl_to_pp`, `compressionRate_sl_to_pp` |
| Lemma 4.1 (`lem:round-shape`, The round shape) | L1302 | `roundShape`, `roundShape_iso_comm`, `effort_roundShape`, `roundShape_one_one`, `roundShape_one_one_eval`, `hasExactPP_matMulProd_unitShape`, `generalRoundShape`, `generalRoundShape_iso_comm`, `effort_generalRoundShape`, `generalRoundShape_unitShape` |
| Lemma 4.2 (`lem:round`, A round) | L1358 | `round_packing_exact`, `round_packing_modEps`, `compressionRate_round_packing`, `general_round_packing_exact`, `general_round_packing_modEps` |
| Theorem 4.3 (`thm:packing-identity`, From SL-PPs to a fixed identity) | L1428 | `packing_identity` |
| Corollary 4.4 (`thm:identity`, A fixed matrix multiplication identity) | L1506 | `fixed_matmul_identity`, `fixed_matmul_identity_cslib` |
| Section 4.3 (Integer arithmetic block recursion) | L1524 | `ScaledIntBilinearScheme`, `ScaledIntBilinearScheme.ofHasMatMulBilinearAlgo`, `ScaledIntBilinearScheme.block_spec`, `ScaledIntBilinearScheme.denom_dvd_block`, `ScaledIntBilinearScheme.mulPow`, `ScaledIntBilinearScheme.mulMat`, `ScaledIntBilinearScheme.mulMat_eq`, `ScaledIntBilinearScheme.allDivisionsExact_mulPow`, `ScaledIntBilinearScheme.opsMat_bound`, `ScaledIntBilinearScheme.exists_exact_int_circuits` |
| Remark 4.5 (Other products and their duals) | L1562 | `general_dual_shapes_identity` |
| Lemma A.1 (`lem:input-linearity`, Linearity in the inputs) | Appendix A | `ExactPolyPacking.output_linear`, `ExactSameLeftPolyPacking.output_linear`, `PolyPackingModEps.output_and_err_linear`, `SameLeftPolyPackingModEps.output_and_err_linear` |

## Upstream `Cslib` and `CslibFrontier` Reuse

This formalization establishes exact bidirectional equivalences between Pass's Laurent-polynomial
packing definitions (`HasExactPP`, `HasModEpsPP`, `HasExactSLPP`, `HasModEpsSLPP`,
`HasMatMulBilinearAlgo`) and the bilinear-tensor framework of `CslibFrontier`, reusing:

- `Cslib.Tensor` (`Tensor`, `mm`, `unit`, `dsum`, `slSum`, `swap12`, `swap23`, `tprod`, `tpow`,
  `reindex`, `incl`, `restrict`, `IsRestriction`, `Rank`, `rank_mm`, `IsDegen`,
  `IsDegen.exists_rank_tpow`, `isRestriction_mm_pow_tpow`, `IsSLDegen`, `full`, `mid`, `rank_full`,
  `rank_mid`, `primalTargets`, `isSLDegen_primal`, `IsSLDegen.separate`, `exists_rank_mm_lt_rpow`);
- `Cslib.Circuits` (`Signature`, `Interpretation`, `Wire`, `Line`, `Program`, `Program.append`,
  `Circuit`, `Circuit.eval`, `Circuit.size`) and
  `Cslib.Circuits.Arithmetic.MatrixMultiplication` (`entry`, `matrixInputs`, `ComputesMatMul`,
  `AdmissibleExponent`, `omega`, `admissibleExponent_of_rank`, `omega_le_of_admissibleExponent`,
  `admissibleExponent_nine_quarters`, `omega_le_nine_quarters`).

## Formalization Notes

Every compiled definition, observation, lemma, claim, theorem, corollary, and remark in
`MM-rewritten-updated.tex` is formalized without any source errors or
refuted claims. In Section 4.3 (`MM-rewritten-updated.tex:1530–1551`), Theorem 1.1 is formalized in
three complementary forms: (1) an explicit computable recursive integer function
`ScaledIntBilinearScheme.mulMat` accompanied by unconditional correctness (`mulMat_eq`), recursive
zero-remainder exact-divisibility certification (`allDivisionsExact_mulPow`), and an explicit
$O(n^{9/4 + \gamma})$ integer operation bound (`int_matmul_nine_quarters`); (2) a machine-checked
family of `Cslib.Circuits.Circuit intExactArithSignature` circuits evaluated strictly in `Option ℤ`
(where any non-exact division fails to `none`) of gate count $\le C_0 n^{9/4 + \gamma}$ with every
internal gate certified integer-valued (`int_matmul_exact_circuits_nine_quarters`); and (3)
admissibility of every $\tau > 9/4$ and the exponent bound $\omega \le 9/4$ in
`Cslib.Circuits.Arithmetic.MatrixMultiplication` over $\mathbb{Q}$ and every characteristic-zero
field (`admissibleExponent_rat_nine_quarters`, `omega_rat_le_nine_quarters`,
`admissibleExponent_nine_quarters`, `omega_le_nine_quarters`).
