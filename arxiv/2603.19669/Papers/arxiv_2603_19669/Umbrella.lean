module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19669.CyclicPrimePowerSpectrum
public import Papers.arxiv_2603_19669.CyclicTwoPower
public import Papers.arxiv_2603_19669.ElemAbelianPGroup
public import Papers.arxiv_2603_19669.ErrataCounterexamples
public import Papers.arxiv_2603_19669.MixedEvenGeneral
public import Papers.arxiv_2603_19669.MixedEvenSpectrum
public import Papers.arxiv_2603_19669.OddCompositeGeneral

/-!
# Structural and Spectral Properties of Prime Order Element Graphs of Finite Abelian Groups

Root export module for the Lean 4 formalization of `arXiv:2603.19669` (`arXiv:2603.19669v1`,
2026-03-20): Tapa Manna, Supriyo Dutta, and Baby Bhattacharya, *Structural and Spectral Properties
of Prime Order Element Graph of Finite Abelian Groups* (`POE_GROUP_WISE.tex`).

All definitions, structural decompositions, spectral theorems, figure checks, and repaired errata
counterexamples are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2603_19669`.

## Submodule guide

- `Defs`: `poeGraph`, `poeAddGraph`, `IsPEdge`/`IsAddPEdge`, CRT and group-isomorphism bridges,
  invariant-factor FTFGAG, repaired coprime/prime-power element-order `lcm` lemmas, commuting
  diagonalizable matrix eigenvalues, fiber/component spectral tools, and `ZMod` order counting.
- `ElemAbelianPGroup` (Section 3): degrees, join-cocktail-party isomorphism, arbitrary-group
  isomorphism transport (Introduction item 4), and full real adjacency spectrum of
  `\Gamma(\mathbb{Z}_p^{(n)})` and `\Gamma(\mathbb{Z}_p)` with Figure 1.
- `CyclicPrimePower` & `CyclicPrimePowerSpectrum` (Section 4): distance, order-invariance,
  bipartite `kppMinusMatching` / `SimpleGraph.crownGraph` structure theorem (`2 ≤ n`), full
  spectrum of `\Gamma(\mathbb{Z}_{p^n})`, and Figure 2 (`ZMod 25`).
- `CyclicTwoPower` (Section 5): `(2^{n-1} - 1)K_2 ⊔ 2K_1` decomposition and spectrum of
  `\Gamma(\mathbb{Z}_{2^n})` (`2 ≤ n`), the `n = 1` (`\Gamma(\mathbb{Z}_2) ≃g K_2`) boundary
  case, and Figure 3 (`ZMod 4`, `ZMod 8`).
- `ProdTwoPower` (Section 6): component structure and exhaustive component partition of
  `\Gamma(\prod_i \mathbb{Z}_{2^{n_i}})` (`2 ≤ k`, with repaired element-order and
  component-count exponents) and Figure 4 (`ZMod 2 × ZMod 8`).
- `MixedEven`, `MixedEvenStructure`, `MixedEvenK2`, `MixedEvenQuotient`, `MixedEvenSubspaces`,
  `MixedEvenSpectrum`, `MixedEvenGeneralComponents`, `MixedEvenGeneralHigher`, `MixedEvenGeneral`
  (Section 7): `k = 2` and general-`k` decompositions (both `2 ≤ n₁` and `n₁ = 1`), equitable
  partitions and full spectrum of `\Gamma(\mathbb{Z}_{2p_2})`, Figure 5 (`ZMod 36`), and
  `ZMod 120` checks.
- `OddComposite`, `OddCompositeK2`, `OddCompositeK2Structure`, `OddCompositeGeneral` (Section 8):
  `k = 2` and general-`k` decompositions of `\Gamma(\mathbb{Z}_{p_1^{n_1} \cdots p_k^{n_k}})`,
  connected `n_i = 1` boundary cases, and Figure 6 (`ZMod 45`).
- `ErrataCounterexamples`: compiling counterexamples on canonical group carriers for the six
  source statement discrepancies documented in `Papers/arxiv_2603_19669/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_19669

end Papers.arxiv_2603_19669
