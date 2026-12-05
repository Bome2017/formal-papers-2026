# Solving Square-Submatrix Equation Systems (`arXiv:2608.13408`)

Lean 4 formalization of *Solving Square-Submatrix Equation Systems* by Lorenzo Carfagna and
Giovanni Manzini (`arXiv:2608.13408`). All definitions, algorithms, lemmas, theorems, examples,
and corollaries from the compiled source paper are formalized under
`namespace Papers.arxiv_2608_13408` with zero `sorry`s and standard Lean axioms only.

## Source & Attribution

- **Title**: *Solving Square-Submatrix Equation Systems*
- **Author(s)**: Lorenzo Carfagna, Giovanni Manzini
- **Copyright**: Copyright © 2026 Lorenzo Carfagna, Giovanni Manzini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13408 (`arXiv:2608.13408`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

- `Papers/arxiv_2608_13408.lean` — Top-level umbrella re-exporting all six submodules.
- `Papers/arxiv_2608_13408/Defs.lean` — Untyped and typed SSES (Definitions 1–4), position graph
  `G_{pos}(E)`, generic solution `Φ(E)`, system equivalence `E₁ ≡ E₂`, `k`-special and `k`-short
  predicates, type-acyclicity via `Cslib.Multigraph.IsAcyclic`, anchor-relative sub-square
  geometry `TypedEquation.subSquare`, and Example 1 (Figure 1).
- `Papers/arxiv_2608_13408/SpecialDigits.lean` — Base-16 `k`-special coordinate properties,
  Fact 11a (`|𝕊_k^n| ≤ (15/16)^k n`), Lemma 1 (`|E| < 4 (15/16)^{2k} m n`), and Lemma 7
  (`findSpecialShiftM` in `O(k)` time).
- `Papers/arxiv_2608_13408/MSFReduce.lean` — Maximum spanning forest reduction across the four
  anchor-corner types using `Cslib.Multigraph.msf`: Lemma 6 (`lemma:MSF`) and Lemma 2 (`Reduce`).
- `Papers/arxiv_2608_13408/Splitting.lean` — Uniform 4-corner 2D square-splitting subroutines in
  `Cslib.Algorithms.Lean.TimeM`: Lemma 8 (`SpecialSplit`) and Lemma 9 (`SimpleSplit`).
- `Papers/arxiv_2608_13408/ShortenAndSolve.lean` — Algorithm 1 (`Shorten`), Lemma 3, Theorem 1
  (`solveSSESM`), and linear-time Word-RAM connected components on `G_{pos}(E'')` via
  `Cslib.Algorithms.WordRAM.DFS.sccCode`.
- `Papers/arxiv_2608_13408/MacroSchemes.lean` — Section 4 SSES representations and `s(A)`, square
  bidirectional macro schemes and `b_□(A)`, Lemma 4, Lemma 5 (sharp theorem under `[Nontrivial α]`
  plus singleton-alphabet counterexample), Corollary 1 (optimal decompression), Figure 1
  (`s(exampleMatrix) = 10`), and an unconditional non-degenerate joint-hypothesis witness.

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_13408.*`) | Module |
|---|---|---|
| Square bidirectional macro scheme, `f`, Eq. (1), `b_□(A)` (lines 110–120) | `MacroPhrase`, `MacroScheme`, `MacroScheme.follow`, `MacroScheme.IsValid`, `bsqMeasure` | `MacroSchemes.lean` |
| Definition 1: SSES, solution, `G_{pos}(E)`, `Φ(E)` (lines 130–138) | `Equation`, `IsSolution`, `posGraph`, `genericSolution`, `isSolution_iff_exists_remap`, `card_image_genericSolution` | `Defs.lean` |
| Example 1 & Figure 1 (lines 139–149) | `exampleSystem`, `exampleMatrix`, `exampleSystem_edge_card`, `exampleSystem_component_card` | `Defs.lean` |
| Theorem 1 (`theorem: main`, lines 201–203, 447–452) | `solveSSESM`, `theorem_main`, `compMatrix_eq_iff_genericSolution_eq`, `isSolution_iff_exists_remap_compMatrix` | `ShortenAndSolve.lean` |
| Definition 2: Typed equations, equation graph `G_{eq}(E)`, `G^t_{eq}(E)`, type-acyclicity (lines 206–219, 287) | `TypedEquation`, `typedEnds`, `typeSlice`, `IsTypeAcyclic` | `Defs.lean` |
| Definition 3 (`def:kspecial`): `k`-special integers & `𝕊_k^n` (lines 248–252) | `IsKSpecial`, `specialSet` | `Defs.lean` |
| Fact 11a: `\|𝕊_k^n\| ≤ (15/16)^k n` (line 251) | `card_specialSet_le_nat`, `card_specialSet_le` | `SpecialDigits.lean` |
| Definition 4 (`def:d1`): `k`-short & `k`-special equations (lines 274–277) | `IsKShort`, `IsKSpecialEq`, `SysIsKShort`, `SysIsKSpecial` | `Defs.lean` |
| System equivalence `E₁ ≡ E₂` (line 286) | `Equiv`, `TypedEquiv`, `equiv_iff_genericSolution_eq`, `equiv_iff_isSolution_iff` | `Defs.lean` |
| Lemma 1 (`fact:type-a`, lines 289–291) | `card_lt_of_isKSpecial_of_isTypeAcyclic` | `SpecialDigits.lean` |
| Lemma 2 (`lemma:reduce`, lines 321–330) | `reduce`, `lemma_reduce` | `MSFReduce.lean` |
| Algorithm 1 (`alg:shorten`, lines 389–407) | `shortenFuel`, `shortenM` | `ShortenAndSolve.lean` |
| Lemma 3 (`lemma:shorten`, lines 409–430) | `lemma_shorten` | `ShortenAndSolve.lean` |
| Definition 5: SSES representation & `s(A)` (lines 460–463) | `CharAssignment`, `SSESRepr`, `SSESRepr.HasUniqueSolution`, `ssesMeasure` | `MacroSchemes.lean` |
| Figure 1 SSES size `s(A) = 10` (line 465) | `exampleSSESRepr`, `exampleMatrix_ssesMeasure` | `MacroSchemes.lean` |
| Lemma 4 (`lemma:reduction`, lines 468–475) | `macroToSSESM`, `lemma_reduction` | `MacroSchemes.lean` |
| Lemma 5: `s(A) ≤ b_□(A) ≤ 2 s(A)` (lines 481–490) | `ssesMeasure_le_bsqMeasure`, `bsqMeasure_le_two_mul_ssesMeasure`, `lemma_s_le_bsq_le_two_s`, `counterexample_bsq_le_two_s_singleton` | `MacroSchemes.lean` |
| Corollary 1: optimal macro-scheme decompression (lines 499–501) | `decompressMacroM`, `corollary_decompress` | `MacroSchemes.lean` |
| Lemma 6 (`lemma:MSF`, lines 516–525) | `IsMaxSpanningForestForType`, `lemma_MSF` | `MSFReduce.lean` |
| Lemma 7 (`lemma:l1`, lines 538–567) | `findSpecialShiftM`, `lemma_l1_a`, `lemma_l1_b`, `lemma_l1_c` | `SpecialDigits.lean` |
| Lemma 8 (`lemma:specialsplit`, lines 572–618) | `specialSplitEqM`, `specialSplitM`, `lemma_specialsplit` | `Splitting.lean` |
| Lemma 9 (`lemma:simplesplit`, lines 640–687) | `simpleSplitEqM`, `simpleSplitM`, `lemma_simplesplit` | `Splitting.lean` |

## Upstream Reuse & Complexity Accounting

- **Graph & MSF foundations**: `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected` for
  `G_{pos}(E)` and connected components; `CslibFrontier.Foundations.Combinatorics.Multigraph` and
  `CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest` (`Cslib.Multigraph.msf`,
  `IsAcyclic`, `IsSpanningForest`, `Joins`, `exists_bottleneck`) for type-acyclicity and `Reduce`.
- **Algorithmic cost model (`WorkCost`)**: Elementary splitting, shift-search, and reduction
  bookkeeping steps are tracked in `Cslib.Algorithms.Lean.TimeM ℕ` and lifted into
  `Cslib.Algorithms.Lean.TimeM WorkCost`, where `WorkCost = { splitSteps : ℕ; msfEdges : ℕ }`
  records both elementary non-MSF steps (`splitSteps`) and the exact total number of edges
  `∑ t : Fin 4, |E_t| = |E|` passed to the four type-`t` MSF computations across all `Reduce`
  invocations (`msfEdges`). In the paper (`main.tex:328`), linear-time MSF computation on integer
  weights in `{1, …, min(m, n)}` is delegated to Fredman–Willard (1994); separating `msfEdges`
  certifies unconditionally that the total MSF input size across all recursion depths is
  `O(|E| + m n)` (specifically `≤ |E| + 78516 * m * n`), matching the `O(|E| + m n)` total bound
  under any linear-time MSF routine.
- **Word-RAM connected components**: The final connected-component labeling of `G_{pos}(E'')` in
  Theorem 1 and Corollary 1 is wired directly to `Cslib.Algorithms.WordRAM.DFS.sccCode` and
  `Cslib.Algorithms.WordRAM.DFS.sccCode_spec` on the symmetric CSR graph `posGraphCSR` of
  `G_{pos}(E'')` (which has `m * n` vertices and `≤ 32 * m * n` directed arcs), certifying an
  actual Word-RAM execution bound of `≤ 256 * (33 * m * n + 1)` instructions whenever the word
  width `w` satisfies `Cslib.WordRAM.Fits w G.wordBound`.

## Formalization Notes

- **Singleton-alphabet boundary in Lemma 5 (`main.tex:481–482`, `arXiv:2608.13408`)**:
  Lemma 5 states that for every matrix `A`, `s(A) ≤ b_□(A) ≤ 2 s(A)`. While the lower bound
  `s(A) ≤ b_□(A)` holds unconditionally (`Papers.arxiv_2608_13408.ssesMeasure_le_bsqMeasure`),
  the upper bound `b_□(A) ≤ 2 s(A)` requires the alphabet to have at least two symbols
  (`[Nontrivial α]`). Over a singleton alphabet `α = Fin 1`, the `1 × 1` matrix `A = (0)` is
  uniquely determined by the empty SSES representation `(∅, ∅)` (since `Matrix (Fin 1) (Fin 1)
  (Fin 1)` is subsingleton), giving `s(A) = 0`, whereas every valid macro scheme must contain at
  least one explicit symbol by Equation (1), giving `b_□(A) = 1 > 2 * 0`. We formalize both the
  unconditional counterexample (`Papers.arxiv_2608_13408.counterexample_bsq_le_two_s_singleton`,
  proved under standard Lean axioms) and the sharp theorem under `[Nontrivial α]`
  (`Papers.arxiv_2608_13408.bsqMeasure_le_two_mul_ssesMeasure`,
  `Papers.arxiv_2608_13408.lemma_s_le_bsq_le_two_s`).
