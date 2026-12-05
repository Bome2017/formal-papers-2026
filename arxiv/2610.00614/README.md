# Total Path Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations

Lean 4 formalization of `arXiv:2610.00614v1` (`arXiv:2610.00614`) by Marek Gałązka and Hanna
Wdowicka under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
custom axioms, zero `megatheorem` dependencies, and zero open-conjecture assumptions. Every
probabilistic, martingale, asymptotic, and binary search tree theorem across Sections 2–9 is proved
on canonical measure-theoretic and inductive carriers; for Corollary 3.2's unit-cost word-RAM
generation complexity remark, no machine bit-complexity model is introduced, and its algorithmic
content is formalized functionally via exact `2(n - 1)` uniform integer draw counts, a
single-counter streaming state machine, and exact output-law equivalence (`Sampler.lean`).

## Source & Attribution

- **Title**: *Total Path Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations*
- **Author(s)**: Marek Gałązka and Hanna Wdowicka
- **Copyright**: Copyright © 2026 Marek Gałązka and Hanna Wdowicka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.00614 (`arXiv:2610.00614v1`, `arXiv:2610.00614`); arXiv math.PR (September 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The definitions, constructions, and theorems of `arXiv:2610.00614v1` (Sections 2–9) are organized
in `namespace Papers.arxiv_2610_00614` under standard Lean axioms:

- **Coupled recursive-tree probability model & insertion-depth representation** (`Model.lean`):
  the infinite product probability space `TreeSampleSpace` (`Measure.infinitePi` of independent
  weight-proportional parent laws), vertex depths `vertexDepth`, online pointer traversal
  `traceToRoot`, total path length `totalPathLength`, finite parent-choice prefixes `treePrefix`,
  Proposition 2.1 (Bernoulli sum law, probability generating function, expectation, and variance),
  and Lemma 2.3 (asymptotics and summability of `p_n = n^α / W_n` across `α > -1`, `α = -1`, and
  `α < -1`).
- **Young-age exact generator** (`Sampler.lean`):
  Proposition 3.1 (two-sample ordered-distinct-pair parent rule for `α = 1`) and the rejection-free
  parent-array and streaming generators of Section 3 (`rejectionFreePairEquiv`,
  `generateYoungAgeParents`, `youngAgeStreamStep`, `runYoungAgeStream`). For Corollary 3.2, rather
  than introducing a word-RAM bit-complexity model, the formalization proves that
  `generateYoungAgeParents` consumes `2(n - 1)` independent uniform integer draws to output the
  length-`(n - 1)` parent vector with the exact joint young-age parent distribution, while
  `runYoungAgeStream` iterates the single-counter `youngAgeStreamStep` transition to emit the exact
  joint directed edge stream under `powerTreeMeasure 1`.
- **Expected total path length & first-order / second-order phase transitions** (`Expectation.lean`):
  the quenched conditional root-traversal query cost identity conditioned on the finite `n`-vertex
  tree `treeQuerySigma n`, Theorem 4.1 (exact expectation and asymptotic expansions across `α > -1`,
  `α = -1`, and `α < -1`), Corollary 4.2 (average root-traversal complexity equivalences),
  Proposition 4.3 (second-order expectation asymptotics inside `α < -1` across `-2 < α < -1`,
  `α = -2`, and `α < -2`), and Corollary 4.4 (exact young-age mean `2(n + 1)H_n - 4n`).
- **Weighted-depth martingale & innovation identities** (`Martingale.lean`):
  natural parent-choice filtration `treeFiltration`, Proposition 5.1 (square-integrable martingale
  `M_n = (A_n - 𝔼[A_n]) / W_n = ∑_{j=2}^n p_j ξ_j`), Theorem 5.2 (exact innovation representation
  of `T_n - 𝔼[T_n]` and `Var(T_n)`), and Proposition 5.3 (universal recurrence for `v_n = 𝔼[ξ_n²]`).
- **Linear-scale martingale limit theorem & benchmarks** (`LimitTheorem.lean`):
  Lemma 6.1 (`v_n = O(log n)` and square-summability under `p_n = O(n⁻¹)`), Theorem 6.2 (almost-sure
  and `L²` convergence of `(T_n - 𝔼[T_n]) / n` to a centered nondegenerate limit `Z` with
  `Var(T_n) ~ σ² n²`), Corollary 6.3 (all real power exponents `α ∈ ℝ`), Remark 6.4 (oscillating
  weights `w_n = 1 + (1/2) sin(log n)` with no power-law cumulative-weight asymptotic), and
  Corollary 6.5 (uniform recursive tree `α = 0` with exact variance and asymptotic constant
  `2 - π² / 6`).
- **Pathwise phase transition, summable old-age limit & query costs** (`OldAge.lean`):
  Corollary 6.6 (pathwise and `L²` phase transitions and strong laws), Theorem 7.1 (almost-sure
  finiteness and `L²` integrability of `A_∞ = ∑_{i ≥ 1} i^α D_i` for `α < -1` and convergence
  `T_n / n → 1 + A_∞ / ζ(-α)` almost surely and in `L²`), and Corollary 9.1 (pathwise conditional
  average `TRACE-TO-ROOT` query cost across all three regimes).
- **Young-age exact variance & random binary search tree separation** (`BinarySearchTree.lean`,
  `YoungAge.lean`):
  inductive `BinarySearchTree` built from uniformly random permutations on `Fin n` with proofs in
  standard Lean axioms of its insertion-depth generating function, exact path-length
  expectation `2(n + 1)H_n - 4n`, exact path-length variance, and asymptotic variance
  `(7 - 2π² / 3)n²`; Proposition 8.1 (closed-form young-age innovation variance `v_n` and
  `2H_n - 6 + o(1)` expansion), Theorem 8.2 (exact young-age path-length variance and limiting
  coefficient `8 - 2π² / 3`), and Corollary 8.3 (identical insertion-depth marginals and expected
  total path length alongside unit separation `(Var(T_n) - Var(P_n^BST)) / n² → 1`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Results |
|:--- |:--- |:--- |
| §2 Weighted recursive trees and power weights | `Papers/arxiv-2610.00614/Model.lean` | Coupled tree space, Proposition 2.1, Lemma 2.3 |
| §3 Linear-time generator for the young-age tree | `Papers/arxiv-2610.00614/Model.lean`, `Papers/arxiv-2610.00614/Sampler.lean` | Proposition 3.1, rejection-free & streaming generators (Corollary 3.2) |
| §4 Expected total path length & phase transition | `Papers/arxiv-2610.00614/Expectation.lean` | Conditional query average, Theorem 4.1, Corollary 4.2, Proposition 4.3, Corollary 4.4 |
| §5 Weighted-depth martingales & innovations | `Papers/arxiv-2610.00614/Martingale.lean` | Proposition 5.1, Theorem 5.2, Proposition 5.3 |
| §6 Linear-scale limit theorem & uniform tree | `Papers/arxiv-2610.00614/LimitTheorem.lean`, `Papers/arxiv-2610.00614/OldAge.lean` | Lemma 6.1, Theorem 6.2, Corollary 6.3, Remark 6.4, Corollary 6.5, Corollary 6.6 |
| §7 The summable old-age phase | `Papers/arxiv-2610.00614/OldAge.lean` | Theorem 7.1 |
| §8 Young-age second-order analysis & BST comparison | `Papers/arxiv-2610.00614/BinarySearchTree.lean`, `Papers/arxiv-2610.00614/YoungAge.lean` | Random BST moments & marginals, Proposition 8.1, Theorem 8.2, Corollary 8.3 |
| §9 Root-traversal costs | `Papers/arxiv-2610.00614/Model.lean`, `Papers/arxiv-2610.00614/OldAge.lean` | `traceToRoot`, Corollary 9.1 |

## Formalization Notes

- **Corollary 3.2 (word-RAM generation complexity, `Sampler.lean`)**: Rather than introducing a
  hardware word-RAM or bit-level machine complexity model, the formalization models the
  algorithmic and distributional content functionally: `rejectionFreePairEquiv` provides the
  rejection-free bijection onto ordered distinct pairs, `generateYoungAgeParents` consumes
  `2(n - 1)` independent uniform integer draws into `Vector ℕ (n - 1)`, `runYoungAgeStream`
  iterates the single-counter `YoungAgeStreamState` transition `youngAgeStreamStep` to emit
  `Vector (ℕ × ℕ) (n - 1)` in constant working state, and `map_generateYoungAgeParents_eq` and
  `map_runYoungAgeStream_snd_eq` prove exact joint-law equivalence with `powerTreeMeasure 1`.
