# Formalization of "The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three"

Lean 4 (`v4.36.0`) formalization of **arXiv:2601.04072** (*"The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three"* by Mohit Gurumukhani, Daniel Kleber, Ramamohan Paturi, Christopher Rosin, Michael Saks, and Navid Talebanfard). All definitions, extremal constructions, Turán optimality proofs, simultaneous branching upper bounds, deterministic local enumeration algorithm, and monotone $\Sigma_3^3$ circuit complexity bounds are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three*
- **Author(s)**: Mohit Gurumukhani, Daniel Kleber, Ramamohan Paturi, Christopher Rosin, Michael Saks, Navid Talebanfard
- **Copyright**: Copyright © 2026 Mohit Gurumukhani, Daniel Kleber, Ramamohan Paturi, Christopher Rosin, Michael Saks, Navid Talebanfard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04072 (`arXiv:2601.04072`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results Formalized

All declarations live in `namespace Papers.arxiv_2601_04072`, exported via `Papers/arxiv_2601_04072.lean`, building on `Mathlib`, `Cslib.Logic.PL.CNF`, `Cslib.Algorithms.Lean.TimeM`, and `CslibFrontier.Foundations.Data.BitString.Threshold` (`Cslib.threshold`, `Cslib.majority`).

| Source Reference | Lean Declaration | Summary |
| :--- | :--- | :--- |
| Theorem `thm:main` (`Introduction/intro.tex:39-42`) | `thm_main` | Deterministic `TimeM`-instrumented `Enum^+(3, ⌊n/2⌋)` in time `≤ 9(n+1)^5 · 6^{n/4}`, matching monotone $\Sigma_3^3$ lower/upper bounds for `Cslib.majority n`, asymptotic limit `log(Size_3^{+3}(Maj_n))/n → log(2 / 6^{1/4})`, and `1.277 < 2 / 6^{1/4} < 1.278`. |
| CCC'24 Theorem (`Introduction/intro.tex:24-31`) | `sigma3_threshold_lower_bound_of_localEnumerator`, `solveKSAT`, `solveKSAT_sound`, `solveKSAT_complete`, `solveKSAT_time_le` | General local enumeration `LocalEnumerator k bound` implies $\Sigma_3^k$ lower bounds for `Cslib.threshold n t` and a deterministic $k$-SAT solver running in `∑_{t ≤ n/2} (2 · bound n t + 1)` ticks. |
| Fact 1 & Fact 2 (`Introduction/circuits.tex:15-24`) | `monotoneSigma3_threshold_lower_bound`, `monotoneSigma3_threshold_upper_bound` | Top-down lower bound `n.choose t / Θ(n, t, k)` and greedy permutation-cover upper bound `n · n.choose t / Θ(n, t, k) + 1` for monotone $\Sigma_3^k$ circuits computing `Cslib.threshold n t`. |
| Theorem (`Constructions/cons0a.tex:305-319`) | `phiMax_zero_lower_bound_theorem`, `cliqueCNF_isExtremal`, `allClausesOfSize_isExtremal`, `disjointCliques_isExtremal` | Exact values and matching lower-bound constructions for `Φ_0(s, t)` (with `2 ≤ t` boundary clarification noted below). |
| Appendix A (`appendix.tex`) | `turan53_isExtremal`, `turan63_isExtremal` | Exact optimality `Θ(5, 2, 3) = 7` and `Θ(6, 3, 3) = 14`. |
| Theorem `thm:upperbounds` (`UpperBounds/upperbounds.tex:22-167`) | `thm_upperbounds`, `numTransversals_le_phiBound` | Simultaneous inductive upper bounds `Φ_i(s, t) ≤ phiBound i s t` across all six formula classes `i ∈ {0, 1, 2o, 2d, 3, 4}` for `s ≤ 3t`. |
| Corollary (`UpperBounds/upperbounds.tex:171-173`) | `cor_maxTransversals_half`, `cor_maxTransversals_majority` | `Θ(n, ⌊n/2⌋, 3) ≤ 6^{n/4}` and `Θ(n, ⌈n/2⌉, 3) ≤ 2 · 6^{n/4}` for all `n : ℕ`. |
| Algorithm (`UpperBounds/upperbounds.tex:255`) | `enumMonotone3CNF`, `enumMonotone3CNFList`, `mem_enumMonotone3CNFList_iff`, `enumMonotone3CNFList_nodup`, `enumMonotone3CNFList_half_time_le` | Computable deterministic `TimeM`-instrumented local enumerator matching all six branching/promotion selectors. |
| Joint witnesses | `witness_turan63_exact`, `witness_blocksOfFour_eight_exact` | Unconditional non-degenerate exact witnesses at `(n, t) = (6, 3)` and `(8, 4)`. |

## Module Structure

- `Papers/arxiv_2601_04072/Defs.lean`: `MonotoneCNF`, transversals, thresholds, restrictions, subsumption elimination, disjoint sums, `maxTransversals`, configurations, and bridges to `Cslib.Logic.PL.CNF` and `Cslib.threshold`/`Cslib.majority`.
- `Papers/arxiv_2601_04072/Branching.lean`: `FormulaType`, `InFamily`, `phiMax`, `phiCoeff`, `phiBound`, `phiRatio`, `BranchSpec`, and computable search primitives.
- `Papers/arxiv_2601_04072/Constructions.lean`: uniformization, clique/Turán constructions (`turan53`, `turan63`), and `Φ_0` lower bounds.
- `Papers/arxiv_2601_04072/TuranOptimality.lean`: Appendix A optimality of `turan53` and `turan63`.
- `Papers/arxiv_2601_04072/UpperBoundPhi0Cases.lean`, `UpperBoundPhi2dCases.lean`, `UpperBoundPhi2oCases.lean`, `UpperBoundPhi3Cases.lean`, `UpperBoundPhi3IsoCases.lean`: branching certificates for all case tables across types `0`, `2d`, `2o`, `3`.
- `Papers/arxiv_2601_04072/UpperBoundPhi01.lean`, `UpperBoundPhi2d.lean`, `UpperBoundPhi2o.lean`, `UpperBoundPhi3.lean`, `UpperBoundPhi4.lean`: computable selectors and soundness proofs for all six types.
- `Papers/arxiv_2601_04072/Circuits.lean`: monotone $\Sigma_3^k$ circuit lower/upper bounds and the CCC'24 local-enumeration reductions.
- `Papers/arxiv_2601_04072/MainUpperBounds.lean`: unified selector, simultaneous induction (`thm_upperbounds`, `cor_maxTransversals_half`), and `enumMonotone3CNF` / `enumMonotone3CNFList`.
- `Papers/arxiv_2601_04072/MainResults.lean`: `thm_main`, asymptotic logarithmic limits, numeric bracket, and exact witnesses.

## Formalization Notes

Two minor boundary-case side conditions in `arXiv:2601.04072` are refined with compiling counterexamples and sharp repairs under standard Lean axioms; all downstream results hold verbatim.

1. **Uniformization boundary (`Introduction/graphs.tex:71-73`, `arXiv:2601.04072`)**: The uniformization remark states that replacing every clause of size `< k` in a `t`-threshold monotone `k`-CNF on `n` variables by all its `k`-element supersets preserves the `t`-transversals whenever `t ≤ n - k + 1`. At the boundary `t = n - k + 1` (for instance `n = 4, k = 3, t = 2`), padding a 2-clause to 3-clauses can admit additional `t`-transversals (`Papers.arxiv_2601_04072.counterexample_uniform_same_transversals`). Tightening the hypothesis by one to `t ≤ n - k` makes transversal-preserving uniformization hold in full generality (`Papers.arxiv_2601_04072.exists_uniform_same_transversals_of_le_sub`).
2. **Base case `(s, t) = (1, 1)` of the `Φ_0` lower bound (`Constructions/cons0a.tex:235, 292, 316`, `arXiv:2601.04072`)**: The odd-`s` lower-bound branch for `1 ≤ s ≤ t` gives `(7 / 9) · (2 / 3)^{(s - 1)/2} · 3^t` via a construction containing the 5-variable component `𝕋_5^3` (which requires `t ≥ 2`). At `(s, t) = (1, 1)` (corresponding to `n = 3t - s = 2`), `Φ_0(1, 1) = Θ(2, 1, 3) = 2 < 7 / 3 = (7 / 9) · 3^1`, witnessed by `Papers.arxiv_2601_04072.counterexample_phi0_lower_bound_one_one`. Adding the side condition `2 ≤ t` on `1 ≤ s ≤ t` yields the sharp theorem `Papers.arxiv_2601_04072.phiMax_zero_lower_bound_theorem`.
