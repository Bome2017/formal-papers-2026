# Debate is Efficient with Your Time (`arXiv:2602.08630`)

## Source & Attribution

- **Title**: *Debate is efficient with your time*
- **Author(s)**: Jonah Brown-Cohen, Geoffrey Irving, Simon C. Marshall, Ilan Newman, Georgios Piliouras, Mario Szegedy
- **Copyright**: Copyright © 2026 Jonah Brown-Cohen, Geoffrey Irving, Simon C. Marshall, Ilan Newman, Georgios Piliouras, Mario Szegedy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.08630 (`arXiv:2602.08630`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package provides a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all compiled definitions, lemmas, theorems, and corollaries in *Debate is efficient with your time* (`arXiv:2602.08630`, `main.tex`). All declarations live in `namespace Papers.arxiv_2602_08630` and build directly on canonical upstream carriers from `Mathlib`, `Cslib`, and `CslibFrontier` (`Cslib.Circuits.Circuit`, `Cslib.Circuits.Boolean.signature`, `Cslib.DecisionTree`, `Cslib.RandomizedDecisionTree`, `Cslib.Complexity.PSPACE`, `Cslib.Complexity.NP`, `Cslib.Complexity.Alternation`, and `Convexity.StdSimplex`).

## Modules

- `Papers/arxiv_2602_08630.lean` — Top-level umbrella re-exporting all five submodules.
- `Papers/arxiv_2602_08630/Defs.lean` — Alternating two-prover deterministic debate systems, valid transcripts, Debate Query Complexity (`dqc`), equivalence with `Cslib.Complexity.Alternation`, coordinate dependence, `PSPACEPoly`, `LogDQC`, and randomized verifiers (`IsRandomizedVerifier`).
- `Papers/arxiv_2602_08630/BasicBounds.lean` — Transcript compression (Lemma 3) and the deterministic logarithmic query lower bound (Corollary 4, Remark 2, and Remark 4).
- `Papers/arxiv_2602_08630/CircuitBounds.lean` — De Morgan circuit depth upper bound (Theorem 5) together with basis-scope counterexamples, the Cross-Examination Lemma (Lemma 8), the circuit size upper bound (Theorem 6), and circuit lower-bound corollaries (Corollary 7).
- `Papers/arxiv_2602_08630/PSPACE.lean` — Equivalence `PSPACE/poly = LogDQC` (Lemma 10, Lemma 11, Theorem 9) and non-vacuity witness.
- `Papers/arxiv_2602_08630/Randomized.lean` — Randomized verifier lower bound (Theorem 13), carry-save linear-size De Morgan popcount/threshold and decision-tree synthesis, weighted majority-vote derandomization on `StdSimplex ℝ`, the randomized-to-deterministic DQC bound (Theorem 14, `main.tex:746-751`), and joint-hypothesis non-vacuity witness.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2602_08630` | Summary |
| :--- | :--- | :--- |
| Intro Theorem (`main.tex:119-121`) | `mem_pspacePoly_iff_mem_logDQC`, `pspacePoly_eq_logDQC` | `PSPACEPoly encBits = LogDQC` |
| Definition 1 (Debate Query Complexity, `main.tex:173-177`) | `dqc`, `dqc_le_of_valid`, `exists_validDebate_depth_eq_dqc` | Debate Query Complexity of a Boolean function `f` |
| Definition 2 (Valid transcript / valid debate system, `main.tex:180-189`) | `ValidDebateSystem`, `IsValidDebate`, `IsValidTranscriptOn`, `IsValidTranscript` | Valid `(k, ℓ)`-debate systems and valid transcripts |
| Lemma 3 (`main.tex:237-240`) | `exists_validDebate_rounds_le_two_pow_sub_one`, `exists_validDebate_rounds_le_two_pow` | Any valid `(k, ℓ)`-debate compresses to `k' ≤ 2 ^ ℓ - 1 ≤ 2 ^ ℓ` rounds |
| Corollary 4 (`main.tex:301-304`) | `lt_two_pow_dqc_of_dependsOnAll`, `logb_lt_dqc_of_dependsOnAll`, `logb_le_dqc_of_dependsOnAll` | If `f` depends on all `n` bits, then `n < 2 ^ dqc f` and `log₂ n ≤ dqc f` |
| Theorem 5 (`main.tex:316-321`) | `dqc_le_depth_add_one` (with counterexamples `unbounded_basis_depth_counterexample`, `fanIn3_basis_depth_counterexample`) | `dqc f ≤ c.depth + 1` for any De Morgan circuit `c` computing `f` |
| Theorem 6 (`main.tex:348-350`) | `dqc_le_clog_size_add_three`, `dqc_le_logb_size_add_three_of_pow2` | `dqc f ≤ Nat.clog 2 c.size + 3` (`≤ log₂ c.size + 3` when `c.size = 2 ^ r`) |
| Corollary 7 (`main.tex:367-384`) | `four_mul_lt_complexity_of_dqc_ge`, `eight_mul_le_size_of_isPow2_of_dqc_ge`, `eight_mul_lt_complexity_of_dqc_ge_add_seven`, `exists_np_circuit_lower_bound_of_dqc_lower_bound` | Circuit-size lower bounds (`> 4 * n`, `≥ 8 * n` for power-of-2 sizes, or `> 8 * n` from `log₂ n + 7`) from DQC lower bounds for `NP` languages |
| Lemma 8 (`main.tex:395-403`) | `dqc_le_clog_size_add_three_of_verifier`, `dqc_le_clog_size_add_three_of_debate`, `dqc_le_logb_size_add_three_of_debate_pow2` | Cross-examination compresses any debate verifier of circuit size `m` to `dqc f ≤ Nat.clog 2 m + 3` |
| Theorem 9 (`main.tex:459-461`) | `mem_pspacePoly_iff_mem_logDQC`, `pspacePoly_eq_logDQC` | `PSPACEPoly encBits = LogDQC` |
| Lemma 10 (`main.tex:470-472`) | `mem_logDQC_of_mem_pspacePoly` | `PSPACEPoly encBits ⊆ LogDQC` |
| Lemma 11 (`main.tex:495-497`) | `mem_pspacePoly_of_mem_logDQC` | `LogDQC ⊆ PSPACEPoly encBits` |
| Definition 12 (randomised verifier, `main.tex:636-640`) | `IsRandomizedVerifier` | Randomized decision-tree verifier with error `≤ ε` on all valid `(x, tr)` pairs |
| Theorem 13 (`main.tex:651-655`) | `card_le_three_mul_two_pow_sub_one_of_randomizedVerifier`, `logb_sub_three_le_depth_of_randomizedVerifier` | If `f` depends on all `n` bits and `T` has error `≤ 1 / 3`, then `n ≤ 3 * (2 ^ T.depth - 1)` and `log₂ n - 3 ≤ T.depth` |
| Theorem 14 (`main.tex:746-751`) | `dqc_lt_add_logb_add_ten_of_randomizedVerifier`, `dqc_lt_add_logb_add_ten_of_depth_le` | For any randomized verifier `T` with error `≤ 1 / 3` (`0 < 2 * k + n`), `dqc f < T.depth + log₂ (2 * k + n) + 10` |
| Non-vacuity witnesses | `parity2_nonvacuity_witness`, `parityLang_nonvacuity_witness` | Non-degenerate joint-hypothesis witnesses on 2-bit XOR and the `n`-bit parity language |

## Modeling & Conventions

- **Section 3 power-of-2 convention (`main.tex:310`)**: To avoid ceiling operators, Section 3 assumes circuit sizes are powers of 2. We prove both the general ceiling forms using `Nat.clog 2 c.size` (with `four_mul_lt_complexity_of_dqc_ge` and `eight_mul_lt_complexity_of_dqc_ge_add_seven`) and the exact power-of-2 specializations (`dqc_le_logb_size_add_three_of_pow2`, `dqc_le_logb_size_add_three_of_debate_pow2`, `eight_mul_le_size_of_isPow2_of_dqc_ge`).
- **Compressed round variable in Lemma 3 (`main.tex:238-239`)**: The displayed statement writes *"a (possibly different) valid $(k',\ell)$-debate for $f$ in which $k \leq 2^{\ell}$"*, where the proof (`main.tex:241-297`) bounds the compressed round count $k'$ by $2^\ell - 1 \le 2^\ell$. Both `exists_validDebate_rounds_le_two_pow_sub_one` and `exists_validDebate_rounds_le_two_pow` formalize this bound on $k'$.
- **Randomized verifier query depth in Theorem 14 (`main.tex:746-751`)**: While the displayed statement of Theorem 14 writes *"suppose that the randomised query complexity of $f$ is $q$"*, the paper's proof (`main.tex:753-764`) applies Newman's theorem and cross-examination to a randomized decision-tree verifier of query depth $q$ for the valid $(k, \ell)$-debate system `D`. Matching the paper's proof, `dqc_lt_add_logb_add_ten_of_randomizedVerifier` and `dqc_lt_add_logb_add_ten_of_depth_le` formalize `q` as the query depth bound (`T.depth ≤ q`) of a randomized verifier `T` for `D` rather than the standalone randomized query complexity of `f`.

## Formalization Notes

- **Basis scope in Theorem 5 (`main.tex:316`, `arXiv:2602.08630`)**: While the introduction to Section 3 (`main.tex:310`) specifies fan-in-2 AND/OR circuits, the statement of Theorem 5 (`main.tex:316-320`) reads *"Let $C_f$ be a circuit for $f$ over any basis. Then $DQC(f) \leq depth(C_f) + 1$."* Without restricting to a fan-in-2 De Morgan basis, the literal bound does not hold:
  - `Papers.arxiv_2602_08630.unbounded_basis_depth_counterexample` constructs the 4-input conjunction over the unbounded fan-in Boolean basis `Cslib.Circuits.Boolean.Unbounded.signature`, which has `c.depth = 1` while `dqc f ≥ 3 > c.depth + 1`.
  - `Papers.arxiv_2602_08630.fanIn3_basis_depth_counterexample` constructs the 9-input conjunction over the bounded fan-in-3 signature `Papers.arxiv_2602_08630.ternaryAndSig`, which has `c.depth = 2` while `dqc f ≥ 4 > c.depth + 1`.
  - Over the fan-in-2 De Morgan basis (`Cslib.Circuits.Boolean.signature`) fixed at `main.tex:310`, `Papers.arxiv_2602_08630.dqc_le_depth_add_one` proves `dqc f ≤ c.depth + 1` unconditionally (without requiring the circuit to be leveled or alternating).
