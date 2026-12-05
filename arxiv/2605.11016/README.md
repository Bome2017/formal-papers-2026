# Counting Anticommuting Pauli Pairs in Linear Time (`arXiv:2605.11016`)

A Lean 4 formalization of Hyunho Cha and Jungwoo Lee,
*Counting anticommuting Pauli pairs in linear time* (`arXiv:2605.11016`), proved unconditionally
under standard Lean axioms.

## Source & Attribution

- **Title**: *Counting anticommuting Pauli pairs in linear time*
- **Author(s)**: Hyunho Cha, Jungwoo Lee
- **Copyright**: Copyright © 2026 Hyunho Cha, Jungwoo Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11016 (`arXiv:2605.11016`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Layout

All declarations live in `namespace Papers.arxiv_2605_11016`, re-exported via
`Papers/arxiv_2605_11016.lean`:

- **`Papers/arxiv_2605_11016/Pauli.lean`** (Sections 2–3): Single-qubit Pauli matrices reusing
  `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`, multi-qubit tensor
  products (`tensorMatrix`) proved equivalent to iterated Mathlib Kronecker products, support,
  weight, conflict sets, Lemma 1 (`lem:conflict-sign`), the binary symplectic equivalence, unordered
  anticommutation counting `A(P⁽¹⁾, ..., P⁽ᵐ⁾)`, and a `Cslib.Algorithms.Lean.TimeM`-instrumented
  two-pointer sparse conflict counter.
- **`Papers/arxiv_2605_11016/LocalityZeta.lean`** (Sections 4–5): Labeled Pauli patterns
  (`PauliPattern`), pattern-count multisets and executable dictionaries (`PatternDict`),
  conflicting assignments `ℒ_P(A)`, executable procedures `Insert`, `AntiCountAgainstPrevious`,
  `CountAllAnticommutingPairs`, and certification with witness, together with full correctness
  proofs (Lemmas 2–3, Theorems 4–5, Corollary 6).
- **`Papers/arxiv_2605_11016/Complexity.lean`** (Section 6.1–6.5): `TimeM`-instrumented running
  time and space bounds (Lemmas 7–8, Theorem 9, Corollary 10) under both linear `O(r)` and
  unit-floor `O(r + 1)` key-length cost models as well as probabilistic expected time over
  arbitrary seed distributions `PMF Ω` and `Asymptotics.IsBigO`.
- **`Papers/arxiv_2605_11016/Optimality.lean`** (Sections 6.6–7): Sparse-input query lower bounds
  and fixed-`k` optimality via `Cslib.FreeM`, `PMF`, and `Asymptotics.IsTheta` (Corollary 11),
  together with full verification of the Section 7 worked example and non-vacuity witnesses.

## Statement Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2605_11016.*`) |
| :--- | :--- |
| Section 2.1 Tensor product law (`L107-111`) | `tensorMatrix_mul`, `tensorMatrix_succ_reindex` |
| Section 2.2 Pauli identities (`L129-141`) | `PauliLetter.toMatrix_mul_self`, `PauliLetter.toMatrix_mul_comm` |
| Lemma 1 (`lem:conflict-sign`, `L173-180`) | `PauliString.toMatrix_mul_comm`, `PauliString.commute_toMatrix_iff`, `PauliString.anticommute_toMatrix_iff` |
| Section 2.4 Symplectic form (`L183-199`) | `PauliLetter.toSymplectic`, `PauliString.anticommute_iff_symplecticInner_eq_one` |
| Section 3 Problem formulation (`L200-216`) | `PauliString.anticommCount_eq_card_sym2`, `PauliString.anticommCount_eq_zero_iff_allCommute` |
| Lemma 2 (`lem:FG-meaning`, `L324-330`) | `conflictPatternSumG_eq_card_conflict_supset` |
| Lemma 3 (`lem:zeta-identity`, `L342-348`) | `sum_powerset_neg_two_pow` |
| Theorem 4 (`thm:query-value`, `L358-367`) | `antiCountQueryG_eq_card_anticommute`, `antiCountAgainstPrevious_eq_card_anticommute` |
| Theorem 5 (`thm:count-return`, `L407-415`) | `countAllAnticommutingPairs_eq_anticommCount` |
| Corollary 6 (`L431-433`) | `certifyWithWitness_eq_none_iff`, `certifyWithWitness_eq_some_spec`, `certifyAllCommute_eq_true_iff` |
| Lemma 7 (`lem:insertion_cost`, `L439-442`) | `insertUpdateCount_eq_two_pow`, `insertKeyLengthSum_eq`, `insertStringM_time_le_linear`, `insertStringM_time_le_affine`, `insertExpectedTime_le`, `card_keys_after_inserts_le` |
| Lemma 8 (`lem:query-cost`, `L456-459`) | `queryLookupCount_eq_three_pow`, `queryKeyLengthSum_eq`, `antiCountAgainstPreviousM_time_le_linear`, `antiCountAgainstPreviousM_time_le_affine`, `queryExpectedTime_le` |
| Theorem 9 (Total complexity, `L472-482`) | `totalCountTime_le_linear`, `totalCountTime_le_affine`, `totalCountTime_le_kLocal`, `totalCountExpectedTime_le_kLocal`, `totalDictKeyLengthSpace_le`, `totalDictTotalSpace_le_kLocal` |
| Corollary 10 (`L496-498`) | `certifyWithWitnessM_correct_and_time_le`, `certifyWithWitnessExpectedTime_le_kLocal` |
| Corollary 11 (`L500-502`) | `sparseInput_counting_query_lower_bound`, `sparseInput_certification_query_lower_bound`, `sparseInput_lasVegas_expected_lower_bound`, `localityZeta_optimal_up_to_k_constant`, `kLocal_time_isTheta_linear` |
| Section 7 Worked example (`L506-526`) | `section7_example_verified`, `commuting_witness_verified` |

## Upstream Libraries Used

- **`CslibFrontier`**: `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, `Cslib.Quantum.pauliZ`
  (and their Hermiticity, involution, unitarity, and anticommutation theorems).
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (step-cost monad), `Cslib.FreeM` (query-complexity
  free monad for sparse-input lower bounds).
- **`Mathlib`**: `Matrix.kronecker`, `Matrix.unitaryGroup`, `Sym2`, `ZMod 2`, `Multiset`,
  `Finset.powerset`, `PMF` (probabilistic expected time), and `Asymptotics.IsBigO` / `IsTheta`.
