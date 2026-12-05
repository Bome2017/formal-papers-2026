# A Matrix-Based Polyalphabetic Algorithm for Information Encoding and Decoding Using Number Sequences

Lean 4 formalization of Muhammet Karagöz and Nihal Özgür, *A Matrix-Based Polyalphabetic Algorithm for Information Encoding and Decoding Using Number Sequences* (`arXiv:2606.24936v1`).

## Source & Attribution

- **Title**: *A Matrix-Based Polyalphabetic Algorithm for Information Encoding and Decoding Using Number Sequences*
- **Author(s)**: Muhammet Karagöz, Nihal Özgür
- **Copyright**: Copyright © 2026 Muhammet Karagöz, Nihal Özgür (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24936 (`arXiv:2606.24936v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, sequence identities, Diophantine common-term characterizations, modular collision-free prime criteria, FLLJ-POLY block encryption and determinant-cofactor decryption algorithms, Worked Example 2.1 verifications, and cryptanalytic metric properties in `arXiv:2606.24936v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical C/C++ execution-time benchmarks (Section 3.4) and corpus-specific floating-point table averages (Section 3.1–3.5) are experimental measurements rather than mathematical theorems and are not formalized.

## Module Map

- [`Papers/arxiv_2606_24936.lean`](Papers/arxiv_2606_24936/): Root umbrella module re-exporting the formalization.
- [`Papers/arxiv_2606_24936/Sequences.lean`](Papers/arxiv_2606_24936/Sequences.lean): Section 1 definitions of the Leonardo (`leonardo`) and Jacobsthal (`jacobsthal`) sequences alongside Mathlib's `Nat.fib` and `PaperLib`'s `Nat.lucas`, linear relations `(1.5)`–`(1.8)`, closed forms, the Leonardo Cassini identity `(1.9)`, and the $3 \times 3$ Leonardo $Q$-matrix (`leonardoQ`), its determinant $-1$, the explicit power formula for $2 Q^n$ ($n \ge 2$), and invertibility of $Q^n \bmod P$.
- [`Papers/arxiv_2606_24936/SequenceIntersections.lean`](Papers/arxiv_2606_24936/SequenceIntersections.lean): Section 2.1 common-term theorems (`leonardo_ne_fib`, `leonardo_ne_lucas`, `leonardo_eq_jacobsthal_iff`, `fib_eq_jacobsthal_iff`, `lucas_eq_jacobsthal_iff`) and Corollary 2.1 (`sequences_pairwise_distinct`), proving pairwise distinctness of $\mathcal{L}_k, L_m, F_n, J_r$ for $k \ge 5$, $m \ge 6$, $n \ge 5$, and $r \ge 7$.
- [`Papers/arxiv_2606_24936/Cipher.lean`](Papers/arxiv_2606_24936/Cipher.lean): Section 2.2 discriminant-like product $\Delta$, collision-free prime criterion (`IsCollisionFreePrime`, Definition 2.1), finiteness of forbidden primes $\mathcal{F}$, existence of infinitely many admissible primes, inverse modular reduction $\rho_P^{-1}$, position-dependent selector $\sigma = (v^2 + i + j) \bmod 3$, quadratic non-autonomous key schedule $(a_0, \ldots, a_{k-1})$, $3 \times 3$ block encryption/decryption, determinant-and-cofactor hidden entry recovery, and the end-to-end round-trip theorem `flljPolyDecode_encode`.
- [`Papers/arxiv_2606_24936/WorkedExample.lean`](Papers/arxiv_2606_24936/WorkedExample.lean): Injectivity and pairwise disjointness of the 30-symbol character tables and shifted Lucas separators from Corollary 2.1, together with full verification of Worked Example 2.1 ($P = 10159$, $6 \times 6$ plaintext, $(s, p) = (7, 47)$, block keys $(24, 9, 28, 7)$, determinants $(7735, 4898, 557, 10058)$, hidden entry recovery, and round-trip decoding).
- [`Papers/arxiv_2606_24936/Cryptanalysis.lean`](Papers/arxiv_2606_24936/Cryptanalysis.lean): Section 3 Index of Coincidence (`indexOfCoincidence`), Pearson's $\chi^2$ goodness-of-fit statistic (`pearsonChiSq`), Shannon entropy (`shannonEntropy`) and its bounds $0 \le H \le \log_2 c$, 14-bit binary encoding and Hamming distance decomposition (`hammingDist_ciphertextBits_eq_sum`), and the effective key-space upper bound `logb_card_effectiveKeySpace_le`.
