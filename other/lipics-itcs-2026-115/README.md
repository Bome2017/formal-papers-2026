# Lower Bounds for Noncommutative Circuits with Low Syntactic Degree (`lipics-itcs-2026-115`)

Lean 4 formalization of the main lower bounds and Section 5 circuit analysis from *Lower Bounds for Noncommutative Circuits with Low Syntactic Degree*, proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Lower Bounds for Noncommutative Circuits with Low Syntactic Degree*
- **Author(s)**: Pratik Shastri
- **Copyright**: Copyright © Pratik Shastri (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2026-115`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.115; LIPIcs ITCS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [Papers/lipics-itcs-2026-115.lean](Papers/lipics_itcs_2026_115/Umbrella.lean) (`Papers.lipics_itcs_2026_115`): Root umbrella module exporting all four submodules, constructive circuit family `palXYCircuit` computing `Pal_{n, d}(X, Y)`, and joint non-vacuity witnesses (`witness_theorem_6`, `witness_corollary_8`, `witness_corollary_10`, `witness_corollary_11`, `witness_osCircuit_2`).
- [SyntacticDegree.lean](Papers/lipics_itcs_2026_115/SyntacticDegree.lean): Syntactic degree (`synDegInterpretation`, `wireSynDeg`, `circuitSyntacticDegrees`, `circuitSyntacticDegree`) over `Cslib.Circuits.arithSignature K`, noncommutative degree upper bounds (`HasDegreeLE`, `hasDegreeLE_trace`, `hasDegreeLE_noncommPolynomial`), and the path-halving distinct-degree bound (`wireSynDeg_le_two_pow_card`, `logb_le_card_sub_one`).
- [PalindromeXY.lean](Papers/lipics_itcs_2026_115/PalindromeXY.lean): Two-alphabet separated palindrome polynomial `palXY`, connection to `Cslib.Circuits.Arithmetic.palindrome` (`lift_sum_elim_palXY`), five-part word decomposition (`partConst`, `partX`, `partY`, `partXY`), `Y`-coefficient extraction (`coeffY`), and `FreeAlgebra` dimension lower bound (`card_le_of_monomials_subset_span`).
- [LowerBound.lean](Papers/lipics_itcs_2026_115/LowerBound.lean): Span-closure induction (`claim_7`), the trade-off lower bound (`theorem_6`), and asymptotic corollaries (`corollary_8` / `theorem_2`, `corollary_10` / `theorem_3`, `corollary_11` / `theorem_4`).
- [OrderedSymmetric.lean](Papers/lipics_itcs_2026_115/OrderedSymmetric.lean): Ordered symmetric polynomials `orderedSymmetric`, generating polynomial identity `coeff_osGenPoly_eq_orderedSymmetric`, noncommutative algebraic DFT/FFT polynomial multiplication, explicit circuit family `osCircuit k`, `O(n log² n)` size bound (`size_osCircuit_le`, `isBigO_size_osCircuit`), exact correctness (`noncommPolynomial_osCircuit`, `noncommPolynomial_osCircuit_eq_orderedSymmetric`), and exact syntactic degree `2 ^ k` (`circuitSyntacticDegree_osCircuit`).

All circuit, signature, program trace, and free algebra foundations reuse upstream `Cslib.Circuits` and `CslibFrontier` declarations (`Circuit`, `Program`, `arithSignature`, `Circuit.noncommPolynomial`, `Circuit.lift_noncommPolynomial`, `FreeAlgebra.coeff`, `FreeAlgebra.IsHomogeneous`, `Cslib.Circuits.Arithmetic.palindrome`).

## Formalized Results

| Paper Result | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Syntactic degree `d(w)`, `D_Ψ` | `wireSynDeg`, `circuitSyntacticDegrees`, `circuitSyntacticDegree` | Syntactic degree of arithmetic circuit wires and distinct degree finset |
| Log distinct-degree bound | `wireSynDeg_le_two_pow_card`, `logb_le_card_sub_one` | Wire of degree `d ≥ 1` induces `log₂ d + 1` distinct positive syntactic degrees |
| Separated palindrome `Pal_{n,d}(X,Y)` | `palXY`, `ComputesPalXY`, `lift_sum_elim_palXY` | Noncommutative two-alphabet palindrome reducing to `Cslib.Circuits.Arithmetic.palindrome` |
| Claim 7 (Section 4) | `claim_7` | All four separated parts of a gate of syntactic degree `≤ l_k` have `Y`-coefficients in `span (ℬ_k)` |
| Theorem 6 (Section 4) | `theorem_6` | `s ≥ (d' - 1) n ^ ((d - 2) / (d' - 1)) - 2 d' + 2` for `n, d ≥ 1` |
| Corollary 8 / Theorem 2 | `corollary_8`, `theorem_2` | Syntactic degree `O(n)` forces circuit size `Ω(n ^ (1 + c))` for some `c > 0` |
| Corollary 10 / Theorem 3 | `corollary_10`, `theorem_3` | `\|D_Ψ\| = o(n log n)` forces circuit size `ω(n log n)` |
| Corollary 11 / Theorem 4 | `corollary_11`, `theorem_4` | Syntactic degree `o(n log n)` forces circuit size `ω(n log n)` |
| Section 5 circuit construction | `osCircuit`, `size_osCircuit_le`, `isBigO_size_osCircuit` | Explicit `O(n log² n)`-size algebraic-FFT circuit computing `{OS_{2^k}^m}_{m=0}^{2^k}` |
| Section 5 correctness & degree | `noncommPolynomial_osCircuit_eq_orderedSymmetric`, `circuitSyntacticDegree_osCircuit` | `osCircuit k` computes every `OS_{2^k}^m` and has syntactic degree `2 ^ k` |
| Joint non-vacuity witnesses | `palXYCircuit`, `witness_theorem_6`, `witness_corollary_8`, `witness_corollary_10`, `witness_corollary_11`, `witness_osCircuit_2` | Explicit circuits inhabiting all theorem hypotheses under standard Lean axioms |

## Formalization Notes

- **External cited result (Theorem 12 / Chatterjee–Hrubeš):** Section 5 recalls Theorem 12 (`[4], Theorem 14`), the `Ω(n²)` lower bound of Chatterjee and Hrubeš for homogeneous circuits computing `OS_n^{⌊n/2⌋}`, strictly as external literature context motivating the separation in Remark 1 and Section 5. Because it is a cited result from prior work (`[4]`) rather than a theorem proved in `lipics-itcs-2026-115`, it is not re-proved here; all original definitions, lower bounds, and Section 5 circuit analyses of the paper (`Claim 7`, `Theorem 6`, `Corollary 8` / `Theorem 2`, `Corollary 10` / `Theorem 3`, `Corollary 11` / `Theorem 4`, and the `osCircuit` size, correctness, and syntactic degree bounds) are formalized unconditionally under standard Lean axioms.
- **Section 5 zero-padding length in FFT convolution:** When multiplying two degree-`2^k` polynomials over the noncommutative ring `FreeAlgebra ℂ (Fin (2 ^ (k + 1)))` in the recursive step `osCircuit (k + 1)`, the product polynomial has degree `2 ^ (k + 1)`. Using transform length `N = 2 ^ (k + 2)` (with zero-padding via `padCircuit`) ensures that the degree of the product is strictly below `N` so cyclic convolution matches exact polynomial multiplication, while keeping the total size `O(n log² n)` (`size_osCircuit_le`) and preserving exact syntactic degree `2 ^ (k + 1)` (`circuitSyntacticDegree_osCircuit`).
- **Constructive non-vacuity witnesses:** The family `n ↦ palXYCircuit ℚ n n` (`size = (3n + 1)n + 1`, syntactic degree `≤ 2n`, computing `Pal_{n, n}(X, Y)` for every `n`) provides non-degenerate intended-domain witnesses in `witness_theorem_6`, `witness_corollary_8`, `witness_corollary_10`, and `witness_corollary_11`, and `witness_osCircuit_2` verifies `osCircuit 2` on `4` variables (`size ≤ 720`, syntactic degree `4`).
