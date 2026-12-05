# An Operator Approach to Register Programs for Catalytic Computing

Lean 4 (`v4.36.0`) formalization of Antoine Vinciguerra's paper *"An Operator Approach to Register Programs for Catalytic Computing"* (`arXiv:2609.18692v1`).

## Source & Attribution

- **Title**: *An Operator Approach to Register Programs for Catalytic Computing*
- **Author(s)**: Antoine Vinciguerra
- **Copyright**: Copyright © 2026 Antoine Vinciguerra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18692 (`arXiv:2609.18692v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All main results of `arXiv:2609.18692v1` (every numbered lemma, proposition, theorem, and corollary except the cited background simulation **Lemma 2.1**, which is bypassed directly by `CatalyticMultiPass`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2609_18692` and re-exported through [`Papers/arxiv_2609_18692.lean`](Papers/arxiv_2609_18692/Umbrella.lean):

| Paper Result | TeX Label | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| **Lemma 2.1** (Catalytic TM simulation; Buhrman et al. 2014) | `lem:register-program-catalytic-simulation` | *(omitted; bypassed directly by `CatalyticMultiPass`)* | `CatalyticStreaming.lean` |
| **Lemma 2.2** (Recycled passive composition) | `recycled-passive-composition` | `recycled_passive_composition_poly`, `recycled_passive_composition` | `RegisterProgram.lean` |
| **Theorem 2.3** (Uniform four-call powering) | `thm:uniform-four-call-power` | `uniform_four_call_power_poly`, `uniform_four_call_power` | `FourCallPower.lean` |
| **Lemma 2.4** (Commuting exponentials) | `exponentials_commutativity` | `exponentials_commutativity` | `Operators.lean` |
| **Proposition 2.5** (BCH for commuting commutator) | `bch_commute` | `bch_commute` | `Operators.lean` |
| **Lemma 2.6** (Exponential of locally nilpotent derivation) | `exp_properties` | `expDerivPoly_mul`, `exp_properties` | `Operators.lean` |
| **Lemma 2.7** (Single-access triangular implementation) | `lem:one-call-implementation` | `one_call_implementation` | `Operators.lean` |
| **Lemma 3.1** (Program product) | `lem:program-product` | `program_product`, `program_product_general` | `LowerBounds.lean` |
| **Theorem 3.2** (1- and 2-call lower bound) | `thm:one-two-calls` | `natDegree_le_one_of_inRPPass_two`, `one_two_calls_bound` | `LowerBounds.lean` |
| **Theorem 3.3** (3-call lower bound) | `thm:three-calls` | `natDegree_le_two_of_inRPPass_three`, `three_calls_bound` | `LowerBounds.lean` |
| **Corollary 3.3.1** (4 calls necessary for cubic+) | `cor:four-calls-necessary` | `four_calls_necessary` | `LowerBounds.lean` |
| **Lemma 3.4** (Vandermonde coefficient bound) | `lem:vandermonde-coefficient-bound` | `vandermonde_coefficient_bound` | `WidthTwo.lean` |
| **Theorem 3.5** (Width-2 exact frontier) | `thm:width-two-frontier` | `width_two_frontier` | `WidthTwo.lean` |
| **Proposition 4.1** (Triangularity of `A, B, D`) | `prop:triangularity` | `prop_triangularity` | `FourDerivations.lean` |
| **Lemma 4.2** (Strang-type identity) | `lem:strang-identity` | `strang_identity` | `FourDerivations.lean` |
| **Lemma 4.3** (Transgression: existence & uniqueness) | `lem:transgression` | `T_map_sol`, `transgression_unique`, `transgression_exists_unique` | `Transgression.lean`, `TransgressionUnique.lean` |
| **Corollary 4.3.1** (Sequential powering) | `cor:four-call-sequential-powering` | `four_call_sequential_powering_poly`, `four_call_sequential_powering` | `SequentialPowering.lean` |
| **Corollary 4.3.2** (Four-call matrix powering) | `cor:catalytic-matrix-powering` | `catalytic_matrix_powering_four_call` | `MatrixLift.lean` |
| **Theorem 5.1** (Streamable commutative powering) | `thm:streamable-commutative-powering` | `streamable_commutative_powering` | `CatalyticStreaming.lean` |
| **Corollary 5.1.1** (Catalytic exact frequency moments) | `cor:catalytic-frequency-moments` | `catalytic_frequency_moments` | `CatalyticStreaming.lean` |
| **Theorem 5.2** (Sequential catalytic matrix powering) | `thm:catalytic-matrix-powering` | `catalytic_matrix_powering_field`, `catalytic_matrix_powering` | `MatrixPowering.lean` |

### Upstream Library Integration

- **Multi-pass streaming & exact frequency moments (`CatalyticStreaming.lean`)**: `Theorem 5.1` (`streamable_commutative_powering`) and `Corollary 5.1.1` (`catalytic_frequency_moments`) directly target upstream `Cslib.Streaming.MultiPass` and `Cslib.Streaming.freqMoment`, showing that the catalytic streaming machines satisfy `Cslib.Streaming.MultiPass.SpaceLE` and compute `Cslib.Streaming.freqMoment D s` exactly while restoring catalytic memory bit-for-bit.

## Module Architecture

1. `FormalIntegration.lean`: Bounded-denominator subring `DenomLe N = ℤ[1 / N!] ⊆ ℚ`, ring homomorphism `denomLeToField` to arbitrary fields of characteristic `0` or `> N`, and algebraic univariate polynomial integration with the formal Leibniz rule.
2. `RegisterProgram.lean`: Executable register programs (`RegInstr`, `RegProg`), passive/clean semantics (`IsPassive`, `CleanlyComputes`, `CleanlyComputesPoly`, `InRPPass`, `DPass`), Cook–Mertz finite-difference two-register powering, and **Lemma 2.2**.
3. `WidthTwo.lean`: Vandermonde bound (**Lemma 3.4**) and exact width-2 degree frontier `D_K^pass(2, t) = t - 1` (**Theorem 3.5**).
4. `Operators.lean`: Formal operator exponentials `expOp`, `expZero`, **Lemma 2.4**, **Proposition 2.5**, locally nilpotent derivations `expDerivPoly`/`expDerivMvPoly`, **Lemma 2.6**, and **Lemma 2.7**.
5. `LowerBounds.lean`: Program-operator correspondence (`progOp`), **Lemma 3.1**, **Theorem 3.2**, **Theorem 3.3**, and **Corollary 3.3.1**.
6. `FourDerivations.lean`: Monic state polynomial `P_a(T; y)`, derivations `B_deriv`, `A_deriv`, `Ahalf_deriv`, `D_deriv`, **Proposition 4.1**, and **Lemma 4.2**.
7. `CenteredCoords.lean`: Centered coordinate change `centeredEquiv`, transformed derivations `A_centered`/`B_centered`, transgression map `T_map`, and integral representation.
8. `TransgressionKernel.lean`, `Transgression.lean`, `TransgressionUniqueAux.lean`, `TransgressionUniqueKernel.lean`, `TransgressionUnique.lean`: Existence, denominator bounds in `DenomLe (2a + 1)`, and full uniqueness (**Lemma 4.3**, including Appendix A).
9. `FourCallPower.lean`: Rational construction `four_call_rat_exists`, transport across `DenomLe (2a + 1)` to arbitrary characteristic `0` or `> 2r - 1` fields, and **Theorem 2.3**.
10. `SequentialPowering.lean`: Exact program inversion (`RegProg.inv`), clean composition (`composeClean`), Cook–Mertz base-`δ` product accumulator, and **Corollary 4.3.1**.
11. `CatalyticStreaming.lean`: `CatalyticMultiPass` model, bit-packing space bounds, **Theorem 5.1**, and **Corollary 5.1.1**.
12. `MatrixProgram.lean`, `MatrixLift.lean`, `MatrixPowering.lean`: Matrix-input register programs (`MatrixRegProg`), non-commutative Cook–Mertz identity (`noncomm_cook_mertz`), monomial-register lifting via `μ_N` (**Corollary 4.3.2**), and sequential catalytic matrix powering (**Theorem 5.2**).

## Formalization Notes

- **Omission of Lemma 2.1 (`lem:register-program-catalytic-simulation`)**: Lemma 2.1 in the source preprint is a cited background Turing-machine simulation lemma from Buhrman et al. (2014, Lemma 15) stated without proof. It is intentionally omitted in this formalization: Section 5.1 (`CatalyticStreaming.lean`) instead formalizes catalytic multi-pass streaming directly via `CatalyticMultiPass` over upstream `Cslib.Streaming.MultiPass`, proving exact bit-packing space bounds (`CatSpaceLE`, `RegSpaceLE`, `spaceLE_toMultiPass`) without passing through a generic catalytic Turing machine simulator.
- **Polynomial vs. pointwise semantics in Lemma 2.2 (`recycled_passive_composition_poly` / `recycled_passive_composition`)**: In `RegisterProgram.lean`, `recycled_passive_composition_poly` establishes the full statement of Lemma 2.2—including the `b_f + t * b_g` basic-instruction bound—over any commutative ring `R` for polynomial register-program semantics (`InRPPassPoly`), while the pointwise specialization `recycled_passive_composition` for `InRPPass` uses `[Infinite K]` to transfer pointwise identities to polynomial semantics and does not separately expose the `basicCount` bound.
- **Constant term in Lemma 3.1 (`program_product`)**: In the source preprint, Lemma 3.1 states `∏_j exp(x D_j) = exp(f(x) ∂_o)` for a passive program cleanly computing `f(x)`, under the paper's standing convention `f(0) = 0` (so the identity at `x = 0` holds, matching the register program acting as the identity when no input is added). We formalize both this exact statement (`program_product`, with `hf0 : f.eval 0 = 0`) and the unrestricted form `program_product_general` showing that in general `∏_j exp(x D_j) = exp((f(x) - f(0)) ∂_o)` and `f(0) ∂_o` comes from the call-free base automorphism. The witness `program_product_nonzero_const_counterexample` in `LowerBounds.lean` verifies concretely that for `f(x) = 1` the call-free program `[.basic 0 (C 1)]` cleanly computes `1` with `0` input calls, so its product of exponentials is `1 ≠ exp(∂_0)`. All lower bounds (**Theorems 3.2–3.3**, **Corollary 3.3.1**) hold unconditionally for arbitrary polynomials `f` (including nonzero constant terms) via shifting by `f(0)`.
- **Exact register count in Corollary 4.3.1 (`four_call_sequential_powering`)**: By explicitly defining program inversion `RegProg.inv` and clean register-preserving composition `composeClean` in `SequentialPowering.lean`, base-`δ` powers `x^{b_i δ^i}` are computed on `r` registers without allocating an extra register per composition step, yielding the exact `r + 1` register count and `≤ 4 * δ * N ^ (log 4 / log δ)` input-call bound stated in Corollary 4.3.1.
- **Uniqueness in Lemma 4.3 (`transgression_exists_unique`)**: The formalization covers both the generic case `a ≥ 3` and the boundary case `a = 2` directly over every characteristic-`0` field `K`, proving existence, membership in `potentialSpace K a`, bounded denominators in `DenomLe (2a + 1)`, and uniqueness of `(Φ, Ψ)` in `T_map Φ Ψ = X^{2a + 1}`.
- **Modulus lower-bound hypothesis `hp` in Theorem 5.1 (`streamable_commutative_powering`)**: In the source preprint, the statement of Theorem 5.1 omits an explicit lower bound on the prime modulus `p`, although its proof invokes the four-call powering program of Theorem 2.3 (requiring `p > 2r - 1`) and the Cook–Mertz finite-difference product accumulator over base `2r - 1` (requiring invertibility of factorials up to `⌊log_{2r-1} N⌋ + 1`). Accordingly, `streamable_commutative_powering` in `CatalyticStreaming.lean` explicitly adds the hypothesis `hp : max (2 * r - 1) (Nat.log (2 * r - 1) N + 1) < p`.
- **Non-commutative Cook–Mertz powering in Theorem 5.2 (`catalytic_matrix_powering`)**: Because `A^{b_i δ^i}` pairwise commute as powers of a single matrix `A` while the catalytic garbage matrix `W` need not commute with `A`, `noncomm_cook_mertz` in `MatrixProgram.lean` proves directly in any non-commutative ring `R` that `∑_{S ⊆ Fin k} (-1)^{k - |S|} (W + ∑_{i ∈ S} A^{e_i})^k = k! · A^{∑_i e_i}` by tracking words in the non-commutative expansion and showing every term containing `W` cancels by inclusion–exclusion.
- **Intended-domain witnesses**: `Papers/arxiv_2609_18692.lean` includes compiling intended-domain non-vacuity checks instantiating the main theorems on concrete fields (`ℚ`, `ZMod 7`), concrete dimensions (`r = 3`, `m = 2`, `N = 5`), and concrete streams (`[0, 1, 0, 2, 0]`).
