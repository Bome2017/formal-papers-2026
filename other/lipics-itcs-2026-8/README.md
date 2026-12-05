# Intersection Theorems: A Potential Approach to Proof Complexity Lower Bounds

## Source & Attribution

- **Title**: *Intersection Theorems: A Potential Approach to Proof Complexity Lower Bounds*
- **Author(s)**: Yaroslav Alekseev and Nikita Gaevoy
- **Copyright**: Copyright © Yaroslav Alekseev and Nikita Gaevoy (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2026-8`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.8; LIPIcs ITCS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves the main framework and all intersection theorems of *Intersection Theorems: A Potential Approach to Proof Complexity Lower Bounds* unconditionally under standard Lean axioms. All declarations live in `namespace Papers.lipics_itcs_2026_8` and build directly on upstream Cook–Reckhow proof systems (`Cslib.Complexity.ProofSystem`), propositional CNF / pigeonhole formulas (`Cslib.Logic.PL.CNF`), and twin-variable squarefree PCR encodings (`Cslib.Logic.PL.CNF.toPCRPolys`).

## Module Structure & Formalized Results

### 1. Cook–Reckhow Proof System Intersection (`ProofSystemIntersection.lean`)
- **Definition 4 (`PEquivalent`, `interProofSystem`)**: Defines p-equivalence and the intersection proof system `P ⋏ Q` over `Cslib.Complexity.ProofSystem` (using `Cslib.Complexity.ProofSystem.PSimulates`).
- **Universal meet property (`pSimulates_interProofSystem_left`, `pSimulates_interProofSystem_right`, `interProofSystem_pSimulates`)**: Proves `P ⋏ Q` is the greatest lower bound of `P` and `Q` in the p-simulation preorder.

### 2. General Blackboard Proof Systems (`Blackboard.lean`)
- **Definitions 5–16**: `TermSystem`, `TClause`, `Formula`, `Rule`, `RuleSet`, `Derivation`, `Refutation`, `TermRefutation`, `CatRefutation`, `CatTermRefutation`, `IsSoundRule`, `IsStronglySoundRule`, `IsReversible`, `StableUnderWeakening`, `IsWeakening`, `IsWeakeningOfFormula`, `AdmitsEfficientWeakening`, and `withCopy`.
- **Soundness**: `Derivation.sound`, `Derivation.stronglySound`, `Refutation.unsatisfiable`, `CatRefutation.unsatisfiable`.

### 3. Unary Weighted Proof Systems & Catalytic Equivalence (`WeightedSystems.lean`, Appendix A)
- **Definition 32 (`WeightedDerivation`, `WeightedRefutation`, `WeightedTermRefutation`)**: Signed multiset blackboard derivations (`+` and `-` signs) with `Sign Introduction` and `Sign Elimination`.
- **Soundness**: `WeightedRefutation.unsatisfiable`.
- **Lemma 34 (`lemma34_weighted_to_cat`, `lemma34_cat_to_weighted`, `lemma34_weighted_to_cat_terminals`, `lemma34_cat_to_weighted_terminals`)**: Proves `u-wP ≡ CatP` (and `u-wPT ≡ CatPT`) with explicit linear size overhead and exact width preservation.

### 4. General Intersection Theorem (`IntersectionTheorem.lean`, Section 3)
- **Lemmas 22 & 23 (`lemma22_copySimulation`, `lemma23_copySimulation_terminals`)**: Simulates `P = RevP + Copy` inside `RevP` using a catalytic `CatP` refutation (with and without terminals).
- **Theorem 21 (`theorem21_intersection`, `theorem21_intersection_terminals`)**: Proves `P ⋏ CatP ≡ RevP` and `PT ⋏ CatPT ≡ RevPT` (formulated directly over `CatRefutation` / `CatTermRefutation`, and yielding `P ⋏ u-wP ≡ RevP` / `PT ⋏ u-wPT ≡ RevPT` via Lemma 34) for every reversible, strongly sound blackboard proof system admitting efficient weakening, with explicit polynomial size bounds `intersectionPoly` / `intersectionTermPoly` and width preservation.

### 5. Resolution and Parity Resolution (`ResolutionSystems.lean`, Sections 4.1–4.2)
- **Theorem 24 (`theorem24_revRes_intersection`, `theorem25_revResT_intersection`)**: Proves `Res ⋏ u-wRes ≡ RevRes` and `ResT ⋏ u-wResT ≡ RevResT`.
- **Theorem 26 (`theorem26_revResParity_intersection`, `theorem26_revResTParity_intersection`)**: Proves `Res(⊕) ⋏ u-wRes(⊕) ≡ RevRes(⊕)` and `ResT(⊕) ⋏ u-wResT(⊕) ≡ RevResT(⊕)`.
- **Pigeonhole Principle (`catRevRes_pigeonhole_polySize`, `uwResParity_pigeonhole_polySize`)**: Constructs explicit `O(n^5)` `CatRevRes` and `u-wRes(⊕)` refutations of `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`.
- **Corollary 27 (`corollary27_php_resParity_to_revResParity`, `corollary27_php_revResParity_to_resParity`)**: Proves both directions of the polynomial-size equivalence between `Res(⊕)` and `RevRes(⊕)` refutations of `PHP_n^{n+1}`.

### 6. `Res(k)` and Constant-Depth Frege (`ResKAndFrege.lean`, Sections 4.3–4.4)
- **Theorem 28 (`theorem28_revResK_intersection`, `theorem28_revResTK_intersection`)**: Proves `Res(k) ⋏ u-wRes(k) ≡ RevRes(k)` and `ResT(k) ⋏ u-wResT(k) ≡ RevResT(k)` for every `k ≥ 1`.
- **Theorem 29 (`theorem29_frege_intersection`, `theorem29_frege_intersection_terminals`)**: Formalizes bounded-depth Frege formulas (`DepthFormula`), the reversible fragment `RevF_d`, and the general reversibilization of 2-premise Frege rules (`reversibilizeTwoPremise_stronglySound`), proving `F_d ⋏ u-wF_d ≡ RevF_d` and `F_d T ⋏ u-wF_d T ≡ RevF_d T`.
- **Witnesses**: `resK_literal_andIntro_not_stronglySound`, `resK_literal_andIntro_catalytic_refutes_empty`, `frege_literal_reversibilization_unsound`.

### 7. Modular Blackboard Intersections (`OtherIntersections.lean`, Sections 5.2–5.3)
- **Section 5.2 (`section5_rqMinus_intersection`)**: Proves soundness modulo `q` (`ModQTermRefutation.not_satisfiable_rq`) and `RevResT_{R_q^-} ≡ RevResT_{R_q} ⋏ RevRes` for every `q ≥ 2` with explicit `O(q · S^3)` size and `≤ w` width.
- **Section 5.3 (`section5_r2Copy_intersection`)**: Proves soundness modulo `2` (`ModQTermRefutation.not_satisfiable_r2Copy`) and `RevResT_{R_2^Copy} ≡ RevResT_{R_2} ⋏ Res` with explicit `O(S^2)` size and `≤ w` width.
- **Non-vacuity witness (`nonvacuity_otherIntersections_php`)**: Instantiates `RevRes`, `RevResT_{R_q^-}`, and `RevResT_{R_2^Copy}` refutations on `PHP_1^2`.

### 8. Algebraic Proof Systems (`AlgebraicIntersection.lean`, Section 5.1 & Appendix B)
- **Definitions 33, 35, 36 (`USARefutation`, `NSModQRefutation`, `SAQRefutation`)**: Formalizes `uSA`, `NS_q^*`, and `SA_q` over `Cslib.Logic.PL.CNF.toPCRPolys`, together with soundness (`USARefutation.not_satisfiable`, `NSModQRefutation.not_satisfiable`, `SAQRefutation.not_satisfiable`).
- **Theorem 37 (`theorem37_saq_intersection`)**: Proves `NS_q^* ⋏ uSA ≡ SA_q` for every `q ≥ 2` with explicit bilinear unary size bound `≤ 8 * q * (S₁ + 1) * (S₂ + 1)`.
- **Witnesses**: `usa_literal_lhs_junta_refutes_empty`, `nonvacuity_algebraic_contradiction`.

## Formalization Notes

Four minor presentation discrepancies in the source text were identified during formalization; in each case we verify a compiling witness under standard Lean axioms and formalize the mathematically intended statement:

1. **Section 4.3 (`RevRes(k)` cut conclusion and `∧-Introduction`, `paper.md:428–429`)**: The displayed `Cut` rule prints conclusion `A` instead of `C`, and the literal `∧-Introduction` rule `{C ∨ l₁, …, C ∨ l_t} ⊢ {C ∨ (l₁ ∧ … ∧ l_t)}` drops the extra disjunct `C ∨ l₁ ∨ … ∨ l_t`, which fails strong soundness for `t ≥ 2` (when `C = 0` and all `l_i = 0`, the premise has `t` falsified clauses while the conclusion has only `1`) and causes catalytic / unary weighted `RevRes(k)` to refute the satisfiable empty formula. We formalize the binary strongly sound rule `{C ∨ t₁, C ∨ t₂} ↔ {C ∨ (t₁ ∧ t₂), C ∨ t₁ ∨ t₂}` (which suffices for all `k`-conjunctions via iteration) and verify the discrepancy in `Papers.lipics_itcs_2026_8.resK_literal_andIntro_not_stronglySound` and `Papers.lipics_itcs_2026_8.resK_literal_andIntro_catalytic_refutes_empty`.
2. **Section 4.4 (Reversibilization of 2-premise Frege rules, `paper.md:459`)**: The auxiliary formulas are printed as `E_j = {¬C₁ + ¬C₂ - ¬D ≥ j}`, which expresses the falsification condition of the intended auxiliary clause rather than the clause itself; under the literal formula `{C₁, C₂}` and `{D, E₁}` have mismatched falsified-clause counts when `C₁ = C₂ = D = true` (`¬C₁ + ¬C₂ - ¬D = 0`, so `E₁` is false while `C₁, C₂, D` are all true). Using the complementary threshold `E_j = {¬C₁ + ¬C₂ - ¬D < j}` restores exact strong soundness (`Papers.lipics_itcs_2026_8.reversibilizeTwoPremise_stronglySound`), while `Papers.lipics_itcs_2026_8.frege_literal_reversibilization_unsound` witnesses the literal mismatch.
3. **Section 4.2 (Corollary 27 direction, `paper.md:416` vs. `paper.md:70, 418`)**: The displayed statement of Corollary 27 reverses the implication (`RevRes(⊕) → Res(⊕)`) relative to Corollary 2 in the introduction and its own proof (`Res(⊕) → RevRes(⊕)`). We prove both directions unconditionally: `Papers.lipics_itcs_2026_8.corollary27_php_resParity_to_revResParity` (the nontrivial direction via Theorem 26 and the polynomial-size `u-wRes(⊕)` refutation of `PHP_n^{n+1}`) and `Papers.lipics_itcs_2026_8.corollary27_php_revResParity_to_resParity` (the trivial inclusion).
4. **Appendix A / Definition 33 (`uSA` sign of conical junta, `paper.md:557` vs. `paper.md:643`)**: Definition 33 prints `+ J(x)` on the left-hand side (`∑ p_i a_i + … + J(x) = c`), which is trivially satisfied by `p_i = q_j = r_j = 0`, `J = 1`, `c = 1` for the satisfiable empty CNF, whereas the proof of Theorem 37 (`paper.md:643`) uses the standard sign `∑ f_j h_j = c + J(x)`. We formalize `USARefutation` with `= c + J` and record the witness in `Papers.lipics_itcs_2026_8.usa_literal_lhs_junta_refutes_empty`.
