# Power monoids and their arithmetic: a survey

- **Author**: Salvatore Tringali
- **arXiv**: [arXiv:2602.15754](https://arxiv.org/abs/2602.15754) (`arXiv:2602.15754v3`)
- **Lean root module**: `Papers.arxiv_2602_15754` (`namespace Papers.arxiv_2602_15754`)
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

1. **Proposition 4.10 (sharpness at $|A| = 2$)**:
   - **Formalized statement**: Proposition 4.10 of `arXiv:2602.15754v3` states that if $H$ is a Dedekind-finite monoid, then every $\mid$-irreducible element $A \in \mathcal{P}_{\mathrm{fin},\times}(H)$ with at least three elements is an atom; formalized directly in `Papers.arxiv_2602_15754.restrictedFinPowerMonoid_irreducible_of_isPreorderIrreducible_of_three_le_ncard` (`Papers/arxiv_2602_15754/PowerMonoidIrreducibles.lean`).
   - **Supplementary sharpness example**: To illustrate that the hypothesis $|A| \ge 3$ is sharp, the formalization also includes an $|A| = 2$ example on $H = S_2$ (`Equiv.Perm (Fin 2)`): the set $A = \{1, (0\,1)\} \in \mathcal{P}_{\mathrm{fin},\times}(S_2)$ is $\mid$-irreducible, satisfies $A^2 = A$, and is not an atom (`Papers.arxiv_2602_15754.permFin2_pairUnit_isPreorderIrreducible_and_not_irreducible` in `Papers/arxiv_2602_15754/PowerMonoidIrreducibles.lean`).

## Source & Attribution

- **Title**: *Power monoids and their arithmetic: a survey*
- **Creator**: Salvatore Tringali
- **Copyright**: Copyright (c) 2026 the author(s)
- **Source**: <https://arxiv.org/abs/2602.15754> (`arXiv:2602.15754v3`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer & Adaptation Notice**: The original work is licensed under CC BY 4.0 and provided without warranties (see the CC BY 4.0 legal code). This Lean 4 formalization is an adaptation translating the mathematical definitions, statements, and proofs into Lean 4. No endorsement by the original author is implied.

## Scope

All proved theorems, propositions, lemmas, and corollaries in Sections 1–5 of `arXiv:2602.15754v3` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (`sec_01.tex`)**: Power semigroups $\mathcal{P}(S)$, finitary power semigroups $\mathcal{P}_{\mathrm{fin}}(S)$, reduced power monoids $\mathcal{P}_1(M)$, reduced finitary power monoids $\mathcal{P}_{\mathrm{fin},1}(M)$, restricted finitary power monoids $\mathcal{P}_{\mathrm{fin},\times}(M)$, canonical monoid embeddings, and the Tamura–Shafer and Bienvenu–Geroldinger isomorphism questions (`TamuraShaferLargeIsoProblem`, `TamuraShaferFinitaryIsoProblem`, `ReducedPowerMonoidIsoProblem`).
- **Section 2 (`sec_02.tex`)**: Unit-cancellativity, strong unit-cancellativity, acyclicity, torsion and torsion-freeness, breakability, and linear orderability.
- **Section 3 (`sec_03.tex`)**: Two-sided divisibility preorder $\mid_M$, unit-divisors, non-unit-divisors $M^\sharp$, divisor-closed submonoids, $\mid_M$-irreducibles, quarks, atoms, factorizations over the free semigroup, factorization equivalence, minimal factorizations, length sets, systems of lengths, systems of minimal lengths, factorization classes (`UF`, `FF`, `HF`, `BF`, `UmF`, `FmF`, `HmF`, `BmF`, and their atomic variants), `ACCP` on principal two-sided ideals, Proposition 3.1, and Proposition 3.2.
- **Section 4 (`sec_04.tex`)**: Containment and cardinality inequalities, Dedekind-finiteness, ACCP, factorability, divisor-closedness (Theorem 4.1), structural arithmetic (Theorem 4.2(i)–(iv)), cancellativity characterizations (Proposition 4.3), Kemperman's inequality and Propositions 4.4–4.6, Theorem 4.7(i)–(ii), Corollary 4.8, Lemma 4.9, Proposition 4.10 (with supplementary $|A| = 2$ sharpness example; see `## Formalization Notes`), Propositions 4.11–4.12, Corollary 4.13, Theorem 4.14, Theorem 4.15, Corollary 4.16, Theorem 4.17, Theorem 4.18, and Theorem 4.19(i)–(ii).
- **Section 5 (`sec_05.tex`)**: Open conjectures and questions (`Conjecture5_1`, `Conjecture5_1_Nat`, `ReinhartFullElasticity`, `CharacterizationProblemLengths`, `CharacterizationProblemMinimalLengths`, `UnimodalityConjecture`, `UnimodalityConjecture_Nat`) formalized as `Prop` predicates, together with the proved structural implications and bounds (`conjecture5_1_of_conjecture5_1_nat`, `minimalLength_le_ncard_sub_one`, `Ici_two_subset_unionOfLengthSets_of_not_isTorsionMonoid`).

## Module Map

| Source section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Sections 1–2 (`sec_01.tex`, `sec_02.tex`) | `Papers.arxiv_2602_15754.MonoidProperties` | `RestrictedFinPowerMonoid`, canonical embeddings, `IsUnitCancellative`, `IsStronglyUnitCancellative`, `IsAcyclicMonoid`, `IsTorsionFreeMonoid`, `IsTorsionMonoid`, `IsBreakableSemigroup`, `IsLinearlyOrderableMonoid` |
| Section 3 (`sec_03.tex`) | `Papers.arxiv_2602_15754.FactorizationTheory` | `TwoSidedDvd`, `nonUnitDivisors`, `IsPreorderIrreducible`, `IsQuark`, Proposition 3.1 (`isQuark_of_irreducible`), `factorizations`, `minimalFactorizations`, `systemOfLengths`, `systemOfMinimalLengths` |
| Section 3 (`sec_03.tex`) | `Papers.arxiv_2602_15754.FactorizationClasses` | `Submonoid.IsDivisorClosed`, Proposition 3.2, `IsUFMonoid`, `IsFFMonoid`, `IsHFMonoid`, `IsBFMonoid`, `IsUmFMonoid`, `IsFmFMonoid`, `IsHmFMonoid`, `IsBmFMonoid`, `IsACCPTwoSidedMonoid` |
| Sections 4.1–4.2 (`sec_04.tex`) | `Papers.arxiv_2602_15754.PowerMonoidArithmetic` | Cardinality/containment bounds, Theorem 4.1, Theorem 4.2(i)–(iv), Proposition 4.3 (`cancellativity_tfae`) |
| Sections 4.2–4.3 (`sec_04.tex`) | `Papers.arxiv_2602_15754.PowerMonoidOrderAndQuarks` | Kemperman's inequality (`kemperman_ncard_mul`), Proposition 4.4, Proposition 4.5, Proposition 4.6 |
| Section 4.3 (`sec_04.tex`) | `Papers.arxiv_2602_15754.PowerMonoidIrreducibles` | Theorem 4.7(i)–(ii), Corollary 4.8, Lemma 4.9, Proposition 4.10 (with $|A|=2$ sharpness example), Propositions 4.11–4.12, Corollary 4.13 |
| Section 4.4 (`sec_04.tex`) | `Papers.arxiv_2602_15754.MinimalFactorizationsHelpers` | Short-word and two-element minimal factorization lemmas |
| Section 4.4 (`sec_04.tex`) | `Papers.arxiv_2602_15754.MinimalFactorizations` | Theorem 4.19(i) (`reducedFinPowerMonoid_isAtomicUmFMonoid_iff`), Theorem 4.19(ii) (`reducedFinPowerMonoid_isAtomicHmFMonoid_iff`) |
| Section 4.4 (`sec_04.tex`) | `Papers.arxiv_2602_15754.CommutativeUmF` | Theorem 4.18 (`reducedFinPowerMonoid_isUmFMonoid_iff_of_commMonoid`) |
| Section 4.4 (`sec_04.tex`) | `Papers.arxiv_2602_15754.LengthSystems` | Theorem 4.14 (`reducedFinPowerMonoid_systemOfLengths_eq_restricted`), Theorem 4.15 (`bf_iff_ff_iff_torsionFree_tfae`), Corollary 4.16 (`uf_iff_hf_iff_subsingleton_tfae`), Theorem 4.17 (`reducedFinPowerMonoid_isFmFMonoid_and_isBmFMonoid`) |
| Sections 1 & 5 (`sec_01.tex`, `sec_05.tex`) | `Papers.arxiv_2602_15754.OpenProblems` | Section 1 isomorphism problems; Section 5 conjectures/questions and proved bounds (`conjecture5_1_of_conjecture5_1_nat`, `minimalLength_le_ncard_sub_one`, `Ici_two_subset_unionOfLengthSets_of_not_isTorsionMonoid`) |
