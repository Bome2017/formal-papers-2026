# Formalization of `arXiv:2603.11309v2`

Formalization in Lean 4 (`v4.36.0`, `module` system) of Alexa Gopaulsingh,
*When are Two Subgroups Independent?*
(`When_are_Two_Subgroups_Independent.tex`, `arXiv:2603.11309v2`),
with every declaration placed inside `namespace Papers.arxiv_2603_11309` on canonical `Mathlib`
and `TauCeti` group-theoretic carriers (`Subgroup`, `Subgroup.normalClosure`, `QuotientGroup`,
`IsConj`, `orderOf`, `Equiv.Perm`, `DihedralGroup 0`, `TauCeti.dihedralHom`,
`Multiplicative (ℕ →₀ ℤ)`).

## Source & Attribution

- **Title**: *When are Two Subgroups Independent?*
- **Author(s)**: Alexa Gopaulsingh
- **Copyright**: Copyright © 2026 Alexa Gopaulsingh (retained by the original author under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2603.11309](https://arxiv.org/abs/2603.11309) (`arXiv:2603.11309v2`, submitted 2026-04-23, updated 2026-04-24)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2603_11309.lean` and `Papers/arxiv_2603_11309/**/*.lean`) and companion `README.md` (including [Formalization Notes](#formalization-notes)) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, examples, and theorems were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holder.

## Scope

- **Compiled-source coverage**: Every compiled definition, proposition, lemma, theorem, corollary,
  concrete permutation/`D_∞` example, Remark 1–3, Section 4 tightness analysis, and Section 5
  heuristic algorithm in `When_are_Two_Subgroups_Independent.tex` (`arXiv:2603.11309v2`) is
  formalized. Two Section 2.2 statement notes in the compiled `v2` source are documented with
  machine-checked counterexamples and repaired formulations under
  [Formalization Notes](#formalization-notes), and the open Question following Theorem
  `\label{T3.2}` (Section 3.1, line 666) is additionally resolved negatively in
  `Papers.arxiv_2603_11309.exists_infinite_quotient_equiv_not_isSeparatedFrom`.

## Module Structure

All public declarations live in `namespace Papers.arxiv_2603_11309`:

- **Core definitions (`Papers/arxiv_2603_11309/Defs.lean`)**:
  `normalClosureOfIn`, `IsJoinCompatible`, `isJoinCompatible_unique`, `isJoinCompatible_comm`,
  `joinListEval`, `mem_sup_iff_exists_list_prod`, `IsIndependent`, `isIndependent_comm`,
  `IsElemSeparatedFrom`, `IsSeparatedFrom`, `IsPairSeparatedInJoin`, `IsIndependentSet`, and
  `IsSubgroupIndependentSet`.
- **Separation & relation tests (`Papers/arxiv_2603_11309/Separation.lean`)**:
  `joinExtension_eval_list_prod` (`P2.1`), `isSeparatedFrom_of_isJoinCompatible_id_one` (`L2.1`),
  `isSeparatedFrom_and_symm_of_isIndependent` (`mainTheorem`), `disjoint_of_isIndependent` (`C2.1`),
  `not_isIndependent_of_exists_not_isPairSeparatedInJoin` (`useful-form`),
  `isJoinCompatible_iff_forall_list_prod_eq_one`, `exists_hom_list_prod_of_not_isIndependent`
  (`notIndep`), `isSeparatedFrom_iff_isJoinCompatible_id_one` (`T2.2`),
  `isIndependent_iff_separated_of_end_eq_id_or_one`, `end_eq_id_or_one_of_natCard_eq_two`
  (used in Examples `\label{mainEg}` and `\label{ZalansFavourite}`), and
  `list_prod_fst_and_snd_eq_one_of_separated` (`productsInJoin`).
- **Normality, commuting, order & conjugacy criteria (`Papers/arxiv_2603_11309/NormalityCriteria.lean`)**:
  `separated_of_disjoint_normal_in_join` (`normalLemma1`),
  `list_prod_fst_and_snd_eq_one_of_normal_in_join` (`normalLemma2`), `commute_of_normal_disjoint`,
  `normal_in_join_of_commute`, `normal_in_join_iff_commute` (`normalsCommute`),
  `isIndependent_of_normal_disjoint` (`normalTheorem`), `isIndependent_of_commGroup_disjoint`,
  `isIndependent_of_disjoint_commute` (`normalsC`),
  `subgroups_normal_and_isIndependent_of_normal_disjoint`,
  `not_isIndependent_of_normal_and_not_normal` (`ppp`), `not_isIndependent_of_orderOf_not_dvd`
  (`OrderTheorem`), `orderOf_dvd_orderOf_mul_of_commute_of_disjoint` (Remark 1 with disjointness),
  `isConj_in_subgroup_of_isSeparatedFrom` (`ConjLemma`), and
  `isConj_classes_preserved_of_isIndependent` (`ConjCheck`).
- **Quotient factorizations & independent sets (`Papers/arxiv_2603_11309/QuotientFactoring.lean`)**:
  `sup_normal_eq_mul_and_comm` (`P2.5`), `join_eq_normalClosure_mul_all` (`C2.5`),
  `quotient_join_by_normalClosure_equiv` (`FactoringL`),
  `quotient_join_equivs_of_isIndependent` (`FactoringT`),
  `isSeparatedFrom_of_finite_quotient_equiv` (`T3.2`),
  `exists_infinite_quotient_equiv_not_isSeparatedFrom` (negative resolution of Question 3.1),
  `isIndependentSet_union_of_independent`, and `isSubgroupIndependentSet_union_of_independent`.
- **Section 2 examples (`E1` and `mainEg`, `Papers/arxiv_2603_11309/SectionTwoExamples.lean`)**:
  Examples `E1` (`S_3`) and `mainEg` (`S_4`, including `exMainEg_normalClosures_nontrivial_inf` and
  `exMainEg_noncommuting_order_dvd`), re-exporting `DihedralAndOrderExamples`.
- **Section 2 dihedral, order & conjugacy examples (`Papers/arxiv_2603_11309/DihedralAndOrderExamples.lean`)**:
  Example `ZalansFavourite` (`D_∞ = DihedralGroup 0` via `TauCeti.dihedralHom`, including exact
  characterizations of `N_A` and `N_B` via `dInfParityHom`), Example `E2` (`S_3`), and the
  unlabelled `S_4` conjugacy example.
- **Section 4 examples & tightness (`Papers/arxiv_2603_11309/OpenProblemExamples.lean`)**:
  Example `mainEg2` (`S_6`, mutually separated yet dependent), Remark 3
  (`remark3_not_iso_invariant`), and Section 4 normal-closure disjointness tightness
  (`commute_of_normalClosures_disjoint`, `isIndependent_of_normalClosures_disjoint`).
- **Section 5 heuristic algorithm (`Papers/arxiv_2603_11309/Heuristic.lean`)**:
  `HeuristicOutcome`, `independenceHeuristic`, and `independenceHeuristic_sound`.
- **Counterexamples to Section 2.2 notes (`Papers/arxiv_2603_11309/ErrataCounterexamples.lean`)**:
  `counterexample_setwise_commuting_claim` and `counterexample_remark1_order_divisibility`.
- **Umbrella export (`Papers/arxiv_2603_11309.lean`)**.

## Formalization Notes

These notes record two statement discrepancies observed in Alexa Gopaulsingh,
*When are Two Subgroups Independent?* (`arXiv:2603.11309v2`,
`When_are_Two_Subgroups_Independent.tex`).

### 1. Setwise Permutability Claim in Section 2.2 (`When_are_Two_Subgroups_Independent.tex:521–523`, `arXiv:2603.11309v2`)

- **Compiled source statement**: Line 521 defines *"the pair of subgroups $(A, B)$ commutes if
  $AB = BA$"* (setwise permutability), and line 523 states:
  *"$A \cap B = \{e\}$ and $(A, B)$ commutes $\implies (A, B)$ is independent."*
- **Divergence & repair**: Elementwise commutativity ($\forall a \in A, b \in B,\, ab = ba$)
  together with $A \cap B = \{e\}$ implies independence
  (`Papers.arxiv_2603_11309.isIndependent_of_disjoint_commute`, Theorem `\label{normalsC}`),
  whereas setwise permutability $AB = BA$ together with $A \cap B = \{e\}$ is strictly weaker and
  need not imply independence whenever one of the factors fails to be normal in $\langle A \cup B
  \rangle$ (cf. Theorem `\label{ppp}`).
- **Counterexample (`Papers/arxiv_2603_11309/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2603_11309.counterexample_setwise_commuting_claim` exhibits `exE2A = {1, (12)}`
  and `exE2B = A_3` inside `Equiv.Perm (Fin 3)` ($S_3$, Example `\label{E2}`), proving
  `exE2A ⊓ exE2B = ⊥`, `(exE2A : Set _) * exE2B = exE2B * exE2A` (since `exE2B` is normal in
  $S_3$), and `¬ IsIndependent exE2A exE2B`.

### 2. Remark 1 Order-Divisibility Claim for Commuting Elements (`When_are_Two_Subgroups_Independent.tex:517`, `arXiv:2603.11309v2`)

- **Compiled source statement**: Remark 1 states: *"Notice that for commuting elements $a \in A$,
  $b \in B$ of finite orders, it is always the case that $|a| \mid |ab|$ and $|b| \mid |ab|$."*
- **Divergence & repair**: Without assuming $A \cap B = \{e\}$ (or $\langle a \rangle \cap \langle
  b \rangle = \{e\}$), divisibility can fail for commuting finite-order elements whose cyclic
  subgroups overlap (for instance, $b = a^{-1}$ with $|a| > 1$, where $|ab| = 1$).
- **Counterexample (`Papers/arxiv_2603_11309/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2603_11309.counterexample_remark1_order_divisibility` exhibits
  $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ with $A = B = \top$ and
  $a = b = \mathrm{ofAdd}(1)$, proving $a \in A$, $b \in B$, $ab = ba$, finite orders, and
  $|a| = |b| = 2 \nmid 1 = |ab|$.
- **Repaired statement (`Papers/arxiv_2603_11309/NormalityCriteria.lean`)**:
  `Papers.arxiv_2603_11309.orderOf_dvd_orderOf_mul_of_commute_of_disjoint` adds the missing
  hypothesis `A ⊓ B = ⊥` (matching the intended disjoint-subgroup setting) and proves
  `IsOfFinOrder (a * b) ∧ orderOf a ∣ orderOf (a * b) ∧ orderOf b ∣ orderOf (a * b)`.
