# Subgroup Accessibility in Group Order Logic (`arXiv:2609.00499`)

Lean 4 (`v4.36.0`) formalization of *Subgroup Accessibility in Group Order Logic* by Anatole Dahan
(`arXiv:2609.00499`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Subgroup Accessibility in Group Order Logic*
- **Author(s)**: Anatole Dahan
- **Copyright**: Copyright © 2026 Anatole Dahan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00499 (`arXiv:2609.00499`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Modules and Results

All declarations live in `namespace Papers.arxiv_2609_00499` and are exported via
`Papers/arxiv_2609_00499.lean`:

- **`Logics.lean`** (§2, `prelim.tex:5-145`): Two-sorted finite structures (`VarSort`, `Tuple`,
  `TypedRelSig`, `TypedStructure`, `TypedEquiv`, `TypedLogic`), definable ordered generating sets
  (`IsPermGraph`, `definedPermSet`, `groupSpan`, `DefinesOrderedGenSet`), canonical generating-set
  extraction (`lem_canonical_generating_set`), and the centraliser characterisation
  (`lem_ordered_centralises`).
- **`TupleEncoding.lean`** (§2, `prelim.tex:25-35, 223`): Mixed-radix base-$(|A| + 1)$ numerical
  tuple encodings (`tupleVal`, `natToTupleFin`, `numbTupleVal`, `natToNumbTuple`) and second-order
  signature extensions (`sigExtendRel`, `structExtendRel`, `permGraphTuple`).
- **`FPC.lean`**, **`FPCSubst.lean`**, **`FPCSifp.lean`**, **`FPCArithmetic.lean`** (§2 & Appendix
  A, `prelim.tex:21-97`, `appendix.tex:5-205`): Unified two-sorted syntax, fragment predicates
  (`IsFO`, `IsFP`, `IsFPC`), evaluation semantics, isomorphism invariance (`evalFormula_equiv`),
  first- and second-order substitution (`substPredAt`, `substPred0`, `liftSigRelToCtx`),
  simultaneous 3-ary inflationary fixed points (`sifp3_1`, `sifp3_2`, `sifp3_3`), numerical tuple
  arithmetic, and group-order membership (`memClosureOrdF`, `evalFormula_memClosureOrdF`).
- **`SchreierSims.lean`** (§2.3, `prelim.tex:150-232`): Left transversals, strong generating sets
  (`IsSGS`, `sift`, `IsPartialSGS`, `SuffixProdSet`), `k`-adequate and `k`-accessible subgroup
  chains (`IsKAdequateChain`, `IsKAccessibleChain`, `concatChain`), core Schreier–Sims saturation
  (`sgsCons`), and witnessed accessibility (`WitnessesAccessibility`).
- **`PermEncoding.lean`**, **`ComplexityBounds.lean`** (§2.3 & §3, `prelim.tex:206-215`,
  `limits.tex:29-51`): Polynomial-time permutation-table encodings on `CslibFrontier`'s
  `Turing.MultiTapeTM.ComputableInPolyTime`, polynomial-time generator construction for
  `Aut(K_{n,n})` (`knnGenAlg`), and the Furst–Hopcroft–Luks polynomial-time accessible
  Schreier–Sims theorem (`lem_accessible_schreier_sims`).
- **`Limits.lean`** (§3, `limits.tex:12-104`): Undefinability of ordered generating sets for
  `Aut(K_{n,n})` (`lem_symmetric_generators_limit`) and the alternating group `A_n`
  (`thm_strong_limit`) in any isomorphism-invariant logic, together with `FPC`/`FO` definability of
  `S_n` and `A_n` via unordered transposition and 3-cycle generating sets.
- **`PSGS.lean`**, **`PSGSSift.lean`**, **`PSGSInsert.lean`**, **`PSGSProto.lean`**,
  **`OrderedSchreierSims.lean`** (§4 & Appendix A, `SubgroupComputation.tex:10-235`,
  `appendix.tex:38-282`): Partial strong generating sets and prototypes (`IsPSGS`,
  `IsPSGSPrototype`, `psgs_criterion`), `FPC` sifting (`lem_fpc_sift`), single-step `FP + ord` /
  `FPC` insertion (`lem_ins_psgs`), prototype construction (`corol_proto_psgs`), saturation
  (`lem_sat_sgs`), the ordered Schreier–Sims theorem in `FP + ord` (`thm_ordered_schreier_sims`),
  and the `ord`-free `FPC` corollary for abelian base groups (`corol_use_of_ord_op`).
- **`ColouredGraphs.lean`**, **`ColouredReindex.lean`**, **`ColouredAut.lean`**,
  **`ColouredCentre.lean`** (§5, `ColouredAut.tex:15-236`): Ordered polynomially bounded coloured
  graphs (`IsOPBCG`, `IsOPBCGTwo`), Babai's colour-pair tower and polynomial index bound
  (`lem_pbcg_poly_index`), `FPC` reindexing (`rem_pcbgkk`), abelianness of `Aut(A)`
  (`corol_opbcg_abelian`), `FPC` Cayley-graph enumeration (`lem_enumeration`), `FPC` ordered
  generating sets for local centres (`corol_centre_ordered`, `prop_wlog_abelian`), and `FPC`
  definability of `Aut(A)` across `oPBCG_k` (`thm_pbcg`).
- **`ConcreteModels.lean`**: Concrete intended-domain non-vacuity witnesses (`PBCG6` on `Fin 6`
  with non-abelian `Γ_0 ≅ S_3`, cyclic `Γ_1 ≅ C_3`, and `|Aut(PBCG6)| = 3 > 1` for
  `thm_pbcg_nonvacuous`, `ordered_schreier_sims_nonvacuous`, and `Stab_{S_4}(3) ≤ S_4` for
  `accessible_schreier_sims_nonvacuous`).

## Formalization Notes

1. **Non-strict bound in Lemma 2 (`lem:canonical_generating_set`, `limits.tex:12-24`, `arXiv:2609.00499`)**:
   In `limits.tex:12-24`, a formula `φ(a_1, ..., a_k, x, y)` parameterised by `k` domain-element
   variables `a ∈ A^k` defines at most `|A|^k` distinct permutations, so the canonical set `S^A`
   satisfies `|S| ≤ |A|^k` rather than the strict inequality `|S| < |A|^k` (`limits.tex:17`). When
   every parameter tuple defines a distinct permutation — for instance at `k = 1` on a 2-element
   structure `(Fin 2, P)` with `P = {0}` and `φ(p, s, t) := (P(p) ∧ s = t) ∨ (¬ P(p) ∧ s ≠ t)` —
   `|S| = 2 = |A|^1` is attained. The literal strict bound `|S| < |A|^k` is refuted by
   `Papers.arxiv_2609_00499.lem_canonical_generating_set_strict_lt_false`, and the sharp bound
   `|S| ≤ |A|^k` is proved in `Papers.arxiv_2609_00499.lem_canonical_generating_set` with zero
   effect on downstream complexity or definability results.
2. **Boundary case `k = 0` in Definition 8 (`def:psgs`, `SubgroupComputation.tex:50-58`, `arXiv:2609.00499`)**:
   In `SubgroupComputation.tex:50-58`, the definition of a partial strong generating set indexes
   the residual generating set `S` by `0`-indexed `λ < |X|^k` (so `|S| ≤ |X|^k`). At `k = 0`,
   this bound reduces to `|S| ≤ |X|^0 = 1`, which cannot generate any non-cyclic subgroup `H`
   (for instance, `Sym(Fin 4)` on `X = Fin 4`). This `k = 0` boundary case is witnessed by
   `Papers.arxiv_2609_00499.def_psgs_literal_bound_k_zero_false`, motivating the standing
   assumption `k ≥ 1` (`prelim.tex:29`) together with the relational bound `(|A| + 1)^(2|T|)`
   used in `IsPSGSWithBound` / `IsPSGS`, which preserves all results of Sections 4 and 5.
