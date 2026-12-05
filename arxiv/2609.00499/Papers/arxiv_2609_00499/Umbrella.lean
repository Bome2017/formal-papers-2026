module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00499.Logics
public import Papers.arxiv_2609_00499.TupleEncoding
public import Papers.arxiv_2609_00499.FPC
public import Papers.arxiv_2609_00499.FPCSubst
public import Papers.arxiv_2609_00499.FPCSifp
public import Papers.arxiv_2609_00499.FPCArithmetic
public import Papers.arxiv_2609_00499.SchreierSims
public import Papers.arxiv_2609_00499.PermEncoding
public import Papers.arxiv_2609_00499.ComplexityBounds
public import Papers.arxiv_2609_00499.Limits
public import Papers.arxiv_2609_00499.PSGS
public import Papers.arxiv_2609_00499.PSGSSift
public import Papers.arxiv_2609_00499.PSGSInsert
public import Papers.arxiv_2609_00499.PSGSProto
public import Papers.arxiv_2609_00499.OrderedSchreierSims
public import Papers.arxiv_2609_00499.ColouredGraphs
public import Papers.arxiv_2609_00499.ColouredReindex
public import Papers.arxiv_2609_00499.ColouredAut
public import Papers.arxiv_2609_00499.ColouredCentre
public import Papers.arxiv_2609_00499.ConcreteModels

/-!
# Subgroup Accessibility in Group Order Logic (`arXiv:2609.00499`)

Lean 4 formalization of Anatole Dahan, *Subgroup Accessibility in Group Order Logic*
(`arXiv:2609.00499`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Papers.arxiv_2609_00499.TypedLogic`, `Papers.arxiv_2609_00499.FPOrdFormula`,
  `Papers.arxiv_2609_00499.fpcLogic`, `Papers.arxiv_2609_00499.fpOrdLogic`: two-sorted syntax
  and semantics of `FO`, `FP`, `FPC`, and group-order logic `FP + ord`.
- `Papers.arxiv_2609_00499.DefinesOrderedGenSet`, `Papers.arxiv_2609_00499.IsSGS`,
  `Papers.arxiv_2609_00499.IsKAdequateChain`, `Papers.arxiv_2609_00499.WitnessesAccessibility`:
  definable ordered generating sets, strong generating sets, and `k`-accessible subgroup towers.
- `Papers.arxiv_2609_00499.IsPSGS`, `Papers.arxiv_2609_00499.IsPSGSPrototype`,
  `Papers.arxiv_2609_00499.RepresentsPSGSPrototype`: partial strong generating sets (PSGS) and
  two-sorted `FP + ord` / `FPC` representations.
- `Papers.arxiv_2609_00499.IsOPBCG`, `Papers.arxiv_2609_00499.IsOPBCGTwo`: ordered
  polynomially bounded coloured graphs (`oPBCG_k` and `oPBCG_{k₁, k₂}`).

## Main results

- `Papers.arxiv_2609_00499.lem_canonical_generating_set`,
  `Papers.arxiv_2609_00499.lem_ordered_centralises`: centraliser characterisation and canonical
  generating-set size bound for definable ordered generating sets.
- `Papers.arxiv_2609_00499.lem_accessible_schreier_sims`: Furst–Hopcroft–Luks polynomial-time
  accessible Schreier–Sims theorem on `Turing.MultiTapeTM`.
- `Papers.arxiv_2609_00499.lem_symmetric_generators_limit`,
  `Papers.arxiv_2609_00499.thm_strong_limit`: undefinability of ordered generating sets for
  `Aut(K_{n,n})` and `A_n` in any isomorphism-invariant logic.
- `Papers.arxiv_2609_00499.lem_fpc_sift`, `Papers.arxiv_2609_00499.lem_ins_psgs`,
  `Papers.arxiv_2609_00499.corol_proto_psgs`, `Papers.arxiv_2609_00499.lem_sat_sgs`,
  `Papers.arxiv_2609_00499.thm_ordered_schreier_sims`,
  `Papers.arxiv_2609_00499.corol_use_of_ord_op`: ordered Schreier–Sims in `FP + ord` and its
  `ord`-free `FPC` corollary for abelian base groups.
- `Papers.arxiv_2609_00499.lem_pbcg_poly_index`, `Papers.arxiv_2609_00499.rem_pcbgkk`,
  `Papers.arxiv_2609_00499.corol_opbcg_abelian`, `Papers.arxiv_2609_00499.lem_enumeration`,
  `Papers.arxiv_2609_00499.corol_centre_ordered`, `Papers.arxiv_2609_00499.prop_wlog_abelian`,
  `Papers.arxiv_2609_00499.thm_pbcg`: `FPC` definability of `Aut(A)` on `oPBCG_k` structures.

## References

- Anatole Dahan, *Subgroup Accessibility in Group Order Logic*, `arXiv:2609.00499`.
-/

public section

namespace Papers.arxiv_2609_00499

end Papers.arxiv_2609_00499
