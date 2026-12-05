module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Looney, Jonah McDonald, Allison
   Klingler, Gloria Wu, Jonad Pulaj, Haoze Wu, "Solution Space Partitioning for Extremal Set
   Theory", arXiv:2608.06432, https://arxiv.org/abs/2608.06432, DOI:
   https://doi.org/10.34727/2026/isbn.978-3-85448-093-8_75. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jesse Looney, Jonah McDonald,
Allison Klingler, Gloria Wu, Jonad Pulaj, and Haoze Wu, "Solution Space Partitioning
for Extremal Set Theory", arXiv:2608.06432, https://arxiv.org/abs/2608.06432
(DOI: 10.34727/2026/isbn.978-3-85448-093-8_75).
Original paper copyright (c) 2026 the authors, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2608_06432/README.md.
-/

public import Papers.arxiv_2608_06432.Calculus
public import Papers.arxiv_2608_06432.ChvatalILP
public import Papers.arxiv_2608_06432.ChvatalSAT
public import Papers.arxiv_2608_06432.SymmetryBreaking

/-!
# Solution Space Partitioning for Extremal Set Theory (`arXiv:2608.06432`)

Lean 4 formalization of:

- Jesse Looney, Jonah McDonald, Allison Klingler, Gloria Wu, Jonad Pulaj, and Haoze Wu, *Solution
  Space Partitioning for Extremal Set Theory*, `arXiv:2608.06432` (DOI
  `10.34727/2026/isbn.978-3-85448-093-8_75`).

## Mathematical Scope

All mathematical definitions, examples, lemmas, and theorems in the paper (`main.tex` §§2, 4,
4.1–4.3, 5.1, 6.3 and `appendix.tex` Appendix A) are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or custom megatheorem axioms:

1. **Core partitioning calculus (`Papers.arxiv_2608_06432.Calculus`)**: Stars
   (`Papers.arxiv_2608_06432.principalStar`, `Papers.arxiv_2608_06432.IsStar`), family
   isomorphism equivalence classes (`Papers.arxiv_2608_06432.isoClass` via
   `Finset.FamilyIsomorphic`), existential and isomorphism-invariant family predicates
   (`Papers.arxiv_2608_06432.existsPred`, `Papers.arxiv_2608_06432.IsIsoInvariant`,
   `Papers.arxiv_2608_06432.IsSatisfiable`), Chvátal's counterexample predicate
   (`Papers.arxiv_2608_06432.chvatalPred` and equivalence to `Finset.HasChvatalStarBoundOn`),
   extension-completion pairs (`Papers.arxiv_2608_06432.IsExtCompPair`), nodes and concretizations
   (`Papers.arxiv_2608_06432.Node`, `Papers.arxiv_2608_06432.Node.concretization`,
   `Papers.arxiv_2608_06432.stateConcretization`), the `Branch` and `Prune` rules
   (`Papers.arxiv_2608_06432.BranchStep`, `Papers.arxiv_2608_06432.PruneStep`,
   `Papers.arxiv_2608_06432.SymbreakStep`, `Papers.arxiv_2608_06432.SymbreakSteps`),
   soundness/completeness
   (`Papers.arxiv_2608_06432.existsPred_stateConcretization_iff_of_symbreakSteps`), disjointness
   preservation (`Papers.arxiv_2608_06432.pairwiseDisjoint_of_symbreakSteps`), node magnitudes,
   and termination (`Papers.arxiv_2608_06432.isTerminating_symbreakStep`,
   `Papers.arxiv_2608_06432.not_exists_infinite_symbreakStep_seq`).
2. **Isomorphism-aware symmetry breaking and SAT/ILP pruning
   (`Papers.arxiv_2608_06432.SymmetryBreaking`)**: `Papers.arxiv_2608_06432.extIso`,
   `Papers.arxiv_2608_06432.compIso`, singleton symmetry elimination, strict
   concretization-cardinality decrease
   (`Papers.arxiv_2608_06432.card_concretization_branchLeft_lt`,
   `Papers.arxiv_2608_06432.card_concretization_branchRight_lt`), the non-banned child invariant
   (`Papers.arxiv_2608_06432.branch_never_bans_curr`), Boolean assignments and CNF encodings
   (`Papers.arxiv_2608_06432.psiNode`, `Papers.arxiv_2608_06432.alphaClauses`,
   `Papers.arxiv_2608_06432.betaClauses`), 0–1 ILP node constraints
   (`Papers.arxiv_2608_06432.NodeILPConstraints`), pruning soundness/completeness
   (`Papers.arxiv_2608_06432.existsPred_concretization_compIso_iff_isSatisfiable_nodePred`), and
   symmetry-refined pruning (`Papers.arxiv_2608_06432.nodePredSym`,
   `Papers.arxiv_2608_06432.sigmaFormula_eq_sigmaCNFFormula`,
   `Papers.arxiv_2608_06432.existsPred_concretization_compIso_iff_isSatisfiable_nodePredSym`).
3. **Downset matchings and Chvátal SAT & ILP encodings
   (`PaperLib.Combinatorics.SetFamily.DownsetMatching`, `Papers.arxiv_2608_06432.ChvatalSAT`,
   `Papers.arxiv_2608_06432.ChvatalILP`)**: Harris–Kleitman/Hall disjoint matchings between
   downsets, cross-intersecting sum bounds, and unconditional elimination of sets of size `≤ 2` from
   Chvátal counterexamples; minimal-downset / maximal-intersecting counterexample existence
   (`Papers.arxiv_2608_06432.exists_minimal_downset_maximal_intersecting_counterexample`), SAT
   constraints `(c1)`–`(c7)` (`Papers.arxiv_2608_06432.chvatalSATPred`, equisatisfiability with
   `chvatalPred`, and isomorphism invariance), and the Eifler–Gleixner–Pulaj integer linear program
   $P_{\mathrm{red}} \setminus \{(7\mathrm{h})\}$ (`Papers.arxiv_2608_06432.ChvatalILPFeasible`,
   attained optimal objective `Papers.arxiv_2608_06432.chvatalILPOptVal`, equisatisfiability with
   `chvatalPred`, isomorphism invariance, root branching on `{{1, 2, 3, 4}}` recovering `(7h)`,
   partitioned leaf-certificate soundness, and unconditional verification for `1 ≤ n ≤ 3`).

**Computational scope boundary**: Sections 5 (Rust prototype architecture) and 6.1–6.3 (empirical
Kissat / `march_cu` / SCIP timing benchmarks and the external 14 GB Zenodo archive of 38 VIPR
certificates for `n = 8`) are experimental and external-solver artifacts not replayed inside Lean.
We prove in Lean the soundness theorem
`Papers.arxiv_2608_06432.hasChvatalStarBoundOn_of_symbreakSteps_iso_leaf_optVal_pos` (and
`Papers.arxiv_2608_06432.hasChvatalStarBoundOn_of_leaf_chvatalNodeILP_infeasible`) showing that
for any `n ≥ 1`, any `symbreak` derivation from `{⟨∅, ∅⟩}` whose leaf node ILPs all have positive
optimal objective value establishes `Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))`,
and we verify `1 ≤ n ≤ 3` unconditionally in Lean.

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2608.06432`):

- §2 & §4 (`main.tex` L142–191): `Papers/arxiv_2608_06432/Calculus.lean`
- §4.1 (`main.tex` L192–336) & Appendix A (`appendix.tex` L9–67):
  `Papers/arxiv_2608_06432/Calculus.lean`
- §4.2 (`main.tex` L338–408) & Appendix A (`appendix.tex` L87–95):
  `Papers/arxiv_2608_06432/SymmetryBreaking.lean`
- §4.3 (`main.tex` L410–473) & Appendix A (`appendix.tex` L69–82):
  `Papers/arxiv_2608_06432/SymmetryBreaking.lean`
- §5.1 (`main.tex` L482–525, SAT encoding `(c1)`–`(c7)` & Table 1):
  `Papers/arxiv_2608_06432/ChvatalSAT.lean`,
  `PaperLib/Combinatorics/SetFamily/DownsetMatching.lean`
- §5.1 (`main.tex` L526–534, ILP encoding) & §6.3 (`main.tex` L698–703, partitioned certificate
  soundness): `Papers/arxiv_2608_06432/ChvatalILP.lean` and cross-module corollaries below.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06432

section CrossModuleBridges

variable {n : ℕ}

/-- In `symbreak(φ^{SAT}, extIso, compIso)`, a node `N` contains a counterexample in its
concretization if and only if the node-restricted SAT predicate `nodePred (chvatalSATPred n) N` is
satisfiable. -/
theorem existsPred_chvatalSATPred_concretization_iff_isSatisfiable_nodePred (N : Node n) :
    existsPred (chvatalSATPred n) (N.concretization compIso) ↔
      IsSatisfiable (nodePred (chvatalSATPred n) N) :=
  existsPred_concretization_compIso_iff_isSatisfiable_nodePred
    (isIsoInvariant_chvatalSATPred n) N

/-- Unsatisfiability of `nodePred (chvatalSATPred n) N` justifies a `PruneStep` on `N ∈ 𝒩` in
`symbreak(φ^{SAT}, extIso, compIso)`. -/
theorem pruneStep_chvatalSATPred_of_not_isSatisfiable_nodePred {𝒩 : Finset (Node n)} {N : Node n}
    (hN : N ∈ 𝒩) (hunsat : ¬ IsSatisfiable (nodePred (chvatalSATPred n) N)) :
    PruneStep (chvatalSATPred n) compIso 𝒩 (𝒩.erase N) :=
  pruneStep_of_not_isSatisfiable_nodePred (isIsoInvariant_chvatalSATPred n) hN hunsat

/-- The node-restricted Chvátal ILP `ChvatalNodeILPFeasible n N` has a zero-slack solution
(`z = 0`) if and only if `nodePred (chvatalILPPred n) N` is satisfiable. -/
theorem exists_chvatalNodeILPFeasible_zero_iff_isSatisfiable_nodePred (N : Node n) :
    (∃ x y : Finset (Fin n) → ℤ, ChvatalNodeILPFeasible n N x y 0) ↔
      IsSatisfiable (nodePred (chvatalILPPred n) N) := by
  rw [exists_chvatalNodeILPFeasible_zero_iff, isSatisfiable_iff]
  refine exists_congr fun Y ↦ ?_
  rw [nodePred_iff, compSet_def, Finset.mem_biUnion]
  push Not
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun b _ ↦ by
      simp only [mem_compIso_iff_isoClass, not_exists, not_and]

/-- In `symbreak(φ^{ILP}, extIso, compIso)`,
`existsPred (chvatalILPPred n) (N.concretization compIso)` holds if and only if the node-restricted
Chvátal ILP achieves objective value `0` (`chvatalNodeILPOptVal n N = 0`). -/
theorem existsPred_chvatalILPPred_concretization_iff_nodeILPOptVal_eq_zero (N : Node n) :
    existsPred (chvatalILPPred n) (N.concretization compIso) ↔
      chvatalNodeILPOptVal n N = 0 := by
  rw [existsPred_concretization_compIso_iff_isSatisfiable_nodePred
      (isIsoInvariant_chvatalILPPred n) N,
    ← exists_chvatalNodeILPFeasible_zero_iff_isSatisfiable_nodePred,
    chvatalNodeILPOptVal_eq_zero_iff]

/-- Positive optimal objective value `0 < chvatalNodeILPOptVal n N` justifies pruning `N ∈ 𝒩` in
`symbreak(φ^{ILP}, extIso, compIso)`. -/
theorem pruneStep_chvatalILPPred_of_nodeILPOptVal_pos {𝒩 : Finset (Node n)} {N : Node n}
    (hN : N ∈ 𝒩) (hpos : 0 < chvatalNodeILPOptVal n N) :
    PruneStep (chvatalILPPred n) compIso 𝒩 (𝒩.erase N) := by
  refine ⟨N, hN, ?_, rfl⟩
  rw [existsPred_chvatalILPPred_concretization_iff_nodeILPOptVal_eq_zero]
  exact ne_of_gt hpos

/-- Root branching on `{fourElemSet hn}` (`{{1, 2, 3, 4}}`) is valid in
`symbreak(φ^{ILP}, extIso, compIso)` for every `n ≥ 4`. -/
theorem canBranch_extIso_compIso_root_fourElemSet (hn : 4 ≤ n) :
    CanBranch (extIso (n := n)) compIso ⟨∅, ∅⟩ {fourElemSet hn} := by
  refine canBranch_root_fourElemSet_of_mem_ext hn ?_ ⟨{fourElemSet hn}, self_mem_compIso _⟩
  rw [mem_extIso]
  exact ⟨fourElemSet hn, Finset.notMem_empty _, rfl⟩

/-- End-to-end partitioned ILP verification theorem: for `n ≥ 1` (`[NeZero n]`), if `𝒩` is reached
from `{⟨∅, ∅⟩}` by `k` steps of `symbreak(φ^{ILP}, extIso, compIso)` and every leaf `N ∈ 𝒩` has
`0 < chvatalNodeILPOptVal n N`, then Chvátal's Conjecture holds on `Fin n`
(`Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))`). -/
theorem hasChvatalStarBoundOn_of_symbreakSteps_iso_leaf_optVal_pos [NeZero n]
    {k : ℕ} {𝒩 : Finset (Node n)}
    (hsteps : SymbreakSteps (chvatalILPPred n) extIso compIso k {⟨∅, ∅⟩} 𝒩)
    (hleaves : ∀ N ∈ 𝒩, 0 < chvatalNodeILPOptVal n N) :
    Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  refine hasChvatalStarBoundOn_of_symbreakSteps_chvatalILPPred isExtCompPair_extIso_compIso
    compIso_empty hsteps fun N hN ↦ ?_
  rw [existsPred_chvatalILPPred_concretization_iff_nodeILPOptVal_eq_zero]
  exact ne_of_gt (hleaves N hN)

/-- Equivalence of satisfiability across all three Chvátal formulations in the paper (`chvatalPred`,
`chvatalSATPred`, and `chvatalILPPred`) for every `n : ℕ`. -/
theorem chvatal_formulations_equisatisfiable (n : ℕ) :
    (IsSatisfiable (chvatalSATPred n) ↔ IsSatisfiable (chvatalPred n)) ∧
      (IsSatisfiable (chvatalILPPred n) ↔ IsSatisfiable (chvatalPred n)) ∧
      (IsSatisfiable (chvatalSATPred n) ↔ IsSatisfiable (chvatalILPPred n)) :=
  ⟨isSatisfiable_chvatalSATPred_iff_chvatalPred n,
    isSatisfiable_chvatalILPPred_iff_chvatalPred n,
    (isSatisfiable_chvatalSATPred_iff_chvatalPred n).trans
      (isSatisfiable_chvatalILPPred_iff_chvatalPred n).symm⟩

end CrossModuleBridges

end Papers.arxiv_2608_06432
