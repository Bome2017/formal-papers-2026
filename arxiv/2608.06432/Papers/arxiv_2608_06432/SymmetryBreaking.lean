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

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import Papers.arxiv_2608_06432.Calculus

/-!
# Symmetry-Breaking Instantiation and SAT/ILP Node Pruning

This module formalizes the isomorphism-aware partitioning instantiation (§4.2 and Appendix A) and
the SAT and 0-1 integer linear programming node-pruning encodings (§4.3 and Appendix A) for finite
set families over `Fin n`:

1. **Symmetry-breaking extension-completion pair (`extIso`, `compIso`)**: single-set extensions
   paired with completions modulo family isomorphism (`g ∈ compIso f ↔ ∃ f' ∈ isoClass f, f' ⊆ g`),
   the concrete singleton-family example showing how banning `{{i}}` simultaneously bans `{{j}}` for
   all `j : Fin n`, reflexivity and transitivity of `compIso`, proof of `IsExtCompPair extIso
   compIso`, specialized `symbreak` soundness/disjointness/termination corollaries, strict decrease
   of node concretization cardinalities under `Branch`, and proof that `Branch` never bans a child's
   current family.
2. **Constraint-generated predicates, SAT/CNF and ILP node encodings, and pruning theorems**:
   canonical bijection `familyAssignmentEquiv` between set families and Boolean subset assignments,
   constraint-generated predicates `predOfConstraints`, node-restricted predicates `nodePred`,
   propositional formulas `alphaFormula`, `betaFormula`, and `psiNode` (both with direct assignments
   and auxiliary-variable extensions, plus explicit `BooleanFunction.Literal` clause sets bridged
   via `BooleanFunction.evalClause` and `BooleanFunction.boolConj`), binary integer constraints
   `NodeILPConstraints` over `ℤ`, isomorphism invariance of `compSet compIso B`, equisatisfiability
   of `existsPred φ (N.concretization compIso)` with `nodePred φ N` (and sharpness when `φ` is not
   isomorphism-invariant), and the symmetry-refined predicate `nodePredSym` and formula
   `sigmaCNFFormula` (`ψ_N^p`).

## Main declarations

- `Papers.arxiv_2608_06432.extIso`, `Papers.arxiv_2608_06432.compIso`,
  `Papers.arxiv_2608_06432.self_mem_compIso`,
  `Papers.arxiv_2608_06432.compIso_subset_of_mem_compIso`,
  `Papers.arxiv_2608_06432.compIso_eq_of_familyIsomorphic`,
  `Papers.arxiv_2608_06432.isExtCompPair_extIso_compIso`: isomorphism-aware extension-completion
  pair and its algebraic closure properties.
- `Papers.arxiv_2608_06432.isoClass_singleton_singleton`,
  `Papers.arxiv_2608_06432.mem_compIso_singleton_singleton_iff`,
  `Papers.arxiv_2608_06432.compIso_singleton_singleton_eq`,
  `Papers.arxiv_2608_06432.canBranch_root_singleton_singleton`,
  `Papers.arxiv_2608_06432.mem_concretization_ban_singleton_singleton_iff`,
  `Papers.arxiv_2608_06432.not_canBranch_ban_singleton_singleton`: concrete singleton-family
  symmetry reduction on `Fin n`.
- `Papers.arxiv_2608_06432.not_canBranch_of_curr_mem_compSet_compIso`,
  `Papers.arxiv_2608_06432.concretization_compIso_eq_empty_of_curr_mem`,
  `Papers.arxiv_2608_06432.branch_never_bans_curr`,
  `Papers.arxiv_2608_06432.card_concretization_branchLeft_lt`,
  `Papers.arxiv_2608_06432.card_concretization_branchRight_lt`,
  `Papers.arxiv_2608_06432.card_concretization_branchChildren_lt`: non-emptiness and strict
  cardinality decrease of child concretizations under `Branch`.
- `Papers.arxiv_2608_06432.familyAssignment`, `Papers.arxiv_2608_06432.familyAssignmentEquiv`,
  `Papers.arxiv_2608_06432.predOfConstraints`, `Papers.arxiv_2608_06432.nodePred`,
  `Papers.arxiv_2608_06432.alphaFormula`, `Papers.arxiv_2608_06432.betaFormula`,
  `Papers.arxiv_2608_06432.psiNode`, `Papers.arxiv_2608_06432.alphaClauses`,
  `Papers.arxiv_2608_06432.betaClauses`, `Papers.arxiv_2608_06432.familyIntVec`,
  `Papers.arxiv_2608_06432.NodeILPConstraints`: SAT, CNF-clause, and 0-1 ILP encodings of node
  restrictions.
- `Papers.arxiv_2608_06432.mem_compSet_compIso_of_familyIsomorphic`,
  `Papers.arxiv_2608_06432.existsPred_concretization_compIso_iff_isSatisfiable_nodePred`,
  `Papers.arxiv_2608_06432.pruneStep_of_not_isSatisfiable_nodePred`: soundness and completeness of
  node pruning via `nodePred`.
- `Papers.arxiv_2608_06432.nodePredSym`, `Papers.arxiv_2608_06432.sigmaFormula`,
  `Papers.arxiv_2608_06432.sigmaCNFFormula`,
  `Papers.arxiv_2608_06432.sigmaFormula_eq_sigmaCNFFormula`,
  `Papers.arxiv_2608_06432.psiNodeSym`, `Papers.arxiv_2608_06432.sigmaClauses`,
  `Papers.arxiv_2608_06432.existsPred_concretization_compIso_iff_isSatisfiable_nodePredSym`:
  symmetry-breaking node refinement `φ_N^p` and its SAT/CNF encoding.

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2608.06432`):

- §4.2 (`main.tex` L345–350): `Papers.arxiv_2608_06432.extIso`,
  `Papers.arxiv_2608_06432.compIso`, `Papers.arxiv_2608_06432.mem_compIso`,
  `Papers.arxiv_2608_06432.mem_compIso_iff_isoClass`, `Papers.arxiv_2608_06432.compIso_empty`.
- Example 3 (`main.tex` L352–354): `Papers.arxiv_2608_06432.isoClass_singleton_singleton`,
  `Papers.arxiv_2608_06432.mem_compIso_singleton_singleton_iff`,
  `Papers.arxiv_2608_06432.compIso_singleton_singleton_eq`,
  `Papers.arxiv_2608_06432.canBranch_root_singleton_singleton`,
  `Papers.arxiv_2608_06432.branchStep_root_singleton_singleton`,
  `Papers.arxiv_2608_06432.mem_concretization_ban_singleton_singleton_iff`,
  `Papers.arxiv_2608_06432.not_canBranch_ban_singleton_singleton`,
  `Papers.arxiv_2608_06432.singleton_symmetry_reduction_of_two_le`.
- `\label{lem:f-in-compiso-f}`: `Papers.arxiv_2608_06432.self_mem_compIso`.
- `\label{lem:compiso-f-in-compiso-g}`: `Papers.arxiv_2608_06432.compIso_subset_of_mem_compIso`,
  `Papers.arxiv_2608_06432.compIso_eq_of_familyIsomorphic`.
- `\label{thm:extiso-compiso-satisfy-ext-comp}`:
  `Papers.arxiv_2608_06432.isExtCompPair_extIso_compIso`,
  `Papers.arxiv_2608_06432.existsPred_stateConcretization_compIso_iff_of_symbreakStep`,
  `Papers.arxiv_2608_06432.existsPred_stateConcretization_compIso_iff_of_symbreakSteps`,
  `Papers.arxiv_2608_06432.pairwiseDisjoint_compIso_of_symbreakStep`,
  `Papers.arxiv_2608_06432.pairwiseDisjoint_compIso_of_symbreakSteps`,
  `Papers.arxiv_2608_06432.isTerminating_symbreakStep_iso`.
- `\label{lem:no-branch-if-f-banned}`:
  `Papers.arxiv_2608_06432.concretization_compIso_eq_empty_of_curr_mem`,
  `Papers.arxiv_2608_06432.concretization_compIso_eq_empty_iff`,
  `Papers.arxiv_2608_06432.not_canBranch_of_curr_mem_compSet_compIso`.
- `\label{thm:branch-decreases-card}`:
  `Papers.arxiv_2608_06432.card_concretization_branchLeft_pos`,
  `Papers.arxiv_2608_06432.card_concretization_branchRight_pos`,
  `Papers.arxiv_2608_06432.card_concretization_branchLeft_lt`,
  `Papers.arxiv_2608_06432.card_concretization_branchRight_lt`,
  `Papers.arxiv_2608_06432.card_concretization_branchChildren_lt`.
- `\label{thm:branch-never-bans-f}` (`appendix.tex` L87–95):
  `Papers.arxiv_2608_06432.branch_never_bans_curr`,
  `Papers.arxiv_2608_06432.branchChildren_curr_notMem_compSet`,
  `Papers.arxiv_2608_06432.branchChildren_concretization_nonempty`.
- §4.3 (`main.tex` L413–437):
  `Papers.arxiv_2608_06432.familyAssignment`, `Papers.arxiv_2608_06432.familyAssignmentEquiv`,
  `Papers.arxiv_2608_06432.familyAssignment_injective`,
  `Papers.arxiv_2608_06432.predOfConstraints`, `Papers.arxiv_2608_06432.nodePred`,
  `Papers.arxiv_2608_06432.alphaFormula`, `Papers.arxiv_2608_06432.betaFormula`,
  `Papers.arxiv_2608_06432.psiNode`, `Papers.arxiv_2608_06432.predOfConstraints_psiNode`,
  `Papers.arxiv_2608_06432.psiNodeAux`, `Papers.arxiv_2608_06432.predOfConstraints_psiNodeAux`,
  `Papers.arxiv_2608_06432.subsetVarIndex`, `Papers.arxiv_2608_06432.alphaClauses`,
  `Papers.arxiv_2608_06432.betaClauses`,
  `Papers.arxiv_2608_06432.boolConj_alphaClauses_comp_symm`,
  `Papers.arxiv_2608_06432.boolConj_betaClauses_comp_symm`,
  `Papers.arxiv_2608_06432.familyIntVec`, `Papers.arxiv_2608_06432.NodeILPConstraints`,
  `Papers.arxiv_2608_06432.nodeILPConstraints_familyIntVec_iff`,
  `Papers.arxiv_2608_06432.ilp_with_nodeILPConstraints_iff`.
- `\label{lem:banned-formula}`: `Papers.arxiv_2608_06432.mem_compSet_compIso_of_familyIsomorphic`,
  `Papers.arxiv_2608_06432.mem_compSet_compIso_iff_of_familyIsomorphic`.
- `\label{thm:prune-formula}`:
  `Papers.arxiv_2608_06432.existsPred_concretization_compIso_iff_isSatisfiable_nodePred`,
  `Papers.arxiv_2608_06432.pruneStep_of_not_isSatisfiable_nodePred`,
  `Papers.arxiv_2608_06432.exists_not_isIsoInvariant_counterexample_nodePred`.
- §4.3 (`main.tex` L458–472) & `\label{thm:prune-formula-sym}` (`appendix.tex` L69–82):
  `Papers.arxiv_2608_06432.nodePredSym`, `Papers.arxiv_2608_06432.sigmaFormula`,
  `Papers.arxiv_2608_06432.sigmaCNFFormula`,
  `Papers.arxiv_2608_06432.sigmaFormula_eq_sigmaCNFFormula`,
  `Papers.arxiv_2608_06432.sigmaCNFFormula_familyAssignment_eq_true_iff`,
  `Papers.arxiv_2608_06432.psiNodeSym`, `Papers.arxiv_2608_06432.predOfConstraints_psiNodeSym`,
  `Papers.arxiv_2608_06432.sigmaClauses`,
  `Papers.arxiv_2608_06432.boolConj_sigmaClauses_comp_symm`,
  `Papers.arxiv_2608_06432.existsPred_concretization_compIso_iff_isSatisfiable_nodePredSym`,
  `Papers.arxiv_2608_06432.pruneStep_of_not_isSatisfiable_nodePredSym`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2608_06432

/-! ### 1. Isomorphism-aware extension and completion (`extIso`, `compIso`) -/

section ExtIsoAndCompIso

variable {n : ℕ}

private lemma map_symm_map_finsetCongr (π : Fin n ≃ Fin n) (f : Finset (Finset (Fin n))) :
    (f.map π.finsetCongr.toEmbedding).map π.symm.finsetCongr.toEmbedding = f := by
  ext s
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨?_, fun hs ↦ ⟨s.map π.toEmbedding, ⟨s, hs, rfl⟩, by ext x; simp⟩⟩
  rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hts : (t.map π.toEmbedding).map π.symm.toEmbedding = t := by ext x; simp
  rwa [hts]

/-- Single-set extension function `extIso(f) = {f ∪ {s} | s ∈ 2^{[n]} \ f}` used in symmetry
breaking, coinciding with `basicExt`. -/
def extIso (f : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) := basicExt f
theorem extIso_def (f : Finset (Finset (Fin n))) : extIso f = basicExt f := rfl
theorem extIso_eq_image (f : Finset (Finset (Fin n))) :
    extIso f = (Finset.univ \ f).image (insert · f) := basicExt_def f
@[simp, grind =]
theorem mem_extIso {f g : Finset (Finset (Fin n))} :
    g ∈ extIso f ↔ ∃ s ∉ f, insert s f = g := mem_basicExt

/-- Every extension `p ∈ extIso f` contains `f` as a subfamily. -/
theorem subset_of_mem_extIso {f p : Finset (Finset (Fin n))} (hp : p ∈ extIso f) : f ⊆ p := by
  obtain ⟨s, _, rfl⟩ := mem_extIso.mp hp; exact Finset.subset_insert s f

/-- Isomorphism-closed completion `compIso(f) = {g ∈ 2^{2^{[n]}} | ∃ f' ∈ [f], f' ⊆ g}`, consisting
of all set families on `Fin n` that contain `f` or an isomorphic copy of `f`. -/
noncomputable def compIso (f : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) :=
  {g ∈ Finset.univ | ∃ f' ∈ isoClass f, f' ⊆ g}
theorem compIso_def (f : Finset (Finset (Fin n))) :
    compIso f =
      {g ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))) | ∃ f' ∈ isoClass f, f' ⊆ g} := rfl

/-- Membership characterization for `compIso` in terms of `isoClass`: `g ∈ compIso f` iff `g`
contains some `f' ∈ isoClass f`. -/
theorem mem_compIso_iff_isoClass {f g : Finset (Finset (Fin n))} :
    g ∈ compIso f ↔ ∃ f' ∈ isoClass f, f' ⊆ g := by
  rw [compIso_def, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ g, h⟩⟩

/-- Membership characterization for `compIso`: `g ∈ compIso f` iff `f' ⊆ g` for some family `f'`
isomorphic to `f`. -/
@[simp, grind =]
theorem mem_compIso {f g : Finset (Finset (Fin n))} :
    g ∈ compIso f ↔ ∃ f', Finset.FamilyIsomorphic f f' ∧ f' ⊆ g := by
  simp only [mem_compIso_iff_isoClass, mem_isoClass]

/-- The isomorphism-closed completion of the empty family is `Finset.univ`. -/
@[simp]
theorem compIso_empty : compIso (∅ : Finset (Finset (Fin n))) = Finset.univ := by
  ext g; simp only [mem_compIso, Finset.mem_univ, iff_true]
  exact ⟨∅, Finset.FamilyIsomorphic.refl ∅, Finset.empty_subset g⟩

/-- Every superset `g ⊇ f` belongs to `compIso f`. -/
theorem mem_compIso_of_subset {f g : Finset (Finset (Fin n))} (h : f ⊆ g) : g ∈ compIso f :=
  mem_compIso.mpr ⟨f, Finset.FamilyIsomorphic.refl f, h⟩

/-- If `g ∈ compIso f`, then `g` is isomorphic to a family `g'` satisfying `f ⊆ g'`. -/
theorem exists_familyIsomorphic_superset_of_mem_compIso {f g : Finset (Finset (Fin n))}
    (h : g ∈ compIso f) :
    ∃ g' : Finset (Finset (Fin n)), Finset.FamilyIsomorphic g g' ∧ f ⊆ g' := by
  obtain ⟨f', hf', hf'g⟩ := mem_compIso.mp h
  obtain ⟨π, rfl⟩ := Finset.familyIsomorphic_iff.mp hf'
  refine ⟨g.map π.symm.finsetCongr.toEmbedding, Finset.familyIsomorphic_iff.mpr ⟨π.symm, rfl⟩, ?_⟩
  rw [← map_symm_map_finsetCongr π f]; exact Finset.map_subset_map.mpr hf'g

/-- Every set family belongs to its own isomorphism-closed completion (`f ∈ compIso f`). -/
theorem self_mem_compIso (f : Finset (Finset (Fin n))) : f ∈ compIso f :=
  mem_compIso_of_subset Finset.Subset.rfl

/-- Transitivity of `compIso`: if `f ∈ compIso g`, then `compIso f ⊆ compIso g`. -/
theorem compIso_subset_of_mem_compIso {f g : Finset (Finset (Fin n))} (h : f ∈ compIso g) :
    compIso f ⊆ compIso g := by
  obtain ⟨g', hg', hg'f⟩ := mem_compIso.mp h
  intro k hk
  obtain ⟨f', hf', hf'k⟩ := mem_compIso.mp hk
  obtain ⟨π, rfl⟩ := Finset.familyIsomorphic_iff.mp hf'
  exact mem_compIso.mpr ⟨g'.map π.finsetCongr.toEmbedding,
    hg'.trans (Finset.familyIsomorphic_iff.mpr ⟨π, rfl⟩),
    (Finset.map_subset_map.mpr hg'f).trans hf'k⟩

/-- Isomorphic families have identical isomorphism-closed completions (`compIso f = compIso g`). -/
theorem compIso_eq_of_familyIsomorphic {f g : Finset (Finset (Fin n))}
    (h : Finset.FamilyIsomorphic f g) : compIso f = compIso g :=
  Finset.Subset.antisymm
    (compIso_subset_of_mem_compIso (mem_compIso.mpr ⟨f, h.symm, Finset.Subset.rfl⟩))
    (compIso_subset_of_mem_compIso (mem_compIso.mpr ⟨g, h, Finset.Subset.rfl⟩))

/-- The functions `extIso` and `compIso` form an extension-completion pair on `Fin n`. -/
theorem isExtCompPair_extIso_compIso : IsExtCompPair (extIso (n := n)) (compIso (n := n)) := by
  rw [isExtCompPair_iff]; intro f g hg
  obtain ⟨s, hs, rfl⟩ := mem_extIso.mp hg
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨compIso_subset_of_mem_compIso (mem_compIso_of_subset (Finset.subset_insert s f)),
      fun hEq ↦ ?_⟩
  obtain ⟨g', hg'iso, hg'sub⟩ := mem_compIso.mp (hEq ▸ self_mem_compIso f)
  have hle : #g' ≤ #f := Finset.card_le_card hg'sub
  have hcard : #(insert s f) = #g' := hg'iso.card_eq
  have hins : #(insert s f) = #f + 1 := Finset.card_insert_of_notMem hs
  omega

@[simp]
theorem root_concretization_compIso :
    (⟨∅, ∅⟩ : Node n).concretization compIso = Finset.univ := by
  ext g; simp [Node.concretization_def]

/-- Single-step counterexample preservation for `symbreak(φ, extIso, compIso)`. -/
theorem existsPred_stateConcretization_compIso_iff_of_symbreakStep
    {φ : Finset (Finset (Fin n)) → Prop} {𝒩 𝒩' : Finset (Node n)}
    (hstep : SymbreakStep φ extIso compIso 𝒩 𝒩') :
    existsPred φ (stateConcretization compIso 𝒩') ↔
      existsPred φ (stateConcretization compIso 𝒩) :=
  existsPred_stateConcretization_iff_of_symbreakStep isExtCompPair_extIso_compIso hstep

/-- Multi-step counterexample preservation for `symbreak(φ, extIso, compIso)`. -/
theorem existsPred_stateConcretization_compIso_iff_of_symbreakSteps
    {φ : Finset (Finset (Fin n)) → Prop} {k : ℕ} {𝒩₀ 𝒩ₖ : Finset (Node n)}
    (hsteps : SymbreakSteps φ extIso compIso k 𝒩₀ 𝒩ₖ) :
    existsPred φ (stateConcretization compIso 𝒩ₖ) ↔
      existsPred φ (stateConcretization compIso 𝒩₀) :=
  existsPred_stateConcretization_iff_of_symbreakSteps isExtCompPair_extIso_compIso hsteps

/-- Single-step preservation of pairwise-disjoint node concretizations in
`symbreak(φ, extIso, compIso)`. -/
theorem pairwiseDisjoint_compIso_of_symbreakStep {φ : Finset (Finset (Fin n)) → Prop}
    {𝒩 𝒩' : Finset (Node n)} (hstep : SymbreakStep φ extIso compIso 𝒩 𝒩')
    (hdisj : (𝒩 : Set (Node n)).PairwiseDisjoint (Node.concretization compIso)) :
    (𝒩' : Set (Node n)).PairwiseDisjoint (Node.concretization compIso) :=
  pairwiseDisjoint_of_symbreakStep isExtCompPair_extIso_compIso hstep hdisj

/-- Multi-step preservation of pairwise-disjoint node concretizations in
`symbreak(φ, extIso, compIso)`. -/
theorem pairwiseDisjoint_compIso_of_symbreakSteps {φ : Finset (Finset (Fin n)) → Prop}
    {k : ℕ} {𝒩₀ 𝒩ₖ : Finset (Node n)} (hsteps : SymbreakSteps φ extIso compIso k 𝒩₀ 𝒩ₖ)
    (hdisj : (𝒩₀ : Set (Node n)).PairwiseDisjoint (Node.concretization compIso)) :
    (𝒩ₖ : Set (Node n)).PairwiseDisjoint (Node.concretization compIso) :=
  pairwiseDisjoint_of_symbreakSteps isExtCompPair_extIso_compIso hsteps hdisj

/-- Strong normalization (`Relation.IsTerminating`) of `symbreak(φ, extIso, compIso)`. -/
theorem isTerminating_symbreakStep_iso {φ : Finset (Finset (Fin n)) → Prop} :
    Relation.IsTerminating (SymbreakStep φ (extIso (n := n)) (compIso (n := n))) :=
  isTerminating_symbreakStep isExtCompPair_extIso_compIso

end ExtIsoAndCompIso

/-! ### 2. Singleton-family symmetry-breaking example on `Fin n` -/

section SingletonExample

variable {n : ℕ}

private lemma map_finsetCongr_singleton_singleton (π : Fin n ≃ Fin n) (i : Fin n) :
    ({{i}} : Finset (Finset (Fin n))).map π.finsetCongr.toEmbedding = {{π i}} := by
  ext s
  simp only [Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply,
    exists_eq_left]
  exact ⟨fun h ↦ h ▸ by ext x; simp, fun h ↦ h ▸ by ext x; simp⟩

/-- The isomorphism equivalence class of the singleton-singleton family `{{i}}` on `Fin n` consists
of all families `{{j}}` for `j : Fin n`. -/
theorem isoClass_singleton_singleton (i : Fin n) :
    isoClass ({{i}} : Finset (Finset (Fin n))) =
      Finset.univ.image (fun j : Fin n ↦ ({{j}} : Finset (Finset (Fin n)))) := by
  ext g
  simp only [mem_isoClass, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hiso ↦ ?_, ?_⟩
  · obtain ⟨π, rfl⟩ := Finset.familyIsomorphic_iff.mp hiso
    exact ⟨π i, (map_finsetCongr_singleton_singleton π i).symm⟩
  · rintro ⟨j, rfl⟩
    refine Finset.familyIsomorphic_iff.mpr ⟨Equiv.swap i j, ?_⟩
    rw [map_finsetCongr_singleton_singleton, Equiv.swap_apply_left]

/-- A family `g` belongs to `compIso {{i}}` if and only if `g` contains `{j}` for some
`j : Fin n`. -/
theorem mem_compIso_singleton_singleton_iff (i : Fin n) (g : Finset (Finset (Fin n))) :
    g ∈ compIso {{i}} ↔ ∃ j : Fin n, {j} ∈ g := by
  rw [mem_compIso_iff_isoClass, isoClass_singleton_singleton]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
    Finset.singleton_subset_iff]

/-- Any two singleton-singleton families `{{i}}` and `{{j}}` on `Fin n` have equal
isomorphism-closed completions. -/
theorem compIso_singleton_singleton_eq (i j : Fin n) :
    compIso ({{i}} : Finset (Finset (Fin n))) = compIso {{j}} := by
  ext g; rw [mem_compIso_singleton_singleton_iff, mem_compIso_singleton_singleton_iff]

/-- The root node `⟨∅, ∅⟩` admits branching on `{{i}}` under `(extIso, compIso)` for every
`i : Fin n`. -/
theorem canBranch_root_singleton_singleton (i : Fin n) :
    CanBranch extIso compIso (⟨∅, ∅⟩ : Node n) {{i}} := by
  rw [canBranch_iff]; dsimp only
  refine ⟨mem_extIso.mpr ⟨{i}, Finset.notMem_empty _, ?_⟩, fun hsub ↦ ?_⟩
  · ext s; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
  · rw [compSet_empty, Finset.subset_empty] at hsub
    have hmem : ({{i}} : Finset (Finset (Fin n))) ∈ compIso {{i}} := self_mem_compIso _
    rw [hsub] at hmem; exact Finset.notMem_empty _ hmem

/-- One-step `BranchStep` from `{⟨∅, ∅⟩}` on `{{i}}` spawns `⟨{{i}}, ∅⟩` and `⟨∅, {{{i}}}⟩`. -/
theorem branchStep_root_singleton_singleton (i : Fin n) :
    BranchStep extIso compIso {(⟨∅, ∅⟩ : Node n)} {⟨{{i}}, ∅⟩, ⟨∅, {{{i}}}⟩} := by
  refine branchStep_iff.mpr ⟨⟨∅, ∅⟩, Finset.mem_singleton_self _, {{i}},
    canBranch_root_singleton_singleton i, ?_⟩
  rw [Finset.erase_singleton, Finset.empty_union, Node.branchLeft_def, Node.branchRight_def]
  dsimp only
  have hins :
      insert ({{i}} : Finset (Finset (Fin n)))
        (∅ : Finset (Finset (Finset (Fin n)))) = {{{i}}} := by
    ext f; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
  rw [hins]

/-- Concretization of the right child `⟨∅, {{{i}}}⟩` under `compIso` consists precisely of all
families on `Fin n` that contain no singleton set. -/
theorem mem_concretization_ban_singleton_singleton_iff (i : Fin n)
    (g : Finset (Finset (Fin n))) :
    g ∈ (⟨∅, {{{i}}}⟩ : Node n).concretization compIso ↔ ∀ k : Fin n, {k} ∉ g := by
  rw [Node.mem_concretization]; dsimp only
  rw [compIso_empty, compSet_singleton, mem_compIso_singleton_singleton_iff]
  simp only [Finset.mem_univ, true_and, not_exists]

/-- Once `{{i}}` is banned in `N₂ = ⟨∅, {{{i}}}⟩`, `N₂` does not admit branching on `{{j}}` for any
`j : Fin n`, because `compIso {{j}} = compIso {{i}}` is already contained in `compSet compIso` of
the banned set. -/
theorem not_canBranch_ban_singleton_singleton (i j : Fin n) :
    ¬ CanBranch extIso compIso (⟨∅, {{{i}}}⟩ : Node n) {{j}} := by
  intro hcan; apply (canBranch_iff.mp hcan).2; dsimp only
  rw [compSet_singleton, compIso_singleton_singleton_eq j i]

/-- For `2 ≤ n`, branching the root node `⟨∅, ∅⟩` on `{{0}}` produces distinct singleton-singleton
extensions `{{0}} ≠ {{1}}` while simultaneously blocking `⟨∅, {{{0}}}⟩` from branching on
`{{1}}`. -/
theorem singleton_symmetry_reduction_of_two_le (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    ({{i₀}} : Finset (Finset (Fin n))) ≠ {{i₁}} ∧
      CanBranch extIso compIso (⟨∅, ∅⟩ : Node n) {{i₀}} ∧
      ¬ CanBranch extIso compIso (⟨∅, {{{i₀}}}⟩ : Node n) {{i₁}} := by
  intro i₀ i₁
  refine ⟨fun hEq ↦ ?_, canBranch_root_singleton_singleton i₀,
    not_canBranch_ban_singleton_singleton i₀ i₁⟩
  have hmem : ({i₀} : Finset (Fin n)) ∈ ({{i₁}} : Finset (Finset (Fin n))) :=
    hEq ▸ Finset.mem_singleton_self {i₀}
  exact Nat.zero_ne_one
    (congrArg Fin.val (Finset.singleton_injective (Finset.mem_singleton.mp hmem)))

end SingletonExample

/-! ### 3. Concretization cardinality decrease and non-banned child invariant -/

section CardinalityDecreaseAndInvariant

variable {n : ℕ}

/-- If `N.curr ∈ compSet compIso N.banned`, then `N` has empty concretization under `compIso`. -/
theorem concretization_compIso_eq_empty_of_curr_mem {N : Node n}
    (h : N.curr ∈ compSet compIso N.banned) :
    N.concretization compIso = ∅ := by
  obtain ⟨b, hbB, hb⟩ := mem_compSet.mp h
  rw [Node.concretization_def, Finset.sdiff_eq_empty_iff_subset]
  exact (compIso_subset_of_mem_compIso hb).trans (fun g hg ↦ mem_compSet.mpr ⟨b, hbB, hg⟩)

/-- Under `compIso`, a node `N` has empty concretization if and only if `N.curr` belongs to
`compSet compIso N.banned`. -/
theorem concretization_compIso_eq_empty_iff {N : Node n} :
    N.concretization compIso = ∅ ↔ N.curr ∈ compSet compIso N.banned := by
  refine ⟨fun hempty ↦ ?_, concretization_compIso_eq_empty_of_curr_mem⟩
  by_contra hnot
  have hmem : N.curr ∈ N.concretization compIso :=
    Node.mem_concretization.mpr ⟨self_mem_compIso N.curr, hnot⟩
  rw [hempty] at hmem; exact Finset.notMem_empty _ hmem

/-- In `symbreak(φ, extIso, compIso)`, `Branch` cannot be applied to any node `N` whose current
family `N.curr` lies in `compSet compIso N.banned`. -/
theorem not_canBranch_of_curr_mem_compSet_compIso {N : Node n}
    (h : N.curr ∈ compSet compIso N.banned) (p : Finset (Finset (Fin n))) :
    ¬ CanBranch extIso compIso N p :=
  not_canBranch_of_concretization_eq_empty isExtCompPair_extIso_compIso
    (concretization_compIso_eq_empty_of_curr_mem h) p

/-- Applying `Branch` to `N` with `p` under `(extIso, compIso)` never produces a child whose
current family is banned: `p ∉ compSet compIso N.banned` and
`N.curr ∉ compSet compIso (insert p N.banned)`. -/
theorem branch_never_bans_curr {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch extIso compIso N p) :
    p ∉ compSet compIso N.banned ∧ N.curr ∉ compSet compIso (insert p N.banned) := by
  obtain ⟨hp, hnot_sub⟩ := canBranch_iff.mp hcan
  have hp_not_ban : p ∉ compSet compIso N.banned := fun hpB ↦ by
    obtain ⟨b, hbB, hpb⟩ := mem_compSet.mp hpB
    exact hnot_sub ((compIso_subset_of_mem_compIso hpb).trans
      (fun g hg ↦ mem_compSet.mpr ⟨b, hbB, hg⟩))
  have hf_not_ban : N.curr ∉ compSet compIso N.banned :=
    fun hfB ↦ not_canBranch_of_curr_mem_compSet_compIso hfB p hcan
  have hf_not_p : N.curr ∉ compIso p := fun hfp ↦
    (isExtCompPair_extIso_compIso N.curr p hp).not_subset (compIso_subset_of_mem_compIso hfp)
  refine ⟨hp_not_ban, ?_⟩
  rw [compSet_insert, Finset.mem_union]
  exact fun h ↦ h.elim hf_not_p hf_not_ban

/-- Child-node phrasing of `branch_never_bans_curr`: both `N.branchLeft p` and `N.branchRight p`
have current families outside the `compIso` completion of their respective banned sets. -/
theorem branchChildren_curr_notMem_compSet {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch extIso compIso N p) :
    (N.branchLeft p).curr ∉ compSet compIso (N.branchLeft p).banned ∧
      (N.branchRight p).curr ∉ compSet compIso (N.branchRight p).banned := by
  simpa using branch_never_bans_curr hcan

/-- Whenever `CanBranch extIso compIso N p` holds, both child concretizations
`(N.branchLeft p).concretization compIso` and `(N.branchRight p).concretization compIso` are
nonempty (witnessed by `p` and `N.curr`, respectively). -/
theorem branchChildren_concretization_nonempty {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch extIso compIso N p) :
    ((N.branchLeft p).concretization compIso).Nonempty ∧
      ((N.branchRight p).concretization compIso).Nonempty := by
  obtain ⟨hp_ban, hf_ban⟩ := branch_never_bans_curr hcan
  exact ⟨⟨p, Node.mem_concretization.mpr ⟨self_mem_compIso p, hp_ban⟩⟩,
    ⟨N.curr, Node.mem_concretization.mpr ⟨self_mem_compIso N.curr, hf_ban⟩⟩⟩

/-- When `CanBranch extIso compIso N p` holds, the left child `N.branchLeft p` has positive
concretization cardinality under `compIso`. -/
theorem card_concretization_branchLeft_pos {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch extIso compIso N p) :
    0 < #((N.branchLeft p).concretization compIso) :=
  (branchChildren_concretization_nonempty hcan).1.card_pos

/-- When `CanBranch extIso compIso N p` holds, the right child `N.branchRight p` has positive
concretization cardinality under `compIso`. -/
theorem card_concretization_branchRight_pos {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch extIso compIso N p) :
    0 < #((N.branchRight p).concretization compIso) :=
  (branchChildren_concretization_nonempty hcan).2.card_pos

/-- When `CanBranch extIso compIso N p` holds, `#((N.branchLeft p).concretization compIso)` is
strictly smaller than `#(N.concretization compIso)`. -/
theorem card_concretization_branchLeft_lt {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch extIso compIso N p) :
    #((N.branchLeft p).concretization compIso) < #(N.concretization compIso) := by
  have hunion := hcan.children_concretization_union isExtCompPair_extIso_compIso
  have hdisj := disjoint_children_concretization compIso N p
  have hsum : #((N.branchLeft p).concretization compIso) +
      #((N.branchRight p).concretization compIso) = #(N.concretization compIso) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hposR := card_concretization_branchRight_pos hcan; omega

/-- When `CanBranch extIso compIso N p` holds, `#((N.branchRight p).concretization compIso)` is
strictly smaller than `#(N.concretization compIso)`. -/
theorem card_concretization_branchRight_lt {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch extIso compIso N p) :
    #((N.branchRight p).concretization compIso) < #(N.concretization compIso) := by
  have hunion := hcan.children_concretization_union isExtCompPair_extIso_compIso
  have hdisj := disjoint_children_concretization compIso N p
  have hsum : #((N.branchLeft p).concretization compIso) +
      #((N.branchRight p).concretization compIso) = #(N.concretization compIso) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hposL := card_concretization_branchLeft_pos hcan; omega

/-- Branching any node `N` under `(extIso, compIso)` strictly decreases the concretization
cardinalities of both children `N.branchLeft p` and `N.branchRight p`. -/
theorem card_concretization_branchChildren_lt {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch extIso compIso N p) :
    #((N.branchLeft p).concretization compIso) < #(N.concretization compIso) ∧
      #((N.branchRight p).concretization compIso) < #(N.concretization compIso) :=
  ⟨card_concretization_branchLeft_lt hcan, card_concretization_branchRight_lt hcan⟩

end CardinalityDecreaseAndInvariant

/-! ### 4. Family assignments, node-restricted predicates, and SAT/CNF & ILP encodings -/

section ConstraintEncodings

variable {n : ℕ}

/-- Boolean subset-indicator assignment `A_g : Finset (Fin n) → Bool` of a family `g`, assigning
`true` to `s` if and only if `s ∈ g`. -/
def familyAssignment (g : Finset (Finset (Fin n))) : Finset (Fin n) → Bool :=
  fun s ↦ decide (s ∈ g)
theorem familyAssignment_def (g : Finset (Finset (Fin n))) :
    familyAssignment g = fun s ↦ decide (s ∈ g) := rfl
@[simp, grind =]
theorem familyAssignment_apply_eq_true_iff {g : Finset (Finset (Fin n))} {s : Finset (Fin n)} :
    familyAssignment g s = true ↔ s ∈ g := decide_eq_true_iff
@[simp, grind =]
theorem familyAssignment_apply_eq_false_iff {g : Finset (Finset (Fin n))} {s : Finset (Fin n)} :
    familyAssignment g s = false ↔ s ∉ g := decide_eq_false_iff_not

/-- Canonical bijection between set families `Finset (Finset (Fin n))` and Boolean subset
assignments `Finset (Fin n) → Bool`. -/
def familyAssignmentEquiv (n : ℕ) : Finset (Finset (Fin n)) ≃ (Finset (Fin n) → Bool) where
  toFun := familyAssignment
  invFun A := {s ∈ Finset.univ | A s = true}
  left_inv g := by ext s; simp
  right_inv A := by ext s; exact Bool.eq_iff_iff.mpr (by simp)
@[simp]
theorem familyAssignmentEquiv_apply (g : Finset (Finset (Fin n))) :
    familyAssignmentEquiv n g = familyAssignment g := rfl
@[simp]
theorem familyAssignmentEquiv_symm_apply (A : Finset (Fin n) → Bool) :
    (familyAssignmentEquiv n).symm A =
      {s ∈ (Finset.univ : Finset (Finset (Fin n))) | A s = true} := rfl

/-- Injectivity of `familyAssignment`: distinct families induce distinct Boolean assignments. -/
theorem familyAssignment_injective : Function.Injective (familyAssignment (n := n)) :=
  (familyAssignmentEquiv n).injective

/-- Family predicate generated by a set `K` of allowed Boolean subset assignments: `g` satisfies
`predOfConstraints K` iff `familyAssignment g ∈ K`. -/
def predOfConstraints (K : Set (Finset (Fin n) → Bool)) (g : Finset (Finset (Fin n))) : Prop :=
  familyAssignment g ∈ K
theorem predOfConstraints_def (K : Set (Finset (Fin n) → Bool)) (g : Finset (Finset (Fin n))) :
    predOfConstraints K g = (familyAssignment g ∈ K) := rfl
@[simp, grind =]
theorem predOfConstraints_iff {K : Set (Finset (Fin n) → Bool)} {g : Finset (Finset (Fin n))} :
    predOfConstraints K g ↔ familyAssignment g ∈ K := Iff.rfl

/-- Restriction `φ_N` of a family predicate `φ` to a partitioning node `N = ⟨f, B⟩`, requiring
`φ g`, `N.curr ⊆ g`, and `g ∉ compSet compIso N.banned`. -/
def nodePred (φ : Finset (Finset (Fin n)) → Prop) (N : Node n)
    (g : Finset (Finset (Fin n))) : Prop :=
  φ g ∧ N.curr ⊆ g ∧ g ∉ compSet compIso N.banned
theorem nodePred_def (φ : Finset (Finset (Fin n)) → Prop) (N : Node n)
    (g : Finset (Finset (Fin n))) :
    nodePred φ N g = (φ g ∧ N.curr ⊆ g ∧ g ∉ compSet compIso N.banned) := rfl
@[simp, grind =]
theorem nodePred_iff {φ : Finset (Finset (Fin n)) → Prop} {N : Node n}
    {g : Finset (Finset (Fin n))} :
    nodePred φ N g ↔ φ g ∧ N.curr ⊆ g ∧ g ∉ compSet compIso N.banned := Iff.rfl

/-- Every family satisfying `nodePred φ N g` belongs to `N.concretization compIso`. -/
theorem mem_concretization_compIso_of_nodePred {φ : Finset (Finset (Fin n)) → Prop} {N : Node n}
    {g : Finset (Finset (Fin n))} (h : nodePred φ N g) :
    g ∈ N.concretization compIso :=
  Node.mem_concretization.mpr ⟨mem_compIso_of_subset h.2.1, h.2.2⟩

/-- Positive-literal conjunction `α_f(A) = ⋀_{s ∈ f} v_s` enforcing that `A` assigns `true` to
every set `s ∈ f`. -/
def alphaFormula (f : Finset (Finset (Fin n))) (A : Finset (Fin n) → Bool) : Bool :=
  decide (∀ s ∈ f, A s = true)
theorem alphaFormula_def (f : Finset (Finset (Fin n))) (A : Finset (Fin n) → Bool) :
    alphaFormula f A = decide (∀ s ∈ f, A s = true) := rfl
@[simp, grind =]
theorem alphaFormula_eq_true_iff {f : Finset (Finset (Fin n))} {A : Finset (Fin n) → Bool} :
    alphaFormula f A = true ↔ ∀ s ∈ f, A s = true := decide_eq_true_iff

/-- Evaluating `alphaFormula f` on `familyAssignment g` yields `true` iff `f ⊆ g`. -/
theorem alphaFormula_familyAssignment_eq_true_iff {f g : Finset (Finset (Fin n))} :
    alphaFormula f (familyAssignment g) = true ↔ f ⊆ g := by
  simp only [alphaFormula_eq_true_iff, familyAssignment_apply_eq_true_iff]
  exact Finset.subset_iff.symm

/-- Banned-family CNF formula `β_B(A) = ⋀_{b ∈ B} ⋀_{b' ∈ [b]} ⋁_{s ∈ b'} ¬v_s` enforcing that `A`
excludes at least one set from every isomorphic copy `b'` of every banned family `b ∈ B`. -/
noncomputable def betaFormula (B : Finset (Finset (Finset (Fin n))))
    (A : Finset (Fin n) → Bool) : Bool :=
  decide (∀ b ∈ B, ∀ b' ∈ isoClass b, ∃ s ∈ b', A s = false)
theorem betaFormula_def (B : Finset (Finset (Finset (Fin n)))) (A : Finset (Fin n) → Bool) :
    betaFormula B A = decide (∀ b ∈ B, ∀ b' ∈ isoClass b, ∃ s ∈ b', A s = false) := rfl
@[simp, grind =]
theorem betaFormula_eq_true_iff {B : Finset (Finset (Finset (Fin n)))}
    {A : Finset (Fin n) → Bool} :
    betaFormula B A = true ↔ ∀ b ∈ B, ∀ b' ∈ isoClass b, ∃ s ∈ b', A s = false :=
  decide_eq_true_iff

/-- Evaluating `betaFormula B` on `familyAssignment g` yields `true` iff `g ∉ compSet compIso B`. -/
theorem betaFormula_familyAssignment_eq_true_iff {B : Finset (Finset (Finset (Fin n)))}
    {g : Finset (Finset (Fin n))} :
    betaFormula B (familyAssignment g) = true ↔ g ∉ compSet compIso B := by
  simp only [betaFormula_eq_true_iff, familyAssignment_apply_eq_false_iff, mem_compSet,
    mem_compIso_iff_isoClass, not_exists, not_and, Finset.not_subset]

/-- Node-restricted propositional formula `ψ_N = ψ ∧ α_{N.curr} ∧ β_{N.banned}` on subset
assignments `Finset (Fin n) → Bool`. -/
noncomputable def psiNode (ψ : (Finset (Fin n) → Bool) → Bool) (N : Node n)
    (A : Finset (Fin n) → Bool) : Bool :=
  ψ A && alphaFormula N.curr A && betaFormula N.banned A
theorem psiNode_def (ψ : (Finset (Fin n) → Bool) → Bool) (N : Node n)
    (A : Finset (Fin n) → Bool) :
    psiNode ψ N A = (ψ A && alphaFormula N.curr A && betaFormula N.banned A) := rfl

/-- Evaluating `psiNode ψ N` on `familyAssignment g` yields `true` iff `ψ (familyAssignment g)` is
`true`, `N.curr ⊆ g`, and `g ∉ compSet compIso N.banned`. -/
theorem psiNode_familyAssignment_eq_true_iff {ψ : (Finset (Fin n) → Bool) → Bool} {N : Node n}
    {g : Finset (Finset (Fin n))} :
    psiNode ψ N (familyAssignment g) = true ↔
      ψ (familyAssignment g) = true ∧ N.curr ⊆ g ∧ g ∉ compSet compIso N.banned := by
  rw [psiNode_def, Bool.and_eq_true, Bool.and_eq_true, alphaFormula_familyAssignment_eq_true_iff,
    betaFormula_familyAssignment_eq_true_iff, and_assoc]

/-- If `ψ` generates the family predicate `φ`, then `psiNode ψ N` generates `nodePred φ N`. -/
theorem predOfConstraints_psiNode (ψ : (Finset (Fin n) → Bool) → Bool) (N : Node n) :
    predOfConstraints {A | psiNode ψ N A = true} =
      nodePred (predOfConstraints {A | ψ A = true}) N := by
  ext g
  simp only [predOfConstraints_iff, Set.mem_ofPred_eq, nodePred_iff,
    psiNode_familyAssignment_eq_true_iff]

/-- Node-restricted propositional formula `psiNodeAux` when `ψ` also depends on auxiliary Boolean
variables `Aux` (such as downward-closure or cardinality-counter variables), conjoining `α_{N.curr}`
and `β_{N.banned}` on the subset-variable coordinates. -/
noncomputable def psiNodeAux {Aux : Type*} (ψ : ((Finset (Fin n) ⊕ Aux) → Bool) → Bool)
    (N : Node n) (fullA : (Finset (Fin n) ⊕ Aux) → Bool) : Bool :=
  ψ fullA && alphaFormula N.curr (fullA ∘ Sum.inl) && betaFormula N.banned (fullA ∘ Sum.inl)
theorem psiNodeAux_def {Aux : Type*} (ψ : ((Finset (Fin n) ⊕ Aux) → Bool) → Bool)
    (N : Node n) (fullA : (Finset (Fin n) ⊕ Aux) → Bool) :
    psiNodeAux ψ N fullA =
      (ψ fullA && alphaFormula N.curr (fullA ∘ Sum.inl) &&
        betaFormula N.banned (fullA ∘ Sum.inl)) := rfl

/-- Partial-assignment extension theorem: if `φ` is generated by the subset assignments `A` that
extend via some `aux : Aux → Bool` to a satisfying assignment of `ψ`, then `psiNodeAux ψ N`
generates `nodePred φ N`. -/
theorem predOfConstraints_psiNodeAux {Aux : Type*} (ψ : ((Finset (Fin n) ⊕ Aux) → Bool) → Bool)
    (N : Node n) :
    predOfConstraints {A | ∃ aux : Aux → Bool, psiNodeAux ψ N (Sum.elim A aux) = true} =
      nodePred (predOfConstraints {A | ∃ aux : Aux → Bool, ψ (Sum.elim A aux) = true}) N := by
  ext g
  have hcomp : ∀ aux : Aux → Bool, Sum.elim (familyAssignment g) aux ∘ Sum.inl =
      familyAssignment g := fun _ ↦ rfl
  simp only [predOfConstraints_iff, Set.mem_ofPred_eq, nodePred_iff, psiNodeAux_def,
    Bool.and_eq_true, hcomp, alphaFormula_familyAssignment_eq_true_iff,
    betaFormula_familyAssignment_eq_true_iff]
  exact ⟨fun ⟨aux, ⟨hψ, hα⟩, hβ⟩ ↦ ⟨⟨aux, hψ⟩, hα, hβ⟩,
    fun ⟨⟨aux, hψ⟩, hα, hβ⟩ ↦ ⟨aux, ⟨hψ, hα⟩, hβ⟩⟩

private lemma boolConj_image_evalClause_eq_true_iff {d : ℕ}
    (Cs : Finset (Finset (BooleanFunction.Literal d))) (z : Fin d → Bool) :
    BooleanFunction.boolConj (Cs.image BooleanFunction.evalClause) z = true ↔
      ∀ C ∈ Cs, BooleanFunction.evalClause C z = true := by
  simp only [BooleanFunction.boolConj_eq_true_iff, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- Canonical variable indexing `Finset (Fin n) ≃ Fin (Fintype.card (Finset (Fin n)))` mapping each
subset `s ⊆ [n]` to a `BooleanFunction.Literal` coordinate index. -/
noncomputable def subsetVarIndex (n : ℕ) :
    Finset (Fin n) ≃ Fin (Fintype.card (Finset (Fin n))) :=
  Fintype.equivFin (Finset (Fin n))

/-- Explicit unit positive clauses `{{v_s} | s ∈ f}` in
`BooleanFunction.Literal (Fintype.card (Finset (Fin n)))` encoding `α_f`. -/
noncomputable def alphaClauses (f : Finset (Finset (Fin n))) :
    Finset (Finset (BooleanFunction.Literal (Fintype.card (Finset (Fin n))))) :=
  f.image (fun s ↦ {⟨subsetVarIndex n s, true⟩})
theorem alphaClauses_def (f : Finset (Finset (Fin n))) :
    alphaClauses f = f.image (fun s ↦ {⟨subsetVarIndex n s, true⟩}) := rfl

/-- Evaluating the CNF clause conjunction `BooleanFunction.boolConj` of `alphaClauses f` at any
indexed assignment `z` agrees with `alphaFormula f (z ∘ subsetVarIndex n)`. -/
theorem boolConj_alphaClauses_apply (f : Finset (Finset (Fin n)))
    (z : Fin (Fintype.card (Finset (Fin n))) → Bool) :
    BooleanFunction.boolConj ((alphaClauses f).image BooleanFunction.evalClause) z =
      alphaFormula f (z ∘ subsetVarIndex n) := by
  apply Bool.eq_iff_iff.mpr
  rw [boolConj_image_evalClause_eq_true_iff, alphaClauses_def]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    BooleanFunction.evalClause_eq_true_iff, Finset.mem_singleton, exists_eq_left,
    BooleanFunction.Literal.eval_mk_true, alphaFormula_eq_true_iff, Function.comp_apply]

/-- Evaluating the CNF clause conjunction of `alphaClauses f` at `A ∘ (subsetVarIndex n).symm`
equals `alphaFormula f A`. -/
theorem boolConj_alphaClauses_comp_symm (f : Finset (Finset (Fin n)))
    (A : Finset (Fin n) → Bool) :
    BooleanFunction.boolConj ((alphaClauses f).image BooleanFunction.evalClause)
        (A ∘ (subsetVarIndex n).symm) = alphaFormula f A := by
  rw [boolConj_alphaClauses_apply]; congr 1; ext s; simp

/-- Explicit negative clauses `{{¬v_s | s ∈ b'} | b ∈ B, b' ∈ [b]}` in
`BooleanFunction.Literal (Fintype.card (Finset (Fin n)))` encoding `β_B`. -/
noncomputable def betaClauses (B : Finset (Finset (Finset (Fin n)))) :
    Finset (Finset (BooleanFunction.Literal (Fintype.card (Finset (Fin n))))) :=
  B.biUnion (fun b ↦ (isoClass b).image (fun b' ↦ b'.image (fun s ↦ ⟨subsetVarIndex n s, false⟩)))
theorem betaClauses_def (B : Finset (Finset (Finset (Fin n)))) :
    betaClauses B = B.biUnion (fun b ↦
      (isoClass b).image (fun b' ↦ b'.image (fun s ↦ ⟨subsetVarIndex n s, false⟩))) := rfl

private lemma evalClause_negImage_eq_true_iff (b' : Finset (Finset (Fin n)))
    (z : Fin (Fintype.card (Finset (Fin n))) → Bool) :
    BooleanFunction.evalClause (b'.image (fun s ↦ ⟨subsetVarIndex n s, false⟩)) z = true ↔
      ∃ s ∈ b', z (subsetVarIndex n s) = false := by
  simp only [BooleanFunction.evalClause_eq_true_iff, Finset.mem_image, exists_exists_and_eq_and,
    BooleanFunction.Literal.eval_mk_false, Bool.not_eq_true']

/-- Evaluating the CNF clause conjunction `BooleanFunction.boolConj` of `betaClauses B` at any
indexed assignment `z` agrees with `betaFormula B (z ∘ subsetVarIndex n)`. -/
theorem boolConj_betaClauses_apply (B : Finset (Finset (Finset (Fin n))))
    (z : Fin (Fintype.card (Finset (Fin n))) → Bool) :
    BooleanFunction.boolConj ((betaClauses B).image BooleanFunction.evalClause) z =
      betaFormula B (z ∘ subsetVarIndex n) := by
  apply Bool.eq_iff_iff.mpr
  rw [boolConj_image_evalClause_eq_true_iff, betaClauses_def, betaFormula_eq_true_iff]
  simp only [Finset.mem_biUnion, Finset.mem_image, Function.comp_apply]
  exact ⟨fun h b hb b' hb' ↦ (evalClause_negImage_eq_true_iff b' z).mp (h _ ⟨b, hb, b', hb', rfl⟩),
    fun h _ ⟨b, hb, b', hb', hEq⟩ ↦
      hEq ▸ (evalClause_negImage_eq_true_iff b' z).mpr (h b hb b' hb')⟩

/-- Evaluating the CNF clause conjunction of `betaClauses B` at `A ∘ (subsetVarIndex n).symm`
equals `betaFormula B A`. -/
theorem boolConj_betaClauses_comp_symm (B : Finset (Finset (Finset (Fin n))))
    (A : Finset (Fin n) → Bool) :
    BooleanFunction.boolConj ((betaClauses B).image BooleanFunction.evalClause)
        (A ∘ (subsetVarIndex n).symm) = betaFormula B A := by
  rw [boolConj_betaClauses_apply]; congr 1; ext s; simp

/-- Binary `{0, 1}` integer indicator vector `v_g : Finset (Fin n) → ℤ` of a family `g`, assigning
`1` to `s ∈ g` and `0` to `s ∉ g`. -/
def familyIntVec (g : Finset (Finset (Fin n))) : Finset (Fin n) → ℤ :=
  fun s ↦ if s ∈ g then 1 else 0
theorem familyIntVec_def (g : Finset (Finset (Fin n))) :
    familyIntVec g = fun s ↦ if s ∈ g then 1 else 0 := rfl
theorem familyIntVec_apply (g : Finset (Finset (Fin n))) (s : Finset (Fin n)) :
    familyIntVec g s = if s ∈ g then 1 else 0 := rfl

/-- Every coordinate of `familyIntVec g` takes values in `{0, 1}`. -/
theorem familyIntVec_eq_zero_or_one (g : Finset (Finset (Fin n))) (s : Finset (Fin n)) :
    familyIntVec g s = 0 ∨ familyIntVec g s = 1 := by
  rw [familyIntVec_apply]; split_ifs <;> simp

/-- Injectivity of `familyIntVec` on `Finset (Finset (Fin n))`. -/
theorem familyIntVec_injective : Function.Injective (familyIntVec (n := n)) := by
  intro g₁ g₂ hEq; ext s
  have hs := congrFun hEq s
  by_cases h₁ : s ∈ g₁ <;> by_cases h₂ : s ∈ g₂ <;> simp [familyIntVec_apply, h₁, h₂] at hs ⊢

/-- Integer linear constraints corresponding to a node `N = ⟨f, B⟩` over binary variables
`v : Finset (Fin n) → ℤ`: `v s = 1` for all `s ∈ N.curr`, and `∑ s ∈ b', v s ≤ (#b' : ℤ) - 1` for
all `b ∈ N.banned` and `b' ∈ isoClass b` (using `ℤ` subtraction so `b' = ∅` correctly yields the
unsatisfiable inequality `0 ≤ -1`). -/
def NodeILPConstraints (N : Node n) (v : Finset (Fin n) → ℤ) : Prop :=
  (∀ s ∈ N.curr, v s = 1) ∧
    ∀ b ∈ N.banned, ∀ b' ∈ isoClass b, (∑ s ∈ b', v s) ≤ (#b' : ℤ) - 1
theorem nodeILPConstraints_def (N : Node n) (v : Finset (Fin n) → ℤ) :
    NodeILPConstraints N v =
      ((∀ s ∈ N.curr, v s = 1) ∧
        ∀ b ∈ N.banned, ∀ b' ∈ isoClass b, (∑ s ∈ b', v s) ≤ (#b' : ℤ) - 1) := rfl
@[simp, grind =]
theorem nodeILPConstraints_iff {N : Node n} {v : Finset (Fin n) → ℤ} :
    NodeILPConstraints N v ↔
      (∀ s ∈ N.curr, v s = 1) ∧
        ∀ b ∈ N.banned, ∀ b' ∈ isoClass b, (∑ s ∈ b', v s) ≤ (#b' : ℤ) - 1 := Iff.rfl

private lemma sum_familyIntVec_eq_card_inter (b' g : Finset (Finset (Fin n))) :
    (∑ s ∈ b', familyIntVec g s) = (#(b' ∩ g) : ℤ) := by
  have hfilter : {s ∈ b' | s ∈ g} = b' ∩ g := by ext s; simp
  rw [familyIntVec_def, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    hfilter, nsmul_eq_mul, mul_one]

/-- The 0-1 indicator vector `familyIntVec g` satisfies `NodeILPConstraints N` if and only if
`N.curr ⊆ g` and `g ∉ compSet compIso N.banned`. -/
theorem nodeILPConstraints_familyIntVec_iff {N : Node n} {g : Finset (Finset (Fin n))} :
    NodeILPConstraints N (familyIntVec g) ↔ N.curr ⊆ g ∧ g ∉ compSet compIso N.banned := by
  rw [nodeILPConstraints_iff]
  have hleft : (∀ s ∈ N.curr, familyIntVec g s = 1) ↔ N.curr ⊆ g := by
    rw [Finset.subset_iff]; refine forall₂_congr fun s _ ↦ ?_
    rw [familyIntVec_apply]; split_ifs with hsg <;> simp [hsg]
  have hright :
      (∀ b ∈ N.banned, ∀ b' ∈ isoClass b, (∑ s ∈ b', familyIntVec g s) ≤ (#b' : ℤ) - 1) ↔
        g ∉ compSet compIso N.banned := by
    simp only [sum_familyIntVec_eq_card_inter, mem_compSet, mem_compIso_iff_isoClass, not_exists,
      not_and]
    refine forall₂_congr fun b _ ↦ forall₂_congr fun b' _ ↦ ⟨fun hle hsub ↦ ?_, fun hnot ↦ ?_⟩
    · rw [Finset.inter_eq_left.mpr hsub] at hle; omega
    · have hlt : #(b' ∩ g) < #b' := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun hEq ↦ hnot (hEq ▸ Finset.inter_subset_right)⟩)
      omega
  rw [hleft, hright]

/-- If an ILP feasibility or optimality predicate `Ω` generates `φ` via `φ g ↔ Ω (familyIntVec g)`,
then conjoining `NodeILPConstraints N` generates `nodePred φ N`. -/
theorem ilp_with_nodeILPConstraints_iff {Ω : (Finset (Fin n) → ℤ) → Prop}
    {φ : Finset (Finset (Fin n)) → Prop} (hΩ : ∀ g, φ g ↔ Ω (familyIntVec g)) (N : Node n)
    (g : Finset (Finset (Fin n))) :
    Ω (familyIntVec g) ∧ NodeILPConstraints N (familyIntVec g) ↔ nodePred φ N g := by
  rw [← hΩ g, nodeILPConstraints_familyIntVec_iff, nodePred_iff]

end ConstraintEncodings

/-! ### 5. Soundness and completeness of node pruning and symmetry-refined node predicates -/

section PruningAndSymmetryRefinement

variable {n : ℕ}

/-- Isomorphism invariance of `compSet compIso B`: if `g₁` and `g₂` are isomorphic families and
`g₁ ∈ compSet compIso B`, then `g₂ ∈ compSet compIso B`. -/
theorem mem_compSet_compIso_of_familyIsomorphic {B : Finset (Finset (Finset (Fin n)))}
    {g₁ g₂ : Finset (Finset (Fin n))} (hiso : Finset.FamilyIsomorphic g₁ g₂)
    (hmem : g₁ ∈ compSet compIso B) :
    g₂ ∈ compSet compIso B := by
  obtain ⟨b, hbB, hg₁b⟩ := mem_compSet.mp hmem
  exact mem_compSet.mpr ⟨b, hbB,
    compIso_subset_of_mem_compIso hg₁b (mem_compIso.mpr ⟨g₂, hiso, Finset.Subset.rfl⟩)⟩

/-- Equivalence phrasing of `mem_compSet_compIso_of_familyIsomorphic` for isomorphic families
`g₁` and `g₂`. -/
theorem mem_compSet_compIso_iff_of_familyIsomorphic {B : Finset (Finset (Finset (Fin n)))}
    {g₁ g₂ : Finset (Finset (Fin n))} (hiso : Finset.FamilyIsomorphic g₁ g₂) :
    g₁ ∈ compSet compIso B ↔ g₂ ∈ compSet compIso B :=
  ⟨mem_compSet_compIso_of_familyIsomorphic hiso,
    mem_compSet_compIso_of_familyIsomorphic hiso.symm⟩

/-- Node pruning characterization: for any isomorphism-invariant predicate `φ` and node `N`,
`existsPred φ (N.concretization compIso)` holds if and only if `nodePred φ N` is satisfiable. -/
theorem existsPred_concretization_compIso_iff_isSatisfiable_nodePred
    {φ : Finset (Finset (Fin n)) → Prop} (hinv : IsIsoInvariant φ) (N : Node n) :
    existsPred φ (N.concretization compIso) ↔ IsSatisfiable (nodePred φ N) := by
  refine ⟨?_, fun ⟨g, hnode⟩ ↦ ⟨g, mem_concretization_compIso_of_nodePred hnode, hnode.1⟩⟩
  rintro ⟨g', hg'mem, hφg'⟩
  obtain ⟨hg'curr, hg'ban⟩ := Node.mem_concretization.mp hg'mem
  obtain ⟨g, hiso, hsub⟩ := exists_familyIsomorphic_superset_of_mem_compIso hg'curr
  exact ⟨g, (isIsoInvariant_iff.mp hinv hiso).mp hφg', hsub,
    fun hgban ↦ hg'ban (mem_compSet_compIso_of_familyIsomorphic hiso.symm hgban)⟩

/-- Unsatisfiability of `nodePred φ N` for an isomorphism-invariant predicate `φ` justifies
pruning `N` from any state `𝒩` containing `N` in `symbreak(φ, extIso, compIso)`. -/
theorem pruneStep_of_not_isSatisfiable_nodePred {φ : Finset (Finset (Fin n)) → Prop}
    (hinv : IsIsoInvariant φ) {𝒩 : Finset (Node n)} {N : Node n} (hN : N ∈ 𝒩)
    (hunsat : ¬ IsSatisfiable (nodePred φ N)) :
    PruneStep φ compIso 𝒩 (𝒩.erase N) :=
  pruneStep_iff.mpr ⟨N, hN,
    mt (existsPred_concretization_compIso_iff_isSatisfiable_nodePred hinv N).mp hunsat, rfl⟩

/-- Sharpness of `IsIsoInvariant φ` in
`existsPred_concretization_compIso_iff_isSatisfiable_nodePred`: on `Fin 2`, there exist a
non-isomorphism-invariant predicate `φ` and a node `N` such that
`existsPred φ (N.concretization compIso)` holds whereas `nodePred φ N` is unsatisfiable. -/
theorem exists_not_isIsoInvariant_counterexample_nodePred :
    ∃ (φ : Finset (Finset (Fin 2)) → Prop) (N : Node 2),
      ¬ IsIsoInvariant φ ∧
        existsPred φ (N.concretization compIso) ∧
        ¬ IsSatisfiable (nodePred φ N) := by
  let s₀ : Finset (Fin 2) := {0}
  let s₁ : Finset (Fin 2) := {1}
  refine ⟨fun g ↦ g = {s₁}, ⟨{s₀}, ∅⟩, fun hinv ↦ ?_, ?_, ?_⟩
  · have hiso : Finset.FamilyIsomorphic ({s₀} : Finset (Finset (Fin 2))) {s₁} := by
      refine mem_isoClass.mp ?_
      rw [isoClass_singleton_singleton]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
    have hs : s₀ = s₁ := Finset.singleton_injective ((isIsoInvariant_iff.mp hinv hiso).mpr rfl)
    have h0 : (0 : Fin 2) ∈ s₁ := hs ▸ Finset.mem_singleton_self 0
    exact absurd (Finset.mem_singleton.mp h0) (by decide)
  · refine ⟨{s₁}, Node.mem_concretization.mpr ⟨?_, by simp⟩, rfl⟩
    rw [mem_compIso_singleton_singleton_iff]; exact ⟨1, Finset.mem_singleton_self s₁⟩
  · rintro ⟨g, rfl, hsub, _⟩
    have hs : s₀ = s₁ := Finset.mem_singleton.mp (hsub (Finset.mem_singleton_self s₀))
    have h0 : (0 : Fin 2) ∈ s₁ := hs ▸ Finset.mem_singleton_self 0
    exact absurd (Finset.mem_singleton.mp h0) (by decide)

/-- Symmetry-refined node predicate `φ_N^p(g) ↔ nodePred φ N g ∧ (g ∈ compIso p → p ⊆ g)`,
requiring any satisfying family containing an isomorphic copy of `p` to contain `p` itself. -/
def nodePredSym (φ : Finset (Finset (Fin n)) → Prop) (N : Node n)
    (p : Finset (Finset (Fin n))) (g : Finset (Finset (Fin n))) : Prop :=
  nodePred φ N g ∧ (g ∈ compIso p → p ⊆ g)
theorem nodePredSym_def (φ : Finset (Finset (Fin n)) → Prop) (N : Node n)
    (p : Finset (Finset (Fin n))) (g : Finset (Finset (Fin n))) :
    nodePredSym φ N p g = (nodePred φ N g ∧ (g ∈ compIso p → p ⊆ g)) := rfl
@[simp, grind =]
theorem nodePredSym_iff {φ : Finset (Finset (Fin n)) → Prop} {N : Node n}
    {p g : Finset (Finset (Fin n))} :
    nodePredSym φ N p g ↔ nodePred φ N g ∧ (g ∈ compIso p → p ⊆ g) := Iff.rfl

/-- Disjunctive symmetry formula
`σ_p(A) = (⋀_{s ∈ p \ N.curr} v_s) ∨ (⋀_{p' ∈ [p]} ⋁_{t ∈ p'} ¬v_t)` for node `N` and `p`. -/
noncomputable def sigmaFormula (N : Node n) (p : Finset (Finset (Fin n)))
    (A : Finset (Fin n) → Bool) : Bool :=
  decide ((∀ s ∈ p \ N.curr, A s = true) ∨ ∀ p' ∈ isoClass p, ∃ t ∈ p', A t = false)
theorem sigmaFormula_def (N : Node n) (p : Finset (Finset (Fin n)))
    (A : Finset (Fin n) → Bool) :
    sigmaFormula N p A =
      decide ((∀ s ∈ p \ N.curr, A s = true) ∨ ∀ p' ∈ isoClass p, ∃ t ∈ p', A t = false) := rfl
@[simp, grind =]
theorem sigmaFormula_eq_true_iff {N : Node n} {p : Finset (Finset (Fin n))}
    {A : Finset (Fin n) → Bool} :
    sigmaFormula N p A = true ↔
      (∀ s ∈ p \ N.curr, A s = true) ∨ ∀ p' ∈ isoClass p, ∃ t ∈ p', A t = false :=
  decide_eq_true_iff

/-- Distributed CNF form `⋀_{s ∈ p \ N.curr} ⋀_{p' ∈ [p]} (v_s ∨ ⋁_{t ∈ p'} ¬v_t)` of the symmetry
constraint `σ_p`. -/
noncomputable def sigmaCNFFormula (N : Node n) (p : Finset (Finset (Fin n)))
    (A : Finset (Fin n) → Bool) : Bool :=
  decide (∀ s ∈ p \ N.curr, ∀ p' ∈ isoClass p, A s = true ∨ ∃ t ∈ p', A t = false)
theorem sigmaCNFFormula_def (N : Node n) (p : Finset (Finset (Fin n)))
    (A : Finset (Fin n) → Bool) :
    sigmaCNFFormula N p A =
      decide (∀ s ∈ p \ N.curr, ∀ p' ∈ isoClass p, A s = true ∨ ∃ t ∈ p', A t = false) := rfl
@[simp, grind =]
theorem sigmaCNFFormula_eq_true_iff {N : Node n} {p : Finset (Finset (Fin n))}
    {A : Finset (Fin n) → Bool} :
    sigmaCNFFormula N p A = true ↔
      ∀ s ∈ p \ N.curr, ∀ p' ∈ isoClass p, A s = true ∨ ∃ t ∈ p', A t = false :=
  decide_eq_true_iff

/-- Distributivity identity equating `sigmaFormula` and its CNF expansion `sigmaCNFFormula`. -/
theorem sigmaFormula_eq_sigmaCNFFormula (N : Node n) (p : Finset (Finset (Fin n)))
    (A : Finset (Fin n) → Bool) :
    sigmaFormula N p A = sigmaCNFFormula N p A := by
  apply Bool.eq_iff_iff.mpr
  simp only [sigmaFormula_eq_true_iff, sigmaCNFFormula_eq_true_iff]
  refine ⟨fun h s hs p' hp' ↦ h.elim (fun hL ↦ Or.inl (hL s hs)) (fun hR ↦ Or.inr (hR p' hp')),
    fun h ↦ ?_⟩
  by_cases hR : ∀ p' ∈ isoClass p, ∃ t ∈ p', A t = false
  · exact Or.inr hR
  · push Not at hR
    obtain ⟨p', hp', hno⟩ := hR
    exact Or.inl fun s hs ↦ (h s hs p' hp').resolve_right fun ⟨t, htp', hAt⟩ ↦ hno t htp' hAt

/-- Under `N.curr ⊆ g`, `sigmaCNFFormula N p` evaluates to `true` on `familyAssignment g` if and
only if `g ∈ compIso p → p ⊆ g`. -/
theorem sigmaCNFFormula_familyAssignment_eq_true_iff {N : Node n}
    {p g : Finset (Finset (Fin n))} (hcurr : N.curr ⊆ g) :
    sigmaCNFFormula N p (familyAssignment g) = true ↔ (g ∈ compIso p → p ⊆ g) := by
  rw [← sigmaFormula_eq_sigmaCNFFormula, sigmaFormula_eq_true_iff]
  have hleft : (∀ s ∈ p \ N.curr, familyAssignment g s = true) ↔ p ⊆ g := by
    simp only [Finset.mem_sdiff, familyAssignment_apply_eq_true_iff, Finset.subset_iff]
    exact ⟨fun h s hsp ↦ if hsN : s ∈ N.curr then hcurr hsN else h s ⟨hsp, hsN⟩,
      fun h s hsp ↦ h hsp.1⟩
  have hright :
      (∀ p' ∈ isoClass p, ∃ t ∈ p', familyAssignment g t = false) ↔ g ∉ compIso p := by
    simp only [familyAssignment_apply_eq_false_iff, mem_compIso_iff_isoClass, not_exists, not_and,
      Finset.not_subset]
  rw [hleft, hright]
  exact ⟨fun h hmem ↦ h.resolve_right (fun hnot ↦ hnot hmem),
    fun himp ↦ if hmem : g ∈ compIso p then Or.inl (himp hmem) else Or.inr hmem⟩

/-- Symmetry-refined propositional formula `ψ_N^p = ψ_N ∧ σ_p` on subset assignments. -/
noncomputable def psiNodeSym (ψ : (Finset (Fin n) → Bool) → Bool) (N : Node n)
    (p : Finset (Finset (Fin n))) (A : Finset (Fin n) → Bool) : Bool :=
  psiNode ψ N A && sigmaCNFFormula N p A
theorem psiNodeSym_def (ψ : (Finset (Fin n) → Bool) → Bool) (N : Node n)
    (p : Finset (Finset (Fin n))) (A : Finset (Fin n) → Bool) :
    psiNodeSym ψ N p A = (psiNode ψ N A && sigmaCNFFormula N p A) := rfl

/-- If `ψ` generates `φ`, then `psiNodeSym ψ N p` (`ψ_N ∧ σ_p`) generates `nodePredSym φ N p`. -/
theorem predOfConstraints_psiNodeSym (ψ : (Finset (Fin n) → Bool) → Bool) (N : Node n)
    (p : Finset (Finset (Fin n))) :
    predOfConstraints {A | psiNodeSym ψ N p A = true} =
      nodePredSym (predOfConstraints {A | ψ A = true}) N p := by
  ext g
  simp only [predOfConstraints_iff, Set.mem_ofPred_eq, psiNodeSym_def, Bool.and_eq_true,
    psiNode_familyAssignment_eq_true_iff, nodePredSym_iff, nodePred_iff]
  exact ⟨fun ⟨hnode, hσ⟩ ↦ ⟨hnode,
      (sigmaCNFFormula_familyAssignment_eq_true_iff hnode.2.1).mp hσ⟩,
    fun ⟨hnode, himp⟩ ↦ ⟨hnode,
      (sigmaCNFFormula_familyAssignment_eq_true_iff hnode.2.1).mpr himp⟩⟩

/-- Explicit CNF clauses `{v_s ∨ ⋁_{t ∈ p'} ¬v_t | s ∈ p \ N.curr, p' ∈ [p]}` in
`BooleanFunction.Literal (Fintype.card (Finset (Fin n)))` encoding `σ_p`. -/
noncomputable def sigmaClauses (N : Node n) (p : Finset (Finset (Fin n))) :
    Finset (Finset (BooleanFunction.Literal (Fintype.card (Finset (Fin n))))) :=
  (p \ N.curr).biUnion (fun s ↦
    (isoClass p).image (fun p' ↦
      insert ⟨subsetVarIndex n s, true⟩ (p'.image (fun t ↦ ⟨subsetVarIndex n t, false⟩))))
theorem sigmaClauses_def (N : Node n) (p : Finset (Finset (Fin n))) :
    sigmaClauses N p = (p \ N.curr).biUnion (fun s ↦
      (isoClass p).image (fun p' ↦
        insert ⟨subsetVarIndex n s, true⟩ (p'.image (fun t ↦ ⟨subsetVarIndex n t, false⟩)))) := rfl

private lemma evalClause_posInsertNegImage_eq_true_iff (s : Finset (Fin n))
    (p' : Finset (Finset (Fin n))) (z : Fin (Fintype.card (Finset (Fin n))) → Bool) :
    BooleanFunction.evalClause
        (insert ⟨subsetVarIndex n s, true⟩
          (p'.image (fun t ↦ ⟨subsetVarIndex n t, false⟩))) z = true ↔
      z (subsetVarIndex n s) = true ∨ ∃ t ∈ p', z (subsetVarIndex n t) = false := by
  simp only [BooleanFunction.evalClause_eq_true_iff, Finset.mem_insert, exists_eq_or_imp,
    BooleanFunction.Literal.eval_mk_true, Finset.mem_image, exists_exists_and_eq_and,
    BooleanFunction.Literal.eval_mk_false, Bool.not_eq_true']

/-- Evaluating the CNF clause conjunction `BooleanFunction.boolConj` of `sigmaClauses N p` at any
indexed assignment `z` agrees with `sigmaCNFFormula N p (z ∘ subsetVarIndex n)`. -/
theorem boolConj_sigmaClauses_apply (N : Node n) (p : Finset (Finset (Fin n)))
    (z : Fin (Fintype.card (Finset (Fin n))) → Bool) :
    BooleanFunction.boolConj ((sigmaClauses N p).image BooleanFunction.evalClause) z =
      sigmaCNFFormula N p (z ∘ subsetVarIndex n) := by
  apply Bool.eq_iff_iff.mpr
  rw [boolConj_image_evalClause_eq_true_iff, sigmaClauses_def, sigmaCNFFormula_eq_true_iff]
  simp only [Finset.mem_biUnion, Finset.mem_image, Function.comp_apply]
  exact ⟨fun h s hs p' hp' ↦
      (evalClause_posInsertNegImage_eq_true_iff s p' z).mp (h _ ⟨s, hs, p', hp', rfl⟩),
    fun h _ ⟨s, hs, p', hp', hEq⟩ ↦
      hEq ▸ (evalClause_posInsertNegImage_eq_true_iff s p' z).mpr (h s hs p' hp')⟩

/-- Evaluating the CNF clause conjunction of `sigmaClauses N p` at `A ∘ (subsetVarIndex n).symm`
equals `sigmaCNFFormula N p A`. -/
theorem boolConj_sigmaClauses_comp_symm (N : Node n) (p : Finset (Finset (Fin n)))
    (A : Finset (Fin n) → Bool) :
    BooleanFunction.boolConj ((sigmaClauses N p).image BooleanFunction.evalClause)
        (A ∘ (subsetVarIndex n).symm) = sigmaCNFFormula N p A := by
  rw [boolConj_sigmaClauses_apply]; congr 1; ext s; simp

/-- Symmetry-refined pruning characterization: for any isomorphism-invariant predicate `φ`, node
`N`, and single-set extension `p ∈ extIso N.curr`, `existsPred φ (N.concretization compIso)` holds
if and only if `nodePredSym φ N p` is satisfiable. -/
theorem existsPred_concretization_compIso_iff_isSatisfiable_nodePredSym
    {φ : Finset (Finset (Fin n)) → Prop} (hinv : IsIsoInvariant φ) (N : Node n)
    {p : Finset (Finset (Fin n))} (hp : p ∈ extIso N.curr) :
    existsPred φ (N.concretization compIso) ↔ IsSatisfiable (nodePredSym φ N p) := by
  rw [existsPred_concretization_compIso_iff_isSatisfiable_nodePred hinv N]
  refine ⟨?_, fun ⟨g, hnode, _⟩ ↦ ⟨g, hnode⟩⟩
  rintro ⟨g₁, hφg₁, hsub₁, hban₁⟩
  by_cases hg₁p : g₁ ∈ compIso p
  · obtain ⟨g₂, hiso, hpsub⟩ := exists_familyIsomorphic_superset_of_mem_compIso hg₁p
    exact ⟨g₂, ⟨(isIsoInvariant_iff.mp hinv hiso).mp hφg₁,
      (subset_of_mem_extIso hp).trans hpsub,
      fun hg₂ban ↦ hban₁ (mem_compSet_compIso_of_familyIsomorphic hiso.symm hg₂ban)⟩,
      fun _ ↦ hpsub⟩
  · exact ⟨g₁, ⟨hφg₁, hsub₁, hban₁⟩, fun hmem ↦ (hg₁p hmem).elim⟩

/-- Unsatisfiability of the symmetry-refined predicate `nodePredSym φ N p` (for `p ∈ extIso N.curr`
and isomorphism-invariant `φ`) justifies pruning `N` from any state `𝒩` containing `N`. -/
theorem pruneStep_of_not_isSatisfiable_nodePredSym {φ : Finset (Finset (Fin n)) → Prop}
    (hinv : IsIsoInvariant φ) {𝒩 : Finset (Node n)} {N : Node n} (hN : N ∈ 𝒩)
    {p : Finset (Finset (Fin n))} (hp : p ∈ extIso N.curr)
    (hunsat : ¬ IsSatisfiable (nodePredSym φ N p)) :
    PruneStep φ compIso 𝒩 (𝒩.erase N) :=
  pruneStep_iff.mpr ⟨N, hN,
    mt (existsPred_concretization_compIso_iff_isSatisfiable_nodePredSym hinv N hp).mp hunsat, rfl⟩

end PruningAndSymmetryRefinement

end Papers.arxiv_2608_06432
