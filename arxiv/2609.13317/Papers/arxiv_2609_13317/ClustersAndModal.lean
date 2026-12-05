module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Boman, "A Catalogue of Properties of
   Binary Relations: Entailments, Incompatibilities, and Independence Results", arXiv:2609.13317
   (v1), https://arxiv.org/abs/2609.13317. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13317.Entailments

/-!
# Named Relation Clusters, Figure 1 Inclusions, and Modal Frame Correspondences

This module formalizes Sections 8 and 9 of `arXiv:2609.13317v1`:
- **Named relation classes and the cluster inclusion diagram** (,
  , Remark 8.1): the nine named relation classes (`IsPreorderRel`,
  `IsPartialOrderRel`, `IsTotalPreorderRel`, `IsTotalOrderRel`, `IsStrictPartialOrderRel`,
  `IsStrictTotalOrderRel`, `IsStrictWeakOrderRel`, `IsEquivalenceRel`, and `IsUniversalRel`), all
  nine inclusion arrows of Figure 1, derived properties of each cluster, non-connexity and
  non-negative-transitivity of equivalence relations via `SetRel.id`, and the strict/reflexive
  order correspondence via reflexive closure `R ∪ SetRel.id` and strict part `R \ SetRel.id`.
- **Modal frame correspondences and S4.2 convergence vs. global directedness**: sharp frame
  correspondence theorems for relational density $\mathbf{P10}$
  ($\Box\Box A \to \Box A$, Ghilardi--Mints $\mathsf{K4De}$) and convergence $\mathbf{P14}$
  ($\Diamond\Box A \to \Box\Diamond A$, Scott--Lemmon `.2` / $\mathsf{S4.2}$), together with the
  distinction between local convergence (`IsConvergent`) and Dummett--Lemmon global directedness
  (`IsGloballyDirected`) witnessed by `SetRel.id` on any domain with $|D| \ge 2$.

## Main declarations

- Named relation classes: `IsPreorderRel`, `IsPartialOrderRel`, `IsTotalPreorderRel`,
  `IsTotalOrderRel`, `IsStrictPartialOrderRel`, `IsStrictTotalOrderRel`, `IsStrictWeakOrderRel`,
  `IsEquivalenceRel`, `IsUniversalRel`.
- Figure 1 inclusions and cluster properties: `IsStrictWeakOrderRel.isStrictPartialOrderRel`,
  `IsStrictTotalOrderRel.isStrictPartialOrderRel`, `IsStrictTotalOrderRel.isStrictWeakOrderRel`,
  `IsPartialOrderRel.isPreorderRel`, `IsTotalPreorderRel.isPreorderRel`,
  `IsEquivalenceRel.isPreorderRel`, `IsTotalOrderRel.isPartialOrderRel`,
  `IsTotalOrderRel.isTotalPreorderRel`,
  `isTotalOrderRel_iff_isPartialOrderRel_and_isTotalPreorderRel`,
  `IsUniversalRel.isEquivalenceRel`, `IsPreorderRel.isSerial_and_isDense`,
  `IsTotalPreorderRel.isStronglyConnex_and_isNegTrans`,
  `IsStrictPartialOrderRel.isAsymm_and_isAntisymm`, `IsStrictTotalOrderRel.isNegTrans`,
  `isEquivalenceRel_iff_isRefl_and_isEuclidean`, `IsEquivalenceRel.derived_properties`,
  `isEquivalenceRel_id`, `not_isConnex_id`, `not_isNegTrans_id`,
  `isUniversalRel_iff_isSymm_and_isStronglyConnex`.
- Remark 8.1: `not_isStrictPartialOrderRel_and_isPartialOrderRel`,
  `IsStrictPartialOrderRel.isPartialOrderRel_union_id`,
  `IsPartialOrderRel.isStrictPartialOrderRel_sdiff_id`,
  `IsStrictPartialOrderRel.union_id_sdiff_id`, `IsPartialOrderRel.sdiff_id_union_id`.
- Section 9 modal correspondences: `validOnFrame_axiomDense_of_isDense`,
  `validOnFrame_axiomGeach_of_isConvergent`, `isDense_iff_validOnFrame_axiomDense_var`,
  `isDense_iff_forall_validOnFrame_axiomDense`, `isConvergent_iff_validOnFrame_axiomGeach_var`,
  `isConvergent_iff_forall_validOnFrame_axiomGeach`, `isTrans_and_isDense_iff_validOnFrame_K4De`,
  `isPreorderRel_and_isConvergent_iff_validOnFrame_S42`, `isEquivalenceRel_iff_validOnFrame_S5`,
  `IsGloballyDirected`, `IsGloballyDirected.isConvergent`,
  `isRefl_and_isTrans_and_isConvergent_id`, `not_isGloballyDirected_id`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`: `IsPreorderRel`, `isPreorderRel_def`,
  `isPreorderRel_iff`, `IsPartialOrderRel`, `isPartialOrderRel_def`, `isPartialOrderRel_iff`,
  `IsTotalPreorderRel`, `isTotalPreorderRel_def`, `isTotalPreorderRel_iff`, `IsTotalOrderRel`,
  `isTotalOrderRel_def`, `isTotalOrderRel_iff`, `IsStrictPartialOrderRel`,
  `isStrictPartialOrderRel_def`, `isStrictPartialOrderRel_iff`, `IsStrictTotalOrderRel`,
  `isStrictTotalOrderRel_def`, `isStrictTotalOrderRel_iff`, `IsStrictWeakOrderRel`,
  `isStrictWeakOrderRel_def`, `isStrictWeakOrderRel_iff`, `IsEquivalenceRel`,
  `isEquivalenceRel_def`, `isEquivalenceRel_iff`, `IsUniversalRel`, `isUniversalRel_def`,
  `isUniversalRel_iff`, `IsStrictWeakOrderRel.isStrictPartialOrderRel`,
  `IsStrictTotalOrderRel.isStrictPartialOrderRel`, `IsStrictTotalOrderRel.isStrictWeakOrderRel`,
  `IsPartialOrderRel.isPreorderRel`, `IsTotalPreorderRel.isPreorderRel`,
  `IsEquivalenceRel.isPreorderRel`, `IsTotalOrderRel.isPartialOrderRel`,
  `IsTotalOrderRel.isTotalPreorderRel`,
  `isTotalOrderRel_iff_isPartialOrderRel_and_isTotalPreorderRel`,
  `IsUniversalRel.isEquivalenceRel`, `IsPreorderRel.isSerial_and_isDense`,
  `IsTotalPreorderRel.isStronglyConnex_and_isNegTrans`,
  `IsStrictPartialOrderRel.isAsymm_and_isAntisymm`, `IsStrictTotalOrderRel.isNegTrans`,
  `isEquivalenceRel_iff_isRefl_and_isEuclidean`, `IsEquivalenceRel.derived_properties`,
  `isEquivalenceRel_id`, `not_isConnex_id`, `not_isNegTrans_id`,
  `isUniversalRel_iff_isSymm_and_isStronglyConnex`,
  `not_isStrictPartialOrderRel_and_isPartialOrderRel`,
  `IsStrictPartialOrderRel.isPartialOrderRel_union_id`,
  `IsPartialOrderRel.isStrictPartialOrderRel_sdiff_id`,
  `IsStrictPartialOrderRel.union_id_sdiff_id`, `IsPartialOrderRel.sdiff_id_union_id`.
- `binary_relations_catalogue_Final.tex`:
  `validOnFrame_axiomDense_of_isDense`, `validOnFrame_axiomGeach_of_isConvergent`,
  `isDense_iff_validOnFrame_axiomDense_var`, `isDense_iff_forall_validOnFrame_axiomDense`,
  `isConvergent_iff_validOnFrame_axiomGeach_var`,
  `isConvergent_iff_forall_validOnFrame_axiomGeach`, `isTrans_and_isDense_iff_validOnFrame_K4De`,
  `isPreorderRel_and_isConvergent_iff_validOnFrame_S42`, `isEquivalenceRel_iff_validOnFrame_S5`,
  `IsGloballyDirected`, `isGloballyDirected_def`, `isGloballyDirected_iff`,
  `IsGloballyDirected.isConvergent`, `isRefl_and_isTrans_and_isConvergent_id`,
  `not_isGloballyDirected_id` (together with `SetRel.isRefl_iff_forall_validOnFrame_axiomT`,
  `SetRel.isSerial_iff_forall_validOnFrame_axiomD`, `SetRel.isSymm_iff_forall_validOnFrame_axiomB`,
  `SetRel.isTrans_iff_forall_validOnFrame_axiomFour`, and
  `SetRel.isEuclidean_iff_forall_validOnFrame_axiomFive` from
  `PaperLib.Logic.Modal.Correspondence`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel

universe u w

/-! ### Section 8: Named relation classes, Figure 1 inclusions, and Remark 8.1 -/

section NamedRelationClusters

variable {D : Type u} {R : SetRel D D}

/-- A homogeneous binary relation $R$ is a *preorder* (or *quasi-order*) if it is reflexive and
transitive ($\mathbf{P1} + \mathbf{P7}$). -/
def IsPreorderRel (R : SetRel D D) : Prop := R.IsRefl ∧ R.IsTrans

/-- Definitional expansion of `IsPreorderRel`. -/
lemma isPreorderRel_def (R : SetRel D D) : IsPreorderRel R = (R.IsRefl ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsPreorderRel`. -/
@[simp, grind =]
theorem isPreorderRel_iff : IsPreorderRel R ↔ R.IsRefl ∧ R.IsTrans := Iff.rfl

/-- A homogeneous binary relation $R$ is a *partial order* if it is reflexive, antisymmetric, and
transitive ($\mathbf{P1} + \mathbf{P5} + \mathbf{P7}$). -/
def IsPartialOrderRel (R : SetRel D D) : Prop :=
  R.IsRefl ∧ PaperLib.SetRel.IsAntisymm R ∧ R.IsTrans

/-- Definitional expansion of `IsPartialOrderRel`. -/
lemma isPartialOrderRel_def (R : SetRel D D) :
    IsPartialOrderRel R = (R.IsRefl ∧ PaperLib.SetRel.IsAntisymm R ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsPartialOrderRel`. -/
@[simp, grind =]
theorem isPartialOrderRel_iff :
    IsPartialOrderRel R ↔ R.IsRefl ∧ PaperLib.SetRel.IsAntisymm R ∧ R.IsTrans := Iff.rfl

/-- A homogeneous binary relation $R$ is a *total preorder* if it is reflexive, transitive, and
connex ($\mathbf{P1} + \mathbf{P7} + \mathbf{P12}$). -/
def IsTotalPreorderRel (R : SetRel D D) : Prop := R.IsRefl ∧ R.IsTrans ∧ IsConnex R

/-- Definitional expansion of `IsTotalPreorderRel`. -/
lemma isTotalPreorderRel_def (R : SetRel D D) :
    IsTotalPreorderRel R = (R.IsRefl ∧ R.IsTrans ∧ IsConnex R) := rfl

/-- Unfolding characterization of `IsTotalPreorderRel`. -/
@[simp, grind =]
theorem isTotalPreorderRel_iff :
    IsTotalPreorderRel R ↔ R.IsRefl ∧ R.IsTrans ∧ IsConnex R := Iff.rfl

/-- A homogeneous binary relation $R$ is a *total order* if it is reflexive, antisymmetric,
transitive, and connex ($\mathbf{P1} + \mathbf{P5} + \mathbf{P7} + \mathbf{P12}$). -/
def IsTotalOrderRel (R : SetRel D D) : Prop :=
  R.IsRefl ∧ PaperLib.SetRel.IsAntisymm R ∧ R.IsTrans ∧ IsConnex R

/-- Definitional expansion of `IsTotalOrderRel`. -/
lemma isTotalOrderRel_def (R : SetRel D D) :
    IsTotalOrderRel R = (R.IsRefl ∧ PaperLib.SetRel.IsAntisymm R ∧ R.IsTrans ∧ IsConnex R) := rfl

/-- Unfolding characterization of `IsTotalOrderRel`. -/
@[simp, grind =]
theorem isTotalOrderRel_iff :
    IsTotalOrderRel R ↔ R.IsRefl ∧ PaperLib.SetRel.IsAntisymm R ∧ R.IsTrans ∧ IsConnex R :=
  Iff.rfl

/-- A homogeneous binary relation $R$ is a *strict partial order* if it is irreflexive and
transitive ($\mathbf{P2} + \mathbf{P7}$). -/
def IsStrictPartialOrderRel (R : SetRel D D) : Prop := R.IsIrrefl ∧ R.IsTrans

/-- Definitional expansion of `IsStrictPartialOrderRel`. -/
lemma isStrictPartialOrderRel_def (R : SetRel D D) :
    IsStrictPartialOrderRel R = (R.IsIrrefl ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsStrictPartialOrderRel`. -/
@[simp, grind =]
theorem isStrictPartialOrderRel_iff :
    IsStrictPartialOrderRel R ↔ R.IsIrrefl ∧ R.IsTrans := Iff.rfl

/-- A homogeneous binary relation $R$ is a *strict total order* if it is irreflexive, transitive,
and connex ($\mathbf{P2} + \mathbf{P7} + \mathbf{P12}$). -/
def IsStrictTotalOrderRel (R : SetRel D D) : Prop := R.IsIrrefl ∧ R.IsTrans ∧ IsConnex R

/-- Definitional expansion of `IsStrictTotalOrderRel`. -/
lemma isStrictTotalOrderRel_def (R : SetRel D D) :
    IsStrictTotalOrderRel R = (R.IsIrrefl ∧ R.IsTrans ∧ IsConnex R) := rfl

/-- Unfolding characterization of `IsStrictTotalOrderRel`. -/
@[simp, grind =]
theorem isStrictTotalOrderRel_iff :
    IsStrictTotalOrderRel R ↔ R.IsIrrefl ∧ R.IsTrans ∧ IsConnex R := Iff.rfl

/-- A homogeneous binary relation $R$ is a *strict weak order* if it is asymmetric and negatively
transitive ($\mathbf{P6} + \mathbf{P9}$). -/
def IsStrictWeakOrderRel (R : SetRel D D) : Prop := IsAsymm R ∧ IsNegTrans R

/-- Definitional expansion of `IsStrictWeakOrderRel`. -/
lemma isStrictWeakOrderRel_def (R : SetRel D D) :
    IsStrictWeakOrderRel R = (IsAsymm R ∧ IsNegTrans R) := rfl

/-- Unfolding characterization of `IsStrictWeakOrderRel`. -/
@[simp, grind =]
theorem isStrictWeakOrderRel_iff :
    IsStrictWeakOrderRel R ↔ IsAsymm R ∧ IsNegTrans R := Iff.rfl

/-- A homogeneous binary relation $R$ is an *equivalence relation* if it is reflexive, symmetric,
and transitive ($\mathbf{P1} + \mathbf{P4} + \mathbf{P7}$). -/
def IsEquivalenceRel (R : SetRel D D) : Prop := R.IsRefl ∧ R.IsSymm ∧ R.IsTrans

/-- Definitional expansion of `IsEquivalenceRel`. -/
lemma isEquivalenceRel_def (R : SetRel D D) :
    IsEquivalenceRel R = (R.IsRefl ∧ R.IsSymm ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsEquivalenceRel`. -/
@[simp, grind =]
theorem isEquivalenceRel_iff :
    IsEquivalenceRel R ↔ R.IsRefl ∧ R.IsSymm ∧ R.IsTrans := Iff.rfl

/-- A homogeneous binary relation $R$ is the *universal relation* if $R = D \times D$
(`Set.univ`). -/
def IsUniversalRel (R : SetRel D D) : Prop := R = Set.univ

/-- Definitional expansion of `IsUniversalRel`. -/
lemma isUniversalRel_def (R : SetRel D D) : IsUniversalRel R = (R = Set.univ) := rfl

/-- Unfolding characterization of `IsUniversalRel`. -/
@[simp, grind =]
theorem isUniversalRel_iff : IsUniversalRel R ↔ R = Set.univ := Iff.rfl

/-! #### Figure 1: Inclusion arrows between named classes -/

/-- Figure 1 inclusion: every strict weak order ($\{\mathbf{P6}, \mathbf{P9}\}$) is a strict
partial order ($\{\mathbf{P2}, \mathbf{P7}\}$). -/
theorem IsStrictWeakOrderRel.isStrictPartialOrderRel (h : IsStrictWeakOrderRel R) :
    IsStrictPartialOrderRel R :=
  ⟨isIrrefl_of_isAsymm h.1, isTrans_of_isAsymm_of_isNegTrans h.1 h.2⟩

/-- Figure 1 inclusion: every strict total order ($\{\mathbf{P2}, \mathbf{P7}, \mathbf{P12}\}$) is
a strict partial order ($\{\mathbf{P2}, \mathbf{P7}\}$). -/
theorem IsStrictTotalOrderRel.isStrictPartialOrderRel (h : IsStrictTotalOrderRel R) :
    IsStrictPartialOrderRel R :=
  ⟨h.1, h.2.1⟩

/-- Figure 1 inclusion: every strict total order ($\{\mathbf{P2}, \mathbf{P7}, \mathbf{P12}\}$) is
a strict weak order ($\{\mathbf{P6}, \mathbf{P9}\}$). -/
theorem IsStrictTotalOrderRel.isStrictWeakOrderRel (h : IsStrictTotalOrderRel R) :
    IsStrictWeakOrderRel R :=
  ⟨isAsymm_of_isIrrefl_of_isTrans h.1 h.2.1, isNegTrans_of_isTrans_of_isConnex h.2.1 h.2.2⟩

/-- Figure 1 inclusion: every partial order ($\{\mathbf{P1}, \mathbf{P5}, \mathbf{P7}\}$) is a
preorder ($\{\mathbf{P1}, \mathbf{P7}\}$). -/
theorem IsPartialOrderRel.isPreorderRel (h : IsPartialOrderRel R) : IsPreorderRel R :=
  ⟨h.1, h.2.2⟩

/-- Figure 1 inclusion: every total preorder ($\{\mathbf{P1}, \mathbf{P7}, \mathbf{P12}\}$) is a
preorder ($\{\mathbf{P1}, \mathbf{P7}\}$). -/
theorem IsTotalPreorderRel.isPreorderRel (h : IsTotalPreorderRel R) : IsPreorderRel R :=
  ⟨h.1, h.2.1⟩

/-- Figure 1 inclusion: every equivalence relation ($\{\mathbf{P1}, \mathbf{P4}, \mathbf{P7}\}$) is
a preorder ($\{\mathbf{P1}, \mathbf{P7}\}$). -/
theorem IsEquivalenceRel.isPreorderRel (h : IsEquivalenceRel R) : IsPreorderRel R :=
  ⟨h.1, h.2.2⟩

/-- Figure 1 inclusion: every total order
($\{\mathbf{P1}, \mathbf{P5}, \mathbf{P7}, \mathbf{P12}\}$) is a partial order
($\{\mathbf{P1}, \mathbf{P5}, \mathbf{P7}\}$). -/
theorem IsTotalOrderRel.isPartialOrderRel (h : IsTotalOrderRel R) : IsPartialOrderRel R :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Figure 1 inclusion: every total order
($\{\mathbf{P1}, \mathbf{P5}, \mathbf{P7}, \mathbf{P12}\}$) is a total preorder
($\{\mathbf{P1}, \mathbf{P7}, \mathbf{P12}\}$). -/
theorem IsTotalOrderRel.isTotalPreorderRel (h : IsTotalOrderRel R) : IsTotalPreorderRel R :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- A binary relation is a total order if and only if it is both a partial order and a total
preorder. -/
theorem isTotalOrderRel_iff_isPartialOrderRel_and_isTotalPreorderRel :
    IsTotalOrderRel R ↔ IsPartialOrderRel R ∧ IsTotalPreorderRel R := by
  simp only [isTotalOrderRel_iff, isPartialOrderRel_iff, isTotalPreorderRel_iff]
  tauto

/-- Figure 1 inclusion: the universal relation $D \times D$ is an equivalence relation. -/
theorem IsUniversalRel.isEquivalenceRel (h : IsUniversalRel R) : IsEquivalenceRel R := by
  subst h
  exact ⟨⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩⟩

/-! #### Additional cluster characterizations and derived properties (Section 8) -/

/-- Every preorder ($\mathbf{P1} + \mathbf{P7}$) is also serial ($\mathbf{P3}$) and dense
($\mathbf{P10}$). -/
theorem IsPreorderRel.isSerial_and_isDense (h : IsPreorderRel R) :
    R.IsSerial ∧ IsDense R :=
  ⟨@SetRel.isSerial_of_isRefl D R h.1, isDense_of_isRefl h.1⟩

/-- Every total preorder ($\mathbf{P1} + \mathbf{P7} + \mathbf{P12}$) is also strongly connex
($\mathbf{P11}$) and negatively transitive ($\mathbf{P9}$). -/
theorem IsTotalPreorderRel.isStronglyConnex_and_isNegTrans (h : IsTotalPreorderRel R) :
    IsStronglyConnex R ∧ IsNegTrans R :=
  ⟨isStronglyConnex_of_isRefl_of_isConnex h.1 h.2.2,
    isNegTrans_of_isTrans_of_isConnex h.2.1 h.2.2⟩

/-- Every strict partial order ($\mathbf{P2} + \mathbf{P7}$) is asymmetric ($\mathbf{P6}$) and
antisymmetric ($\mathbf{P5}$). -/
theorem IsStrictPartialOrderRel.isAsymm_and_isAntisymm (h : IsStrictPartialOrderRel R) :
    IsAsymm R ∧ PaperLib.SetRel.IsAntisymm R :=
  ⟨isAsymm_of_isIrrefl_of_isTrans h.1 h.2,
    isAntisymm_of_isAsymm (isAsymm_of_isIrrefl_of_isTrans h.1 h.2)⟩

/-- Every strict total order ($\mathbf{P2} + \mathbf{P7} + \mathbf{P12}$) satisfies negative
transitivity ($\mathbf{P9}$). -/
theorem IsStrictTotalOrderRel.isNegTrans (h : IsStrictTotalOrderRel R) : IsNegTrans R :=
  h.isStrictWeakOrderRel.2

/-- **Theorem 5.9** / **Section 8**: a relation is an equivalence relation
($\mathbf{P1} + \mathbf{P4} + \mathbf{P7}$) if and only if it is reflexive and Euclidean
($\mathbf{P1} + \mathbf{P13}$). -/
theorem isEquivalenceRel_iff_isRefl_and_isEuclidean :
    IsEquivalenceRel R ↔ R.IsRefl ∧ R.IsEuclidean :=
  isRefl_and_isEuclidean_iff_isRefl_and_isSymm_and_isTrans.symm

/-- Every equivalence relation also satisfies seriality ($\mathbf{P3}$), density ($\mathbf{P10}$),
Euclideanness ($\mathbf{P13}$), convergence ($\mathbf{P14}$), and weak connexity
($\mathbf{P15}$). -/
theorem IsEquivalenceRel.derived_properties (h : IsEquivalenceRel R) :
    R.IsSerial ∧ IsDense R ∧ R.IsEuclidean ∧ IsConvergent R ∧ IsWeaklyConnex R := by
  have heucl : R.IsEuclidean := (isEquivalenceRel_iff_isRefl_and_isEuclidean.mp h).2
  exact ⟨@SetRel.isSerial_of_isRefl D R h.1, isDense_of_isRefl h.1, heucl,
    isConvergent_of_isEuclidean heucl, isWeaklyConnex_of_isEuclidean heucl⟩

/-- The identity relation `SetRel.id` on any domain $D$ is an equivalence relation. -/
theorem isEquivalenceRel_id : IsEquivalenceRel (SetRel.id : SetRel D D) :=
  ⟨⟨fun _ ↦ rfl⟩, ⟨fun _ _ h ↦ h.symm⟩, ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩⟩

/-- On any domain $D$ with at least two distinct elements, the equivalence relation `SetRel.id`
refutes connexity ($\mathbf{P12}$). -/
theorem not_isConnex_id [Nontrivial D] : ¬ IsConnex (SetRel.id : SetRel D D) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  intro h
  rcases h x y with h1 | h2 | rfl
  · exact hxy h1
  · exact hxy h2.symm
  · exact hxy rfl

/-- On any domain $D$ with at least two distinct elements, the equivalence relation `SetRel.id`
refutes negative transitivity ($\mathbf{P9}$). -/
theorem not_isNegTrans_id [Nontrivial D] : ¬ IsNegTrans (SetRel.id : SetRel D D) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  intro h
  exact h (x := x) (y := y) (z := x) hxy (Ne.symm hxy) rfl

/-- **Proposition 5.20** / **Section 8**: a binary relation is the
universal relation $D \times D$ if and only if it is symmetric ($\mathbf{P4}$) and strongly connex
($\mathbf{P11}$). -/
theorem isUniversalRel_iff_isSymm_and_isStronglyConnex :
    IsUniversalRel R ↔ R.IsSymm ∧ IsStronglyConnex R := by
  refine ⟨fun h ↦ ⟨h.isEquivalenceRel.2.1, fun x y ↦ Or.inl (h ▸ Set.mem_univ (x, y))⟩,
    fun ⟨hsymm, hsconn⟩ ↦ eq_univ_of_isSymm_of_isStronglyConnex hsymm hsconn⟩

/-! #### Remark 8.1: Strict versus reflexive order terminology -/

/-- **Remark 8.1**: on a non-empty domain $D$, no relation can be both a strict partial order and a
partial order. -/
theorem not_isStrictPartialOrderRel_and_isPartialOrderRel [Nonempty D] (R : SetRel D D) :
    ¬ (IsStrictPartialOrderRel R ∧ IsPartialOrderRel R) := by
  obtain ⟨x⟩ := ‹Nonempty D›
  rintro ⟨⟨hirr, _⟩, ⟨hrefl, _, _⟩⟩
  exact hirr.irrefl x (hrefl.refl x)

/-- **Remark 8.1**: if $R$ is a strict partial order, its reflexive closure $R \cup \mathrm{Id}$ is
a partial order. -/
theorem IsStrictPartialOrderRel.isPartialOrderRel_union_id (h : IsStrictPartialOrderRel R) :
    IsPartialOrderRel (R ∪ SetRel.id) := by
  have hasym : IsAsymm R := h.isAsymm_and_isAntisymm.1
  refine ⟨⟨fun x ↦ Or.inr rfl⟩, ⟨?_⟩, ⟨?_⟩⟩
  · rintro x y (hxy | rfl) (hyx | hyeqx)
    · exact False.elim (hasym hxy hyx)
    · exact hyeqx.symm
    · exact rfl
    · exact rfl
  · rintro x y z (hxy | rfl) (hyz | rfl)
    · exact Or.inl (h.2.trans x y z hxy hyz)
    · exact Or.inl hxy
    · exact Or.inl hyz
    · exact Or.inr rfl

/-- **Remark 8.1**: if $R$ is a partial order, its strict part $R \setminus \mathrm{Id}$ is a
strict partial order. -/
theorem IsPartialOrderRel.isStrictPartialOrderRel_sdiff_id (h : IsPartialOrderRel R) :
    IsStrictPartialOrderRel (R \ SetRel.id) := by
  refine ⟨⟨fun x hx ↦ hx.2 rfl⟩, ⟨fun x y z ⟨hxy, hxy_ne⟩ ⟨hyz, _⟩ ↦
    ⟨h.2.2.trans x y z hxy hyz, ?_⟩⟩⟩
  rintro (rfl : x = z)
  exact hxy_ne (@PaperLib.SetRel.antisymm _ R h.2.1 _ _ hxy hyz)

/-- **Remark 8.1**: taking the reflexive closure of a strict partial order and then removing the
diagonal recovers the original strict partial order. -/
theorem IsStrictPartialOrderRel.union_id_sdiff_id (h : IsStrictPartialOrderRel R) :
    (R ∪ SetRel.id) \ SetRel.id = R := by
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, Set.mem_union, mem_id]
  refine ⟨fun ⟨hxy, hne⟩ ↦ hxy.resolve_right hne, fun hxy ↦ ⟨Or.inl hxy, ?_⟩⟩
  rintro rfl
  exact h.1.irrefl x hxy

/-- **Remark 8.1**: taking the strict part of a partial order and then adding the diagonal recovers
the original partial order. -/
theorem IsPartialOrderRel.sdiff_id_union_id (h : IsPartialOrderRel R) :
    (R \ SetRel.id) ∪ SetRel.id = R := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, Set.mem_sdiff, mem_id]
  refine ⟨?_, fun hxy ↦ ?_⟩
  · rintro (⟨hxy, _⟩ | rfl)
    · exact hxy
    · exact h.1.refl x
  · by_cases hne : x = y
    · exact Or.inr hne
    · exact Or.inl ⟨hxy, hne⟩

end NamedRelationClusters

/-! ### Section 9: Modal frame correspondences for density (P10) and convergence (P14) -/

section ModalCorrespondences

variable {K : Type u} {W : Type w} {D : Type u}

/-- Soundness of the Ghilardi--Mints density axiom ($\Box\Box\varphi \to \Box\varphi$) on any dense
frame $(W, R)$ ($\mathbf{P10}$). -/
theorem validOnFrame_axiomDense_of_isDense {R : SetRel W W} (hR : IsDense R)
    (φ : ModalFormula K) : (φ.box.box.imp φ.box).ValidOnFrame R :=
  fun _ _ ↦ ModalFormula.satisfies_imp.mpr fun hbb ↦ ModalFormula.satisfies_box.mpr fun v hwv ↦
    let ⟨z, hwz, hzv⟩ := hR hwv
    ModalFormula.satisfies_box.mp (ModalFormula.satisfies_box.mp hbb z hwz) v hzv

/-- Soundness of the Scott--Lemmon `.2` / Geach convergence axiom
($\Diamond\Box\varphi \to \Box\Diamond\varphi$) on any convergent frame $(W, R)$
($\mathbf{P14}$). -/
theorem validOnFrame_axiomGeach_of_isConvergent {R : SetRel W W} (hR : IsConvergent R)
    (φ : ModalFormula K) : (φ.box.dia.imp φ.dia.box).ValidOnFrame R :=
  fun _ _ ↦ ModalFormula.satisfies_imp.mpr fun hdb ↦
    let ⟨_, hwv, hboxv⟩ := ModalFormula.satisfies_dia.mp hdb
    ModalFormula.satisfies_box.mpr fun _ hwu ↦
      let ⟨z, hvz, huz⟩ := hR hwv hwu
      ModalFormula.satisfies_dia.mpr ⟨z, huz, ModalFormula.satisfies_box.mp hboxv z hvz⟩

/-- Sharp modal frame correspondence for density ($\mathbf{P10}$) at $k \in K$: $R$ is dense if and
only if $R \models \Box\Box p_k \to \Box p_k$. -/
theorem isDense_iff_validOnFrame_axiomDense_var {R : SetRel W W} (k : K) :
    IsDense R ↔ ((ModalFormula.var k).box.box.imp (ModalFormula.var k).box).ValidOnFrame R := by
  refine ⟨fun hR ↦ validOnFrame_axiomDense_of_isDense hR (ModalFormula.var k),
    fun h w v hwv ↦ ?_⟩
  have hw := h (fun _ ↦ {u : W | ∃ z : W, (w, z) ∈ R ∧ (z, u) ∈ R}) w
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_box, ModalFormula.satisfies_var,
    Set.mem_ofPred_eq] at hw
  exact hw (fun z hwz u hzu ↦ ⟨z, hwz, hzu⟩) v hwv

/-- Universal schematic modal frame correspondence for the density axiom
($\Box\Box\varphi \to \Box\varphi$) when $K$ is inhabited by $k$. -/
theorem isDense_iff_forall_validOnFrame_axiomDense {R : SetRel W W} (k : K) :
    IsDense R ↔ ∀ φ : ModalFormula K, (φ.box.box.imp φ.box).ValidOnFrame R :=
  ⟨fun hR φ ↦ validOnFrame_axiomDense_of_isDense hR φ,
    fun h ↦ (isDense_iff_validOnFrame_axiomDense_var k).mpr (h (ModalFormula.var k))⟩

/-- Sharp modal frame correspondence for convergence ($\mathbf{P14}$) at $k \in K$: $R$ is
convergent if and only if $R \models \Diamond\Box p_k \to \Box\Diamond p_k$. -/
theorem isConvergent_iff_validOnFrame_axiomGeach_var {R : SetRel W W} (k : K) :
    IsConvergent R ↔
      ((ModalFormula.var k).box.dia.imp (ModalFormula.var k).dia.box).ValidOnFrame R := by
  refine ⟨fun hR ↦ validOnFrame_axiomGeach_of_isConvergent hR (ModalFormula.var k),
    fun h w v u hwv hwu ↦ ?_⟩
  have hw := h (fun _ ↦ R.succ v) w
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_dia, ModalFormula.satisfies_box,
    ModalFormula.satisfies_var, mem_succ_iff] at hw
  obtain ⟨z, huz, hvz⟩ := hw ⟨v, hwv, fun _ hz ↦ hz⟩ u hwu
  exact ⟨z, hvz, huz⟩

/-- Universal schematic modal frame correspondence for the `.2` / Geach convergence axiom
($\Diamond\Box\varphi \to \Box\Diamond\varphi$) when $K$ is inhabited by $k$. -/
theorem isConvergent_iff_forall_validOnFrame_axiomGeach {R : SetRel W W} (k : K) :
    IsConvergent R ↔ ∀ φ : ModalFormula K, (φ.box.dia.imp φ.dia.box).ValidOnFrame R :=
  ⟨fun hR φ ↦ validOnFrame_axiomGeach_of_isConvergent hR φ,
    fun h ↦ (isConvergent_iff_validOnFrame_axiomGeach_var k).mpr (h (ModalFormula.var k))⟩

/-- Ghilardi--Mints modal frame correspondence for $\mathsf{K4De}$: a frame $(W, R)$ is transitive
and dense ($\mathbf{P7} + \mathbf{P10}$) iff it validates $\Box\varphi \to \Box\Box\varphi$ and
$\Box\Box\varphi \to \Box\varphi$ for all $\varphi$ (given $k : K$). -/
theorem isTrans_and_isDense_iff_validOnFrame_K4De {R : SetRel W W} (k : K) :
    (R.IsTrans ∧ IsDense R) ↔
      ∀ φ : ModalFormula K,
        (φ.box.imp φ.box.box).ValidOnFrame R ∧ (φ.box.box.imp φ.box).ValidOnFrame R := by
  rw [forall_and, ← isTrans_iff_forall_validOnFrame_axiomFour k,
    ← isDense_iff_forall_validOnFrame_axiomDense k]

/-- Scott--Lemmon modal frame correspondence for $\mathsf{S4.2}$: a frame $(W, R)$ is a convergent
preorder ($\mathbf{P1} + \mathbf{P7} + \mathbf{P14}$) iff it validates $T$, $4$, and `.2`
for all $\varphi$ (given $k : K$). -/
theorem isPreorderRel_and_isConvergent_iff_validOnFrame_S42 {R : SetRel W W} (k : K) :
    (IsPreorderRel R ∧ IsConvergent R) ↔
      ∀ φ : ModalFormula K,
        (φ.box.imp φ).ValidOnFrame R ∧
        (φ.box.imp φ.box.box).ValidOnFrame R ∧
        (φ.box.dia.imp φ.dia.box).ValidOnFrame R := by
  simp only [forall_and, isPreorderRel_iff, ← isRefl_iff_forall_validOnFrame_axiomT k,
    ← isTrans_iff_forall_validOnFrame_axiomFour k,
    ← isConvergent_iff_forall_validOnFrame_axiomGeach k, and_assoc]

/-- **Section 9 / Theorem 5.9**: modal frame correspondence
for $\mathsf{S5}$ — a frame $(W, R)$ is an equivalence relation iff it validates $T$ and $5$ for
all $\varphi$ (equivalently $T$, $B$, and $4$ for all $\varphi$, given $k : K$). -/
theorem isEquivalenceRel_iff_validOnFrame_S5 {R : SetRel W W} (k : K) :
    IsEquivalenceRel R ↔
      ∀ φ : ModalFormula K,
        (φ.box.imp φ).ValidOnFrame R ∧ (φ.dia.imp φ.dia.box).ValidOnFrame R := by
  rw [isEquivalenceRel_iff_isRefl_and_isEuclidean, forall_and,
    ← isRefl_iff_forall_validOnFrame_axiomT k,
    ← isEuclidean_iff_forall_validOnFrame_axiomFive k]

/-! #### Dummett--Lemmon S4.2 global directedness vs. local convergence (Section 9) -/

/-- A homogeneous binary relation $R$ is *globally directed* (in the sense of Dummett and Lemmon
for $\mathsf{S4.2}$) if every pair of elements $y, z \in D$ shares a common $R$-successor $w$,
without requiring $y$ and $z$ to share a common $R$-predecessor. -/
def IsGloballyDirected (R : SetRel D D) : Prop :=
  ∀ y z : D, ∃ w : D, (y, w) ∈ R ∧ (z, w) ∈ R

/-- Definitional expansion of `IsGloballyDirected`. -/
lemma isGloballyDirected_def (R : SetRel D D) :
    IsGloballyDirected R = ∀ y z : D, ∃ w : D, (y, w) ∈ R ∧ (z, w) ∈ R := rfl

/-- Unfolding characterization of `IsGloballyDirected`. -/
@[simp, grind =]
theorem isGloballyDirected_iff {R : SetRel D D} :
    IsGloballyDirected R ↔ ∀ y z : D, ∃ w : D, (y, w) ∈ R ∧ (z, w) ∈ R := Iff.rfl

/-- Every globally directed relation is locally convergent ($\mathbf{P14}$). -/
theorem IsGloballyDirected.isConvergent {R : SetRel D D} (h : IsGloballyDirected R) :
    IsConvergent R :=
  fun _ y z _ _ ↦ h y z

/-- The identity relation `SetRel.id` on any domain $D$ is reflexive ($\mathbf{P1}$), transitive
($\mathbf{P7}$), and locally convergent ($\mathbf{P14}$), hence is an $\mathsf{S4.2}$ frame. -/
theorem isRefl_and_isTrans_and_isConvergent_id :
    (SetRel.id : SetRel D D).IsRefl ∧
    (SetRel.id : SetRel D D).IsTrans ∧
    IsConvergent (SetRel.id : SetRel D D) :=
  ⟨⟨fun _ ↦ rfl⟩, ⟨fun _ _ _ hxy hyz ↦ hxy.trans hyz⟩,
    fun _ _ z hxy hxz ↦ ⟨z, hxy.symm.trans hxz, rfl⟩⟩

/-- On any domain $D$ with at least two distinct elements, the identity relation `SetRel.id` is
not globally directed: local convergence ($\mathbf{P14}$) does not imply Dummett--Lemmon global
directedness even on reflexive transitive frames. -/
theorem not_isGloballyDirected_id [Nontrivial D] :
    ¬ IsGloballyDirected (SetRel.id : SetRel D D) := by
  obtain ⟨y, z, hyz⟩ := exists_pair_ne D
  intro h
  obtain ⟨w, rfl, hzw⟩ := h y z
  exact hyz hzw.symm

end ModalCorrespondences

end Papers.arxiv_2609_13317
