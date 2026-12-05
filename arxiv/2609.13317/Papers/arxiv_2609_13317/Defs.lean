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

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Order.PartialOrder.Mereology.Defs

/-!
# The Fifteen Relational Properties, Relation-Algebraic Translation, and Empty Relation

This module formalizes Sections 2, 3, and 4 (first part) of `arXiv:2609.13317v1`:
- **Field of a relation**: `relField R` (`R.dom ∪ R.cod`) and its basic membership and emptiness
  properties.
- **The fifteen properties**: pointwise characterizations of the
  existing Mathlib/`PaperLib` properties `SetRel.IsRefl` ($\mathbf{P1}$), `SetRel.IsIrrefl`
  ($\mathbf{P2}$), `SetRel.IsSerial` ($\mathbf{P3}$), `SetRel.IsSymm` ($\mathbf{P4}$),
  `SetRel.IsAntisymm` ($\mathbf{P5}$), `SetRel.IsTrans` ($\mathbf{P7}$), and `SetRel.IsEuclidean`
  ($\mathbf{P13}$), together with the remaining eight properties `IsAsymm` ($\mathbf{P6}$),
  `IsAntiTrans` ($\mathbf{P8}$), `IsNegTrans` ($\mathbf{P9}$), `IsDense` ($\mathbf{P10}$),
  `IsStronglyConnex` ($\mathbf{P11}$), `IsConnex` ($\mathbf{P12}$), `IsConvergent`
  ($\mathbf{P14}$), and `IsWeaklyConnex` ($\mathbf{P15}$).
- **Relation-algebraic translation**: equivalences between all fifteen
  first-order relational properties and their point-free relation-algebraic equations/inclusions in
  terms of `SetRel.id`, `Set.univ`, `SetRel.inv`, complement `ᶜ`, intersection `∩`, union `∪`, and
  relative product `○`.
- **Empty relation**: complete satisfaction and failure profile of the
  empty relation `(∅ : SetRel D D)` on non-empty domains, including the singleton condition for
  connexity ($\mathbf{P12}$).
- **Property index and theory satisfaction**: the 15-element enumeration `RelProperty`,
  satisfaction `RelProperty.Holds`, `relTheory`, and `SatisfiesTheory`.

## Main declarations

- `relField`, `mem_relField_iff`, `relField_empty`, `relField_eq_empty_iff`.
- `IsAsymm`, `IsAntiTrans`, `IsNegTrans`, `IsDense`, `IsStronglyConnex`, `IsConnex`,
  `IsConvergent`, `IsWeaklyConnex`.
- `isRefl_iff_id_subset`, `isIrrefl_iff_inter_id_eq_empty`,
  `isSerial_iff_id_subset_comp_inv`, `isSymm_iff_eq_inv`,
  `isAntisymm_iff_inter_inv_subset_id`, `isAsymm_iff_inter_inv_eq_empty`,
  `isTrans_iff_comp_subset`, `isAntiTrans_iff_comp_subset_compl`,
  `isNegTrans_iff_compl_comp_compl_subset_compl`, `isDense_iff_subset_comp_self`,
  `isStronglyConnex_iff_univ_eq_union_inv`, `isConnex_iff_compl_id_subset_union_inv`,
  `isEuclidean_iff_inv_comp_subset`, `isConvergent_iff_inv_comp_subset_comp_inv`,
  `isWeaklyConnex_iff_inv_comp_subset_union_inv_union_id`.
- `empty_relation_profile`, `isConnex_empty_iff_subsingleton`.
- `RelProperty`, `RelProperty.Holds`, `relTheory`, `SatisfiesTheory`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`: `relField`, `relField_def`, `mem_relField_iff`,
  `dom_subset_relField`, `cod_subset_relField`, `relField_empty`, `relField_eq_empty_iff`,
  `isRefl_iff`, `isIrrefl_iff`, `isSerial_iff`, `isSymm_iff`, `isAntisymm_iff`, `isTrans_iff`,
  `isEuclidean_iff`, `IsAsymm`, `isAsymm_def`, `isAsymm_iff`, `isAsymm_iff_stdAsymm`,
  `IsAntiTrans`, `isAntiTrans_def`, `isAntiTrans_iff`, `IsNegTrans`, `isNegTrans_def`,
  `isNegTrans_iff`, `IsDense`, `isDense_def`, `isDense_iff`, `IsStronglyConnex`,
  `isStronglyConnex_def`, `isStronglyConnex_iff`, `isStronglyConnex_iff_stdTotal`, `IsConnex`,
  `isConnex_def`, `isConnex_iff`, `isConnex_iff_stdTrichotomous`, `IsConvergent`,
  `isConvergent_def`, `isConvergent_iff`, `IsWeaklyConnex`, `isWeaklyConnex_def`,
  `isWeaklyConnex_iff`.
- `binary_relations_catalogue_Final.tex`:
  `isRefl_iff_id_subset`, `isIrrefl_iff_inter_id_eq_empty`,
  `isSerial_iff_id_subset_comp_inv`, `isSymm_iff_eq_inv`,
  `isAntisymm_iff_inter_inv_subset_id`, `isAsymm_iff_inter_inv_eq_empty`,
  `isTrans_iff_comp_subset`, `isAntiTrans_iff_comp_subset_compl`,
  `isNegTrans_iff_compl_comp_compl_subset_compl`, `isDense_iff_subset_comp_self`,
  `isStronglyConnex_iff_univ_eq_union_inv`, `isConnex_iff_compl_id_subset_union_inv`,
  `isEuclidean_iff_inv_comp_subset`, `isConvergent_iff_inv_comp_subset_comp_inv`,
  `isWeaklyConnex_iff_inv_comp_subset_union_inv_union_id`.
- `binary_relations_catalogue_Final.tex`:
  `isIrrefl_empty`, `isAntisymm_empty`, `isAsymm_empty`, `isAntiTrans_empty`, `isNegTrans_empty`,
  `isDense_empty`, `isEuclidean_empty`, `isConvergent_empty`, `isWeaklyConnex_empty`,
  `not_isRefl_empty`, `not_isSerial_empty`, `not_isStronglyConnex_empty`, `not_isConnex_empty`,
  `isConnex_empty_of_subsingleton`, `isConnex_empty_iff_subsingleton`, `empty_relation_profile`.
- `binary_relations_catalogue_Final.tex`: `RelProperty`, `instFintypeRelProperty`,
  `card_relProperty`, `RelProperty.Holds`, `RelProperty.holds_p1`--`RelProperty.holds_p15`,
  `relTheory`, `relTheory_def`, `mem_relTheory_iff`, `SatisfiesTheory`, `satisfiesTheory_def`,
  `satisfiesTheory_iff`, `satisfiesTheory_iff_subset_relTheory`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel

universe u

section RelationDefinitions

variable {D : Type u} {R : SetRel D D}

/-! ### Field of a binary relation -/

/-- The *field* $\mathrm{field}(R) = \mathrm{dom}(R) \cup \mathrm{cod}(R)$ of a homogeneous binary
relation $R \subseteq D \times D$, consisting of all points occurring in at least one ordered pair
of $R$. -/
def relField (R : SetRel D D) : Set D := R.dom ∪ R.cod

/-- Definitional expansion of `relField`. -/
lemma relField_def (R : SetRel D D) : relField R = R.dom ∪ R.cod := rfl

/-- A point $x \in D$ belongs to `relField R` iff it occurs as the first or second component of a
pair in $R$. -/
@[simp, grind =]
theorem mem_relField_iff {x : D} : x ∈ relField R ↔ ∃ y : D, (x, y) ∈ R ∨ (y, x) ∈ R := by
  simp only [relField_def, Set.mem_union, mem_dom, mem_cod, ← exists_or]

/-- The domain of $R$ is contained in `relField R`. -/
theorem dom_subset_relField (R : SetRel D D) : R.dom ⊆ relField R := Set.subset_union_left

/-- The codomain of $R$ is contained in `relField R`. -/
theorem cod_subset_relField (R : SetRel D D) : R.cod ⊆ relField R := Set.subset_union_right

/-- The field of the empty relation is empty. -/
@[simp]
theorem relField_empty : relField (∅ : SetRel D D) = ∅ := by
  simp [relField_def]

/-- The field of $R$ is empty if and only if $R$ itself is empty. -/
@[simp]
theorem relField_eq_empty_iff : relField R = ∅ ↔ R = ∅ := by
  simp [relField_def]

/-! ### The fifteen properties of a homogeneous binary relation -/

/-- Explicit pointwise characterization of reflexivity ($\mathbf{P1}$, `SetRel.IsRefl`):
$\forall x \in D,\; (x, x) \in R$. -/
theorem isRefl_iff : R.IsRefl ↔ ∀ x : D, (x, x) ∈ R :=
  ⟨fun h x ↦ h.refl x, fun h ↦ ⟨h⟩⟩

/-- Explicit pointwise characterization of irreflexivity ($\mathbf{P2}$, `SetRel.IsIrrefl`):
$\forall x \in D,\; (x, x) \notin R$. -/
theorem isIrrefl_iff : R.IsIrrefl ↔ ∀ x : D, (x, x) ∉ R :=
  ⟨fun h x ↦ h.irrefl x, fun h ↦ ⟨h⟩⟩

/-- Explicit pointwise characterization of seriality ($\mathbf{P3}$, `SetRel.IsSerial`):
$\forall x \in D,\; \exists y \in D,\; (x, y) \in R$. -/
theorem isSerial_iff : R.IsSerial ↔ ∀ x : D, ∃ y : D, (x, y) ∈ R :=
  SetRel.isSerial_iff

/-- Explicit pointwise characterization of symmetry ($\mathbf{P4}$, `SetRel.IsSymm`):
$\forall x, y \in D,\; (x, y) \in R \to (y, x) \in R$. -/
theorem isSymm_iff : R.IsSymm ↔ ∀ ⦃x y : D⦄, (x, y) ∈ R → (y, x) ∈ R :=
  ⟨fun h _ _ hxy ↦ h.symm _ _ hxy, fun h ↦ ⟨fun _ _ hxy ↦ h hxy⟩⟩

/-- Explicit pointwise characterization of antisymmetry ($\mathbf{P5}$, `SetRel.IsAntisymm`):
$\forall x, y \in D,\; (x, y) \in R \to (y, x) \in R \to x = y$. -/
theorem isAntisymm_iff :
    PaperLib.SetRel.IsAntisymm R ↔ ∀ ⦃x y : D⦄, (x, y) ∈ R → (y, x) ∈ R → x = y :=
  ⟨fun h _ _ hxy hyx ↦ @PaperLib.SetRel.antisymm _ R h _ _ hxy hyx,
    fun h ↦ ⟨fun _ _ hxy hyx ↦ h hxy hyx⟩⟩

/-- Property $\mathbf{P6}$ (*asymmetry*, $\mathsf{Asym}$):
$\forall x, y \in D,\; (x, y) \in R \to (y, x) \notin R$. -/
def IsAsymm (R : SetRel D D) : Prop :=
  ∀ ⦃x y : D⦄, (x, y) ∈ R → (y, x) ∉ R

/-- Definitional expansion of `IsAsymm`. -/
lemma isAsymm_def (R : SetRel D D) :
    IsAsymm R = ∀ ⦃x y : D⦄, (x, y) ∈ R → (y, x) ∉ R := rfl

/-- Unfolding characterization of `IsAsymm`. -/
@[simp, grind =]
theorem isAsymm_iff :
    IsAsymm R ↔ ∀ ⦃x y : D⦄, (x, y) ∈ R → (y, x) ∉ R := Iff.rfl

/-- `IsAsymm R` is equivalent to `Std.Asymm (· ~[R] ·)`. -/
theorem isAsymm_iff_stdAsymm : IsAsymm R ↔ Std.Asymm (· ~[R] ·) :=
  ⟨fun h ↦ ⟨fun _ _ hxy ↦ h hxy⟩, fun h _ _ hxy ↦ h.asymm _ _ hxy⟩

/-- Explicit pointwise characterization of transitivity ($\mathbf{P7}$, `SetRel.IsTrans`):
$\forall x, y, z \in D,\; (x, y) \in R \to (y, z) \in R \to (x, z) \in R$. -/
theorem isTrans_iff : R.IsTrans ↔ ∀ ⦃x y z : D⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R :=
  ⟨fun h _ _ _ hxy hyz ↦ h.trans _ _ _ hxy hyz, fun h ↦ ⟨fun _ _ _ hxy hyz ↦ h hxy hyz⟩⟩

/-- Property $\mathbf{P8}$ (*anti-transitivity*, $\mathsf{AntiTrans}$):
$\forall x, y, z \in D,\; (x, y) \in R \to (y, z) \in R \to (x, z) \notin R$. -/
def IsAntiTrans (R : SetRel D D) : Prop :=
  ∀ ⦃x y z : D⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∉ R

/-- Definitional expansion of `IsAntiTrans`. -/
lemma isAntiTrans_def (R : SetRel D D) :
    IsAntiTrans R = ∀ ⦃x y z : D⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∉ R := rfl

/-- Unfolding characterization of `IsAntiTrans`. -/
@[simp, grind =]
theorem isAntiTrans_iff :
    IsAntiTrans R ↔ ∀ ⦃x y z : D⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∉ R := Iff.rfl

/-- Property $\mathbf{P9}$ (*negative transitivity*, $\mathsf{NegTrans}$):
$\forall x, y, z \in D,\; (x, y) \notin R \to (y, z) \notin R \to (x, z) \notin R$. -/
def IsNegTrans (R : SetRel D D) : Prop :=
  ∀ ⦃x y z : D⦄, (x, y) ∉ R → (y, z) ∉ R → (x, z) ∉ R

/-- Definitional expansion of `IsNegTrans`. -/
lemma isNegTrans_def (R : SetRel D D) :
    IsNegTrans R = ∀ ⦃x y z : D⦄, (x, y) ∉ R → (y, z) ∉ R → (x, z) ∉ R := rfl

/-- Unfolding characterization of `IsNegTrans`. -/
@[simp, grind =]
theorem isNegTrans_iff :
    IsNegTrans R ↔ ∀ ⦃x y z : D⦄, (x, y) ∉ R → (y, z) ∉ R → (x, z) ∉ R := Iff.rfl

/-- Property $\mathbf{P10}$ (*density*, $\mathsf{Dense}$):
$\forall x, y \in D,\; (x, y) \in R \to \exists z \in D,\; (x, z) \in R \land (z, y) \in R$. -/
def IsDense (R : SetRel D D) : Prop :=
  ∀ ⦃x y : D⦄, (x, y) ∈ R → ∃ z : D, (x, z) ∈ R ∧ (z, y) ∈ R

/-- Definitional expansion of `IsDense`. -/
lemma isDense_def (R : SetRel D D) :
    IsDense R = ∀ ⦃x y : D⦄, (x, y) ∈ R → ∃ z : D, (x, z) ∈ R ∧ (z, y) ∈ R := rfl

/-- Unfolding characterization of `IsDense`. -/
@[simp, grind =]
theorem isDense_iff :
    IsDense R ↔ ∀ ⦃x y : D⦄, (x, y) ∈ R → ∃ z : D, (x, z) ∈ R ∧ (z, y) ∈ R := Iff.rfl

/-- Property $\mathbf{P11}$ (*strong connexity*, $\mathsf{SConn}$):
$\forall x, y \in D,\; (x, y) \in R \lor (y, x) \in R$. -/
def IsStronglyConnex (R : SetRel D D) : Prop :=
  ∀ x y : D, (x, y) ∈ R ∨ (y, x) ∈ R

/-- Definitional expansion of `IsStronglyConnex`. -/
lemma isStronglyConnex_def (R : SetRel D D) :
    IsStronglyConnex R = ∀ x y : D, (x, y) ∈ R ∨ (y, x) ∈ R := rfl

/-- Unfolding characterization of `IsStronglyConnex`. -/
@[simp, grind =]
theorem isStronglyConnex_iff :
    IsStronglyConnex R ↔ ∀ x y : D, (x, y) ∈ R ∨ (y, x) ∈ R := Iff.rfl

/-- `IsStronglyConnex R` is equivalent to `Std.Total (· ~[R] ·)`. -/
theorem isStronglyConnex_iff_stdTotal : IsStronglyConnex R ↔ Std.Total (· ~[R] ·) :=
  ⟨fun h ↦ ⟨h⟩, fun h x y ↦ h.total x y⟩

/-- Property $\mathbf{P12}$ (*connexity*, $\mathsf{Conn}$):
$\forall x, y \in D,\; (x, y) \in R \lor (y, x) \in R \lor x = y$. -/
def IsConnex (R : SetRel D D) : Prop :=
  ∀ x y : D, (x, y) ∈ R ∨ (y, x) ∈ R ∨ x = y

/-- Definitional expansion of `IsConnex`. -/
lemma isConnex_def (R : SetRel D D) :
    IsConnex R = ∀ x y : D, (x, y) ∈ R ∨ (y, x) ∈ R ∨ x = y := rfl

/-- Unfolding characterization of `IsConnex`. -/
@[simp, grind =]
theorem isConnex_iff :
    IsConnex R ↔ ∀ x y : D, (x, y) ∈ R ∨ (y, x) ∈ R ∨ x = y := Iff.rfl

/-- `IsConnex R` is equivalent to `Std.Trichotomous (· ~[R] ·)`. -/
theorem isConnex_iff_stdTrichotomous : IsConnex R ↔ Std.Trichotomous (· ~[R] ·) := by
  refine ⟨fun h ↦ ⟨fun x y hxy hyx ↦ ?_⟩, fun h x y ↦ ?_⟩
  · rcases h x y with h1 | h2 | h3
    · exact False.elim (hxy h1)
    · exact False.elim (hyx h2)
    · exact h3
  · by_cases hxy : (x, y) ∈ R
    · exact Or.inl hxy
    · by_cases hyx : (y, x) ∈ R
      · exact Or.inr (Or.inl hyx)
      · exact Or.inr (Or.inr (h.trichotomous x y hxy hyx))

/-- Explicit pointwise characterization of Euclideanness ($\mathbf{P13}$, `SetRel.IsEuclidean`):
$\forall x, y, z \in D,\; (x, y) \in R \to (x, z) \in R \to (y, z) \in R$. -/
theorem isEuclidean_iff :
    R.IsEuclidean ↔ ∀ ⦃x y z : D⦄, (x, y) ∈ R → (x, z) ∈ R → (y, z) ∈ R :=
  SetRel.isEuclidean_iff

/-- Property $\mathbf{P14}$ (*convergence*, $\mathsf{Conv}$):
$\forall x, y, z \in D,\; (x, y) \in R \to (x, z) \in R \to \exists w \in D,\;
(y, w) \in R \land (z, w) \in R$. -/
def IsConvergent (R : SetRel D D) : Prop :=
  ∀ ⦃x y z : D⦄, (x, y) ∈ R → (x, z) ∈ R → ∃ w : D, (y, w) ∈ R ∧ (z, w) ∈ R

/-- Definitional expansion of `IsConvergent`. -/
lemma isConvergent_def (R : SetRel D D) :
    IsConvergent R = ∀ ⦃x y z : D⦄, (x, y) ∈ R → (x, z) ∈ R →
      ∃ w : D, (y, w) ∈ R ∧ (z, w) ∈ R := rfl

/-- Unfolding characterization of `IsConvergent`. -/
@[simp, grind =]
theorem isConvergent_iff :
    IsConvergent R ↔ ∀ ⦃x y z : D⦄, (x, y) ∈ R → (x, z) ∈ R →
      ∃ w : D, (y, w) ∈ R ∧ (z, w) ∈ R := Iff.rfl

/-- Property $\mathbf{P15}$ (*weak connexity*, $\mathsf{WConn}$):
$\forall x, y, z \in D,\; (x, y) \in R \to (x, z) \in R \to
(y, z) \in R \lor (z, y) \in R \lor y = z$. -/
def IsWeaklyConnex (R : SetRel D D) : Prop :=
  ∀ ⦃x y z : D⦄, (x, y) ∈ R → (x, z) ∈ R → (y, z) ∈ R ∨ (z, y) ∈ R ∨ y = z

/-- Definitional expansion of `IsWeaklyConnex`. -/
lemma isWeaklyConnex_def (R : SetRel D D) :
    IsWeaklyConnex R = ∀ ⦃x y z : D⦄, (x, y) ∈ R → (x, z) ∈ R →
      (y, z) ∈ R ∨ (z, y) ∈ R ∨ y = z := rfl

/-- Unfolding characterization of `IsWeaklyConnex`. -/
@[simp, grind =]
theorem isWeaklyConnex_iff :
    IsWeaklyConnex R ↔ ∀ ⦃x y z : D⦄, (x, y) ∈ R → (x, z) ∈ R →
      (y, z) ∈ R ∨ (z, y) ∈ R ∨ y = z := Iff.rfl

/-! ### Relation-algebraic translation of the fifteen properties -/

/-- Relation-algebraic translation of reflexivity ($\mathbf{P1}$):
$R$ is reflexive iff $1' \subseteq R$. -/
theorem isRefl_iff_id_subset : R.IsRefl ↔ SetRel.id ⊆ R :=
  SetRel.id_subset_iff.symm

/-- Relation-algebraic translation of irreflexivity ($\mathbf{P2}$):
$R$ is irreflexive iff $R \cap 1' = \varnothing$. -/
theorem isIrrefl_iff_inter_id_eq_empty : R.IsIrrefl ↔ R ∩ SetRel.id = ∅ := by
  rw [isIrrefl_iff, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ⟨x, y⟩ hxy ↦ ?_, fun h x hxx ↦ h (x, x) ⟨hxx, rfl⟩⟩
  rcases hxy with ⟨hR, rfl⟩
  exact h x hR

/-- Relation-algebraic translation of seriality ($\mathbf{P3}$):
$R$ is serial iff $1' \subseteq R ; R^\smile$. -/
theorem isSerial_iff_id_subset_comp_inv : R.IsSerial ↔ SetRel.id ⊆ R ○ R.inv := by
  rw [isSerial_iff]
  refine ⟨fun h ⟨x, y⟩ hxy ↦ ?_, fun h x ↦ ?_⟩
  · change x = y at hxy
    subst hxy
    obtain ⟨z, hxz⟩ := h x
    exact ⟨z, hxz, hxz⟩
  · have hxx : (x, x) ∈ (SetRel.id : SetRel D D) := rfl
    obtain ⟨y, hxy, _⟩ := h hxx
    exact ⟨y, hxy⟩

/-- Relation-algebraic translation of symmetry ($\mathbf{P4}$):
$R$ is symmetric iff $R = R^\smile$. -/
theorem isSymm_iff_eq_inv : R.IsSymm ↔ R = R.inv :=
  SetRel.inv_eq_self_iff.symm.trans eq_comm

/-- Relation-algebraic translation of antisymmetry ($\mathbf{P5}$):
$R$ is antisymmetric iff $R \cap R^\smile \subseteq 1'$. -/
theorem isAntisymm_iff_inter_inv_subset_id :
    PaperLib.SetRel.IsAntisymm R ↔ R ∩ R.inv ⊆ SetRel.id := by
  rw [isAntisymm_iff]
  exact ⟨fun h ⟨x, y⟩ ⟨hxy, hyx⟩ ↦ h hxy hyx, fun h x y hxy hyx ↦ @h (x, y) ⟨hxy, hyx⟩⟩

/-- Relation-algebraic translation of asymmetry ($\mathbf{P6}$):
$R$ is asymmetric iff $R \cap R^\smile = \varnothing$. -/
theorem isAsymm_iff_inter_inv_eq_empty : IsAsymm R ↔ R ∩ R.inv = ∅ := by
  rw [isAsymm_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ⟨x, y⟩ ⟨hxy, hyx⟩ ↦ h hxy hyx, fun h x y hxy hyx ↦ h (x, y) ⟨hxy, hyx⟩⟩

/-- Relation-algebraic translation of transitivity ($\mathbf{P7}$):
$R$ is transitive iff $R ; R \subseteq R$. -/
theorem isTrans_iff_comp_subset : R.IsTrans ↔ R ○ R ⊆ R :=
  SetRel.isTrans_iff_comp_subset_self

/-- Relation-algebraic translation of anti-transitivity ($\mathbf{P8}$):
$R$ is anti-transitive iff $R ; R \subseteq \overline{R}$. -/
theorem isAntiTrans_iff_comp_subset_compl : IsAntiTrans R ↔ R ○ R ⊆ Rᶜ := by
  rw [isAntiTrans_iff]
  exact ⟨fun h ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ h hxy hyz, fun h x y z hxy hyz ↦ @h (x, z) ⟨y, hxy, hyz⟩⟩

/-- Relation-algebraic translation of negative transitivity ($\mathbf{P9}$):
$R$ is negatively transitive iff $\overline{R} ; \overline{R} \subseteq \overline{R}$. -/
theorem isNegTrans_iff_compl_comp_compl_subset_compl : IsNegTrans R ↔ Rᶜ ○ Rᶜ ⊆ Rᶜ := by
  rw [isNegTrans_iff]
  exact ⟨fun h ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ h hxy hyz, fun h x y z hxy hyz ↦ @h (x, z) ⟨y, hxy, hyz⟩⟩

/-- Relation-algebraic translation of density ($\mathbf{P10}$):
$R$ is dense iff $R \subseteq R ; R$. -/
theorem isDense_iff_subset_comp_self : IsDense R ↔ R ⊆ R ○ R := by
  rw [isDense_iff]
  exact ⟨fun h ⟨x, y⟩ hxy ↦ h hxy, fun h x y hxy ↦ @h (x, y) hxy⟩

/-- Relation-algebraic translation of strong connexity ($\mathbf{P11}$):
$R$ is strongly connex iff $1 = R \cup R^\smile$. -/
theorem isStronglyConnex_iff_univ_eq_union_inv :
    IsStronglyConnex R ↔ (Set.univ : SetRel D D) = R ∪ R.inv := by
  rw [isStronglyConnex_iff, eq_comm, Set.eq_univ_iff_forall]
  exact ⟨fun h ⟨x, y⟩ ↦ h x y, fun h x y ↦ h (x, y)⟩

/-- Relation-algebraic translation of connexity ($\mathbf{P12}$):
$R$ is connex iff $\overline{1'} \subseteq R \cup R^\smile$. -/
theorem isConnex_iff_compl_id_subset_union_inv :
    IsConnex R ↔ (SetRel.id : SetRel D D)ᶜ ⊆ R ∪ R.inv := by
  rw [isConnex_iff]
  refine ⟨fun h ⟨x, y⟩ hne ↦ ?_, fun h x y ↦ ?_⟩
  · rcases h x y with hxy | hyx | hxy
    · exact Or.inl hxy
    · exact Or.inr hyx
    · exact False.elim (hne hxy)
  · by_cases hxy : x = y
    · exact Or.inr (Or.inr hxy)
    · have hmem : (x, y) ∈ (SetRel.id : SetRel D D)ᶜ := hxy
      rcases h hmem with hR | hRinv
      · exact Or.inl hR
      · exact Or.inr (Or.inl hRinv)

/-- Relation-algebraic translation of Euclideanness ($\mathbf{P13}$):
$R$ is Euclidean iff $R^\smile ; R \subseteq R$. -/
theorem isEuclidean_iff_inv_comp_subset : R.IsEuclidean ↔ R.inv ○ R ⊆ R := by
  rw [isEuclidean_iff]
  refine ⟨fun h ⟨y, z⟩ ⟨x, hxy, hxz⟩ ↦ h hxy hxz, fun h x y z hxy hxz ↦ ?_⟩
  have hyz : (y, z) ∈ R.inv ○ R := ⟨x, hxy, hxz⟩
  exact h hyz

/-- Relation-algebraic translation of convergence ($\mathbf{P14}$):
$R$ is convergent iff $R^\smile ; R \subseteq R ; R^\smile$. -/
theorem isConvergent_iff_inv_comp_subset_comp_inv :
    IsConvergent R ↔ R.inv ○ R ⊆ R ○ R.inv := by
  rw [isConvergent_iff]
  refine ⟨fun h ⟨y, z⟩ ⟨x, hxy, hxz⟩ ↦ h hxy hxz, fun h x y z hxy hxz ↦ ?_⟩
  have hyz : (y, z) ∈ R.inv ○ R := ⟨x, hxy, hxz⟩
  exact h hyz

/-- Relation-algebraic translation of weak connexity ($\mathbf{P15}$):
$R$ is weakly connex iff $R^\smile ; R \subseteq R \cup R^\smile \cup 1'$. -/
theorem isWeaklyConnex_iff_inv_comp_subset_union_inv_union_id :
    IsWeaklyConnex R ↔ R.inv ○ R ⊆ R ∪ R.inv ∪ SetRel.id := by
  rw [isWeaklyConnex_iff]
  refine ⟨fun h ⟨y, z⟩ ⟨x, hxy, hxz⟩ ↦ ?_, fun h x y z hxy hxz ↦ ?_⟩
  · rcases h hxy hxz with hyz | hzy | hyz
    · exact Or.inl (Or.inl hyz)
    · exact Or.inl (Or.inr hzy)
    · exact Or.inr hyz
  · have hyz_mem : (y, z) ∈ R.inv ○ R := ⟨x, hxy, hxz⟩
    rcases h hyz_mem with (hyz | hzy) | hyz
    · exact Or.inl hyz
    · exact Or.inr (Or.inl hzy)
    · exact Or.inr (Or.inr hyz)

/-- Relation-algebraic derivation of density ($\mathbf{P10}$) from reflexivity ($\mathbf{P1}$):
$1' \subseteq R \implies R = 1' ; R \subseteq R ; R$. -/
theorem isDense_of_isRefl_algebraic (h1 : R.IsRefl) : IsDense R := by
  rw [isDense_iff_subset_comp_self]
  have hid : SetRel.id ⊆ R := isRefl_iff_id_subset.mp h1
  calc
    R = SetRel.id ○ R := (SetRel.id_comp R).symm
    _ ⊆ R ○ R := SetRel.comp_subset_comp_left hid

/-- Relation-algebraic derivation of convergence ($\mathbf{P14}$) from symmetry ($\mathbf{P4}$):
$R = R^\smile \implies R^\smile ; R = R ; R^\smile$. -/
theorem isConvergent_of_isSymm_algebraic (h4 : R.IsSymm) : IsConvergent R := by
  rw [isConvergent_iff_inv_comp_subset_comp_inv]
  have hinv : R = R.inv := isSymm_iff_eq_inv.mp h4
  rw [← hinv]

/-! ### The empty relation profile -/

/-- The empty relation on any domain $D$ is irreflexive ($\mathbf{P2}$). -/
theorem isIrrefl_empty : (∅ : SetRel D D).IsIrrefl :=
  ⟨fun _ h ↦ h⟩

/-- The empty relation on any domain $D$ is antisymmetric ($\mathbf{P5}$). -/
theorem isAntisymm_empty : PaperLib.SetRel.IsAntisymm (∅ : SetRel D D) :=
  ⟨fun _ _ h ↦ False.elim h⟩

/-- The empty relation on any domain $D$ is asymmetric ($\mathbf{P6}$). -/
theorem isAsymm_empty : IsAsymm (∅ : SetRel D D) :=
  fun _ _ h ↦ False.elim h

/-- The empty relation on any domain $D$ is anti-transitive ($\mathbf{P8}$). -/
theorem isAntiTrans_empty : IsAntiTrans (∅ : SetRel D D) :=
  fun _ _ _ h ↦ False.elim h

/-- The empty relation on any domain $D$ is negatively transitive ($\mathbf{P9}$). -/
theorem isNegTrans_empty : IsNegTrans (∅ : SetRel D D) :=
  fun _ _ _ _ _ h ↦ h

/-- The empty relation on any domain $D$ is dense ($\mathbf{P10}$). -/
theorem isDense_empty : IsDense (∅ : SetRel D D) :=
  fun _ _ h ↦ False.elim h

/-- The empty relation on any domain $D$ is Euclidean ($\mathbf{P13}$). -/
theorem isEuclidean_empty : (∅ : SetRel D D).IsEuclidean :=
  fun _ _ _ h ↦ False.elim h

/-- The empty relation on any domain $D$ is convergent ($\mathbf{P14}$). -/
theorem isConvergent_empty : IsConvergent (∅ : SetRel D D) :=
  fun _ _ _ h ↦ False.elim h

/-- The empty relation on any domain $D$ is weakly connex ($\mathbf{P15}$). -/
theorem isWeaklyConnex_empty : IsWeaklyConnex (∅ : SetRel D D) :=
  fun _ _ _ h ↦ False.elim h

/-- On a non-empty domain $D$, the empty relation is not reflexive ($\mathbf{P1}$). -/
theorem not_isRefl_empty [Nonempty D] : ¬ (∅ : SetRel D D).IsRefl := by
  obtain ⟨x⟩ := ‹Nonempty D›
  intro h
  exact h.refl x

/-- On a non-empty domain $D$, the empty relation is not serial ($\mathbf{P3}$). -/
theorem not_isSerial_empty [Nonempty D] : ¬ (∅ : SetRel D D).IsSerial := by
  obtain ⟨x⟩ := ‹Nonempty D›
  intro h
  obtain ⟨_, hx⟩ := h x
  exact hx

/-- On a non-empty domain $D$, the empty relation is not strongly connex ($\mathbf{P11}$). -/
theorem not_isStronglyConnex_empty [Nonempty D] : ¬ IsStronglyConnex (∅ : SetRel D D) := by
  obtain ⟨x⟩ := ‹Nonempty D›
  intro h
  rcases h x x with hxx | hxx <;> exact hxx

/-- On a domain $D$ with at least two distinct elements, the empty relation is not connex
($\mathbf{P12}$). -/
theorem not_isConnex_empty [Nontrivial D] : ¬ IsConnex (∅ : SetRel D D) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  intro h
  rcases h x y with h1 | h2 | h3
  · exact h1
  · exact h2
  · exact hxy h3

/-- On a subsingleton domain $D$, the empty relation is connex ($\mathbf{P12}$). -/
theorem isConnex_empty_of_subsingleton [Subsingleton D] : IsConnex (∅ : SetRel D D) :=
  fun x y ↦ Or.inr (Or.inr (Subsingleton.elim x y))

/-- The empty relation on $D$ is connex ($\mathbf{P12}$) if and only if $D$ is a subsingleton. -/
theorem isConnex_empty_iff_subsingleton : IsConnex (∅ : SetRel D D) ↔ Subsingleton D := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ isConnex_empty_of_subsingleton⟩
  rcases h x y with h1 | h2 | h3
  · exact False.elim h1
  · exact False.elim h2
  · exact h3

/-- Complete satisfaction and failure profile of the empty relation `(∅ : SetRel D D)` on a
non-empty domain $D$: it satisfies $\mathbf{P2}$, $\mathbf{P4}$, $\mathbf{P5}$, $\mathbf{P6}$,
$\mathbf{P7}$, $\mathbf{P8}$, $\mathbf{P9}$, $\mathbf{P10}$, $\mathbf{P13}$, $\mathbf{P14}$, and
$\mathbf{P15}$, fails $\mathbf{P1}$, $\mathbf{P3}$, and $\mathbf{P11}$, and satisfies
$\mathbf{P12}$ if and only if $D$ is a subsingleton. -/
theorem empty_relation_profile [Nonempty D] :
    (∅ : SetRel D D).IsIrrefl ∧
    (∅ : SetRel D D).IsSymm ∧
    PaperLib.SetRel.IsAntisymm (∅ : SetRel D D) ∧
    IsAsymm (∅ : SetRel D D) ∧
    (∅ : SetRel D D).IsTrans ∧
    IsAntiTrans (∅ : SetRel D D) ∧
    IsNegTrans (∅ : SetRel D D) ∧
    IsDense (∅ : SetRel D D) ∧
    (∅ : SetRel D D).IsEuclidean ∧
    IsConvergent (∅ : SetRel D D) ∧
    IsWeaklyConnex (∅ : SetRel D D) ∧
    ¬ (∅ : SetRel D D).IsRefl ∧
    ¬ (∅ : SetRel D D).IsSerial ∧
    ¬ IsStronglyConnex (∅ : SetRel D D) ∧
    (IsConnex (∅ : SetRel D D) ↔ Subsingleton D) :=
  ⟨isIrrefl_empty, SetRel.isSymm_empty, isAntisymm_empty, isAsymm_empty, SetRel.isTrans_empty,
    isAntiTrans_empty, isNegTrans_empty, isDense_empty, isEuclidean_empty, isConvergent_empty,
    isWeaklyConnex_empty, not_isRefl_empty, not_isSerial_empty, not_isStronglyConnex_empty,
    isConnex_empty_iff_subsingleton⟩

end RelationDefinitions

/-! ### The fifteen-element property index type and theory satisfaction -/

/-- Enumeration of the fifteen relational properties $\mathbf{P1}$--$\mathbf{P15}$. -/
inductive RelProperty : Type
  | p1  : RelProperty
  | p2  : RelProperty
  | p3  : RelProperty
  | p4  : RelProperty
  | p5  : RelProperty
  | p6  : RelProperty
  | p7  : RelProperty
  | p8  : RelProperty
  | p9  : RelProperty
  | p10 : RelProperty
  | p11 : RelProperty
  | p12 : RelProperty
  | p13 : RelProperty
  | p14 : RelProperty
  | p15 : RelProperty
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `RelProperty` enumerating all fifteen properties
$\mathbf{P1}$--$\mathbf{P15}$. -/
instance instFintypeRelProperty : Fintype RelProperty where
  elems := {.p1, .p2, .p3, .p4, .p5, .p6, .p7, .p8, .p9, .p10, .p11, .p12, .p13, .p14, .p15}
  complete x := by cases x <;> decide

/-- The type `RelProperty` of catalogued relational properties has cardinality $15$. -/
@[simp]
theorem card_relProperty : Fintype.card RelProperty = 15 := rfl

namespace RelProperty

variable {D : Type u} {R : SetRel D D}

/-- Semantic satisfaction `p.Holds R` of a catalogued property `p : RelProperty` by a homogeneous
binary relation `R : SetRel D D`. -/
def Holds (p : RelProperty) (R : SetRel D D) : Prop :=
  match p with
  | .p1  => R.IsRefl
  | .p2  => R.IsIrrefl
  | .p3  => R.IsSerial
  | .p4  => R.IsSymm
  | .p5  => PaperLib.SetRel.IsAntisymm R
  | .p6  => IsAsymm R
  | .p7  => R.IsTrans
  | .p8  => IsAntiTrans R
  | .p9  => IsNegTrans R
  | .p10 => IsDense R
  | .p11 => IsStronglyConnex R
  | .p12 => IsConnex R
  | .p13 => R.IsEuclidean
  | .p14 => IsConvergent R
  | .p15 => IsWeaklyConnex R

@[simp, grind =] theorem holds_p1 : RelProperty.p1.Holds R ↔ R.IsRefl := Iff.rfl
@[simp, grind =] theorem holds_p2 : RelProperty.p2.Holds R ↔ R.IsIrrefl := Iff.rfl
@[simp, grind =] theorem holds_p3 : RelProperty.p3.Holds R ↔ R.IsSerial := Iff.rfl
@[simp, grind =] theorem holds_p4 : RelProperty.p4.Holds R ↔ R.IsSymm := Iff.rfl
@[simp, grind =] theorem holds_p5 : RelProperty.p5.Holds R ↔ PaperLib.SetRel.IsAntisymm R :=
  Iff.rfl
@[simp, grind =] theorem holds_p6 : RelProperty.p6.Holds R ↔ IsAsymm R := Iff.rfl
@[simp, grind =] theorem holds_p7 : RelProperty.p7.Holds R ↔ R.IsTrans := Iff.rfl
@[simp, grind =] theorem holds_p8 : RelProperty.p8.Holds R ↔ IsAntiTrans R := Iff.rfl
@[simp, grind =] theorem holds_p9 : RelProperty.p9.Holds R ↔ IsNegTrans R := Iff.rfl
@[simp, grind =] theorem holds_p10 : RelProperty.p10.Holds R ↔ IsDense R := Iff.rfl
@[simp, grind =] theorem holds_p11 : RelProperty.p11.Holds R ↔ IsStronglyConnex R := Iff.rfl
@[simp, grind =] theorem holds_p12 : RelProperty.p12.Holds R ↔ IsConnex R := Iff.rfl
@[simp, grind =] theorem holds_p13 : RelProperty.p13.Holds R ↔ R.IsEuclidean := Iff.rfl
@[simp, grind =] theorem holds_p14 : RelProperty.p14.Holds R ↔ IsConvergent R := Iff.rfl
@[simp, grind =] theorem holds_p15 : RelProperty.p15.Holds R ↔ IsWeaklyConnex R := Iff.rfl

end RelProperty

section TheorySatisfaction

variable {D : Type u} {R : SetRel D D}

/-- The *theory* `relTheory R` of a binary relation `R : SetRel D D` is the set of all catalogued
properties `p : RelProperty` satisfied by `R`. -/
def relTheory (R : SetRel D D) : Set RelProperty := {p : RelProperty | p.Holds R}

/-- Definitional expansion of `relTheory`. -/
lemma relTheory_def (R : SetRel D D) : relTheory R = {p : RelProperty | p.Holds R} := rfl

/-- A property `p : RelProperty` belongs to `relTheory R` iff `p.Holds R`. -/
@[simp, grind =]
theorem mem_relTheory_iff {p : RelProperty} : p ∈ relTheory R ↔ p.Holds R := Iff.rfl

/-- A binary relation `R : SetRel D D` *satisfies* a set of properties `Γ : Set RelProperty` if
every `p ∈ Γ` holds on `R`. -/
def SatisfiesTheory (R : SetRel D D) (Γ : Set RelProperty) : Prop :=
  ∀ p ∈ Γ, p.Holds R

/-- Definitional expansion of `SatisfiesTheory`. -/
lemma satisfiesTheory_def (R : SetRel D D) (Γ : Set RelProperty) :
    SatisfiesTheory R Γ = ∀ p ∈ Γ, p.Holds R := rfl

/-- Unfolding characterization of `SatisfiesTheory`. -/
@[simp, grind =]
theorem satisfiesTheory_iff {Γ : Set RelProperty} :
    SatisfiesTheory R Γ ↔ ∀ p ∈ Γ, p.Holds R := Iff.rfl

/-- `SatisfiesTheory R Γ` holds if and only if `Γ ⊆ relTheory R`. -/
theorem satisfiesTheory_iff_subset_relTheory {Γ : Set RelProperty} :
    SatisfiesTheory R Γ ↔ Γ ⊆ relTheory R := Iff.rfl

end TheorySatisfaction

end Papers.arxiv_2609_13317
