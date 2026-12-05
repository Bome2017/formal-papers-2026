module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark V. Lawson, "Some étale groupoids as
   groupoids of fractions", arXiv:2609.34813, https://arxiv.org/abs/2609.34813. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Order
public import Papers.arxiv_2609_34813.FractionTopology

/-!
# Topological Partial Actions and Groupoids of Fractions

This module formalizes the application of the topological groupoid-of-fractions theory to
topological directed strongly partial actions from Section 3 of Mark V. Lawson's
*"Some étale groupoids as groupoids of fractions"* (`arXiv:2609.34813`, `PMA.tex` lines
577–628) under standard Lean axioms.

## Main declarations

- `PartialOp.IsTopologicalStronglyPartialAction`,
  `PartialOp.isTopologicalStronglyPartialAction_iff`, `PartialOp.continuous_inducedMap`,
  `PartialOp.isOpenMap_inducedMap`: topological strongly partial actions on a space `X`, requiring
  `dom(m)` and `im(m)` to be open and each induced map `f_m : dom(m) → im(m)` to be a local
  homeomorphism.
- `PartialOp.slicePreimage`, `PartialOp.slicePreimage_eq_subtype_preimage`,
  `PartialOp.isOpen_slicePreimage`: slice preimages `(U)m⁻¹ = (im(m) ∩ U)f_m⁻¹`, which are open
  whenever `U` is open.
- `PartialActionCat.basicOpen`, `actionTopologyBasis`,
  `isTopologicalBasis_actionTopologyBasis_generateFrom`: basic open sets `O(U, m)` and the
  topological basis `α` on `Quiver.Total (PartialActionCat P)`.
- `PartialActionTopology.instTopologicalSpacePartialActionCat`,
  `PartialActionTopology.instTopologicalSpaceTotalPartialActionCat`,
  `PartialActionCat.objHomeomorph`, `partialActionCat_etale_cancellative_leftReversible`:
  scoped object and arrow topologies making `C(X, M)` an étale cancellative left reversible
  topological category.
- `leftFracGroupoid_partialActionCat_etale_groupoid`, `rwBasicOpen`, `rwTopologyBasis`,
  `isOpen_rwBasicOpen`, `isTopologicalBasis_rwTopologyBasis`,
  `instTopologicalSpaceTotalLeftFracGroupoid_eq_generateFrom_rwTopologyBasis`,
  `image_rwBasicOpen_rwGroupoid`, `image_triple_rwBasicOpen_rwGroupoid`: combination with the
  fraction groupoid topology and identification of the Renault–Williams basic open sets
  `Z(U, m, n, V) = O(U, m)O(V, n)⁻¹`.
- `instIsTopologicalStronglyPartialActionSub`, `instIsTopologicalStronglyPartialActionShift`,
  `shiftPartialOp_not_right_reversible`: concrete discrete and Cantor-space witnesses together
  with a compiled counterexample showing that `C(X, M)` is left reversible rather than right
  reversible.

## Source correspondence

- `PMA.tex` (`arXiv:2609.34813`, lines 577–628):
  - `PMA.tex` lines 579–583: `PartialOp.IsTopologicalStronglyPartialAction`,
    `PartialOp.isTopologicalStronglyPartialAction_iff`, `PartialOp.continuous_inducedMap`,
    `PartialOp.isOpenMap_inducedMap`.
  - `PMA.tex` lines 585–587: `PartialOp.slicePreimage`,
    `PartialOp.slicePreimage_eq_subtype_preimage`, `PartialOp.isOpen_slicePreimage`.
  - `PMA.tex` lines 589–595: `PartialActionCat.basicOpen`, `PartialActionCat.basicOpen_inter_eq`,
    `PartialActionCat.basicOpen_inter_ne`, `actionTopologyBasis`,
    `isTopologicalBasis_actionTopologyBasis_generateFrom`.
  - `PMA.tex` lines 598–617 (`prop:eleven`): `PartialActionTopology`,
    `preimage_left_preimage_toX`, `preimage_right_preimage_toX`, `preimage_unit_basicOpen`,
    `isTopologicalCategory_partialActionCat`, `isEtaleCategory_partialActionCat`,
    `partialActionCat_etale_cancellative_leftReversible`.
  - `PMA.tex` lines 619–628: `leftFracGroupoid_partialActionCat_etale_groupoid`, `rwBasicOpen`,
    `rwTopologyBasis`, `isOpen_rwBasicOpen`,
    `instTopologicalSpaceTotalLeftFracGroupoid_eq_generateFrom_rwTopologyBasis`,
    `image_rwBasicOpen_rwGroupoid`, `image_triple_rwBasicOpen_rwGroupoid`.

## Formalization Notes

- Standing cancellativity assumption: `PMA.tex` line 599 (`prop:eleven`) concludes that `C(X, M)`
  is cancellative without repeating the hypothesis on `M`; cancellativity of `M` is the standing
  assumption carried from `PMA.tex` lines 260 and 577 (and `them:five` via embedding `M` in a
  group `N`), formalized here via `[IsCancelMul M]`.
- Reversibility side in `prop:eleven` (`PMA.tex` line 599): `PMA.tex` line 599 (`arXiv:2609.34813`)
  erroneously states that `C(X, M)` is "right reversible" instead of "left reversible". Under the
  paper's left-to-right composition and Section 2 (`prop:three`, `them:four`), directed strongly
  partial actions yield left reversible categories `C(X, M)` (`aC ∩ bC ≠ ∅` for common domain),
  and need not be right reversible (`Ca ∩ Cb ≠ ∅` for common range): in the binary Cantor shift
  `shiftPartialOp`, the morphisms `f : true :: false^ω ⟶ false^ω` and `g : false^ω ⟶ false^ω`
  of label `1` have equal codomain yet admit no common left multiple `c ≫ f = d ≫ g`
  (`shiftPartialOp_not_right_reversible`).
- Multiplication proof notation (`PMA.tex` line 607): in the proof of `prop:eleven`, `PMA.tex`
  line 607 writes `O(mn, U)` with reversed arguments for `O(U, mn)` and `O((U)m⁻¹, n)` for the
  second factor; in general a composable pair `(a, b)` with `ab ∈ O(U, mn)` need not have
  `b.left ∈ (U)m⁻¹`, whereas `O(U, m)` and `O(Set.univ, n)` are open neighborhoods covering `(a, b)`
  whose composable products lie in `O(U, mn)` (`mulTotalSet_basicOpen_subset`,
  `continuous_comp_partialActionCat`).
-/

@[expose] public section

namespace Papers.arxiv_2609_34813

open CategoryTheory Topology

universe u v w

/-! ### 1. Topological Strongly Partial Actions and Slice Preimages -/

namespace PartialOp

section TopologicalStronglyPartial

variable {X : Type v} {M : Type u} [Monoid M]

/-- A strongly partial action `P` on a topological space `X` is a *topological strongly partial
action* if every slice domain `dom(m)` and slice image `im(m)` is open in `X`, and every induced
map `f_m : dom(m) → im(m)` is a local homeomorphism. -/
class IsTopologicalStronglyPartialAction (P : PartialOp X M) [TopologicalSpace X] :
    Prop extends P.IsStronglyPartialAction where
  /-- Each slice domain `dom(m)` is an open subset of `X`. -/
  isOpen_domSet : ∀ m : M, IsOpen (P.domSet m)
  /-- Each slice image `im(m)` is an open subset of `X`. -/
  isOpen_imSet : ∀ m : M, IsOpen (P.imSet m)
  /-- Each induced map `f_m : dom(m) → im(m)` is a local homeomorphism. -/
  isLocalHomeomorph_inducedMap : ∀ m : M, IsLocalHomeomorph (P.inducedMap m)

/-- Characterization of `IsTopologicalStronglyPartialAction` in terms of its fields. -/
theorem isTopologicalStronglyPartialAction_iff (P : PartialOp X M) [TopologicalSpace X] :
    P.IsTopologicalStronglyPartialAction ↔
      P.IsStronglyPartialAction ∧
        (∀ m : M, IsOpen (P.domSet m)) ∧
        (∀ m : M, IsOpen (P.imSet m)) ∧
        (∀ m : M, IsLocalHomeomorph (P.inducedMap m)) :=
  ⟨fun h ↦ ⟨h.toIsStronglyPartialAction, h.isOpen_domSet, h.isOpen_imSet,
      h.isLocalHomeomorph_inducedMap⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦
      { toIsStronglyPartialAction := h1
        isOpen_domSet := h2
        isOpen_imSet := h3
        isLocalHomeomorph_inducedMap := h4 }⟩

/-- In a topological strongly partial action, every induced map `f_m : dom(m) → im(m)` is
continuous. -/
@[fun_prop]
theorem continuous_inducedMap (P : PartialOp X M) [TopologicalSpace X]
    [P.IsTopologicalStronglyPartialAction] (m : M) :
    Continuous (P.inducedMap m) :=
  (IsTopologicalStronglyPartialAction.isLocalHomeomorph_inducedMap (P := P) m).continuous

/-- In a topological strongly partial action, every induced map `f_m : dom(m) → im(m)` is an open
map. -/
theorem isOpenMap_inducedMap (P : PartialOp X M) [TopologicalSpace X]
    [P.IsTopologicalStronglyPartialAction] (m : M) :
    IsOpenMap (P.inducedMap m) :=
  (IsTopologicalStronglyPartialAction.isLocalHomeomorph_inducedMap (P := P) m).isOpenMap

end TopologicalStronglyPartial

section SlicePreimage

variable {X : Type v} {M : Type u} [Monoid M] (P : PartialOp X M)

/-- The slice preimage `(U)m⁻¹` of `U ⊆ X` under `m : M`, consisting of all `x ∈ dom(m)` such
that `x · m ∈ U`. -/
def slicePreimage (m : M) (U : Set X) : Set X :=
  {x : X | ∃ h : P.dom x m, P.act x m h ∈ U}

/-- Definitional unfolding of `PartialOp.slicePreimage`. -/
theorem slicePreimage_def (m : M) (U : Set X) :
    P.slicePreimage m U = {x : X | ∃ h : P.dom x m, P.act x m h ∈ U} :=
  rfl

@[simp, grind =]
theorem mem_slicePreimage {m : M} {U : Set X} {x : X} :
    x ∈ P.slicePreimage m U ↔ ∃ h : P.dom x m, P.act x m h ∈ U :=
  Iff.rfl

/-- Slice preimages agree with subtype preimages `(im(m) ∩ U)f_m⁻¹` lifted back into `X`. -/
theorem slicePreimage_eq_subtype_preimage (m : M) (U : Set X) :
    P.slicePreimage m U = Subtype.val '' (P.inducedMap m ⁻¹' (Subtype.val ⁻¹' U)) := by
  ext x
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩
  · rintro ⟨⟨x', hx'⟩, hxU, rfl⟩
    exact ⟨hx', hxU⟩

/-- Intersecting `U` with `im(m)` does not change `P.slicePreimage m U`. -/
@[simp]
theorem slicePreimage_inter_imSet (m : M) (U : Set X) :
    P.slicePreimage m (P.imSet m ∩ U) = P.slicePreimage m U := by
  ext x
  exact ⟨fun ⟨h, hx⟩ ↦ ⟨h, hx.2⟩, fun ⟨h, hx⟩ ↦ ⟨h, P.act_mem_imSet h, hx⟩⟩

@[simp]
theorem slicePreimage_one (U : Set X) : P.slicePreimage 1 U = U := by
  ext x
  exact ⟨fun ⟨h, hx⟩ ↦ by simpa using hx, fun hx ↦ ⟨P.dom_one x, by simpa using hx⟩⟩

@[simp]
theorem slicePreimage_univ (m : M) : P.slicePreimage m Set.univ = P.domSet m := by
  ext x
  simp

@[simp]
theorem slicePreimage_empty (m : M) : P.slicePreimage m ∅ = ∅ := by
  ext x
  simp

/-- In a topological strongly partial action, `(U)m⁻¹` is open in `X` whenever `U` is open. -/
theorem isOpen_slicePreimage [TopologicalSpace X] [P.IsTopologicalStronglyPartialAction]
    (m : M) {U : Set X} (hU : IsOpen U) : IsOpen (P.slicePreimage m U) := by
  rw [slicePreimage_eq_subtype_preimage]
  have hpre : IsOpen (P.inducedMap m ⁻¹' (Subtype.val ⁻¹' U)) :=
    (hU.preimage continuous_subtype_val).preimage (P.continuous_inducedMap m)
  exact (IsTopologicalStronglyPartialAction.isOpen_domSet (P := P) m).isOpenMap_subtype_val
    _ hpre

end SlicePreimage

end PartialOp

/-! ### 2. Basic Open Sets $O(U, m)$ and Topological Basis $\alpha$ -/

namespace PartialActionCat

variable {X : Type v} {M : Type u} [Monoid M]

/-- The basic subset `O(U, m) = {(x, m, x · m) ∈ C(X, M) | x ∈ U}` of total arrows of
`PartialActionCat P`. -/
def basicOpen (P : PartialOp X M) (U : Set X) (m : M) :
    Set (Quiver.Total (PartialActionCat P)) :=
  {a | a.left.toX ∈ U ∧ a.hom.m = m}

/-- Definitional unfolding of `PartialActionCat.basicOpen`. -/
theorem basicOpen_def (P : PartialOp X M) (U : Set X) (m : M) :
    basicOpen P U m = {a : Quiver.Total (PartialActionCat P) | a.left.toX ∈ U ∧ a.hom.m = m} :=
  rfl

@[simp, grind =]
theorem mem_basicOpen (P : PartialOp X M) (U : Set X) (m : M)
    (a : Quiver.Total (PartialActionCat P)) :
    a ∈ basicOpen P U m ↔ a.left.toX ∈ U ∧ a.hom.m = m :=
  Iff.rfl

/-- Since every arrow labelled by `m` has source in `dom(m)`, `O(U, m) = O(U ∩ dom(m), m)`. -/
theorem basicOpen_eq_basicOpen_inter_domSet (P : PartialOp X M) (U : Set X) (m : M) :
    basicOpen P U m = basicOpen P (U ∩ P.domSet m) m := by
  ext a
  refine ⟨fun ⟨haU, ham⟩ ↦ ⟨⟨haU, ?_⟩, ham⟩, fun ⟨⟨haU, _⟩, ham⟩ ↦ ⟨haU, ham⟩⟩
  obtain ⟨hdom, _⟩ := a.hom.act_eq
  rw [ham] at hdom
  exact hdom

/-- Intersecting two basic open sets with the same monoid label:
`O(U, m) ∩ O(V, m) = O(U ∩ V, m)`. -/
@[simp]
theorem basicOpen_inter_eq (P : PartialOp X M) (U V : Set X) (m : M) :
    basicOpen P U m ∩ basicOpen P V m = basicOpen P (U ∩ V) m := by
  ext a
  simp only [Set.mem_inter_iff, mem_basicOpen, Set.mem_inter_iff]
  tauto

/-- Basic open sets with distinct monoid labels are disjoint: `O(U, m) ∩ O(V, n) = ∅`. -/
theorem basicOpen_inter_ne (P : PartialOp X M) (U V : Set X) {m n : M} (hmn : m ≠ n) :
    basicOpen P U m ∩ basicOpen P V n = ∅ := by
  ext a
  simp only [Set.mem_inter_iff, mem_basicOpen, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, hm⟩, ⟨_, hn⟩⟩
  exact hmn (hm.symm.trans hn)

@[simp]
theorem basicOpen_empty (P : PartialOp X M) (m : M) : basicOpen P ∅ m = ∅ := by
  ext a
  simp

/-- `basicOpen P` is monotone in the spatial subset `U`. -/
theorem basicOpen_mono (P : PartialOp X M) {U V : Set X} (hUV : U ⊆ V) (m : M) :
    basicOpen P U m ⊆ basicOpen P V m :=
  fun _ ⟨haU, ham⟩ ↦ ⟨hUV haU, ham⟩

/-- Every `O(U, m)` is `d`-injective because `(x, m, x · m)` is uniquely determined by `x` and
`m`. -/
theorem isDomainInjective_basicOpen (P : PartialOp X M) (U : Set X) (m : M) :
    IsDomainInjective (basicOpen P U m) := by
  intro a ha b hb hleft
  exact total_ext_of_left_m hleft (ha.2.trans hb.2.symm)

/-- Pointwise multiplication of basic open sets: `O(U, m) O(V, n) ⊆ O(U, mn)`. -/
theorem mulTotalSet_basicOpen_subset (P : PartialOp X M) [P.IsPartialAction]
    (U V : Set X) (m n : M) :
    mulTotalSet (basicOpen P U m) (basicOpen P V n) ⊆ basicOpen P U (m * n) := by
  rintro _ ⟨a, ⟨haU, ham⟩, b, ⟨_, hbn⟩, hab, rfl⟩
  exact ⟨by rw [Quiver.Total.comp_left]; exact haU, by rw [total_comp_m, ham, hbn]⟩

/-- Specialization of `mulTotalSet_basicOpen_subset` to `V = (U)m⁻¹`:
`O(U, m) O((U)m⁻¹, n) ⊆ O(U, mn)`. -/
theorem mulTotalSet_basicOpen_slicePreimage_subset (P : PartialOp X M) [P.IsPartialAction]
    (U : Set X) (m n : M) :
    mulTotalSet (basicOpen P U m) (basicOpen P (P.slicePreimage m U) n) ⊆
      basicOpen P U (m * n) :=
  mulTotalSet_basicOpen_subset P U (P.slicePreimage m U) m n

end PartialActionCat

section ActionBasis

variable {X : Type v} {M : Type u} [Monoid M]

/-- The family `α = {O(U, m) | IsOpen U, m ∈ M}` of basic open sets on
`Quiver.Total (PartialActionCat P)`. -/
def actionTopologyBasis (P : PartialOp X M) [TopologicalSpace X] :
    Set (Set (Quiver.Total (PartialActionCat P))) :=
  {S | ∃ U : Set X, IsOpen U ∧ ∃ m : M, S = PartialActionCat.basicOpen P U m}

/-- Definitional unfolding of `actionTopologyBasis`. -/
theorem actionTopologyBasis_def (P : PartialOp X M) [TopologicalSpace X] :
    actionTopologyBasis P =
      {S | ∃ U : Set X, IsOpen U ∧ ∃ m : M, S = PartialActionCat.basicOpen P U m} :=
  rfl

@[simp, grind =]
theorem mem_actionTopologyBasis (P : PartialOp X M) [TopologicalSpace X]
    (S : Set (Quiver.Total (PartialActionCat P))) :
    S ∈ actionTopologyBasis P ↔
      ∃ U : Set X, IsOpen U ∧ ∃ m : M, S = PartialActionCat.basicOpen P U m :=
  Iff.rfl

/-- Every `PartialActionCat.basicOpen P U m` with `U` open belongs to `actionTopologyBasis P`. -/
theorem basicOpen_mem_actionTopologyBasis (P : PartialOp X M) [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) (m : M) :
    PartialActionCat.basicOpen P U m ∈ actionTopologyBasis P :=
  ⟨U, hU, m, rfl⟩

/-- `actionTopologyBasis P` is a topological basis for the topology it generates on
`Quiver.Total (PartialActionCat P)`. -/
theorem isTopologicalBasis_actionTopologyBasis_generateFrom (P : PartialOp X M)
    [TopologicalSpace X] :
    @TopologicalSpace.IsTopologicalBasis (Quiver.Total (PartialActionCat P))
      (TopologicalSpace.generateFrom (actionTopologyBasis P)) (actionTopologyBasis P) := by
  refine @TopologicalSpace.IsTopologicalBasis.mk (Quiver.Total (PartialActionCat P))
    (TopologicalSpace.generateFrom (actionTopologyBasis P)) (actionTopologyBasis P)
    ?_ ?_ rfl
  · rintro _ ⟨U, hU, m, rfl⟩ _ ⟨V, hV, n, rfl⟩ a ⟨haU, haV⟩
    obtain rfl : m = n := haU.2.symm.trans haV.2
    refine ⟨PartialActionCat.basicOpen P (U ∩ V) m,
      basicOpen_mem_actionTopologyBasis P (hU.inter hV) m, ?_, ?_⟩
    · rw [← PartialActionCat.basicOpen_inter_eq]
      exact ⟨haU, haV⟩
    · rw [PartialActionCat.basicOpen_inter_eq]
  · refine Set.sUnion_eq_univ_iff.mpr fun a ↦ ?_
    exact ⟨PartialActionCat.basicOpen P Set.univ a.hom.m,
      basicOpen_mem_actionTopologyBasis P isOpen_univ a.hom.m, trivial, rfl⟩

end ActionBasis

/-! ### 3. Scoped Topology on $C(X, M)$ and Étale Topological Category Structure -/

namespace PartialActionTopology

/-- Scoped object topology on `PartialActionCat P`, induced along `PartialActionCat.toX`. -/
scoped instance instTopologicalSpacePartialActionCat {X : Type v} {M : Type u} [Monoid M]
    (P : PartialOp X M) [TopologicalSpace X] : TopologicalSpace (PartialActionCat P) :=
  TopologicalSpace.induced PartialActionCat.toX inferInstance

/-- Scoped total-arrow topology on `Quiver.Total (PartialActionCat P)`, generated by
`actionTopologyBasis P`. -/
scoped instance instTopologicalSpaceTotalPartialActionCat {X : Type v} {M : Type u} [Monoid M]
    (P : PartialOp X M) [TopologicalSpace X] :
    TopologicalSpace (Quiver.Total (PartialActionCat P)) :=
  TopologicalSpace.generateFrom (actionTopologyBasis P)

end PartialActionTopology

section ScopedPartialActionCatTopology

open scoped PartialActionTopology

/-- Canonical homeomorphism between the object space of `PartialActionCat P` and `X`. -/
def PartialActionCat.objHomeomorph {X : Type v} {M : Type u} [Monoid M]
    (P : PartialOp X M) [TopologicalSpace X] : PartialActionCat P ≃ₜ X where
  toEquiv := PartialActionCat.equivX P
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Definitional unfolding of `PartialActionCat.objHomeomorph`. -/
theorem PartialActionCat.objHomeomorph_def {X : Type v} {M : Type u} [Monoid M]
    (P : PartialOp X M) [TopologicalSpace X] :
    PartialActionCat.objHomeomorph P =
      ⟨PartialActionCat.equivX P, continuous_induced_dom,
        continuous_induced_rng.mpr continuous_id⟩ :=
  rfl

@[simp, grind =]
theorem PartialActionCat.objHomeomorph_apply {X : Type v} {M : Type u} [Monoid M]
    (P : PartialOp X M) [TopologicalSpace X] (x : PartialActionCat P) :
    PartialActionCat.objHomeomorph P x = x.toX :=
  rfl

@[simp, grind =]
theorem PartialActionCat.objHomeomorph_symm_apply {X : Type v} {M : Type u} [Monoid M]
    (P : PartialOp X M) [TopologicalSpace X] (x : X) :
    (PartialActionCat.objHomeomorph P).symm x = PartialActionCat.ofX x :=
  rfl

section BasisAndPreimages

variable {X : Type v} {M : Type u} [Monoid M]

/-- `actionTopologyBasis P` is a topological basis for the scoped arrow topology on
`Quiver.Total (PartialActionCat P)`. -/
theorem isTopologicalBasis_actionTopologyBasis (P : PartialOp X M) [TopologicalSpace X] :
    TopologicalSpace.IsTopologicalBasis (actionTopologyBasis P) :=
  isTopologicalBasis_actionTopologyBasis_generateFrom P

/-- Every `PartialActionCat.basicOpen P U m` with `U` open is open in
`Quiver.Total (PartialActionCat P)`. -/
theorem isOpen_basicOpen (P : PartialOp X M) [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    (m : M) : IsOpen (PartialActionCat.basicOpen P U m) :=
  (isTopologicalBasis_actionTopologyBasis P).isOpen
    (basicOpen_mem_actionTopologyBasis P hU m)

/-- Preimage of an object subset `toX ⁻¹' U` under the source map `Quiver.Total.left`:
`d⁻¹(U) = ⋃ m, O(U, m)`. -/
theorem preimage_left_preimage_toX (P : PartialOp X M) (U : Set X) :
    (Quiver.Total.left : Quiver.Total (PartialActionCat P) → PartialActionCat P) ⁻¹'
        (PartialActionCat.toX ⁻¹' U) =
      ⋃ m : M, PartialActionCat.basicOpen P U m := by
  ext a
  simp only [Set.mem_preimage, Set.mem_iUnion, PartialActionCat.mem_basicOpen]
  exact ⟨fun ha ↦ ⟨a.hom.m, ha, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha⟩

/-- Preimage of an object subset `toX ⁻¹' U` under the target map `Quiver.Total.right`:
`r⁻¹(U) = ⋃ m, O((U)m⁻¹, m)`. -/
theorem preimage_right_preimage_toX (P : PartialOp X M) (U : Set X) :
    (Quiver.Total.right : Quiver.Total (PartialActionCat P) → PartialActionCat P) ⁻¹'
        (PartialActionCat.toX ⁻¹' U) =
      ⋃ m : M, PartialActionCat.basicOpen P (P.slicePreimage m U) m := by
  ext a
  simp only [Set.mem_preimage, Set.mem_iUnion, PartialActionCat.mem_basicOpen,
    PartialOp.mem_slicePreimage]
  constructor
  · intro ha
    obtain ⟨hdom, hact⟩ := a.hom.act_eq
    exact ⟨a.hom.m, ⟨hdom, hact.symm ▸ ha⟩, rfl⟩
  · rintro ⟨m, ⟨hdom, hactU⟩, hm⟩
    obtain ⟨hdom', hact'⟩ := a.hom.act_eq
    have hdom'' : P.dom a.left.toX m := hm ▸ hdom'
    have hact'' : P.act a.left.toX m hdom'' = a.right.toX :=
      (PartialOp.act_congr rfl hm.symm hdom'' hdom').trans hact'
    rw [← hact'', PartialOp.act_congr_proof P hdom'' hdom]
    exact hactU

/-- Preimage of `O(U, m)` under the unit section `x ↦ ⟨x, x, 𝟙 x⟩`. -/
theorem preimage_unit_basicOpen (P : PartialOp X M) [P.IsPartialAction] (U : Set X) (m : M) :
    (fun x : PartialActionCat P ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (PartialActionCat P))) ⁻¹'
        PartialActionCat.basicOpen P U m =
      {x : PartialActionCat P | x.toX ∈ U ∧ m = 1} := by
  ext x
  simp [eq_comm]

/-- When `m = 1`, the unit-section preimage of `O(U, 1)` is `toX ⁻¹' U`. -/
@[simp]
theorem preimage_unit_basicOpen_one (P : PartialOp X M) [P.IsPartialAction] (U : Set X) :
    (fun x : PartialActionCat P ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (PartialActionCat P))) ⁻¹'
        PartialActionCat.basicOpen P U 1 =
      PartialActionCat.toX ⁻¹' U := by
  ext x
  simp

/-- When `m ≠ 1`, the unit-section preimage of `O(U, m)` is empty. -/
theorem preimage_unit_basicOpen_ne_one (P : PartialOp X M) [P.IsPartialAction] (U : Set X)
    {m : M} (hm : m ≠ 1) :
    (fun x : PartialActionCat P ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (PartialActionCat P))) ⁻¹'
        PartialActionCat.basicOpen P U m =
      ∅ := by
  ext x
  simp [Ne.symm hm]

/-- Piecewise form of `preimage_unit_basicOpen` when `[Decidable (m = 1)]` is available. -/
theorem preimage_unit_basicOpen_ite (P : PartialOp X M) [P.IsPartialAction] (U : Set X) (m : M)
    [Decidable (m = 1)] :
    (fun x : PartialActionCat P ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (PartialActionCat P))) ⁻¹'
        PartialActionCat.basicOpen P U m =
      if m = 1 then PartialActionCat.toX ⁻¹' U else ∅ := by
  split_ifs with hm
  · subst hm
    exact preimage_unit_basicOpen_one P U
  · exact preimage_unit_basicOpen_ne_one P U hm

end BasisAndPreimages

section TopologicalAndEtale

variable {X : Type v} {M : Type u} [Monoid M] [TopologicalSpace X]

/-- Continuity of the source map `Quiver.Total.left` on `PartialActionCat P`. -/
theorem continuous_source_partialActionCat (P : PartialOp X M) :
    Continuous (Quiver.Total.left : Quiver.Total (PartialActionCat P) → PartialActionCat P) := by
  refine continuous_induced_rng.mpr (continuous_def.mpr fun U hU ↦ ?_)
  change IsOpen ((Quiver.Total.left : Quiver.Total (PartialActionCat P) → PartialActionCat P) ⁻¹'
    (PartialActionCat.toX ⁻¹' U))
  rw [preimage_left_preimage_toX]
  exact isOpen_iUnion fun m ↦ isOpen_basicOpen P hU m

/-- Continuity of the target map `Quiver.Total.right` on `PartialActionCat P` for a topological
strongly partial action. -/
theorem continuous_target_partialActionCat (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] :
    Continuous (Quiver.Total.right : Quiver.Total (PartialActionCat P) → PartialActionCat P) := by
  refine continuous_induced_rng.mpr (continuous_def.mpr fun U hU ↦ ?_)
  change IsOpen ((Quiver.Total.right : Quiver.Total (PartialActionCat P) → PartialActionCat P) ⁻¹'
    (PartialActionCat.toX ⁻¹' U))
  rw [preimage_right_preimage_toX]
  exact isOpen_iUnion fun m ↦ isOpen_basicOpen P (P.isOpen_slicePreimage m hU) m

/-- Continuity of the unit section `x ↦ ⟨x, x, 𝟙 x⟩` on `PartialActionCat P`. -/
theorem continuous_unit_partialActionCat (P : PartialOp X M) [P.IsPartialAction] :
    Continuous (fun x : PartialActionCat P ↦
      (⟨x, x, 𝟙 x⟩ : Quiver.Total (PartialActionCat P))) := by
  classical
  rw [(isTopologicalBasis_actionTopologyBasis P).continuous_iff]
  rintro S ⟨U, hU, m, rfl⟩
  rw [preimage_unit_basicOpen_ite]
  split_ifs
  · exact isOpen_induced hU
  · exact isOpen_empty

/-- Continuity of composition on composable total arrows of `PartialActionCat P`. -/
theorem continuous_comp_partialActionCat (P : PartialOp X M) [P.IsPartialAction] :
    Continuous fun p :
        {p : Quiver.Total (PartialActionCat P) × Quiver.Total (PartialActionCat P) //
          p.1.right = p.2.left} ↦
      p.1.1.comp p.1.2 p.2 := by
  rw [(isTopologicalBasis_actionTopologyBasis P).continuous_iff]
  rintro S ⟨U, hU, k, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨⟨a₀, b₀⟩, hab₀⟩ hcomp₀
  obtain ⟨ha₀U, hmk⟩ := (PartialActionCat.mem_basicOpen P U k _).mp hcomp₀
  rw [Quiver.Total.comp_left] at ha₀U
  rw [PartialActionCat.total_comp_m] at hmk
  refine ⟨{p : {p : Quiver.Total (PartialActionCat P) × Quiver.Total (PartialActionCat P) //
      p.1.right = p.2.left} |
      p.1.1 ∈ PartialActionCat.basicOpen P U a₀.hom.m ∧
      p.1.2 ∈ PartialActionCat.basicOpen P Set.univ b₀.hom.m}, ?_, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, hab⟩ ⟨ha, hb⟩
    have hmul : mulTotalSet (PartialActionCat.basicOpen P U a₀.hom.m)
        (PartialActionCat.basicOpen P Set.univ b₀.hom.m) ⊆
        PartialActionCat.basicOpen P U (a₀.hom.m * b₀.hom.m) :=
      PartialActionCat.mulTotalSet_basicOpen_subset P U Set.univ a₀.hom.m b₀.hom.m
    rw [hmk] at hmul
    exact hmul (comp_mem_mulTotalSet ha hb hab)
  · exact ((isOpen_basicOpen P hU a₀.hom.m).preimage
        (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_basicOpen P isOpen_univ b₀.hom.m).preimage
        (continuous_snd.comp continuous_subtype_val))
  · exact ⟨⟨ha₀U, rfl⟩, ⟨trivial, rfl⟩⟩

/-- Every topological strongly partial action makes `PartialActionCat P` a topological
category. -/
theorem isTopologicalCategory_partialActionCat (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] :
    IsTopologicalCategory (PartialActionCat P) where
  continuous_source := continuous_source_partialActionCat P
  continuous_target := continuous_target_partialActionCat P
  continuous_unit := continuous_unit_partialActionCat P
  continuous_comp := continuous_comp_partialActionCat P

omit [TopologicalSpace X] in
/-- The source image of a basic open set `O(U, m)` in `PartialActionCat P` is
`toX ⁻¹' (U ∩ dom(m))`. -/
theorem image_left_basicOpen (P : PartialOp X M) (U : Set X) (m : M) :
    (Quiver.Total.left : Quiver.Total (PartialActionCat P) → PartialActionCat P) ''
        PartialActionCat.basicOpen P U m =
      PartialActionCat.toX ⁻¹' (U ∩ P.domSet m) := by
  ext x
  simp only [Set.mem_image, PartialActionCat.mem_basicOpen, Set.mem_preimage, Set.mem_inter_iff,
    PartialOp.mem_domSet]
  constructor
  · rintro ⟨a, ⟨haU, ham⟩, rfl⟩
    obtain ⟨hdom, _⟩ := a.hom.act_eq
    exact ⟨haU, ham ▸ hdom⟩
  · rintro ⟨hxU, hxdom⟩
    exact ⟨PartialActionCat.totalMk P x.toX m hxdom, ⟨hxU, rfl⟩, rfl⟩

/-- The source map `Quiver.Total.left` on `PartialActionCat P` is an open map when `dom(m)` is
open for every `m : M`. -/
theorem isOpenMap_left_partialActionCat (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] :
    IsOpenMap (Quiver.Total.left : Quiver.Total (PartialActionCat P) → PartialActionCat P) := by
  rw [(isTopologicalBasis_actionTopologyBasis P).isOpenMap_iff]
  rintro S ⟨U, hU, m, rfl⟩
  rw [image_left_basicOpen]
  exact isOpen_induced (hU.inter (PartialOp.IsTopologicalStronglyPartialAction.isOpen_domSet m))

/-- The source map `Quiver.Total.left` on `PartialActionCat P` is a local homeomorphism. -/
theorem isLocalHomeomorph_source_partialActionCat (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] :
    IsLocalHomeomorph
      (Quiver.Total.left : Quiver.Total (PartialActionCat P) → PartialActionCat P) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro a
  let U : Set (Quiver.Total (PartialActionCat P)) := PartialActionCat.basicOpen P Set.univ a.hom.m
  have hU : IsOpen U := isOpen_basicOpen P isOpen_univ a.hom.m
  refine ⟨U, hU.mem_nhds ⟨trivial, rfl⟩, ?_⟩
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  exact ⟨(continuous_source_partialActionCat P).comp continuous_subtype_val,
    Set.injOn_iff_injective.mp (PartialActionCat.isDomainInjective_basicOpen P Set.univ a.hom.m),
    (isOpenMap_left_partialActionCat P).comp hU.isOpenMap_subtype_val⟩

omit [TopologicalSpace X] in
/-- The target image of `O(U, m)` in `PartialActionCat P` corresponds to `f_m(U ∩ dom(m))`. -/
theorem image_right_basicOpen (P : PartialOp X M) (U : Set X) (m : M) :
    (Quiver.Total.right : Quiver.Total (PartialActionCat P) → PartialActionCat P) ''
        PartialActionCat.basicOpen P U m =
      PartialActionCat.toX ⁻¹' (Subtype.val '' (P.inducedMap m '' (Subtype.val ⁻¹' U))) := by
  ext y
  simp only [Set.mem_image, PartialActionCat.mem_basicOpen, Set.mem_preimage, Subtype.exists]
  constructor
  · rintro ⟨a, ⟨haU, ham⟩, rfl⟩
    obtain ⟨hdom, hact⟩ := a.hom.act_eq
    have hdom' : P.dom a.left.toX m := ham ▸ hdom
    have hact' : P.act a.left.toX m hdom' = a.right.toX :=
      (PartialOp.act_congr rfl ham.symm hdom' hdom).trans hact
    refine ⟨P.act a.left.toX m hdom', P.act_mem_imSet hdom', ⟨⟨a.left.toX, hdom', haU, rfl⟩, ?_⟩⟩
    exact hact'
  · rintro ⟨z, hz, ⟨x, hdom, hxU, hfx⟩, hy⟩
    have hz_eq : P.act x m hdom = z := by simpa using congrArg Subtype.val hfx
    refine ⟨PartialActionCat.totalMk P x m hdom, ⟨hxU, rfl⟩, PartialActionCat.ext ?_⟩
    exact hz_eq.trans hy

/-- The target map `Quiver.Total.right` on `PartialActionCat P` is an open map for a topological
strongly partial action. -/
theorem isOpenMap_right_partialActionCat (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] :
    IsOpenMap (Quiver.Total.right : Quiver.Total (PartialActionCat P) → PartialActionCat P) := by
  rw [(isTopologicalBasis_actionTopologyBasis P).isOpenMap_iff]
  rintro S ⟨U, hU, m, rfl⟩
  rw [image_right_basicOpen]
  have him : IsOpen (P.inducedMap m '' (Subtype.val ⁻¹' U)) :=
    P.isOpenMap_inducedMap m _ (hU.preimage continuous_subtype_val)
  exact isOpen_induced
    ((PartialOp.IsTopologicalStronglyPartialAction.isOpen_imSet (P := P) m).isOpenMap_subtype_val
      _ him)

/-- The target map `Quiver.Total.right` on `PartialActionCat P` is a local homeomorphism. -/
theorem isLocalHomeomorph_target_partialActionCat (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] :
    IsLocalHomeomorph
      (Quiver.Total.right : Quiver.Total (PartialActionCat P) → PartialActionCat P) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro a
  let m : M := a.hom.m
  obtain ⟨hx₀_dom, _⟩ := a.hom.act_eq
  let x₀ : P.domSet m := ⟨a.left.toX, hx₀_dom⟩
  obtain ⟨e, hx₀e, he⟩ :=
    PartialOp.IsTopologicalStronglyPartialAction.isLocalHomeomorph_inducedMap (P := P) m x₀
  let W : Set X := Subtype.val '' e.source
  have hW : IsOpen W :=
    (PartialOp.IsTopologicalStronglyPartialAction.isOpen_domSet (P := P) m).isOpenMap_subtype_val
      _ e.open_source
  let U : Set (Quiver.Total (PartialActionCat P)) := PartialActionCat.basicOpen P W m
  have hU : IsOpen U := isOpen_basicOpen P hW m
  have haU : a ∈ U := ⟨⟨x₀, hx₀e, rfl⟩, rfl⟩
  refine ⟨U, hU.mem_nhds haU, ?_⟩
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨(continuous_target_partialActionCat P).comp continuous_subtype_val, ?_,
    (isOpenMap_right_partialActionCat P).comp hU.isOpenMap_subtype_val⟩
  rintro ⟨b₁, hb₁W, hb₁m⟩ ⟨b₂, hb₂W, hb₂m⟩ hright
  obtain ⟨⟨x₁, hx₁dom⟩, hx₁e, hx₁eq⟩ := hb₁W
  obtain ⟨⟨x₂, hx₂dom⟩, hx₂e, hx₂eq⟩ := hb₂W
  dsimp only at hx₁eq hx₂eq
  obtain ⟨hdom₁, hact₁⟩ := b₁.hom.act_eq
  obtain ⟨hdom₂, hact₂⟩ := b₂.hom.act_eq
  have hdom₁' : P.dom x₁ m := hx₁eq ▸ hb₁m ▸ hdom₁
  have hdom₂' : P.dom x₂ m := hx₂eq ▸ hb₂m ▸ hdom₂
  have hrightX : b₁.right.toX = b₂.right.toX :=
    congrArg PartialActionCat.toX hright
  have him_eq : P.inducedMap m ⟨x₁, hx₁dom⟩ = P.inducedMap m ⟨x₂, hx₂dom⟩ := by
    apply Subtype.ext
    calc P.act x₁ m hx₁dom
        = b₁.right.toX :=
            (PartialOp.act_congr hx₁eq hb₁m.symm hx₁dom hdom₁).trans hact₁
      _ = b₂.right.toX := hrightX
      _ = P.act x₂ m hx₂dom :=
            ((PartialOp.act_congr hx₂eq hb₂m.symm hx₂dom hdom₂).trans hact₂).symm
  have he_eq : e ⟨x₁, hx₁dom⟩ = e ⟨x₂, hx₂dom⟩ := by
    rw [← congrFun he ⟨x₁, hx₁dom⟩, ← congrFun he ⟨x₂, hx₂dom⟩]
    exact him_eq
  have hx_sub : (⟨x₁, hx₁dom⟩ : P.domSet m) = ⟨x₂, hx₂dom⟩ := e.injOn hx₁e hx₂e he_eq
  have hleft : b₁.left = b₂.left :=
    PartialActionCat.ext (hx₁eq.symm.trans ((congrArg Subtype.val hx_sub).trans hx₂eq))
  exact Subtype.ext (PartialActionCat.total_ext_of_left_m hleft (hb₁m.trans hb₂m.symm))

/-- Every topological strongly partial action makes `PartialActionCat P` an étale category. -/
theorem isEtaleCategory_partialActionCat (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] :
    IsEtaleCategory (PartialActionCat P) where
  isLocalHomeomorph_source := isLocalHomeomorph_source_partialActionCat P
  isLocalHomeomorph_target := isLocalHomeomorph_target_partialActionCat P

end TopologicalAndEtale

end ScopedPartialActionCatTopology

namespace PartialActionTopology

/-- Scoped `IsTopologicalCategory` instance for `PartialActionCat P`. -/
scoped instance instIsTopologicalCategoryPartialActionCat {X : Type v} {M : Type u} [Monoid M]
    [TopologicalSpace X] (P : PartialOp X M) [P.IsTopologicalStronglyPartialAction] :
    IsTopologicalCategory (PartialActionCat P) :=
  isTopologicalCategory_partialActionCat P

/-- Scoped `IsEtaleCategory` instance for `PartialActionCat P`. -/
scoped instance instIsEtaleCategoryPartialActionCat {X : Type v} {M : Type u} [Monoid M]
    [TopologicalSpace X] (P : PartialOp X M) [P.IsTopologicalStronglyPartialAction] :
    IsEtaleCategory (PartialActionCat P) :=
  isEtaleCategory_partialActionCat P

end PartialActionTopology

section PropositionEleven

open scoped PartialActionTopology

/-- For any topological directed strongly partial action of a cancellative monoid `M` on `X`,
`C(X, M)` (with the topology generated by `actionTopologyBasis P`) is an étale cancellative left
reversible topological category. -/
theorem partialActionCat_etale_cancellative_leftReversible {X : Type v} {M : Type u} [Monoid M]
    [IsCancelMul M] [TopologicalSpace X] (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] [P.IsDirectedPartialAction] :
    IsTopologicalCategory (PartialActionCat P) ∧
      IsEtaleCategory (PartialActionCat P) ∧
      IsCancellativeCategory (PartialActionCat P) ∧
      IsLeftReversibleCategory (PartialActionCat P) ∧
      TopologicalSpace.IsTopologicalBasis (actionTopologyBasis P) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    isTopologicalBasis_actionTopologyBasis P⟩

end PropositionEleven

/-! ### 4. Combination with Groupoids of Fractions and Renault–Williams Basic Sets -/

section FractionGroupoidCombination

open scoped PartialActionTopology

/-- Combining the étale topological structure on `C(X, M)` with the fraction-groupoid topology
yields an étale topological groupoid `LeftFracGroupoid (PartialActionCat P)` with basis
`betaBetaInv (PartialActionCat P)`. -/
theorem leftFracGroupoid_partialActionCat_etale_groupoid {X : Type v} {M : Type u} [Monoid M]
    [IsCancelMul M] [TopologicalSpace X] (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] [P.IsDirectedPartialAction] :
    TauCeti.IsTopologicalGroupoid (LeftFracGroupoid (PartialActionCat P)) ∧
      IsEtaleCategory (LeftFracGroupoid (PartialActionCat P)) ∧
      TopologicalSpace.IsTopologicalBasis (betaBetaInv (PartialActionCat P)) :=
  ⟨inferInstance, inferInstance, isTopologicalBasis_betaBetaInv (PartialActionCat P)⟩

section RWBasicSets

variable {X : Type v} {M : Type u} [Monoid M] [IsCancelMul M]

/-- Renault–Williams basic subset `O(U, m) O(V, n)⁻¹` inside `Quiver.Total (LeftFracGroupoid
(PartialActionCat P))`. -/
noncomputable def rwBasicOpen (P : PartialOp X M) [P.IsPartialAction]
    [IsLeftReversibleCategory (PartialActionCat P)] (U V : Set X) (m n : M) :
    Set (Quiver.Total (LeftFracGroupoid (PartialActionCat P))) :=
  fracBisectionSet (PartialActionCat.basicOpen P U m) (PartialActionCat.basicOpen P V n)

/-- Definitional unfolding of `rwBasicOpen`. -/
theorem rwBasicOpen_def (P : PartialOp X M) [P.IsPartialAction]
    [IsLeftReversibleCategory (PartialActionCat P)] (U V : Set X) (m n : M) :
    rwBasicOpen P U V m n =
      fracBisectionSet (PartialActionCat.basicOpen P U m) (PartialActionCat.basicOpen P V n) :=
  rfl

@[simp, grind =]
theorem mem_rwBasicOpen (P : PartialOp X M) [P.IsPartialAction]
    [IsLeftReversibleCategory (PartialActionCat P)] (U V : Set X) (m n : M)
    (g : Quiver.Total (LeftFracGroupoid (PartialActionCat P))) :
    g ∈ rwBasicOpen P U V m n ↔
      ∃ a ∈ PartialActionCat.basicOpen P U m,
      ∃ b ∈ PartialActionCat.basicOpen P V n,
      ∃ h : a.right = b.right, g = LeftFracGroupoid.fracTotal a b h :=
  mem_fracBisectionSet _ _ g

/-- The Renault–Williams basis family `{O(U, m) O(V, n)⁻¹ | IsOpen U, IsOpen V, m, n ∈ M}` on
`Quiver.Total (LeftFracGroupoid (PartialActionCat P))`. -/
noncomputable def rwTopologyBasis (P : PartialOp X M) [P.IsPartialAction]
    [IsLeftReversibleCategory (PartialActionCat P)] [TopologicalSpace X] :
    Set (Set (Quiver.Total (LeftFracGroupoid (PartialActionCat P)))) :=
  {S | ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ ∃ m n : M, S = rwBasicOpen P U V m n}

/-- Definitional unfolding of `rwTopologyBasis`. -/
theorem rwTopologyBasis_def (P : PartialOp X M) [P.IsPartialAction]
    [IsLeftReversibleCategory (PartialActionCat P)] [TopologicalSpace X] :
    rwTopologyBasis P =
      {S | ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ ∃ m n : M, S = rwBasicOpen P U V m n} :=
  rfl

@[simp, grind =]
theorem mem_rwTopologyBasis (P : PartialOp X M) [P.IsPartialAction]
    [IsLeftReversibleCategory (PartialActionCat P)] [TopologicalSpace X]
    (S : Set (Quiver.Total (LeftFracGroupoid (PartialActionCat P)))) :
    S ∈ rwTopologyBasis P ↔
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ ∃ m n : M, S = rwBasicOpen P U V m n :=
  Iff.rfl

/-- `rwBasicOpen P U V m n` belongs to `rwTopologyBasis P` whenever `U` and `V` are open. -/
theorem rwBasicOpen_mem_rwTopologyBasis (P : PartialOp X M) [P.IsPartialAction]
    [IsLeftReversibleCategory (PartialActionCat P)] [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (m n : M) :
    rwBasicOpen P U V m n ∈ rwTopologyBasis P :=
  ⟨U, V, hU, hV, m, n, rfl⟩

/-- Every `rwBasicOpen P U V m n` with `U` and `V` open in `X` is open in
`Quiver.Total (LeftFracGroupoid (PartialActionCat P))`. -/
theorem isOpen_rwBasicOpen [TopologicalSpace X] (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] [P.IsDirectedPartialAction]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (m n : M) :
    IsOpen (rwBasicOpen P U V m n) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := (mem_rwBasicOpen P U V m n g).mp hg
  have hB := isTopologicalBasis_openLocalBisections (PartialActionCat P)
  obtain ⟨U', hU', haU', hU'sub⟩ :=
    hB.exists_subset_of_mem_open ha (isOpen_basicOpen P hU m)
  obtain ⟨V', hV', hbV', hV'sub⟩ :=
    hB.exists_subset_of_mem_open hb (isOpen_basicOpen P hV n)
  exact Filter.mem_of_superset
    ((isOpen_fracBisectionSet hU' hV').mem_nhds (fracTotal_mem_fracBisectionSet haU' hbV' hab))
    (fracBisectionSet_mono hU'sub hV'sub)

/-- The Renault–Williams sets `rwTopologyBasis P` form a topological basis for
`Quiver.Total (LeftFracGroupoid (PartialActionCat P))`. -/
theorem isTopologicalBasis_rwTopologyBasis [TopologicalSpace X] (P : PartialOp X M)
    [P.IsTopologicalStronglyPartialAction] [P.IsDirectedPartialAction] :
    TopologicalSpace.IsTopologicalBasis (rwTopologyBasis P) := by
  refine (isTopologicalBasis_betaBetaInv (PartialActionCat P)).isTopologicalBasis_of_exists_subset
    ?_ ?_
  · rintro S ⟨U, V, hU, hV, m, n, rfl⟩
    exact isOpen_rwBasicOpen P hU hV m n
  · rintro _ ⟨A, hA, B, hB, rfl⟩ g hg
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := (mem_fracBisectionSet A B g).mp hg
    have hα := isTopologicalBasis_actionTopologyBasis P
    obtain ⟨_, ⟨U, hU, m, rfl⟩, haU, hUA⟩ := hα.exists_subset_of_mem_open ha hA.isOpen
    obtain ⟨_, ⟨V, hV, n, rfl⟩, hbV, hVB⟩ := hα.exists_subset_of_mem_open hb hB.isOpen
    exact ⟨rwBasicOpen P U V m n, rwBasicOpen_mem_rwTopologyBasis P hU hV m n,
      fracTotal_mem_fracBisectionSet haU hbV hab, fracBisectionSet_mono hUA hVB⟩

/-- The topology on `Quiver.Total (LeftFracGroupoid (PartialActionCat P))` generated by
`betaBetaInv (PartialActionCat P)` equals the topology generated by `rwTopologyBasis P`. -/
theorem instTopologicalSpaceTotalLeftFracGroupoid_eq_generateFrom_rwTopologyBasis
    [TopologicalSpace X] (P : PartialOp X M) [P.IsTopologicalStronglyPartialAction]
    [P.IsDirectedPartialAction] :
    (instTopologicalSpaceTotalLeftFracGroupoid (PartialActionCat P)) =
      TopologicalSpace.generateFrom (rwTopologyBasis P) :=
  (isTopologicalBasis_rwTopologyBasis P).eq_generateFrom

end RWBasicSets

section RWGroupoidImage

variable {X : Type v} {M : Type u} [Monoid M] [IsCancelMul M]
  (P : PartialOp X M) [P.IsStronglyPartialAction] [P.IsDirectedPartialAction]
  {N : Type w} [Group N] (φ : M →* N)

omit [IsCancelMul M] in
/-- Image of `PartialActionCat.basicOpen P U m` under `partialActionToRWGroupoid P φ`. -/
theorem image_partialActionToRWGroupoid_basicOpen (U : Set X) (m : M) :
    (partialActionToRWGroupoid P φ).toPrefunctor.mapTotal '' PartialActionCat.basicOpen P U m =
      {g : Quiver.Total (RWGroupoid P φ) | g.left.toX ∈ U ∧ g.hom.1 = φ m ∧
        ∃ h : P.dom g.left.toX m, P.act g.left.toX m h = g.right.toX} := by
  ext g
  simp only [Set.mem_image, PartialActionCat.mem_basicOpen, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨haU, ham⟩, rfl⟩
    obtain ⟨hdom, hact⟩ := a.hom.act_eq
    have hdom' : P.dom a.left.toX m := ham ▸ hdom
    have hact' : P.act a.left.toX m hdom' = a.right.toX :=
      (PartialOp.act_congr rfl ham.symm hdom' hdom).trans hact
    refine ⟨haU, ?_, hdom', hact'⟩
    change φ a.hom.m = φ m
    rw [ham]
  · rintro ⟨hgU, hgm, hdom, hact⟩
    refine ⟨PartialActionCat.totalMk P g.left.toX m hdom, ⟨hgU, rfl⟩, ?_⟩
    rcases g with ⟨⟨x⟩, ⟨y⟩, ⟨q, hq⟩⟩
    dsimp only at hgU hgm hdom hact
    subst hact
    refine Quiver.Total.ext rfl rfl (heq_of_eq ?_)
    exact RWGroupoid.hom_ext hgm.symm

omit [IsCancelMul M] in
private theorem rwGroupoid_eqToHom_val {x y : RWGroupoid P φ} (h : x = y) :
    (eqToHom h).1 = 1 := by
  subst h
  rfl

omit [IsCancelMul M] in
private theorem rwGroupoidIsoCat_mapTotal_fracTotal (hφ : Function.Injective φ)
    (a b : Quiver.Total (PartialActionCat P)) (hab : a.right = b.right) :
    (rwGroupoidIsoCat P φ hφ).functor.toPrefunctor.mapTotal (LeftFracGroupoid.fracTotal a b hab) =
      ((partialActionToRWGroupoid P φ).toPrefunctor.mapTotal a).comp
        (⟨((partialActionToRWGroupoid P φ).toPrefunctor.mapTotal b).right,
          ((partialActionToRWGroupoid P φ).toPrefunctor.mapTotal b).left,
          inv ((partialActionToRWGroupoid P φ).toPrefunctor.mapTotal b).hom⟩ :
          Quiver.Total (RWGroupoid P φ))
        (congrArg (fun t : PartialActionCat P ↦ RWGroupoid.ofX t.toX) hab) := by
  refine .trans ?_ (Quiver.Total.comp_def _ _ _).symm
  rcases a with ⟨x, mid, fa⟩
  rcases b with ⟨y, mid', fb⟩
  dsimp only at hab
  subst hab
  refine Quiver.Total.ext rfl rfl (heq_of_eq (RWGroupoid.hom_ext ?_))
  let _ : IsCancellativeCategory (PartialActionCat P) :=
    isCancellativeCategory_of_injective_monoidHom P φ hφ
  let _ : (partialActionToRWGroupoid P φ).Faithful :=
    partialActionToRWGroupoid_faithful P φ hφ
  simp only [LeftFracGroupoid.fracTotal_hom, eqToHom_refl, Category.comp_id,
    Prefunctor.mapTotal_hom]
  change ((isoCatOfGroupoidOfFractions (partialActionToRWGroupoid P φ)
      (partialActionToRWGroupoid_obj_bijective P φ)
      (exists_partialActionToRWGroupoid_comp_inv P φ)).functor.map
        (LeftFracGroupoid.frac fa fb)).1 =
    ((partialActionToRWGroupoid P φ).map fa ≫
      eqToHom (rfl : (partialActionToRWGroupoid P φ).obj mid = _) ≫
      inv ((partialActionToRWGroupoid P φ).map fb)).1
  rw [isoCatOfGroupoidOfFractions_functor, fracFunctor_map_frac]
  simp only [eqToHom_refl, Category.id_comp, RWGroupoid.comp_val, RWGroupoid.inv_val]

/-- Under `rwGroupoidIsoCat P φ hφ`, the image of `rwBasicOpen P U V m n` equals the product
`θ(O(U, m)) θ(O(V, n))⁻¹` along `θ = partialActionToRWGroupoid P φ`. -/
theorem image_rwBasicOpen_eq_mulInv_partialActionToRWGroupoid (hφ : Function.Injective φ)
    (U V : Set X) (m n : M) :
    (rwGroupoidIsoCat P φ hφ).functor.toPrefunctor.mapTotal '' rwBasicOpen P U V m n =
      mulInvTotalSet
        ((partialActionToRWGroupoid P φ).toPrefunctor.mapTotal '' PartialActionCat.basicOpen P U m)
        ((partialActionToRWGroupoid P φ).toPrefunctor.mapTotal ''
          PartialActionCat.basicOpen P V n) := by
  ext g
  simp only [Set.mem_image, mem_rwBasicOpen, mem_mulInvTotalSet]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    refine ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩,
      congrArg (fun t : PartialActionCat P ↦ RWGroupoid.ofX t.toX) hab, ?_⟩
    exact (rwGroupoidIsoCat_mapTotal_fracTotal P φ hφ a b hab).symm
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    have hab' : a.right = b.right :=
      PartialActionCat.ext (congrArg RWGroupoid.toX hab)
    refine ⟨LeftFracGroupoid.fracTotal a b hab', ⟨a, ha, b, hb, hab', rfl⟩, ?_⟩
    exact rwGroupoidIsoCat_mapTotal_fracTotal P φ hφ a b hab'

/-- Under `rwGroupoidIsoCat P φ hφ`, `rwBasicOpen P U V m n` maps onto the Renault–Williams basic
open set `Z(U, m, n, V)` inside `Quiver.Total (RWGroupoid P φ)`. -/
theorem image_rwBasicOpen_rwGroupoid (hφ : Function.Injective φ) (U V : Set X) (m n : M) :
    (rwGroupoidIsoCat P φ hφ).functor.toPrefunctor.mapTotal '' rwBasicOpen P U V m n =
      {g : Quiver.Total (RWGroupoid P φ) |
        g.left.toX ∈ U ∧ g.right.toX ∈ V ∧ g.hom.1 = φ m * (φ n)⁻¹ ∧
        ∃ hm : P.dom g.left.toX m, ∃ hn : P.dom g.right.toX n,
          P.act g.left.toX m hm = P.act g.right.toX n hn} := by
  rw [image_rwBasicOpen_eq_mulInv_partialActionToRWGroupoid]
  ext g
  simp only [mem_mulInvTotalSet, image_partialActionToRWGroupoid_basicOpen, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨haU, haφ, hm, hma⟩, b, ⟨hbV, hbφ, hn, hnb⟩, hab, rfl⟩
    have habX : a.right.toX = b.right.toX := congrArg RWGroupoid.toX hab
    rw [Quiver.Total.comp_def]
    refine ⟨haU, hbV, ?_, hm, hn, hma.trans (habX.trans hnb.symm)⟩
    simp only [RWGroupoid.comp_val, rwGroupoid_eqToHom_val P φ hab, RWGroupoid.inv_val,
      one_mul, haφ, hbφ]
  · rintro ⟨hgU, hgV, hgφ, hm, hn, hact⟩
    let a : Quiver.Total (RWGroupoid P φ) :=
      (partialActionToRWGroupoid P φ).toPrefunctor.mapTotal
        (PartialActionCat.totalMk P g.left.toX m hm)
    let b : Quiver.Total (RWGroupoid P φ) :=
      (partialActionToRWGroupoid P φ).toPrefunctor.mapTotal
        (PartialActionCat.totalMk P g.right.toX n hn)
    have ha : a.left.toX ∈ U ∧ a.hom.1 = φ m ∧
        ∃ h : P.dom a.left.toX m, P.act a.left.toX m h = a.right.toX :=
      ⟨hgU, rfl, hm, rfl⟩
    have hb : b.left.toX ∈ V ∧ b.hom.1 = φ n ∧
        ∃ h : P.dom b.left.toX n, P.act b.left.toX n h = b.right.toX :=
      ⟨hgV, rfl, hn, rfl⟩
    have hab : a.right = b.right := RWGroupoid.ext hact
    refine ⟨a, ha, b, hb, hab, ?_⟩
    rw [Quiver.Total.comp_def]
    rcases g with ⟨⟨x⟩, ⟨y⟩, ⟨q, hq⟩⟩
    dsimp only at hgU hgV hgφ hm hn hact
    refine Quiver.Total.ext rfl rfl (heq_of_eq ?_)
    refine RWGroupoid.hom_ext ?_
    simp only [RWGroupoid.comp_val, rwGroupoid_eqToHom_val P φ hab, RWGroupoid.inv_val, one_mul]
    exact hgφ.symm

/-- Triple presentation in `X × N × X` of the image of `rwBasicOpen P U V m n` under
`rwGroupoidIsoCat P φ hφ`, matching Renault–Williams `Z(U, m, n, V)`. -/
theorem image_triple_rwBasicOpen_rwGroupoid (hφ : Function.Injective φ)
    (U V : Set X) (m n : M) :
    (Subtype.val ∘ RWGroupoid.totalEquiv P φ) ''
        ((rwGroupoidIsoCat P φ hφ).functor.toPrefunctor.mapTotal '' rwBasicOpen P U V m n) =
      {t : X × N × X | t.1 ∈ U ∧ t.2.2 ∈ V ∧ t.2.1 = φ m * (φ n)⁻¹ ∧
        ∃ hm : P.dom t.1 m, ∃ hn : P.dom t.2.2 n, P.act t.1 m hm = P.act t.2.2 n hn} := by
  rw [image_rwBasicOpen_rwGroupoid]
  ext ⟨x, q, y⟩
  simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, ⟨hgU, hgV, hgφ, hm, hn, hact⟩, hteq⟩
    have h1 : g.left.toX = x := congrArg Prod.fst hteq
    have h2 : g.hom.1 = q := congrArg (fun p : X × N × X ↦ p.2.1) hteq
    have h3 : g.right.toX = y := congrArg (fun p : X × N × X ↦ p.2.2) hteq
    subst h1 h2 h3
    exact ⟨hgU, hgV, hgφ, hm, hn, hact⟩
  · rintro ⟨hxU, hyV, hqφ, hm, hn, hact⟩
    let g : Quiver.Total (RWGroupoid P φ) :=
      ⟨RWGroupoid.ofX x, RWGroupoid.ofX y, ⟨q, m, n, hqφ.symm, hm, hn, hact⟩⟩
    exact ⟨g, ⟨hxU, hyV, hqφ, hm, hn, hact⟩, rfl⟩

end RWGroupoidImage

end FractionGroupoidCombination

/-! ### 5. Non-Degenerate Witnesses and Compiled Counterexample -/

section Witnesses

open scoped PartialActionTopology

/-- The non-global subtraction partial action `subPartialOp` on discrete `ℕ` is a topological
strongly partial action. -/
instance instIsTopologicalStronglyPartialActionSub :
    subPartialOp.IsTopologicalStronglyPartialAction where
  isOpen_domSet _ := isOpen_discrete _
  isOpen_imSet _ := isOpen_discrete _
  isLocalHomeomorph_inducedMap _ := (IsCoveringMap.of_discreteTopology _).isLocalHomeomorph

/-- Non-degenerate non-global witness: `subPartialOp` on discrete `ℕ` yields an étale cancellative
left reversible topological category `PartialActionCat subPartialOp` and an étale topological
groupoid `LeftFracGroupoid (PartialActionCat subPartialOp)` with Renault–Williams basis
`rwTopologyBasis subPartialOp`. -/
theorem subPartialOp_etale_and_fracGroupoid_witness :
    ¬ subPartialOp.IsGlobalAction ∧
      IsTopologicalCategory (PartialActionCat subPartialOp) ∧
      IsEtaleCategory (PartialActionCat subPartialOp) ∧
      IsCancellativeCategory (PartialActionCat subPartialOp) ∧
      IsLeftReversibleCategory (PartialActionCat subPartialOp) ∧
      TauCeti.IsTopologicalGroupoid (LeftFracGroupoid (PartialActionCat subPartialOp)) ∧
      IsEtaleCategory (LeftFracGroupoid (PartialActionCat subPartialOp)) ∧
      TopologicalSpace.IsTopologicalBasis (rwTopologyBasis subPartialOp) :=
  ⟨not_isGlobalAction_subPartialOp,
    partialActionCat_etale_cancellative_leftReversible subPartialOp |>.1,
    partialActionCat_etale_cancellative_leftReversible subPartialOp |>.2.1,
    partialActionCat_etale_cancellative_leftReversible subPartialOp |>.2.2.1,
    partialActionCat_etale_cancellative_leftReversible subPartialOp |>.2.2.2.1,
    leftFracGroupoid_partialActionCat_etale_groupoid subPartialOp |>.1,
    leftFracGroupoid_partialActionCat_etale_groupoid subPartialOp |>.2.1,
    isTopologicalBasis_rwTopologyBasis subPartialOp⟩

private theorem isLocalHomeomorph_cantorShift (d : ℕ) :
    IsLocalHomeomorph (fun (x : ℕ → Bool) (k : ℕ) ↦ x (d + k)) := by
  refine IsLocalHomeomorph.mk _ fun x₀ ↦ ?_
  let C : Set (ℕ → Bool) := {x | ∀ i < d, x i = x₀ i}
  have hC_eq : C = ⋂ i ∈ Finset.range d, (fun x : ℕ → Bool ↦ x i) ⁻¹' {x₀ i} := by
    ext x
    simp [C]
  have hC_open : IsOpen C := by
    rw [hC_eq]
    exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)
  let σ : (ℕ → Bool) → (ℕ → Bool) := fun x k ↦ x (d + k)
  let τ : (ℕ → Bool) → (ℕ → Bool) := fun y i ↦ if i < d then x₀ i else y (i - d)
  have hσ_cont : Continuous σ := continuous_pi fun k ↦ continuous_apply (d + k)
  have hτ_cont : Continuous τ := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i < d
    · simp only [τ, hi, ↓reduceIte]
      exact continuous_const
    · simp only [τ, hi, ↓reduceIte]
      exact continuous_apply (i - d)
  let e : OpenPartialHomeomorph (ℕ → Bool) (ℕ → Bool) :=
    { toFun := σ
      invFun := τ
      source := C
      target := Set.univ
      map_source' := fun _ _ ↦ Set.mem_univ _
      map_target' := fun y _ i hi ↦ by simp [τ, hi]
      left_inv' := fun x hx ↦ by
        ext i
        by_cases hi : i < d
        · simp [σ, τ, hi, hx i hi]
        · have hadd : d + (i - d) = i := by omega
          simp [σ, τ, hi, hadd]
      right_inv' := fun y _ ↦ by
        ext k
        have hk : ¬ (d + k < d) := by omega
        simp [σ, τ, hk]
      open_source := hC_open
      open_target := isOpen_univ
      continuousOn_toFun := hσ_cont.continuousOn
      continuousOn_invFun := hτ_cont.continuousOn }
  exact ⟨e, fun i _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem shiftPartialOp_domSet_eq (m : Multiplicative ℕ) :
    shiftPartialOp.domSet m = Set.univ := by
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

private theorem shiftPartialOp_imSet_eq (m : Multiplicative ℕ) :
    shiftPartialOp.imSet m = Set.univ := by
  ext y
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  let d := Multiplicative.toAdd m
  refine ⟨fun i ↦ if i < d then false else y (i - d), trivial, ?_⟩
  ext k
  have hk : ¬ (d + k < d) := by omega
  change (if d + k < d then false else y (d + k - d)) = y k
  simp [hk]

/-- With the standard Cantor product topology on `ℕ → Bool`, the global binary shift action
`shiftPartialOp` is a topological strongly partial action. -/
instance instIsTopologicalStronglyPartialActionShift :
    shiftPartialOp.IsTopologicalStronglyPartialAction where
  isOpen_domSet m := by
    rw [shiftPartialOp_domSet_eq]
    exact isOpen_univ
  isOpen_imSet m := by
    rw [shiftPartialOp_imSet_eq]
    exact isOpen_univ
  isLocalHomeomorph_inducedMap m := by
    let d := Multiplicative.toAdd m
    let eDom : ↥(shiftPartialOp.domSet m) ≃ₜ (ℕ → Bool) :=
      (Homeomorph.setCongr (shiftPartialOp_domSet_eq m)).trans (Homeomorph.Set.univ (ℕ → Bool))
    let eIm : ↥(shiftPartialOp.imSet m) ≃ₜ (ℕ → Bool) :=
      (Homeomorph.setCongr (shiftPartialOp_imSet_eq m)).trans (Homeomorph.Set.univ (ℕ → Bool))
    have hcomp : shiftPartialOp.inducedMap m =
        eIm.symm ∘ (fun (x : ℕ → Bool) (k : ℕ) ↦ x (d + k)) ∘ eDom := by
      ext ⟨x, hx⟩ k
      rfl
    rw [hcomp]
    exact eIm.symm.isLocalHomeomorph.comp
      ((isLocalHomeomorph_cantorShift d).comp eDom.isLocalHomeomorph)

/-- Cantor-space witness: `shiftPartialOp` on `ℕ → Bool` produces an étale topological category
`PartialActionCat shiftPartialOp` whose groupoid of fractions
`LeftFracGroupoid (PartialActionCat shiftPartialOp)` is an étale topological groupoid isomorphic
to `RWGroupoid shiftPartialOp natToIntMultHom`. -/
theorem shiftPartialOp_etale_and_fracGroupoid_witness :
    IsTopologicalCategory (PartialActionCat shiftPartialOp) ∧
      IsEtaleCategory (PartialActionCat shiftPartialOp) ∧
      IsCancellativeCategory (PartialActionCat shiftPartialOp) ∧
      IsLeftReversibleCategory (PartialActionCat shiftPartialOp) ∧
      TauCeti.IsTopologicalGroupoid (LeftFracGroupoid (PartialActionCat shiftPartialOp)) ∧
      IsEtaleCategory (LeftFracGroupoid (PartialActionCat shiftPartialOp)) ∧
      TopologicalSpace.IsTopologicalBasis (rwTopologyBasis shiftPartialOp) ∧
      Nonempty (IsoCat (LeftFracGroupoid (PartialActionCat shiftPartialOp))
        (RWGroupoid shiftPartialOp natToIntMultHom)) :=
  ⟨partialActionCat_etale_cancellative_leftReversible shiftPartialOp |>.1,
    partialActionCat_etale_cancellative_leftReversible shiftPartialOp |>.2.1,
    partialActionCat_etale_cancellative_leftReversible shiftPartialOp |>.2.2.1,
    partialActionCat_etale_cancellative_leftReversible shiftPartialOp |>.2.2.2.1,
    leftFracGroupoid_partialActionCat_etale_groupoid shiftPartialOp |>.1,
    leftFracGroupoid_partialActionCat_etale_groupoid shiftPartialOp |>.2.1,
    isTopologicalBasis_rwTopologyBasis shiftPartialOp,
    ⟨rwGroupoidIsoCat shiftPartialOp natToIntMultHom natToIntMultHom_injective⟩⟩

/-- **Compiled counterexample to right reversibility**: on the Cantor shift category
`PartialActionCat shiftPartialOp` (which satisfies all standing assumptions of the paper:
`shiftPartialOp` is a topological directed strongly partial action, `Multiplicative ℕ` is
cancellative and embeds in `Multiplicative ℤ`, and `PartialActionCat shiftPartialOp` is an étale
cancellative left reversible topological category), the morphisms `f : true :: false^ω ⟶ false^ω`
and `g : false^ω ⟶ false^ω` of label `1` share codomain `false^ω` yet admit no `z`, `c : z ⟶ x`,
`d : z ⟶ y` with `c ≫ f = d ≫ g`. -/
theorem shiftPartialOp_not_right_reversible :
    IsTopologicalCategory (PartialActionCat shiftPartialOp) ∧
      IsEtaleCategory (PartialActionCat shiftPartialOp) ∧
      IsCancellativeCategory (PartialActionCat shiftPartialOp) ∧
      IsLeftReversibleCategory (PartialActionCat shiftPartialOp) ∧
      Function.Injective natToIntMultHom ∧
      ∃ (x y w : PartialActionCat shiftPartialOp) (f : x ⟶ w) (g : y ⟶ w),
        ¬ ∃ (z : PartialActionCat shiftPartialOp) (c : z ⟶ x) (d : z ⟶ y),
          c ≫ f = d ≫ g := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    natToIntMultHom_injective, ?_⟩
  let x₀ : ℕ → Bool := fun k ↦ if k = 0 then true else false
  let y₀ : ℕ → Bool := fun _ ↦ false
  let x : PartialActionCat shiftPartialOp := PartialActionCat.ofX x₀
  let y : PartialActionCat shiftPartialOp := PartialActionCat.ofX y₀
  let m₁ : Multiplicative ℕ := Multiplicative.ofAdd 1
  let f : x ⟶ y := PartialActionCat.homMk m₁ trivial (by
    ext k
    change (if 1 + k = 0 then true else false) = false
    simp)
  let g : y ⟶ y := PartialActionCat.homMk m₁ trivial rfl
  refine ⟨x, y, y, f, g, ?_⟩
  rintro ⟨z, c, d, hcd⟩
  have hm : c.m * m₁ = d.m * m₁ := congrArg PartialActionCat.Hom.m hcd
  have hcm : c.m = d.m := mul_right_cancel hm
  obtain ⟨_, hc_eq⟩ := c.act_eq
  obtain ⟨_, hd_eq⟩ := d.act_eq
  have hcx : z.toX (Multiplicative.toAdd c.m) = true := by
    have h0 := congrFun hc_eq 0
    change z.toX (Multiplicative.toAdd c.m + 0) = true at h0
    simpa only [add_zero] using h0
  have hdy : z.toX (Multiplicative.toAdd d.m) = false := by
    have h0 := congrFun hd_eq 0
    change z.toX (Multiplicative.toAdd d.m + 0) = false at h0
    simpa only [add_zero] using h0
  rw [hcm] at hcx
  exact Bool.noConfusion (hcx.symm.trans hdy)

end Witnesses

end Papers.arxiv_2609_34813
