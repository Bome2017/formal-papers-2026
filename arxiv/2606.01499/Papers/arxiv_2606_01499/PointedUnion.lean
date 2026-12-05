module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499v2, https://arxiv.org/abs/2606.01499v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01499.Recurrence

import Mathlib.Logic.Equiv.List
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Pointed Union of Dynamical Systems

This module formalizes the pointed union construction from Section 3 of Ethan Akin,
*Realizing Arbitrary Depth* (`arXiv:2606.01499v2`), together with subspace compatibility needed for
the transfinite depth analysis in Section 4:

1. The pointed union space `PointedUnion X e` ($\bigvee_i X_i$), obtained from the one-point
   compactification `OnePoint (Σ i : I, X i)` by identifying the basepoint set
   `pointedUnionBaseSet e = {∞} ∪ {(i, e i) | i ∈ I}` to a single point `pointedBase`, together
   with embeddings `pointedEmbed i : X i → PointedUnion X e` and topological instances
   (`CompactSpace`, `T1Space`, `T2Space`, `SecondCountableTopology`, `MetrizableSpace`).
2. The pointed union homeomorphism `pointedUnionHomeo f hf` ($\bigvee_i f_i$) induced by a family
   of basepoint-preserving homeomorphisms `f i : X i ≃ₜ X i`.
3. Dynamical and topological properties of the pointed union: inversion symmetry, countability,
   $\omega$- and $\alpha$-limit sets, wandering and chain-reach relations, recurrence /
   nonwandering / chain-recurrence loci, one-step depth operators (`blStep`, `blPMStep`,
   `cbStep`, `xiCenter`), isolated points away from and at the basepoint, preservation of chain
   transitivity and centrality, and triviality (`Subsingleton` / `Nontrivial`).
4. Closed invariant subspace compatibility `pointedUnionSub A` and the canonical homeomorphism
   `pointedUnionSubHomeo` identifying $\bigvee_i A_i$ with $\bigcup_i A_i \subseteq \bigvee_i X_i$
   conjugating the restricted homeomorphisms.

## Main declarations

- `pointedUnionBaseSet`, `pointedUnionRel`, `pointedUnionSetoid`, `PointedUnion`,
  `pointedUnionMk`, `pointedBase`, `pointedEmbed`: quotient construction of the pointed union.
- `isOpen_pointedUnion_iff`, `isOpen_pointedUnion_iff_of_compact`, `isEmbedding_pointedEmbed`,
  `isClosed_range_pointedEmbed`, `isClosedEmbedding_pointedEmbed`,
  `isOpen_range_pointedEmbed_diff_base`: topological structure of `PointedUnion X e`.
- `instCompactSpacePointedUnion`, `instT1SpacePointedUnion`, `instT2SpacePointedUnion`,
  `instSecondCountableTopologyPointedUnion`, `instMetrizableSpacePointedUnion`: topological
  instances on `PointedUnion X e`.
- `pointedUnionHomeo`, `pointedUnionHomeo_symm`: pointed union homeomorphism and its inverse.
- `countable_pointedUnion`, `omegaLimitSet_pointedUnionHomeo`, `alphaLimitSet_pointedUnionHomeo`,
  `wandersTo_pointedUnionHomeo_of_ne`, `chainReaches_pointedEmbed`,
  `recurrentSet_pointedUnionHomeo`, `nonwanderingSet_pointedUnionHomeo`,
  `blStep_pointedUnionHomeo`, `blPMStep_pointedUnionHomeo`,
  `cbStep_pointedUnion_of_infinite_nontrivial`, `cbStep_pointedUnion_of_finite_nontrivial`,
  `xiCenter_pointedUnionHomeo`, `isOpen_singleton_pointedEmbed_iff`,
  `isChainTransitive_pointedUnionHomeo`, `isCentral_pointedUnionHomeo`,
  `subsingleton_pointedUnion_iff`: dynamical and topological properties.
- `pointedUnionSub`, `isClosed_pointedUnionSub`, `pointedUnionSubHomeo`,
  `pointedUnionSubHomeo_conj`: closed invariant subspace compatibility.

## Source correspondence

Corresponds to `Arbitrary_Depth-2026-rev2.tex`:

- Construction of $\bigvee_i X_i$ and $\bigvee_i f_i$ (Section 3, part 3):
  `pointedUnionRel`, `PointedUnion`, `pointedBase`, `pointedEmbed`, `pointedUnionHomeo`.
- `theo2.02(i)`: `pointedUnionHomeo_symm`.
- `theo2.02(ii)`: `instCountablePointedUnion`, `countable_pointedUnion`.
- `theo2.02(iii)`: `omegaLimitSet_pointedUnionHomeo`, `alphaLimitSet_pointedUnionHomeo`,
  `wandersTo_pointedUnionHomeo_of_ne`, `chainReaches_pointedEmbed`,
  `isRecurrentPt_pointedEmbed_iff`, `isNonwanderingPt_pointedEmbed_iff`,
  `chainReaches_self_pointedEmbed`, `recurrentSet_pointedUnionHomeo`,
  `nonwanderingSet_pointedUnionHomeo`, `blStep_pointedUnionHomeo`, `blPMStep_pointedUnionHomeo`,
  `cbStep_pointedUnion_of_infinite_nontrivial`, `cbStep_pointedUnion_of_finite_nontrivial`,
  `xiCenter_pointedUnionHomeo`.
- `theo2.02(iv)`: `isOpen_singleton_pointedEmbed_iff`.
- `theo2.02(v)`: `isChainTransitive_pointedUnionHomeo`, `isCentral_pointedUnionHomeo`.
- `theo2.02(vi)`: `subsingleton_pointedUnion_iff`, `nontrivial_pointedUnion_iff`.
- Subspace compatibility for `theo3.04(c)`: `pointedUnionSub`, `isClosed_pointedUnionSub`,
  `pointedUnionSubHomeo`, `pointedUnionSubHomeo_conj`.

-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace
open scoped Topology OnePoint

section PointedUnionSpace

section QuotientDef

variable {I : Type*} {X : I → Type*}

/-- The basepoint subset $E = \{\infty\} \cup \{(i, e_i) \mid i \in I\}$ in
`OnePoint (Σ i : I, X i)` collapsed to a single point in the pointed union. -/
def pointedUnionBaseSet (e : ∀ i, X i) : Set (OnePoint (Σ i : I, X i)) :=
  {∞} ∪ Set.range (fun i : I ↦ ((⟨i, e i⟩ : Σ i, X i) : OnePoint (Σ i, X i)))

/-- Definitional unfolding of `pointedUnionBaseSet`. -/
lemma pointedUnionBaseSet_def (e : ∀ i, X i) :
    pointedUnionBaseSet e =
      {∞} ∪ Set.range (fun i : I ↦ ((⟨i, e i⟩ : Σ i, X i) : OnePoint (Σ i, X i))) :=
  rfl

/-- Membership characterization for `pointedUnionBaseSet`. -/
@[grind =]
lemma mem_pointedUnionBaseSet_iff {e : ∀ i, X i} {z : OnePoint (Σ i : I, X i)} :
    z ∈ pointedUnionBaseSet e ↔
      z = ∞ ∨ ∃ i : I, z = ((⟨i, e i⟩ : Σ i, X i) : OnePoint (Σ i, X i)) := by
  simp [pointedUnionBaseSet_def, eq_comm]

/-- The point at infinity belongs to `pointedUnionBaseSet e`. -/
@[simp]
lemma infty_mem_pointedUnionBaseSet (e : ∀ i, X i) : ∞ ∈ pointedUnionBaseSet e :=
  mem_pointedUnionBaseSet_iff.mpr (Or.inl rfl)

/-- Each basepoint `(i, e i)` belongs to `pointedUnionBaseSet e`. -/
@[simp]
lemma coe_base_mem_pointedUnionBaseSet (e : ∀ i, X i) (i : I) :
    ((⟨i, e i⟩ : Σ i, X i) : OnePoint (Σ i, X i)) ∈ pointedUnionBaseSet e :=
  mem_pointedUnionBaseSet_iff.mpr (Or.inr ⟨i, rfl⟩)

/-- A point `(i, x)` lies in `pointedUnionBaseSet e` if and only if `x = e i`. -/
@[simp]
lemma coe_mem_pointedUnionBaseSet_iff {e : ∀ i, X i} {i : I} {x : X i} :
    ((⟨i, x⟩ : Σ i, X i) : OnePoint (Σ i, X i)) ∈ pointedUnionBaseSet e ↔ x = e i := by
  rw [mem_pointedUnionBaseSet_iff]
  simp only [OnePoint.coe_ne_infty, OnePoint.coe_eq_coe, false_or]
  exact ⟨fun ⟨_, h⟩ ↦ by cases h; rfl, fun h ↦ ⟨i, by rw [h]⟩⟩

/-- Equivalence relation on `OnePoint (Σ i : I, X i)` collapsing `pointedUnionBaseSet e` to a
single point. -/
def pointedUnionRel (e : ∀ i, X i) (z₁ z₂ : OnePoint (Σ i : I, X i)) : Prop :=
  z₁ = z₂ ∨ (z₁ ∈ pointedUnionBaseSet e ∧ z₂ ∈ pointedUnionBaseSet e)

/-- Definitional unfolding of `pointedUnionRel`. -/
lemma pointedUnionRel_def (e : ∀ i, X i) (z₁ z₂ : OnePoint (Σ i : I, X i)) :
    pointedUnionRel e z₁ z₂ =
      (z₁ = z₂ ∨ (z₁ ∈ pointedUnionBaseSet e ∧ z₂ ∈ pointedUnionBaseSet e)) :=
  rfl

/-- `pointedUnionRel e` is an equivalence relation. -/
theorem pointedUnionRel_equivalence (e : ∀ i, X i) : Equivalence (pointedUnionRel e) where
  refl _ := Or.inl rfl
  symm := by rintro _ _ (rfl | ⟨h₁, h₂⟩); exacts [Or.inl rfl, Or.inr ⟨h₂, h₁⟩]
  trans := by
    rintro _ _ _ (rfl | ⟨h₁, _⟩) (rfl | ⟨_, h₃⟩)
    exacts [Or.inl rfl, Or.inr ⟨‹_›, h₃⟩, Or.inr ⟨h₁, ‹_›⟩, Or.inr ⟨h₁, h₃⟩]

variable (X) in
/-- Setoid on `OnePoint (Σ i : I, X i)` defining the pointed union $\bigvee_i X_i$. -/
def pointedUnionSetoid (e : ∀ i, X i) : Setoid (OnePoint (Σ i : I, X i)) :=
  ⟨pointedUnionRel e, pointedUnionRel_equivalence e⟩

variable (X) in
/-- The pointed union $\bigvee_i X_i$ of an indexed family of pointed spaces `(X i, e i)`,
constructed as the quotient of `OnePoint (Σ i : I, X i)` identifying $\infty$ and every `(i, e i)`
to a common basepoint. -/
def PointedUnion (e : ∀ i, X i) : Type _ :=
  Quotient (pointedUnionSetoid X e)

/-- Canonical `Inhabited` instance on `PointedUnion X e` given by the basepoint. -/
instance instInhabitedPointedUnion {e : ∀ i, X i} : Inhabited (PointedUnion X e) :=
  ⟨Quotient.mk (pointedUnionSetoid X e) ∞⟩

/-- Quotient topology on `PointedUnion X e`. -/
instance instTopologicalSpacePointedUnion [∀ i, TopologicalSpace (X i)] {e : ∀ i, X i} :
    TopologicalSpace (PointedUnion X e) :=
  inferInstanceAs (TopologicalSpace (Quotient (pointedUnionSetoid X e)))

/-- The canonical quotient projection `OnePoint (Σ i : I, X i) → PointedUnion X e`. -/
def pointedUnionMk (e : ∀ i, X i) : OnePoint (Σ i, X i) → PointedUnion X e :=
  Quotient.mk (pointedUnionSetoid X e)

/-- The canonical quotient projection `pointedUnionMk e` is a quotient map. -/
theorem isQuotientMap_pointedUnionMk [∀ i, TopologicalSpace (X i)] (e : ∀ i, X i) :
    Topology.IsQuotientMap (pointedUnionMk (X := X) e) :=
  ⟨⟨rfl⟩, Quotient.mk_surjective⟩

/-- Continuity of the canonical quotient projection onto `PointedUnion X e`. -/
@[continuity, fun_prop]
theorem continuous_pointedUnionMk [∀ i, TopologicalSpace (X i)] (e : ∀ i, X i) :
    Continuous (pointedUnionMk (X := X) e) :=
  (isQuotientMap_pointedUnionMk e).continuous

/-- Open-set preimage characterization along `pointedUnionMk e`. -/
theorem isOpen_pointedUnionMk_preimage [∀ i, TopologicalSpace (X i)] {e : ∀ i, X i}
    {U : Set (PointedUnion X e)} : IsOpen (pointedUnionMk e ⁻¹' U) ↔ IsOpen U :=
  (isQuotientMap_pointedUnionMk e).isOpen_preimage

/-- Closed-set preimage characterization along `pointedUnionMk e`. -/
theorem isClosed_pointedUnionMk_preimage [∀ i, TopologicalSpace (X i)] {e : ∀ i, X i}
    {F : Set (PointedUnion X e)} : IsClosed (pointedUnionMk e ⁻¹' F) ↔ IsClosed F :=
  (isQuotientMap_pointedUnionMk e).isClosed_preimage

/-- The distinguished basepoint $e$ of `PointedUnion X e`. -/
def pointedBase {e : ∀ i, X i} : PointedUnion X e :=
  pointedUnionMk e ∞

/-- Definitional unfolding of `pointedBase`. -/
lemma pointedBase_def {e : ∀ i, X i} :
    (pointedBase : PointedUnion X e) = pointedUnionMk e ∞ :=
  rfl

/-- Canonical embedding $X_i \hookrightarrow \bigvee_k X_k$ of the $i$-th summand into the
pointed union. -/
def pointedEmbed {e : ∀ i, X i} (i : I) (x : X i) : PointedUnion X e :=
  pointedUnionMk e ((⟨i, x⟩ : Σ k, X k) : OnePoint (Σ k, X k))

/-- Definitional unfolding of `pointedEmbed`. -/
lemma pointedEmbed_def {e : ∀ i, X i} (i : I) (x : X i) :
    (pointedEmbed i x : PointedUnion X e) =
      pointedUnionMk e ((⟨i, x⟩ : Σ k, X k) : OnePoint (Σ k, X k)) :=
  rfl

/-- Case eliminator for `PointedUnion X e`: every element is either `pointedBase` or
`pointedEmbed i x`. -/
lemma pointedUnion_ind {e : ∀ i, X i} {motive : PointedUnion X e → Prop}
    (base : motive pointedBase) (embed : ∀ (i : I) (x : X i), motive (pointedEmbed i x))
    (p : PointedUnion X e) : motive p := by
  refine Quotient.ind (fun z ↦ ?_) p
  induction z using OnePoint.rec with
  | infty => exact base
  | coe a => exact embed a.1 a.2

/-- Each embedding `pointedEmbed i` maps the basepoint `e i` to `pointedBase`. -/
@[simp, grind =]
lemma pointedEmbed_base {e : ∀ i, X i} (i : I) :
    (pointedEmbed i (e i) : PointedUnion X e) = pointedBase :=
  Quotient.sound (Or.inr ⟨coe_base_mem_pointedUnionBaseSet e i, infty_mem_pointedUnionBaseSet e⟩)

/-- Every point of `PointedUnion X e` is either `pointedBase` or `pointedEmbed i x` for some
`i : I` and `x ≠ e i`. -/
lemma eq_pointedBase_or_exists_pointedEmbed {e : ∀ i, X i} (p : PointedUnion X e) :
    p = pointedBase ∨ ∃ (i : I) (x : X i), x ≠ e i ∧ p = pointedEmbed i x := by
  induction p using pointedUnion_ind with
  | base => exact Or.inl rfl
  | embed i x =>
    by_cases hx : x = e i
    · exact Or.inl (by rw [hx, pointedEmbed_base])
    · exact Or.inr ⟨i, x, hx, rfl⟩

/-- `pointedEmbed i x` equals `pointedBase` if and only if `x = e i`. -/
@[simp, grind =]
theorem pointedEmbed_eq_pointedBase_iff {e : ∀ i, X i} {i : I} {x : X i} :
    (pointedEmbed i x : PointedUnion X e) = pointedBase ↔ x = e i := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, pointedEmbed_base]⟩
  rcases Quotient.exact h with h1 | ⟨h2, _⟩
  · exact False.elim (OnePoint.coe_ne_infty _ h1)
  · exact coe_mem_pointedUnionBaseSet_iff.mp h2

/-- `pointedBase` equals `pointedEmbed i x` if and only if `e i = x`. -/
@[simp]
theorem pointedBase_eq_pointedEmbed_iff {e : ∀ i, X i} {i : I} {x : X i} :
    (pointedBase : PointedUnion X e) = pointedEmbed i x ↔ e i = x := by
  rw [eq_comm, pointedEmbed_eq_pointedBase_iff, eq_comm]

/-- Each canonical embedding `pointedEmbed i : X i → PointedUnion X e` is injective. -/
theorem pointedEmbed_injective {e : ∀ i, X i} (i : I) :
    Function.Injective (pointedEmbed (e := e) i) := by
  intro x y h
  rcases Quotient.exact h with h1 | ⟨h2, h3⟩
  · cases OnePoint.coe_injective h1; rfl
  · rw [coe_mem_pointedUnionBaseSet_iff] at h2 h3
    exact h2.trans h3.symm

/-- Equality of two embedded points in the same summand. -/
@[simp]
lemma pointedEmbed_eq_iff {e : ∀ i, X i} {i : I} {x y : X i} :
    (pointedEmbed i x : PointedUnion X e) = pointedEmbed i y ↔ x = y :=
  (pointedEmbed_injective i).eq_iff

/-- Two embedded points from distinct summands `i ≠ j` coincide in `PointedUnion X e` if and
only if both are the respective basepoints `e i` and `e j`. -/
theorem pointedEmbed_eq_pointedEmbed_of_ne {e : ∀ i, X i} {i j : I} (hij : i ≠ j)
    {x : X i} {y : X j} :
    (pointedEmbed i x : PointedUnion X e) = pointedEmbed j y ↔ x = e i ∧ y = e j := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, pointedEmbed_base, pointedEmbed_base]⟩
  rcases Quotient.exact h with h1 | ⟨h2, h3⟩
  · exact False.elim (hij (congrArg Sigma.fst (OnePoint.coe_injective h1)))
  · exact ⟨coe_mem_pointedUnionBaseSet_iff.mp h2, coe_mem_pointedUnionBaseSet_iff.mp h3⟩

end QuotientDef

section Topology

variable {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)] {e : ∀ i, X i}

/-- Characterization of open sets in `PointedUnion X e` in terms of their preimages under
`pointedEmbed i`. -/
theorem isOpen_pointedUnion_iff {U : Set (PointedUnion X e)} :
    IsOpen U ↔
      (∀ i : I, IsOpen (pointedEmbed (e := e) i ⁻¹' U)) ∧
        (pointedBase ∈ U → IsCompact {p : Σ i, X i | pointedEmbed (e := e) p.1 p.2 ∉ U}) := by
  rw [← isOpen_pointedUnionMk_preimage, OnePoint.isOpen_def]
  change (_ → IsCompact (((↑) : (Σ i, X i) → OnePoint (Σ i, X i)) ⁻¹' (pointedUnionMk e ⁻¹' U))ᶜ) ∧
      IsOpen (((↑) : (Σ i, X i) → OnePoint (Σ i, X i)) ⁻¹' (pointedUnionMk e ⁻¹' U)) ↔ _
  rw [isOpen_sigma_iff, and_comm]
  rfl

/-- Characterization of open sets in `PointedUnion X e` when each `X i` is compact:
a set `U` is open iff each `pointedEmbed i ⁻¹' U` is open in `X i` and, whenever
`pointedBase ∈ U`, only finitely many indices `i` satisfy `pointedEmbed i ⁻¹' U ≠ Set.univ`. -/
theorem isOpen_pointedUnion_iff_of_compact [∀ i, CompactSpace (X i)]
    {U : Set (PointedUnion X e)} :
    IsOpen U ↔
      (∀ i : I, IsOpen (pointedEmbed (e := e) i ⁻¹' U)) ∧
        (pointedBase ∈ U → {i : I | pointedEmbed (e := e) i ⁻¹' U ≠ Set.univ}.Finite) := by
  rw [isOpen_pointedUnion_iff]
  refine and_congr_right fun hopen ↦ forall_congr' fun _ ↦ ⟨fun hcmp ↦ ?_, fun hfin ↦ ?_⟩
  · rcases hcmp.sigma_exists_finite_sigma_eq with ⟨s, t, hs, _, hst⟩
    refine hs.subset fun i hi ↦ ?_
    have hne : (pointedEmbed (e := e) i ⁻¹' U)ᶜ.Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hem; exact hi hem
    rcases hne with ⟨x, hx⟩
    have hmem : (⟨i, x⟩ : Σ k, X k) ∈ s.sigma t := by rw [hst]; exact hx
    exact hmem.1
  · have heq : {p : Σ i, X i | pointedEmbed (e := e) p.1 p.2 ∉ U} =
        {i : I | pointedEmbed (e := e) i ⁻¹' U ≠ Set.univ}.sigma
          (fun i ↦ (pointedEmbed (e := e) i ⁻¹' U)ᶜ) := by
      ext ⟨i, x⟩
      simp only [mem_ofPred_eq, mem_sigma_iff, mem_compl_iff, mem_preimage]
      exact ⟨fun hx ↦ ⟨fun heq ↦ hx (show x ∈ pointedEmbed (e := e) i ⁻¹' U by
        rw [heq]; exact mem_univ x), hx⟩, fun hx ↦ hx.2⟩
    rw [heq]
    exact Set.isCompact_sigma hfin fun i _ ↦ (hopen i).isClosed_compl.isCompact

/-- Each embedding `pointedEmbed i : X i → PointedUnion X e` is continuous. -/
@[continuity, fun_prop]
theorem continuous_pointedEmbed (i : I) : Continuous (pointedEmbed (e := e) i) :=
  (continuous_pointedUnionMk e).comp (OnePoint.continuous_coe.comp continuous_sigmaMk)

/-- If `U ⊆ X i` is open and does not contain `e i`, then its image `pointedEmbed i '' U` is
open in `PointedUnion X e`. -/
theorem isOpen_image_pointedEmbed_of_notMem {i : I} {U : Set (X i)} (hU : IsOpen U)
    (hei : e i ∉ U) : IsOpen (pointedEmbed (e := e) i '' U) := by
  rw [isOpen_pointedUnion_iff]
  refine ⟨fun j ↦ ?_, fun ⟨y, hyU, hyb⟩ ↦ False.elim
    (hei ((pointedEmbed_eq_pointedBase_iff.mp hyb) ▸ hyU))⟩
  by_cases hij : j = i
  · subst hij; rwa [preimage_image_eq _ (pointedEmbed_injective j)]
  · have hpre : pointedEmbed (e := e) j ⁻¹' (pointedEmbed (e := e) i '' U) = ∅ := by
      ext x; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro y hy heq
      exact hei (((pointedEmbed_eq_pointedEmbed_of_ne (Ne.symm hij)).mp heq).1 ▸ hy)
    rw [hpre]; exact isOpen_empty

/-- If `V ⊆ X i` is an open neighborhood of `e i` and `X i` is compact, then
`(pointedEmbed i '' Vᶜ)ᶜ` is an open neighborhood of `pointedBase` in `PointedUnion X e`. -/
theorem isOpen_compl_image_pointedEmbed_compl {i : I} [CompactSpace (X i)] {V : Set (X i)}
    (hV : IsOpen V) (hei : e i ∈ V) :
    IsOpen ((pointedEmbed (e := e) i '' Vᶜ)ᶜ) := by
  rw [isOpen_pointedUnion_iff]
  refine ⟨fun j ↦ ?_, fun _ ↦ ?_⟩
  · by_cases hij : j = i
    · subst hij
      rw [preimage_compl, preimage_image_eq _ (pointedEmbed_injective j), compl_compl]
      exact hV
    · have hpre : pointedEmbed (e := e) j ⁻¹' (pointedEmbed (e := e) i '' Vᶜ)ᶜ = Set.univ := by
        ext x; simp only [mem_preimage, mem_compl_iff, mem_image, mem_univ, iff_true, not_exists,
          not_and]
        intro y hy heq
        exact hy (((pointedEmbed_eq_pointedEmbed_of_ne (Ne.symm hij)).mp heq).1 ▸ hei)
      rw [hpre]; exact isOpen_univ
  · have heq : {p : Σ k, X k | pointedEmbed (e := e) p.1 p.2 ∉ (pointedEmbed (e := e) i '' Vᶜ)ᶜ} =
        Sigma.mk i '' Vᶜ := by
      ext ⟨j, x⟩
      simp only [mem_ofPred_eq, mem_compl_iff, not_not, mem_image]
      constructor
      · rintro ⟨y, hy, heq⟩
        by_cases hij : j = i
        · subst hij; rw [pointedEmbed_eq_iff] at heq; exact ⟨y, hy, by rw [heq]⟩
        · exact False.elim
            (hy (((pointedEmbed_eq_pointedEmbed_of_ne (Ne.symm hij)).mp heq).1 ▸ hei))
      · rintro ⟨y, hy, hsig⟩; cases hsig; exact ⟨y, hy, rfl⟩
    rw [heq]
    exact hV.isClosed_compl.isCompact.image continuous_sigmaMk

/-- When `X i` is compact, `pointedEmbed i : X i → PointedUnion X e` is a topological embedding. -/
theorem isEmbedding_pointedEmbed (i : I) [CompactSpace (X i)] :
    Topology.IsEmbedding (pointedEmbed (e := e) i) := by
  refine ⟨Topology.isInducing_iff_nhds.mpr fun x ↦ le_antisymm
    (Filter.tendsto_iff_comap.mp (continuous_pointedEmbed i).continuousAt)
    (Filter.le_def.mpr fun U hU ↦ ?_), pointedEmbed_injective i⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  by_cases hei : e i ∈ V
  · refine Filter.mem_comap.mpr ⟨(pointedEmbed (e := e) i '' Vᶜ)ᶜ,
      (isOpen_compl_image_pointedEmbed_compl hVo hei).mem_nhds ?_, fun y hy ↦ ?_⟩
    · rintro ⟨z, hz, hzx⟩; rw [pointedEmbed_eq_iff] at hzx; exact hz (hzx ▸ hxV)
    · rw [mem_preimage, mem_compl_iff, mem_image] at hy
      exact hVU (by_contra fun hyV ↦ hy ⟨y, hyV, rfl⟩)
  · refine Filter.mem_comap.mpr ⟨pointedEmbed (e := e) i '' V,
      (isOpen_image_pointedEmbed_of_notMem hVo hei).mem_nhds ⟨x, hxV, rfl⟩, fun y hy ↦ ?_⟩
    rcases hy with ⟨z, hzV, hzy⟩
    rw [pointedEmbed_eq_iff] at hzy
    exact hVU (hzy ▸ hzV)

/-- In `PointedUnion X e`, `Set.range (pointedEmbed i) \ {pointedBase}` is open whenever
`X i` is $T_1$. -/
theorem isOpen_range_pointedEmbed_diff_base (i : I) [T1Space (X i)] :
    IsOpen (Set.range (pointedEmbed (e := e) i) \ {pointedBase}) := by
  have heq : Set.range (pointedEmbed (e := e) i) \ {pointedBase} =
      pointedEmbed (e := e) i '' ({e i}ᶜ : Set (X i)) := by
    ext p
    simp only [Set.mem_sdiff, mem_range, mem_singleton_iff, mem_image, mem_compl_iff]
    exact ⟨fun ⟨⟨x, hx⟩, hne⟩ ↦ ⟨x, fun h ↦ hne (hx ▸ by rw [h, pointedEmbed_base]), hx⟩,
      fun ⟨x, hne, hx⟩ ↦ ⟨⟨x, hx⟩, fun h ↦ hne (pointedEmbed_eq_pointedBase_iff.mp (hx ▸ h))⟩⟩
  rw [heq]
  exact isOpen_image_pointedEmbed_of_notMem isOpen_compl_singleton (fun h ↦ h rfl)

/-- If every `X j` is $T_1$, then `Set.range (pointedEmbed i)` is closed in `PointedUnion X e`. -/
theorem isClosed_range_pointedEmbed [∀ j, T1Space (X j)] (i : I) :
    IsClosed (Set.range (pointedEmbed (e := e) i)) := by
  rw [← isOpen_compl_iff]
  have heq : (Set.range (pointedEmbed (e := e) i))ᶜ =
      ⋃ j ∈ ({i}ᶜ : Set I), Set.range (pointedEmbed (e := e) j) \ {pointedBase} := by
    ext p
    simp only [mem_compl_iff, mem_range, mem_iUnion, Set.mem_sdiff, mem_singleton_iff, exists_prop]
    constructor
    · intro hp
      rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, hxj, rfl⟩
      · exact False.elim (hp ⟨e i, pointedEmbed_base i⟩)
      · exact ⟨j, fun h ↦ by subst h; exact hp ⟨x, rfl⟩, ⟨x, rfl⟩,
          fun h ↦ hxj (pointedEmbed_eq_pointedBase_iff.mp h)⟩
    · rintro ⟨j, hji, ⟨x, rfl⟩, hne⟩ ⟨y, hy⟩
      exact hne (by rw [((pointedEmbed_eq_pointedEmbed_of_ne (Ne.symm hji)).mp hy).2,
        pointedEmbed_base])
  rw [heq]
  exact isOpen_biUnion fun j _ ↦ isOpen_range_pointedEmbed_diff_base j

/-- When `X i` is compact and every `X j` is $T_1$, `pointedEmbed i` is a closed embedding. -/
theorem isClosedEmbedding_pointedEmbed (i : I) [CompactSpace (X i)] [∀ j, T1Space (X j)] :
    Topology.IsClosedEmbedding (pointedEmbed (e := e) i) where
  toIsEmbedding := isEmbedding_pointedEmbed i
  isClosed_range := isClosed_range_pointedEmbed i

/-- `PointedUnion X e` is compact (as a quotient of the compact space `OnePoint (Σ i, X i)`). -/
instance instCompactSpacePointedUnion : CompactSpace (PointedUnion X e) :=
  Quotient.compactSpace

/-- `PointedUnion X e` is $T_1$ whenever every summand `X i` is $T_1$. -/
instance instT1SpacePointedUnion [∀ i, T1Space (X i)] : T1Space (PointedUnion X e) where
  t1 p := by
    rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨i, x, hx, rfl⟩
    · rw [← isOpen_compl_iff]
      have heq : ({pointedBase}ᶜ : Set (PointedUnion X e)) =
          ⋃ i : I, Set.range (pointedEmbed (e := e) i) \ {pointedBase} := by
        ext q
        simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion, Set.mem_sdiff, mem_range]
        refine ⟨fun hq ↦ ?_, fun ⟨_, _, hq⟩ ↦ hq⟩
        rcases eq_pointedBase_or_exists_pointedEmbed q with rfl | ⟨i, x, hxe, rfl⟩
        · exact False.elim (hq rfl)
        · exact ⟨i, ⟨x, rfl⟩, fun h ↦ hxe (pointedEmbed_eq_pointedBase_iff.mp h)⟩
      rw [heq]; exact isOpen_iUnion fun i ↦ isOpen_range_pointedEmbed_diff_base i
    · rw [← isClosed_pointedUnionMk_preimage]
      have heq : pointedUnionMk e ⁻¹' {pointedEmbed (e := e) i x} =
          ((↑) : (Σ k, X k) → OnePoint (Σ k, X k)) '' {(⟨i, x⟩ : Σ k, X k)} := by
        ext z
        induction z using OnePoint.rec with
        | infty =>
          simp only [mem_preimage, mem_singleton_iff, mem_image, OnePoint.coe_ne_infty, and_false,
            exists_false, iff_false]
          change (pointedBase : PointedUnion X e) ≠ pointedEmbed i x
          simp only [ne_eq, pointedBase_eq_pointedEmbed_iff]; exact Ne.symm hx
        | coe a =>
          rcases a with ⟨j, y⟩
          simp only [mem_preimage, mem_singleton_iff, mem_image, OnePoint.coe_eq_coe,
            exists_eq_left]
          change (pointedEmbed j y : PointedUnion X e) = pointedEmbed i x ↔
            (⟨i, x⟩ : Σ k, X k) = ⟨j, y⟩
          refine ⟨fun h ↦ ?_, fun h ↦ by cases h; rfl⟩
          by_cases hji : j = i
          · subst hji; rw [pointedEmbed_eq_iff] at h; rw [h]
          · exact False.elim (hx ((pointedEmbed_eq_pointedEmbed_of_ne hji).mp h).2)
      rw [heq, OnePoint.isClosed_image_coe]
      refine ⟨isClosed_sigma_iff.mpr fun j ↦ ?_, isCompact_singleton⟩
      by_cases hij : j = i
      · subst hij; convert isClosed_singleton (x := x); ext y; simp
      · convert isClosed_empty; ext y
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h ↦ hij (congrArg Sigma.fst h)

private lemma t2_base_embed [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)] {i : I} {x : X i}
    (hx : x ≠ e i) :
    ∃ U V : Set (PointedUnion X e), IsOpen U ∧ IsOpen V ∧
      pointedBase ∈ U ∧ pointedEmbed i x ∈ V ∧ Disjoint U V := by
  rcases t2_separation hx.symm with ⟨V₁, V₂, hV₁o, hV₂o, heV₁, hxV₂, hdisj⟩
  have heV₂ : e i ∉ V₂ := fun h ↦ hdisj.notMem_of_mem_left heV₁ h
  refine ⟨(pointedEmbed (e := e) i '' V₁ᶜ)ᶜ, pointedEmbed (e := e) i '' V₂,
    isOpen_compl_image_pointedEmbed_compl hV₁o heV₁,
    isOpen_image_pointedEmbed_of_notMem hV₂o heV₂, ?_, ⟨x, hxV₂, rfl⟩, ?_⟩
  · rintro ⟨z, hz, hzb⟩; rw [pointedEmbed_eq_pointedBase_iff] at hzb; exact hz (hzb ▸ heV₁)
  · rw [Set.disjoint_left]
    rintro _ h1 ⟨y, hyV₂, rfl⟩
    exact h1 ⟨y, fun hyV₁ ↦ hdisj.notMem_of_mem_left hyV₁ hyV₂, rfl⟩

/-- `PointedUnion X e` is Hausdorff whenever every summand `X i` is compact and Hausdorff. -/
instance instT2SpacePointedUnion [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)] :
    T2Space (PointedUnion X e) where
  t2 p₁ p₂ hne := by
    rcases eq_pointedBase_or_exists_pointedEmbed p₁ with rfl | ⟨i₁, x₁, hx₁, rfl⟩
    · rcases eq_pointedBase_or_exists_pointedEmbed p₂ with rfl | ⟨i₂, x₂, hx₂, rfl⟩
      · exact False.elim (hne rfl)
      · exact t2_base_embed hx₂
    · rcases eq_pointedBase_or_exists_pointedEmbed p₂ with rfl | ⟨i₂, x₂, hx₂, rfl⟩
      · rcases t2_base_embed (e := e) hx₁ with ⟨U, V, hUo, hVo, hbU, hxV, hdisj⟩
        exact ⟨V, U, hVo, hUo, hxV, hbU, hdisj.symm⟩
      · by_cases hij : i₁ = i₂
        · subst hij
          rcases t2_separation (fun h : x₁ = x₂ ↦ hne (by rw [h])) with
            ⟨W₁, W₂, hW₁o, hW₂o, hxW₁, hxW₂, hdisj⟩
          refine ⟨pointedEmbed (e := e) i₁ '' (W₁ ∩ {e i₁}ᶜ),
            pointedEmbed (e := e) i₁ '' (W₂ ∩ {e i₁}ᶜ),
            isOpen_image_pointedEmbed_of_notMem
              (hW₁o.inter isOpen_compl_singleton) (fun h ↦ h.2 rfl),
            isOpen_image_pointedEmbed_of_notMem
              (hW₂o.inter isOpen_compl_singleton) (fun h ↦ h.2 rfl),
            ⟨x₁, ⟨hxW₁, hx₁⟩, rfl⟩, ⟨x₂, ⟨hxW₂, hx₂⟩, rfl⟩, ?_⟩
          rw [Set.disjoint_left]
          rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hy⟩
          rw [pointedEmbed_eq_iff] at hy
          exact hdisj.notMem_of_mem_left hy₁.1 (hy ▸ hy₂.1)
        · refine ⟨Set.range (pointedEmbed (e := e) i₁) \ {pointedBase},
            Set.range (pointedEmbed (e := e) i₂) \ {pointedBase},
            isOpen_range_pointedEmbed_diff_base i₁, isOpen_range_pointedEmbed_diff_base i₂,
            ⟨⟨x₁, rfl⟩, fun h ↦ hx₁ (pointedEmbed_eq_pointedBase_iff.mp h)⟩,
            ⟨⟨x₂, rfl⟩, fun h ↦ hx₂ (pointedEmbed_eq_pointedBase_iff.mp h)⟩, ?_⟩
          rw [Set.disjoint_left]
          rintro _ ⟨⟨y₁, rfl⟩, hne1⟩ ⟨⟨y₂, hy₂⟩, _⟩
          exact hne1 (by rw [((pointedEmbed_eq_pointedEmbed_of_ne hij).mp hy₂.symm).1,
            pointedEmbed_base]; rfl)

/-- `PointedUnion X e` is second-countable whenever `I` is countable and each `X i` is compact,
$T_1$, and second-countable. -/
instance instSecondCountableTopologyPointedUnion [Countable I] [∀ i, CompactSpace (X i)]
    [∀ i, T1Space (X i)] [∀ i, SecondCountableTopology (X i)] :
    SecondCountableTopology (PointedUnion X e) := by
  classical
  let awayIdx := {p : Σ i : I, TopologicalSpace.countableBasis (X i) // e p.1 ∉ p.2.1}
  let baseIdx := {p : Σ i : I, TopologicalSpace.countableBasis (X i) // e p.1 ∈ p.2.1}
  have : ∀ i, Countable (TopologicalSpace.countableBasis (X i)) := fun i ↦
    (TopologicalSpace.countable_countableBasis (X i)).to_subtype
  have : Countable awayIdx := Subtype.countable
  have : Countable baseIdx := Subtype.countable
  let awayOpen : awayIdx → Set (PointedUnion X e) := fun p ↦ pointedEmbed (e := e) p.1.1 '' p.1.2.1
  let baseOpen : Finset baseIdx → Set (PointedUnion X e) :=
    fun F ↦ ⋂ p ∈ F, (pointedEmbed (e := e) p.1.1 '' (p.1.2.1)ᶜ)ᶜ
  let B : Set (Set (PointedUnion X e)) := Set.range awayOpen ∪ Set.range baseOpen
  have hBcount : B.Countable := (Set.countable_range awayOpen).union (Set.countable_range baseOpen)
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).secondCountableTopology
    hBcount
  · rintro U (⟨p, rfl⟩ | ⟨F, rfl⟩)
    · exact isOpen_image_pointedEmbed_of_notMem
        (TopologicalSpace.isOpen_of_mem_countableBasis p.1.2.2) p.2
    · exact isOpen_biInter_finset fun p _ ↦
        isOpen_compl_image_pointedEmbed_compl
          (TopologicalSpace.isOpen_of_mem_countableBasis p.1.2.2) p.2
  · intro p W hpW hWo
    rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, hxe, rfl⟩
    · have hopen_char := (isOpen_pointedUnion_iff_of_compact (U := W)).mp hWo
      have hfin := hopen_char.2 hpW
      have hchoice : ∀ i : I, ∃ U : TopologicalSpace.countableBasis (X i),
          e i ∈ U.1 ∧ U.1 ⊆ pointedEmbed (e := e) i ⁻¹' W := by
        intro i
        have hmem : e i ∈ pointedEmbed (e := e) i ⁻¹' W := by
          simpa only [mem_preimage, pointedEmbed_base] using hpW
        rcases (TopologicalSpace.isBasis_countableBasis (X i)).mem_nhds_iff.mp
            ((hopen_char.1 i).mem_nhds hmem) with ⟨U, hUB, heU, hUW⟩
        exact ⟨⟨U, hUB⟩, heU, hUW⟩
      let fIdx : I → baseIdx := fun i ↦
        ⟨⟨i, Classical.choose (hchoice i)⟩, (Classical.choose_spec (hchoice i)).1⟩
      let F : Finset baseIdx := hfin.toFinset.image fIdx
      refine ⟨baseOpen F, Or.inr ⟨F, rfl⟩, mem_iInter₂.mpr fun q _ ↦ ?_, fun q hq ↦ ?_⟩
      · rintro ⟨y, hy, hyb⟩; rw [pointedEmbed_eq_pointedBase_iff] at hyb; exact hy (hyb ▸ q.2)
      · rcases eq_pointedBase_or_exists_pointedEmbed q with rfl | ⟨i, y, _, rfl⟩
        · exact hpW
        · by_cases hi : i ∈ hfin.toFinset
          · have hqi := mem_iInter₂.mp hq (fIdx i) (Finset.mem_image_of_mem fIdx hi)
            rw [mem_compl_iff, mem_image] at hqi
            exact (Classical.choose_spec (hchoice i)).2 (by_contra fun hyU ↦ hqi ⟨y, hyU, rfl⟩)
          · have huniv : pointedEmbed (e := e) i ⁻¹' W = Set.univ :=
              by_contra fun hne ↦ hi (hfin.mem_toFinset.mpr hne)
            change y ∈ pointedEmbed (e := e) i ⁻¹' W
            rw [huniv]; exact mem_univ y
    · have hopen_sub : IsOpen (pointedEmbed (e := e) j ⁻¹' W ∩ ({e j}ᶜ : Set (X j))) :=
        ((isOpen_pointedUnion_iff.mp hWo).1 j).inter isOpen_compl_singleton
      rcases (TopologicalSpace.isBasis_countableBasis (X j)).mem_nhds_iff.mp
          (hopen_sub.mem_nhds ⟨hpW, hxe⟩) with ⟨U, hUB, hxU, hUW⟩
      let idx : awayIdx := ⟨⟨j, ⟨U, hUB⟩⟩, fun he ↦ (hUW he).2 rfl⟩
      refine ⟨awayOpen idx, Or.inl ⟨idx, rfl⟩, ⟨x, hxU, rfl⟩, ?_⟩
      rintro _ ⟨y, hyU, rfl⟩; exact (hUW hyU).1

/-- `PointedUnion X e` is metrizable whenever `I` is countable and each `X i` is compact and
metrizable. -/
instance instMetrizableSpacePointedUnion [Countable I] [∀ i, CompactSpace (X i)]
    [∀ i, MetrizableSpace (X i)] : MetrizableSpace (PointedUnion X e) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (PointedUnion X e)

end Topology

end PointedUnionSpace

section PointedUnionHomeo

variable {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)] {e : ∀ i, X i}

/-- Fiberwise homeomorphism on `Σ i, X i` induced by a family `f : ∀ i, X i ≃ₜ X i`. -/
def pointedUnionSigmaHomeo (f : ∀ i, X i ≃ₜ X i) : (Σ i, X i) ≃ₜ (Σ i, X i) where
  toEquiv := Equiv.sigmaCongrRight fun i ↦ (f i).toEquiv
  continuous_toFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (f i).continuous
  continuous_invFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (f i).symm.continuous

lemma pointedUnionRel_map_onePointSigma (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i)
    {z₁ z₂ : OnePoint (Σ i, X i)} (h : pointedUnionRel e z₁ z₂) :
    pointedUnionRel e (Homeomorph.onePointCongr (pointedUnionSigmaHomeo f) z₁)
      (Homeomorph.onePointCongr (pointedUnionSigmaHomeo f) z₂) := by
  have hmem : ∀ z ∈ pointedUnionBaseSet e,
      Homeomorph.onePointCongr (pointedUnionSigmaHomeo f) z ∈ pointedUnionBaseSet e := by
    intro z hz; rw [mem_pointedUnionBaseSet_iff] at hz ⊢
    rcases hz with rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, by
        change ((⟨i, f i (e i)⟩ : Σ k, X k) : OnePoint (Σ k, X k)) = _; rw [hf i]⟩
  rcases h with rfl | ⟨h₁, h₂⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hmem z₁ h₁, hmem z₂ h₂⟩

/-- The pointed union homeomorphism $\bigvee_i f_i$ on $\bigvee_i X_i$ induced by a family of
basepoint-preserving homeomorphisms `f i : X i ≃ₜ X i`. -/
def pointedUnionHomeo (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) :
    PointedUnion X e ≃ₜ PointedUnion X e where
  toFun := Quotient.map' (Homeomorph.onePointCongr (pointedUnionSigmaHomeo f))
    (fun _ _ h ↦ pointedUnionRel_map_onePointSigma f hf h)
  invFun := Quotient.map' (Homeomorph.onePointCongr (pointedUnionSigmaHomeo fun i ↦ (f i).symm))
    (fun _ _ h ↦ pointedUnionRel_map_onePointSigma (fun i ↦ (f i).symm)
      (fun i ↦ (f i).symm_apply_eq.mpr (hf i).symm) h)
  left_inv p := by
    rcases Quotient.exists_rep p with ⟨z, rfl⟩
    induction z using OnePoint.rec with
    | infty => rfl
    | coe a => exact congrArg (pointedEmbed a.1) ((f a.1).symm_apply_apply a.2)
  right_inv p := by
    rcases Quotient.exists_rep p with ⟨z, rfl⟩
    induction z using OnePoint.rec with
    | infty => rfl
    | coe a => exact congrArg (pointedEmbed a.1) ((f a.1).apply_symm_apply a.2)
  continuous_toFun := ((continuous_pointedUnionMk e).comp
    (Homeomorph.onePointCongr (pointedUnionSigmaHomeo f)).continuous).quotient_liftOn' _
  continuous_invFun := ((continuous_pointedUnionMk e).comp
    (Homeomorph.onePointCongr
      (pointedUnionSigmaHomeo fun i ↦ (f i).symm)).continuous).quotient_liftOn' _

/-- `pointedUnionHomeo f hf` fixes the basepoint `pointedBase`. -/
@[simp, grind =]
lemma pointedUnionHomeo_base (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) :
    pointedUnionHomeo f hf (pointedBase : PointedUnion X e) = pointedBase :=
  rfl

/-- Action of `pointedUnionHomeo f hf` on an embedded point `pointedEmbed i x`. -/
@[simp, grind =]
lemma pointedUnionHomeo_embed (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) (i : I)
    (x : X i) :
    pointedUnionHomeo f hf (pointedEmbed i x : PointedUnion X e) = pointedEmbed i (f i x) :=
  rfl

/-- `(pointedUnionHomeo f hf).symm` fixes the basepoint `pointedBase`. -/
@[simp, grind =]
lemma pointedUnionHomeo_symm_base (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) :
    (pointedUnionHomeo f hf).symm (pointedBase : PointedUnion X e) = pointedBase :=
  rfl

/-- Action of `(pointedUnionHomeo f hf).symm` on an embedded point `pointedEmbed i x`. -/
@[simp, grind =]
lemma pointedUnionHomeo_symm_embed (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) (i : I)
    (x : X i) :
    (pointedUnionHomeo f hf).symm (pointedEmbed i x : PointedUnion X e) =
      pointedEmbed i ((f i).symm x) :=
  rfl

/-- Iterates of `pointedUnionHomeo f hf` fix `pointedBase`. -/
@[simp]
lemma pointedUnionHomeo_iterate_base (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) (n : ℕ) :
    (pointedUnionHomeo f hf)^[n] (pointedBase : PointedUnion X e) = pointedBase := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Iterates of `pointedUnionHomeo f hf` on `pointedEmbed i x`. -/
@[simp]
lemma pointedUnionHomeo_iterate_embed (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) (n : ℕ)
    (i : I) (x : X i) :
    (pointedUnionHomeo f hf)^[n] (pointedEmbed i x : PointedUnion X e) =
      pointedEmbed i ((f i)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Iterates of `(pointedUnionHomeo f hf).symm` fix `pointedBase`. -/
@[simp]
lemma pointedUnionHomeo_symm_iterate_base (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i)
    (n : ℕ) :
    (pointedUnionHomeo f hf).symm^[n] (pointedBase : PointedUnion X e) = pointedBase := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Iterates of `(pointedUnionHomeo f hf).symm` on `pointedEmbed i x`. -/
@[simp]
lemma pointedUnionHomeo_symm_iterate_embed (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i)
    (n : ℕ) (i : I) (x : X i) :
    (pointedUnionHomeo f hf).symm^[n] (pointedEmbed i x : PointedUnion X e) =
      pointedEmbed i ((f i).symm^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

end PointedUnionHomeo

section PointedUnionProperties

variable {I : Type*} {X : I → Type*}

/-- Inversion commutes with the pointed union construction:
$(\bigvee_i f_i)^{-1} = \bigvee_i (f_i^{-1})$. -/
theorem pointedUnionHomeo_symm [∀ i, TopologicalSpace (X i)] {e : ∀ i, X i}
    (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) :
    (pointedUnionHomeo f hf).symm =
      pointedUnionHomeo (fun i ↦ (f i).symm)
        (fun i ↦ (f i).symm_apply_eq.mpr (hf i).symm) := by
  ext p
  induction p using pointedUnion_ind with
  | base => simp
  | embed i x => simp

/-- If `I` is countable and each `X i` is countable, then `PointedUnion X e` is countable. -/
instance instCountablePointedUnion {e : ∀ i, X i} [Countable I] [∀ i, Countable (X i)] :
    Countable (PointedUnion X e) :=
  have : Countable (OnePoint (Σ i, X i)) := inferInstanceAs (Countable (Option (Σ i, X i)))
  Quotient.countable

/-- Countability of `PointedUnion X e` for a countable family of countable spaces. -/
theorem countable_pointedUnion {e : ∀ i, X i} [Countable I] (hX : ∀ i, Countable (X i)) :
    Countable (PointedUnion X e) :=
  @instCountablePointedUnion I X e _ hX

section DynamicalRelations

variable [∀ i, TopologicalSpace (X i)] {e : ∀ i, X i}
  (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i)

private lemma omegaLimitSet_fixedPt {Y : Type*} [TopologicalSpace Y] [T1Space Y] {g : Y → Y}
    {b : Y} (hb : g b = b) : omegaLimitSet g b = {b} := by
  ext y
  rw [mem_omegaLimitSet_iff_isOpen, mem_singleton_iff]
  refine ⟨fun hy ↦ by_contra fun hyb ↦ ?_, fun hy U _ hbU N ↦ ?_⟩
  · rcases hy ({b}ᶜ) isOpen_compl_singleton hyb 0 with ⟨n, _, hgn⟩
    rw [(Function.IsFixedPt.iterate hb n).eq] at hgn; exact hgn rfl
  · subst hy; exact ⟨N, le_rfl, by rwa [(Function.IsFixedPt.iterate hb N).eq]⟩

/-- The $\omega$-limit set of `pointedBase` under `pointedUnionHomeo f hf` is `{pointedBase}`. -/
theorem omegaLimitSet_pointedUnionHomeo_base [∀ i, T1Space (X i)] :
    omegaLimitSet (pointedUnionHomeo f hf) (pointedBase : PointedUnion X e) = {pointedBase} :=
  omegaLimitSet_fixedPt (pointedUnionHomeo_base f hf)

/-- The $\alpha$-limit set of `pointedBase` under `pointedUnionHomeo f hf` is `{pointedBase}`. -/
theorem alphaLimitSet_pointedUnionHomeo_base [∀ i, T1Space (X i)] :
    alphaLimitSet (pointedUnionHomeo f hf) (pointedBase : PointedUnion X e) = {pointedBase} :=
  omegaLimitSet_fixedPt (pointedUnionHomeo_symm_base f hf)

/-- For every `x : X j`, the $\omega$-limit set of `pointedEmbed j x` under
`pointedUnionHomeo f hf` equals `pointedEmbed j '' omegaLimitSet (f j) x`. -/
theorem omegaLimitSet_pointedUnionHomeo {j : I} [CompactSpace (X j)] [∀ i, T1Space (X i)]
    (x : X j) :
    omegaLimitSet (pointedUnionHomeo f hf) (pointedEmbed j x : PointedUnion X e) =
      pointedEmbed j '' omegaLimitSet (f j) x := by
  ext p
  constructor
  · intro hp
    have hsub : omegaLimitSet (pointedUnionHomeo f hf) (pointedEmbed j x : PointedUnion X e) ⊆
        Set.range (pointedEmbed (e := e) j) := by
      rw [omegaLimitSet_eq_iInter]
      refine iInter_subset_of_subset 0 (closure_minimal ?_ (isClosed_range_pointedEmbed j))
      rintro _ ⟨n, _, rfl⟩; exact ⟨(f j)^[n] x, by simp⟩
    rcases hsub hp with ⟨y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [mem_omegaLimitSet_iff_isOpen] at hp ⊢
    intro V hVo hyV N
    rcases (isEmbedding_pointedEmbed j).isInducing.isOpen_iff.mp hVo with ⟨U, hUo, hUV⟩
    rw [← hUV] at hyV ⊢
    rcases hp U hUo hyV N with ⟨n, hnN, hfn⟩
    rw [pointedUnionHomeo_iterate_embed] at hfn; exact ⟨n, hnN, hfn⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_omegaLimitSet_iff_isOpen] at hy ⊢
    intro U hUo hyU N
    rcases hy (pointedEmbed (e := e) j ⁻¹' U) (hUo.preimage (continuous_pointedEmbed j))
        hyU N with ⟨n, hnN, hfn⟩
    exact ⟨n, hnN, by rwa [pointedUnionHomeo_iterate_embed]⟩

/-- For every `x : X j`, the $\alpha$-limit set of `pointedEmbed j x` under
`pointedUnionHomeo f hf` equals `pointedEmbed j '' alphaLimitSet (f j) x`. -/
theorem alphaLimitSet_pointedUnionHomeo {j : I} [CompactSpace (X j)] [∀ i, T1Space (X i)]
    (x : X j) :
    alphaLimitSet (pointedUnionHomeo f hf) (pointedEmbed j x : PointedUnion X e) =
      pointedEmbed j '' alphaLimitSet (f j) x := by
  rw [alphaLimitSet_def, pointedUnionHomeo_symm, omegaLimitSet_pointedUnionHomeo]; rfl

/-- Pushforward of the wandering relation along `pointedEmbed j`. -/
theorem wandersTo_pointedEmbed {j : I} {x y : X j} (h : WandersTo (f j) x y) :
    WandersTo (pointedUnionHomeo f hf)
      (pointedEmbed j x : PointedUnion X e) (pointedEmbed j y) := by
  intro U V hUo hxU hVo hyV
  rcases h (pointedEmbed (e := e) j ⁻¹' U) (pointedEmbed (e := e) j ⁻¹' V)
    (hUo.preimage (continuous_pointedEmbed j)) hxU
    (hVo.preimage (continuous_pointedEmbed j)) hyV with ⟨z, hzU, k, hk1, hfk⟩
  exact ⟨pointedEmbed j z, hzU, k, hk1, by rwa [pointedUnionHomeo_iterate_embed]⟩

/-- For `x ≠ e j`, the wandering set of `pointedEmbed j x` under `pointedUnionHomeo f hf`
equals `pointedEmbed j '' {y | WandersTo (f j) x y}`. -/
theorem wandersTo_pointedUnionHomeo_of_ne {j : I} [CompactSpace (X j)] [∀ i, T1Space (X i)]
    {x : X j} (hx : x ≠ e j) :
    {p : PointedUnion X e | WandersTo (pointedUnionHomeo f hf) (pointedEmbed j x) p} =
      pointedEmbed j '' {y : X j | WandersTo (f j) x y} := by
  ext p
  constructor
  · intro hp
    have hrange : p ∈ Set.range (pointedEmbed (e := e) j) := by
      by_contra hnot
      have hxmem : (pointedEmbed j x : PointedUnion X e) ∈
          Set.range (pointedEmbed (e := e) j) \ {pointedBase} :=
        ⟨⟨x, rfl⟩, fun h ↦ hx (pointedEmbed_eq_pointedBase_iff.mp h)⟩
      rcases hp _ _ (isOpen_range_pointedEmbed_diff_base j) hxmem
        (isClosed_range_pointedEmbed j).isOpen_compl hnot with ⟨q, ⟨⟨z, rfl⟩, _⟩, k, _, hfk⟩
      rw [pointedUnionHomeo_iterate_embed] at hfk
      exact hfk ⟨(f j)^[k] z, rfl⟩
    rcases hrange with ⟨y, rfl⟩
    refine ⟨y, fun U V hUo hxU hVo hyV ↦ ?_, rfl⟩
    rcases (isEmbedding_pointedEmbed j).isInducing.isOpen_iff.mp hVo with ⟨V', hV'o, hV'⟩
    rw [← hV'] at hyV ⊢
    rcases hp (pointedEmbed (e := e) j '' (U ∩ {e j}ᶜ)) V'
      (isOpen_image_pointedEmbed_of_notMem (hUo.inter isOpen_compl_singleton) (fun h ↦ h.2 rfl))
      ⟨x, ⟨hxU, hx⟩, rfl⟩ hV'o hyV with ⟨_, ⟨z, hzU₁, rfl⟩, k, hk1, hfk⟩
    rw [pointedUnionHomeo_iterate_embed] at hfk
    exact ⟨z, hzU₁.1, k, hk1, hfk⟩
  · rintro ⟨y, hy, rfl⟩; exact wandersTo_pointedEmbed f hf hy

/-- For `x ≠ e j`, `WandersTo (pointedUnionHomeo f hf) (pointedEmbed j x) (pointedEmbed j y)`
holds if and only if `WandersTo (f j) x y`. -/
theorem wandersTo_pointedEmbed_iff_of_ne {j : I} [CompactSpace (X j)] [∀ i, T1Space (X i)]
    {x y : X j} (hx : x ≠ e j) :
    WandersTo (pointedUnionHomeo f hf) (pointedEmbed j x : PointedUnion X e) (pointedEmbed j y) ↔
      WandersTo (f j) x y := by
  refine ⟨fun h ↦ ?_, wandersTo_pointedEmbed f hf⟩
  have hmem : (pointedEmbed j y : PointedUnion X e) ∈
      {p | WandersTo (pointedUnionHomeo f hf) (pointedEmbed j x) p} := h
  rw [wandersTo_pointedUnionHomeo_of_ne f hf hx] at hmem
  rcases hmem with ⟨z, hz, hzy⟩; rw [pointedEmbed_eq_iff] at hzy; rwa [← hzy]

/-- Pushforward of the Conley chain relation along `pointedEmbed j`. -/
theorem chainReaches_pointedEmbed {j : I} {x y : X j} (h : ChainReaches (f j) x y) :
    ChainReaches (pointedUnionHomeo f hf)
      (pointedEmbed j x : PointedUnion X e) (pointedEmbed j y) := by
  intro E hE
  rcases mem_nhdsSet_iff_exists.mp hE with ⟨U, hUo, hdiagU, hUE⟩
  let φ : X j → PointedUnion X e := pointedEmbed j
  have hφ : Continuous φ := continuous_pointedEmbed j
  let E' : Set (X j × X j) := Prod.map φ φ ⁻¹' U
  have hE' : E' ∈ 𝓝ˢ (Set.diagonal (X j)) := by
    refine mem_nhdsSet_iff_exists.mpr ⟨E', hUo.preimage (hφ.prodMap hφ), ?_, Subset.rfl⟩
    rintro ⟨a, b⟩ hab; simp only [Set.mem_diagonal_iff] at hab; subst hab
    exact hdiagU (Set.mem_diagonal _)
  rcases h E' hE' with ⟨n, hn, s, hs0, hsn, hsstep⟩
  refine ⟨n, hn, fun k ↦ φ (s k), by simp [φ, hs0], by simp [φ, hsn], fun i ↦ hUE ?_⟩
  have hstep := hsstep i
  simpa only [E', mem_preimage, Prod.map_apply, φ, pointedUnionHomeo_embed] using hstep

/-- Set inclusion form of `chainReaches_pointedEmbed`. -/
theorem image_chainReaches_subset_pointedUnionHomeo {j : I} (x : X j) :
    pointedEmbed j '' {y : X j | ChainReaches (f j) x y} ⊆
      {p : PointedUnion X e | ChainReaches (pointedUnionHomeo f hf) (pointedEmbed j x) p} := by
  rintro _ ⟨y, hy, rfl⟩; exact chainReaches_pointedEmbed f hf hy

/-- The basepoint `pointedBase` is recurrent for `pointedUnionHomeo f hf`. -/
theorem isRecurrentPt_pointedBase :
    Dynamics.IsRecurrentPt (pointedUnionHomeo f hf) (pointedBase : PointedUnion X e) :=
  Dynamics.uniformlyRecurrentSet_subset_recurrentSet _
    (Dynamics.periodicPts_subset_uniformlyRecurrentSet _ ⟨1, Nat.one_pos,
      pointedUnionHomeo_base f hf⟩)

/-- The basepoint `pointedBase` is nonwandering for `pointedUnionHomeo f hf`. -/
theorem isNonwanderingPt_pointedBase :
    Dynamics.IsNonwanderingPt (pointedUnionHomeo f hf) (pointedBase : PointedUnion X e) :=
  Dynamics.recurrentSet_subset_nonwanderingSet _ (isRecurrentPt_pointedBase f hf)

/-- The basepoint `pointedBase` chain-reaches itself under `pointedUnionHomeo f hf`. -/
theorem chainReaches_self_pointedBase :
    ChainReaches (pointedUnionHomeo f hf) (pointedBase : PointedUnion X e) pointedBase := by
  intro E hE
  refine ⟨1, le_rfl, fun _ ↦ pointedBase, rfl, rfl, fun _ ↦ ?_⟩
  rw [pointedUnionHomeo_base]; exact subset_of_mem_nhdsSet hE (Set.mem_diagonal _)

/-- Forward transfer of pointwise recurrence along `pointedEmbed j`. -/
theorem isRecurrentPt_pointedEmbed {j : I} {x : X j} (hx : Dynamics.IsRecurrentPt (f j) x) :
    Dynamics.IsRecurrentPt (pointedUnionHomeo f hf) (pointedEmbed j x : PointedUnion X e) := by
  rw [isRecurrentPt_iff_mem_omegaLimitSet, mem_omegaLimitSet_iff_isOpen] at hx ⊢
  intro U hUo hxU N
  rcases hx (pointedEmbed (e := e) j ⁻¹' U) (hUo.preimage (continuous_pointedEmbed j))
    hxU N with ⟨n, hnN, hfn⟩
  exact ⟨n, hnN, by rwa [pointedUnionHomeo_iterate_embed]⟩

/-- Equivalence of pointwise recurrence under `pointedEmbed j` in the compact $T_1$ setting. -/
theorem isRecurrentPt_pointedEmbed_iff {j : I} [CompactSpace (X j)] [∀ i, T1Space (X i)]
    (x : X j) :
    Dynamics.IsRecurrentPt (pointedUnionHomeo f hf) (pointedEmbed j x : PointedUnion X e) ↔
      Dynamics.IsRecurrentPt (f j) x := by
  refine ⟨fun hx ↦ ?_, isRecurrentPt_pointedEmbed f hf⟩
  rw [isRecurrentPt_iff_mem_omegaLimitSet, omegaLimitSet_pointedUnionHomeo] at hx
  rcases hx with ⟨y, hy, hyx⟩; rw [pointedEmbed_eq_iff] at hyx; subst hyx; exact hy

/-- Forward transfer of nonwandering points along `pointedEmbed j`. -/
theorem isNonwanderingPt_pointedEmbed {j : I} {x : X j}
    (hx : Dynamics.IsNonwanderingPt (f j) x) :
    Dynamics.IsNonwanderingPt (pointedUnionHomeo f hf) (pointedEmbed j x : PointedUnion X e) :=
  wandersTo_self_iff_mem_nonwanderingSet.mp
    (wandersTo_pointedEmbed f hf (wandersTo_self_iff_mem_nonwanderingSet.mpr hx))

/-- Equivalence of nonwandering points under `pointedEmbed j` in the compact $T_1$ setting. -/
theorem isNonwanderingPt_pointedEmbed_iff {j : I} [CompactSpace (X j)] [∀ i, T1Space (X i)]
    (x : X j) :
    Dynamics.IsNonwanderingPt (pointedUnionHomeo f hf) (pointedEmbed j x : PointedUnion X e) ↔
      Dynamics.IsNonwanderingPt (f j) x := by
  by_cases hx : x = e j
  · subst hx; rw [pointedEmbed_base]
    exact ⟨fun _ ↦ Dynamics.recurrentSet_subset_nonwanderingSet (f j)
        (Dynamics.uniformlyRecurrentSet_subset_recurrentSet (f j)
          (Dynamics.periodicPts_subset_uniformlyRecurrentSet (f j) ⟨1, Nat.one_pos, hf j⟩)),
      fun _ ↦ isNonwanderingPt_pointedBase f hf⟩
  · change (pointedEmbed j x : PointedUnion X e) ∈
        Dynamics.nonwanderingSet (pointedUnionHomeo f hf) ↔
      x ∈ Dynamics.nonwanderingSet (f j)
    rw [← wandersTo_self_iff_mem_nonwanderingSet, ← wandersTo_self_iff_mem_nonwanderingSet,
      wandersTo_pointedEmbed_iff_of_ne f hf hx]

/-- Forward transfer of `ChainReaches x x` along `pointedEmbed j`. -/
theorem chainReaches_self_pointedEmbed {j : I} {x : X j} (hx : ChainReaches (f j) x x) :
    ChainReaches (pointedUnionHomeo f hf)
      (pointedEmbed j x : PointedUnion X e) (pointedEmbed j x) :=
  chainReaches_pointedEmbed f hf hx

/-- Recurrent locus of `pointedUnionHomeo f hf`. -/
theorem recurrentSet_pointedUnionHomeo [∀ i, CompactSpace (X i)] [∀ i, T1Space (X i)] :
    Dynamics.recurrentSet (pointedUnionHomeo f hf) =
      ({pointedBase} : Set (PointedUnion X e)) ∪
        ⋃ i : I, pointedEmbed (e := e) i '' Dynamics.recurrentSet (f i) := by
  ext p
  simp only [Dynamics.mem_recurrentSet_iff, mem_union, mem_singleton_iff, mem_iUnion, mem_image]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, _, rfl⟩
    exacts [Or.inl rfl, Or.inr ⟨j, x, (isRecurrentPt_pointedEmbed_iff f hf x).mp hp, rfl⟩]
  · rintro (rfl | ⟨j, x, hx, rfl⟩)
    exacts [isRecurrentPt_pointedBase f hf, isRecurrentPt_pointedEmbed f hf hx]

/-- Nonwandering locus of `pointedUnionHomeo f hf`. -/
theorem nonwanderingSet_pointedUnionHomeo [∀ i, CompactSpace (X i)] [∀ i, T1Space (X i)] :
    Dynamics.nonwanderingSet (pointedUnionHomeo f hf) =
      ({pointedBase} : Set (PointedUnion X e)) ∪
        ⋃ i : I, pointedEmbed (e := e) i '' Dynamics.nonwanderingSet (f i) := by
  ext p
  simp only [Dynamics.mem_nonwanderingSet_iff, mem_union, mem_singleton_iff, mem_iUnion, mem_image]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, _, rfl⟩
    exacts [Or.inl rfl, Or.inr ⟨j, x, (isNonwanderingPt_pointedEmbed_iff f hf x).mp hp, rfl⟩]
  · rintro (rfl | ⟨j, x, hx, rfl⟩)
    exacts [isNonwanderingPt_pointedBase f hf, isNonwanderingPt_pointedEmbed f hf hx]

end DynamicalRelations

end PointedUnionProperties

section SubspaceAndDepthLoci

variable {I : Type*} {X : I → Type*}

/-- Subspace of `PointedUnion X e` spanned by a family of subsets `A i ⊆ X i`. -/
def pointedUnionSub {e : ∀ i, X i} (A : ∀ i, Set (X i)) : Set (PointedUnion X e) :=
  ({pointedBase} : Set (PointedUnion X e)) ∪ ⋃ i : I, pointedEmbed (e := e) i '' A i

/-- Definitional unfolding of `pointedUnionSub`. -/
lemma pointedUnionSub_def {e : ∀ i, X i} (A : ∀ i, Set (X i)) :
    pointedUnionSub (e := e) A =
      ({pointedBase} : Set (PointedUnion X e)) ∪ ⋃ i : I, pointedEmbed (e := e) i '' A i :=
  rfl

/-- Membership characterization for `pointedUnionSub`. -/
@[simp, grind =]
lemma mem_pointedUnionSub_iff {e : ∀ i, X i} {A : ∀ i, Set (X i)} {p : PointedUnion X e} :
    p ∈ pointedUnionSub A ↔
      p = pointedBase ∨ ∃ (i : I) (x : X i), x ∈ A i ∧ p = pointedEmbed i x := by
  simp only [pointedUnionSub_def, mem_union, mem_singleton_iff, mem_iUnion, mem_image, eq_comm]

/-- `pointedBase` belongs to `pointedUnionSub A` for every family `A`. -/
lemma pointedBase_mem_pointedUnionSub {e : ∀ i, X i} (A : ∀ i, Set (X i)) :
    (pointedBase : PointedUnion X e) ∈ pointedUnionSub A :=
  Or.inl rfl

/-- For `x ∈ A i`, `pointedEmbed i x` belongs to `pointedUnionSub A`. -/
lemma pointedEmbed_mem_pointedUnionSub {e : ∀ i, X i} (A : ∀ i, Set (X i)) {i : I} {x : X i}
    (hx : x ∈ A i) : (pointedEmbed i x : PointedUnion X e) ∈ pointedUnionSub A :=
  Or.inr (mem_iUnion.mpr ⟨i, x, hx, rfl⟩)

variable [∀ i, TopologicalSpace (X i)] {e : ∀ i, X i}

/-- If each `A i` is closed in `X i` and contains `e i`, then `pointedUnionSub A` is closed in
`PointedUnion X e`. -/
theorem isClosed_pointedUnionSub {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i))
    (he : ∀ i, e i ∈ A i) : IsClosed (pointedUnionSub (e := e) A) := by
  rw [← isClosed_pointedUnionMk_preimage, ← isOpen_compl_iff]
  have heq : (pointedUnionMk e ⁻¹' pointedUnionSub (e := e) A)ᶜ =
      ((↑) : (Σ i, X i) → OnePoint (Σ i, X i)) '' {p : Σ i, X i | p.2 ∉ A p.1} := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      simp only [mem_compl_iff, mem_preimage, mem_image, OnePoint.coe_ne_infty, and_false,
        exists_false, iff_false, not_not]
      exact pointedBase_mem_pointedUnionSub A
    | coe a =>
      rcases a with ⟨j, x⟩
      simp only [mem_compl_iff, mem_preimage, mem_pointedUnionSub_iff, mem_image,
        OnePoint.coe_eq_coe, mem_ofPred_eq]
      change ¬ ((pointedEmbed j x : PointedUnion X e) = pointedBase ∨
          ∃ i y, y ∈ A i ∧ pointedEmbed j x = pointedEmbed i y) ↔
        ∃ p : Σ i, X i, p.2 ∉ A p.1 ∧ p = ⟨j, x⟩
      refine ⟨fun h ↦ ⟨⟨j, x⟩, fun hxA ↦ h (Or.inr ⟨j, x, hxA, rfl⟩), rfl⟩, ?_⟩
      rintro ⟨⟨k, y⟩, hy, hsig⟩ (hpb | ⟨i, w, hwA, hpeq⟩)
      · cases hsig; rw [pointedEmbed_eq_pointedBase_iff] at hpb; exact hy (hpb ▸ he j)
      · cases hsig
        by_cases hji : j = i
        · subst hji; rw [pointedEmbed_eq_iff] at hpeq; exact hy (hpeq ▸ hwA)
        · exact hy (((pointedEmbed_eq_pointedEmbed_of_ne hji).mp hpeq).1 ▸ he j)
  rw [heq, OnePoint.isOpen_image_coe, isOpen_sigma_iff]
  exact fun i ↦ (hA i).isOpen_compl

section DepthLoci

variable (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i)

/-- One-step Birkhoff $\omega$-limit locus `blStep (pointedUnionHomeo f hf) Set.univ`. -/
theorem blStep_pointedUnionHomeo [∀ i, CompactSpace (X i)] [∀ i, T1Space (X i)] :
    blStep (pointedUnionHomeo f hf) Set.univ =
      pointedUnionSub (fun i ↦ blStep (f i) Set.univ) := by
  rw [blStep_univ, pointedUnionSub_def]
  refine Subset.antisymm (closure_minimal (iUnion_subset fun p ↦ ?_) ?_) (union_subset ?_
    (iUnion_subset fun j ↦ ?_))
  · rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, _, rfl⟩
    · rw [omegaLimitSet_pointedUnionHomeo_base f hf]; exact subset_union_left
    · rw [omegaLimitSet_pointedUnionHomeo f hf]
      refine subset_union_of_subset_right (subset_iUnion_of_subset j (image_mono ?_)) _
      rw [blStep_univ]
      exact (subset_iUnion (omegaLimitSet (f j)) x).trans subset_closure
  · refine isClosed_pointedUnionSub (fun i ↦ isClosed_blStep (f i) isClosed_univ) fun i ↦ ?_
    rw [blStep_univ]
    exact subset_closure (mem_iUnion.mpr ⟨e i,
      by rw [omegaLimitSet_fixedPt (hf i)]; exact mem_singleton (e i)⟩)
  · refine singleton_subset_iff.mpr (subset_closure (mem_iUnion.mpr ⟨pointedBase, ?_⟩))
    rw [omegaLimitSet_pointedUnionHomeo_base f hf]; exact mem_singleton pointedBase
  · rw [blStep_univ]
    refine (image_closure_subset_closure_image (continuous_pointedEmbed j)).trans (closure_mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    rcases mem_iUnion.mp hy with ⟨x, hyx⟩
    refine mem_iUnion.mpr ⟨pointedEmbed j x, ?_⟩
    rw [omegaLimitSet_pointedUnionHomeo f hf]; exact ⟨y, hyx, rfl⟩

/-- One-step symmetric Birkhoff limit locus `blPMStep (pointedUnionHomeo f hf) Set.univ`. -/
theorem blPMStep_pointedUnionHomeo [∀ i, CompactSpace (X i)] [∀ i, T1Space (X i)] :
    blPMStep (pointedUnionHomeo f hf) Set.univ =
      pointedUnionSub (fun i ↦ blPMStep (f i) Set.univ) := by
  rw [blPMStep_univ, pointedUnionSub_def]
  refine Subset.antisymm (closure_minimal (iUnion_subset fun p ↦ ?_) ?_) (union_subset ?_
    (iUnion_subset fun j ↦ ?_))
  · rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, _, rfl⟩
    · rw [alphaLimitSet_pointedUnionHomeo_base f hf, omegaLimitSet_pointedUnionHomeo_base f hf,
        union_self]
      exact subset_union_left
    · rw [alphaLimitSet_pointedUnionHomeo f hf, omegaLimitSet_pointedUnionHomeo f hf, ← image_union]
      refine subset_union_of_subset_right (subset_iUnion_of_subset j (image_mono ?_)) _
      rw [blPMStep_univ]
      exact (subset_iUnion (fun x ↦ alphaLimitSet (f j) x ∪ omegaLimitSet (f j) x) x).trans
        subset_closure
  · refine isClosed_pointedUnionSub (fun i ↦ isClosed_blPMStep (f i) isClosed_univ) fun i ↦ ?_
    rw [blPMStep_univ]
    exact subset_closure (mem_iUnion.mpr ⟨e i, Or.inr
      (by rw [omegaLimitSet_fixedPt (hf i)]; exact mem_singleton (e i))⟩)
  · refine singleton_subset_iff.mpr (subset_closure (mem_iUnion.mpr ⟨pointedBase, Or.inr ?_⟩))
    rw [omegaLimitSet_pointedUnionHomeo_base f hf]; exact mem_singleton pointedBase
  · rw [blPMStep_univ]
    refine (image_closure_subset_closure_image (continuous_pointedEmbed j)).trans (closure_mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    rcases mem_iUnion.mp hy with ⟨x, hyx⟩
    refine mem_iUnion.mpr ⟨pointedEmbed j x, ?_⟩
    rw [alphaLimitSet_pointedUnionHomeo f hf, omegaLimitSet_pointedUnionHomeo f hf, ← image_union]
    exact ⟨y, hyx, rfl⟩

/-- Birkhoff's center of `pointedUnionHomeo f hf`. -/
theorem xiCenter_pointedUnionHomeo [∀ i, CompactSpace (X i)] [∀ i, T1Space (X i)] :
    xiCenter (pointedUnionHomeo f hf) =
      pointedUnionSub (fun i ↦ xiCenter (f i)) := by
  rw [xiCenter_def, Dynamics.birkhoffCenter_def, recurrentSet_pointedUnionHomeo,
    pointedUnionSub_def]
  refine Subset.antisymm (closure_minimal ?_ ?_) (union_subset
    (singleton_subset_iff.mpr (subset_closure (Or.inl rfl))) (iUnion_subset fun i ↦ ?_))
  · refine union_subset subset_union_left (iUnion_subset fun i ↦ subset_union_of_subset_right
      (subset_iUnion_of_subset i (image_mono (Dynamics.recurrentSet_subset_birkhoffCenter _))) _)
  · refine isClosed_pointedUnionSub (fun i ↦ isClosed_xiCenter (f i)) fun i ↦ ?_
    rw [xiCenter_def]
    exact Dynamics.recurrentSet_subset_birkhoffCenter _
      (Dynamics.uniformlyRecurrentSet_subset_recurrentSet _
        (Dynamics.periodicPts_subset_uniformlyRecurrentSet _ ⟨1, Nat.one_pos, hf i⟩))
  · rw [xiCenter_def, Dynamics.birkhoffCenter_def]
    refine (image_closure_subset_closure_image (continuous_pointedEmbed i)).trans (closure_mono ?_)
    exact subset_union_of_subset_right
      (subset_iUnion (fun k ↦ pointedEmbed (e := e) k '' Dynamics.recurrentSet (f k)) i) _

/-- Reformulation of `recurrentSet_pointedUnionHomeo` via `pointedUnionSub`. -/
theorem recurrentSet_pointedUnionHomeo_eq_pointedUnionSub [∀ i, CompactSpace (X i)]
    [∀ i, T1Space (X i)] :
    Dynamics.recurrentSet (pointedUnionHomeo f hf) =
      pointedUnionSub (fun i ↦ Dynamics.recurrentSet (f i)) :=
  recurrentSet_pointedUnionHomeo f hf

/-- Reformulation of `nonwanderingSet_pointedUnionHomeo` via `pointedUnionSub`. -/
theorem nonwanderingSet_pointedUnionHomeo_eq_pointedUnionSub [∀ i, CompactSpace (X i)]
    [∀ i, T1Space (X i)] :
    Dynamics.nonwanderingSet (pointedUnionHomeo f hf) =
      pointedUnionSub (fun i ↦ Dynamics.nonwanderingSet (f i)) :=
  nonwanderingSet_pointedUnionHomeo f hf

end DepthLoci

section IsolatedAndCantorBendixson

/-- If `x ≠ e j`, then `pointedEmbed j x` is isolated in `PointedUnion X e` if and only if
`x` is isolated in `X j`. -/
theorem isOpen_singleton_pointedEmbed_iff {j : I} {x : X j} (hx : x ≠ e j) :
    IsOpen ({(pointedEmbed j x : PointedUnion X e)} : Set (PointedUnion X e)) ↔
      IsOpen ({x} : Set (X j)) := by
  refine ⟨fun hopen ↦ ?_, fun hopen ↦ ?_⟩
  · have heq : pointedEmbed (e := e) j ⁻¹' {(pointedEmbed j x : PointedUnion X e)} = {x} := by
      ext y; simp only [mem_preimage, mem_singleton_iff, pointedEmbed_eq_iff]
    rw [← heq]; exact hopen.preimage (continuous_pointedEmbed j)
  · have heq : pointedEmbed (e := e) j '' ({x} : Set (X j)) =
        {(pointedEmbed j x : PointedUnion X e)} := by simp
    rw [← heq]; exact isOpen_image_pointedEmbed_of_notMem hopen (fun h ↦ hx h.symm)

/-- For `x ≠ e j`, `pointedEmbed j x` belongs to `cbStep Set.univ` if and only if
`x ∈ cbStep Set.univ`. -/
theorem pointedEmbed_mem_cbStep_univ_iff_of_ne {j : I} {x : X j} (hx : x ≠ e j) :
    (pointedEmbed j x : PointedUnion X e) ∈ cbStep (Set.univ : Set (PointedUnion X e)) ↔
      x ∈ cbStep (Set.univ : Set (X j)) := by
  rw [mem_cbStep_univ_iff_not_isolated, mem_cbStep_univ_iff_not_isolated,
    isOpen_singleton_pointedEmbed_iff hx]

/-- `pointedBase` is isolated in `PointedUnion X e` (assuming each `X i` is compact) if and only
if every `e i` is isolated in `X i` and only finitely many summands `X i` are nontrivial. -/
theorem isOpen_singleton_pointedBase_iff [∀ i, CompactSpace (X i)] :
    IsOpen ({(pointedBase : PointedUnion X e)} : Set (PointedUnion X e)) ↔
      (∀ i : I, IsOpen ({e i} : Set (X i))) ∧ {i : I | Nontrivial (X i)}.Finite := by
  have hpre : ∀ i : I,
      pointedEmbed (e := e) i ⁻¹' {(pointedBase : PointedUnion X e)} = {e i} := by
    intro i; ext x; simp [pointedEmbed_eq_pointedBase_iff]
  have hne_univ : ∀ i : I, ({e i} : Set (X i)) ≠ Set.univ ↔ Nontrivial (X i) := by
    intro i
    rw [ne_eq, Set.eq_univ_iff_forall, not_forall, nontrivial_iff]
    simp only [mem_singleton_iff]
    refine ⟨fun ⟨x, hxe⟩ ↦ ⟨x, e i, hxe⟩, fun ⟨x, y, hxy⟩ ↦ ?_⟩
    by_cases hxe : x = e i
    · exact ⟨y, fun hy ↦ hxy (hxe.trans hy.symm)⟩
    · exact ⟨x, hxe⟩
  rw [isOpen_pointedUnion_iff_of_compact]
  simp_rw [hpre, hne_univ]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h (mem_singleton pointedBase), fun h _ ↦ h⟩

/-- `pointedBase` belongs to `cbStep Set.univ` (assuming each `X i` is compact) if and only if
either some `e i` is non-isolated in `X i` or infinitely many summands `X i` are nontrivial. -/
theorem pointedBase_mem_cbStep_univ_iff [∀ i, CompactSpace (X i)] :
    (pointedBase : PointedUnion X e) ∈ cbStep (Set.univ : Set (PointedUnion X e)) ↔
      (∃ i : I, e i ∈ cbStep (Set.univ : Set (X i))) ∨ {i : I | Nontrivial (X i)}.Infinite := by
  rw [mem_cbStep_univ_iff_not_isolated, isOpen_singleton_pointedBase_iff, not_and_or]
  simp only [Set.Infinite, mem_cbStep_univ_iff_not_isolated, not_forall]

/-- Away from `pointedBase`, `cbStep Set.univ` of `PointedUnion X e` consists of the embedded
points of `cbStep Set.univ` from each summand. -/
theorem cbStep_pointedUnion_sdiff_base :
    cbStep (Set.univ : Set (PointedUnion X e)) \ {pointedBase} =
      (⋃ i : I, pointedEmbed (e := e) i '' cbStep (Set.univ : Set (X i))) \ {pointedBase} := by
  ext p
  rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, hxe, rfl⟩
  · simp
  · have hne : (pointedEmbed j x : PointedUnion X e) ≠ pointedBase :=
      fun h ↦ hxe (pointedEmbed_eq_pointedBase_iff.mp h)
    simp only [Set.mem_sdiff, mem_singleton_iff, hne, not_false_eq_true, and_true,
      pointedEmbed_mem_cbStep_univ_iff_of_ne hxe, mem_iUnion, mem_image]
    refine ⟨fun hx ↦ ⟨j, x, hx, rfl⟩, ?_⟩
    rintro ⟨i, y, hy, hxy⟩
    by_cases hij : j = i
    · subst hij; rw [pointedEmbed_eq_iff] at hxy; rwa [← hxy]
    · exact False.elim (hxe ((pointedEmbed_eq_pointedEmbed_of_ne hij).mp hxy.symm).1)

/-- When infinitely many summands `X i` are nontrivial, `cbStep Set.univ` of `PointedUnion X e`
is `{pointedBase} ∪ ⋃ i, pointedEmbed i '' cbStep Set.univ`. -/
theorem cbStep_pointedUnion_of_infinite_nontrivial [∀ i, CompactSpace (X i)]
    (hinf : {i : I | Nontrivial (X i)}.Infinite) :
    cbStep (Set.univ : Set (PointedUnion X e)) =
      ({pointedBase} : Set (PointedUnion X e)) ∪
        ⋃ i : I, pointedEmbed (e := e) i '' cbStep (Set.univ : Set (X i)) := by
  ext p
  rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, hxe, rfl⟩
  · simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_image,
      pointedBase_mem_cbStep_univ_iff, hinf, or_true, true_or]
  · have hdiff := Set.ext_iff.mp (cbStep_pointedUnion_sdiff_base (e := e)) (pointedEmbed j x)
    simp_all [Set.mem_sdiff, pointedEmbed_eq_pointedBase_iff]

/-- When only finitely many summands `X i` are nontrivial, `cbStep Set.univ` of
`PointedUnion X e` is `⋃ i, pointedEmbed i '' cbStep Set.univ`. -/
theorem cbStep_pointedUnion_of_finite_nontrivial [∀ i, CompactSpace (X i)]
    (hfin : {i : I | Nontrivial (X i)}.Finite) :
    cbStep (Set.univ : Set (PointedUnion X e)) =
      ⋃ i : I, pointedEmbed (e := e) i '' cbStep (Set.univ : Set (X i)) := by
  ext p
  rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, hxe, rfl⟩
  · rw [pointedBase_mem_cbStep_univ_iff]
    have hninf : ¬ {i : I | Nontrivial (X i)}.Infinite := fun h ↦ h hfin
    simp only [hninf, or_false, mem_iUnion, mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, e i, hi, pointedEmbed_base i⟩,
      fun ⟨i, y, hy, hyb⟩ ↦ ⟨i, (pointedEmbed_eq_pointedBase_iff.mp hyb) ▸ hy⟩⟩
  · have hdiff := Set.ext_iff.mp (cbStep_pointedUnion_sdiff_base (e := e)) (pointedEmbed j x)
    simp_all [Set.mem_sdiff, pointedEmbed_eq_pointedBase_iff]

/-- When `I` is infinite and every summand `X i` is nontrivial, `cbStep Set.univ` of
`PointedUnion X e` is `{pointedBase} ∪ ⋃ i, pointedEmbed i '' cbStep Set.univ`. -/
theorem cbStep_pointedUnion_of_forall_nontrivial [Infinite I] [∀ i, CompactSpace (X i)]
    [∀ i, Nontrivial (X i)] :
    cbStep (Set.univ : Set (PointedUnion X e)) =
      ({pointedBase} : Set (PointedUnion X e)) ∪
        ⋃ i : I, pointedEmbed (e := e) i '' cbStep (Set.univ : Set (X i)) := by
  have hinf : {i : I | Nontrivial (X i)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ inferInstance
  exact cbStep_pointedUnion_of_infinite_nontrivial (hinf ▸ Set.infinite_univ)

end IsolatedAndCantorBendixson

section SystemLevelAndTriviality

/-- If every `(X i, f i)` is chain transitive, then `(PointedUnion X e, pointedUnionHomeo f hf)` is
chain transitive. -/
theorem isChainTransitive_pointedUnionHomeo (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i)
    (h : ∀ i : I, IsChainTransitive (f i)) :
    IsChainTransitive (pointedUnionHomeo f hf) := by
  refine isChainTransitive_of_exists_base ⟨pointedBase, fun p ↦ ?_⟩
  induction p using pointedUnion_ind with
  | base => exact ⟨chainReaches_self_pointedBase f hf, chainReaches_self_pointedBase f hf⟩
  | embed i x =>
    exact ⟨by simpa only [pointedEmbed_base] using chainReaches_pointedEmbed f hf (h i x (e i)),
      by simpa only [pointedEmbed_base] using chainReaches_pointedEmbed f hf (h i (e i) x)⟩

/-- If every `(X i, f i)` is central, then `(PointedUnion X e, pointedUnionHomeo f hf)` is
central. -/
theorem isCentral_pointedUnionHomeo (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i)
    (h : ∀ i : I, IsCentral (f i)) :
    IsCentral (pointedUnionHomeo f hf) := by
  intro p
  induction p using pointedUnion_ind with
  | base => exact isNonwanderingPt_pointedBase f hf
  | embed i x => exact isNonwanderingPt_pointedEmbed f hf (h i x)

/-- In the compact $T_1$ setting, `(PointedUnion X e, pointedUnionHomeo f hf)` is central if and
only if every `(X i, f i)` is central. -/
theorem isCentral_pointedUnionHomeo_iff [∀ i, CompactSpace (X i)] [∀ i, T1Space (X i)]
    (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) :
    IsCentral (pointedUnionHomeo f hf) ↔ ∀ i : I, IsCentral (f i) :=
  ⟨fun h i x ↦ (isNonwanderingPt_pointedEmbed_iff f hf x).mp (h (pointedEmbed i x)),
    isCentral_pointedUnionHomeo f hf⟩

omit [∀ i, TopologicalSpace (X i)] in
/-- `PointedUnion X e` is a subsingleton (trivial) if and only if each `X i` is a subsingleton. -/
theorem subsingleton_pointedUnion_iff :
    Subsingleton (PointedUnion X e) ↔ ∀ i : I, Subsingleton (X i) := by
  refine ⟨fun _ i ↦ ⟨fun x y ↦ pointedEmbed_injective (e := e) i
      (Subsingleton.elim (pointedEmbed i x) (pointedEmbed i y))⟩, fun h ↦ ⟨fun p q ↦ ?_⟩⟩
  have hbase : ∀ r : PointedUnion X e, r = pointedBase := fun r ↦ by
    induction r using pointedUnion_ind with
    | base => rfl
    | embed i x => rw [@Subsingleton.elim _ (h i) x (e i), pointedEmbed_base]
  exact (hbase p).trans (hbase q).symm

omit [∀ i, TopologicalSpace (X i)] in
/-- `PointedUnion X e` is nontrivial if and only if some summand `X i` is nontrivial. -/
theorem nontrivial_pointedUnion_iff :
    Nontrivial (PointedUnion X e) ↔ ∃ i : I, Nontrivial (X i) := by
  simp only [← not_subsingleton_iff_nontrivial, subsingleton_pointedUnion_iff, not_forall]

end SystemLevelAndTriviality

section SubspaceHomeomorphism

/-- Invariance of `pointedUnionSub A` under `pointedUnionHomeo f hf` when each `A i` is
`f i`-invariant. -/
theorem image_pointedUnionHomeo_pointedUnionSub (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i)
    {A : ∀ i, Set (X i)} (hfA : ∀ i, f i '' A i = A i) :
    pointedUnionHomeo f hf '' pointedUnionSub A = pointedUnionSub A := by
  ext p
  simp only [mem_image, mem_pointedUnionSub_iff]
  constructor
  · rintro ⟨q, rfl | ⟨i, x, hx, rfl⟩, rfl⟩
    exacts [Or.inl rfl, Or.inr ⟨i, f i x, (hfA i).subset ⟨x, hx, rfl⟩, rfl⟩]
  · rintro (rfl | ⟨i, y, hy, rfl⟩)
    · exact ⟨pointedBase, Or.inl rfl, rfl⟩
    · rcases (hfA i).symm.subset hy with ⟨x, hx, rfl⟩
      exact ⟨pointedEmbed i x, Or.inr ⟨i, x, hx, rfl⟩, rfl⟩

lemma isClosedEmbedding_sigmaVal {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i)) :
    Topology.IsClosedEmbedding
      (Sigma.map id (fun i (x : A i) ↦ (x : X i)) : (Σ i, A i) → Σ i, X i) := by
  let g : (Σ i, A i) → Σ i, X i := Sigma.map id (fun i (x : A i) ↦ (x : X i))
  have hinj : Function.Injective g := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    have hi : i₁ = i₂ := congrArg Sigma.fst h
    subst hi
    have h' : (⟨i₁, x₁.1⟩ : Σ k, X k) = ⟨i₁, x₂.1⟩ := h
    exact congrArg (Sigma.mk i₁) (Subtype.ext (by simpa using h'))
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_sigma fun i ↦ continuous_sigmaMk.comp continuous_subtype_val) hinj fun F hF ↦ ?_
  rw [isClosed_sigma_iff] at hF ⊢
  intro i
  have hpre : (Sigma.mk i : X i → Σ k, X k) ⁻¹' (g '' F) =
      Subtype.val '' ((fun x : A i ↦ (⟨i, x⟩ : Σ k, A k)) ⁻¹' F) := by
    ext x; simp only [mem_preimage, mem_image, g]
    refine ⟨fun ⟨⟨j, y⟩, hyF, hsig⟩ ↦ ?_, fun ⟨y, hyF, hyx⟩ ↦ ⟨⟨i, y⟩, hyF, by
      change (⟨i, y.1⟩ : Σ k, X k) = ⟨i, x⟩; rw [hyx]⟩⟩
    have hj : j = i := congrArg Sigma.fst hsig; subst hj
    have h' : (⟨j, y.1⟩ : Σ k, X k) = ⟨j, x⟩ := hsig
    exact ⟨y, hyF, by simpa using h'⟩
  rw [hpre]
  exact (hA i).isClosedEmbedding_subtypeVal.isClosedMap _ (hF i)

omit [∀ i, TopologicalSpace (X i)] in
/-- Auxiliary ambient map from `PointedUnion (fun i ↦ A i) _` to `PointedUnion X e`. -/
def pointedUnionSubToAmbient {A : ∀ i, Set (X i)} (he : ∀ i, e i ∈ A i) :
    PointedUnion (fun i ↦ A i) (fun i ↦ ⟨e i, he i⟩) → PointedUnion X e :=
  Quotient.lift
    (fun z ↦ pointedUnionMk e
      (OnePoint.map (Sigma.map id (fun i (x : A i) ↦ (x : X i))) z))
    (fun z₁ z₂ h ↦ by
      have hmem : ∀ z ∈ pointedUnionBaseSet (fun i ↦ ⟨e i, he i⟩),
          OnePoint.map (Sigma.map id (fun i (x : A i) ↦ (x : X i))) z ∈
            pointedUnionBaseSet e := by
        intro z hz; rw [mem_pointedUnionBaseSet_iff] at hz ⊢
        rcases hz with rfl | ⟨i, rfl⟩
        exacts [Or.inl rfl, Or.inr ⟨i, rfl⟩]
      rcases h with rfl | ⟨h₁, h₂⟩
      exacts [rfl, Quotient.sound (Or.inr ⟨hmem z₁ h₁, hmem z₂ h₂⟩)])

omit [∀ i, TopologicalSpace (X i)] in
/-- Canonical map from `PointedUnion (fun i ↦ A i) _` to the subtype `pointedUnionSub A`. -/
def pointedUnionSubFun {A : ∀ i, Set (X i)} (he : ∀ i, e i ∈ A i)
    (p : PointedUnion (fun i ↦ A i) (fun i ↦ ⟨e i, he i⟩)) : pointedUnionSub (e := e) A :=
  ⟨pointedUnionSubToAmbient he p, by
    induction p using pointedUnion_ind with
    | base => exact pointedBase_mem_pointedUnionSub A
    | embed i x => exact pointedEmbed_mem_pointedUnionSub A x.2⟩

omit [∀ i, TopologicalSpace (X i)] in
lemma pointedUnionSubFun_bijective {A : ∀ i, Set (X i)} (he : ∀ i, e i ∈ A i) :
    Function.Bijective (pointedUnionSubFun (e := e) he) := by
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hp' : pointedUnionSubToAmbient he p₁ = pointedUnionSubToAmbient he p₂ :=
      congrArg Subtype.val hp
    rcases eq_pointedBase_or_exists_pointedEmbed p₁ with rfl | ⟨i₁, x₁, hx₁, rfl⟩ <;>
      rcases eq_pointedBase_or_exists_pointedEmbed p₂ with rfl | ⟨i₂, x₂, hx₂, rfl⟩
    · rfl
    · change (pointedBase : PointedUnion X e) = pointedEmbed i₂ x₂.1 at hp'
      exact False.elim (hx₂ (Subtype.ext (pointedBase_eq_pointedEmbed_iff.mp hp').symm))
    · change (pointedEmbed i₁ x₁.1 : PointedUnion X e) = pointedBase at hp'
      exact False.elim (hx₁ (Subtype.ext (pointedEmbed_eq_pointedBase_iff.mp hp')))
    · change (pointedEmbed i₁ x₁.1 : PointedUnion X e) = pointedEmbed i₂ x₂.1 at hp'
      by_cases hij : i₁ = i₂
      · subst hij; rw [pointedEmbed_eq_iff] at hp'; rw [Subtype.ext hp']
      · exact False.elim (hx₁ (Subtype.ext ((pointedEmbed_eq_pointedEmbed_of_ne hij).mp hp').1))
  · rw [mem_pointedUnionSub_iff] at hq
    rcases hq with rfl | ⟨i, x, hx, rfl⟩
    exacts [⟨pointedBase, rfl⟩, ⟨pointedEmbed i ⟨x, hx⟩, rfl⟩]

lemma continuous_pointedUnionSubFun {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i))
    (he : ∀ i, e i ∈ A i) : Continuous (pointedUnionSubFun (e := e) he) := by
  refine Continuous.subtype_mk ?_ _
  have hg := isClosedEmbedding_sigmaVal hA
  have htend : Tendsto (Sigma.map id (fun i (x : A i) ↦ (x : X i)) : (Σ i, A i) → Σ i, X i)
      (coclosedCompact (Σ i, A i)) (coclosedCompact (Σ i, X i)) := by
    rw [hasBasis_coclosedCompact.tendsto_right_iff]
    intro K ⟨hKcl, hKcmp⟩
    exact hasBasis_coclosedCompact.mem_iff.mpr
      ⟨_ ⁻¹' K, ⟨hKcl.preimage hg.continuous, hg.isCompact_preimage hKcmp⟩, Subset.rfl⟩
  exact ((continuous_pointedUnionMk e).comp
    (OnePoint.continuous_map hg.continuous htend)).quotient_liftOn' _

/-- Canonical homeomorphism between $\bigvee_i A_i$ and `pointedUnionSub A` when each `A i` is
closed and contains `e i`. -/
noncomputable def pointedUnionSubHomeo [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i)) (he : ∀ i, e i ∈ A i) :
    PointedUnion (fun i ↦ A i) (fun i ↦ ⟨e i, he i⟩) ≃ₜ pointedUnionSub (e := e) A :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (pointedUnionSubFun he) (pointedUnionSubFun_bijective he))
    (continuous_pointedUnionSubFun hA he)

/-- `pointedUnionSubHomeo` maps `pointedBase` to `pointedBase`. -/
@[simp]
lemma pointedUnionSubHomeo_base [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i)) (he : ∀ i, e i ∈ A i) :
    (pointedUnionSubHomeo hA he pointedBase : PointedUnion X e) = pointedBase :=
  rfl

/-- `pointedUnionSubHomeo` maps `pointedEmbed i x` to `pointedEmbed i x.1`. -/
@[simp]
lemma pointedUnionSubHomeo_embed [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i)) (he : ∀ i, e i ∈ A i) (i : I) (x : A i) :
    (pointedUnionSubHomeo hA he (pointedEmbed i x) : PointedUnion X e) = pointedEmbed i x.1 :=
  rfl

/-- Inverse of `pointedUnionSubHomeo` on `pointedBase`. -/
@[simp]
lemma pointedUnionSubHomeo_symm_base [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i)) (he : ∀ i, e i ∈ A i)
    (hb : (pointedBase : PointedUnion X e) ∈ pointedUnionSub A) :
    (pointedUnionSubHomeo hA he).symm ⟨pointedBase, hb⟩ = pointedBase :=
  (pointedUnionSubHomeo hA he).symm_apply_eq.mpr (Subtype.ext rfl)

/-- Inverse of `pointedUnionSubHomeo` on `pointedEmbed i x.1`. -/
@[simp]
lemma pointedUnionSubHomeo_symm_embed [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i)) (he : ∀ i, e i ∈ A i) {i : I} (x : A i)
    (hx : (pointedEmbed i x.1 : PointedUnion X e) ∈ pointedUnionSub A) :
    (pointedUnionSubHomeo hA he).symm ⟨pointedEmbed i x.1, hx⟩ = pointedEmbed i x :=
  (pointedUnionSubHomeo hA he).symm_apply_eq.mpr (Subtype.ext rfl)

/-- Pointwise intertwining of `pointedUnionSubHomeo` with the restricted pointed union
homeomorphism. -/
theorem pointedUnionSubHomeo_restrictHomeo_apply [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) {A : ∀ i, Set (X i)}
    (hA : ∀ i, IsClosed (A i)) (he : ∀ i, e i ∈ A i) (hfA : ∀ i, f i '' A i = A i)
    (p : PointedUnion (fun i ↦ A i) (fun i ↦ ⟨e i, he i⟩)) :
    pointedUnionSubHomeo hA he
        (pointedUnionHomeo (X := fun i ↦ A i) (e := fun i ↦ ⟨e i, he i⟩)
          (fun i ↦ restrictHomeo (f i) (hfA i))
          (fun i ↦ Subtype.ext (by simp [hf i])) p) =
      restrictHomeo (pointedUnionHomeo f hf)
        (image_pointedUnionHomeo_pointedUnionSub f hf hfA)
        (pointedUnionSubHomeo hA he p) := by
  apply Subtype.ext
  induction p using pointedUnion_ind with
  | base => simp
  | embed i x => simp

/-- Conjugation identity identifying the restriction of `pointedUnionHomeo f hf` to
`pointedUnionSub A` with `pointedUnionHomeo` of the restricted homeomorphisms. -/
theorem pointedUnionSubHomeo_conj [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) {A : ∀ i, Set (X i)}
    (hA : ∀ i, IsClosed (A i)) (he : ∀ i, e i ∈ A i) (hfA : ∀ i, f i '' A i = A i) :
    (pointedUnionSubHomeo hA he).symm.trans
        ((pointedUnionHomeo (X := fun i ↦ A i) (e := fun i ↦ ⟨e i, he i⟩)
          (fun i ↦ restrictHomeo (f i) (hfA i))
          (fun i ↦ Subtype.ext (by simp [hf i]))).trans
          (pointedUnionSubHomeo hA he)) =
      restrictHomeo (pointedUnionHomeo f hf)
        (image_pointedUnionHomeo_pointedUnionSub f hf hfA) := by
  ext1 q
  obtain ⟨p, rfl⟩ := (pointedUnionSubHomeo hA he).surjective q
  simpa [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using
    pointedUnionSubHomeo_restrictHomeo_apply f hf hA he hfA p

end SubspaceHomeomorphism

end SubspaceAndDepthLoci

end Papers.arxiv_2606_01499
