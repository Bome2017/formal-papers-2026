module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Effective codescent
   morphisms of Hausdorff topological spaces", arXiv:2607.22395,
   https://arxiv.org/abs/2607.22395. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.Category.TopCat.DisjointOpens
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.Category.TopCat.OpenEmbedding

/-!
# Complete Separability and Pushout Separation Lemmas in `TopCat`

This module formalizes the point-set topological and categorical pushout lemmas in the category
`TopCat` of topological spaces from Dali Zangurashvili, *"Effective codescent morphisms of
Hausdorff topological spaces"* (`arXiv:2607.22395`), under standard Lean axioms:

- **Completely separable subsets**: Two subsets `Y` and `Z` of a topological space `X` are
  completely separable (`AreCompletelySeparable Y Z`) when there exists a continuous map
  `f : C(X, unitInterval)` taking value `0` on `Y` and `1` on `Z`. Complete separability implies
  disjoint closures in arbitrary topological spaces, and is equivalent to disjointness of closures
  in normal spaces via Urysohn's lemma.
- **Open-set description of pushouts in `TopCat`**: In a pushout square `IsPushout p f f' p'` in
  `TopCat`, a subset of the pushout corner is open if and only if its preimages along `p'` and `f'`
  are open. When `p` is injective, `p'` is injective, `f'` is injective off `Set.range p`, every
  subset `W` of the pushout decomposes uniquely as `p' '' X ∪ f' '' Y` with `Y ⊆ (Set.range p)ᶜ`,
  and `p' '' X ∪ f' '' Y` is open if and only if `X` and `p '' (f ⁻¹' X) ∪ Y` are open.
- **Point separation in pushouts along closed embeddings**: Neighborhood separation criteria for
  pairs of points in `Set.range p'` and in `f' '' (Set.range p)ᶜ`, Hausdorffness and closed
  embeddings of pushouts along two closed embeddings, and extension of completely separable or
  disjoint open subsets along closed embeddings into normal spaces.

## Main declarations

- `Papers.arxiv_2607_22395.AreCompletelySeparable`: complete separability of subsets by a
  continuous map into `unitInterval`.
- `Papers.arxiv_2607_22395.AreCompletelySeparable.disjoint_closure`,
  `Papers.arxiv_2607_22395.areCompletelySeparable_of_disjoint_closure`,
  `Papers.arxiv_2607_22395.areCompletelySeparable_iff_disjoint_closure`: disjointness of closures
  of completely separable subsets and the Urysohn converse in normal spaces.
- `Papers.arxiv_2607_22395.isOpen_iff_of_isPushout`,
  `Papers.arxiv_2607_22395.inr_injective_of_isPushout`,
  `Papers.arxiv_2607_22395.injOn_compl_range_of_isPushout`,
  `Papers.arxiv_2607_22395.existsUnique_union_image_of_isPushout`,
  `Papers.arxiv_2607_22395.isOpen_union_image_iff_of_isPushout`: final-topology open-set
  characterizations and unique `A ∪ (E \ B)` subset decomposition for pushouts in `TopCat`.
- `Papers.arxiv_2607_22395.exists_disjoint_isOpen_pushout_inl`,
  `Papers.arxiv_2607_22395.disjoint_nhds_pushout_inl`: separation of `p' a₁` and `p' a₂` in a
  pushout along a closed embedding from compatible separating open sets on `A` and `E`.
- `Papers.arxiv_2607_22395.exists_disjoint_isOpen_of_isPushout_cases`,
  `Papers.arxiv_2607_22395.exists_disjoint_isOpen_of_isPushout_compl_compl`,
  `Papers.arxiv_2607_22395.exists_disjoint_isOpen_of_isPushout_range_compl`,
  `Papers.arxiv_2607_22395.t2Space_of_isPushout_of_inl_separated`: separation of points outside
  `Set.range p'` (and mixed pairs when `B` is compact or `E` is regular).
- `Papers.arxiv_2607_22395.t2Space_of_isPushout_of_isClosedEmbedding`,
  `Papers.arxiv_2607_22395.t2Space_and_isClosedEmbedding_of_isPushout`: Hausdorffness and
  closed-embedding legs of a pushout of Hausdorff spaces along two closed embeddings.
- `Papers.arxiv_2607_22395.ExtendsCompletelySeparableOpens`,
  `Papers.arxiv_2607_22395.ExtendsDisjointOpens`,
  `Papers.arxiv_2607_22395.ExtendsDisjointOpens.extendsCompletelySeparableOpens`,
  `Papers.arxiv_2607_22395.extendsCompletelySeparableOpens_of_normalSpace`: extension of
  completely separable and disjoint open sets along maps, and verification for closed embeddings
  into normal spaces.

## Source correspondence

- `Hausdorff_spaces.tex`, Section 2, line 86:
  `AreCompletelySeparable`.
- `Hausdorff_spaces.tex`, Lemma 2.2 (lines 88–95):
  `AreCompletelySeparable.disjoint_closure`, `areCompletelySeparable_of_disjoint_closure`,
  `areCompletelySeparable_iff_disjoint_closure`.
- `Hausdorff_spaces.tex`, Pushout construction (2.1) (lines 97–116):
  `isOpen_iff_of_isPushout`, `inr_injective_of_isPushout`, `injOn_compl_range_of_isPushout`,
  `existsUnique_union_image_of_isPushout`, `isOpen_union_image_iff_of_isPushout`.
- `Hausdorff_spaces.tex`, Lemma 2.3 (lines 120–127):
  `exists_disjoint_isOpen_pushout_inl`, `disjoint_nhds_pushout_inl`.
- `Hausdorff_spaces.tex`, Lemma 2.4 (lines 129–138):
  `exists_disjoint_isOpen_of_isPushout_compl_compl`,
  `exists_disjoint_isOpen_of_isPushout_range_compl`,
  `exists_disjoint_isOpen_of_isPushout_cases`, `disjoint_nhds_of_isPushout_cases`.
- `Hausdorff_spaces.tex`, Lemma 2.5 (lines 142–150):
  `t2Space_of_isPushout_of_isClosedEmbedding`, `t2Space_and_isClosedEmbedding_of_isPushout`.
- `Hausdorff_spaces.tex`, Theorem 2.6 conditions (ii)–(iii) and
  (iii) ⇒ (ii) (lines 169–171, 188), and Lemma 2.8 (lines 215–223):
  `ExtendsCompletelySeparableOpens`, `ExtendsDisjointOpens`,
  `ExtendsDisjointOpens.extendsCompletelySeparableOpens`,
  `extendsCompletelySeparableOpens_of_extendsDisjointOpens`,
  `extendsCompletelySeparableOpens_of_normalSpace`.

## Formalization Notes

None.
-/

public section

open CategoryTheory Limits Topology

universe u

namespace Papers.arxiv_2607_22395

/-! ### Completely separable subsets -/

section CompletelySeparable

/-- Two subsets `Y` and `Z` of a topological space `X` are *completely separable* if there exists
a continuous map `f : C(X, unitInterval)` taking value `0` on `Y` and `1` on `Z`. -/
@[expose]
def AreCompletelySeparable {X : Type*} [TopologicalSpace X] (Y Z : Set X) : Prop :=
  ∃ f : C(X, unitInterval), (∀ y ∈ Y, f y = 0) ∧ (∀ z ∈ Z, f z = 1)

/-- Definitional unfolding of `AreCompletelySeparable`. -/
theorem areCompletelySeparable_def {X : Type*} [TopologicalSpace X] (Y Z : Set X) :
    AreCompletelySeparable Y Z =
      ∃ f : C(X, unitInterval), (∀ y ∈ Y, f y = 0) ∧ (∀ z ∈ Z, f z = 1) :=
  rfl

/-- Logical characterization of `AreCompletelySeparable`. -/
@[simp, grind =]
theorem areCompletelySeparable_iff {X : Type*} [TopologicalSpace X] (Y Z : Set X) :
    AreCompletelySeparable Y Z ↔
      ∃ f : C(X, unitInterval), (∀ y ∈ Y, f y = 0) ∧ (∀ z ∈ Z, f z = 1) :=
  Iff.rfl

/-- Characterization of `AreCompletelySeparable` via `[0, 1]`-valued real continuous maps. -/
theorem areCompletelySeparable_iff_exists_real {X : Type*} [TopologicalSpace X] (Y Z : Set X) :
    AreCompletelySeparable Y Z ↔
      ∃ f : C(X, ℝ), Set.EqOn f 0 Y ∧ Set.EqOn f 1 Z ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨f, hY, hZ⟩
    exact ⟨⟨fun x ↦ (f x : ℝ), continuous_subtype_val.comp f.continuous⟩,
      fun y hy ↦ by simp [hY y hy], fun z hz ↦ by simp [hZ z hz], fun x ↦ (f x).2⟩
  · rintro ⟨f, hY, hZ, hf⟩
    exact ⟨⟨fun x ↦ ⟨f x, hf x⟩, f.continuous.subtype_mk hf⟩,
      fun y hy ↦ Subtype.ext (hY hy), fun z hz ↦ Subtype.ext (hZ hz)⟩

/-- Complete separability of subsets is symmetric. -/
theorem AreCompletelySeparable.symm {X : Type*} [TopologicalSpace X] {Y Z : Set X}
    (h : AreCompletelySeparable Y Z) : AreCompletelySeparable Z Y := by
  obtain ⟨f, hY, hZ⟩ := h
  refine ⟨ContinuousMap.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ f, ?_, ?_⟩
  · intro z hz
    simp [hZ z hz]
  · intro y hy
    simp [hY y hy]

/-- Complete separability is inherited by subsets. -/
theorem AreCompletelySeparable.mono {X : Type*} [TopologicalSpace X] {Y Y' Z Z' : Set X}
    (hY : Y' ⊆ Y) (hZ : Z' ⊆ Z) (h : AreCompletelySeparable Y Z) :
    AreCompletelySeparable Y' Z' := by
  obtain ⟨f, hfY, hfZ⟩ := h
  exact ⟨f, fun y hy ↦ hfY y (hY hy), fun z hz ↦ hfZ z (hZ hz)⟩

/-- The empty set is completely separable from any subset on the left. -/
theorem areCompletelySeparable_empty_left {X : Type*} [TopologicalSpace X] (Z : Set X) :
    AreCompletelySeparable ∅ Z :=
  ⟨ContinuousMap.const X 1, fun _ hy ↦ False.elim hy, fun _ _ ↦ rfl⟩

/-- Any subset is completely separable from the empty set on the right. -/
theorem areCompletelySeparable_empty_right {X : Type*} [TopologicalSpace X] (Y : Set X) :
    AreCompletelySeparable Y ∅ :=
  ⟨ContinuousMap.const X 0, fun _ _ ↦ rfl, fun _ hz ↦ False.elim hz⟩

/-- Complete separability pulls back along continuous maps. -/
theorem AreCompletelySeparable.preimage {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {Y Z : Set X'} (h : AreCompletelySeparable Y Z) {g : X → X'} (hg : Continuous g) :
    AreCompletelySeparable (g ⁻¹' Y) (g ⁻¹' Z) := by
  obtain ⟨f, hY, hZ⟩ := h
  exact ⟨f.comp ⟨g, hg⟩, fun y hy ↦ hY (g y) hy, fun z hz ↦ hZ (g z) hz⟩

/-- Complete separability passes to closures. -/
theorem AreCompletelySeparable.closure_closure {X : Type*} [TopologicalSpace X] {Y Z : Set X}
    (h : AreCompletelySeparable Y Z) : AreCompletelySeparable (closure Y) (closure Z) := by
  obtain ⟨f, hY, hZ⟩ := h
  have hc₀ : closure Y ⊆ f ⁻¹' {0} :=
    closure_minimal (fun y hy ↦ hY y hy) (isClosed_singleton.preimage f.continuous)
  have hc₁ : closure Z ⊆ f ⁻¹' {1} :=
    closure_minimal (fun z hz ↦ hZ z hz) (isClosed_singleton.preimage f.continuous)
  exact ⟨f, fun y hy ↦ hc₀ hy, fun z hz ↦ hc₁ hz⟩

/-- The closures of completely separable subsets of a topological space are disjoint. -/
theorem AreCompletelySeparable.disjoint_closure {X : Type*} [TopologicalSpace X] {Y Z : Set X}
    (h : AreCompletelySeparable Y Z) : Disjoint (closure Y) (closure Z) := by
  obtain ⟨f, hY, hZ⟩ := h
  have hc₀ : closure Y ⊆ f ⁻¹' {0} :=
    closure_minimal (fun y hy ↦ hY y hy) (isClosed_singleton.preimage f.continuous)
  have hc₁ : closure Z ⊆ f ⁻¹' {1} :=
    closure_minimal (fun z hz ↦ hZ z hz) (isClosed_singleton.preimage f.continuous)
  refine Set.disjoint_left.2 fun x hxY hxZ ↦ ?_
  have h0 : f x = 0 := hc₀ hxY
  have h1 : f x = 1 := hc₁ hxZ
  exact zero_ne_one (h0.symm.trans h1)

/-- Completely separable subsets of a topological space are disjoint. -/
theorem AreCompletelySeparable.disjoint {X : Type*} [TopologicalSpace X] {Y Z : Set X}
    (h : AreCompletelySeparable Y Z) : Disjoint Y Z :=
  h.disjoint_closure.mono subset_closure subset_closure

/-- In a normal space, subsets with disjoint closures are completely separable. -/
theorem areCompletelySeparable_of_disjoint_closure {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {Y Z : Set X} (h : Disjoint (closure Y) (closure Z)) :
    AreCompletelySeparable Y Z := by
  obtain ⟨f, hf₀, hf₁, hfI⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure h
  exact (areCompletelySeparable_iff_exists_real Y Z).2
    ⟨f, hf₀.mono subset_closure, hf₁.mono subset_closure, hfI⟩

/-- In a normal topological space, two subsets are completely separable if and only if their
closures are disjoint. -/
theorem areCompletelySeparable_iff_disjoint_closure {X : Type*} [TopologicalSpace X]
    [NormalSpace X] (Y Z : Set X) :
    AreCompletelySeparable Y Z ↔ Disjoint (closure Y) (closure Z) :=
  ⟨AreCompletelySeparable.disjoint_closure, areCompletelySeparable_of_disjoint_closure⟩

end CompletelySeparable

/-! ### Open-set characterization of pushouts in `TopCat` -/

section PushoutTopology

variable {A B E D : TopCat.{u}} {p : B ⟶ E} {f : B ⟶ A} {f' : E ⟶ D} {p' : A ⟶ D}

/-- A subset `W` of the pushout corner `D` of a pushout square `IsPushout p f f' p'` in `TopCat`
is open if and only if `p' ⁻¹' W` is open in `A` and `f' ⁻¹' W` is open in `E`. -/
theorem isOpen_iff_of_isPushout (sq : IsPushout p f f' p') (W : Set D) :
    IsOpen W ↔ IsOpen (p' ⁻¹' W) ∧ IsOpen (f' ⁻¹' W) := by
  rw [← isClosed_compl_iff, TauCeti.TopCat.isClosed_iff_of_isPushout sq, Set.preimage_compl,
    Set.preimage_compl, isClosed_compl_iff, isClosed_compl_iff, and_comm]

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` with `p` injective, the opposite leg
`p'` is injective. -/
theorem inr_injective_of_isPushout (sq : IsPushout p f f' p') (hp : Function.Injective p) :
    Function.Injective p' :=
  Types.pushoutCocone_inr_injective_of_isColimit ((forget TopCat).map_isPushout sq).isColimit hp

/-- In a pushout square `IsPushout p f f' p'` in `TopCat`, the map `f'` is injective on the
complement of `Set.range p`. -/
theorem injOn_compl_range_of_isPushout (sq : IsPushout p f f' p') :
    Set.InjOn f' (Set.range p)ᶜ :=
  TauCeti.Types.injOn_compl_range_of_isPushout ((forget TopCat).map_isPushout sq.flip)

/-- In a pushout square `IsPushout p f f' p'` in `TopCat`, `Set.range p'` and
`f' '' (Set.range p)ᶜ` are disjoint. -/
theorem disjoint_range_image_compl_of_isPushout (sq : IsPushout p f f' p') :
    Disjoint (Set.range p') (f' '' (Set.range p)ᶜ) := by
  rw [TauCeti.TopCat.image_compl_range_of_isPushout sq.flip]
  exact disjoint_compl_right

/-- In a pushout square `IsPushout p f f' p'` in `TopCat`, `Set.range p'` and
`f' '' (Set.range p)ᶜ` cover the pushout `D`. -/
theorem range_union_image_compl_of_isPushout (sq : IsPushout p f f' p') :
    Set.range p' ∪ f' '' (Set.range p)ᶜ = Set.univ := by
  rw [TauCeti.TopCat.image_compl_range_of_isPushout sq.flip]
  exact Set.union_compl_self _

/-- Every point of the corner `D` of a pushout square `IsPushout p f f' p'` in `TopCat` is either
of the form `p' a` (`a : A`) or of the form `f' e` (`e : E`, `e ∉ Set.range p`). -/
private theorem eq_inr_or_eq_inl_of_isPushout (sq : IsPushout p f f' p') (w : D) :
    (∃ a : A, p' a = w) ∨ ∃ e : E, f' e = w ∧ e ∉ Set.range p :=
  Types.eq_or_eq_of_isPushout' ((forget TopCat).map_isPushout sq.flip) w

/-- Every subset `W` of the corner `D` of a pushout square `IsPushout p f f' p'` in `TopCat`
equals `p' '' (p' ⁻¹' W) ∪ f' '' (f' ⁻¹' W \ Set.range p)`. -/
theorem eq_union_image_of_isPushout (sq : IsPushout p f f' p') (W : Set D) :
    W = p' '' (p' ⁻¹' W) ∪ f' '' (f' ⁻¹' W \ Set.range p) := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) ?_
  · obtain ⟨a, rfl⟩ | ⟨e, rfl, he⟩ := eq_inr_or_eq_inl_of_isPushout sq w
    · exact Or.inl ⟨a, hw, rfl⟩
    · exact Or.inr ⟨e, ⟨hw, he⟩, rfl⟩
  · exact Set.union_subset (Set.image_preimage_subset p' W)
      ((Set.image_mono Set.sdiff_subset).trans (Set.image_preimage_subset f' W))

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` with `p` injective, the preimage under
`p'` of `p' '' X ∪ f' '' Y` (for `Y ⊆ (Set.range p)ᶜ`) is `X`. -/
theorem preimage_inr_union_image_of_isPushout (sq : IsPushout p f f' p')
    (hp : Function.Injective p) (X : Set A) {Y : Set E} (hY : Y ⊆ (Set.range p)ᶜ) :
    p' ⁻¹' (p' '' X ∪ f' '' Y) = X := by
  have hinj : Function.Injective p' := inr_injective_of_isPushout sq hp
  have himg : f' '' Y ⊆ (Set.range p')ᶜ :=
    (Set.image_mono hY).trans (TauCeti.TopCat.image_compl_range_of_isPushout sq.flip).subset
  have hemp : p' ⁻¹' (f' '' Y) = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ha ↦ himg ha ⟨a, rfl⟩
  rw [Set.preimage_union, hinj.preimage_image, hemp, Set.union_empty]

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` with `p` injective, the preimage under
`f'` of `p' '' X ∪ f' '' Y` (for `Y ⊆ (Set.range p)ᶜ`) is `p '' (f ⁻¹' X) ∪ Y`. -/
theorem preimage_inl_union_image_of_isPushout (sq : IsPushout p f f' p')
    (hp : Function.Injective p) (X : Set A) {Y : Set E} (hY : Y ⊆ (Set.range p)ᶜ) :
    f' ⁻¹' (p' '' X ∪ f' '' Y) = p '' (f ⁻¹' X) ∪ Y := by
  have sq' := (forget TopCat).map_isPushout sq
  have hw (b : B) : f' (p b) = p' (f b) := by
    rw [← ConcreteCategory.comp_apply, sq.w, ConcreteCategory.comp_apply]
  have h₁ : f' ⁻¹' (p' '' X) = p '' (f ⁻¹' X) := by
    ext e
    constructor
    · rintro ⟨a, ha, hae⟩
      obtain ⟨b, rfl, rfl⟩ :=
        (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit sq'.isColimit hp e a).1 hae.symm
      exact ⟨b, ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨f b, hb, (hw b).symm⟩
  have hinj := injOn_compl_range_of_isPushout sq
  have himg : f' '' Y ⊆ (Set.range p')ᶜ :=
    (Set.image_mono hY).trans (TauCeti.TopCat.image_compl_range_of_isPushout sq.flip).subset
  have h₂ : f' ⁻¹' (f' '' Y) = Y := by
    refine Set.Subset.antisymm (fun e ⟨y, hy, hye⟩ ↦ ?_) (Set.subset_preimage_image f' Y)
    by_cases he : e ∈ Set.range p
    · obtain ⟨b, rfl⟩ := he
      exact (himg ⟨y, hy, hye⟩ ⟨f b, (hw b).symm⟩).elim
    · exact hinj he (hY hy) hye.symm ▸ hy
  rw [Set.preimage_union, h₁, h₂]

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` with `p` injective, every subset `W` of
`D` can be written uniquely as `p' '' X ∪ f' '' Y` with `X ⊆ A` and `Y ⊆ (Set.range p)ᶜ`. -/
theorem existsUnique_union_image_of_isPushout (sq : IsPushout p f f' p')
    (hp : Function.Injective p) (W : Set D) :
    ∃! XY : Set A × Set E, XY.2 ⊆ (Set.range p)ᶜ ∧ W = p' '' XY.1 ∪ f' '' XY.2 := by
  refine ⟨(p' ⁻¹' W, f' ⁻¹' W \ Set.range p),
    ⟨fun _ h ↦ h.2, eq_union_image_of_isPushout sq W⟩, ?_⟩
  rintro ⟨X, Y⟩ ⟨hY, rfl⟩
  have hX : X = p' ⁻¹' (p' '' X ∪ f' '' Y) :=
    (preimage_inr_union_image_of_isPushout sq hp X hY).symm
  have hY' : Y = f' ⁻¹' (p' '' X ∪ f' '' Y) \ Set.range p := by
    rw [preimage_inl_union_image_of_isPushout sq hp X hY]
    ext e
    constructor
    · intro he
      exact ⟨Or.inr he, hY he⟩
    · rintro ⟨⟨b, _, rfl⟩ | he, hnot⟩
      · exact (hnot ⟨b, rfl⟩).elim
      · exact he
  exact Prod.ext hX hY'

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` with `p` injective, for `X : Set A` and
`Y : Set E` with `Y ⊆ (Set.range p)ᶜ`, the subset `p' '' X ∪ f' '' Y` of `D` is open if and only
if `X` is open in `A` and `p '' (f ⁻¹' X) ∪ Y` is open in `E`. -/
theorem isOpen_union_image_iff_of_isPushout (sq : IsPushout p f f' p')
    (hp : Function.Injective p) {X : Set A} {Y : Set E} (hY : Y ⊆ (Set.range p)ᶜ) :
    IsOpen (p' '' X ∪ f' '' Y) ↔ IsOpen X ∧ IsOpen (p '' (f ⁻¹' X) ∪ Y) := by
  rw [isOpen_iff_of_isPushout sq, preimage_inr_union_image_of_isPushout sq hp X hY,
    preimage_inl_union_image_of_isPushout sq hp X hY]

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` with `p` injective, disjoint pairs
`X₁, X₂ ⊆ A` and `Y₁, Y₂ ⊆ (Set.range p)ᶜ` assemble into disjoint subsets
`p' '' X₁ ∪ f' '' Y₁` and `p' '' X₂ ∪ f' '' Y₂` of `D`. -/
theorem disjoint_union_image_of_isPushout (sq : IsPushout p f f' p') (hp : Function.Injective p)
    {X₁ X₂ : Set A} (hX : Disjoint X₁ X₂) {Y₁ Y₂ : Set E} (hY : Disjoint Y₁ Y₂)
    (hY₁ : Y₁ ⊆ (Set.range p)ᶜ) (hY₂ : Y₂ ⊆ (Set.range p)ᶜ) :
    Disjoint (p' '' X₁ ∪ f' '' Y₁) (p' '' X₂ ∪ f' '' Y₂) := by
  have hinj_p' := inr_injective_of_isPushout sq hp
  have hinj_f' := injOn_compl_range_of_isPushout sq
  have hdisj := disjoint_range_image_compl_of_isPushout sq
  refine Disjoint.union_left ?_ ?_
  · refine Disjoint.union_right (Set.disjoint_image_of_injective hinj_p' hX) ?_
    exact hdisj.mono (Set.image_subset_range p' X₁) (Set.image_mono hY₂)
  · refine Disjoint.union_right ?_ ?_
    · exact hdisj.symm.mono (Set.image_mono hY₁) (Set.image_subset_range p' X₂)
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
      exact Set.disjoint_left.1 hY he₁ (hinj_f' (hY₂ he₂) (hY₁ he₁) heq ▸ he₂)

end PushoutTopology

/-! ### Point separation in pushouts along closed embeddings -/

section PushoutSeparation

variable {A B E D : TopCat.{u}} {p : B ⟶ E} {f : B ⟶ A} {f' : E ⟶ D} {p' : A ⟶ D}

private theorem diff_subset_compl {α : Type*} (s t : Set α) : s \ t ⊆ tᶜ :=
  fun _ h ↦ h.2

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` where `p` is a closed embedding, if
`a₁, a₂ : A` lie in disjoint open subsets `U₁, U₂` of `A` whose `f`-preimages agree with the
`p`-preimages of disjoint open subsets `V₁, V₂` of `E`, then `p' a₁` and `p' a₂` admit disjoint
open neighborhoods in `D`. -/
theorem exists_disjoint_isOpen_pushout_inl (sq : IsPushout p f f' p') (hp : IsClosedEmbedding p)
    {a₁ a₂ : A} {U₁ U₂ : Set A} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (ha₁ : a₁ ∈ U₁)
    (ha₂ : a₂ ∈ U₂) (hU : Disjoint U₁ U₂) {V₁ V₂ : Set E} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hV : Disjoint V₁ V₂) (hpV₁ : p ⁻¹' V₁ = f ⁻¹' U₁) (hpV₂ : p ⁻¹' V₂ = f ⁻¹' U₂) :
    ∃ W₁ W₂ : Set D, IsOpen W₁ ∧ IsOpen W₂ ∧ p' a₁ ∈ W₁ ∧ p' a₂ ∈ W₂ ∧ Disjoint W₁ W₂ := by
  refine ⟨p' '' U₁ ∪ f' '' (V₁ \ Set.range p), p' '' U₂ ∪ f' '' (V₂ \ Set.range p), ?_, ?_,
    Or.inl (Set.mem_image_of_mem p' ha₁), Or.inl (Set.mem_image_of_mem p' ha₂),
    disjoint_union_image_of_isPushout sq hp.injective hU
      (hV.mono Set.sdiff_subset Set.sdiff_subset) (diff_subset_compl _ _)
      (diff_subset_compl _ _)⟩
  · rw [isOpen_union_image_iff_of_isPushout sq hp.injective (diff_subset_compl _ _), ← hpV₁,
      Set.image_preimage_eq_inter_range, Set.inter_union_sdiff]
    exact ⟨hU₁, hV₁⟩
  · rw [isOpen_union_image_iff_of_isPushout sq hp.injective (diff_subset_compl _ _), ← hpV₂,
      Set.image_preimage_eq_inter_range, Set.inter_union_sdiff]
    exact ⟨hU₂, hV₂⟩

/-- Neighborhood-filter form of `exists_disjoint_isOpen_pushout_inl`: `p' a₁` and `p' a₂` have
disjoint neighborhood filters in `D`. -/
theorem disjoint_nhds_pushout_inl (sq : IsPushout p f f' p') (hp : IsClosedEmbedding p)
    {a₁ a₂ : A} {U₁ U₂ : Set A} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (ha₁ : a₁ ∈ U₁)
    (ha₂ : a₂ ∈ U₂) (hU : Disjoint U₁ U₂) {V₁ V₂ : Set E} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hV : Disjoint V₁ V₂) (hpV₁ : p ⁻¹' V₁ = f ⁻¹' U₁) (hpV₂ : p ⁻¹' V₂ = f ⁻¹' U₂) :
    Disjoint (𝓝 (p' a₁)) (𝓝 (p' a₂)) := by
  obtain ⟨W₁, W₂, hW₁, hW₂, ha₁', ha₂', hW⟩ :=
    exists_disjoint_isOpen_pushout_inl sq hp hU₁ hU₂ ha₁ ha₂ hU hV₁ hV₂ hV hpV₁ hpV₂
  exact Filter.disjoint_of_disjoint_of_mem hW (hW₁.mem_nhds ha₁') (hW₂.mem_nhds ha₂')

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` with Hausdorff `E` and closed embedding
`p`, any two distinct points of `f' '' (Set.range p)ᶜ` admit disjoint open neighborhoods in `D`. -/
theorem exists_disjoint_isOpen_of_isPushout_compl_compl [T2Space E] (sq : IsPushout p f f' p')
    (hp : IsClosedEmbedding p) {x₁ x₂ : D} (hne : x₁ ≠ x₂) (hx₁ : x₁ ∈ f' '' (Set.range p)ᶜ)
    (hx₂ : x₂ ∈ f' '' (Set.range p)ᶜ) :
    ∃ W₁ W₂ : Set D, IsOpen W₁ ∧ IsOpen W₂ ∧ x₁ ∈ W₁ ∧ x₂ ∈ W₂ ∧ Disjoint W₁ W₂ := by
  obtain ⟨e₁, he₁, rfl⟩ := hx₁
  obtain ⟨e₂, he₂, rfl⟩ := hx₂
  obtain ⟨V₁, V₂, hV₁, hV₂, heV₁, heV₂, hV⟩ := t2_separation (ne_of_apply_ne f' hne)
  have hopen_compl : IsOpen (Set.range p)ᶜ := hp.isClosed_range.isOpen_compl
  have hinj := injOn_compl_range_of_isPushout sq
  refine ⟨f' '' (V₁ ∩ (Set.range p)ᶜ), f' '' (V₂ ∩ (Set.range p)ᶜ),
    TauCeti.TopCat.isOpen_image_of_isPushout sq.flip (hV₁.inter hopen_compl)
      Set.inter_subset_right,
    TauCeti.TopCat.isOpen_image_of_isPushout sq.flip (hV₂.inter hopen_compl)
      Set.inter_subset_right,
    ⟨e₁, ⟨heV₁, he₁⟩, rfl⟩, ⟨e₂, ⟨heV₂, he₂⟩, rfl⟩, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨y₁, ⟨hyV₁, hyp₁⟩, rfl⟩ ⟨y₂, ⟨hyV₂, hyp₂⟩, hy⟩
  exact Set.disjoint_left.1 hV hyV₁ (hinj hyp₂ hyp₁ hy ▸ hyV₂)

/-- Helper separating `Set.range p` and a point `e ∉ Set.range p` by disjoint open sets in `E`
when `p` is a closed embedding, `E` is Hausdorff, and either `B` is compact or `E` is regular. -/
private theorem exists_disjoint_isOpen_range_point [T2Space E] {p : B ⟶ E}
    (hp : IsClosedEmbedding p) (hBE : CompactSpace B ∨ RegularSpace E) {e : E}
    (he : e ∉ Set.range p) :
    ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ Set.range p ⊆ U ∧ e ∈ V ∧ Disjoint U V := by
  rcases hBE with hB | hE
  · exact (isCompact_range hp.continuous).separation_of_notMem he
  · have hd : Disjoint (𝓝ˢ (Set.range p)) (𝓝 e) := hE.regular hp.isClosed_range he
    obtain ⟨U, ⟨hU, hpU⟩, V, ⟨heV, hV⟩, hUV⟩ :=
      ((hasBasis_nhdsSet (Set.range p)).disjoint_iff (nhds_basis_opens e)).1 hd
    exact ⟨U, V, hU, hV, hpU, heV, hUV⟩

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` with Hausdorff `E` and closed embedding
`p`, if `B` is compact or `E` is regular, then any `x₁ ∈ Set.range p'` and
`x₂ ∈ f' '' (Set.range p)ᶜ` admit disjoint open neighborhoods in `D`. -/
theorem exists_disjoint_isOpen_of_isPushout_range_compl [T2Space E] (sq : IsPushout p f f' p')
    (hp : IsClosedEmbedding p) (hBE : CompactSpace B ∨ RegularSpace E) {x₁ x₂ : D}
    (hx₁ : x₁ ∈ Set.range p') (hx₂ : x₂ ∈ f' '' (Set.range p)ᶜ) :
    ∃ W₁ W₂ : Set D, IsOpen W₁ ∧ IsOpen W₂ ∧ x₁ ∈ W₁ ∧ x₂ ∈ W₂ ∧ Disjoint W₁ W₂ := by
  obtain ⟨e₂, he₂, rfl⟩ := hx₂
  obtain ⟨U, V, hU, hV, hpU, he₂V, hUV⟩ := exists_disjoint_isOpen_range_point hp hBE he₂
  have hVp : V ⊆ (Set.range p)ᶜ := fun _ hxV hxp ↦ Set.disjoint_left.1 hUV (hpU hxp) hxV
  refine ⟨p' '' Set.univ ∪ f' '' (U \ Set.range p), f' '' V, ?_,
    TauCeti.TopCat.isOpen_image_of_isPushout sq.flip hV hVp,
    Set.mem_union_left _ (Set.image_univ.symm ▸ hx₁), ⟨e₂, he₂V, rfl⟩, ?_⟩
  · rw [isOpen_union_image_iff_of_isPushout sq hp.injective (diff_subset_compl _ _)]
    have hU_eq : p '' (f ⁻¹' (Set.univ : Set A)) ∪ (U \ Set.range p) = U := by
      rw [Set.preimage_univ, Set.image_univ, Set.union_sdiff_cancel hpU]
    rw [hU_eq]
    exact ⟨isOpen_univ, hU⟩
  · simpa using disjoint_union_image_of_isPushout sq hp.injective (Set.disjoint_empty Set.univ)
      (hUV.mono_left Set.sdiff_subset) (diff_subset_compl _ _) hVp

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` with Hausdorff `E` and closed embedding
`p`, if `B` is compact or `E` is regular, then distinct points `x₁, x₂ : D` admit disjoint open
neighborhoods whenever either both belong to `f' '' (Set.range p)ᶜ` or `x₁ ∈ Set.range p'` and
`x₂ ∈ f' '' (Set.range p)ᶜ`. -/
theorem exists_disjoint_isOpen_of_isPushout_cases [T2Space E] (sq : IsPushout p f f' p')
    (hp : IsClosedEmbedding p) (hBE : CompactSpace B ∨ RegularSpace E) {x₁ x₂ : D}
    (hne : x₁ ≠ x₂)
    (hx : (x₁ ∈ f' '' (Set.range p)ᶜ ∧ x₂ ∈ f' '' (Set.range p)ᶜ) ∨
      (x₁ ∈ Set.range p' ∧ x₂ ∈ f' '' (Set.range p)ᶜ)) :
    ∃ W₁ W₂ : Set D, IsOpen W₁ ∧ IsOpen W₂ ∧ x₁ ∈ W₁ ∧ x₂ ∈ W₂ ∧ Disjoint W₁ W₂ := by
  rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · exact exists_disjoint_isOpen_of_isPushout_compl_compl sq hp hne hx₁ hx₂
  · exact exists_disjoint_isOpen_of_isPushout_range_compl sq hp hBE hx₁ hx₂

/-- Neighborhood-filter form of `exists_disjoint_isOpen_of_isPushout_cases`: `x₁` and `x₂` have
disjoint neighborhood filters in `D`. -/
theorem disjoint_nhds_of_isPushout_cases [T2Space E] (sq : IsPushout p f f' p')
    (hp : IsClosedEmbedding p) (hBE : CompactSpace B ∨ RegularSpace E) {x₁ x₂ : D}
    (hne : x₁ ≠ x₂)
    (hx : (x₁ ∈ f' '' (Set.range p)ᶜ ∧ x₂ ∈ f' '' (Set.range p)ᶜ) ∨
      (x₁ ∈ Set.range p' ∧ x₂ ∈ f' '' (Set.range p)ᶜ)) :
    Disjoint (𝓝 x₁) (𝓝 x₂) := by
  obtain ⟨W₁, W₂, hW₁, hW₂, hx₁, hx₂, hW⟩ :=
    exists_disjoint_isOpen_of_isPushout_cases sq hp hBE hne hx
  exact Filter.disjoint_of_disjoint_of_mem hW (hW₁.mem_nhds hx₁) (hW₂.mem_nhds hx₂)

/-- If `IsPushout p f f' p'` is a pushout in `TopCat` with Hausdorff `E`, closed embedding `p`,
and `CompactSpace B ∨ RegularSpace E`, and if images `p' a₁` and `p' a₂` of distinct points of `A`
admit disjoint open neighborhoods in `D`, then `D` is Hausdorff. -/
theorem t2Space_of_isPushout_of_inl_separated [T2Space E] (sq : IsPushout p f f' p')
    (hp : IsClosedEmbedding p) (hBE : CompactSpace B ∨ RegularSpace E)
    (hA : ∀ ⦃a₁ a₂ : A⦄, a₁ ≠ a₂ →
      ∃ W₁ W₂ : Set D, IsOpen W₁ ∧ IsOpen W₂ ∧ p' a₁ ∈ W₁ ∧ p' a₂ ∈ W₂ ∧ Disjoint W₁ W₂) :
    T2Space D := by
  refine ⟨fun x₁ x₂ hne ↦ ?_⟩
  obtain ⟨a₁, rfl⟩ | ⟨e₁, rfl, he₁⟩ := eq_inr_or_eq_inl_of_isPushout sq x₁ <;>
    obtain ⟨a₂, rfl⟩ | ⟨e₂, rfl, he₂⟩ := eq_inr_or_eq_inl_of_isPushout sq x₂
  · exact hA (ne_of_apply_ne p' hne)
  · exact exists_disjoint_isOpen_of_isPushout_range_compl sq hp hBE ⟨a₁, rfl⟩ ⟨e₂, he₂, rfl⟩
  · obtain ⟨W₂, W₁, hW₂, hW₁, hx₂, hx₁, hW⟩ :=
      exists_disjoint_isOpen_of_isPushout_range_compl sq hp hBE ⟨a₂, rfl⟩ ⟨e₁, he₁, rfl⟩
    exact ⟨W₁, W₂, hW₁, hW₂, hx₁, hx₂, hW.symm⟩
  · exact exists_disjoint_isOpen_of_isPushout_compl_compl sq hp hne ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩

/-! ### Pushout along two closed embeddings -/

/-- Helper separating any point `x₁ : D` from a point `f' e₂` (`e₂ ∉ Set.range p`) in a pushout
along two closed embeddings `p` and `f` with Hausdorff `E`. -/
private theorem exists_disjoint_isOpen_of_notMem_range_of_isClosedEmbedding [T2Space E]
    (sq : IsPushout p f f' p') (hp : IsClosedEmbedding p) (hf : IsClosedEmbedding f)
    {x₁ : D} {e₂ : E} (he₂ : e₂ ∉ Set.range p) (hne : x₁ ≠ f' e₂) :
    ∃ W₁ W₂ : Set D, IsOpen W₁ ∧ IsOpen W₂ ∧ x₁ ∈ W₁ ∧ f' e₂ ∈ W₂ ∧ Disjoint W₁ W₂ := by
  obtain ⟨a₁, rfl⟩ | ⟨e₁, rfl, he₁⟩ := eq_inr_or_eq_inl_of_isPushout sq x₁
  · by_cases ha₁ : a₁ ∈ Set.range f
    · obtain ⟨b₁, rfl⟩ := ha₁
      have hb_ne : p b₁ ≠ e₂ := fun h ↦ he₂ ⟨b₁, h⟩
      obtain ⟨V₁, V₂, hV₁, hV₂, hbV₁, heV₂, hV⟩ := t2_separation hb_ne
      obtain ⟨U₁, hU₁, hfU₁⟩ :=
        hf.isInducing.isOpen_iff.1 (hV₁.preimage hp.continuous)
      have hV₂' : IsOpen (V₂ ∩ (Set.range p)ᶜ) := hV₂.inter hp.isClosed_range.isOpen_compl
      obtain ⟨W₁, W₂, hW₁, hW₂, hW, _, hfW₂, hpW₁, _⟩ :=
        TauCeti.TopCat.exists_disjoint_isOpen_of_isPushout sq hV₁ hV₂'
          (hV.mono_right Set.inter_subset_left) hU₁ isOpen_empty (Set.disjoint_empty U₁)
          hfU₁.symm (by ext b; simp)
      refine ⟨W₁, W₂, hW₁, hW₂, ?_, ?_, hW⟩
      · rw [← Set.mem_preimage, hpW₁, ← Set.mem_preimage, hfU₁]
        exact hbV₁
      · rw [← Set.mem_preimage, hfW₂]
        exact ⟨heV₂, he₂⟩
    · obtain ⟨W₁, W₂, hW₁, hW₂, hW, _, hfW₂, hpW₁, _⟩ :=
        TauCeti.TopCat.exists_disjoint_isOpen_of_isPushout sq isOpen_empty
          hp.isClosed_range.isOpen_compl (Set.empty_disjoint _) hf.isClosed_range.isOpen_compl
          isOpen_empty (Set.disjoint_empty _) (by ext b; simp) (by ext b; simp)
      refine ⟨W₁, W₂, hW₁, hW₂, ?_, ?_, hW⟩
      · rw [← Set.mem_preimage, hpW₁]
        exact ha₁
      · rw [← Set.mem_preimage, hfW₂]
        exact he₂
  · exact exists_disjoint_isOpen_of_isPushout_compl_compl sq hp hne ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` where `p` and `f` are closed embeddings
and `A` and `E` are Hausdorff (so `B` is automatically Hausdorff), the pushout `D` is Hausdorff. -/
theorem t2Space_of_isPushout_of_isClosedEmbedding [T2Space A] [T2Space E]
    (sq : IsPushout p f f' p') (hp : IsClosedEmbedding p) (hf : IsClosedEmbedding f) :
    T2Space D := by
  refine ⟨fun x₁ x₂ hne ↦ ?_⟩
  obtain ⟨a₁, rfl⟩ | ⟨e₁, rfl, he₁⟩ := eq_inr_or_eq_inl_of_isPushout sq x₁
  · obtain ⟨a₂, rfl⟩ | ⟨e₂, rfl, he₂⟩ := eq_inr_or_eq_inl_of_isPushout sq x₂
    · by_cases ha₁ : a₁ ∈ Set.range f
      · by_cases ha₂ : a₂ ∈ Set.range f
        · obtain ⟨b₁, rfl⟩ := ha₁
          obtain ⟨b₂, rfl⟩ := ha₂
          have ha_ne : f b₁ ≠ f b₂ := ne_of_apply_ne p' hne
          have hb_ne : b₁ ≠ b₂ := ne_of_apply_ne f ha_ne
          obtain ⟨U₁, U₂, hU₁, hU₂, hbU₁, hbU₂, hU⟩ := t2_separation ha_ne
          obtain ⟨V₁, V₂, hV₁, hV₂, hbV₁, hbV₂, hV⟩ := t2_separation (hp.injective.ne hb_ne)
          let X₁ : Set B := f ⁻¹' U₁ ∩ p ⁻¹' V₁
          let X₂ : Set B := f ⁻¹' U₂ ∩ p ⁻¹' V₂
          have hX₁ : IsOpen X₁ := (hU₁.preimage hf.continuous).inter (hV₁.preimage hp.continuous)
          have hX₂ : IsOpen X₂ := (hU₂.preimage hf.continuous).inter (hV₂.preimage hp.continuous)
          obtain ⟨U'₁, hU'₁, hfU'₁⟩ := hf.isInducing.isOpen_iff.1 hX₁
          obtain ⟨U'₂, hU'₂, hfU'₂⟩ := hf.isInducing.isOpen_iff.1 hX₂
          obtain ⟨V'₁, hV'₁, hpV'₁⟩ := hp.isInducing.isOpen_iff.1 hX₁
          obtain ⟨V'₂, hV'₂, hpV'₂⟩ := hp.isInducing.isOpen_iff.1 hX₂
          exact exists_disjoint_isOpen_pushout_inl sq hp (hU₁.inter hU'₁) (hU₂.inter hU'₂)
            ⟨hbU₁, Set.mem_preimage.1 (hfU'₁.symm ▸ ⟨hbU₁, hbV₁⟩)⟩
            ⟨hbU₂, Set.mem_preimage.1 (hfU'₂.symm ▸ ⟨hbU₂, hbV₂⟩)⟩
            (hU.mono Set.inter_subset_left Set.inter_subset_left)
            (hV₁.inter hV'₁) (hV₂.inter hV'₂)
            (hV.mono Set.inter_subset_left Set.inter_subset_left)
            (by
              rw [Set.preimage_inter, hpV'₁, Set.preimage_inter, hfU'₁,
                Set.inter_eq_self_of_subset_right Set.inter_subset_right,
                Set.inter_eq_self_of_subset_right Set.inter_subset_left])
            (by
              rw [Set.preimage_inter, hpV'₂, Set.preimage_inter, hfU'₂,
                Set.inter_eq_self_of_subset_right Set.inter_subset_right,
                Set.inter_eq_self_of_subset_right Set.inter_subset_left])
        · exact exists_disjoint_isOpen_of_notMem_range_of_isClosedEmbedding sq.flip hf hp ha₂ hne
      · obtain ⟨W₂, W₁, hW₂, hW₁, hx₂, hx₁, hW⟩ :=
          exists_disjoint_isOpen_of_notMem_range_of_isClosedEmbedding sq.flip hf hp ha₁ hne.symm
        exact ⟨W₁, W₂, hW₁, hW₂, hx₁, hx₂, hW.symm⟩
    · exact exists_disjoint_isOpen_of_notMem_range_of_isClosedEmbedding sq hp hf he₂ hne
  · obtain ⟨W₂, W₁, hW₂, hW₁, hx₂, hx₁, hW⟩ :=
      exists_disjoint_isOpen_of_notMem_range_of_isClosedEmbedding sq hp hf he₁ hne.symm
    exact ⟨W₁, W₂, hW₁, hW₂, hx₁, hx₂, hW.symm⟩

/-- In a pushout square `IsPushout p f f' p'` in `TopCat` where `p` and `f` are closed embeddings
and `A` and `E` are Hausdorff, the pushout `D` is Hausdorff and both `p'` and `f'` are closed
embeddings. -/
theorem t2Space_and_isClosedEmbedding_of_isPushout [T2Space A] [T2Space E]
    (sq : IsPushout p f f' p') (hp : IsClosedEmbedding p) (hf : IsClosedEmbedding f) :
    T2Space D ∧ IsClosedEmbedding p' ∧ IsClosedEmbedding f' :=
  ⟨t2Space_of_isPushout_of_isClosedEmbedding sq hp hf,
    TauCeti.TopCat.isClosedEmbedding_of_isPushout sq.flip hp,
    TauCeti.TopCat.isClosedEmbedding_of_isPushout sq hf⟩

end PushoutSeparation

/-! ### Extending completely separable and disjoint open sets -/

section OpenExtension

/-- A map `p : B → E` between topological spaces *extends completely separable open sets* if every
pair of completely separable open subsets of `B` is the preimage under `p` of a pair of disjoint
open subsets of `E`. -/
@[expose]
def ExtendsCompletelySeparableOpens {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    (p : B → E) : Prop :=
  ∀ ⦃U₁ U₂ : Set B⦄, IsOpen U₁ → IsOpen U₂ → AreCompletelySeparable U₁ U₂ →
    ∃ V₁ V₂ : Set E, IsOpen V₁ ∧ IsOpen V₂ ∧ Disjoint V₁ V₂ ∧ p ⁻¹' V₁ = U₁ ∧ p ⁻¹' V₂ = U₂

/-- Definitional unfolding of `ExtendsCompletelySeparableOpens`. -/
theorem extendsCompletelySeparableOpens_def {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    (p : B → E) :
    ExtendsCompletelySeparableOpens p =
      ∀ ⦃U₁ U₂ : Set B⦄, IsOpen U₁ → IsOpen U₂ → AreCompletelySeparable U₁ U₂ →
        ∃ V₁ V₂ : Set E, IsOpen V₁ ∧ IsOpen V₂ ∧ Disjoint V₁ V₂ ∧ p ⁻¹' V₁ = U₁ ∧ p ⁻¹' V₂ = U₂ :=
  rfl

/-- Logical characterization of `ExtendsCompletelySeparableOpens`. -/
@[simp, grind =]
theorem extendsCompletelySeparableOpens_iff {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    (p : B → E) :
    ExtendsCompletelySeparableOpens p ↔
      ∀ ⦃U₁ U₂ : Set B⦄, IsOpen U₁ → IsOpen U₂ → AreCompletelySeparable U₁ U₂ →
        ∃ V₁ V₂ : Set E, IsOpen V₁ ∧ IsOpen V₂ ∧ Disjoint V₁ V₂ ∧ p ⁻¹' V₁ = U₁ ∧ p ⁻¹' V₂ = U₂ :=
  Iff.rfl

/-- A map `p : B → E` between topological spaces *extends disjoint open sets* if every pair of
disjoint open subsets of `B` is the preimage under `p` of a pair of disjoint open subsets of `E`. -/
@[expose]
def ExtendsDisjointOpens {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    (p : B → E) : Prop :=
  ∀ ⦃U₁ U₂ : Set B⦄, IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ →
    ∃ V₁ V₂ : Set E, IsOpen V₁ ∧ IsOpen V₂ ∧ Disjoint V₁ V₂ ∧ p ⁻¹' V₁ = U₁ ∧ p ⁻¹' V₂ = U₂

/-- Definitional unfolding of `ExtendsDisjointOpens`. -/
theorem extendsDisjointOpens_def {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    (p : B → E) :
    ExtendsDisjointOpens p =
      ∀ ⦃U₁ U₂ : Set B⦄, IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ →
        ∃ V₁ V₂ : Set E, IsOpen V₁ ∧ IsOpen V₂ ∧ Disjoint V₁ V₂ ∧ p ⁻¹' V₁ = U₁ ∧ p ⁻¹' V₂ = U₂ :=
  rfl

/-- Logical characterization of `ExtendsDisjointOpens`. -/
@[simp, grind =]
theorem extendsDisjointOpens_iff {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    (p : B → E) :
    ExtendsDisjointOpens p ↔
      ∀ ⦃U₁ U₂ : Set B⦄, IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ →
        ∃ V₁ V₂ : Set E, IsOpen V₁ ∧ IsOpen V₂ ∧ Disjoint V₁ V₂ ∧ p ⁻¹' V₁ = U₁ ∧ p ⁻¹' V₂ = U₂ :=
  Iff.rfl

/-- Compatibility between `ExtendsDisjointOpens` on underlying maps and the `TopCat` morphism
property `TauCeti.TopCat.extendsDisjointOpens`. -/
theorem extendsDisjointOpens_topCat_iff {B E : TopCat.{u}} (p : B ⟶ E) :
    ExtendsDisjointOpens p ↔ TauCeti.TopCat.extendsDisjointOpens p :=
  (TauCeti.TopCat.extendsDisjointOpens_iff p).symm

/-- Every map that extends disjoint open subsets also extends completely separable open subsets. -/
theorem ExtendsDisjointOpens.extendsCompletelySeparableOpens {B E : Type*}
    [TopologicalSpace B] [TopologicalSpace E] {p : B → E} (hp : ExtendsDisjointOpens p) :
    ExtendsCompletelySeparableOpens p :=
  fun _ _ hU₁ hU₂ hsep ↦ hp hU₁ hU₂ hsep.disjoint

/-- Every `TopCat` morphism satisfying `TauCeti.TopCat.extendsDisjointOpens` extends completely
separable open subsets. -/
theorem extendsCompletelySeparableOpens_of_extendsDisjointOpens {B E : TopCat.{u}} {p : B ⟶ E}
    (hp : TauCeti.TopCat.extendsDisjointOpens p) :
    ExtendsCompletelySeparableOpens p :=
  ((extendsDisjointOpens_topCat_iff p).2 hp).extendsCompletelySeparableOpens

/-- Any closed embedding into a normal topological space extends completely separable open
subsets. -/
theorem extendsCompletelySeparableOpens_of_normalSpace {B E : Type*}
    [TopologicalSpace B] [TopologicalSpace E] [NormalSpace E] {p : B → E}
    (hp : IsClosedEmbedding p) : ExtendsCompletelySeparableOpens p := by
  intro U₁ U₂ hU₁ hU₂ hsep
  have hc₁ : IsClosed (p '' closure U₁) := hp.isClosedMap _ isClosed_closure
  have hc₂ : IsClosed (p '' closure U₂) := hp.isClosedMap _ isClosed_closure
  have hd : Disjoint (p '' closure U₁) (p '' closure U₂) :=
    Set.disjoint_image_of_injective hp.injective hsep.disjoint_closure
  obtain ⟨V₁, V₂, hV₁, hV₂, hsub₁, hsub₂, hV⟩ := normal_separation hc₁ hc₂ hd
  obtain ⟨V'₁, hV'₁, hpV'₁⟩ := hp.isInducing.isOpen_iff.1 hU₁
  obtain ⟨V'₂, hV'₂, hpV'₂⟩ := hp.isInducing.isOpen_iff.1 hU₂
  refine ⟨V₁ ∩ V'₁, V₂ ∩ V'₂, hV₁.inter hV'₁, hV₂.inter hV'₂,
    hV.mono Set.inter_subset_left Set.inter_subset_left, ?_, ?_⟩
  · rw [Set.preimage_inter, hpV'₁, Set.inter_eq_self_of_subset_right]
    exact subset_closure.trans ((Set.subset_preimage_image p _).trans (Set.preimage_mono hsub₁))
  · rw [Set.preimage_inter, hpV'₂, Set.inter_eq_self_of_subset_right]
    exact subset_closure.trans ((Set.subset_preimage_image p _).trans (Set.preimage_mono hsub₂))

end OpenExtension

end Papers.arxiv_2607_22395
