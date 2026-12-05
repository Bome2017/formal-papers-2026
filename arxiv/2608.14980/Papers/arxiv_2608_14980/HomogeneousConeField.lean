module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lin Niu, Yi Wang, and Yufeng Zhang, "Birkhoff center and recurrent behavior of differentially
positive systems on a homogeneous space", arXiv:2608.14980 (v1), https://arxiv.org/abs/2608.14980.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Manifold.ConalOrder.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Algebra.SMul

/-!
# Homogeneous Cone Fields and Conal Order Relations

This module establishes the homogeneous cone-field invariance predicate and the ordered/unordered
pair and set predicates for conal manifolds inside `Papers.«arxiv-2608.14980»`:

1. **Homogeneous cone fields and order invariance**:
   `IsHomogeneousConeField`, preservation of conal and strictly conal curves under group
   translations (`isConalCurveOn_smul`, `isStrictlyConalCurveOn_smul`), and `G`-equivariance of
   `ConalLe`, `ConalLt`, and `ConalSLe`.
2. **Pairwise and set-level conal order predicates**:
   `AreConalOrdered`, `AreConalUnordered`, `AreStronglyConalOrdered`, `IsConalOrderedSet`,
   `IsStronglyConalOrderedSet`, `IsConalUnorderedSet`, `ArePairwiseStronglyConalOrdered`,
   `ArePairwiseConalUnordered`, and their group-action equivariance.

## Main declarations

* `IsHomogeneousConeField`, `isConalCurveOn_smul`, `isStrictlyConalCurveOn_smul`, `conalLe_smul`,
  `conalLt_smul`, `conalSLe_smul`.
* `AreConalOrdered`, `AreConalUnordered`, `AreStronglyConalOrdered`, `IsConalOrderedSet`,
  `IsStronglyConalOrderedSet`, `IsConalUnorderedSet`, `ArePairwiseStronglyConalOrdered`,
  `ArePairwiseConalUnordered`.

## Source correspondence

* `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`):
  * Subsection 2.1: homogeneous cone field definition, Definition `\ref{conal-curve}`, Proposition
    `\ref{groupkeepsorder}`, and Definition `\ref{def-order}`.
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Manifold Set

/-! ### 1. Homogeneous cone fields and order invariance -/

section HomogeneousConeField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A cone field `C` on a `G`-manifold `M` is *homogeneous* (or *`G`-invariant*) if for every
`g : G` and `x : M`, the differential of left translation by `g` at `x` maps `C.cone x` onto
`C.cone (g • x)`. -/
def IsHomogeneousConeField (G : Type*) [SMul G M] (C : ConeField I M) : Prop :=
  ∀ (g : G) (x : M), mfderiv I I (g • ·) x '' C.cone x = C.cone (g • x)

/-- Definitional unfolding of `IsHomogeneousConeField`. -/
theorem isHomogeneousConeField_def (G : Type*) [SMul G M] (C : ConeField I M) :
    IsHomogeneousConeField G C =
      (∀ (g : G) (x : M), mfderiv I I (g • ·) x '' C.cone x = C.cone (g • x)) := rfl

@[simp, grind =]
theorem isHomogeneousConeField_iff {G : Type*} [SMul G M] {C : ConeField I M} :
    IsHomogeneousConeField G C ↔
      ∀ (g : G) (x : M), mfderiv I I (g • ·) x '' C.cone x = C.cone (g • x) := Iff.rfl

namespace IsHomogeneousConeField

/-- For a homogeneous cone field `C`, the differential of `g • ·` at `x` maps `C.cone x` onto
`C.cone (g • x)`. -/
theorem image_mfderiv_eq {G : Type*} [SMul G M] {C : ConeField I M}
    (hC : IsHomogeneousConeField G C) (g : G) (x : M) :
    mfderiv I I (g • ·) x '' C.cone x = C.cone (g • x) :=
  hC g x

/-- If `C` is homogeneous under `G` and `v ∈ C.cone x`, then `mfderiv I I (g • ·) x v` lies in
`C.cone (g • x)`. -/
theorem mfderiv_mem {G : Type*} [SMul G M] {C : ConeField I M}
    (hC : IsHomogeneousConeField G C) (g : G) {x : M} {v : TangentSpace I x} (hv : v ∈ C.cone x) :
    mfderiv I I (g • ·) x v ∈ C.cone (g • x) := by
  rw [← hC g x]
  exact ⟨v, hv, rfl⟩

section GroupAction

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]

private lemma exists_homeomorph_mfderiv_of_diffeomorph {Φ : M ≃ₘ^1⟮I, I⟯ M}
    {f : M → M} (hf : ⇑Φ = f) (x : M) {y : M} (hy : Φ x = y) :
    ∃ e : TangentSpace I x ≃ₜ TangentSpace I y, ∀ v, e v = mfderiv I I f x v := by
  subst hy; subst hf
  exact ⟨(Φ.mfderivToContinuousLinearEquiv one_ne_zero x).toHomeomorph, fun v ↦
    DFunLike.congr_fun (Φ.mfderivToContinuousLinearEquiv_coe one_ne_zero) v⟩

private lemma exists_homeomorph_mfderiv_smul (g : G) (x : M) :
    ∃ e : TangentSpace I x ≃ₜ TangentSpace I (g • x),
      ∀ v, e v = mfderiv I I (g • ·) x v :=
  exists_homeomorph_mfderiv_of_diffeomorph (Diffeomorph.coe_constSmul (I := I) (n := 1) g) x
    (Diffeomorph.constSmul_apply g x)

/-- For a smooth group action preserving a cone field `C`, `mfderiv I I (g • ·) x v` belongs to
`C.cone (g • x)` if and only if `v ∈ C.cone x`. -/
theorem mfderiv_mem_iff {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) {x : M}
    (v : TangentSpace I x) :
    mfderiv I I (g • ·) x v ∈ C.cone (g • x) ↔ v ∈ C.cone x := by
  obtain ⟨e, he⟩ := exists_homeomorph_mfderiv_smul (I := I) g x
  refine ⟨fun hv ↦ ?_, hC.mfderiv_mem g⟩
  rw [← hC g x] at hv
  rcases hv with ⟨w, hw, hweq⟩
  rwa [← e.injective ((he w).trans (hweq.trans (he v).symm))]

/-- For a smooth group action preserving a cone field `C`, the differential of `g • ·` at `x` maps
`interior (C.cone x)` onto `interior (C.cone (g • x))`. -/
theorem mfderiv_interior_eq {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) (x : M) :
    mfderiv I I (g • ·) x '' interior (C.cone x) = interior (C.cone (g • x)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_mfderiv_smul (I := I) g x
  have him : ∀ s : Set (TangentSpace I x), mfderiv I I (g • ·) x '' s = e '' s := fun s ↦ by
    ext y; simp only [mem_image, he]
  rw [him, e.image_interior, ← him, hC g x]

/-- If `C` is homogeneous under a smooth group action and `v ∈ interior (C.cone x)`, then
`mfderiv I I (g • ·) x v ∈ interior (C.cone (g • x))`. -/
theorem mfderiv_mem_interior {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) {x : M}
    {v : TangentSpace I x} (hv : v ∈ interior (C.cone x)) :
    mfderiv I I (g • ·) x v ∈ interior (C.cone (g • x)) := by
  rw [← hC.mfderiv_interior_eq g x]
  exact ⟨v, hv, rfl⟩

/-- For a smooth group action preserving a cone field `C`, `mfderiv I I (g • ·) x v` belongs to
`interior (C.cone (g • x))` if and only if `v ∈ interior (C.cone x)`. -/
theorem mfderiv_mem_interior_iff {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    {x : M} (v : TangentSpace I x) :
    mfderiv I I (g • ·) x v ∈ interior (C.cone (g • x)) ↔ v ∈ interior (C.cone x) := by
  obtain ⟨e, he⟩ := exists_homeomorph_mfderiv_smul (I := I) g x
  refine ⟨fun hv ↦ ?_, hC.mfderiv_mem_interior g⟩
  rw [← hC.mfderiv_interior_eq g x] at hv
  rcases hv with ⟨w, hw, hweq⟩
  rwa [← e.injective ((he w).trans (hweq.trans (he v).symm))]

end GroupAction

end IsHomogeneousConeField

end HomogeneousConeField

section GroupOrderInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Group translations preserve conal curves for a homogeneous cone field. -/
theorem isConalCurveOn_smul {G : Type*} [SMul G M] [ContMDiffConstSMul I 1 G M]
    {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    {γ : ℝ → M} {a b : ℝ} (hγ : IsConalCurveOn C γ a b) :
    IsConalCurveOn C (fun t ↦ g • γ t) a b :=
  hγ.map (contMDiff_const_smul g) fun _ _ hv ↦ hC.mfderiv_mem g hv

/-- Group translations preserve strictly conal curves for a homogeneous cone field. -/
theorem isStrictlyConalCurveOn_smul {G : Type*} [Group G] [MulAction G M]
    [ContMDiffConstSMul I 1 G M] {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    {γ : ℝ → M} {a b : ℝ} (hγ : IsStrictlyConalCurveOn C γ a b) :
    IsStrictlyConalCurveOn C (fun t ↦ g • γ t) a b :=
  hγ.map (contMDiff_const_smul g) fun _ _ hv ↦ hC.mfderiv_mem_interior g hv

section OrderEquiv

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]

/-- Left translation by `g` preserves `ConalLe` for a homogeneous cone field. -/
theorem conalLe_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) {x y : M}
    (hxy : ConalLe C x y) : ConalLe C (g • x) (g • y) :=
  hxy.map (contMDiff_const_smul g) fun _ _ hv ↦ hC.mfderiv_mem g hv

/-- Left translation by `g` is an order isomorphism for `ConalLe` on a homogeneous cone field. -/
theorem conalLe_smul_iff {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) (x y : M) :
    ConalLe C (g • x) (g • y) ↔ ConalLe C x y :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using conalLe_smul hC g⁻¹ h, fun h ↦ conalLe_smul hC g h⟩

/-- Left translation by `g` preserves `ConalLt` for a homogeneous cone field. -/
theorem conalLt_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) {x y : M}
    (hxy : ConalLt C x y) : ConalLt C (g • x) (g • y) :=
  ⟨conalLe_smul hC g hxy.conalLe, (MulAction.injective g).ne hxy.ne⟩

/-- Left translation by `g` preserves and reflects `ConalLt` on a homogeneous cone field. -/
theorem conalLt_smul_iff {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) (x y : M) :
    ConalLt C (g • x) (g • y) ↔ ConalLt C x y := by
  simp only [conalLt_iff, conalLe_smul_iff hC, ne_eq, (MulAction.injective g).eq_iff]

/-- Left translation by `g` preserves `ConalSLe` for a homogeneous cone field. -/
theorem conalSLe_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) {x y : M}
    (hxy : ConalSLe C x y) : ConalSLe C (g • x) (g • y) :=
  hxy.map (contMDiff_const_smul g) fun _ _ hv ↦ hC.mfderiv_mem_interior g hv

/-- Left translation by `g` preserves and reflects `ConalSLe` on a homogeneous cone field. -/
theorem conalSLe_smul_iff {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) (x y : M) :
    ConalSLe C (g • x) (g • y) ↔ ConalSLe C x y :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using conalSLe_smul hC g⁻¹ h,
    fun h ↦ conalSLe_smul hC g h⟩

end OrderEquiv

end GroupOrderInvariance

/-! ### 2. Pairwise and set-level conal order predicates -/

section OrderSetPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two points `x, y : M` are *ordered* with respect to `C` if `ConalLe C x y` or `ConalLe C y x`.
-/
def AreConalOrdered (C : ConeField I M) (x y : M) : Prop := ConalLe C x y ∨ ConalLe C y x
theorem areConalOrdered_def (C : ConeField I M) (x y : M) :
    AreConalOrdered C x y = (ConalLe C x y ∨ ConalLe C y x) := rfl
@[simp, grind =] theorem areConalOrdered_iff {C : ConeField I M} {x y : M} :
    AreConalOrdered C x y ↔ ConalLe C x y ∨ ConalLe C y x := Iff.rfl

/-- Two points `x, y : M` are *unordered* with respect to `C` if neither `ConalLe C x y` nor
`ConalLe C y x` holds. -/
def AreConalUnordered (C : ConeField I M) (x y : M) : Prop := ¬ ConalLe C x y ∧ ¬ ConalLe C y x
theorem areConalUnordered_def (C : ConeField I M) (x y : M) :
    AreConalUnordered C x y = (¬ ConalLe C x y ∧ ¬ ConalLe C y x) := rfl
@[simp, grind =] theorem areConalUnordered_iff {C : ConeField I M} {x y : M} :
    AreConalUnordered C x y ↔ ¬ ConalLe C x y ∧ ¬ ConalLe C y x := Iff.rfl

/-- Two points `x, y : M` are *strongly ordered* with respect to `C` if `ConalSLe C x y` or
`ConalSLe C y x`. -/
def AreStronglyConalOrdered (C : ConeField I M) (x y : M) : Prop := ConalSLe C x y ∨ ConalSLe C y x
theorem areStronglyConalOrdered_def (C : ConeField I M) (x y : M) :
    AreStronglyConalOrdered C x y = (ConalSLe C x y ∨ ConalSLe C y x) := rfl
@[simp, grind =] theorem areStronglyConalOrdered_iff {C : ConeField I M} {x y : M} :
    AreStronglyConalOrdered C x y ↔ ConalSLe C x y ∨ ConalSLe C y x := Iff.rfl

/-- Symmetry of `AreConalOrdered`. -/
theorem AreConalOrdered.symm {C : ConeField I M} {x y : M} (h : AreConalOrdered C x y) :
    AreConalOrdered C y x := Or.symm h
/-- Symmetry of `AreConalUnordered`. -/
theorem AreConalUnordered.symm {C : ConeField I M} {x y : M} (h : AreConalUnordered C x y) :
    AreConalUnordered C y x := ⟨h.2, h.1⟩
/-- Symmetry of `AreStronglyConalOrdered`. -/
theorem AreStronglyConalOrdered.symm {C : ConeField I M} {x y : M}
    (h : AreStronglyConalOrdered C x y) : AreStronglyConalOrdered C y x := Or.symm h
/-- Equivalence between `AreConalUnordered C x y` and `¬ AreConalOrdered C x y`. -/
theorem areConalUnordered_iff_not_areConalOrdered {C : ConeField I M} {x y : M} :
    AreConalUnordered C x y ↔ ¬ AreConalOrdered C x y := by simp [not_or]
/-- Strong conal ordering implies conal ordering. -/
theorem AreStronglyConalOrdered.areConalOrdered {C : ConeField I M} {x y : M}
    (h : AreStronglyConalOrdered C x y) : AreConalOrdered C x y :=
  h.imp ConalSLe.conalLe ConalSLe.conalLe

/-- A subset `U ⊆ M` is *ordered* if any two distinct points `x, y ∈ U` are conal ordered. -/
def IsConalOrderedSet (C : ConeField I M) (U : Set M) : Prop :=
  ∀ ⦃x y : M⦄, x ∈ U → y ∈ U → x ≠ y → AreConalOrdered C x y
theorem isConalOrderedSet_def (C : ConeField I M) (U : Set M) :
    IsConalOrderedSet C U = (∀ ⦃x y : M⦄, x ∈ U → y ∈ U → x ≠ y → AreConalOrdered C x y) := rfl
@[simp, grind =] theorem isConalOrderedSet_iff {C : ConeField I M} {U : Set M} :
    IsConalOrderedSet C U ↔
      ∀ ⦃x y : M⦄, x ∈ U → y ∈ U → x ≠ y → ConalLe C x y ∨ ConalLe C y x := Iff.rfl

/-- A subset `U ⊆ M` is *strongly ordered* if any two distinct points `x, y ∈ U` are strongly
conal ordered. -/
def IsStronglyConalOrderedSet (C : ConeField I M) (U : Set M) : Prop :=
  ∀ ⦃x y : M⦄, x ∈ U → y ∈ U → x ≠ y → AreStronglyConalOrdered C x y
theorem isStronglyConalOrderedSet_def (C : ConeField I M) (U : Set M) :
    IsStronglyConalOrderedSet C U =
      (∀ ⦃x y : M⦄, x ∈ U → y ∈ U → x ≠ y → AreStronglyConalOrdered C x y) := rfl
@[simp, grind =] theorem isStronglyConalOrderedSet_iff {C : ConeField I M} {U : Set M} :
    IsStronglyConalOrderedSet C U ↔
      ∀ ⦃x y : M⦄, x ∈ U → y ∈ U → x ≠ y → ConalSLe C x y ∨ ConalSLe C y x := Iff.rfl

/-- A subset `U ⊆ M` is *unordered* if any two distinct points `x, y ∈ U` are conal unordered. -/
def IsConalUnorderedSet (C : ConeField I M) (U : Set M) : Prop :=
  ∀ ⦃x y : M⦄, x ∈ U → y ∈ U → x ≠ y → AreConalUnordered C x y
theorem isConalUnorderedSet_def (C : ConeField I M) (U : Set M) :
    IsConalUnorderedSet C U =
      (∀ ⦃x y : M⦄, x ∈ U → y ∈ U → x ≠ y → AreConalUnordered C x y) := rfl
@[simp, grind =] theorem isConalUnorderedSet_iff {C : ConeField I M} {U : Set M} :
    IsConalUnorderedSet C U ↔
      ∀ ⦃x y : M⦄, x ∈ U → y ∈ U → x ≠ y → ¬ ConalLe C x y ∧ ¬ ConalLe C y x := Iff.rfl

/-- Two subsets `U, V ⊆ M` are *pairwise strongly ordered* if any two distinct points `x ∈ U` and
`y ∈ V` are strongly conal ordered. -/
def ArePairwiseStronglyConalOrdered (C : ConeField I M) (U V : Set M) : Prop :=
  ∀ ⦃x y : M⦄, x ∈ U → y ∈ V → x ≠ y → AreStronglyConalOrdered C x y
theorem arePairwiseStronglyConalOrdered_def (C : ConeField I M) (U V : Set M) :
    ArePairwiseStronglyConalOrdered C U V =
      (∀ ⦃x y : M⦄, x ∈ U → y ∈ V → x ≠ y → AreStronglyConalOrdered C x y) := rfl
@[simp, grind =] theorem arePairwiseStronglyConalOrdered_iff {C : ConeField I M} {U V : Set M} :
    ArePairwiseStronglyConalOrdered C U V ↔
      ∀ ⦃x y : M⦄, x ∈ U → y ∈ V → x ≠ y → ConalSLe C x y ∨ ConalSLe C y x := Iff.rfl

/-- Two subsets `U, V ⊆ M` are *pairwise unordered* if any two distinct points `x ∈ U` and
`y ∈ V` are conal unordered. -/
def ArePairwiseConalUnordered (C : ConeField I M) (U V : Set M) : Prop :=
  ∀ ⦃x y : M⦄, x ∈ U → y ∈ V → x ≠ y → AreConalUnordered C x y
theorem arePairwiseConalUnordered_def (C : ConeField I M) (U V : Set M) :
    ArePairwiseConalUnordered C U V =
      (∀ ⦃x y : M⦄, x ∈ U → y ∈ V → x ≠ y → AreConalUnordered C x y) := rfl
@[simp, grind =] theorem arePairwiseConalUnordered_iff {C : ConeField I M} {U V : Set M} :
    ArePairwiseConalUnordered C U V ↔
      ∀ ⦃x y : M⦄, x ∈ U → y ∈ V → x ≠ y → ¬ ConalLe C x y ∧ ¬ ConalLe C y x := Iff.rfl

theorem isStronglyConalOrderedSet_iff_pairwise {C : ConeField I M} {U : Set M} :
    IsStronglyConalOrderedSet C U ↔ ArePairwiseStronglyConalOrdered C U U := Iff.rfl
theorem isConalUnorderedSet_iff_pairwise {C : ConeField I M} {U : Set M} :
    IsConalUnorderedSet C U ↔ ArePairwiseConalUnordered C U U := Iff.rfl

/-- Every strongly conal ordered set is conal ordered. -/
theorem IsStronglyConalOrderedSet.isConalOrderedSet {C : ConeField I M} {U : Set M}
    (hU : IsStronglyConalOrderedSet C U) : IsConalOrderedSet C U :=
  fun _ _ hx hy hne ↦ (hU hx hy hne).areConalOrdered
/-- For a pointed solid cone field, any two points (including `x = y`) of an ordered set are
ordered. -/
theorem IsConalOrderedSet.forall {C : ConeField I M} (hC : C.IsPointedSolid) {U : Set M}
    (hU : IsConalOrderedSet C U) {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    AreConalOrdered C x y := by
  rcases eq_or_ne x y with rfl | hne
  · exact Or.inl (conalLe_refl hC x)
  · exact hU hx hy hne
/-- A nontrivial unordered set cannot be strongly ordered. -/
theorem IsConalUnorderedSet.not_isStronglyConalOrderedSet {C : ConeField I M} {U : Set M}
    (hU : IsConalUnorderedSet C U) (hnt : U.Nontrivial) :
    ¬ IsStronglyConalOrderedSet C U := by
  intro hstr
  obtain ⟨x, hx, y, hy, hne⟩ := hnt
  rcases hstr hx hy hne with hxy | hyx
  · exact (hU hx hy hne).1 hxy.conalLe
  · exact (hU hx hy hne).2 hyx.conalLe
/-- Subset monotonicity of `IsConalOrderedSet`. -/
theorem IsConalOrderedSet.mono {C : ConeField I M} {U V : Set M} (hV : IsConalOrderedSet C V)
    (hUV : U ⊆ V) : IsConalOrderedSet C U := fun _ _ hx hy hne ↦ hV (hUV hx) (hUV hy) hne
/-- Subset monotonicity of `IsStronglyConalOrderedSet`. -/
theorem IsStronglyConalOrderedSet.mono {C : ConeField I M} {U V : Set M}
    (hV : IsStronglyConalOrderedSet C V) (hUV : U ⊆ V) : IsStronglyConalOrderedSet C U :=
  fun _ _ hx hy hne ↦ hV (hUV hx) (hUV hy) hne
/-- Subset monotonicity of `IsConalUnorderedSet`. -/
theorem IsConalUnorderedSet.mono {C : ConeField I M} {U V : Set M}
    (hV : IsConalUnorderedSet C V) (hUV : U ⊆ V) : IsConalUnorderedSet C U :=
  fun _ _ hx hy hne ↦ hV (hUV hx) (hUV hy) hne

section GroupActionOrderSets

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]

/-- Left translation preserves pairwise conal ordering. -/
theorem AreConalOrdered.smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) {x y : M}
    (h : AreConalOrdered C x y) : AreConalOrdered C (g • x) (g • y) :=
  h.imp (fun hxy ↦ conalLe_smul hC g hxy) (fun hyx ↦ conalLe_smul hC g hyx)

theorem areConalOrdered_smul_iff {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    (x y : M) :
    AreConalOrdered C (g • x) (g • y) ↔ AreConalOrdered C x y := by
  simp only [areConalOrdered_iff, conalLe_smul_iff hC]

/-- Left translation preserves pairwise conal unordering. -/
theorem AreConalUnordered.smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    {x y : M} (h : AreConalUnordered C x y) : AreConalUnordered C (g • x) (g • y) :=
  ⟨fun hxy ↦ h.1 ((conalLe_smul_iff hC g x y).mp hxy),
    fun hyx ↦ h.2 ((conalLe_smul_iff hC g y x).mp hyx)⟩

theorem areConalUnordered_smul_iff {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    (x y : M) : AreConalUnordered C (g • x) (g • y) ↔ AreConalUnordered C x y := by
  simp only [areConalUnordered_iff, conalLe_smul_iff hC]

/-- Left translation preserves pairwise strong conal ordering. -/
theorem AreStronglyConalOrdered.smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    {x y : M} (h : AreStronglyConalOrdered C x y) :
    AreStronglyConalOrdered C (g • x) (g • y) :=
  h.imp (fun hxy ↦ conalSLe_smul hC g hxy) (fun hyx ↦ conalSLe_smul hC g hyx)

theorem areStronglyConalOrdered_smul_iff {C : ConeField I M} (hC : IsHomogeneousConeField G C)
    (g : G) (x y : M) :
    AreStronglyConalOrdered C (g • x) (g • y) ↔ AreStronglyConalOrdered C x y := by
  simp only [areStronglyConalOrdered_iff, conalSLe_smul_iff hC]

/-- Left translation maps an ordered set to an ordered set. -/
theorem IsConalOrderedSet.smul_image {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    {U : Set M} (hU : IsConalOrderedSet C U) : IsConalOrderedSet C ((g • ·) '' U) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne
  exact (hU hx hy (fun h ↦ hne (congrArg (g • ·) h))).smul hC g

/-- Left translation maps a strongly ordered set to a strongly ordered set. -/
theorem IsStronglyConalOrderedSet.smul_image {C : ConeField I M} (hC : IsHomogeneousConeField G C)
    (g : G) {U : Set M} (hU : IsStronglyConalOrderedSet C U) :
    IsStronglyConalOrderedSet C ((g • ·) '' U) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne
  exact (hU hx hy (fun h ↦ hne (congrArg (g • ·) h))).smul hC g

/-- Left translation maps an unordered set to an unordered set. -/
theorem IsConalUnorderedSet.smul_image {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    {U : Set M} (hU : IsConalUnorderedSet C U) : IsConalUnorderedSet C ((g • ·) '' U) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne
  exact (hU hx hy (fun h ↦ hne (congrArg (g • ·) h))).smul hC g

end GroupActionOrderSets

end OrderSetPredicates

end Papers.arxiv_2608_14980

end
