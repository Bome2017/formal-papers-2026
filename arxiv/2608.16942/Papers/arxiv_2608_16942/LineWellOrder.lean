module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "On the Cauchy-Hamel
   Continuity of Real Functions", arXiv:2608.16942v2, https://arxiv.org/abs/2608.16942v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16942.Defs
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Sigma.Lex
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Well-Ordering of Rational Affine Lines

This module formalizes the well-ordering theorem for one-dimensional affine $\mathbb{Q}$-subspaces
(rational affine lines) from Section 5 (`s04_constructions.tex`) of Gabriel Istrate's paper
*"On the Cauchy-Hamel Continuity of Real Functions"* (`arXiv:2608.16942`):

1. **Rational affine lines in general $\mathbb{Q}$-vector spaces**: `IsAffineRatLine` and
   `AffineRatLines`, with two-point spanning uniqueness (`IsAffineRatLine.eq_of_mem`), the
   dichotomy that distinct rational affine lines meet in at most one point
   (`IsAffineRatLine.inter_subsingleton_or_eq`, `IsAffineRatLine.inter_finite_or_eq`), and
   specialization to `ℝ` (`isAffineRatLine_real_iff`, `isAffineRatLine_real_iff_affine`).
2. **Transfinite induction on $\dim_{\mathbb{Q}} V$**: `exists_wellOrdering_affineRatLines` and
   `exists_wellOrdering_affineRatLines_lt`, constructing for every rational vector space `V` a
   well-ordering `r` of `AffineRatLines V` such that every rational affine line meets the union of
   all `r`-preceding rational affine lines in a finite set, and every initial segment has
   cardinality strictly less than $\max(\aleph_0, \dim_{\mathbb{Q}} V)$.
3. **Specialization to `ℝ`**: `cardinalMk_affineRatLines_real` (establishing
   `#(AffineRatLines ℝ) = 𝔠`) and `exists_wellOrdering_ratLines_real`, indexing the family of
   rational affine lines in `ℝ` by the initial ordinal `𝔠` with finite backward overlaps.

## Main declarations

* `IsAffineRatLine`, `isAffineRatLine_def`, `isAffineRatLine_iff`, `AffineRatLines`.
* `IsAffineRatLine.eq_of_mem`, `IsAffineRatLine.inter_subsingleton_or_eq`,
  `IsAffineRatLine.inter_finite_or_eq`, `IsAffineRatLine.inter_finite_of_ne`.
* `ratLine_isAffineRatLine`, `isAffineRatLine_real_iff`, `isAffineRatLine_real_iff_ne`,
  `isAffineRatLine_real_iff_affine`, `exists_isAffineRatLine_mem`.
* `exists_wellOrdering_affineRatLines_lt`, `exists_wellOrdering_affineRatLines`.
* `cardinalMk_affineRatLines_real`, `exists_wellOrdering_ratLines_real`.

## Source correspondence

* `s04_constructions.tex`:
  - `\label{well-ordering-lines}`: `IsAffineRatLine`, `exists_wellOrdering_affineRatLines`,
    `cardinalMk_affineRatLines_real`, `exists_wellOrdering_ratLines_real`.

-/

@[expose] public section

namespace Papers.arxiv_2608_16942

open Set
open scoped Cardinal

universe u

/-! ### 1. Rational Affine Lines in `ℚ`-Vector Spaces -/

section AffineRatLineDefs

/-- A subset `L : Set V` of a rational vector space `V` is a *rational affine line*
(`1`-dimensional affine `ℚ`-subspace) if `L = {x + q • (y - x) | q ∈ ℚ}` for some
distinct vectors `x ≠ y` in `V`. -/
def IsAffineRatLine {V : Type*} [AddCommGroup V] [Module ℚ V] (L : Set V) : Prop :=
  ∃ x y : V, x ≠ y ∧ L = {z : V | ∃ q : ℚ, z = x + q • (y - x)}

theorem isAffineRatLine_def {V : Type*} [AddCommGroup V] [Module ℚ V] (L : Set V) :
    IsAffineRatLine L =
      (∃ x y : V, x ≠ y ∧ L = {z : V | ∃ q : ℚ, z = x + q • (y - x)}) :=
  rfl

@[simp, grind =]
theorem isAffineRatLine_iff {V : Type*} [AddCommGroup V] [Module ℚ V] {L : Set V} :
    IsAffineRatLine L ↔
      ∃ x y : V, x ≠ y ∧ L = {z : V | ∃ q : ℚ, z = x + q • (y - x)} :=
  Iff.rfl

/-- The type of all rational affine lines in a `ℚ`-vector space `V`. -/
abbrev AffineRatLines (V : Type*) [AddCommGroup V] [Module ℚ V] : Type _ :=
  {L : Set V // IsAffineRatLine L}

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private lemma left_mem_affineSpan (x y : V) :
    x ∈ {z : V | ∃ q : ℚ, z = x + q • (y - x)} :=
  ⟨0, by simp⟩

private lemma right_mem_affineSpan (x y : V) :
    y ∈ {z : V | ∃ q : ℚ, z = x + q • (y - x)} :=
  ⟨1, by simp⟩

/-- Any two distinct points `u ≠ v` on a rational affine line `L` span `L`. -/
theorem IsAffineRatLine.eq_of_mem {L : Set V} (hL : IsAffineRatLine L) {u v : V}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    L = {z : V | ∃ q : ℚ, z = u + q • (v - u)} := by
  obtain ⟨x, y, _, rfl⟩ := hL
  obtain ⟨qu, rfl⟩ := hu
  obtain ⟨qv, rfl⟩ := hv
  have hqne : qv - qu ≠ 0 := by
    intro h
    apply huv
    rw [sub_eq_zero.mp h]
  have hdiff :
      (x + qv • (y - x)) - (x + qu • (y - x)) = (qv - qu) • (y - x) := by
    rw [add_sub_add_left_eq_sub, sub_smul]
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(q - qu) / (qv - qu), ?_⟩
    rw [hdiff, smul_smul, div_mul_cancel₀ _ hqne, add_assoc, ← add_smul, add_sub_cancel]
  · rintro ⟨r, rfl⟩
    refine ⟨qu + r * (qv - qu), ?_⟩
    rw [hdiff, smul_smul, add_assoc, ← add_smul]

/-- Every rational affine line is nonempty. -/
theorem IsAffineRatLine.nonempty {L : Set V} (hL : IsAffineRatLine L) : L.Nonempty := by
  obtain ⟨x, y, _, rfl⟩ := hL
  exact ⟨x, left_mem_affineSpan x y⟩

/-- Two rational affine lines are either equal or intersect in at most one point. -/
theorem IsAffineRatLine.inter_subsingleton_or_eq {L₁ L₂ : Set V}
    (h₁ : IsAffineRatLine L₁) (h₂ : IsAffineRatLine L₂) :
    L₁ = L₂ ∨ (L₁ ∩ L₂).Subsingleton := by
  by_cases hsub : (L₁ ∩ L₂).Subsingleton
  · exact Or.inr hsub
  · left
    rw [Set.Subsingleton] at hsub
    push Not at hsub
    obtain ⟨u, hu, v, hv, huv⟩ := hsub
    have h1 := h₁.eq_of_mem hu.1 hv.1 huv
    have h2 := h₂.eq_of_mem hu.2 hv.2 huv
    exact h1.trans h2.symm

/-- Two rational affine lines are either equal or have finite intersection. -/
theorem IsAffineRatLine.inter_finite_or_eq {L₁ L₂ : Set V}
    (h₁ : IsAffineRatLine L₁) (h₂ : IsAffineRatLine L₂) :
    L₁ = L₂ ∨ (L₁ ∩ L₂).Finite :=
  (h₁.inter_subsingleton_or_eq h₂).imp_right Set.Subsingleton.finite

/-- Distinct rational affine lines have finite intersection (at most one point). -/
theorem IsAffineRatLine.inter_finite_of_ne {L₁ L₂ : Set V}
    (h₁ : IsAffineRatLine L₁) (h₂ : IsAffineRatLine L₂) (hne : L₁ ≠ L₂) :
    (L₁ ∩ L₂).Finite :=
  (h₁.inter_finite_or_eq h₂).resolve_left hne

/-- If two distinct points of a rational affine line `L` lie in a `ℚ`-submodule `W`, then all of
`L` lies in `W`. -/
theorem IsAffineRatLine.subset_submodule_of_mem {L : Set V} (hL : IsAffineRatLine L)
    (W : Submodule ℚ V) {u v : V} (huL : u ∈ L) (hvL : v ∈ L) (huv : u ≠ v)
    (huW : u ∈ W) (hvW : v ∈ W) : L ⊆ (W : Set V) := by
  rw [hL.eq_of_mem huL hvL huv]
  rintro z ⟨q, rfl⟩
  exact W.add_mem huW (W.smul_mem q (W.sub_mem hvW huW))

/-- If a rational affine line `L` is not contained in a `ℚ`-submodule `W`, then `L ∩ W` contains at
most one point. -/
theorem IsAffineRatLine.inter_submodule_subsingleton_of_not_subset {L : Set V}
    (hL : IsAffineRatLine L) (W : Submodule ℚ V) (hnot : ¬ L ⊆ (W : Set V)) :
    (L ∩ (W : Set V)).Subsingleton := by
  intro u hu v hv
  by_contra huv
  exact hnot (hL.subset_submodule_of_mem W hu.1 hv.1 huv hu.2 hv.2)

end AffineRatLineDefs

section RealLines

private lemma ratLine_eq_affineSet (x y : ℝ) :
    ratLine x y = {z : ℝ | ∃ q : ℚ, z = x + q • (y - x)} := by
  ext z
  rw [mem_ratLine_iff_exists_add_mul, Set.mem_ofPred_eq]
  simp_rw [Rat.smul_def]

/-- For any distinct reals `x ≠ y`, `ratLine x y` is a rational affine line in `ℝ`. -/
theorem ratLine_isAffineRatLine {x y : ℝ} (hxy : x ≠ y) : IsAffineRatLine (ratLine x y) :=
  ⟨x, y, hxy, ratLine_eq_affineSet x y⟩

/-- Characterization of rational affine lines in `ℝ` via `ratLine x y` with `x ≠ y`. -/
theorem isAffineRatLine_real_iff_ne {L : Set ℝ} :
    IsAffineRatLine L ↔ ∃ x y : ℝ, x ≠ y ∧ L = ratLine x y := by
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨x, y, hxy, (ratLine_eq_affineSet x y).symm⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact ratLine_isAffineRatLine hxy

/-- Characterization of rational affine lines in `ℝ` via `ratLine x y` with `x < y`. -/
theorem isAffineRatLine_real_iff {L : Set ℝ} :
    IsAffineRatLine L ↔ ∃ x y : ℝ, x < y ∧ L = ratLine x y := by
  rw [isAffineRatLine_real_iff_ne]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, rfl⟩
    · exact ⟨y, x, hgt, ratLine_comm x y⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨x, y, hxy.ne, rfl⟩

/-- Affine-parametrization characterization of rational affine lines in `ℝ`. -/
theorem isAffineRatLine_real_iff_affine {L : Set ℝ} :
    IsAffineRatLine L ↔
      ∃ a d : ℝ, d ≠ 0 ∧ L = Set.range (fun q : ℚ ↦ a + (q : ℝ) * d) := by
  rw [isAffineRatLine_real_iff_ne]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨x, y - x, sub_ne_zero.mpr hxy.symm, ?_⟩
    rw [ratLine_eq_image_affine]
  · rintro ⟨a, d, hd, rfl⟩
    refine ⟨a, a + d, fun h ↦ hd (by linarith), ?_⟩
    rw [ratLine_eq_image_affine]
    simp [add_sub_cancel_left]

/-- Every rational affine line in `ℝ` admits an injective rational affine parametrization
`q ↦ a + (q : ℝ) * d` with `d ≠ 0`. -/
theorem IsAffineRatLine.exists_rat_parametrization {L : Set ℝ} (hL : IsAffineRatLine L) :
    ∃ a d : ℝ, d ≠ 0 ∧ L = Set.range (fun q : ℚ ↦ a + (q : ℝ) * d) ∧
      Function.Injective (fun q : ℚ ↦ a + (q : ℝ) * d) := by
  obtain ⟨a, d, hd, hLeq⟩ := isAffineRatLine_real_iff_affine.mp hL
  refine ⟨a, d, hd, hLeq, fun q₁ q₂ hq ↦ ?_⟩
  have hmul : (q₁ : ℝ) * d = (q₂ : ℝ) * d := add_left_cancel hq
  exact Rat.cast_injective (mul_right_cancel₀ hd hmul)

/-- Every real number lies on at least one rational affine line. -/
theorem exists_isAffineRatLine_mem (x : ℝ) : ∃ L : AffineRatLines ℝ, x ∈ L.1 :=
  ⟨⟨ratLine x (x + 1), ratLine_isAffineRatLine (by linarith)⟩, left_mem_ratLine x (x + 1)⟩

end RealLines

/-! ### 2. Well-Ordering of Rational Affine Lines in Arbitrary `ℚ`-Vector Spaces -/

section GeneralWellOrder

private lemma isWellOrder_invImage {α β : Type*} {r : β → β → Prop} [IsWellOrder β r]
    (f : α → β) (hf : Function.Injective f) : IsWellOrder α (InvImage r f) where
  wf := InvImage.wf f IsWellOrder.wf
  trichotomous a b hab hba := hf (Std.Trichotomous.trichotomous (f a) (f b) hab hba)

private lemma wellFounded_sigma_lex {ι : Type*} {π : ι → Type*}
    {r : ι → ι → Prop} {s : ∀ i, π i → π i → Prop}
    (hr : WellFounded r) (hs : ∀ i, WellFounded (s i)) :
    WellFounded (Sigma.Lex r s) := by
  refine WellFounded.intro fun ⟨i, x⟩ ↦ ?_
  induction i using hr.induction with | h i ihi
  induction x using (hs i).induction with | h x ihx
  constructor
  rintro ⟨j, y⟩ hrel
  rcases Sigma.lex_iff.mp hrel with hji | ⟨heq, hyx⟩
  · exact ihi j hji y
  · dsimp at heq hyx
    subst heq
    exact ihx y hyx

private lemma isWellOrder_sigma_lex {ι : Type*} {π : ι → Type*}
    {r : ι → ι → Prop} {s : ∀ i, π i → π i → Prop}
    [IsWellOrder ι r] [∀ i, IsWellOrder (π i) (s i)] :
    IsWellOrder (Σ i, π i) (Sigma.Lex r s) where
  wf := wellFounded_sigma_lex IsWellOrder.wf fun _ ↦ IsWellOrder.wf

private lemma cardinalMk_affineRatLines_le_prod {V : Type*} [AddCommGroup V] [Module ℚ V] :
    #(AffineRatLines V) ≤ #(V × V) := by
  classical
  let f : AffineRatLines V → V × V := fun L ↦
    (Classical.choose L.2, Classical.choose (Classical.choose_spec L.2))
  refine Cardinal.mk_le_of_injective (f := f) fun L₁ L₂ h ↦ Subtype.ext ?_
  have h1 : L₁.1 = {z : V | ∃ q : ℚ, z = (f L₁).1 + q • ((f L₁).2 - (f L₁).1)} :=
    (Classical.choose_spec (Classical.choose_spec L₁.2)).2
  have h2 : L₂.1 = {z : V | ∃ q : ℚ, z = (f L₂).1 + q • ((f L₂).2 - (f L₂).1)} :=
    (Classical.choose_spec (Classical.choose_spec L₂.2)).2
  rw [h1, h2, h]

private lemma countable_of_rank_le_aleph0 {V : Type u} [AddCommGroup V] [Module ℚ V]
    (h : Module.rank ℚ V ≤ Cardinal.aleph0.{u}) : Countable V := by
  let B := Module.Basis.ofVectorSpace ℚ V
  let ι := Module.Basis.ofVectorSpaceIndex ℚ V
  have hι : #ι ≤ Cardinal.aleph0.{u} := B.mk_eq_rank''.symm ▸ h
  have hfinsupp : #(ι →₀ ℚ) ≤ Cardinal.aleph0.{u} := by
    rcases isEmpty_or_nonempty ι with hne | hne
    · have : Subsingleton (ι →₀ ℚ) := inferInstance
      exact (Cardinal.le_one_iff_subsingleton.mpr inferInstance).trans
        Cardinal.one_lt_aleph0.le
    · rw [Cardinal.mk_finsupp_lift_of_infinite' ι ℚ, Cardinal.lift_uzero, Cardinal.mkRat,
        Cardinal.lift_aleph0]
      exact max_le hι le_rfl
  have hV : #V ≤ Cardinal.aleph0.{u} := by
    rw [B.repr.toEquiv.cardinal_eq]
    exact hfinsupp
  exact Cardinal.mk_le_aleph0_iff.mp hV

private lemma wellOrdering_affineRatLines_countable {V : Type u} [AddCommGroup V] [Module ℚ V]
    (h : Module.rank ℚ V ≤ Cardinal.aleph0.{u}) :
    ∃ r : AffineRatLines V → AffineRatLines V → Prop,
      IsWellOrder (AffineRatLines V) r ∧
        (∀ L, (L.1 ∩ ⋃ L' ∈ {L' | r L' L}, L'.1).Finite) ∧
        (∀ L, #{L' // r L' L} < max Cardinal.aleph0.{u} (Module.rank ℚ V)) := by
  classical
  have hV : Countable V := countable_of_rank_le_aleph0 h
  have hVV : Countable (V × V) := inferInstance
  have hL_card : #(AffineRatLines V) ≤ Cardinal.aleph0.{u} :=
    cardinalMk_affineRatLines_le_prod.trans Cardinal.mk_le_aleph0
  have hL_count : Countable (AffineRatLines V) := Cardinal.mk_le_aleph0_iff.mp hL_card
  let enc : Encodable (AffineRatLines V) := Encodable.ofCountable _
  let r : AffineRatLines V → AffineRatLines V → Prop := InvImage (· < ·) enc.encode
  have hr_wo : IsWellOrder (AffineRatLines V) r :=
    isWellOrder_invImage enc.encode enc.encode_injective
  have hr_finset : ∀ L : AffineRatLines V, {L' : AffineRatLines V | r L' L}.Finite := by
    intro L
    let g : {L' : AffineRatLines V // r L' L} → Fin (enc.encode L) :=
      fun L' ↦ ⟨enc.encode L'.1, L'.2⟩
    have hg : Function.Injective g := by
      intro a b hab
      exact Subtype.ext (enc.encode_injective (congrArg Fin.val hab))
    exact Set.finite_coe_iff.mp (Finite.of_injective g hg)
  refine ⟨r, hr_wo, fun L ↦ ?_, fun L ↦ ?_⟩
  · have hsub :
        (L.1 ∩ ⋃ L' ∈ {L' | r L' L}, L'.1) =
          ⋃ L' ∈ {L' | r L' L}, (L.1 ∩ L'.1) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨hxL, L', hL', hxL'⟩ ↦ ⟨L', hL', hxL, hxL'⟩,
        fun ⟨L', hL', hxL, hxL'⟩ ↦ ⟨hxL, L', hL', hxL'⟩⟩
    rw [hsub]
    refine (hr_finset L).biUnion fun L' hL' ↦ ?_
    have hne : L.1 ≠ L'.1 := by
      intro heq
      have hLt : enc.encode L' < enc.encode L := hL'
      rw [Subtype.ext heq] at hLt
      exact lt_irrefl _ hLt
    exact L.2.inter_finite_of_ne L'.2 hne
  · exact (hr_finset L).lt_aleph0.trans_le (le_max_left _ _)

private lemma support_subset_of_mem_span_basis {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    (B : Module.Basis ι ℚ V) (s : Set ι) {v : V}
    (hv : v ∈ Submodule.span ℚ (Set.range fun ξ : s ↦ B ξ.1)) :
    (↑(B.repr v).support : Set ι) ⊆ s := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨ξ, rfl⟩ i hi
    rw [B.repr_self] at hi
    have hsub : (Finsupp.single ξ.1 (1 : ℚ)).support ⊆ {ξ.1} := Finsupp.support_single_subset
    have heq : i = ξ.1 := Finset.mem_singleton.mp (hsub hi)
    exact heq ▸ ξ.2
  · simp
  · intro x y _ _ hx hy i hi
    rw [map_add] at hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hxi | hyi
    · exact hx hxi
    · exact hy hyi
  · intro q x _ hx i hi
    rw [map_smul] at hi
    exact hx (Finsupp.support_smul hi)

private lemma mem_span_basis_of_support_subset {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    (B : Module.Basis ι ℚ V) (s : Set ι) {v : V}
    (hv : (↑(B.repr v).support : Set ι) ⊆ s) :
    v ∈ Submodule.span ℚ (Set.range fun ξ : s ↦ B ξ.1) := by
  rw [← B.linearCombination_repr v, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun ξ hξ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨ξ, hv hξ⟩, rfl⟩

private noncomputable def restrictToSubmodule {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) (L : AffineRatLines V) (hLW : L.1 ⊆ (W : Set V)) :
    AffineRatLines W :=
  ⟨Subtype.val ⁻¹' L.1, by
    obtain ⟨x, y, hxy, hL⟩ := L.2
    have hxW : x ∈ W := hLW (hL ▸ left_mem_affineSpan x y)
    have hyW : y ∈ W := hLW (hL ▸ right_mem_affineSpan x y)
    refine ⟨⟨x, hxW⟩, ⟨y, hyW⟩, fun h ↦ hxy (congrArg Subtype.val h), ?_⟩
    ext ⟨z, hzW⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Subtype.ext_iff, Submodule.coe_add,
      Submodule.coe_smul_of_tower, Submodule.coe_sub]
    rw [hL]
    rfl⟩

private lemma restrictToSubmodule_injective {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) {L₁ L₂ : AffineRatLines V} (h₁ : L₁.1 ⊆ (W : Set V))
    (h₂ : L₂.1 ⊆ (W : Set V))
    (heq : restrictToSubmodule W L₁ h₁ = restrictToSubmodule W L₂ h₂) : L₁ = L₂ := by
  have himg := congrArg (fun M : AffineRatLines W ↦ (Subtype.val : W → V) '' M.1) heq
  dsimp [restrictToSubmodule] at himg
  have e1 : (Subtype.val : W → V) '' ((Subtype.val : W → V) ⁻¹' L₁.1) = L₁.1 := by
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]
    exact h₁
  have e2 : (Subtype.val : W → V) '' ((Subtype.val : W → V) ⁻¹' L₂.1) = L₂.1 := by
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]
    exact h₂
  rw [e1, e2] at himg
  exact Subtype.ext himg

private noncomputable abbrev basisSpanLt {V I : Type u} [AddCommGroup V] [Module ℚ V] [Preorder I]
    (B : Module.Basis I ℚ V) (α : I) : Submodule ℚ V :=
  Submodule.span ℚ (Set.range fun ξ : Set.Iio α ↦ B ξ.1)

private noncomputable abbrev basisSpanLe {V I : Type u} [AddCommGroup V] [Module ℚ V] [Preorder I]
    (B : Module.Basis I ℚ V) (α : I) : Submodule ℚ V :=
  Submodule.span ℚ (Set.range fun ξ : Set.Iic α ↦ B ξ.1)

private lemma basisSpanLe_mono {V I : Type u} [AddCommGroup V] [Module ℚ V] [Preorder I]
    (B : Module.Basis I ℚ V) {β α : I} (hβα : β ≤ α) :
    basisSpanLe B β ≤ basisSpanLe B α := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ξ, rfl⟩
  exact Submodule.subset_span ⟨⟨ξ.1, ξ.2.trans hβα⟩, rfl⟩

private lemma basisSpanLe_le_basisSpanLt {V I : Type u} [AddCommGroup V] [Module ℚ V] [Preorder I]
    (B : Module.Basis I ℚ V) {β α : I} (hβα : β < α) :
    basisSpanLe B β ≤ basisSpanLt B α := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ξ, rfl⟩
  exact Submodule.subset_span ⟨⟨ξ.1, ξ.2.trans_lt hβα⟩, rfl⟩

private lemma exists_mem_basisSpanLe {V I : Type u} [AddCommGroup V] [Module ℚ V] [LinearOrder I]
    (B : Module.Basis I ℚ V) (L : AffineRatLines V) :
    {α : I | L.1 ⊆ (basisSpanLe B α : Set V)}.Nonempty := by
  classical
  obtain ⟨x, y, hxy, hL⟩ := L.2
  let s : Finset I := (B.repr x).support ∪ (B.repr y).support
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finsupp.support_eq_empty,
      Finsupp.support_eq_empty] at hempty
    have hx0 : x = 0 := B.repr.injective (by rw [hempty.1, map_zero])
    have hy0 : y = 0 := B.repr.injective (by rw [hempty.2, map_zero])
    exact hxy (hx0.trans hy0.symm)
  refine ⟨s.max' hs_ne, ?_⟩
  have hxV : x ∈ basisSpanLe B (s.max' hs_ne) :=
    mem_span_basis_of_support_subset B _ fun ξ hξ ↦
      Finset.le_max' s ξ (Finset.mem_union_left _ hξ)
  have hyV : y ∈ basisSpanLe B (s.max' hs_ne) :=
    mem_span_basis_of_support_subset B _ fun ξ hξ ↦
      Finset.le_max' s ξ (Finset.mem_union_right _ hξ)
  exact L.2.subset_submodule_of_mem (basisSpanLe B (s.max' hs_ne))
    (hL ▸ left_mem_affineSpan x y) (hL ▸ right_mem_affineSpan x y) hxy hxV hyV

private noncomputable def lineLevel {V I : Type u} [AddCommGroup V] [Module ℚ V]
    [LinearOrder I] [WellFoundedLT I] (B : Module.Basis I ℚ V) (L : AffineRatLines V) : I :=
  WellFounded.min (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))
    {α : I | L.1 ⊆ (basisSpanLe B α : Set V)} (exists_mem_basisSpanLe B L)

private lemma subset_basisSpanLe_lineLevel {V I : Type u} [AddCommGroup V] [Module ℚ V]
    [LinearOrder I] [WellFoundedLT I] (B : Module.Basis I ℚ V) (L : AffineRatLines V) :
    L.1 ⊆ (basisSpanLe B (lineLevel B L) : Set V) :=
  WellFounded.min_mem _ _ (exists_mem_basisSpanLe B L)

private lemma not_subset_basisSpanLt_lineLevel {V I : Type u} [AddCommGroup V] [Module ℚ V]
    [LinearOrder I] [WellFoundedLT I] (B : Module.Basis I ℚ V) (L : AffineRatLines V) :
    ¬ L.1 ⊆ (basisSpanLt B (lineLevel B L) : Set V) := by
  classical
  intro hsub
  obtain ⟨x, y, hxy, hL⟩ := L.2
  have hx_lt : (↑(B.repr x).support : Set I) ⊆ Set.Iio (lineLevel B L) :=
    support_subset_of_mem_span_basis B _ (hsub (hL ▸ left_mem_affineSpan x y))
  have hy_lt : (↑(B.repr y).support : Set I) ⊆ Set.Iio (lineLevel B L) :=
    support_subset_of_mem_span_basis B _ (hsub (hL ▸ right_mem_affineSpan x y))
  let s : Finset I := (B.repr x).support ∪ (B.repr y).support
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finsupp.support_eq_empty,
      Finsupp.support_eq_empty] at hempty
    have hx0 : x = 0 := B.repr.injective (by rw [hempty.1, map_zero])
    have hy0 : y = 0 := B.repr.injective (by rw [hempty.2, map_zero])
    exact hxy (hx0.trans hy0.symm)
  let β : I := s.max' hs_ne
  have hβ_lt : β < lineLevel B L := by
    rcases Finset.mem_union.mp (s.max'_mem hs_ne) with hmx | hmy
    · exact hx_lt hmx
    · exact hy_lt hmy
  have hxV : x ∈ basisSpanLe B β :=
    mem_span_basis_of_support_subset B _ fun ξ hξ ↦
      Finset.le_max' s ξ (Finset.mem_union_left _ hξ)
  have hyV : y ∈ basisSpanLe B β :=
    mem_span_basis_of_support_subset B _ fun ξ hξ ↦
      Finset.le_max' s ξ (Finset.mem_union_right _ hξ)
  have hLβ : L.1 ⊆ (basisSpanLe B β : Set V) :=
    L.2.subset_submodule_of_mem (basisSpanLe B β)
      (hL ▸ left_mem_affineSpan x y) (hL ▸ right_mem_affineSpan x y) hxy hxV hyV
  exact WellFounded.not_lt_min (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))
    {α : I | L.1 ⊆ (basisSpanLe B α : Set V)} hLβ hβ_lt

private lemma rank_basisSpanLe_eq {V I : Type u} [AddCommGroup V] [Module ℚ V] [LinearOrder I]
    (B : Module.Basis I ℚ V) (α : I) :
    Module.rank ℚ (basisSpanLe B α) = #(Set.Iic α) := by
  have hli : LinearIndependent ℚ (fun ξ : Set.Iic α ↦ B ξ.1) :=
    B.linearIndependent.comp Subtype.val Subtype.coe_injective
  rw [rank_span hli, Cardinal.mk_range_eq _ hli.injective]

private lemma cardinalMk_affineRatLines_basisSpanLe_lt {V I : Type u} [AddCommGroup V]
    [Module ℚ V] [LinearOrder I] (B : Module.Basis I ℚ V) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0.{u} < κ) (hIic : ∀ α : I, #(Set.Iic α) < κ) (α : I) :
    #(AffineRatLines (basisSpanLe B α)) < κ := by
  have hli : LinearIndependent ℚ (fun ξ : Set.Iic α ↦ B ξ.1) :=
    B.linearIndependent.comp Subtype.val Subtype.coe_injective
  let Bα : Module.Basis (Set.Iic α) ℚ (basisSpanLe B α) := Module.Basis.span hli
  have : Nonempty (Set.Iic α) := ⟨⟨α, Set.mem_Iic.mpr le_rfl⟩⟩
  have hcard_Vα : #(basisSpanLe B α) = max #(Set.Iic α) Cardinal.aleph0.{u} := by
    rw [Bα.repr.toEquiv.cardinal_eq, Cardinal.mk_finsupp_lift_of_infinite' (Set.Iic α) ℚ,
      Cardinal.lift_uzero, Cardinal.mkRat, Cardinal.lift_aleph0]
  have hcard_prod :
      #(basisSpanLe B α × basisSpanLe B α) = max #(Set.Iic α) Cardinal.aleph0.{u} := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, hcard_Vα]
    exact Cardinal.mul_eq_self (le_max_right _ _)
  have hle_prod := cardinalMk_affineRatLines_le_prod (V := basisSpanLe B α)
  rw [hcard_prod] at hle_prod
  exact hle_prod.trans_lt (max_lt (hIic α) hκ)

private lemma rec_subtype_self {α β : Type*} (f : α → β) (a : α) (b : β) (h : f a = b) :
    (h.rec (⟨a, rfl⟩ : {x : α // f x = f a}) : {x : α // f x = b}) = ⟨a, h⟩ := by
  cases h
  rfl

private lemma wellOrdering_affineRatLines_step {κ : Cardinal.{u}} (hκ : Cardinal.aleph0.{u} < κ)
    {V : Type u} [AddCommGroup V] [Module ℚ V] (hrank : Module.rank ℚ V = κ)
    (ih : ∀ μ < κ, ∀ (W : Type u) [AddCommGroup W] [Module ℚ W], Module.rank ℚ W = μ →
      ∃ r : AffineRatLines W → AffineRatLines W → Prop,
        IsWellOrder (AffineRatLines W) r ∧
          (∀ L, (L.1 ∩ ⋃ L' ∈ {L' | r L' L}, L'.1).Finite) ∧
          (∀ L, #{L' // r L' L} < max Cardinal.aleph0.{u} μ)) :
    ∃ r : AffineRatLines V → AffineRatLines V → Prop,
      IsWellOrder (AffineRatLines V) r ∧
        (∀ L, (L.1 ∩ ⋃ L' ∈ {L' | r L' L}, L'.1).Finite) ∧
        (∀ L, #{L' // r L' L} < max Cardinal.aleph0.{u} κ) := by
  classical
  let I : Type u := κ.ord.ToType
  have hI_card : #I = κ := Cardinal.mk_ord_toType κ
  let B₀ := Module.Basis.ofVectorSpace ℚ V
  let ι := Module.Basis.ofVectorSpaceIndex ℚ V
  have hι_card : #ι = κ := B₀.mk_eq_rank''.trans hrank
  let e_idx : I ≃ ι := Classical.choice (Cardinal.eq.mp (hI_card.trans hι_card.symm))
  let B : Module.Basis I ℚ V := B₀.reindex e_idx.symm
  have hIic_lt : ∀ α : I, #(Set.Iic α) < κ := by
    intro α
    have hI_eq : Cardinal.ord #I = Ordinal.type (α := I) (· < ·) := by
      rw [hI_card]
      exact (Ordinal.type_toType κ.ord).symm
    simpa [hI_card] using Cardinal.mk_Iic_lt α hI_eq (hκ.le.trans_eq hI_card.symm)
  have h_ih : ∀ α : I, ∃ rα : AffineRatLines (basisSpanLe B α) →
      AffineRatLines (basisSpanLe B α) → Prop,
      IsWellOrder (AffineRatLines (basisSpanLe B α)) rα ∧
        (∀ M, (M.1 ∩ ⋃ M' ∈ {M' | rα M' M}, M'.1).Finite) := by
    intro α
    have hlt : Module.rank ℚ (basisSpanLe B α) < κ :=
      (rank_basisSpanLe_eq B α).symm ▸ hIic_lt α
    obtain ⟨rα, hrα_wo, hrα_fin, _⟩ :=
      ih (Module.rank ℚ (basisSpanLe B α)) hlt (basisSpanLe B α) rfl
    exact ⟨rα, hrα_wo, hrα_fin⟩
  let rα : ∀ α : I, AffineRatLines (basisSpanLe B α) →
      AffineRatLines (basisSpanLe B α) → Prop :=
    fun α ↦ Classical.choose (h_ih α)
  have hrα_wo : ∀ α : I, IsWellOrder (AffineRatLines (basisSpanLe B α)) (rα α) :=
    fun α ↦ (Classical.choose_spec (h_ih α)).1
  have hrα_fin : ∀ α : I, ∀ M, (M.1 ∩ ⋃ M' ∈ {M' | rα α M' M}, M'.1).Finite :=
    fun α ↦ (Classical.choose_spec (h_ih α)).2
  let ρ : AffineRatLines V → I := lineLevel B
  let embed : ∀ α : I, {L : AffineRatLines V // ρ L = α} → AffineRatLines (basisSpanLe B α) :=
    fun α L ↦ restrictToSubmodule (basisSpanLe B α) L.1 (by
      have h := subset_basisSpanLe_lineLevel B L.1
      have heq : lineLevel B L.1 = α := L.2
      rw [heq] at h
      exact h)
  have hembed_inj : ∀ α : I, Function.Injective (embed α) := by
    intro α L₁ L₂ heq
    exact Subtype.ext (restrictToSubmodule_injective (basisSpanLe B α) _ _ heq)
  let s : ∀ α : I, {L : AffineRatLines V // ρ L = α} →
      {L : AffineRatLines V // ρ L = α} → Prop :=
    fun α ↦ InvImage (rα α) (embed α)
  have hs_wo : ∀ α : I, IsWellOrder {L : AffineRatLines V // ρ L = α} (s α) :=
    fun α ↦
      let _ := hrα_wo α
      isWellOrder_invImage (embed α) (hembed_inj α)
  let toSig : AffineRatLines V → Σ α : I, {L : AffineRatLines V // ρ L = α} :=
    fun L ↦ ⟨ρ L, ⟨L, rfl⟩⟩
  have htoSig_inj : Function.Injective toSig := by
    intro L₁ L₂ heq
    exact Subtype.ext (congrArg (fun x : Σ α : I, {L : AffineRatLines V // ρ L = α} ↦ x.2.1.1) heq)
  let r : AffineRatLines V → AffineRatLines V → Prop :=
    InvImage (Sigma.Lex (· < ·) s) toSig
  have : IsWellOrder I (· < ·) := ⟨⟩
  have : IsWellOrder (Σ α : I, {L : AffineRatLines V // ρ L = α}) (Sigma.Lex (· < ·) s) :=
    @isWellOrder_sigma_lex I (fun α ↦ {L : AffineRatLines V // ρ L = α}) (· < ·) s _ hs_wo
  have hr_wo : IsWellOrder (AffineRatLines V) r := isWellOrder_invImage toSig htoSig_inj
  refine ⟨r, hr_wo, fun L ↦ ?_, fun L ↦ ?_⟩
  · let α : I := ρ L
    have hr_split : ∀ L' : AffineRatLines V, r L' L →
        ρ L' < α ∨ ∃ h : ρ L' = α, rα α (embed α ⟨L', h⟩) (embed α ⟨L, rfl⟩) := by
      intro L' hrel
      rcases Sigma.lex_iff.mp hrel with hlt | ⟨heq, hsrel⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        dsimp [toSig, s] at heq hsrel
        rwa [rec_subtype_self ρ L' α heq] at hsrel
    let S_lt : Set V := L.1 ∩ (basisSpanLt B α : Set V)
    have hS_lt_fin : S_lt.Finite :=
      (L.2.inter_submodule_subsingleton_of_not_subset (basisSpanLt B α)
        (not_subset_basisSpanLt_lineLevel B L)).finite
    let M : AffineRatLines (basisSpanLe B α) := embed α ⟨L, rfl⟩
    let S_eq : Set V := Subtype.val '' (M.1 ∩ ⋃ M' ∈ {M' | rα α M' M}, M'.1)
    have hS_eq_fin : S_eq.Finite := (hrα_fin α M).image Subtype.val
    have hsub : (L.1 ∩ ⋃ L' ∈ {L' | r L' L}, L'.1) ⊆ S_lt ∪ S_eq := by
      rintro x ⟨hxL, hxU⟩
      obtain ⟨L', hrel, hxL'⟩ := Set.mem_iUnion₂.mp hxU
      rcases hr_split L' hrel with hlt | ⟨heq, hrα_rel⟩
      · left
        exact ⟨hxL, basisSpanLe_le_basisSpanLt B hlt (subset_basisSpanLe_lineLevel B L' hxL')⟩
      · right
        have hxV : x ∈ basisSpanLe B α := subset_basisSpanLe_lineLevel B L hxL
        refine ⟨⟨x, hxV⟩, ⟨hxL, ?_⟩, rfl⟩
        exact Set.mem_iUnion₂.mpr ⟨embed α ⟨L', heq⟩, hrα_rel, hxL'⟩
    exact (hS_lt_fin.union hS_eq_fin).subset hsub
  · have hρ_le_α : ∀ L' : AffineRatLines V, r L' L → ρ L' ≤ ρ L := by
      intro L' hrel
      rcases Sigma.lex_iff.mp hrel with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    let g : {L' : AffineRatLines V // r L' L} → AffineRatLines (basisSpanLe B (ρ L)) :=
      fun L' ↦ restrictToSubmodule (basisSpanLe B (ρ L)) L'.1
        ((subset_basisSpanLe_lineLevel B L'.1).trans (basisSpanLe_mono B (hρ_le_α L'.1 L'.2)))
    have hg_inj : Function.Injective g := by
      intro a b hab
      exact Subtype.ext (restrictToSubmodule_injective (basisSpanLe B (ρ L)) _ _ hab)
    have hle_card : #{L' : AffineRatLines V // r L' L} ≤ #(AffineRatLines (basisSpanLe B (ρ L))) :=
      Cardinal.mk_le_of_injective hg_inj
    exact hle_card.trans_lt
      ((cardinalMk_affineRatLines_basisSpanLe_lt B hκ hIic_lt (ρ L)).trans_le (le_max_right _ _))

private lemma wellOrdering_affineRatLines_aux :
    ∀ κ : Cardinal.{u}, ∀ (V : Type u) [AddCommGroup V] [Module ℚ V],
      Module.rank ℚ V = κ →
      ∃ r : AffineRatLines V → AffineRatLines V → Prop,
        IsWellOrder (AffineRatLines V) r ∧
          (∀ L, (L.1 ∩ ⋃ L' ∈ {L' | r L' L}, L'.1).Finite) ∧
          (∀ L, #{L' // r L' L} < max Cardinal.aleph0.{u} κ) := by
  intro κ
  induction κ using WellFoundedLT.induction with | ind κ ih
  intro V _ _ hrank
  by_cases hle : κ ≤ Cardinal.aleph0.{u}
  · rw [← hrank]
    exact wellOrdering_affineRatLines_countable (hrank.symm ▸ hle)
  · exact wellOrdering_affineRatLines_step (lt_of_not_ge hle) hrank ih

/-- **General affine-line well-ordering theorem (with initial-segment bound)**: every
`ℚ`-vector space `V` admits a well-ordering `r` of its rational affine lines such that each line
meets the union of its `r`-predecessors in a finite set and every initial segment has cardinality
strictly less than `max ℵ₀ (Module.rank ℚ V)`. -/
theorem exists_wellOrdering_affineRatLines_lt (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ∃ r : AffineRatLines V → AffineRatLines V → Prop,
      IsWellOrder (AffineRatLines V) r ∧
        (∀ L, (L.1 ∩ ⋃ L' ∈ {L' | r L' L}, L'.1).Finite) ∧
        (∀ L, #{L' // r L' L} < max Cardinal.aleph0 (Module.rank ℚ V)) :=
  wellOrdering_affineRatLines_aux (Module.rank ℚ V) V rfl

/-- **General affine-line well-ordering theorem**: every `ℚ`-vector space `V` admits a
well-ordering `r` of its rational affine lines such that every rational affine line meets the union
of all `r`-preceding rational affine lines in a finite set. -/
theorem exists_wellOrdering_affineRatLines (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ∃ r : AffineRatLines V → AffineRatLines V → Prop,
      IsWellOrder (AffineRatLines V) r ∧
        ∀ L, (L.1 ∩ ⋃ L' ∈ {L' | r L' L}, L'.1).Finite := by
  obtain ⟨r, hr_wo, hr_fin, _⟩ := exists_wellOrdering_affineRatLines_lt V
  exact ⟨r, hr_wo, hr_fin⟩

end GeneralWellOrder

/-! ### 3. Specialization to `ℝ` -/

section RealWellOrder

/-- The family of rational affine lines in `ℝ` has cardinality continuum `𝔠`. -/
theorem cardinalMk_affineRatLines_real : #(AffineRatLines ℝ) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · have hprod : #(ℝ × ℝ) = 𝔠 := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real]
      exact Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
    exact cardinalMk_affineRatLines_le_prod.trans_eq hprod
  · let B := Module.Basis.ofVectorSpace ℚ ℝ
    let ι := Module.Basis.ofVectorSpaceIndex ℚ ℝ
    have hι : #ι = 𝔠 := Real.cardinalMk_basis_rat_eq_continuum B
    let f : ι → AffineRatLines ℝ :=
      fun i ↦ ⟨ratLine 0 (B i), ratLine_isAffineRatLine (B.ne_zero i).symm⟩
    have hf : Function.Injective f := by
      intro i j hij
      have hset : ratLine 0 (B i) = ratLine 0 (B j) := congrArg Subtype.val hij
      have hBj : B j ∈ ratLine 0 (B i) := hset ▸ right_mem_ratLine 0 (B j)
      obtain ⟨q, hq⟩ := mem_ratLine_iff_exists_add_mul.mp hBj
      have hsmul : B j = q • B i := by simpa [Rat.smul_def] using hq
      have hrepr : B.repr (B j) = q • B.repr (B i) := by rw [hsmul, map_smul]
      simp only [Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at hrepr
      have hval := congrArg (fun g : ι →₀ ℚ ↦ g j) hrepr
      rw [Finsupp.single_eq_same] at hval
      by_contra hne
      rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at hval
      exact one_ne_zero hval
    rw [← hι]
    exact Cardinal.mk_le_of_injective hf

/-- **Well-ordering of rational affine lines in `ℝ`**: the family of one-dimensional affine
`ℚ`-subspaces of `ℝ` admits a well-ordering `(L γ)_{γ < 𝔠}` indexed by the initial ordinal `𝔠`
such that `L γ ∩ ⋃ β < γ, L β` is finite for every `γ < 𝔠`. -/
theorem exists_wellOrdering_ratLines_real :
    ∃ L : (𝔠 : Cardinal.{0}).ord.ToType → {S : Set ℝ // IsAffineRatLine S},
      Function.Bijective L ∧
        ∀ γ, ((L γ).1 ∩ ⋃ (β : (𝔠 : Cardinal.{0}).ord.ToType) (_ : β < γ), (L β).1).Finite := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hrank : Module.rank ℚ ℝ = 𝔠 :=
    B.mk_eq_rank''.symm.trans (Real.cardinalMk_basis_rat_eq_continuum B)
  have hmax : max ℵ₀ (Module.rank ℚ ℝ) = 𝔠 := by
    rw [hrank, max_eq_right Cardinal.aleph0_lt_continuum.le]
  obtain ⟨r, hr_wo, hr_fin, hr_lt⟩ := exists_wellOrdering_affineRatLines_lt ℝ
  have htype_le : Ordinal.type r ≤ (𝔠 : Cardinal.{0}).ord := by
    refine le_of_forall_lt fun d hd ↦ ?_
    obtain ⟨M, rfl⟩ := Ordinal.typein_surj r hd
    rw [Cardinal.lt_ord, Ordinal.card_typein]
    simpa [hmax] using hr_lt M
  have htype_ge : (𝔠 : Cardinal.{0}).ord ≤ Ordinal.type r := by
    rw [Cardinal.ord_le, Ordinal.card_type, cardinalMk_affineRatLines_real]
  have htype_eq : Ordinal.type (α := (𝔠 : Cardinal.{0}).ord.ToType) (· < ·) = Ordinal.type r := by
    rw [Ordinal.type_toType]
    exact (le_antisymm htype_le htype_ge).symm
  have heq_rel : Nonempty ((· < · : (𝔠 : Cardinal.{0}).ord.ToType →
      (𝔠 : Cardinal.{0}).ord.ToType → Prop) ≃r r) :=
    Ordinal.lift_type_eq.{0, 0, 0}.mp (congrArg Ordinal.lift.{0, 0} htype_eq)
  obtain ⟨e⟩ := heq_rel
  refine ⟨fun γ ↦ e γ, e.toEquiv.bijective, fun γ ↦ ?_⟩
  have hunion :
      (⋃ (β : (𝔠 : Cardinal.{0}).ord.ToType) (_ : β < γ), (e β).1) =
        ⋃ M ∈ {M | r M (e γ)}, M.1 := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨β, hβ, hx⟩
      exact ⟨e β, e.map_rel_iff.mpr hβ, hx⟩
    · rintro ⟨M, hM, hx⟩
      obtain ⟨β, rfl⟩ := e.surjective M
      exact ⟨β, e.map_rel_iff.mp hM, hx⟩
  rw [hunion]
  exact hr_fin (e γ)

end RealWellOrder

end Papers.arxiv_2608_16942

end
