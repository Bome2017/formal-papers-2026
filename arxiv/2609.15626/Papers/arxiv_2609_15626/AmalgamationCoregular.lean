module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Reggio, "On implicit operations and
   balanced categories", arXiv:2609.15626 (v1), https://arxiv.org/abs/2609.15626v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Types.Basic

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The Amalgamation Property and Coregular Factorisation of Monomorphisms

This module formalizes the amalgamation property (`AP`), its characterisation via pushouts along
monomorphisms, the two-by-two pushout-pasting monomorphism lemma for composable monomorphisms,
the coregular `(epi, regular mono)` factorisation of monomorphisms, and the concrete amalgamation
instance on `Type v` from Section 6 of Luca Reggio's *On implicit operations and balanced
categories* (`arXiv:2609.15626v1`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_15626.HasAmalgamationProperty`: the amalgamation property (`AP`) for spans
  of monomorphisms.
* `Papers.arxiv_2609_15626.HasEqualizersOfMonos` and
  `Papers.arxiv_2609_15626.HasPushoutsOfMonos`: existence of equalizers of parallel pairs of
  monomorphisms and pushouts of spans of monomorphisms.
* `Papers.arxiv_2609_15626.mono_pushout_inl_of_amalgamation`,
  `Papers.arxiv_2609_15626.mono_pushout_inr_of_amalgamation`,
  `Papers.arxiv_2609_15626.hasAmalgamationProperty_iff_pushout_mono`, and
  `Papers.arxiv_2609_15626.hasAmalgamationProperty_iff_pushout_inl_mono`: stability of
  monomorphisms under pushouts along monomorphisms and pushout characterisations of `AP`.
* `Papers.arxiv_2609_15626.epi_iff_pushout_inl_eq_inr`: epimorphism characterisation via
  equality of the cokernel pair legs.
* `Papers.arxiv_2609_15626.cokernelPairCompMap`,
  `Papers.arxiv_2609_15626.mono_cokernelPairCompMap`, and
  `Papers.arxiv_2609_15626.epi_of_epi_comp_mono_of_amalgamation`: canonical comparison morphism
  between cokernel pairs of composable monomorphisms, monomorphism proof via four-square pushout
  pasting, and epimorphism cancellation along monomorphisms.
* `Papers.arxiv_2609_15626.exists_epi_isRegularMono_factorisation`: coregular factorisation of
  every monomorphism as an epimorphism followed by a regular monomorphism.
* `Papers.arxiv_2609_15626.hasAmalgamationProperty_type`: concrete amalgamation property
  instance for `Type v`.

## Source correspondence

* Section 6, `(AP)` (`\label{AP}`, lines 501–508): `HasAmalgamationProperty`,
  `exists_amalgamation`, `hasAmalgamationProperty_iff`, `hasAmalgamationProperty_type`.
* Section 6, Remark 6.1 (lines 511–513): `mono_inl_of_isPushout_of_amalgamation`,
  `mono_inr_of_isPushout_of_amalgamation`, `mono_pushout_inl_of_amalgamation`,
  `mono_pushout_inr_of_amalgamation`, `hasAmalgamationProperty_iff_pushout_mono`,
  `hasAmalgamationProperty_iff_pushout_inl_mono`.
* Section 6, Lemma 6.6 (`\label{l:epi-reg-mono-for-monos}`, lines 546–583) & Theorem 6.5 proof
  step (lines 627–641): `HasEqualizersOfMonos`, `HasPushoutsOfMonos`,
  `epi_iff_pushout_inl_eq_inr`, `cokernelPairCompMap`, `mono_cokernelPairCompMap`,
  `epi_of_epi_comp_mono_of_amalgamation`, `exists_epi_isRegularMono_factorisation`.

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2609_15626

open CategoryTheory CategoryTheory.Limits

/-! ### Amalgamation property and restricted limit/colimit classes -/

/-- A category `C` satisfies the *amalgamation property* (`AP`) if every span of monomorphisms
`α : X ⟶ Y` and `β : X ⟶ Z` can be completed to a commutative square `α ≫ δ = β ≫ γ` with `δ`
and `γ` monomorphisms. -/
class HasAmalgamationProperty (C : Type u) [Category.{v} C] : Prop where
  /-- Completion of any span of monomorphisms to a commuting square of monomorphisms. -/
  exists_amalgamation :
    ∀ ⦃X Y Z : C⦄ (α : X ⟶ Y) (β : X ⟶ Z) [Mono α] [Mono β],
      ∃ (W : C) (δ : Y ⟶ W) (γ : Z ⟶ W), Mono δ ∧ Mono γ ∧ α ≫ δ = β ≫ γ

section BasicAPI

variable {C : Type u} [Category.{v} C]

/-- Any span of monomorphisms in a category with the amalgamation property can be amalgamated by
monomorphisms. -/
theorem exists_amalgamation [HasAmalgamationProperty C] ⦃X Y Z : C⦄ (α : X ⟶ Y) (β : X ⟶ Z)
    [Mono α] [Mono β] :
    ∃ (W : C) (δ : Y ⟶ W) (γ : Z ⟶ W), Mono δ ∧ Mono γ ∧ α ≫ δ = β ≫ γ :=
  HasAmalgamationProperty.exists_amalgamation α β

/-- Unfolding equivalence for `HasAmalgamationProperty`. -/
theorem hasAmalgamationProperty_iff (C : Type u) [Category.{v} C] :
    HasAmalgamationProperty C ↔
      ∀ ⦃X Y Z : C⦄ (α : X ⟶ Y) (β : X ⟶ Z) [Mono α] [Mono β],
        ∃ (W : C) (δ : Y ⟶ W) (γ : Z ⟶ W), Mono δ ∧ Mono γ ∧ α ≫ δ = β ≫ γ :=
  ⟨fun h ↦ h.exists_amalgamation, fun h ↦ ⟨h⟩⟩

/-- A category `C` has *equalizers of pairs of monomorphisms* if every parallel pair of
monomorphisms admits an equalizer in `C`. -/
class HasEqualizersOfMonos (C : Type u) [Category.{v} C] : Prop where
  /-- Existence of an equalizer for any parallel pair of monomorphisms. -/
  hasEqualizer : ∀ ⦃X Y : C⦄ (u v : X ⟶ Y) [Mono u] [Mono v], HasEqualizer u v

/-- Unfolding equivalence for `HasEqualizersOfMonos`. -/
theorem hasEqualizersOfMonos_iff (C : Type u) [Category.{v} C] :
    HasEqualizersOfMonos C ↔
      ∀ ⦃X Y : C⦄ (u v : X ⟶ Y) [Mono u] [Mono v], HasEqualizer u v :=
  ⟨fun h ↦ h.hasEqualizer, fun h ↦ ⟨h⟩⟩

/-- Every category admitting all equalizers admits equalizers of pairs of monomorphisms. -/
instance hasEqualizersOfMonos_of_hasEqualizers [HasEqualizers C] : HasEqualizersOfMonos C where
  hasEqualizer _ _ _ _ := inferInstance

/-- Any parallel pair of monomorphisms admits an equalizer in a category with
`HasEqualizersOfMonos`. -/
scoped instance hasEqualizer_of_hasEqualizersOfMonos [HasEqualizersOfMonos C] {X Y : C}
    (u v : X ⟶ Y) [Mono u] [Mono v] : HasEqualizer u v :=
  HasEqualizersOfMonos.hasEqualizer u v

/-- A category `C` has *pushouts of spans of monomorphisms* if every span of monomorphisms admits
a pushout in `C`. -/
class HasPushoutsOfMonos (C : Type u) [Category.{v} C] : Prop where
  /-- Existence of a pushout for any span of monomorphisms. -/
  hasPushout : ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) [Mono f] [Mono g], HasPushout f g

/-- Unfolding equivalence for `HasPushoutsOfMonos`. -/
theorem hasPushoutsOfMonos_iff (C : Type u) [Category.{v} C] :
    HasPushoutsOfMonos C ↔
      ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) [Mono f] [Mono g], HasPushout f g :=
  ⟨fun h ↦ h.hasPushout, fun h ↦ ⟨h⟩⟩

/-- Every category admitting all pushouts admits pushouts of spans of monomorphisms. -/
instance hasPushoutsOfMonos_of_hasPushouts [HasPushouts C] : HasPushoutsOfMonos C where
  hasPushout _ _ _ _ := inferInstance

/-- Any span of monomorphisms admits a pushout in a category with `HasPushoutsOfMonos`. -/
scoped instance hasPushout_of_hasPushoutsOfMonos [HasPushoutsOfMonos C] {X Y Z : C}
    (f : X ⟶ Y) (g : X ⟶ Z) [Mono f] [Mono g] : HasPushout f g :=
  HasPushoutsOfMonos.hasPushout f g

end BasicAPI

/-! ### Pushout stability of monomorphisms and cokernel pair epimorphism test -/

section PushoutStability

variable {C : Type u} [Category.{v} C]

/-- In a category with the amalgamation property, the first coprojection of any pushout square of
monomorphisms is a monomorphism. -/
theorem mono_inl_of_isPushout_of_amalgamation [HasAmalgamationProperty C] {X Y Z P : C}
    {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P} (sq : IsPushout α β inl inr)
    [Mono α] [Mono β] : Mono inl := by
  obtain ⟨W, δ, γ, hδ, _, hcomm⟩ := exists_amalgamation α β
  exact mono_of_mono_fac (sq.inl_desc δ γ hcomm)

/-- In a category with the amalgamation property, the second coprojection of any pushout square of
monomorphisms is a monomorphism. -/
theorem mono_inr_of_isPushout_of_amalgamation [HasAmalgamationProperty C] {X Y Z P : C}
    {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P} (sq : IsPushout α β inl inr)
    [Mono α] [Mono β] : Mono inr := by
  obtain ⟨W, δ, γ, _, hγ, hcomm⟩ := exists_amalgamation α β
  exact mono_of_mono_fac (sq.inr_desc δ γ hcomm)

/-- In a category with pushouts of spans of monomorphisms and the amalgamation property,
`pushout.inl α β` is a monomorphism whenever `α` and `β` are monomorphisms. -/
theorem mono_pushout_inl_of_amalgamation [HasPushoutsOfMonos C] [HasAmalgamationProperty C]
    {X Y Z : C} (α : X ⟶ Y) (β : X ⟶ Z) [Mono α] [Mono β] : Mono (pushout.inl α β) :=
  mono_inl_of_isPushout_of_amalgamation (IsPushout.of_hasPushout α β)

/-- In a category with pushouts of spans of monomorphisms and the amalgamation property,
`pushout.inr α β` is a monomorphism whenever `α` and `β` are monomorphisms. -/
theorem mono_pushout_inr_of_amalgamation [HasPushoutsOfMonos C] [HasAmalgamationProperty C]
    {X Y Z : C} (α : X ⟶ Y) (β : X ⟶ Z) [Mono α] [Mono β] : Mono (pushout.inr α β) :=
  mono_inr_of_isPushout_of_amalgamation (IsPushout.of_hasPushout α β)

/-- If `C` admits pushouts, then `C` has the amalgamation property if and only if both legs of
every pushout of a span of monomorphisms are monomorphisms. -/
theorem hasAmalgamationProperty_iff_pushout_mono (C : Type u) [Category.{v} C] [HasPushouts C] :
    HasAmalgamationProperty C ↔
      ∀ ⦃X Y Z : C⦄ (α : X ⟶ Y) (β : X ⟶ Z) [Mono α] [Mono β],
        Mono (pushout.inl α β) ∧ Mono (pushout.inr α β) := by
  refine ⟨fun _ _ _ _ α β _ _ ↦ ⟨mono_pushout_inl_of_amalgamation α β,
    mono_pushout_inr_of_amalgamation α β⟩, fun h ↦ ⟨fun {_ _ _} α β _ _ ↦ ?_⟩⟩
  exact ⟨pushout α β, pushout.inl α β, pushout.inr α β, (h α β).1, (h α β).2, pushout.condition⟩

/-- Single-leg variant of `hasAmalgamationProperty_iff_pushout_mono`: if `C` admits pushouts, then
`C` has the amalgamation property if and only if `pushout.inl α β` is a monomorphism whenever `α`
and `β` are monomorphisms (stability of monomorphisms under pushouts along monomorphisms). -/
theorem hasAmalgamationProperty_iff_pushout_inl_mono (C : Type u) [Category.{v} C]
    [HasPushouts C] :
    HasAmalgamationProperty C ↔
      ∀ ⦃X Y Z : C⦄ (α : X ⟶ Y) (β : X ⟶ Z) [Mono α] [Mono β], Mono (pushout.inl α β) := by
  rw [hasAmalgamationProperty_iff_pushout_mono]
  refine ⟨fun h _ _ _ α β _ _ ↦ (h α β).1, fun h _ _ _ α β _ _ ↦ ⟨h α β, ?_⟩⟩
  have : Mono (pushout.inl β α) := h β α
  exact mono_of_mono_fac (inr_comp_pushoutSymmetry_hom α β)

/-- A morphism `s : X ⟶ Y` admitting a cokernel pair `pushout s s` is an epimorphism if and only
if the two cokernel pair coprojections `pushout.inl s s` and `pushout.inr s s` are equal. -/
theorem epi_iff_pushout_inl_eq_inr {X Y : C} (s : X ⟶ Y) [HasPushout s s] :
    Epi s ↔ pushout.inl s s = pushout.inr s s := by
  refine ⟨fun _ ↦ (cancel_epi s).mp pushout.condition, fun h ↦ ⟨fun {Z} u v huv ↦ ?_⟩⟩
  have hinl : pushout.inl s s ≫ pushout.desc u v huv = u := pushout.inl_desc u v huv
  have hinr : pushout.inr s s ≫ pushout.desc u v huv = v := pushout.inr_desc u v huv
  rw [← hinl, h, hinr]

end PushoutStability

/-! ### Two-by-two pushout pasting for composable monomorphisms and coregular factorisations -/

section CoregularFactorisation

variable {C : Type u} [Category.{v} C]

/-- Canonical comparison morphism `pushout n n ⟶ pushout (n ≫ k) (n ≫ k)` between the cokernel
pairs of `n` and `n ≫ k` for composable monomorphisms `n : A ⟶ D` and `k : D ⟶ B`. -/
noncomputable def cokernelPairCompMap [HasPushoutsOfMonos C] {A D B : C} (n : A ⟶ D) (k : D ⟶ B)
    [Mono n] [Mono k] : pushout n n ⟶ pushout (n ≫ k) (n ≫ k) :=
  pushout.desc (k ≫ pushout.inl (n ≫ k) (n ≫ k)) (k ≫ pushout.inr (n ≫ k) (n ≫ k))
    (by simp only [← Category.assoc, pushout.condition])

/-- Explicit formula for `cokernelPairCompMap`. -/
theorem cokernelPairCompMap_def [HasPushoutsOfMonos C] {A D B : C} (n : A ⟶ D) (k : D ⟶ B)
    [Mono n] [Mono k] :
    cokernelPairCompMap n k =
      pushout.desc (k ≫ pushout.inl (n ≫ k) (n ≫ k)) (k ≫ pushout.inr (n ≫ k) (n ≫ k))
        (by simp only [← Category.assoc, pushout.condition]) := by
  rfl

/-- Composition of `pushout.inl n n` with `cokernelPairCompMap n k`. -/
@[reassoc (attr := simp)]
theorem inl_cokernelPairCompMap [HasPushoutsOfMonos C] {A D B : C} (n : A ⟶ D) (k : D ⟶ B)
    [Mono n] [Mono k] :
    pushout.inl n n ≫ cokernelPairCompMap n k = k ≫ pushout.inl (n ≫ k) (n ≫ k) :=
  pushout.inl_desc _ _ _

/-- Composition of `pushout.inr n n` with `cokernelPairCompMap n k`. -/
@[reassoc (attr := simp)]
theorem inr_cokernelPairCompMap [HasPushoutsOfMonos C] {A D B : C} (n : A ⟶ D) (k : D ⟶ B)
    [Mono n] [Mono k] :
    pushout.inr n n ≫ cokernelPairCompMap n k = k ≫ pushout.inr (n ≫ k) (n ≫ k) :=
  pushout.inr_desc _ _ _

/-- In a category admitting pushouts of spans of monomorphisms and satisfying the amalgamation
property, the canonical comparison morphism `cokernelPairCompMap n k` between the cokernel pairs
of `n` and `n ≫ k` is a monomorphism whenever `n` and `k` are composable monomorphisms. -/
theorem mono_cokernelPairCompMap [HasPushoutsOfMonos C] [HasAmalgamationProperty C]
    {A D B : C} (n : A ⟶ D) (k : D ⟶ B) [Mono n] [Mono k] :
    Mono (cokernelPairCompMap n k) := by
  let r₁ : D ⟶ pushout n n := pushout.inl n n
  let r₂ : D ⟶ pushout n n := pushout.inr n n
  have hr₁ : Mono r₁ := mono_pushout_inl_of_amalgamation n n
  have hr₂ : Mono r₂ := mono_pushout_inr_of_amalgamation n n
  have sq₁₁ : IsPushout n n r₁ r₂ := IsPushout.of_hasPushout n n
  let v₁₃ : B ⟶ pushout k r₁ := pushout.inl k r₁
  let h₂₂ : pushout n n ⟶ pushout k r₁ := pushout.inr k r₁
  have hv₁₃ : Mono v₁₃ := mono_pushout_inl_of_amalgamation k r₁
  have hh₂₂ : Mono h₂₂ := mono_pushout_inr_of_amalgamation k r₁
  have sq₁₂ : IsPushout k r₁ v₁₃ h₂₂ := IsPushout.of_hasPushout k r₁
  let v₂₂ : pushout n n ⟶ pushout r₂ k := pushout.inl r₂ k
  let h₃₁ : B ⟶ pushout r₂ k := pushout.inr r₂ k
  have hv₂₂ : Mono v₂₂ := mono_pushout_inl_of_amalgamation r₂ k
  have hh₃₁ : Mono h₃₁ := mono_pushout_inr_of_amalgamation r₂ k
  have sq₂₁ : IsPushout r₂ k v₂₂ h₃₁ := IsPushout.of_hasPushout r₂ k
  let v₂₃ : pushout k r₁ ⟶ pushout h₂₂ v₂₂ := pushout.inl h₂₂ v₂₂
  let h₃₂ : pushout r₂ k ⟶ pushout h₂₂ v₂₂ := pushout.inr h₂₂ v₂₂
  have hv₂₃ : Mono v₂₃ := mono_pushout_inl_of_amalgamation h₂₂ v₂₂
  have sq₂₂ : IsPushout h₂₂ v₂₂ v₂₃ h₃₂ := IsPushout.of_hasPushout h₂₂ v₂₂
  have outerSq : IsPushout (n ≫ k) (n ≫ k) (v₁₃ ≫ v₂₃) (h₃₁ ≫ h₃₂) :=
    (sq₁₁.paste_horiz sq₁₂).paste_vert (sq₂₁.paste_horiz sq₂₂)
  have heq : cokernelPairCompMap n k = (h₂₂ ≫ v₂₃) ≫ outerSq.isoPushout.hom := by
    apply pushout.hom_ext
    · calc
        pushout.inl n n ≫ cokernelPairCompMap n k
          = k ≫ pushout.inl (n ≫ k) (n ≫ k) := inl_cokernelPairCompMap n k
        _ = k ≫ (v₁₃ ≫ v₂₃) ≫ outerSq.isoPushout.hom := by rw [outerSq.inl_isoPushout_hom]
        _ = (k ≫ v₁₃) ≫ v₂₃ ≫ outerSq.isoPushout.hom := by simp only [Category.assoc]
        _ = (r₁ ≫ h₂₂) ≫ v₂₃ ≫ outerSq.isoPushout.hom := by rw [sq₁₂.w]
        _ = pushout.inl n n ≫ (h₂₂ ≫ v₂₃) ≫ outerSq.isoPushout.hom := by
          simp only [Category.assoc, r₁]
    · calc
        pushout.inr n n ≫ cokernelPairCompMap n k
          = k ≫ pushout.inr (n ≫ k) (n ≫ k) := inr_cokernelPairCompMap n k
        _ = k ≫ (h₃₁ ≫ h₃₂) ≫ outerSq.isoPushout.hom := by rw [outerSq.inr_isoPushout_hom]
        _ = (k ≫ h₃₁) ≫ h₃₂ ≫ outerSq.isoPushout.hom := by simp only [Category.assoc]
        _ = (r₂ ≫ v₂₂) ≫ h₃₂ ≫ outerSq.isoPushout.hom := by rw [← sq₂₁.w]
        _ = r₂ ≫ (v₂₂ ≫ h₃₂) ≫ outerSq.isoPushout.hom := by simp only [Category.assoc]
        _ = pushout.inr n n ≫ (h₂₂ ≫ v₂₃) ≫ outerSq.isoPushout.hom := by rw [sq₂₂.w]
  rw [heq]
  have : Mono (h₂₂ ≫ v₂₃) := mono_comp h₂₂ v₂₃
  exact mono_comp (h₂₂ ≫ v₂₃) outerSq.isoPushout.hom

/-- In a category admitting pushouts of spans of monomorphisms and satisfying the amalgamation
property, if `n : A ⟶ D` and `k : D ⟶ B` are composable monomorphisms such that `n ≫ k` is an
epimorphism, then `n` is an epimorphism. -/
theorem epi_of_epi_comp_mono_of_amalgamation [HasPushoutsOfMonos C] [HasAmalgamationProperty C]
    {A D B : C} (n : A ⟶ D) (k : D ⟶ B) [Mono n] [Mono k] [Epi (n ≫ k)] : Epi n := by
  have hmono : Mono (cokernelPairCompMap n k) := mono_cokernelPairCompMap n k
  rw [epi_iff_pushout_inl_eq_inr]
  rw [← cancel_mono (cokernelPairCompMap n k), inl_cokernelPairCompMap, inr_cokernelPairCompMap]
  rw [(epi_iff_pushout_inl_eq_inr (n ≫ k)).mp inferInstance]

/-- Coregular factorisation of monomorphisms: in a category admitting equalizers of pairs of
monomorphisms and pushouts of spans of monomorphisms, if the amalgamation property holds, then
every monomorphism `f : A ⟶ B` factors as `f = s ≫ e` where `s` is an epimorphism and `e` is a
regular monomorphism. -/
theorem exists_epi_isRegularMono_factorisation [HasEqualizersOfMonos C] [HasPushoutsOfMonos C]
    [HasAmalgamationProperty C] ⦃A B : C⦄ (f : A ⟶ B) [Mono f] :
    ∃ (E : C) (s : A ⟶ E) (e : E ⟶ B), Epi s ∧ IsRegularMono e ∧ s ≫ e = f := by
  let q₁ : B ⟶ pushout f f := pushout.inl f f
  let q₂ : B ⟶ pushout f f := pushout.inr f f
  have hq₁ : Mono q₁ := mono_pushout_inl_of_amalgamation f f
  have hq₂ : Mono q₂ := mono_pushout_inr_of_amalgamation f f
  let E : C := equalizer q₁ q₂
  let e : E ⟶ B := equalizer.ι q₁ q₂
  let s : A ⟶ E := equalizer.lift f (pushout.condition (f := f) (g := f))
  have hfac : s ≫ e = f := equalizer.lift_ι f (pushout.condition (f := f) (g := f))
  have hs_mono : Mono s := mono_of_mono_fac hfac
  have hsq : IsPushout (s ≫ e) (s ≫ e) q₁ q₂ := by
    simpa only [hfac] using IsPushout.of_hasPushout f f
  let t : pushout s s ⟶ pushout f f := cokernelPairCompMap s e ≫ hsq.isoPushout.inv
  have ht_mono : Mono t := by
    have : Mono (cokernelPairCompMap s e) := mono_cokernelPairCompMap s e
    exact mono_comp (cokernelPairCompMap s e) hsq.isoPushout.inv
  have ht_inl : pushout.inl s s ≫ t = e ≫ q₁ := by
    dsimp [t]
    rw [inl_cokernelPairCompMap_assoc, hsq.inl_isoPushout_inv]
  have ht_inr : pushout.inr s s ≫ t = e ≫ q₂ := by
    dsimp [t]
    rw [inr_cokernelPairCompMap_assoc, hsq.inr_isoPushout_inv]
  have hs_epi : Epi s := by
    rw [epi_iff_pushout_inl_eq_inr, ← cancel_mono t, ht_inl, ht_inr]
    exact equalizer.condition q₁ q₂
  exact ⟨E, s, e, hs_epi, inferInstance, hfac⟩

end CoregularFactorisation

/-! ### Concrete amalgamation instance on `Type v` -/

section TypeInstance

/-- The category `Type v` of sets satisfies the amalgamation property: any span of injective maps
`α : X ⟶ Y` and `β : X ⟶ Z` amalgamates injectively into
`{ y : Y // y ∉ Set.range α } ⊕ X ⊕ { z : Z // z ∉ Set.range β }`. -/
instance hasAmalgamationProperty_type : HasAmalgamationProperty (Type v) where
  exists_amalgamation {X Y Z} α β _ _ := by
    classical
    have hα : Function.Injective α := (mono_iff_injective α).mp inferInstance
    have hβ : Function.Injective β := (mono_iff_injective β).mp inferInstance
    let W : Type v := { y : Y // y ∉ Set.range α } ⊕ X ⊕ { z : Z // z ∉ Set.range β }
    let δFn : Y → W := fun y ↦
      if hy : y ∈ Set.range α then Sum.inr (Sum.inl hy.choose) else Sum.inl ⟨y, hy⟩
    let γFn : Z → W := fun z ↦
      if hz : z ∈ Set.range β then Sum.inr (Sum.inl hz.choose) else Sum.inr (Sum.inr ⟨z, hz⟩)
    have hδ_inj : Function.Injective δFn := by
      intro y₁ y₂ h
      dsimp only [δFn] at h
      split_ifs at h with h₁ h₂
      · injection h with h'
        injection h' with h''
        rw [← h₁.choose_spec, ← h₂.choose_spec, h'']
      · injection h with h'
        exact congr_arg Subtype.val h'
    have hγ_inj : Function.Injective γFn := by
      intro z₁ z₂ h
      dsimp only [γFn] at h
      split_ifs at h with h₁ h₂
      · injection h with h'
        injection h' with h''
        rw [← h₁.choose_spec, ← h₂.choose_spec, h'']
      · injection h with h'
        injection h'
      · injection h with h'
        injection h'
      · injection h with h'
        injection h' with h''
        exact congr_arg Subtype.val h''
    refine ⟨W, TypeCat.ofHom δFn, TypeCat.ofHom γFn,
      (mono_iff_injective _).mpr hδ_inj, (mono_iff_injective _).mpr hγ_inj, ?_⟩
    ext x
    change δFn (α x) = γFn (β x)
    dsimp only [δFn, γFn]
    split_ifs with h₁ h₂
    · exact congr_arg (fun t ↦ Sum.inr (Sum.inl t))
        ((hα h₁.choose_spec).trans (hβ h₂.choose_spec).symm)
    · exact False.elim (h₂ ⟨x, rfl⟩)
    · exact False.elim (h₁ ⟨x, rfl⟩)
    · exact False.elim (h₁ ⟨x, rfl⟩)

end TypeInstance

end Papers.arxiv_2609_15626
