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

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Monad.Adjunction

import PaperLib.CategoryTheory.Adjunction.OverAdjunction
import PaperLib.CategoryTheory.Monad.ComonadicComparison
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Monad.Comonadicity

/-!
# Categorical Codescent Morphisms and Universal Regular Monomorphisms

Develops the categorical theory of precomonadic functors, codescent morphisms, effective codescent
morphisms, and universal regular monomorphisms via coslice cobase-change adjunctions
`Under.pushout p ⊣ Under.map p`, together with the Janelidze–Tholen characterization of codescent
morphisms in categories with equalizers and Eilenberg–Moore coalgebra comparison criteria for
effective codescent morphisms.

## Main declarations

- `Papers.arxiv_2607_22395.IsPrecomonadic`: precomonadicity of a functor `L : C ⥤ D`, together
  with adjunction-independence (`isPrecomonadic_iff_of_adjunction`,
  `isPrecomonadic_iff_full_and_faithful`) and comonadic specialization
  (`isPrecomonadic_of_comonadicLeftAdjoint`).
- `Papers.arxiv_2607_22395.IsCodescent`: codescent morphisms `p : B ⟶ E` defined via
  precomonadicity of `Under.pushout p`, with `isCodescent_iff_fullyFaithful_comparison`,
  `isCodescent_iff_full_and_faithful`, `reflectsIsomorphisms_pushout_of_isCodescent`, and
  `IsCodescent.of_isIso`.
- `Papers.arxiv_2607_22395.IsEffectiveCodescent`: effective codescent morphisms `p : B ⟶ E`
  defined via comonadicity of `Under.pushout p`, with `isEffectiveCodescent_iff`,
  `isEffectiveCodescent_iff_isEquivalence_comparison`, `IsEffectiveCodescent.isCodescent`,
  `IsEffectiveCodescent.of_isIso`, and `isEffectiveCodescent_of_isCodescent_of_essSurj`.
- `Papers.arxiv_2607_22395.IsUniversalRegularMono`: universal regular monomorphisms `p : B ⟶ E`
  whose pushouts along arbitrary morphisms remain regular monomorphisms, with
  `isUniversalRegularMono_iff_pushout_inl`, `isUniversalRegularMono_iff_pushout_inr`,
  `IsUniversalRegularMono.isRegularMono`, and `IsUniversalRegularMono.of_isPushout`.
- `Papers.arxiv_2607_22395.isCodescent_iff_isUniversalRegularMono`: in a category with pushouts
  along `p` and equalizers, `p` is a codescent morphism if and only if `p` is a universal regular
  monomorphism.
- `Papers.arxiv_2607_22395.coalgebraCoaction`,
  `Papers.arxiv_2607_22395.coalgebraComparisonDesc`,
  `Papers.arxiv_2607_22395.coalgebraIsoOfIsIsoDesc`,
  `Papers.arxiv_2607_22395.coalgebraCanonicalDesc`, and
  `Papers.arxiv_2607_22395.isEffectiveCodescent_of_isCodescent_of_forall_isIso_coalgebraDesc`:
  reusable Eilenberg–Moore coalgebra comparison machinery upgrading codescent morphisms to
  effective codescent morphisms.

## Source correspondence

- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Section 1 (line 66):
  coslice change-of-cobase adjunction `Under.pushout p ⊣ Under.map p`, definitions of codescent,
  effective codescent, and universal regular monomorphisms, and the Janelidze–Tholen equivalence
  `isCodescent_iff_isUniversalRegularMono`.
- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Section 2
  (Theorem 2.1 background): coalgebra equalizer and pushout comparison infrastructure for upgrading
  codescent morphisms to effective codescent morphisms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_22395

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

universe v v₁ v₂ u u₁ u₂

/-! ### 1. Precomonadic functors -/

/-- A functor `L : C ⥤ D` is precomonadic if it admits a right adjoint `R : D ⥤ C` whose
Eilenberg–Moore comonad comparison functor `Comonad.comparison adj` is fully faithful. -/
def IsPrecomonadic {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) : Prop :=
  ∃ (R : D ⥤ C) (adj : L ⊣ R), Nonempty (Comonad.comparison adj).FullyFaithful

/-- Definitional unfolding of `IsPrecomonadic`. -/
theorem isPrecomonadic_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) :
    IsPrecomonadic L =
      ∃ (R : D ⥤ C) (adj : L ⊣ R), Nonempty (Comonad.comparison adj).FullyFaithful :=
  rfl

/-- Characterization of `IsPrecomonadic L` by existence of an adjunction with fully faithful
comonad comparison functor. -/
@[simp, grind =]
theorem isPrecomonadic_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) :
    IsPrecomonadic L ↔
      ∃ (R : D ⥤ C) (adj : L ⊣ R), Nonempty (Comonad.comparison adj).FullyFaithful :=
  Iff.rfl

/-- Transport of full faithfulness of `Comonad.comparison` across two right adjoints to the same
left adjoint `L`. -/
private noncomputable def fullyFaithfulComparisonOfAdjunction
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L ⊣ R₁) (adj₂ : L ⊣ R₂)
    (h₁ : (Comonad.comparison adj₁).FullyFaithful) :
    (Comonad.comparison adj₂).FullyFaithful := by
  let φ := Comonad.comonadComparison adj₁ adj₂ (Functor.leftUnitor L)
  have : IsIso φ :=
    Comonad.isIso_comonadComparison_of_isEquivalence adj₁ adj₂ (Functor.leftUnitor L)
  let E := Comonad.coalgebraFunctorOfComonadHom φ
  let hE : E.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful E
  let e : Comonad.comparison adj₁ ⋙ E ≅ Comonad.comparison adj₂ :=
    Comonad.comparisonCompCoalgebraFunctorIso adj₁ adj₂ (Functor.leftUnitor L) ≪≫
      Functor.leftUnitor (Comonad.comparison adj₂)
  exact (h₁.comp hE).ofIso e

/-- For any fixed adjunction `adj : L ⊣ R`, `L` is precomonadic if and only if
`Comonad.comparison adj` admits a `FullyFaithful` structure. -/
theorem isPrecomonadic_iff_of_adjunction {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    IsPrecomonadic L ↔ Nonempty (Comonad.comparison adj).FullyFaithful :=
  ⟨fun ⟨_, adj', ⟨h'⟩⟩ ↦ ⟨fullyFaithfulComparisonOfAdjunction adj' adj h'⟩,
    fun h ↦ ⟨R, adj, h⟩⟩

/-- For any fixed adjunction `adj : L ⊣ R`, `L` is precomonadic if and only if
`Comonad.comparison adj` is both full and faithful. -/
theorem isPrecomonadic_iff_full_and_faithful {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    IsPrecomonadic L ↔ (Comonad.comparison adj).Full ∧ (Comonad.comparison adj).Faithful := by
  rw [isPrecomonadic_iff_of_adjunction adj]
  exact ⟨fun ⟨h⟩ ↦ ⟨h.full, h.faithful⟩,
    fun ⟨_, _⟩ ↦ ⟨Functor.FullyFaithful.ofFullyFaithful (Comonad.comparison adj)⟩⟩

/-- Every comonadic left adjoint is precomonadic. -/
theorem isPrecomonadic_of_comonadicLeftAdjoint {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (L : C ⥤ D) [ComonadicLeftAdjoint L] :
    IsPrecomonadic L :=
  ⟨comonadicRightAdjoint L, comonadicAdjunction L,
    ⟨Functor.FullyFaithful.ofFullyFaithful (Comonad.comparison (comonadicAdjunction L))⟩⟩

/-- Every precomonadic functor is faithful. -/
theorem IsPrecomonadic.faithful {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} (hL : IsPrecomonadic L) :
    L.Faithful := by
  obtain ⟨R, adj, ⟨hFF⟩⟩ := hL
  have : (Comonad.comparison adj).Faithful := hFF.faithful
  exact Functor.Faithful.of_iso (Comonad.comparisonForget adj)

/-- Every precomonadic functor is conservative (reflects isomorphisms). -/
theorem IsPrecomonadic.reflectsIsomorphisms {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} (hL : IsPrecomonadic L) :
    L.ReflectsIsomorphisms := by
  obtain ⟨R, adj, ⟨hFF⟩⟩ := hL
  refine ⟨fun {X Y} f hf ↦ ?_⟩
  have : IsIso (((Comonad.comparison adj).map f).f) := hf
  have : IsIso ((Comonad.comparison adj).map f) :=
    Comonad.coalgebra_iso_of_iso adj.toComonad ((Comonad.comparison adj).map f)
  exact hFF.isIso_of_isIso_map f

/-! ### 2. Codescent and effective codescent morphisms -/

/-- A morphism `p : B ⟶ E` admitting pushouts along `p` is a codescent morphism if the coslice
cobase-change functor `Under.pushout p : Under B ⥤ Under E` is precomonadic. -/
def IsCodescent {C : Type u} [Category.{v} C] {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] :
    Prop :=
  IsPrecomonadic (Under.pushout p)

/-- Definitional unfolding of `IsCodescent`. -/
theorem isCodescent_def {C : Type u} [Category.{v} C] {B E : C} (p : B ⟶ E)
    [HasPushoutsAlong p] :
    IsCodescent p = IsPrecomonadic (Under.pushout p) :=
  rfl

/-- A morphism `p : B ⟶ E` is a codescent morphism if and only if the comonad comparison functor
of `Under.mapPushoutAdj p` is fully faithful. -/
@[simp, grind =]
theorem isCodescent_iff_fullyFaithful_comparison {C : Type u} [Category.{v} C] {B E : C}
    (p : B ⟶ E) [HasPushoutsAlong p] :
    IsCodescent p ↔ Nonempty (Comonad.comparison (Under.mapPushoutAdj p)).FullyFaithful :=
  isPrecomonadic_iff_of_adjunction (Under.mapPushoutAdj p)

/-- A morphism `p : B ⟶ E` is a codescent morphism if and only if
`Comonad.comparison (Under.mapPushoutAdj p)` is full and faithful. -/
theorem isCodescent_iff_full_and_faithful {C : Type u} [Category.{v} C] {B E : C}
    (p : B ⟶ E) [HasPushoutsAlong p] :
    IsCodescent p ↔
      (Comonad.comparison (Under.mapPushoutAdj p)).Full ∧
        (Comonad.comparison (Under.mapPushoutAdj p)).Faithful :=
  isPrecomonadic_iff_full_and_faithful (Under.mapPushoutAdj p)

/-- If `p` is a codescent morphism, `Under.pushout p` is faithful. -/
theorem faithful_pushout_of_isCodescent {C : Type u} [Category.{v} C] {B E : C}
    {p : B ⟶ E} [HasPushoutsAlong p] (hp : IsCodescent p) :
    (Under.pushout p).Faithful :=
  IsPrecomonadic.faithful hp

/-- If `p` is a codescent morphism, `Under.pushout p` reflects isomorphisms. -/
theorem reflectsIsomorphisms_pushout_of_isCodescent {C : Type u} [Category.{v} C] {B E : C}
    {p : B ⟶ E} [HasPushoutsAlong p] (hp : IsCodescent p) :
    (Under.pushout p).ReflectsIsomorphisms :=
  IsPrecomonadic.reflectsIsomorphisms hp

/-- A morphism `p : B ⟶ E` admitting pushouts along `p` is an effective codescent morphism if the
coslice cobase-change functor `Under.pushout p : Under B ⥤ Under E` is comonadic. -/
def IsEffectiveCodescent {C : Type u} [Category.{v} C] {B E : C} (p : B ⟶ E)
    [HasPushoutsAlong p] : Prop :=
  Nonempty (ComonadicLeftAdjoint (Under.pushout p))

/-- Definitional unfolding of `IsEffectiveCodescent`. -/
theorem isEffectiveCodescent_def {C : Type u} [Category.{v} C] {B E : C} (p : B ⟶ E)
    [HasPushoutsAlong p] :
    IsEffectiveCodescent p = Nonempty (ComonadicLeftAdjoint (Under.pushout p)) :=
  rfl

/-- Characterization of `IsEffectiveCodescent p` by nonemptiness of
`ComonadicLeftAdjoint (Under.pushout p)`. -/
@[simp, grind =]
theorem isEffectiveCodescent_iff {C : Type u} [Category.{v} C] {B E : C} (p : B ⟶ E)
    [HasPushoutsAlong p] :
    IsEffectiveCodescent p ↔ Nonempty (ComonadicLeftAdjoint (Under.pushout p)) :=
  Iff.rfl

/-- A morphism `p : B ⟶ E` is an effective codescent morphism if and only if the comonad
comparison functor `Comonad.comparison (Under.mapPushoutAdj p)` is an equivalence of categories. -/
theorem isEffectiveCodescent_iff_isEquivalence_comparison {C : Type u} [Category.{v} C] {B E : C}
    (p : B ⟶ E) [HasPushoutsAlong p] :
    IsEffectiveCodescent p ↔ (Comonad.comparison (Under.mapPushoutAdj p)).IsEquivalence :=
  ⟨fun ⟨_⟩ ↦ Comonad.isEquivalence_comparison_of_comonadicLeftAdjoint (Under.mapPushoutAdj p),
    fun h ↦ ⟨{ R := Under.map p, adj := Under.mapPushoutAdj p, eqv := h }⟩⟩

/-- Every effective codescent morphism is a codescent morphism. -/
theorem IsEffectiveCodescent.isCodescent {C : Type u} [Category.{v} C] {B E : C}
    {p : B ⟶ E} [HasPushoutsAlong p] (hp : IsEffectiveCodescent p) :
    IsCodescent p := by
  obtain ⟨_⟩ := hp
  exact isPrecomonadic_of_comonadicLeftAdjoint (Under.pushout p)

/-- Every isomorphism admitting pushouts along it is an effective codescent morphism. -/
theorem IsEffectiveCodescent.of_isIso {C : Type u} [Category.{v} C] {B E : C}
    (p : B ⟶ E) [HasPushoutsAlong p] [IsIso p] :
    IsEffectiveCodescent p := by
  have : (Under.pushout p).IsEquivalence :=
    (Under.mapPushoutAdj p).isEquivalence_left_of_isEquivalence_right
  have : Coreflective (Under.pushout p) :=
    { R := Under.map p, adj := Under.mapPushoutAdj p }
  exact ⟨inferInstance⟩

/-- Every isomorphism admitting pushouts along it is a codescent morphism. -/
theorem IsCodescent.of_isIso {C : Type u} [Category.{v} C] {B E : C}
    (p : B ⟶ E) [HasPushoutsAlong p] [IsIso p] :
    IsCodescent p :=
  (IsEffectiveCodescent.of_isIso p).isCodescent

/-- A codescent morphism whose comonad comparison functor is essentially surjective is an
effective codescent morphism. -/
theorem isEffectiveCodescent_of_isCodescent_of_essSurj {C : Type u} [Category.{v} C] {B E : C}
    {p : B ⟶ E} [HasPushoutsAlong p] (hp : IsCodescent p)
    (hess : (Comonad.comparison (Under.mapPushoutAdj p)).EssSurj) :
    IsEffectiveCodescent p := by
  obtain ⟨hFull, hFaithful⟩ := (isCodescent_iff_full_and_faithful p).mp hp
  have : (Comonad.comparison (Under.mapPushoutAdj p)).IsEquivalence := {}
  exact (isEffectiveCodescent_iff_isEquivalence_comparison p).mpr this

/-! ### 3. Universal regular monomorphisms -/

/-- A morphism `p : B ⟶ E` is a universal regular monomorphism if `p` is a regular monomorphism
and the pushout of `p` along any morphism `f : B ⟶ A` is again a regular monomorphism. -/
def IsUniversalRegularMono {C : Type u} [Category.{v} C] {B E : C} (p : B ⟶ E) : Prop :=
  IsRegularMono p ∧
    ∀ ⦃A D : C⦄ (f : B ⟶ A) (p' : A ⟶ D) (f' : E ⟶ D), IsPushout p f f' p' → IsRegularMono p'

/-- Definitional unfolding of `IsUniversalRegularMono`. -/
theorem isUniversalRegularMono_def {C : Type u} [Category.{v} C] {B E : C} (p : B ⟶ E) :
    IsUniversalRegularMono p =
      (IsRegularMono p ∧
        ∀ ⦃A D : C⦄ (f : B ⟶ A) (p' : A ⟶ D) (f' : E ⟶ D),
          IsPushout p f f' p' → IsRegularMono p') :=
  rfl

/-- Logical characterization of `IsUniversalRegularMono`. -/
@[simp, grind =]
theorem isUniversalRegularMono_iff {C : Type u} [Category.{v} C] {B E : C} (p : B ⟶ E) :
    IsUniversalRegularMono p ↔
      IsRegularMono p ∧
        ∀ ⦃A D : C⦄ (f : B ⟶ A) (p' : A ⟶ D) (f' : E ⟶ D),
          IsPushout p f f' p' → IsRegularMono p' :=
  Iff.rfl

/-- Constructor for `IsUniversalRegularMono` from regular-monomorphicity of all pushouts along
arbitrary morphisms, recovering `IsRegularMono p` via the vertical identity pushout square. -/
theorem IsUniversalRegularMono.of_forall_isPushout {C : Type u} [Category.{v} C] {B E : C}
    {p : B ⟶ E}
    (h : ∀ ⦃A D : C⦄ (f : B ⟶ A) (p' : A ⟶ D) (f' : E ⟶ D),
      IsPushout p f f' p' → IsRegularMono p') :
    IsUniversalRegularMono p :=
  ⟨h (𝟙 B) p (𝟙 E) (IsPushout.id_vert p), h⟩

/-- Every universal regular monomorphism is a regular monomorphism. -/
theorem IsUniversalRegularMono.isRegularMono {C : Type u} [Category.{v} C] {B E : C}
    {p : B ⟶ E} (hp : IsUniversalRegularMono p) : IsRegularMono p :=
  hp.1

/-- Every universal regular monomorphism is a monomorphism. -/
theorem IsUniversalRegularMono.mono {C : Type u} [Category.{v} C] {B E : C}
    {p : B ⟶ E} (hp : IsUniversalRegularMono p) : Mono p :=
  have := hp.isRegularMono
  (IsRegularMono.getStruct p).mono

/-- Any pushout of a universal regular monomorphism is a regular monomorphism. -/
theorem IsUniversalRegularMono.isRegularMono_of_isPushout {C : Type u} [Category.{v} C]
    {B E A D : C} {p : B ⟶ E} {f : B ⟶ A} {p' : A ⟶ D} {f' : E ⟶ D}
    (hp : IsUniversalRegularMono p) (hpo : IsPushout p f f' p') :
    IsRegularMono p' :=
  hp.2 f p' f' hpo

/-- Universal regular monomorphisms are stable under pushout along any morphism. -/
theorem IsUniversalRegularMono.of_isPushout {C : Type u} [Category.{v} C]
    {B E A D : C} {p : B ⟶ E} {f : B ⟶ A} {p' : A ⟶ D} {f' : E ⟶ D}
    (hp : IsUniversalRegularMono p) (hpo : IsPushout p f f' p') :
    IsUniversalRegularMono p' :=
  IsUniversalRegularMono.of_forall_isPushout fun _ _ g p'' g' hpo' ↦
    hp.2 (f ≫ g) p'' (f' ≫ g') (hpo.paste_vert hpo')

/-- Every isomorphism is a universal regular monomorphism. -/
theorem IsUniversalRegularMono.of_isIso {C : Type u} [Category.{v} C] {B E : C}
    (p : B ⟶ E) [IsIso p] : IsUniversalRegularMono p :=
  IsUniversalRegularMono.of_forall_isPushout fun A D f p' _ hpo ↦ by
    have hpo₀ : IsPushout p f (inv p ≫ f) (𝟙 A) :=
      IsPushout.of_horiz_isIso ⟨by simp⟩
    let e : D ≅ A := hpo.isoIsPushout E A hpo₀
    have hp' : p' ≫ e.hom = 𝟙 A := hpo.inr_isoIsPushout_hom E A hpo₀
    have hep' : e.hom ≫ p' = 𝟙 D := by
      rw [← cancel_mono e.hom, assoc, hp', comp_id, id_comp]
    have : IsIso p' := ⟨⟨e.hom, hp', hep'⟩⟩
    exact ⟨⟨RegularMono.ofIso (asIso p')⟩⟩

/-- When `C` admits pushouts along `p : B ⟶ E`, `p` is a universal regular monomorphism if and
only if for every `f : B ⟶ A`, the first canonical pushout leg `pushout.inl f p : A ⟶ pushout f p`
is a regular monomorphism. -/
theorem isUniversalRegularMono_iff_pushout_inl {C : Type u} [Category.{v} C] {B E : C}
    (p : B ⟶ E) [HasPushoutsAlong p] :
    IsUniversalRegularMono p ↔ ∀ ⦃A : C⦄ (f : B ⟶ A), IsRegularMono (pushout.inl f p) := by
  refine ⟨fun hp A f ↦
      hp.2 f (pushout.inl f p) (pushout.inr f p) (IsPushout.of_hasPushout f p).flip,
    fun h ↦ IsUniversalRegularMono.of_forall_isPushout fun A D f p' _ hpo ↦ ?_⟩
  let e : Arrow.mk (pushout.inl f p) ≅ Arrow.mk p' :=
    Arrow.isoMk (Iso.refl A) hpo.flip.isoPushout.symm (by simp)
  exact ⟨⟨RegularMono.ofArrowIso e (h f).getStruct⟩⟩

/-- In a category with all pushouts, `p : B ⟶ E` is a universal regular monomorphism if and only
if for every `f : B ⟶ A`, the second canonical pushout leg `pushout.inr p f : A ⟶ pushout p f`
is a regular monomorphism. -/
theorem isUniversalRegularMono_iff_pushout_inr {C : Type u} [Category.{v} C] {B E : C}
    (p : B ⟶ E) [HasPushouts C] :
    IsUniversalRegularMono p ↔ ∀ ⦃A : C⦄ (f : B ⟶ A), IsRegularMono (pushout.inr p f) := by
  refine ⟨fun hp A f ↦ hp.2 f (pushout.inr p f) (pushout.inl p f) (IsPushout.of_hasPushout p f),
    fun h ↦ IsUniversalRegularMono.of_forall_isPushout fun A D f p' _ hpo ↦ ?_⟩
  let e : Arrow.mk (pushout.inr p f) ≅ Arrow.mk p' :=
    Arrow.isoMk (Iso.refl A) hpo.isoPushout.symm (by simp)
  exact ⟨⟨RegularMono.ofArrowIso e (h f).getStruct⟩⟩

/-! ### 4. Janelidze–Tholen characterization of codescent morphisms -/

/-- A fork in a category with equalizers is a limit fork if and only if the canonical lift to the
chosen equalizer is an isomorphism. -/
private theorem nonempty_isLimit_fork_iff_isIso_lift {C : Type u₁} [Category.{v₁} C]
    {X Y : C} {u₁ u₂ : X ⟶ Y} [HasEqualizer u₁ u₂] (c : Fork u₁ u₂) :
    Nonempty (IsLimit c) ↔ IsIso (limit.lift (parallelPair u₁ u₂) c) := by
  refine ⟨fun ⟨hc⟩ ↦ ?_, fun hiso ↦ ?_⟩
  · have hEq : limit.lift (parallelPair u₁ u₂) c =
        (IsLimit.conePointUniqueUpToIso (limit.isLimit (parallelPair u₁ u₂)) hc).inv := by
      apply equalizer.hom_ext
      simp
    rw [hEq]
    infer_instance
  · let l : c.pt ⟶ equalizer u₁ u₂ := limit.lift (parallelPair u₁ u₂) c
    have : IsIso l := hiso
    have hl : l ≫ equalizer.ι u₁ u₂ = c.ι := limit.lift_π c .zero
    refine ⟨Fork.IsLimit.mk c (fun s ↦ equalizer.lift s.ι s.condition ≫ inv l)
      (fun s ↦ by rw [assoc, ← hl, IsIso.inv_hom_id_assoc, equalizer.lift_ι])
      (fun s m hm ↦ ?_)⟩
    refine (IsIso.eq_comp_inv l).mpr ?_
    apply equalizer.hom_ext
    rw [assoc, hl, hm, equalizer.lift_ι]

/-- For an adjunction `adj : L ⊣ R` between categories sharing morphism universe `v₁` whose domain
has equalizers, `L` is precomonadic if and only if every unit fork
`Comonad.ComonadicityInternal.unitFork adj Y` is an equalizer fork. -/
private theorem isPrecomonadic_iff_forall_unitFork_isLimit
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₁} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [HasEqualizers C] :
    IsPrecomonadic L ↔
      ∀ (Y : C), Nonempty (IsLimit (Comonad.ComonadicityInternal.unitFork adj Y)) := by
  rw [isPrecomonadic_iff_of_adjunction adj]
  let adjC := Comonad.ComonadicityInternal.comparisonAdjunction adj
  have hUnit : Nonempty (Comonad.comparison adj).FullyFaithful ↔ IsIso adjC.unit :=
    ⟨fun ⟨hFF⟩ ↦ by
      have := hFF.full
      have := hFF.faithful
      exact Adjunction.unit_isIso_of_L_fully_faithful adjC,
      fun _ ↦ ⟨adjC.fullyFaithfulLOfIsIsoUnit⟩⟩
  have hIsoApp : IsIso adjC.unit ↔ ∀ (Y : C), IsIso (adjC.unit.app Y) :=
    ⟨fun _ _ ↦ inferInstance, fun _ ↦ NatIso.isIso_of_isIso_app _⟩
  rw [hUnit, hIsoApp]
  refine forall_congr' fun Y ↦ ?_
  rw [Comonad.ComonadicityInternal.comparisonAdjunction_unit_app]
  exact (nonempty_isLimit_fork_iff_isIso_lift (Comonad.ComonadicityInternal.unitFork adj Y)).symm

/-- If the coslice unit fork of `Under.mapPushoutAdj p` at `Y : Under B` is a limit fork and `C`
has equalizers, then `pushout.inl Y.hom p` is a regular monomorphism in `C`. -/
private theorem isRegularMono_pushout_inl_of_isLimit_unitFork {C : Type u} [Category.{v} C]
    {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] [HasEqualizers C] (Y : Under B)
    (hc : IsLimit (Comonad.ComonadicityInternal.unitFork (Under.mapPushoutAdj p) Y)) :
    IsRegularMono (pushout.inl Y.hom p) := by
  let adj := Under.mapPushoutAdj p
  let f : B ⟶ Y.right := Y.hom
  let f' : E ⟶ pushout f p := pushout.inr f p
  let u₁ := (Under.map p).map ((Under.pushout p).map (adj.unit.app Y))
  let u₂ := adj.unit.app ((Under.map p).obj ((Under.pushout p).obj Y))
  let u₁' : pushout f p ⟶ pushout (p ≫ f') p := u₁.right
  let u₂' : pushout f p ⟶ pushout (p ≫ f') p := u₂.right
  let η : Y.right ⟶ pushout f p := (adj.unit.app Y).right
  have hη_eq : η = pushout.inl Y.hom p :=
    congrArg Under.Hom.right (Under.mapPushoutAdj_unit_app p Y)
  have hcond : η ≫ u₁' = η ≫ u₂' :=
    congrArg Under.Hom.right (Comonad.ComonadicityInternal.unitFork adj Y).condition
  let e : equalizer u₁' u₂' ⟶ pushout f p := equalizer.ι u₁' u₂'
  let m : Y.right ⟶ equalizer u₁' u₂' := equalizer.lift η hcond
  have hm_e : m ≫ e = η := equalizer.lift_ι η hcond
  let E_obj : Under B := Under.mk (Y.hom ≫ m)
  let e_U : E_obj ⟶ (Under.map p).obj ((Under.pushout p).obj Y) :=
    Under.homMk e (by
      change (Y.hom ≫ m) ≫ e = ((Under.map p).obj ((Under.pushout p).obj Y)).hom
      rw [assoc, hm_e]
      exact Under.w (adj.unit.app Y))
  have he_U_cond : e_U ≫ u₁ = e_U ≫ u₂ := by
    ext
    exact equalizer.condition u₁' u₂'
  let r_U : E_obj ⟶ Y := hc.lift (Fork.ofι e_U he_U_cond)
  have hr_U_fac : r_U ≫ adj.unit.app Y = e_U := hc.fac (Fork.ofι e_U he_U_cond) .zero
  let r : equalizer u₁' u₂' ⟶ Y.right := r_U.right
  have hr_η : r ≫ η = e := congrArg Under.Hom.right hr_U_fac
  have hrm : r ≫ m = 𝟙 (equalizer u₁' u₂') := by
    apply equalizer.hom_ext
    change (r ≫ m) ≫ e = 𝟙 (equalizer u₁' u₂') ≫ e
    rw [assoc, hm_e, hr_η, id_comp]
  let m_U : Y ⟶ E_obj := Under.homMk m rfl
  have hmr_U : m_U ≫ r_U = 𝟙 Y := by
    apply Fork.IsLimit.hom_ext hc
    change (m_U ≫ r_U) ≫ adj.unit.app Y = 𝟙 Y ≫ adj.unit.app Y
    rw [assoc, hr_U_fac, id_comp]
    ext
    exact hm_e
  let iso_m : Y.right ≅ equalizer u₁' u₂' :=
    { hom := m
      inv := r
      hom_inv_id := congrArg Under.Hom.right hmr_U
      inv_hom_id := hrm }
  have hArrow : iso_m.symm.hom ≫ pushout.inl Y.hom p = e ≫ (Iso.refl (pushout f p)).hom := by
    change r ≫ pushout.inl Y.hom p = e ≫ 𝟙 (pushout f p)
    rw [← hη_eq, hr_η, comp_id]
  let arrowIso : Arrow.mk e ≅ Arrow.mk (pushout.inl Y.hom p) :=
    Arrow.isoMk iso_m.symm (Iso.refl (pushout f p)) hArrow
  exact ⟨⟨RegularMono.ofArrowIso arrowIso (RegularMono.equalizer u₁' u₂')⟩⟩

/-- If `pushout.inl Y.hom p` is a regular monomorphism in `C`, then the coslice unit fork of
`Under.mapPushoutAdj p` at `Y : Under B` is a limit fork in `Under B`. -/
private noncomputable def isLimitUnitForkOfIsRegularMonoPushoutInl {C : Type u} [Category.{v} C]
    {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] (Y : Under B)
    [IsRegularMono (pushout.inl Y.hom p)] :
    IsLimit (Comonad.ComonadicityInternal.unitFork (Under.mapPushoutAdj p) Y) := by
  let adj := Under.mapPushoutAdj p
  let f : B ⟶ Y.right := Y.hom
  let p' : Y.right ⟶ pushout f p := pushout.inl f p
  let f' : E ⟶ pushout f p := pushout.inr f p
  let hr : RegularMono p' := IsRegularMono.getStruct p'
  let u₁ := (Under.map p).map ((Under.pushout p).map (adj.unit.app Y))
  let u₂ := adj.unit.app ((Under.map p).obj ((Under.pushout p).obj Y))
  let u₁' : pushout f p ⟶ pushout (p ≫ f') p := u₁.right
  let u₂' : pushout f p ⟶ pushout (p ≫ f') p := u₂.right
  let η : Y.right ⟶ pushout f p := (adj.unit.app Y).right
  have hη_eq : η = p' :=
    congrArg Under.Hom.right (Under.mapPushoutAdj_unit_app p Y)
  have hu₂_eq : u₂' = pushout.inl (p ≫ f') p :=
    congrArg Under.Hom.right
      (Under.mapPushoutAdj_unit_app p ((Under.map p).obj ((Under.pushout p).obj Y)))
  have hd_cond : (p ≫ f') ≫ hr.right = p ≫ (f' ≫ hr.left) := by
    rw [← pushout.condition, assoc, ← hr.w, ← assoc, pushout.condition, assoc]
  let d : pushout (p ≫ f') p ⟶ hr.Z := pushout.desc hr.right (f' ≫ hr.left) hd_cond
  have hu₂_d : u₂' ≫ d = hr.right := by
    rw [hu₂_eq, pushout.inl_desc]
  have hu₁_d : u₁' ≫ d = hr.left := by
    apply pushout.hom_ext
    · have hcond : p' ≫ u₁' = p' ≫ u₂' := by
        rw [← hη_eq]
        exact congrArg Under.Hom.right (Comonad.ComonadicityInternal.unitFork adj Y).condition
      change p' ≫ u₁' ≫ d = p' ≫ hr.left
      rw [← assoc, hcond, assoc, hu₂_d, hr.w]
    · have hinr : f' ≫ u₁' = pushout.inr (p ≫ f') p :=
        Under.w ((Under.pushout p).map (adj.unit.app Y))
      change f' ≫ u₁' ≫ d = f' ≫ hr.left
      rw [← assoc, hinr, pushout.inr_desc]
  have hp'_mono : Mono p' := hr.mono
  refine Fork.IsLimit.mk (Comonad.ComonadicityInternal.unitFork adj Y)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm ↦ ?_)
  · let k : s.pt.right ⟶ pushout f p := s.ι.right
    have hs_eq : k ≫ u₁' = k ≫ u₂' := congrArg Under.Hom.right s.condition
    have hs_hr : k ≫ hr.left = k ≫ hr.right := by
      rw [← hu₁_d, ← hu₂_d, ← assoc, hs_eq, assoc]
    let l : s.pt.right ⟶ Y.right := (hr.lift' k hs_hr).1
    have hl : l ≫ p' = k := (hr.lift' k hs_hr).2
    have hlw : s.pt.hom ≫ l = f := by
      have hsw : s.pt.hom ≫ k = p ≫ f' := Under.w s.ι
      rw [← cancel_mono p', assoc, hl]
      exact hsw.trans pushout.condition.symm
    exact (Under.homMk l hlw : s.pt ⟶ Y)
  · ext
    let k : s.pt.right ⟶ pushout f p := s.ι.right
    have hs_eq : k ≫ u₁' = k ≫ u₂' := congrArg Under.Hom.right s.condition
    have hs_hr : k ≫ hr.left = k ≫ hr.right := by
      rw [← hu₁_d, ← hu₂_d, ← assoc, hs_eq, assoc]
    change (hr.lift' k hs_hr).1 ≫ η = k
    rw [hη_eq]
    exact (hr.lift' k hs_hr).2
  · ext
    let k : s.pt.right ⟶ pushout f p := s.ι.right
    have hs_eq : k ≫ u₁' = k ≫ u₂' := congrArg Under.Hom.right s.condition
    have hs_hr : k ≫ hr.left = k ≫ hr.right := by
      rw [← hu₁_d, ← hu₂_d, ← assoc, hs_eq, assoc]
    let mr : s.pt.right ⟶ Y.right := m.right
    have hm' : mr ≫ p' = k := by
      rw [← hη_eq]
      exact congrArg Under.Hom.right hm
    change mr = (hr.lift' k hs_hr).1
    rw [← cancel_mono p', hm', (hr.lift' k hs_hr).2]

/-- Janelidze–Tholen characterization of codescent morphisms: in any category `C` with pushouts
along `p : B ⟶ E` and equalizers, `p` is a codescent morphism if and only if `p` is a universal
regular monomorphism. -/
theorem isCodescent_iff_isUniversalRegularMono {C : Type u} [Category.{v} C] {B E : C}
    (p : B ⟶ E) [HasPushoutsAlong p] [HasEqualizers C] :
    IsCodescent p ↔ IsUniversalRegularMono p := by
  rw [isCodescent_def, isPrecomonadic_iff_forall_unitFork_isLimit (Under.mapPushoutAdj p),
    isUniversalRegularMono_iff_pushout_inl p]
  refine ⟨fun h A f ↦ isRegularMono_pushout_inl_of_isLimit_unitFork p (Under.mk f)
      (h (Under.mk f)).some,
    fun h Y ↦ ?_⟩
  have : IsRegularMono (pushout.inl Y.hom p) := h Y.hom
  exact ⟨isLimitUnitForkOfIsRegularMonoPushoutInl p Y⟩

/-- In a category with pushouts along `p` and equalizers, every codescent morphism is a universal
regular monomorphism. -/
theorem IsCodescent.isUniversalRegularMono {C : Type u} [Category.{v} C] {B E : C}
    {p : B ⟶ E} [HasPushoutsAlong p] [HasEqualizers C] (hp : IsCodescent p) :
    IsUniversalRegularMono p :=
  (isCodescent_iff_isUniversalRegularMono p).mp hp

/-- In a category with pushouts along `p` and equalizers, every universal regular monomorphism is
a codescent morphism. -/
theorem IsUniversalRegularMono.isCodescent {C : Type u} [Category.{v} C] {B E : C}
    {p : B ⟶ E} [HasPushoutsAlong p] [HasEqualizers C] (hp : IsUniversalRegularMono p) :
    IsCodescent p :=
  (isCodescent_iff_isUniversalRegularMono p).mpr hp

/-! ### 5. Eilenberg–Moore coalgebra comparison criteria for effective codescent morphisms -/

section CoalgebraComparison

variable {C : Type u} [Category.{v} C] {B E : C} (p : B ⟶ E) [HasPushoutsAlong p]

/-- Underlying morphism `X.A.right ⟶ pushout (p ≫ X.A.hom) p` of the coalgebra structure map `X.a`
for an Eilenberg–Moore coalgebra `X` of `Under.mapPushoutAdj p`. -/
noncomputable def coalgebraCoaction (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    X.A.right ⟶ pushout (p ≫ X.A.hom) p :=
  X.a.right

/-- Definitional unfolding of `coalgebraCoaction`. -/
theorem coalgebraCoaction_def (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    coalgebraCoaction p X = X.a.right :=
  rfl

/-- Underlying morphism `pushout (p ≫ X.A.hom) p ⟶ X.A.right` of the counit component at `X.A`. -/
noncomputable def coalgebraCounitRight (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    pushout (p ≫ X.A.hom) p ⟶ X.A.right :=
  ((Under.mapPushoutAdj p).counit.app X.A).right

/-- Definitional unfolding of `coalgebraCounitRight`. -/
theorem coalgebraCounitRight_def (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    coalgebraCounitRight p X = ((Under.mapPushoutAdj p).counit.app X.A).right :=
  rfl

/-- Precomposing `coalgebraCounitRight p X` with the first pushout leg yields `𝟙 X.A.right`. -/
@[reassoc (attr := simp, grind =)]
theorem inl_coalgebraCounitRight (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    pushout.inl (p ≫ X.A.hom) p ≫ coalgebraCounitRight p X = 𝟙 X.A.right :=
  PaperLib.CategoryTheory.Under.inl_mapPushoutAdj_counit_app_right p X.A

/-- Precomposing `coalgebraCounitRight p X` with the second pushout leg yields `X.A.hom`. -/
@[reassoc (attr := simp, grind =)]
theorem inr_coalgebraCounitRight (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    pushout.inr (p ≫ X.A.hom) p ≫ coalgebraCounitRight p X = X.A.hom :=
  PaperLib.CategoryTheory.Under.inr_mapPushoutAdj_counit_app_right p X.A

/-- For an Eilenberg–Moore coalgebra `X` of `Under.mapPushoutAdj p`, precomposing
`coalgebraCoaction p X` with `X.A.hom : E ⟶ X.A.right` yields `pushout.inr (p ≫ X.A.hom) p`. -/
@[reassoc (attr := simp, grind =)]
theorem coalgebra_hom_comp_coaction (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    X.A.hom ≫ coalgebraCoaction p X = pushout.inr (p ≫ X.A.hom) p :=
  Under.w X.a

/-- For an Eilenberg–Moore coalgebra `X` of `Under.mapPushoutAdj p`, postcomposing
`coalgebraCoaction p X` with `coalgebraCounitRight p X` yields `𝟙 X.A.right`. -/
@[reassoc (attr := simp, grind =)]
theorem coalgebra_coaction_comp_counitRight (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    coalgebraCoaction p X ≫ coalgebraCounitRight p X = 𝟙 X.A.right :=
  congrArg Under.Hom.right X.counit

/-- Given a coalgebra `X` of `Under.mapPushoutAdj p` and morphisms `f₀ : B ⟶ A₀` and
`i : A₀ ⟶ X.A.right` satisfying `f₀ ≫ i = p ≫ X.A.hom`, the canonical comparison morphism
`pushout f₀ p ⟶ X.A.right` induced by `(i, X.A.hom)`. -/
noncomputable def coalgebraComparisonDesc (X : (Under.mapPushoutAdj p).toComonad.Coalgebra)
    {A₀ : C} (f₀ : B ⟶ A₀) (i : A₀ ⟶ X.A.right) (hf₀ : f₀ ≫ i = p ≫ X.A.hom) :
    pushout f₀ p ⟶ X.A.right :=
  pushout.desc i X.A.hom hf₀

/-- Definitional unfolding of `coalgebraComparisonDesc`. -/
theorem coalgebraComparisonDesc_def (X : (Under.mapPushoutAdj p).toComonad.Coalgebra)
    {A₀ : C} (f₀ : B ⟶ A₀) (i : A₀ ⟶ X.A.right) (hf₀ : f₀ ≫ i = p ≫ X.A.hom) :
    coalgebraComparisonDesc p X f₀ i hf₀ = pushout.desc i X.A.hom hf₀ :=
  rfl

/-- Precomposing `coalgebraComparisonDesc` with `pushout.inl f₀ p` recovers `i`. -/
@[reassoc (attr := simp, grind =)]
theorem inl_coalgebraComparisonDesc (X : (Under.mapPushoutAdj p).toComonad.Coalgebra)
    {A₀ : C} (f₀ : B ⟶ A₀) (i : A₀ ⟶ X.A.right) (hf₀ : f₀ ≫ i = p ≫ X.A.hom) :
    pushout.inl f₀ p ≫ coalgebraComparisonDesc p X f₀ i hf₀ = i :=
  pushout.inl_desc i X.A.hom hf₀

/-- Precomposing `coalgebraComparisonDesc` with `pushout.inr f₀ p` recovers `X.A.hom`. -/
@[reassoc (attr := simp, grind =)]
theorem inr_coalgebraComparisonDesc (X : (Under.mapPushoutAdj p).toComonad.Coalgebra)
    {A₀ : C} (f₀ : B ⟶ A₀) (i : A₀ ⟶ X.A.right) (hf₀ : f₀ ≫ i = p ≫ X.A.hom) :
    pushout.inr f₀ p ≫ coalgebraComparisonDesc p X f₀ i hf₀ = X.A.hom :=
  pushout.inr_desc i X.A.hom hf₀

/-- When `i : A₀ ⟶ X.A.right` equalizes `coalgebraCoaction p X` and `pushout.inl (p ≫ X.A.hom) p`,
postcomposing `coalgebraComparisonDesc` with `coalgebraCoaction p X` coincides with the pushout
along `p` of `i`. -/
theorem coalgebraComparisonDesc_comp_coaction (X : (Under.mapPushoutAdj p).toComonad.Coalgebra)
    {A₀ : C} (f₀ : B ⟶ A₀) (i : A₀ ⟶ X.A.right) (hf₀ : f₀ ≫ i = p ≫ X.A.hom)
    (hi : i ≫ coalgebraCoaction p X = i ≫ pushout.inl (p ≫ X.A.hom) p) :
    coalgebraComparisonDesc p X f₀ i hf₀ ≫ coalgebraCoaction p X =
      (((Under.pushout p).map
        (Under.homMk i hf₀ : Under.mk f₀ ⟶ (Under.map p).obj X.A)).right :
          pushout f₀ p ⟶ pushout (p ≫ X.A.hom) p) := by
  let j : pushout f₀ p ⟶ pushout (p ≫ X.A.hom) p :=
    ((Under.pushout p).map (Under.homMk i hf₀ : Under.mk f₀ ⟶ (Under.map p).obj X.A)).right
  have hj_eq : j = pushout.desc (i ≫ pushout.inl (p ≫ X.A.hom) p) (pushout.inr (p ≫ X.A.hom) p)
      (by rw [← assoc, hf₀, pushout.condition]) := rfl
  change coalgebraComparisonDesc p X f₀ i hf₀ ≫ coalgebraCoaction p X = j
  apply pushout.hom_ext
  · rw [inl_coalgebraComparisonDesc_assoc, hi, hj_eq, pushout.inl_desc]
  · rw [inr_coalgebraComparisonDesc_assoc, coalgebra_hom_comp_coaction, hj_eq, pushout.inr_desc]

/-- When `i : A₀ ⟶ X.A.right` equalizes `coalgebraCoaction p X` and `pushout.inl (p ≫ X.A.hom) p`,
the composite `coalgebraComparisonDesc p X f₀ i hf₀ ≫ coalgebraCoaction p X` fits into a pushout
square with `i` and the two first canonical pushout injections. -/
theorem isPushout_coalgebraComparisonDesc_comp_coaction
    (X : (Under.mapPushoutAdj p).toComonad.Coalgebra)
    {A₀ : C} (f₀ : B ⟶ A₀) (i : A₀ ⟶ X.A.right) (hf₀ : f₀ ≫ i = p ≫ X.A.hom)
    (hi : i ≫ coalgebraCoaction p X = i ≫ pushout.inl (p ≫ X.A.hom) p) :
    IsPushout i (pushout.inl f₀ p) (pushout.inl (p ≫ X.A.hom) p)
      (coalgebraComparisonDesc p X f₀ i hf₀ ≫ coalgebraCoaction p X) := by
  rw [coalgebraComparisonDesc_comp_coaction p X f₀ i hf₀ hi]
  exact PaperLib.CategoryTheory.Under.isPushout_pushout_map_right p
    (Under.homMk i hf₀ : Under.mk f₀ ⟶ (Under.map p).obj X.A)

/-- If `i : A₀ ⟶ X.A.right` equalizes `coalgebraCoaction p X` and `pushout.inl (p ≫ X.A.hom) p` and
`coalgebraComparisonDesc p X f₀ i hf₀` is an isomorphism in `C`, then `X` is canonically isomorphic
as a coalgebra to `(Comonad.comparison (Under.mapPushoutAdj p)).obj (Under.mk f₀)`. -/
noncomputable def coalgebraIsoOfIsIsoDesc (X : (Under.mapPushoutAdj p).toComonad.Coalgebra)
    {A₀ : C} (f₀ : B ⟶ A₀) (i : A₀ ⟶ X.A.right) (hf₀ : f₀ ≫ i = p ≫ X.A.hom)
    (hi : i ≫ coalgebraCoaction p X = i ≫ pushout.inl (p ≫ X.A.hom) p)
    [IsIso (coalgebraComparisonDesc p X f₀ i hf₀)] :
    (Comonad.comparison (Under.mapPushoutAdj p)).obj (Under.mk f₀) ≅ X := by
  let adj := Under.mapPushoutAdj p
  let Y₀ : Under B := Under.mk f₀
  let e₀ : pushout f₀ p ≅ X.A.right := asIso (coalgebraComparisonDesc p X f₀ i hf₀)
  let eψ : ((Under.pushout p).obj Y₀).right ≅ X.A.right :=
    { hom := e₀.hom
      inv := e₀.inv
      hom_inv_id := e₀.hom_inv_id
      inv_hom_id := e₀.inv_hom_id }
  let eA : (Under.pushout p).obj Y₀ ≅ X.A :=
    Under.isoMk eψ (by
      change pushout.inr f₀ p ≫ coalgebraComparisonDesc p X f₀ i hf₀ = X.A.hom
      exact inr_coalgebraComparisonDesc p X f₀ i hf₀)
  refine Comonad.Coalgebra.isoMk eA ?_
  change (Under.pushout p).map (adj.unit.app Y₀) ≫
      (Under.pushout p).map ((Under.map p).map eA.hom) = eA.hom ≫ X.a
  rw [← (Under.pushout p).map_comp]
  have hUnitComp : adj.unit.app Y₀ ≫ (Under.map p).map eA.hom =
      (Under.homMk i hf₀ : Y₀ ⟶ (Under.map p).obj X.A) := by
    ext
    let η₀ : A₀ ⟶ pushout f₀ p := (adj.unit.app Y₀).right
    have hη₀ : η₀ = pushout.inl f₀ p :=
      congrArg Under.Hom.right (Under.mapPushoutAdj_unit_app p Y₀)
    change η₀ ≫ coalgebraComparisonDesc p X f₀ i hf₀ = i
    rw [hη₀]
    exact inl_coalgebraComparisonDesc p X f₀ i hf₀
  rw [hUnitComp]
  ext
  exact (coalgebraComparisonDesc_comp_coaction p X f₀ i hf₀ hi).symm

/-- If `coalgebraComparisonDesc p X f₀ i hf₀` is an isomorphism for `i` equalizing
`coalgebraCoaction p X` and `pushout.inl (p ≫ X.A.hom) p`, then `X` belongs to the essential image
of `Comonad.comparison (Under.mapPushoutAdj p)`. -/
theorem mem_essImage_comparison_of_isIso_desc (X : (Under.mapPushoutAdj p).toComonad.Coalgebra)
    {A₀ : C} (f₀ : B ⟶ A₀) (i : A₀ ⟶ X.A.right) (hf₀ : f₀ ≫ i = p ≫ X.A.hom)
    (hi : i ≫ coalgebraCoaction p X = i ≫ pushout.inl (p ≫ X.A.hom) p)
    [IsIso (coalgebraComparisonDesc p X f₀ i hf₀)] :
    (Comonad.comparison (Under.mapPushoutAdj p)).essImage X :=
  ⟨Under.mk f₀, ⟨coalgebraIsoOfIsIsoDesc p X f₀ i hf₀ hi⟩⟩

section HasEqualizers

variable [HasEqualizers C]

/-- In a category with equalizers, the equalizer inclusion into `X.A.right` of
`coalgebraCoaction p X` and `pushout.inl (p ≫ X.A.hom) p`. -/
noncomputable def coalgebraEqualizerHom (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    equalizer (coalgebraCoaction p X) (pushout.inl (p ≫ X.A.hom) p) ⟶ X.A.right :=
  equalizer.ι (coalgebraCoaction p X) (pushout.inl (p ≫ X.A.hom) p)

/-- Definitional unfolding of `coalgebraEqualizerHom`. -/
theorem coalgebraEqualizerHom_def (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    coalgebraEqualizerHom p X =
      equalizer.ι (coalgebraCoaction p X) (pushout.inl (p ≫ X.A.hom) p) :=
  rfl

/-- `coalgebraEqualizerHom p X` is a regular monomorphism in `C`. -/
instance isRegularMono_coalgebraEqualizerHom (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    IsRegularMono (coalgebraEqualizerHom p X) := by
  rw [coalgebraEqualizerHom_def]
  infer_instance

/-- `coalgebraEqualizerHom p X` equalizes `coalgebraCoaction p X` and
`pushout.inl (p ≫ X.A.hom) p`. -/
@[reassoc]
theorem coalgebraEqualizerHom_condition (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    coalgebraEqualizerHom p X ≫ coalgebraCoaction p X =
      coalgebraEqualizerHom p X ≫ pushout.inl (p ≫ X.A.hom) p :=
  equalizer.condition (coalgebraCoaction p X) (pushout.inl (p ≫ X.A.hom) p)

/-- The canonical lift `B ⟶ equalizer (coalgebraCoaction p X) (pushout.inl (p ≫ X.A.hom) p)` of
`p ≫ X.A.hom`. -/
noncomputable def coalgebraEqualizerLift (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    B ⟶ equalizer (coalgebraCoaction p X) (pushout.inl (p ≫ X.A.hom) p) :=
  equalizer.lift (p ≫ X.A.hom)
    (by rw [assoc, coalgebra_hom_comp_coaction, pushout.condition])

/-- Definitional unfolding of `coalgebraEqualizerLift`. -/
theorem coalgebraEqualizerLift_def (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    coalgebraEqualizerLift p X =
      equalizer.lift (p ≫ X.A.hom)
        (by rw [assoc, coalgebra_hom_comp_coaction, pushout.condition]) :=
  rfl

/-- Composing `coalgebraEqualizerLift p X` with `coalgebraEqualizerHom p X` recovers
`p ≫ X.A.hom`. -/
@[reassoc (attr := simp, grind =)]
theorem coalgebraEqualizerLift_comp_hom (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    coalgebraEqualizerLift p X ≫ coalgebraEqualizerHom p X = p ≫ X.A.hom :=
  equalizer.lift_ι _ _

/-- The canonical comparison morphism `pushout (coalgebraEqualizerLift p X) p ⟶ X.A.right` for an
Eilenberg–Moore coalgebra `X` of `Under.mapPushoutAdj p`. -/
noncomputable def coalgebraCanonicalDesc (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    pushout (coalgebraEqualizerLift p X) p ⟶ X.A.right :=
  coalgebraComparisonDesc p X (coalgebraEqualizerLift p X) (coalgebraEqualizerHom p X)
    (coalgebraEqualizerLift_comp_hom p X)

/-- Definitional unfolding of `coalgebraCanonicalDesc`. -/
theorem coalgebraCanonicalDesc_def (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    coalgebraCanonicalDesc p X =
      coalgebraComparisonDesc p X (coalgebraEqualizerLift p X) (coalgebraEqualizerHom p X)
        (coalgebraEqualizerLift_comp_hom p X) :=
  rfl

/-- Precomposing `coalgebraCanonicalDesc p X` with the first pushout leg gives
`coalgebraEqualizerHom p X`. -/
@[reassoc (attr := simp, grind =)]
theorem inl_coalgebraCanonicalDesc (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    pushout.inl (coalgebraEqualizerLift p X) p ≫ coalgebraCanonicalDesc p X =
      coalgebraEqualizerHom p X :=
  inl_coalgebraComparisonDesc p X _ _ _

/-- Precomposing `coalgebraCanonicalDesc p X` with the second pushout leg gives `X.A.hom`. -/
@[reassoc (attr := simp, grind =)]
theorem inr_coalgebraCanonicalDesc (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    pushout.inr (coalgebraEqualizerLift p X) p ≫ coalgebraCanonicalDesc p X = X.A.hom :=
  inr_coalgebraComparisonDesc p X _ _ _

/-- The composite `coalgebraCanonicalDesc p X ≫ coalgebraCoaction p X` fits into a pushout square
with `coalgebraEqualizerHom p X` and `pushout.inl (coalgebraEqualizerLift p X) p`. -/
theorem isPushout_coalgebraCanonicalDesc_comp_coaction
    (X : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    IsPushout (coalgebraEqualizerHom p X) (pushout.inl (coalgebraEqualizerLift p X) p)
      (pushout.inl (p ≫ X.A.hom) p) (coalgebraCanonicalDesc p X ≫ coalgebraCoaction p X) :=
  isPushout_coalgebraComparisonDesc_comp_coaction p X (coalgebraEqualizerLift p X)
    (coalgebraEqualizerHom p X) (coalgebraEqualizerLift_comp_hom p X)
    (coalgebraEqualizerHom_condition p X)

end HasEqualizers

end CoalgebraComparison

/-- Criterion for effective codescent: if `p` is a codescent morphism and the canonical comparison
morphism `coalgebraCanonicalDesc p X` is an isomorphism in `C` for every coalgebra `X` of
`Under.mapPushoutAdj p`, then `p` is an effective codescent morphism. -/
theorem isEffectiveCodescent_of_isCodescent_of_forall_isIso_coalgebraDesc
    {C : Type u} [Category.{v} C] {B E : C} {p : B ⟶ E}
    [HasPushoutsAlong p] [HasEqualizers C] (hp : IsCodescent p)
    (hIso : ∀ (X : (Under.mapPushoutAdj p).toComonad.Coalgebra),
      IsIso (coalgebraCanonicalDesc p X)) :
    IsEffectiveCodescent p := by
  refine isEffectiveCodescent_of_isCodescent_of_essSurj hp ⟨fun X ↦ ?_⟩
  have : IsIso (coalgebraComparisonDesc p X (coalgebraEqualizerLift p X)
      (coalgebraEqualizerHom p X) (coalgebraEqualizerLift_comp_hom p X)) := hIso X
  exact mem_essImage_comparison_of_isIso_desc p X (coalgebraEqualizerLift p X)
    (coalgebraEqualizerHom p X) (coalgebraEqualizerLift_comp_hom p X)
    (coalgebraEqualizerHom_condition p X)

end Papers.arxiv_2607_22395
