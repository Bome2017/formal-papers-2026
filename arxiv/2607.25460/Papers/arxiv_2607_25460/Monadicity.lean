module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, "Initial algebras from
   constructive ordinals", arXiv:2607.25460, https://arxiv.org/abs/2607.25460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2607_25460.AdamekTheorem
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Criteria for Monadicity and Monadicity of the Forgetful Functor from Algebras

This module formalizes Appendix B ("Criteria for monadicity") and Corollary 3.11 of Benno van
den Berg, *Initial algebras from constructive
ordinals* (`arXiv:2607.25460`). We formalize split
coequalizers in diagrammatic order, establish Beck's monadicity criteria (conservativity and
creation/preservation of split coequalizers) for the forgetful functor from `F`-algebras and from
any split-coequalizer-closed full subcategory thereof, and deduce that the forgetful functor
`Endofunctor.Algebra.forget F : Endofunctor.Algebra F ⥤ C` is monadic whenever `C` is cocomplete
and `F` preserves colimits of shape `⇓ λ` for an inhabited limit ordinal `λ`.

## Main declarations

- `Papers.arxiv_2607_25460.SplitCoequalizerData`: split coequalizer diagram `Z ⇉ Y ⟶ X` with
  sections `s : X ⟶ Y` of `h` and `t : Y ⟶ Z` of `f` satisfying `t ≫ g = h ≫ s`
  (Definition ), together with its equivalence
  `SplitCoequalizerData.equivMathlib` to Mathlib's `CategoryTheory.IsSplitCoequalizer g f h`.
- `Papers.arxiv_2607_25460.reflectsIsomorphisms_forget_algebra`,
  `Papers.arxiv_2607_25460.reflectsIsomorphisms_fullSubcategory_forget`: conservativity of the
  forgetful functor on `F`-algebras and on any full subcategory (Theorem
  (i)).
- `Papers.arxiv_2607_25460.algebraSplitCoequalizerObj`,
  `Papers.arxiv_2607_25460.algebraSplitCoequalizerHom`,
  `Papers.arxiv_2607_25460.algebraSplitCoequalizerIsColimit`,
  `Papers.arxiv_2607_25460.hasCoequalizerOfIsSplitPair_forget_algebra`,
  `Papers.arxiv_2607_25460.preservesColimitOfIsSplitPair_forget_algebra`: creation and
  preservation of split coequalizers in `Endofunctor.Algebra F` (Theorem
  (ii)).
- `Papers.arxiv_2607_25460.monadicOfSplitCoequalizerClosed`: general Beck monadicity criterion
  for any `P : ObjectProperty (Endofunctor.Algebra F)` closed under the split-coequalizer algebra
  whenever `P.ι ⋙ Endofunctor.Algebra.forget F` is a right adjoint.
- `Papers.arxiv_2607_25460.shiftedEndofunctor`,
  `Papers.arxiv_2607_25460.algebraShiftedEndofunctorEquivStructuredArrow`,
  `Papers.arxiv_2607_25460.monadicRightAdjoint_forget_algebra`: monadicity of
  `Endofunctor.Algebra.forget F` for `⇓ λ`-cocontinuous endofunctors on cocomplete categories
  (Corollary 3.11, ).

## Source correspondence

All labels refer to `ordinals.tex` (`arXiv:2607.25460`):
- : `SplitCoequalizerData`,
  `SplitCoequalizerData.toMathlibSplitCoequalizer`, `SplitCoequalizerData.equivMathlib`
- : `reflectsIsomorphisms_forget_algebra`,
  `reflectsIsomorphisms_fullSubcategory_forget`, `algebraSplitCoequalizerObj`,
  `algebraSplitCoequalizerHom`, `algebraSplitCoequalizerIsColimit`,
  `hasCoequalizerOfIsSplitPair_forget_algebra`, `preservesColimitOfIsSplitPair_forget_algebra`,
  `monadicOfSplitCoequalizerClosed`
- : `shiftedEndofunctor`,
  `algebraShiftedEndofunctorEquivStructuredArrow`, `monadicRightAdjoint_forget_algebra`

## Formalization notes

`monadicRightAdjoint_forget_algebra` (Corollary 3.11, ) adds the
sharp hypothesis `Nonempty (Ord.Downset lam)` so that `X ↦ A ⨿ F.obj X` preserves `⇓ λ`-colimits;
without it, Corollary 3.11 fails at `λ = Ord.zero.{0}` (see
`Papers/arxiv_2607_25460/ZeroLimitCounterexamples.lean` and `Papers/arxiv_2607_25460/README.md`).
-/

@[expose] public section

universe w v u

namespace Papers.arxiv_2607_25460

open CategoryTheory Limits

/-! ### Split coequalizers (`Definition `) -/

section SplitCoequalizer

variable {C : Type u} [Category.{v} C]

/-- Definition : a diagram `Z ⇉ Y ⟶ X` with parallel morphisms
`f, g : Z ⟶ Y` and `h : Y ⟶ X` is a *split coequalizer* if `f ≫ h = g ≫ h` and `h` and `f`
have sections `s : X ⟶ Y` and `t : Y ⟶ Z` respectively such that `t ≫ g = h ≫ s`. -/
@[ext]
structure SplitCoequalizerData {Z Y X : C} (f g : Z ⟶ Y) (h : Y ⟶ X) where
  /-- Section `s : X ⟶ Y` of `h`. -/
  s : X ⟶ Y
  /-- Section `t : Y ⟶ Z` of `f`. -/
  t : Y ⟶ Z
  /-- Parallel fork condition `f ≫ h = g ≫ h`. -/
  condition : f ≫ h = g ≫ h := by cat_disch
  /-- `s` is a section of `h`: `s ≫ h = 𝟙 X`. -/
  s_comp_h : s ≫ h = 𝟙 X := by cat_disch
  /-- `t` is a section of `f`: `t ≫ f = 𝟙 Y`. -/
  t_comp_f : t ≫ f = 𝟙 Y := by cat_disch
  /-- Cross-commutation `t ≫ g = h ≫ s`. -/
  t_comp_g : t ≫ g = h ≫ s := by cat_disch

namespace SplitCoequalizerData

attribute [reassoc] condition
attribute [reassoc (attr := simp)] s_comp_h t_comp_f t_comp_g

variable {Z Y X : C} {f g : Z ⟶ Y} {h : Y ⟶ X}

/-- Convert `SplitCoequalizerData f g h` into Mathlib's `CategoryTheory.IsSplitCoequalizer g f h`
by swapping the parallel pair `f` and `g` to align the split-section conventions. -/
@[simps]
def toMathlibSplitCoequalizer (q : SplitCoequalizerData f g h) :
    CategoryTheory.IsSplitCoequalizer g f h where
  rightSection := q.s
  leftSection := q.t
  condition := q.condition.symm
  rightSection_π := q.s_comp_h
  leftSection_bottom := q.t_comp_f
  leftSection_top := q.t_comp_g

/-- Convert Mathlib's `CategoryTheory.IsSplitCoequalizer g f h` into
`SplitCoequalizerData f g h`. -/
@[simps]
def ofMathlibSplitCoequalizer (q : CategoryTheory.IsSplitCoequalizer g f h) :
    SplitCoequalizerData f g h where
  s := q.rightSection
  t := q.leftSection
  condition := q.condition.symm
  s_comp_h := q.rightSection_π
  t_comp_f := q.leftSection_bottom
  t_comp_g := q.leftSection_top

/-- Equivalence between `SplitCoequalizerData f g h` and Mathlib's
`CategoryTheory.IsSplitCoequalizer g f h`. -/
def equivMathlib : SplitCoequalizerData f g h ≃ CategoryTheory.IsSplitCoequalizer g f h where
  toFun := toMathlibSplitCoequalizer
  invFun := ofMathlibSplitCoequalizer
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivMathlib_apply (q : SplitCoequalizerData f g h) :
    equivMathlib q = q.toMathlibSplitCoequalizer :=
  rfl

@[simp]
theorem equivMathlib_symm_apply (q : CategoryTheory.IsSplitCoequalizer g f h) :
    equivMathlib.symm q = ofMathlibSplitCoequalizer q :=
  rfl

/-- Any split coequalizer diagram `SplitCoequalizerData f g h` is a colimit cofork in `C`. -/
def isColimit (q : SplitCoequalizerData f g h) : IsColimit (Cofork.ofπ h q.condition) :=
  Cofork.IsColimit.mk' _ fun c ↦
    ⟨q.s ≫ c.π, by
      dsimp
      rw [← q.t_comp_g_assoc, ← Cofork.condition c, q.t_comp_f_assoc], fun {m} hm ↦ by
      dsimp at hm
      calc m = 𝟙 X ≫ m := (Category.id_comp m).symm
        _ = q.s ≫ (h ≫ m) := by rw [← q.s_comp_h, Category.assoc]
        _ = q.s ≫ c.π := by rw [hm]⟩

end SplitCoequalizerData

end SplitCoequalizer

/-! ### Beck's monadicity criteria for `F`-algebras
(`Theorem `) -/

section MonadicityCriteria

variable {C : Type u} [Category.{v} C]

/-- Theorem (i): the forgetful functor
`Endofunctor.Algebra.forget F : Endofunctor.Algebra F ⥤ C` reflects isomorphisms. -/
theorem reflectsIsomorphisms_forget_algebra (F : C ⥤ C) :
    (Endofunctor.Algebra.forget F).ReflectsIsomorphisms :=
  inferInstance

/-- Theorem (i) for full subcategories: for any property
`P : ObjectProperty (Endofunctor.Algebra F)`, the restricted forgetful functor
`P.ι ⋙ Endofunctor.Algebra.forget F : P.FullSubcategory ⥤ C` reflects isomorphisms. -/
theorem reflectsIsomorphisms_fullSubcategory_forget {F : C ⥤ C}
    (P : ObjectProperty (Endofunctor.Algebra F)) :
    (P.ι ⋙ Endofunctor.Algebra.forget F).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have _ : IsIso ((Endofunctor.Algebra.forget F).map f.hom) := hf
    have h2 : IsIso f.hom := isIso_of_reflects_iso f.hom (Endofunctor.Algebra.forget F)
    exact (P.isIso_hom_iff f).mp h2

section SplitCoequalizerLift

variable {F : C ⥤ C} {Z Y : Endofunctor.Algebra F} {f g : Z ⟶ Y} {X : C} {h : Y.a ⟶ X}
  (q : CategoryTheory.IsSplitCoequalizer
    ((Endofunctor.Algebra.forget F).map f) ((Endofunctor.Algebra.forget F).map g) h)

/-- Theorem (ii) (algebra structure on the split coequalizer):
given a split coequalizer `q` of `Uf, Ug` with vertex `X` and right section `s = q.rightSection`,
equip `X` with the `F`-algebra structure `F.map s ≫ Y.str ≫ h`. -/
@[simps]
def algebraSplitCoequalizerObj : Endofunctor.Algebra F where
  a := X
  str := F.map q.rightSection ≫ Y.str ≫ h

/-- Theorem (ii) (projection morphism in `Endofunctor.Algebra F`):
`h : Y.a ⟶ X` lifts to a morphism of `F`-algebras `Y ⟶ algebraSplitCoequalizerObj q`. -/
@[simps]
def algebraSplitCoequalizerHom : Y ⟶ algebraSplitCoequalizerObj q where
  f := h
  h := by
    let q' : CategoryTheory.IsSplitCoequalizer f.f g.f h := q
    calc F.map h ≫ (F.map q'.rightSection ≫ Y.str ≫ h)
      _ = F.map (h ≫ q'.rightSection) ≫ Y.str ≫ h := by
          rw [← Category.assoc, ← F.map_comp]
      _ = F.map (q'.leftSection ≫ f.f) ≫ Y.str ≫ h := by
          rw [← q'.leftSection_top]
      _ = F.map q'.leftSection ≫ (F.map f.f ≫ Y.str) ≫ h := by
          rw [F.map_comp, Category.assoc, Category.assoc]
      _ = F.map q'.leftSection ≫ Z.str ≫ (g.f ≫ h) := by
          rw [f.h, Category.assoc, q'.condition]
      _ = F.map q'.leftSection ≫ (F.map g.f ≫ Y.str) ≫ h := by
          rw [Category.assoc, ← Category.assoc (Z.str), ← g.h, Category.assoc]
      _ = F.map (q'.leftSection ≫ g.f) ≫ Y.str ≫ h := by
          rw [← Category.assoc, ← Category.assoc, ← F.map_comp, Category.assoc]
      _ = Y.str ≫ h := by
          rw [q'.leftSection_bottom, F.map_id, Category.id_comp]

theorem algebraSplitCoequalizerHom_condition :
    f ≫ algebraSplitCoequalizerHom q = g ≫ algebraSplitCoequalizerHom q := by
  ext
  exact q.condition

/-- The cofork in `Endofunctor.Algebra F` formed by `algebraSplitCoequalizerHom q`. -/
abbrev algebraSplitCoequalizerCofork : Cofork f g :=
  Cofork.ofπ (algebraSplitCoequalizerHom q) (algebraSplitCoequalizerHom_condition q)

/-- Theorem (ii) (universal property in `Endofunctor.Algebra F`):
`algebraSplitCoequalizerHom q` is a coequalizer of `f` and `g` in `Endofunctor.Algebra F`. -/
noncomputable def algebraSplitCoequalizerIsColimit : IsColimit (algebraSplitCoequalizerCofork q) :=
  Cofork.IsColimit.mk' _ fun c ↦ by
    let q' : CategoryTheory.IsSplitCoequalizer f.f g.f h := q
    have hc : f.f ≫ c.π.f = g.f ≫ c.π.f := congrArg Endofunctor.Algebra.Hom.f (Cofork.condition c)
    let l : algebraSplitCoequalizerObj q ⟶ c.pt :=
      { f := q'.rightSection ≫ c.π.f
        h := by
          calc F.map (q'.rightSection ≫ c.π.f) ≫ c.pt.str
            _ = F.map q'.rightSection ≫ (F.map c.π.f ≫ c.pt.str) := by
                rw [F.map_comp, Category.assoc]
            _ = F.map q'.rightSection ≫ Y.str ≫ (h ≫ q'.rightSection) ≫ c.π.f := by
                rw [c.π.h, Category.assoc, ← Category.assoc h, ← q'.leftSection_top,
                  Category.assoc, hc, q'.leftSection_bottom_assoc]
            _ = (F.map q'.rightSection ≫ Y.str ≫ h) ≫ q'.rightSection ≫ c.π.f := by
                simp only [Category.assoc] }
    refine ⟨l, ?_, ?_⟩
    · ext
      calc h ≫ q'.rightSection ≫ c.π.f
        _ = (q'.leftSection ≫ f.f) ≫ c.π.f := by
            rw [← Category.assoc, ← q'.leftSection_top]
        _ = (q'.leftSection ≫ g.f) ≫ c.π.f := by
            rw [Category.assoc, hc, ← Category.assoc]
        _ = c.π.f := by
            rw [q'.leftSection_bottom, Category.id_comp]
    · intro m hm
      ext
      let mf : X ⟶ c.pt.a := m.f
      have hm' : h ≫ mf = c.π.f := congrArg Endofunctor.Algebra.Hom.f hm
      calc mf = 𝟙 X ≫ mf := (Category.id_comp mf).symm
        _ = q'.rightSection ≫ (h ≫ mf) := by rw [← q'.rightSection_π, Category.assoc]
        _ = q'.rightSection ≫ c.π.f := by rw [hm']

/-- The forgetful functor `Endofunctor.Algebra.forget F` maps `algebraSplitCoequalizerCofork q`
to a colimit cofork in `C`. -/
noncomputable def isColimit_mapCocone_algebraSplitCoequalizer :
    IsColimit ((Endofunctor.Algebra.forget F).mapCocone (algebraSplitCoequalizerCofork q)) := by
  have e : q.asCofork ≅
      Cofork.ofπ ((Endofunctor.Algebra.forget F).map (algebraSplitCoequalizerHom q))
        (by simp only [← Functor.map_comp, algebraSplitCoequalizerHom_condition q]) :=
    Cofork.ext (Iso.refl _) (by exact Category.comp_id _)
  exact (isColimitMapCoconeCoforkEquiv (Endofunctor.Algebra.forget F)
    (algebraSplitCoequalizerHom_condition q)).symm (IsColimit.ofIsoColimit q.isCoequalizer e)

end SplitCoequalizerLift

/-- Theorem (ii) (existence): every
`(Endofunctor.Algebra.forget F)`-split pair in `Endofunctor.Algebra F` admits a coequalizer. -/
theorem hasCoequalizerOfIsSplitPair_forget_algebra (F : C ⥤ C) :
    Monad.HasCoequalizerOfIsSplitPair (Endofunctor.Algebra.forget F) where
  out f g _ := by
    let q := HasSplitCoequalizer.isSplitCoequalizer
      ((Endofunctor.Algebra.forget F).map f) ((Endofunctor.Algebra.forget F).map g)
    exact ⟨⟨algebraSplitCoequalizerCofork q, algebraSplitCoequalizerIsColimit q⟩⟩

/-- Theorem (ii) (preservation): `Endofunctor.Algebra.forget F`
preserves coequalizers of `(Endofunctor.Algebra.forget F)`-split pairs. -/
theorem preservesColimitOfIsSplitPair_forget_algebra (F : C ⥤ C) :
    Monad.PreservesColimitOfIsSplitPair (Endofunctor.Algebra.forget F) where
  out f g _ := by
    let q := HasSplitCoequalizer.isSplitCoequalizer
      ((Endofunctor.Algebra.forget F).map f) ((Endofunctor.Algebra.forget F).map g)
    exact preservesColimit_of_preserves_colimit_cocone
      (algebraSplitCoequalizerIsColimit q) (isColimit_mapCocone_algebraSplitCoequalizer q)

section FullSubcategoryMonadicity

variable {F : C ⥤ C}

/-- Creation of split coequalizers in `P.FullSubcategory` when `P` is closed under the
split-coequalizer algebra `F.map q.rightSection ≫ Y.str ≫ h`. -/
theorem hasCoequalizerOfIsSplitPair_fullSubcategory_forget
    (P : ObjectProperty (Endofunctor.Algebra F))
    (hclosed : ∀ {Z Y : Endofunctor.Algebra F} (f g : Z ⟶ Y) {X : C} (h : Y.a ⟶ X)
      (q : CategoryTheory.IsSplitCoequalizer
        ((Endofunctor.Algebra.forget F).map f) ((Endofunctor.Algebra.forget F).map g) h),
      P Y → P (algebraSplitCoequalizerObj q)) :
    Monad.HasCoequalizerOfIsSplitPair (P.ι ⋙ Endofunctor.Algebra.forget F) where
  out {Z Y} f g _ := by
    let q := HasSplitCoequalizer.isSplitCoequalizer
      ((P.ι ⋙ Endofunctor.Algebra.forget F).map f) ((P.ι ⋙ Endofunctor.Algebra.forget F).map g)
    let Xsub : P.FullSubcategory := ⟨algebraSplitCoequalizerObj q, hclosed _ _ _ q Y.property⟩
    let hsub : Y ⟶ Xsub := P.homMk (algebraSplitCoequalizerHom q)
    have hcond : f ≫ hsub = g ≫ hsub := P.hom_ext (algebraSplitCoequalizerHom_condition q)
    have hcolim : IsColimit (Cofork.ofπ hsub hcond) :=
      isColimitOfIsColimitCoforkMap P.ι hcond (algebraSplitCoequalizerIsColimit q)
    exact ⟨⟨Cofork.ofπ hsub hcond, hcolim⟩⟩

/-- Preservation of split coequalizers by `P.ι ⋙ Endofunctor.Algebra.forget F` when `P` is closed
under the split-coequalizer algebra. -/
theorem preservesColimitOfIsSplitPair_fullSubcategory_forget
    (P : ObjectProperty (Endofunctor.Algebra F))
    (hclosed : ∀ {Z Y : Endofunctor.Algebra F} (f g : Z ⟶ Y) {X : C} (h : Y.a ⟶ X)
      (q : CategoryTheory.IsSplitCoequalizer
        ((Endofunctor.Algebra.forget F).map f) ((Endofunctor.Algebra.forget F).map g) h),
      P Y → P (algebraSplitCoequalizerObj q)) :
    Monad.PreservesColimitOfIsSplitPair (P.ι ⋙ Endofunctor.Algebra.forget F) where
  out {Z Y} f g _ := by
    let q := HasSplitCoequalizer.isSplitCoequalizer
      ((P.ι ⋙ Endofunctor.Algebra.forget F).map f) ((P.ι ⋙ Endofunctor.Algebra.forget F).map g)
    let Xsub : P.FullSubcategory := ⟨algebraSplitCoequalizerObj q, hclosed _ _ _ q Y.property⟩
    let hsub : Y ⟶ Xsub := P.homMk (algebraSplitCoequalizerHom q)
    have hcond : f ≫ hsub = g ≫ hsub := P.hom_ext (algebraSplitCoequalizerHom_condition q)
    have hcolim : IsColimit (Cofork.ofπ hsub hcond) :=
      isColimitOfIsColimitCoforkMap P.ι hcond (algebraSplitCoequalizerIsColimit q)
    have e : q.asCofork ≅
        Cofork.ofπ ((P.ι ⋙ Endofunctor.Algebra.forget F).map hsub)
          (by simp only [← Functor.map_comp, hcond]) :=
      Cofork.ext (Iso.refl _) (by exact Category.comp_id _)
    have hmapColim :
        IsColimit ((P.ι ⋙ Endofunctor.Algebra.forget F).mapCocone (Cofork.ofπ hsub hcond)) :=
      (isColimitMapCoconeCoforkEquiv (P.ι ⋙ Endofunctor.Algebra.forget F) hcond).symm
        (IsColimit.ofIsoColimit q.isCoequalizer e)
    exact preservesColimit_of_preserves_colimit_cocone hcolim hmapColim

/-- Beck's monadicity theorem for any `P : ObjectProperty (Endofunctor.Algebra F)` closed under
the split-coequalizer algebra `F.map q.rightSection ≫ Y.str ≫ h`, whenever
`P.ι ⋙ Endofunctor.Algebra.forget F` is a right adjoint. -/
@[instance_reducible]
noncomputable def monadicOfSplitCoequalizerClosed
    (P : ObjectProperty (Endofunctor.Algebra F))
    (hclosed : ∀ {Z Y : Endofunctor.Algebra F} (f g : Z ⟶ Y) {X : C} (h : Y.a ⟶ X)
      (q : CategoryTheory.IsSplitCoequalizer
        ((Endofunctor.Algebra.forget F).map f) ((Endofunctor.Algebra.forget F).map g) h),
      P Y → P (algebraSplitCoequalizerObj q))
    [(P.ι ⋙ Endofunctor.Algebra.forget F).IsRightAdjoint] :
    MonadicRightAdjoint (P.ι ⋙ Endofunctor.Algebra.forget F) :=
  let _ : (P.ι ⋙ Endofunctor.Algebra.forget F).ReflectsIsomorphisms :=
    reflectsIsomorphisms_fullSubcategory_forget P
  let _ : Monad.HasCoequalizerOfIsSplitPair (P.ι ⋙ Endofunctor.Algebra.forget F) :=
    hasCoequalizerOfIsSplitPair_fullSubcategory_forget P hclosed
  let _ : Monad.PreservesColimitOfIsSplitPair (P.ι ⋙ Endofunctor.Algebra.forget F) :=
    preservesColimitOfIsSplitPair_fullSubcategory_forget P hclosed
  Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    (Adjunction.ofIsRightAdjoint (P.ι ⋙ Endofunctor.Algebra.forget F))

end FullSubcategoryMonadicity

end MonadicityCriteria

/-! ### Monadicity of `Endofunctor.Algebra.forget F` (`Corollary `) -/

section MonadicityFAlg

variable {C : Type u} [Category.{v} C]

/-- For an object `A : C` and endofunctor `F : C ⥤ C`, the shifted endofunctor `X ↦ A ⨿ F.obj X`
whose category of algebras is equivalent to `StructuredArrow A (Endofunctor.Algebra.forget F)`. -/
@[simps]
noncomputable def shiftedEndofunctor [HasBinaryCoproducts C] (A : C) (F : C ⥤ C) : C ⥤ C where
  obj X := A ⨿ F.obj X
  map f := coprod.map (𝟙 A) (F.map f)
  map_id X := by rw [F.map_id, coprod.map_id_id]
  map_comp f g := by rw [F.map_comp, coprod.map_id_comp]

/-- When `λ` is an inhabited limit ordinal (so `⇓ λ` is nonempty and directed), taking binary
coproducts with `A` preserves colimits of shape `⇓ λ`. -/
theorem preservesColimitsOfShape_coprodFunctorObj [HasBinaryCoproducts C]
    (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam) (hne : Nonempty (Ord.Downset lam)) (A : C) :
    PreservesColimitsOfShape (Ord.Downset lam) (coprod.functor.obj A) where
  preservesColimit {K} :=
    { preserves := fun {c} hc ↦ by
        obtain ⟨j₀⟩ := hne
        refine ⟨IsColimit.mk ?_ ?_ ?_⟩
        · intro s
          let aMap : A ⟶ s.pt := coprod.inl ≫ s.ι.app j₀
          let c' : Cocone K :=
            { pt := s.pt
              ι :=
                { app := fun j ↦ coprod.inr ≫ s.ι.app j
                  naturality := fun {j₁ j₂} f ↦ by
                    dsimp
                    have hsw : coprod.map (𝟙 A) (K.map f) ≫ s.ι.app j₂ = s.ι.app j₁ := s.w f
                    rw [Category.comp_id, ← Category.assoc, ← coprod.inr_map (𝟙 A) (K.map f),
                      Category.assoc, hsw] } }
          exact coprod.desc aMap (hc.desc c')
        · intro s j
          dsimp
          rw [coprod.map_desc, Category.id_comp, hc.fac]
          obtain ⟨γ, hγl, hjγ, hj₀γ⟩ := hlam j.1 j.2 j₀.1 j₀.2
          let j₃ : Ord.Downset lam := ⟨γ, hγl⟩
          have h1 : coprod.inl ≫ s.ι.app j = coprod.inl ≫ s.ι.app j₃ := by
            have hsw : coprod.map (𝟙 A) (K.map (homOfLE (le_of_lt hjγ : j ≤ j₃))) ≫
                s.ι.app j₃ = s.ι.app j :=
              s.w (homOfLE (le_of_lt hjγ : j ≤ j₃))
            rw [← hsw, ← Category.assoc, coprod.inl_map (𝟙 A) (K.map _), Category.id_comp]
          have h2 : coprod.inl ≫ s.ι.app j₀ = coprod.inl ≫ s.ι.app j₃ := by
            have hsw : coprod.map (𝟙 A) (K.map (homOfLE (le_of_lt hj₀γ : j₀ ≤ j₃))) ≫
                s.ι.app j₃ = s.ι.app j₀ :=
              s.w (homOfLE (le_of_lt hj₀γ : j₀ ≤ j₃))
            rw [← hsw, ← Category.assoc, coprod.inl_map (𝟙 A) (K.map _), Category.id_comp]
          apply coprod.hom_ext
          · simp [h1, h2]
          · simp
        · intro s m hm
          apply coprod.hom_ext
          · simp only [coprod.inl_desc]
            have hm₀ := hm j₀
            dsimp at hm₀
            rw [← hm₀, ← Category.assoc, coprod.inl_map, Category.id_comp]
          · simp only [coprod.inr_desc]
            refine hc.hom_ext fun j ↦ ?_
            dsimp
            rw [hc.fac]
            dsimp only
            have hmj := hm j
            dsimp at hmj
            rw [← Category.assoc, ← coprod.inr_map, Category.assoc, hmj] }

/-- If `λ` is an inhabited limit ordinal and `F` preserves colimits of shape `⇓ λ`, then
`shiftedEndofunctor A F` (`X ↦ A ⨿ F.obj X`) also preserves colimits of shape `⇓ λ`. -/
theorem preservesColimitsOfShape_shiftedEndofunctor [HasBinaryCoproducts C]
    (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam) (hne : Nonempty (Ord.Downset lam))
    (A : C) (F : C ⥤ C) [PreservesColimitsOfShape (Ord.Downset lam) F] :
    PreservesColimitsOfShape (Ord.Downset lam) (shiftedEndofunctor A F) := by
  have : PreservesColimitsOfShape (Ord.Downset lam) (coprod.functor.obj A) :=
    preservesColimitsOfShape_coprodFunctorObj lam hlam hne A
  change PreservesColimitsOfShape (Ord.Downset lam) (F ⋙ coprod.functor.obj A)
  infer_instance

/-- Forward functor from `(X ↦ A ⨿ F.obj X)`-algebras to
`StructuredArrow A (Endofunctor.Algebra.forget F)`. -/
noncomputable def algebraShiftedEndofunctorToStructuredArrow [HasBinaryCoproducts C]
    (A : C) (F : C ⥤ C) :
    Endofunctor.Algebra (shiftedEndofunctor A F) ⥤
      StructuredArrow A (Endofunctor.Algebra.forget F) where
  obj X :=
    StructuredArrow.mk (coprod.inl ≫ X.str :
      A ⟶ (Endofunctor.Algebra.forget F).obj ⟨X.a, coprod.inr ≫ X.str⟩)
  map {X₁ X₂} f :=
    StructuredArrow.homMk
      { f := f.f
        h := by
          let xstr₁ : A ⨿ F.obj X₁.a ⟶ X₁.a := X₁.str
          let xstr₂ : A ⨿ F.obj X₂.a ⟶ X₂.a := X₂.str
          have hfh : coprod.map (𝟙 A) (F.map f.f) ≫ xstr₂ = xstr₁ ≫ f.f := f.h
          change F.map f.f ≫ coprod.inr ≫ xstr₂ = (coprod.inr ≫ xstr₁) ≫ f.f
          rw [← Category.assoc, ← coprod.inr_map (𝟙 A) (F.map f.f), Category.assoc, hfh,
            Category.assoc] }
      (by
        let xstr₁ : A ⨿ F.obj X₁.a ⟶ X₁.a := X₁.str
        let xstr₂ : A ⨿ F.obj X₂.a ⟶ X₂.a := X₂.str
        have hfh : coprod.map (𝟙 A) (F.map f.f) ≫ xstr₂ = xstr₁ ≫ f.f := f.h
        change (coprod.inl ≫ xstr₁) ≫ f.f = coprod.inl ≫ xstr₂
        rw [Category.assoc, ← hfh, ← Category.assoc, coprod.inl_map, Category.id_comp])
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Inverse functor from `StructuredArrow A (Endofunctor.Algebra.forget F)` to
`(X ↦ A ⨿ F.obj X)`-algebras. -/
noncomputable def structuredArrowToAlgebraShiftedEndofunctor [HasBinaryCoproducts C]
    (A : C) (F : C ⥤ C) :
    StructuredArrow A (Endofunctor.Algebra.forget F) ⥤
      Endofunctor.Algebra (shiftedEndofunctor A F) where
  obj Y := Endofunctor.Algebra.mk Y.right.a (coprod.desc Y.hom Y.right.str)
  map {Y₁ Y₂} g :=
    { f := g.right.f
      h := by
        let yhom₁ : A ⟶ Y₁.right.a := Y₁.hom
        let yhom₂ : A ⟶ Y₂.right.a := Y₂.hom
        have hw : yhom₁ ≫ g.right.f = yhom₂ := StructuredArrow.w g
        have hgh : F.map g.right.f ≫ Y₂.right.str = Y₁.right.str ≫ g.right.f := g.right.h
        change coprod.map (𝟙 A) (F.map g.right.f) ≫ coprod.desc yhom₂ Y₂.right.str =
          coprod.desc yhom₁ Y₁.right.str ≫ g.right.f
        apply coprod.hom_ext
        · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc,
            coprod.inl_desc_assoc, hw]
        · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, hgh] }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Equivalence of categories between algebras for `X ↦ A ⨿ F.obj X` and the comma category
`StructuredArrow A (Endofunctor.Algebra.forget F)`. -/
noncomputable def algebraShiftedEndofunctorEquivStructuredArrow [HasBinaryCoproducts C]
    (A : C) (F : C ⥤ C) :
    Endofunctor.Algebra (shiftedEndofunctor A F) ≌
      StructuredArrow A (Endofunctor.Algebra.forget F) where
  functor := algebraShiftedEndofunctorToStructuredArrow A F
  inverse := structuredArrowToAlgebraShiftedEndofunctor A F
  unitIso :=
    NatIso.ofComponents
      (fun X ↦
        let xstr : A ⨿ F.obj X.a ⟶ X.a := X.str
        have hdesc : coprod.desc (coprod.inl ≫ xstr) (coprod.inr ≫ xstr) = xstr := by
          apply coprod.hom_ext <;> simp
        { hom :=
            { f := 𝟙 X.a
              h := by
                change coprod.map (𝟙 A) (F.map (𝟙 X.a)) ≫ coprod.desc (coprod.inl ≫ xstr)
                  (coprod.inr ≫ xstr) = xstr ≫ 𝟙 X.a
                rw [F.map_id, coprod.map_id_id, Category.id_comp, Category.comp_id, hdesc] }
          inv :=
            { f := 𝟙 X.a
              h := by
                change coprod.map (𝟙 A) (F.map (𝟙 X.a)) ≫ xstr =
                  coprod.desc (coprod.inl ≫ xstr) (coprod.inr ≫ xstr) ≫ 𝟙 X.a
                rw [F.map_id, coprod.map_id_id, Category.id_comp, Category.comp_id, hdesc] }
          hom_inv_id := by ext; exact Category.id_comp _
          inv_hom_id := by ext; exact Category.id_comp _ })
      (fun f ↦ by
        ext
        dsimp [algebraShiftedEndofunctorToStructuredArrow,
          structuredArrowToAlgebraShiftedEndofunctor]
        rw [Category.comp_id, Category.id_comp])
  counitIso :=
    NatIso.ofComponents
      (fun Y ↦
        let yhom : A ⟶ Y.right.a := Y.hom
        { hom :=
            { left := 𝟙 _
              right :=
                { f := 𝟙 Y.right.a
                  h := by
                    change F.map (𝟙 Y.right.a) ≫ Y.right.str =
                      (coprod.inr ≫ coprod.desc yhom Y.right.str) ≫ 𝟙 Y.right.a
                    rw [F.map_id, Category.id_comp, Category.comp_id, coprod.inr_desc] }
              w := by
                change 𝟙 A ≫ yhom = (coprod.inl ≫ coprod.desc yhom Y.right.str) ≫ 𝟙 Y.right.a
                rw [Category.id_comp, Category.comp_id, coprod.inl_desc] }
          inv :=
            { left := 𝟙 _
              right :=
                { f := 𝟙 Y.right.a
                  h := by
                    change F.map (𝟙 Y.right.a) ≫ (coprod.inr ≫ coprod.desc yhom Y.right.str) =
                      Y.right.str ≫ 𝟙 Y.right.a
                    rw [F.map_id, Category.id_comp, Category.comp_id, coprod.inr_desc] }
              w := by
                change 𝟙 A ≫ (coprod.inl ≫ coprod.desc yhom Y.right.str) = yhom ≫ 𝟙 Y.right.a
                rw [Category.id_comp, Category.comp_id, coprod.inl_desc] }
          hom_inv_id := by ext; exact Category.id_comp _
          inv_hom_id := by ext; exact Category.id_comp _ })
      (fun g ↦ by
        ext
        dsimp [algebraShiftedEndofunctorToStructuredArrow,
          structuredArrowToAlgebraShiftedEndofunctor]
        rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    ext
    dsimp [NatIso.ofComponents, algebraShiftedEndofunctorToStructuredArrow,
      structuredArrowToAlgebraShiftedEndofunctor]
    rw [Category.comp_id]

private theorem hasBinaryCoproducts_of_hasColimitsOfSize [HasColimitsOfSize.{w, w} C] :
    HasBinaryCoproducts C := by
  have : HasColimitsOfShape (Discrete (ULift.{w} WalkingPair)) C := inferInstance
  exact hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{w})

/-- Existence of an initial object in `StructuredArrow A (Endofunctor.Algebra.forget F)` obtained by
applying Adámek's initial-algebra theorem to `X ↦ A ⨿ F.obj X`. -/
theorem hasInitial_structuredArrow_forget_algebra [HasColimitsOfSize.{w, w} C]
    (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam) (hne : Nonempty (Ord.Downset lam))
    (F : C ⥤ C) [PreservesColimitsOfShape (Ord.Downset lam) F] (A : C) :
    HasInitial (StructuredArrow A (Endofunctor.Algebra.forget F)) := by
  let _ : HasBinaryCoproducts C := hasBinaryCoproducts_of_hasColimitsOfSize.{w}
  let _ : PreservesColimitsOfShape (Ord.Downset lam) (shiftedEndofunctor A F) :=
    preservesColimitsOfShape_shiftedEndofunctor lam hlam hne A F
  obtain ⟨I, ⟨hI⟩⟩ := exists_isInitial_algebra lam hlam (shiftedEndofunctor A F)
  let e := algebraShiftedEndofunctorEquivStructuredArrow A F
  exact (hI.isInitialObj e.functor I).hasInitial

/-- Corollary : if `C` is cocomplete (`HasColimitsOfSize.{w, w} C`),
`λ` is an inhabited limit ordinal (`Ord.IsLimitOrdinal lam` and `Nonempty (Ord.Downset lam)`), and
`F : C ⥤ C` preserves colimits of shape `⇓ λ`, then the forgetful functor
`Endofunctor.Algebra.forget F : Endofunctor.Algebra F ⥤ C` is monadic. -/
@[instance_reducible]
noncomputable def monadicRightAdjoint_forget_algebra [HasColimitsOfSize.{w, w} C]
    (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam) (hne : Nonempty (Ord.Downset lam))
    (F : C ⥤ C) [PreservesColimitsOfShape (Ord.Downset lam) F] :
    MonadicRightAdjoint (Endofunctor.Algebra.forget F) :=
  let _ : ∀ A : C, HasInitial (StructuredArrow A (Endofunctor.Algebra.forget F)) :=
    hasInitial_structuredArrow_forget_algebra lam hlam hne F
  let _ : (Endofunctor.Algebra.forget F).ReflectsIsomorphisms :=
    reflectsIsomorphisms_forget_algebra F
  let _ : Monad.HasCoequalizerOfIsSplitPair (Endofunctor.Algebra.forget F) :=
    hasCoequalizerOfIsSplitPair_forget_algebra F
  let _ : Monad.PreservesColimitOfIsSplitPair (Endofunctor.Algebra.forget F) :=
    preservesColimitOfIsSplitPair_forget_algebra F
  Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    (adjunctionOfStructuredArrowInitials (Endofunctor.Algebra.forget F))

/-- Non-vacuity witness for `monadicRightAdjoint_forget_algebra`: in `Type 0`, for the limit
ordinal `Ord.omega` and any `⇓ Ord.omega`-cocontinuous endofunctor `F : Type 0 ⥤ Type 0`,
`Endofunctor.Algebra.forget F` is a monadic right adjoint. -/
theorem monadicRightAdjoint_forget_algebra_omega_type (F : Type 0 ⥤ Type 0)
    [PreservesColimitsOfShape (Ord.Downset Ord.omega.{0}) F] :
    Nonempty (MonadicRightAdjoint (Endofunctor.Algebra.forget F)) :=
  ⟨monadicRightAdjoint_forget_algebra Ord.omega.{0} Ord.isLimitOrdinal_omega.{0}
    ⟨⟨Ord.ofNat.{0} 0, Ord.ofNat_lt_omega.{0} 0⟩⟩ F⟩

end MonadicityFAlg

end Papers.arxiv_2607_25460
