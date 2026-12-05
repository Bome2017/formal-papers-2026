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

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.Yoneda
public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory
public import Papers.arxiv_2607_25460.ConstructiveOrdinals

/-!
# `λ`-Small Objects and Double-Categorical Algebraic Weak Factorization Systems

This module formalizes Section 6 ("A constructive small object argument", Definition
) of Benno van den Berg, *Initial algebras from constructive
ordinals* (`arXiv:2607.25460`), together with the double-categorical algebraic weak factorization
system (AWFS) foundations from Bourke–Garner (2016) and van den Berg–Bourke–Seip
(`arXiv:2512.11692`) used in Theorem .

## Main declarations

- `Papers.arxiv_2607_25460.IsLambdaSmall`: `λ`-small objects `A` in a category `C`, defined by
  `PreservesColimitsOfShape (Ord.Downset lam) (coyoneda.obj (op A))`
  (Definition ).
- `Papers.arxiv_2607_25460.isLambdaSmall_initial`: any initial object is `λ`-small when `λ` is
  an inhabited constructive limit ordinal.
- `Papers.arxiv_2607_25460.isLambdaSmall_omega_punit`: `PUnit : Type 0` is `Ord.omega.{0}`-small.
- `Papers.arxiv_2607_25460.AlgebraicWeakFactorizationSystem`: algebraic weak factorization
  system `(L, R)` on `C` over a functorial factorization `(Z, i, p)`, equipped with Garner's
  mixed distributive law `distLaw : L ⋙ R ⟶ R ⋙ L`, inducing `toFunctorialFactorizationData` and
  `isWeakFactorizationSystem`.
- `Papers.arxiv_2607_25460.RightLiftingAlg`: category of right `A`-lifting algebras over
  `Arrow C` for a strict double functor `A : StrictDoubleFunctor J (SquareDouble C)`.
- `Papers.arxiv_2607_25460.IsCofibrantlyGeneratedAWFS`: equivalence between Eilenberg–Moore
  `R`-algebras and right `A`-lifting algebras commuting over `Arrow C`.

## Source correspondence

All labels refer to `ordinals.tex` (`arXiv:2607.25460`):
- : `IsLambdaSmall`, `isLambdaSmall_def`, `isLambdaSmall_initial`,
  `isLambdaSmall_omega_punit`
-  (AWFS and double-categorical lifting infrastructure):
  `AlgebraicWeakFactorizationSystem`, `RightLiftingAlg`, `IsCofibrantlyGeneratedAWFS`

## Formalization notes

None in this module (see `GarnerCocontinuity.lean`, `SmallObjectArgument.lean`, and
`ZeroLimitCounterexamples.lean` for `Nonempty (Ord.Downset lam)` in Theorem 6.2).
-/

@[expose] public section

universe w w₁ w₂ w₃ w₄ v u

namespace Papers.arxiv_2607_25460

open CategoryTheory Limits Opposite

/-! ### `λ`-Small Objects (Definition ) -/

section Presentability

/-- Definition : an object `A` in `C` is `λ`-small if the covariant
hom-functor `Hom(A, -) : C ⥤ Type v` preserves colimits of shape `⇓ λ` (`Ord.Downset lam`). -/
def IsLambdaSmall {C : Type u} [Category.{v} C] (lam : Ord.{w}) (A : C) : Prop :=
  PreservesColimitsOfShape (Ord.Downset lam) (coyoneda.obj (op A))

lemma isLambdaSmall_def {C : Type u} [Category.{v} C] (lam : Ord.{w}) (A : C) :
    IsLambdaSmall lam A =
      PreservesColimitsOfShape (Ord.Downset lam) (coyoneda.obj (op A)) :=
  rfl

/-- `λ`-smallness is invariant under isomorphism. -/
theorem isLambdaSmall_of_iso {C : Type u} [Category.{v} C] {lam : Ord.{w}} {A B : C} (e : A ≅ B)
    (hA : IsLambdaSmall lam A) : IsLambdaSmall lam B := by
  have : PreservesColimitsOfShape (Ord.Downset lam) (coyoneda.obj (op A)) := hA
  exact preservesColimitsOfShape_of_natIso (coyoneda.mapIso e.op.symm)

/-- Any initial object `I` in `C` is `λ`-small whenever `λ` is an inhabited limit ordinal. -/
theorem isLambdaSmall_initial {C : Type u} [Category.{v} C] {lam : Ord.{w}}
    (hlam : lam.IsLimitOrdinal) [Nonempty (Ord.Downset lam)]
    {I : C} (hI : IsInitial I) : IsLambdaSmall lam I := by
  rw [isLambdaSmall_def]
  constructor
  intro K
  constructor
  intro c _
  let j₀ : Ord.Downset lam := Classical.arbitrary (Ord.Downset lam)
  refine ⟨⟨fun s ↦ TypeCat.ofHom fun _ ↦ s.ι.app j₀ (hI.to (K.obj j₀)), ?_, ?_⟩⟩
  · intro s j
    ext g
    rw [hI.hom_ext g (hI.to (K.obj j))]
    obtain ⟨k, hk, hj₀k, hjk⟩ := hlam j₀.1 j₀.2 j.1 j.2
    let jk : Ord.Downset lam := ⟨k, hk⟩
    have f₀ : j₀ ⟶ jk := homOfLE (Subtype.mk_le_mk.mpr (le_of_lt hj₀k))
    have fj : j ⟶ jk := homOfLE (Subtype.mk_le_mk.mpr (le_of_lt hjk))
    have w₀ := ConcreteCategory.congr_hom (s.w f₀) (hI.to (K.obj j₀))
    have w₁ := ConcreteCategory.congr_hom (s.w fj) (hI.to (K.obj j))
    change (s.ι.app jk).hom (hI.to (K.obj j₀) ≫ K.map f₀) =
      (s.ι.app j₀).hom (hI.to (K.obj j₀)) at w₀
    change (s.ι.app jk).hom (hI.to (K.obj j) ≫ K.map fj) =
      (s.ι.app j).hom (hI.to (K.obj j)) at w₁
    change (s.ι.app j₀).hom (hI.to (K.obj j₀)) = (s.ι.app j).hom (hI.to (K.obj j))
    rw [← w₀, ← w₁]
    congr 1
    exact hI.hom_ext (hI.to (K.obj j₀) ≫ K.map f₀) (hI.to (K.obj j) ≫ K.map fj)
  · intro s m hm
    ext f
    rw [hI.hom_ext f (hI.to (K.obj j₀) ≫ c.ι.app j₀)]
    exact ConcreteCategory.congr_hom (hm j₀) (hI.to (K.obj j₀))

/-- Concrete non-vacuity witness: `PUnit : Type 0` is `Ord.omega.{0}`-small. -/
theorem isLambdaSmall_omega_punit : IsLambdaSmall Ord.omega.{0} (PUnit : Type 0) := by
  rw [isLambdaSmall_def]
  let iso : 𝟭 (Type 0) ≅ coyoneda.obj (op (PUnit : Type 0)) :=
    NatIso.ofComponents
      (fun X : Type 0 ↦
        { hom := TypeCat.ofHom fun x ↦ TypeCat.ofHom fun _ ↦ x
          inv := TypeCat.ofHom fun f ↦ f.hom PUnit.unit
          hom_inv_id := by ext x; rfl
          inv_hom_id := by
            ext f
            exact congrArg TypeCat.ofHom
              (funext fun (u : (PUnit : Type 0)) ↦ by cases u; rfl) })
      (fun _ ↦ by
        ext x
        exact congrArg TypeCat.ofHom
          (funext fun (u : (PUnit : Type 0)) ↦ by cases u; rfl))
  exact preservesColimitsOfShape_of_natIso iso

end Presentability

/-! ### Algebraic Weak Factorization Systems -/

section AWFS

/-- Endofunctor `L : Arrow C ⥤ Arrow C` induced by the left leg `i : Arrow.leftFunc ⟶ Z` of a
functorial factorization (`f ↦ Arrow.mk (i.app f)`). -/
@[simps]
def functorOfLeft {C : Type u} [Category.{v} C] (Z : Arrow C ⥤ C) (i : Arrow.leftFunc ⟶ Z) :
    Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (i.app f)
  map φ := Arrow.homMk φ.left (Z.map φ) (by simpa using i.naturality φ)

/-- Endofunctor `R : Arrow C ⥤ Arrow C` induced by the right leg `p : Z ⟶ Arrow.rightFunc` of a
functorial factorization (`f ↦ Arrow.mk (p.app f)`). -/
@[simps]
def functorOfRight {C : Type u} [Category.{v} C] (Z : Arrow C ⥤ C) (p : Z ⟶ Arrow.rightFunc) :
    Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (p.app f)
  map φ := Arrow.homMk (Z.map φ) φ.right (by simp)

/-- An algebraic weak factorization system (AWFS) on a category `C` consists of a functorial
factorization `(Z, i, p, fac)` whose induced endofunctors `L, R : Arrow C ⥤ Arrow C` carry a
comonad structure `comonadL` and a monad structure `monadR` with domain/codomain identities and
Garner's canonical mixed distributive law `distLaw : L ⋙ R ⟶ R ⋙ L`. -/
structure AlgebraicWeakFactorizationSystem (C : Type u) [Category.{v} C] where
  /-- Functorial factorization middle object `Z : Arrow C ⥤ C`. -/
  Z : Arrow C ⥤ C
  /-- Left factor natural transformation `i : Arrow.leftFunc ⟶ Z`. -/
  i : Arrow.leftFunc ⟶ Z
  /-- Right factor natural transformation `p : Z ⟶ Arrow.rightFunc`. -/
  p : Z ⟶ Arrow.rightFunc
  /-- Factorization identity `i ≫ p = Arrow.leftToRight`. -/
  fac : i ≫ p = Arrow.leftToRight := by cat_disch
  /-- Comonad `(L, ε, δ)` on `Arrow C` over `f ↦ i.app f`. -/
  comonadL : Comonad (Arrow C)
  /-- Identification of the underlying endofunctor of `comonadL` with `functorOfLeft Z i`. -/
  hL : comonadL.toFunctor = functorOfLeft Z i
  /-- Left component of the counit `ε.app f` is the identity on `f.left`. -/
  ε_left (f : Arrow C) :
    Arrow.leftFunc.map (comonadL.ε.app f) = eqToHom (congrArg (fun F ↦ (F.obj f).left) hL)
  /-- Right component of the counit `ε.app f` is `p.app f`. -/
  ε_right (f : Arrow C) :
    Arrow.rightFunc.map (comonadL.ε.app f) =
      eqToHom (congrArg (fun F ↦ (F.obj f).right) hL) ≫ p.app f
  /-- Left component of the comultiplication `δ.app f` is the identity on `f.left`. -/
  δ_left (f : Arrow C) :
    Arrow.leftFunc.map (comonadL.δ.app f) =
      eqToHom (congrArg (fun F ↦ (F.obj (comonadL.obj f)).left) hL.symm)
  /-- Monad `(R, η, μ)` on `Arrow C` over `f ↦ p.app f`. -/
  monadR : Monad (Arrow C)
  /-- Identification of the underlying endofunctor of `monadR` with `functorOfRight Z p`. -/
  hR : monadR.toFunctor = functorOfRight Z p
  /-- Left component of the unit `η.app f` is `i.app f`. -/
  η_left (f : Arrow C) :
    Arrow.leftFunc.map (monadR.η.app f) =
      i.app f ≫ eqToHom (congrArg (fun F ↦ (F.obj f).left) hR.symm)
  /-- Right component of the unit `η.app f` is the identity on `f.right`. -/
  η_right (f : Arrow C) :
    Arrow.rightFunc.map (monadR.η.app f) = eqToHom (congrArg (fun F ↦ (F.obj f).right) hR.symm)
  /-- Right component of the multiplication `μ.app f` is the identity on `f.right`. -/
  μ_right (f : Arrow C) :
    Arrow.rightFunc.map (monadR.μ.app f) =
      eqToHom (congrArg (fun F ↦ (F.obj (monadR.obj f)).right) hR)
  /-- Mixed distributive law `Δ : L ∘ R ⟶ R ∘ L` (`monadR ⋙ comonadL ⟶ comonadL ⋙ monadR`)
  of `comonadL` over `monadR`. -/
  distLaw : monadR.toFunctor ⋙ comonadL.toFunctor ⟶ comonadL.toFunctor ⋙ monadR.toFunctor
  /-- Compatibility of `distLaw` with the counit `ε` of `comonadL`: `Δ_f ≫ R(ε_f) = ε_{R f}`. -/
  distLaw_counit (f : Arrow C) :
    distLaw.app f ≫ monadR.toFunctor.map (comonadL.ε.app f) = comonadL.ε.app (monadR.obj f)
  /-- Compatibility of `distLaw` with the comultiplication `δ` of `comonadL`:
  `Δ_f ≫ R(δ_f) = δ_{R f} ≫ L(Δ_f) ≫ Δ_{L f}`. -/
  distLaw_comult (f : Arrow C) :
    distLaw.app f ≫ monadR.toFunctor.map (comonadL.δ.app f) =
      comonadL.δ.app (monadR.obj f) ≫ comonadL.toFunctor.map (distLaw.app f) ≫
        distLaw.app (comonadL.obj f)
  /-- Compatibility of `distLaw` with the unit `η` of `monadR`: `L(η_f) ≫ Δ_f = η_{L f}`. -/
  distLaw_unit (f : Arrow C) :
    comonadL.toFunctor.map (monadR.η.app f) ≫ distLaw.app f = monadR.η.app (comonadL.obj f)
  /-- Compatibility of `distLaw` with the multiplication `μ` of `monadR`:
  `L(μ_f) ≫ Δ_f = Δ_{R f} ≫ R(Δ_f) ≫ μ_{L f}`. -/
  distLaw_mult (f : Arrow C) :
    comonadL.toFunctor.map (monadR.μ.app f) ≫ distLaw.app f =
      distLaw.app (monadR.obj f) ≫ monadR.toFunctor.map (distLaw.app f) ≫
        monadR.μ.app (comonadL.obj f)
  /-- Left component of Garner's canonical distributive law `Δ_f` equals the right component of
  `δ_f` (`(comonadL.δ.app f).right`) after transporting endpoints along `hL` and `hR`. -/
  distLaw_left (f : Arrow C) :
    Arrow.leftFunc.map (distLaw.app f) =
      eqToHom (congrArg (fun F ↦ (F.obj (monadR.obj f)).left) hL) ≫
        eqToHom (congrArg (fun F ↦ (F.obj f).left) hR) ≫
          Arrow.rightFunc.map (eqToHom (congrArg (fun F ↦ F.obj f) hL.symm) ≫
            comonadL.δ.app f ≫
              eqToHom (congrArg (fun F ↦ F.obj (F.obj f)) hL)) ≫
            Z.map (eqToHom (congrArg (fun F ↦ F.obj f) hL.symm)) ≫
              eqToHom (congrArg (fun F ↦ (F.obj (comonadL.obj f)).left) hR.symm)
  /-- Right component of Garner's canonical distributive law `Δ_f` equals the left component of
  `μ_f` (`(monadR.μ.app f).left`) after transporting endpoints along `hL` and `hR`. -/
  distLaw_right (f : Arrow C) :
    Arrow.rightFunc.map (distLaw.app f) =
      eqToHom (congrArg (fun F ↦ (F.obj (monadR.obj f)).right) hL) ≫
        Z.map (eqToHom (congrArg (fun F ↦ F.obj f) hR)) ≫
          Arrow.leftFunc.map (eqToHom (congrArg (fun F ↦ F.obj (F.obj f)) hR.symm) ≫
            monadR.μ.app f ≫
              eqToHom (congrArg (fun F ↦ F.obj f) hR)) ≫
            eqToHom (congrArg (fun F ↦ (F.obj f).right) hL.symm) ≫
              eqToHom (congrArg (fun F ↦ (F.obj (comonadL.obj f)).right) hR.symm)

namespace AlgebraicWeakFactorizationSystem

variable {C : Type u} [Category.{v} C] (awfs : AlgebraicWeakFactorizationSystem C)

/-- Induced left endofunctor `L : Arrow C ⥤ Arrow C` (`f ↦ Arrow.mk (awfs.i.app f)`). -/
abbrev functorL : Arrow C ⥤ Arrow C := functorOfLeft awfs.Z awfs.i

/-- Induced right endofunctor `R : Arrow C ⥤ Arrow C` (`f ↦ Arrow.mk (awfs.p.app f)`). -/
abbrev functorR : Arrow C ⥤ Arrow C := functorOfRight awfs.Z awfs.p

@[reassoc (attr := simp)]
lemma fac_app (f : Arrow C) : awfs.i.app f ≫ awfs.p.app f = f.hom := by
  rw [← NatTrans.comp_app, awfs.fac, Arrow.leftToRight_app]

/-- Class of morphisms admitting a `comonadL`-coalgebra structure. -/
def leftClass : MorphismProperty C :=
  fun _ _ g ↦ Nonempty { c : Comonad.Coalgebra awfs.comonadL // c.A = Arrow.mk g }

/-- Class of morphisms admitting a `monadR`-algebra structure. -/
def rightClass : MorphismProperty C :=
  fun _ _ f ↦ Nonempty { a : Monad.Algebra awfs.monadR // a.A = Arrow.mk f }

/-- Transport a `comonadL`-coalgebra along an equality of underlying arrows. -/
def coalgebraOfEq (c : Comonad.Coalgebra awfs.comonadL) {g : Arrow C} (h : c.A = g) :
    Comonad.Coalgebra awfs.comonadL where
  A := g
  a := eqToHom h.symm ≫ c.a ≫ awfs.comonadL.map (eqToHom h)
  counit := by simp [c.counit_assoc]
  coassoc := by simp [c.coassoc_assoc]

/-- Transport a `monadR`-algebra along an equality of underlying arrows. -/
def algebraOfEq (a : Monad.Algebra awfs.monadR) {f : Arrow C} (h : a.A = f) :
    Monad.Algebra awfs.monadR where
  A := f
  a := awfs.monadR.map (eqToHom h.symm) ≫ a.a ≫ eqToHom h
  unit := by
    erw [← awfs.monadR.η.naturality_assoc (eqToHom h.symm), a.unit_assoc]
    simp
  assoc := by
    simp only [Functor.map_comp, Category.assoc]
    erw [← awfs.monadR.μ.naturality_assoc (eqToHom h.symm), a.assoc_assoc]
    simp

/-- Every left factor `awfs.i.app f` carries the cofree `comonadL`-coalgebra structure. -/
lemma i_mem_leftClass (f : Arrow C) : awfs.leftClass (awfs.i.app f) :=
  ⟨⟨awfs.coalgebraOfEq ((Comonad.cofree awfs.comonadL).obj f)
    (Functor.congr_obj awfs.hL f), by dsimp [coalgebraOfEq]; rfl⟩⟩

/-- Every right factor `awfs.p.app f` carries the free `monadR`-algebra structure. -/
lemma p_mem_rightClass (f : Arrow C) : awfs.rightClass (awfs.p.app f) :=
  ⟨⟨awfs.algebraOfEq ((Monad.free awfs.monadR).obj f)
    (Functor.congr_obj awfs.hR f), by dsimp [algebraOfEq]; rfl⟩⟩

/-- Underlying `FunctorialFactorizationData` on `C` for `(awfs.leftClass, awfs.rightClass)`. -/
def toFunctorialFactorizationData :
    MorphismProperty.FunctorialFactorizationData awfs.leftClass awfs.rightClass where
  Z := awfs.Z
  i := awfs.i
  p := awfs.p
  fac := awfs.fac
  hi := awfs.i_mem_leftClass
  hp := awfs.p_mem_rightClass

/-- Every `comonadL`-coalgebra has the left lifting property against every `monadR`-algebra. -/
theorem hasLiftingProperty_of_coalgebra_of_algebra
    (c : Comonad.Coalgebra awfs.comonadL) (a : Monad.Algebra awfs.monadR) :
    HasLiftingProperty c.A.hom a.A.hom where
  sq_hasLift {u v} sq := by
    let g := c.A
    let f := a.A
    let hLg : awfs.comonadL.obj g = awfs.functorL.obj g := Functor.congr_obj awfs.hL g
    let hRf : awfs.monadR.obj f = awfs.functorR.obj f := Functor.congr_obj awfs.hR f
    let c' : g ⟶ awfs.functorL.obj g := c.a ≫ eqToHom hLg
    let a' : awfs.functorR.obj f ⟶ f := eqToHom hRf.symm ≫ a.a
    have hc_counit : c' ≫ eqToHom hLg.symm ≫ awfs.comonadL.ε.app g = 𝟙 g := by
      dsimp [c']
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, c.counit]
    have ha_unit : awfs.monadR.η.app f ≫ eqToHom hRf ≫ a' = 𝟙 f := by
      dsimp [a']
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, a.unit]
    have hc_left : c'.left = 𝟙 g.left := by
      have h1 := congrArg Arrow.Hom.left hc_counit
      have h2 : Arrow.leftFunc.map (eqToHom hLg.symm) ≫
          Arrow.leftFunc.map (awfs.comonadL.ε.app g) = 𝟙 (awfs.functorL.obj g).left := by
        erw [awfs.ε_left g, eqToHom_map, eqToHom_trans, eqToHom_refl]; rfl
      dsimp only [Arrow.leftFunc] at h2
      simp only [Arrow.comp_left, Arrow.id_left] at h1
      erw [h2, Category.comp_id] at h1
      exact h1
    have hc_right : c'.right ≫ awfs.p.app g = 𝟙 g.right := by
      have h1 := congrArg Arrow.Hom.right hc_counit
      have h2 : Arrow.rightFunc.map (eqToHom hLg.symm) ≫
          Arrow.rightFunc.map (awfs.comonadL.ε.app g) = awfs.p.app g := by
        erw [awfs.ε_right g, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      dsimp only [Arrow.rightFunc] at h2
      simp only [Arrow.comp_right, Arrow.id_right] at h1
      rw [h2] at h1
      exact h1
    have ha_left : awfs.i.app f ≫ a'.left = 𝟙 f.left := by
      have h1 := congrArg Arrow.Hom.left ha_unit
      have h2 : Arrow.leftFunc.map (awfs.monadR.η.app f) ≫
          Arrow.leftFunc.map (eqToHom hRf) = awfs.i.app f := by
        erw [awfs.η_left f, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
      dsimp only [Arrow.leftFunc] at h2
      simp only [Arrow.comp_left, Arrow.id_left, ← Category.assoc] at h1
      rw [h2] at h1
      exact h1
    have ha_right : a'.right = 𝟙 f.right := by
      have h1 := congrArg Arrow.Hom.right ha_unit
      have h2 : Arrow.rightFunc.map (awfs.monadR.η.app f) ≫
          Arrow.rightFunc.map (eqToHom hRf) = 𝟙 (awfs.functorR.obj f).right := by
        erw [awfs.η_right f, eqToHom_map, eqToHom_trans, eqToHom_refl]; rfl
      dsimp only [Arrow.rightFunc] at h2
      simp only [Arrow.comp_right, Arrow.id_right, ← Category.assoc] at h1
      erw [h2, Category.id_comp] at h1
      exact h1
    have hc_w : g.hom ≫ c'.right = awfs.i.app g := by
      have hw := c'.w
      erw [hc_left, Category.id_comp] at hw
      exact hw.symm
    have ha_w : a'.left ≫ f.hom = awfs.p.app f := by
      have hw := a'.w
      erw [ha_right, Category.comp_id] at hw
      exact hw
    let φ : g ⟶ f := Arrow.homMk u v sq.w
    refine ⟨⟨c'.right ≫ awfs.Z.map φ ≫ a'.left, ?_, ?_⟩⟩
    · erw [← Category.assoc, hc_w, ← Category.assoc (awfs.i.app g), ← awfs.i.naturality φ,
        Category.assoc, ha_left, Category.comp_id]
      rfl
    · have hmid : (awfs.Z.map φ ≫ a'.left) ≫ f.hom = awfs.p.app g ≫ v := by
        erw [Category.assoc, ha_w, ← awfs.p.naturality φ]
      have hgoal : (c'.right ≫ awfs.Z.map φ ≫ a'.left) ≫ f.hom =
          (c'.right ≫ awfs.p.app g) ≫ v := by
        calc (c'.right ≫ awfs.Z.map φ ≫ a'.left) ≫ f.hom
          _ = c'.right ≫ ((awfs.Z.map φ ≫ a'.left) ≫ f.hom) := Category.assoc _ _ _
          _ = c'.right ≫ (awfs.p.app g ≫ v) := by erw [hmid]; rfl
          _ = (c'.right ≫ awfs.p.app g) ≫ v := (Category.assoc _ _ _).symm
      change (c'.right ≫ awfs.Z.map φ ≫ a'.left) ≫ f.hom = v
      erw [hgoal, hc_right]
      exact Category.id_comp v

/-- Every morphism in `awfs.leftClass` has the left lifting property against every morphism in
`awfs.rightClass`. -/
theorem hasLiftingProperty_of_leftClass_of_rightClass
    {A B X Y : C} (g : A ⟶ B) (f : X ⟶ Y) (hg : awfs.leftClass g) (hf : awfs.rightClass f) :
    HasLiftingProperty g f := by
  exact awfs.hasLiftingProperty_of_coalgebra_of_algebra
    (awfs.coalgebraOfEq (Classical.choice hg).1 (Classical.choice hg).2)
    (awfs.algebraOfEq (Classical.choice hf).1 (Classical.choice hf).2)

/-- The underlying weak factorization system `(awfs.rightClass.llp, awfs.leftClass.rlp)` induced
by `awfs` on `C` (Bourke–Garner 2016, Proposition 2.4). -/
theorem isWeakFactorizationSystem :
    MorphismProperty.IsWeakFactorizationSystem awfs.rightClass.llp awfs.leftClass.rlp := by
  have hle₁ : awfs.leftClass ≤ awfs.rightClass.llp :=
    fun _ _ _ hg _ _ _ hf ↦ awfs.hasLiftingProperty_of_leftClass_of_rightClass _ _ hg hf
  have hle₂ : awfs.rightClass ≤ awfs.leftClass.rlp :=
    (MorphismProperty.le_llp_iff_le_rlp _ _).1 hle₁
  have : MorphismProperty.HasFactorization awfs.rightClass.llp awfs.leftClass.rlp :=
    ⟨fun f ↦ ⟨(awfs.toFunctorialFactorizationData.ofLE hle₁ hle₂).factorizationData f⟩⟩
  refine MorphismProperty.IsWeakFactorizationSystem.mk'
    (W₁ := awfs.rightClass.llp) (W₂ := awfs.leftClass.rlp) fun {A B X Y} g f hg hf ↦ ?_
  have hfac := awfs.toFunctorialFactorizationData.factorizationData g
  have : HasLiftingProperty g hfac.p := hg _ hfac.hp
  have hret : RetractArrow g hfac.i := RetractArrow.ofLeftLiftingProperty hfac.fac
  have : HasLiftingProperty hfac.i f := hf _ hfac.hi
  exact hret.leftLiftingProperty f

/-- Concrete non-vacuity witness: the trivial AWFS on any category `C` factoring `f = 𝟙 X ≫ f`. -/
def trivial (C : Type u) [Category.{v} C] : AlgebraicWeakFactorizationSystem C where
  Z := Arrow.leftFunc
  i := 𝟙 Arrow.leftFunc
  p := Arrow.leftToRight
  comonadL :=
    { toFunctor := functorOfLeft Arrow.leftFunc (𝟙 Arrow.leftFunc)
      ε :=
        { app := fun f ↦ Arrow.homMk (𝟙 f.left) f.hom
          naturality := fun _ _ φ ↦ Arrow.hom_ext _ _
            (by dsimp [functorOfLeft]; erw [Category.id_comp, Category.comp_id])
            (by dsimp [functorOfLeft]; exact φ.w) }
      δ :=
        { app := fun f ↦ 𝟙 (Arrow.mk (𝟙 f.left))
          naturality := fun _ _ _ ↦ Arrow.hom_ext _ _
            (by dsimp [functorOfLeft]; erw [Category.id_comp, Category.comp_id])
            (by dsimp [functorOfLeft]; erw [Category.id_comp, Category.comp_id]) }
      coassoc := fun _ ↦ Arrow.hom_ext _ _
        (by erw [Category.id_comp]) (by erw [Category.id_comp])
      left_counit := fun _ ↦ Arrow.hom_ext _ _
        (by dsimp [functorOfLeft]; erw [Category.id_comp]; rfl)
        (by dsimp [functorOfLeft]; erw [Category.id_comp]; rfl)
      right_counit := fun _ ↦ Arrow.hom_ext _ _
        (by dsimp [functorOfLeft]; erw [Category.id_comp]; rfl)
        (by dsimp [functorOfLeft]; erw [Category.id_comp]; rfl) }
  hL := rfl
  ε_left _ := rfl
  ε_right _ := (Category.id_comp _).symm
  δ_left _ := rfl
  monadR :=
    { toFunctor := functorOfRight Arrow.leftFunc Arrow.leftToRight
      η :=
        { app := fun f ↦ 𝟙 f
          naturality := fun _ _ _ ↦ Arrow.hom_ext _ _
            (by dsimp [functorOfRight]; erw [Category.id_comp, Category.comp_id]; rfl)
            (by dsimp [functorOfRight]; erw [Category.id_comp, Category.comp_id]; rfl) }
      μ :=
        { app := fun f ↦ 𝟙 f
          naturality := fun _ _ _ ↦ Arrow.hom_ext _ _
            (by dsimp [functorOfRight]; erw [Category.id_comp, Category.comp_id]; rfl)
            (by dsimp [functorOfRight]; erw [Category.id_comp, Category.comp_id]; rfl) }
      assoc := fun _ ↦ Arrow.hom_ext _ _
        (by dsimp [functorOfRight]; rfl) (by dsimp [functorOfRight]; rfl)
      left_unit := fun _ ↦ Arrow.hom_ext _ _
        (by dsimp [functorOfRight]; erw [Category.id_comp]; rfl)
        (by dsimp [functorOfRight]; erw [Category.id_comp]; rfl)
      right_unit := fun _ ↦ Arrow.hom_ext _ _
        (by dsimp [functorOfRight]; erw [Category.id_comp]; rfl)
        (by dsimp [functorOfRight]; erw [Category.id_comp]; rfl) }
  hR := rfl
  η_left _ := (Category.id_comp _).symm
  η_right _ := rfl
  μ_right _ := rfl
  distLaw :=
    { app := fun f ↦ 𝟙 (Arrow.mk (𝟙 f.left))
      naturality := fun _ _ _ ↦ Arrow.hom_ext _ _
        (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp, Category.comp_id]; rfl)
        (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp, Category.comp_id]; rfl) }
  distLaw_counit := fun _ ↦ Arrow.hom_ext _ _
    (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp]; rfl)
    (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp]; rfl)
  distLaw_comult := fun _ ↦ Arrow.hom_ext _ _
    (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp, Category.comp_id]; rfl)
    (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp, Category.comp_id]; rfl)
  distLaw_unit := fun _ ↦ Arrow.hom_ext _ _
    (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp]; rfl)
    (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp]; rfl)
  distLaw_mult := fun _ ↦ Arrow.hom_ext _ _
    (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp, Category.comp_id])
    (by dsimp [functorOfLeft, functorOfRight]; erw [Category.id_comp, Category.comp_id])
  distLaw_left := fun f ↦ by
    change 𝟙 f.left = _
    repeat erw [eqToHom_refl]
    repeat erw [Category.comp_id]
    rfl
  distLaw_right := fun f ↦ by
    change 𝟙 f.left = _
    repeat erw [eqToHom_refl]
    repeat erw [Category.comp_id]
    rfl

end AlgebraicWeakFactorizationSystem

end AWFS

/-! ### Right `A`-Lifting Algebras (`RightLiftingAlg`) and Cofibrant Generation -/

section RightLifting

/-- A right `A`-lifting algebra over `Arrow C` for a strict double functor
`A : StrictDoubleFunctor J (SquareDouble C)` consists of an arrow `arrow : Arrow C` equipped with
diagonal fillers `lift` for all horizontal proarrows of `J`, compatible with squares, horizontal
units, and horizontal composition. -/
structure RightLiftingAlg {C : Type u} [Category.{v} C]
    {J : Type w₁} [StrictDoubleCategory.{w₂, w₃, w₄} J]
    (A : StrictDoubleFunctor J (SquareDouble C)) where
  /-- Underlying arrow in `C`. -/
  arrow : Arrow C
  /-- Chosen diagonal filler for a lifting problem against `A.mapPro m`. -/
  lift {j k : J} (m : StrictDoubleCategory.Pro j k)
    (u : (A.obj j).as ⟶ arrow.left) (v : (A.obj k).as ⟶ arrow.right)
    (sq : u ≫ arrow.hom = (A.mapPro m : (A.obj j).as ⟶ (A.obj k).as) ≫ v) :
    (A.obj k).as ⟶ arrow.left
  /-- Upper-left triangle commutativity `(A.mapPro m) ≫ lift m u v sq = u`. -/
  fac_left {j k : J} (m : StrictDoubleCategory.Pro j k)
    (u : (A.obj j).as ⟶ arrow.left) (v : (A.obj k).as ⟶ arrow.right)
    (sq : u ≫ arrow.hom = (A.mapPro m : (A.obj j).as ⟶ (A.obj k).as) ≫ v) :
    (A.mapPro m : (A.obj j).as ⟶ (A.obj k).as) ≫ lift m u v sq = u
  /-- Lower-right triangle commutativity `lift m u v sq ≫ arrow.hom = v`. -/
  fac_right {j k : J} (m : StrictDoubleCategory.Pro j k)
    (u : (A.obj j).as ⟶ arrow.left) (v : (A.obj k).as ⟶ arrow.right)
    (sq : u ≫ arrow.hom = (A.mapPro m : (A.obj j).as ⟶ (A.obj k).as) ≫ v) :
    lift m u v sq ≫ arrow.hom = v
  /-- Naturality of diagonal fillers with respect to squares `α` in `J`. -/
  naturality {j k j' k' : J}
    {m : StrictDoubleCategory.Pro j k} {m' : StrictDoubleCategory.Pro j' k'}
    {u₀ : j ⟶ j'} {v₀ : k ⟶ k'} (α : StrictDoubleCategory.Sq m u₀ v₀ m')
    (u' : (A.obj j').as ⟶ arrow.left) (v' : (A.obj k').as ⟶ arrow.right)
    (sq' : u' ≫ arrow.hom = (A.mapPro m' : (A.obj j').as ⟶ (A.obj k').as) ≫ v') :
    lift m (SquareDouble.toHom (A.map u₀) ≫ u') (SquareDouble.toHom (A.map v₀) ≫ v')
      (by rw [Category.assoc, sq', ← Category.assoc, SquareDouble.sq_w (A.mapSq α),
        Category.assoc]) =
      SquareDouble.toHom (A.map v₀) ≫ lift m' u' v' sq'
  /-- Horizontal unit law `lift (hId j) u v sq = u`. -/
  hId_law (j : J) (u : (A.obj j).as ⟶ arrow.left) (v : (A.obj j).as ⟶ arrow.right)
    (sq : u ≫ arrow.hom =
      (A.mapPro (StrictDoubleCategory.hId j) : (A.obj j).as ⟶ (A.obj j).as) ≫ v) :
    lift (StrictDoubleCategory.hId j) u v sq = u := by
    simp [A.mapPro_hId]
  /-- Horizontal composition law expressing `lift (hComp m₁ m₂)` as iterated lifting. -/
  hComp_law {i j k : J}
    (m₁ : StrictDoubleCategory.Pro i j) (m₂ : StrictDoubleCategory.Pro j k)
    (u : (A.obj i).as ⟶ arrow.left) (v : (A.obj k).as ⟶ arrow.right)
    (sq : u ≫ arrow.hom =
      (A.mapPro (StrictDoubleCategory.hComp m₁ m₂) : (A.obj i).as ⟶ (A.obj k).as) ≫ v) :
    lift (StrictDoubleCategory.hComp m₁ m₂) u v sq =
      lift m₂
        (lift m₁ u ((A.mapPro m₂ : (A.obj j).as ⟶ (A.obj k).as) ≫ v)
          (by simpa [A.mapPro_hComp, Category.assoc] using sq))
        v
        (fac_right m₁ u ((A.mapPro m₂ : (A.obj j).as ⟶ (A.obj k).as) ≫ v)
          (by simpa [A.mapPro_hComp, Category.assoc] using sq))

namespace RightLiftingAlg

variable {C : Type u} [Category.{v} C]
  {J : Type w₁} [StrictDoubleCategory.{w₂, w₃, w₄} J]
  {A : StrictDoubleFunctor J (SquareDouble C)}

attribute [reassoc (attr := simp)] fac_left fac_right
scoped[Papers.arxiv_2607_25460] attribute [simp] RightLiftingAlg.hId_law

/-- A morphism of right `A`-lifting algebras is a morphism in `Arrow C` preserving the chosen
diagonal fillers. -/
@[ext]
structure Hom (X Y : RightLiftingAlg A) where
  /-- Underlying morphism in `Arrow C`. -/
  hom : X.arrow ⟶ Y.arrow
  /-- Preservation of chosen diagonal fillers. -/
  lift_hom {j k : J} (m : StrictDoubleCategory.Pro j k)
    (u : (A.obj j).as ⟶ X.arrow.left) (v : (A.obj k).as ⟶ X.arrow.right)
    (sq : u ≫ X.arrow.hom = (A.mapPro m : (A.obj j).as ⟶ (A.obj k).as) ≫ v) :
    X.lift m u v sq ≫ hom.left =
      Y.lift m (u ≫ hom.left) (v ≫ hom.right)
        (by rw [Category.assoc, hom.w, ← Category.assoc, sq, Category.assoc])

instance : Category (RightLiftingAlg A) where
  Hom := Hom
  id X :=
    { hom := 𝟙 X.arrow
      lift_hom := fun m u v sq ↦ by simp }
  comp φ ψ :=
    { hom := φ.hom ≫ ψ.hom
      lift_hom := fun m u v sq ↦ by
        simp only [Arrow.comp_left, Arrow.comp_right, ← Category.assoc]
        rw [φ.lift_hom, ψ.lift_hom] }

@[simp]
lemma id_hom (X : RightLiftingAlg A) : (𝟙 X : X ⟶ X).hom = 𝟙 X.arrow := rfl

@[simp]
lemma comp_hom {X Y Z : RightLiftingAlg A} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).hom = φ.hom ≫ ψ.hom := rfl

variable (A) in
/-- Forgetful functor `RightLiftingAlg A ⥤ Arrow C` sending a right `A`-lifting algebra to its
underlying arrow. -/
@[simps]
def forget : RightLiftingAlg A ⥤ Arrow C where
  obj X := X.arrow
  map φ := φ.hom

instance (A : StrictDoubleFunctor J (SquareDouble C)) : (forget A).Faithful where
  map_injective h := Hom.ext h

/-- Transport a right `A`-lifting algebra structure along an isomorphism in `Arrow C`. -/
def ofIso (X : RightLiftingAlg A) {g : Arrow C} (e : X.arrow ≅ g) : RightLiftingAlg A where
  arrow := g
  lift m u v sq :=
    X.lift m (u ≫ e.inv.left) (v ≫ e.inv.right)
      (by rw [Category.assoc, e.inv.w, ← Category.assoc, sq, Category.assoc]) ≫ e.hom.left
  fac_left m u v sq := by
    rw [← Category.assoc, X.fac_left, Category.assoc, Arrow.inv_hom_id_left, Category.comp_id]
  fac_right m u v sq := by
    rw [Category.assoc, e.hom.w, ← Category.assoc, X.fac_right, Category.assoc,
      Arrow.inv_hom_id_right, Category.comp_id]
  naturality α u' v' sq' := by
    rw [← Category.assoc,
      ← X.naturality α (u' ≫ e.inv.left) (v' ≫ e.inv.right)
        (by rw [Category.assoc, e.inv.w, ← Category.assoc, sq', Category.assoc])]
    simp only [Category.assoc]
  hComp_law m₁ m₂ u v sq := by
    congr 1
    rw [X.hComp_law]
    congr 1
    simp only [Category.assoc, Arrow.hom_inv_id_left, Category.comp_id]

/-- Concrete non-vacuity witness: every isomorphism in `C` is a right `A`-lifting algebra. -/
noncomputable def ofIsIso (A : StrictDoubleFunctor J (SquareDouble C)) {X Y : C} (f : X ⟶ Y)
    [IsIso f] : RightLiftingAlg A where
  arrow := Arrow.mk f
  lift _ _ v _ := v ≫ inv f
  fac_left _ u v sq := by
    dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom] at u v sq
    rw [← Category.assoc, ← sq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  fac_right _ _ v _ := by simp
  naturality _ _ _ _ := by simp [Category.assoc]
  hComp_law _ _ _ _ _ := by simp

end RightLiftingAlg

/-- An algebraic weak factorization system `awfs` on `C` is cofibrantly generated by a strict
double functor `A : StrictDoubleFunctor J (SquareDouble C)` if the category `Monad.Algebra
awfs.monadR` of `R`-algebras is equivalent to `RightLiftingAlg A` over `Arrow C`. -/
structure IsCofibrantlyGeneratedAWFS {C : Type u} [Category.{v} C]
    {J : Type w₁} [StrictDoubleCategory.{w₂, w₃, w₄} J]
    (A : StrictDoubleFunctor J (SquareDouble C))
    (awfs : AlgebraicWeakFactorizationSystem C) where
  /-- Equivalence between `awfs.monadR`-algebras and right `A`-lifting algebras. -/
  equiv : Monad.Algebra awfs.monadR ≌ RightLiftingAlg A
  /-- Compatibility of the equivalence with the forgetful functors to `Arrow C`. -/
  comm : equiv.functor ⋙ RightLiftingAlg.forget A ≅ Monad.forget awfs.monadR

namespace IsCofibrantlyGeneratedAWFS

variable {C : Type u} [Category.{v} C]
  {J : Type w₁} [StrictDoubleCategory.{w₂, w₃, w₄} J]
  {A : StrictDoubleFunctor J (SquareDouble C)}
  {awfs : AlgebraicWeakFactorizationSystem C}

/-- Inverse compatibility isomorphism `equiv.inverse ⋙ Monad.forget ≅ RightLiftingAlg.forget`. -/
def commInv (h : IsCofibrantlyGeneratedAWFS A awfs) :
    h.equiv.inverse ⋙ Monad.forget awfs.monadR ≅ RightLiftingAlg.forget A :=
  NatIso.ofComponents
    (fun x ↦ (h.comm.app (h.equiv.inverse.obj x)).symm ≪≫
      (RightLiftingAlg.forget A).mapIso (h.equiv.counitIso.app x))
    (fun {x y} φ ↦ by
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.comp_map, Functor.mapIso_hom,
        Category.assoc]
      symm
      erw [Iso.inv_comp_eq, ← h.comm.hom.naturality_assoc (h.equiv.inverse.map φ),
        Iso.hom_inv_id_app_assoc]
      dsimp only [Functor.comp_map]
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      exact (h.equiv.counitIso.hom.naturality φ).symm)

/-- Under `IsCofibrantlyGeneratedAWFS A awfs`, a morphism `f` belongs to `awfs.rightClass` iff
`Arrow.mk f` admits a right `A`-lifting algebra structure. -/
theorem rightClass_iff_nonempty_rightLiftingAlg (h : IsCofibrantlyGeneratedAWFS A awfs)
    {X Y : C} (f : X ⟶ Y) :
    awfs.rightClass f ↔ Nonempty { x : RightLiftingAlg A // x.arrow = Arrow.mk f } := by
  constructor
  · rintro ⟨⟨a, ha⟩⟩
    let e : (h.equiv.functor.obj a).arrow ≅ Arrow.mk f :=
      (h.comm.app a).trans (eqToIso ha)
    exact ⟨⟨(h.equiv.functor.obj a).ofIso e, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩⟩
    let e : (h.equiv.inverse.obj x).A ≅ Arrow.mk f :=
      ((commInv h).app x).trans (eqToIso hx)
    let a' : Monad.Algebra awfs.monadR :=
      { A := Arrow.mk f
        a := awfs.monadR.map e.inv ≫ (h.equiv.inverse.obj x).a ≫ e.hom
        unit := by
          rw [← awfs.monadR.η.naturality_assoc e.inv, Monad.Algebra.unit_assoc]
          simp
        assoc := by
          simp only [Functor.map_comp, Category.assoc]
          rw [← awfs.monadR.μ.naturality_assoc e.inv, Monad.Algebra.assoc_assoc]
          simp }
    exact ⟨⟨a', rfl⟩⟩

end IsCofibrantlyGeneratedAWFS

end RightLifting

end Papers.arxiv_2607_25460
