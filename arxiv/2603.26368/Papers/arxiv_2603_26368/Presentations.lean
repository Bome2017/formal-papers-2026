module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Papers.arxiv_2603_26368.FunctorCategory

/-!
# Representable Functors, Projective Covers, and Minimal Presentations

Covariant Yoneda theory, projective covers, and minimal presentations in `AddFunctorCat M_fam`:
1. `homFunctor` and `homMap`: covariant representable functors `Hom_{AddSpan}(X, -)` in
   `AddFunctorCat M_fam`, contravariant Yoneda action `homMap f`, Yoneda additive equivalences
   `(homFunctor X ⟶ F) ≃+ F(X)` and `(X ⟶ Y) ≃+ (homFunctor Y ⟶ homFunctor X)`, projectivity of
   `homFunctor X`, and binary biproduct preservation `homFunctor (X₁ ⊞ X₂) ≅ homFunctor X₁ ⊞
   homFunctor X₂`.
2. `IsProjectiveCover`, `IsPresentation`, `IsMinimalPresentation`, `HasMinimalPresentation`:
   Jacobson-radical characterization of projective covers, uniqueness of projective cover objects
   up to isomorphism, radical membership and invertibility `IsIso (𝟙 X + f ≫ h)` for minimal
   presentations, compatibility with binary biproducts, and existence of projective covers
   (`projCoverObj`, `projCover`) and minimal presentations for every functor in `AddFunctorCat`.

## Source correspondence
* `arXiv:2603.26368v1`, Section 3 (`Hom_𝒞(X, -)`, projective covers `Z_G`, minimal presentations
  `X -f-> Y`, radical invertibility Proposition 3.8, and direct-sum compatibility).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe w u

section ProjectiveCoversAndPresentations

section RawHomFunctor
variable {R : Type u} [Ring R] {κ : Type w} (M_fam : κ → ModuleCat.{u} R)

/-- Raw covariant representable functor `N ↦ Hom_{AddSpan}(X, N)`. -/
@[expose] def homFunctorRaw (X : AddSpan M_fam) :
    AddSpan M_fam ⥤ AddCommGrpCat.{max w u} where
  obj N := AddCommGrpCat.of (X ⟶ N)
  map f := AddCommGrpCat.ofHom
    { toFun := fun g ↦ g ≫ f, map_zero' := zero_comp, map_add' := fun _ _ ↦ by simp }
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ by simp
  map_comp _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ by simp [Category.assoc]

instance instAdditiveHomFunctorRaw (X : AddSpan M_fam) : (homFunctorRaw M_fam X).Additive where
  map_add := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ by dsimp [homFunctorRaw]; simp; rfl
end RawHomFunctor

variable {R : Type u} [Ring R] {κ : Type w} [Finite κ]
  (M_fam : κ → ModuleCat.{u} R) [∀ i, Finite (M_fam i)]

/-- Covariant representable functor `Hom_{AddSpan}(X, -)` in `AddFunctorCat M_fam`. -/
@[expose] def homFunctor (X : AddSpan M_fam) : AddFunctorCat M_fam :=
  AddFunctorCat.mkOf M_fam (homFunctorRaw M_fam X) (fun N ↦ instFiniteAddSpanHom M_fam X N)

@[simp, grind =] theorem homFunctor_obj_map_apply {X N₁ N₂ : AddSpan M_fam} (f : N₁ ⟶ N₂)
    (g : X ⟶ N₁) : ((homFunctor M_fam X).1.map f).hom g = g ≫ f := by rfl

private lemma homFunctor_hom_ext {X : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {η₁ η₂ : homFunctor M_fam X ⟶ F}
    (h : ∀ (N : AddSpan M_fam) (g : X ⟶ N), η₁.hom.app N g = η₂.hom.app N g) : η₁ = η₂ :=
  ObjectProperty.hom_ext _ (NatTrans.ext <| funext fun N ↦
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (g : X ⟶ N) ↦ h N g)

/-- Contravariant morphism `homMap f : homFunctor Y ⟶ homFunctor X` induced by `f : X ⟶ Y` via
precomposition `g ↦ f ≫ g`. -/
@[expose] def homMap {X Y : AddSpan M_fam} (f : X ⟶ Y) :
    homFunctor M_fam Y ⟶ homFunctor M_fam X :=
  ObjectProperty.homMk
    { app := fun N ↦ AddCommGrpCat.ofHom
        { toFun := fun (g : Y ⟶ N) ↦ f ≫ g, map_zero' := comp_zero,
          map_add' := fun (a b : Y ⟶ N) ↦ Preadditive.comp_add _ _ _ f a b },
      naturality := fun N₁ N₂ h ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (g : Y ⟶ N₁) ↦ by
        change f ≫ (g ≫ h) = (f ≫ g) ≫ h; rw [Category.assoc] }

@[simp, grind =] theorem homMap_app_apply {X Y N : AddSpan M_fam} (f : X ⟶ Y) (g : Y ⟶ N) :
    (homMap M_fam f).hom.app N g = f ≫ g := by rfl
theorem homMap_app_hom_apply {X Y N : AddSpan M_fam} (f : X ⟶ Y) (g : Y ⟶ N) :
    ((homMap M_fam f).hom.app N).hom g = f ≫ g := by rfl
@[simp] theorem homMap_id (X : AddSpan M_fam) : homMap M_fam (𝟙 X) = 𝟙 (homFunctor M_fam X) :=
  homFunctor_hom_ext M_fam fun _ g ↦ Category.id_comp g
@[simp] theorem homMap_comp {X Y Z : AddSpan M_fam} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homMap M_fam (f ≫ g) = homMap M_fam g ≫ homMap M_fam f :=
  homFunctor_hom_ext M_fam fun _ h ↦ Category.assoc f g h
@[simp] theorem homMap_add {X Y : AddSpan M_fam} (f g : X ⟶ Y) :
    homMap M_fam (f + g) = homMap M_fam f + homMap M_fam g :=
  homFunctor_hom_ext M_fam fun _ h ↦ Preadditive.add_comp _ _ _ f g h
@[simp] theorem homMap_zero (X Y : AddSpan M_fam) : homMap M_fam (0 : X ⟶ Y) = 0 :=
  (add_eq_left (a := homMap M_fam (0 : X ⟶ Y))).mp (by rw [← homMap_add, add_zero])
@[simp] theorem homMap_neg {X Y : AddSpan M_fam} (f : X ⟶ Y) :
    homMap M_fam (-f) = -homMap M_fam f := by
  rw [eq_neg_iff_add_eq_zero, ← homMap_add, neg_add_cancel, homMap_zero]
@[simp] theorem homMap_sub {X Y : AddSpan M_fam} (f g : X ⟶ Y) :
    homMap M_fam (f - g) = homMap M_fam f - homMap M_fam g := by
  rw [sub_eq_add_neg, homMap_add, homMap_neg, ← sub_eq_add_neg]

/-- Yoneda additive equivalence `(homFunctor X ⟶ F) ≃+ F.1.obj X` (`p ↦ p.hom.app X (𝟙 X)`). -/
def homFunctorHomEquiv (X : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    (homFunctor M_fam X ⟶ F) ≃+ F.1.obj X where
  toFun p := p.hom.app X (𝟙 X)
  invFun x := ObjectProperty.homMk
    { app := fun N ↦ AddCommGrpCat.ofHom
        { toFun := fun (g : X ⟶ N) ↦ F.1.map g x, map_zero' := by simp,
          map_add' := fun (a b : X ⟶ N) ↦ by
            change (F.1.map (a + b)).hom x = (F.1.map a).hom x + (F.1.map b).hom x
            rw [F.1.map_add]; rfl },
      naturality := fun N₁ N₂ f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (g : X ⟶ N₁) ↦ by
        change F.1.map (g ≫ f) x = F.1.map f (F.1.map g x)
        rw [CategoryTheory.Functor.map_comp]; rfl }
  left_inv p := homFunctor_hom_ext M_fam fun N g ↦ by
    have hnat : F.1.map g (p.hom.app X (𝟙 X)) = p.hom.app N (𝟙 X ≫ g) :=
      (congrArg (fun φ ↦ φ (𝟙 X)) (p.hom.naturality g)).symm
    exact hnat.trans (congrArg (p.hom.app N) (Category.id_comp g))
  right_inv x := by
    change F.1.map (𝟙 X) x = x; rw [CategoryTheory.Functor.map_id]; rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem homFunctorHomEquiv_apply (X : AddSpan M_fam) (F : AddFunctorCat M_fam)
    (p : homFunctor M_fam X ⟶ F) : homFunctorHomEquiv M_fam X F p = p.hom.app X (𝟙 X) := by rfl
@[simp, grind =] theorem homFunctorHomEquiv_symm_app_apply (X N : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (x : F.1.obj X) (g : X ⟶ N) :
    ((homFunctorHomEquiv M_fam X F).symm x).hom.app N g = F.1.map g x := by rfl
theorem homFunctorHomEquiv_symm_app_hom_apply (X N : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (x : F.1.obj X) (g : X ⟶ N) :
    (((homFunctorHomEquiv M_fam X F).symm x).hom.app N).hom g = (F.1.map g).hom x := by rfl

theorem homFunctorHomEquiv_symm_natural {X Y : AddSpan M_fam} (f : X ⟶ Y)
    (F : AddFunctorCat M_fam) (x : F.1.obj X) :
    homMap M_fam f ≫ (homFunctorHomEquiv M_fam X F).symm x =
      (homFunctorHomEquiv M_fam Y F).symm (F.1.map f x) :=
  homFunctor_hom_ext M_fam fun _ g ↦ by
    change F.1.map (f ≫ g) x = F.1.map g (F.1.map f x)
    rw [CategoryTheory.Functor.map_comp]; rfl

theorem homMap_injective {X Y : AddSpan M_fam} :
    Function.Injective (homMap M_fam : (X ⟶ Y) → (homFunctor M_fam Y ⟶ homFunctor M_fam X)) :=
  fun f₁ f₂ h ↦ by
    have h1 : f₁ ≫ 𝟙 Y = f₂ ≫ 𝟙 Y :=
      congrArg (fun η : homFunctor M_fam Y ⟶ homFunctor M_fam X ↦ η.hom.app Y (𝟙 Y)) h
    simpa using h1

/-- Full Yoneda equivalence `(X ⟶ Y) ≃+ (homFunctor Y ⟶ homFunctor X)`. -/
def homMapEquiv (X Y : AddSpan M_fam) :
    (X ⟶ Y) ≃+ (homFunctor M_fam Y ⟶ homFunctor M_fam X) where
  toFun := homMap M_fam
  invFun η := η.hom.app Y (𝟙 Y)
  left_inv f := Category.comp_id f
  right_inv η := homFunctor_hom_ext M_fam fun N g ↦ by
    have hnat : (η.hom.app Y (𝟙 Y) : X ⟶ Y) ≫ g = η.hom.app N (𝟙 Y ≫ g) :=
      (congrArg (fun φ ↦ φ (𝟙 Y)) (η.hom.naturality g)).symm
    exact hnat.trans (congrArg (η.hom.app N) (Category.id_comp g))
  map_add' := homMap_add M_fam

/-- Every representable functor `homFunctor X` is projective in `AddFunctorCat M_fam`. -/
instance instProjectiveHomFunctor (X : AddSpan M_fam) : Projective (homFunctor M_fam X) where
  factors {F G} p e _ := by
    obtain ⟨x, hx⟩ :=
      (AddFunctorCat.epi_iff_surjective_app e).mp inferInstance X (p.hom.app X (𝟙 X))
    refine ⟨(homFunctorHomEquiv M_fam X F).symm x, ?_⟩
    apply (homFunctorHomEquiv M_fam X G).injective
    change e.hom.app X (F.1.map (𝟙 X) x) = p.hom.app X (𝟙 X)
    rw [CategoryTheory.Functor.map_id, AddCommGrpCat.id_apply, hx]

/-- Canonical biproduct isomorphism `homFunctor (X₁ ⊞ X₂) ≅ homFunctor X₁ ⊞ homFunctor X₂`. -/
noncomputable def homFunctorBiprodIso (X₁ X₂ : AddSpan M_fam) :
    homFunctor M_fam (X₁ ⊞ X₂) ≅ homFunctor M_fam X₁ ⊞ homFunctor M_fam X₂ :=
  TauCeti.isoBiprodOfRetracts (homMap M_fam biprod.fst) (homMap M_fam biprod.inl)
    (homMap M_fam biprod.snd) (homMap M_fam biprod.inr)
    (by rw [← homMap_comp, biprod.inl_fst, homMap_id])
    (by rw [← homMap_comp, biprod.inr_snd, homMap_id])
    (by rw [← homMap_comp, ← homMap_comp, ← homMap_add, biprod.total, homMap_id])

@[simp] theorem homFunctorBiprodIso_hom_fst (X₁ X₂ : AddSpan M_fam) :
    (homFunctorBiprodIso M_fam X₁ X₂).hom ≫ biprod.fst = homMap M_fam biprod.inl := by
  simp [homFunctorBiprodIso, TauCeti.isoBiprodOfRetracts_hom]

@[simp] theorem homFunctorBiprodIso_hom_snd (X₁ X₂ : AddSpan M_fam) :
    (homFunctorBiprodIso M_fam X₁ X₂).hom ≫ biprod.snd = homMap M_fam biprod.inr := by
  simp [homFunctorBiprodIso, TauCeti.isoBiprodOfRetracts_hom]

@[simp] theorem inl_homFunctorBiprodIso_inv (X₁ X₂ : AddSpan M_fam) :
    biprod.inl ≫ (homFunctorBiprodIso M_fam X₁ X₂).inv = homMap M_fam biprod.fst := by
  simp [homFunctorBiprodIso, TauCeti.isoBiprodOfRetracts_inv]

@[simp] theorem inr_homFunctorBiprodIso_inv (X₁ X₂ : AddSpan M_fam) :
    biprod.inr ≫ (homFunctorBiprodIso M_fam X₁ X₂).inv = homMap M_fam biprod.snd := by
  simp [homFunctorBiprodIso, TauCeti.isoBiprodOfRetracts_inv]

section Presentations
variable {M_fam}

/-- `p : homFunctor M_fam X ⟶ F` is a **projective cover** of `F` if `p` is an epimorphism and
every endomorphism `φ : X ⟶ X` with `homMap M_fam φ ≫ p = p` is an isomorphism. -/
def IsProjectiveCover {X : AddSpan M_fam} {F : AddFunctorCat M_fam}
    (p : homFunctor M_fam X ⟶ F) : Prop :=
  Epi p ∧ ∀ φ : X ⟶ X, homMap M_fam φ ≫ p = p → IsIso φ

theorem isProjectiveCover_def {X : AddSpan M_fam} {F : AddFunctorCat M_fam}
    (p : homFunctor M_fam X ⟶ F) :
    IsProjectiveCover p ↔ Epi p ∧ ∀ φ : X ⟶ X, homMap M_fam φ ≫ p = p → IsIso φ := Iff.rfl

/-- Radical characterization of projective covers: `IsProjectiveCover p` iff `Epi p` and every
`ψ : X ⟶ X` with `homMap M_fam ψ ≫ p = 0` lies in `TauCeti.jacobsonRadical X X`. -/
theorem isProjectiveCover_iff_jacobsonRadical {X : AddSpan M_fam} {F : AddFunctorCat M_fam}
    (p : homFunctor M_fam X ⟶ F) :
    IsProjectiveCover p ↔
      Epi p ∧ ∀ ψ : X ⟶ X, homMap M_fam ψ ≫ p = 0 → ψ ∈ TauCeti.jacobsonRadical X X := by
  refine ⟨fun ⟨hE, hMin⟩ ↦ ⟨hE, fun ψ hψ0 ↦ ?_⟩, fun ⟨hE, hRad⟩ ↦ ⟨hE, fun φ hφ ↦ ?_⟩⟩
  · rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]; intro g
    refine hMin (𝟙 X - ψ ≫ g) ?_
    rw [homMap_sub, homMap_id, Preadditive.sub_comp, Category.id_comp, homMap_comp,
      Category.assoc, hψ0, comp_zero, sub_zero]
  · have hψ0 : homMap M_fam (𝟙 X - φ) ≫ p = 0 := by
      rw [homMap_sub, homMap_id, Preadditive.sub_comp, Category.id_comp, hφ, sub_self]
    simpa using (TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp (hRad _ hψ0)) (𝟙 X)

/-- Uniqueness of projective cover objects up to isomorphism in `AddSpan M_fam`. -/
theorem IsProjectiveCover.exists_iso {X₁ X₂ : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {p₁ : homFunctor M_fam X₁ ⟶ F} {p₂ : homFunctor M_fam X₂ ⟶ F}
    (hp₁ : IsProjectiveCover p₁) (hp₂ : IsProjectiveCover p₂) : Nonempty (X₁ ≅ X₂) := by
  have := hp₁.1; have := hp₂.1
  let α : X₂ ⟶ X₁ := (homMapEquiv M_fam X₂ X₁).symm (Projective.factorThru p₁ p₂)
  let β : X₁ ⟶ X₂ := (homMapEquiv M_fam X₁ X₂).symm (Projective.factorThru p₂ p₁)
  have hα : homMap M_fam α ≫ p₂ = p₁ := by
    rw [show homMap M_fam α = Projective.factorThru p₁ p₂ from
      (homMapEquiv M_fam X₂ X₁).apply_symm_apply _, Projective.factorThru_comp]
  have hβ : homMap M_fam β ≫ p₁ = p₂ := by
    rw [show homMap M_fam β = Projective.factorThru p₂ p₁ from
      (homMapEquiv M_fam X₁ X₂).apply_symm_apply _, Projective.factorThru_comp]
  have h1 : IsIso (β ≫ α) := hp₁.2 _ (by rw [homMap_comp, Category.assoc, hβ, hα])
  have h2 : IsIso (α ≫ β) := hp₂.2 _ (by rw [homMap_comp, Category.assoc, hα, hβ])
  let r : X₂ ⟶ X₁ := α ≫ inv (β ≫ α)
  let l : X₂ ⟶ X₁ := inv (α ≫ β) ≫ α
  have hβr : β ≫ r = 𝟙 X₁ := by rw [← Category.assoc, IsIso.hom_inv_id]
  have hlβ : l ≫ β = 𝟙 X₂ := by rw [Category.assoc, IsIso.inv_hom_id]
  have hrl : r = l := by rw [← Category.id_comp r, ← hlβ, Category.assoc, hβr, Category.comp_id]
  exact ⟨{ hom := β, inv := r, hom_inv_id := hβr, inv_hom_id := hrl ▸ hlβ }⟩

/-- Direct sum of projective covers is a projective cover of the direct sum. -/
theorem IsProjectiveCover.biprod {X₁ X₂ : AddSpan M_fam} {F₁ F₂ : AddFunctorCat M_fam}
    {p₁ : homFunctor M_fam X₁ ⟶ F₁} {p₂ : homFunctor M_fam X₂ ⟶ F₂}
    (hp₁ : IsProjectiveCover p₁) (hp₂ : IsProjectiveCover p₂) :
    IsProjectiveCover ((homFunctorBiprodIso M_fam X₁ X₂).hom ≫ biprod.map p₁ p₂) := by
  have := hp₁.1; have := hp₂.1
  let p₁₂ := (homFunctorBiprodIso M_fam X₁ X₂).hom ≫ biprod.map p₁ p₂
  have hP1 : homMap M_fam biprod.inl ≫ p₁ = p₁₂ ≫ biprod.fst := by
    rw [← homFunctorBiprodIso_hom_fst M_fam X₁ X₂]
    dsimp [p₁₂]; rw [Category.assoc, Category.assoc, biprod.map_fst]
  have hP2 : homMap M_fam biprod.inr ≫ p₂ = p₁₂ ≫ biprod.snd := by
    rw [← homFunctorBiprodIso_hom_snd M_fam X₁ X₂]
    dsimp [p₁₂]; rw [Category.assoc, Category.assoc, biprod.map_snd]
  rw [isProjectiveCover_iff_jacobsonRadical]
  refine ⟨inferInstance, fun ψ hψ0 ↦ ?_⟩
  have h1 : biprod.inl ≫ ψ ∈ TauCeti.jacobsonRadical X₁ (X₁ ⊞ X₂) := by
    rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]; intro g
    refine hp₁.2 (𝟙 X₁ - (biprod.inl ≫ ψ) ≫ g) ?_
    have hz : homMap M_fam ((biprod.inl ≫ ψ) ≫ g) ≫ p₁ = 0 := by
      rw [homMap_comp, homMap_comp, Category.assoc, Category.assoc, hP1,
        ← Category.assoc (homMap M_fam ψ), hψ0, zero_comp, comp_zero]
    rw [homMap_sub, homMap_id, Preadditive.sub_comp, Category.id_comp, hz, sub_zero]
  have h2 : biprod.inr ≫ ψ ∈ TauCeti.jacobsonRadical X₂ (X₁ ⊞ X₂) := by
    rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]; intro g
    refine hp₂.2 (𝟙 X₂ - (biprod.inr ≫ ψ) ≫ g) ?_
    have hz : homMap M_fam ((biprod.inr ≫ ψ) ≫ g) ≫ p₂ = 0 := by
      rw [homMap_comp, homMap_comp, Category.assoc, Category.assoc, hP2,
        ← Category.assoc (homMap M_fam ψ), hψ0, zero_comp, comp_zero]
    rw [homMap_sub, homMap_id, Preadditive.sub_comp, Category.id_comp, hz, sub_zero]
  rw [show ψ = biprod.fst ≫ (biprod.inl ≫ ψ) + biprod.snd ≫ (biprod.inr ≫ ψ) by
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, biprod.total, Category.id_comp]]
  exact AddSubgroup.add_mem _ (TauCeti.comp_mem_jacobsonRadical_left _ h1)
    (TauCeti.comp_mem_jacobsonRadical_left _ h2)

/-- `(f : X ⟶ Y)` together with `p : homFunctor M_fam X ⟶ F` is a **presentation** of `F` if `p`
is an epimorphism and `ker p = range (homMap M_fam f)` pointwise. -/
def IsPresentation {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    (f : X ⟶ Y) (p : homFunctor M_fam X ⟶ F) : Prop :=
  Epi p ∧ ∀ (N : AddSpan M_fam) (φ : X ⟶ N), p.hom.app N φ = 0 ↔ ∃ ρ : Y ⟶ N, f ≫ ρ = φ

theorem isPresentation_def {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    (f : X ⟶ Y) (p : homFunctor M_fam X ⟶ F) :
    IsPresentation f p ↔
      Epi p ∧ ∀ (N : AddSpan M_fam) (φ : X ⟶ N), p.hom.app N φ = 0 ↔ ∃ ρ : Y ⟶ N, f ≫ ρ = φ :=
  Iff.rfl

theorem IsPresentation.ker_eq_range_homMap {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hp : IsPresentation f p) :
    AddSubfunctor.ker p = AddSubfunctor.range (homMap M_fam f) := by
  ext N φ; simp only [AddSubfunctor.mem_ker, AddSubfunctor.mem_range]
  exact hp.2 N φ

theorem IsPresentation.homMap_comp_eq_zero {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hp : IsPresentation f p) :
    homMap M_fam f ≫ p = 0 :=
  homFunctor_hom_ext M_fam fun N g ↦ (hp.2 N (f ≫ g)).mpr ⟨g, rfl⟩

/-- `IsMinimalPresentation f p` means `(f, p)` is a presentation of `F`, `p` is a projective cover
of `F`, and `f` has no split direct summand (`∀ ψ : Y ⟶ Y, f ≫ ψ = f → IsIso ψ`). -/
def IsMinimalPresentation {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    (f : X ⟶ Y) (p : homFunctor M_fam X ⟶ F) : Prop :=
  IsPresentation f p ∧ IsProjectiveCover p ∧ ∀ ψ : Y ⟶ Y, f ≫ ψ = f → IsIso ψ

theorem isMinimalPresentation_def {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    (f : X ⟶ Y) (p : homFunctor M_fam X ⟶ F) :
    IsMinimalPresentation f p ↔
      IsPresentation f p ∧ IsProjectiveCover p ∧ ∀ ψ : Y ⟶ Y, f ≫ ψ = f → IsIso ψ := Iff.rfl

/-- `HasMinimalPresentation f F` holds if `f : X ⟶ Y` is part of some minimal presentation of
`F`. -/
def HasMinimalPresentation {X Y : AddSpan M_fam} (f : X ⟶ Y) (F : AddFunctorCat M_fam) : Prop :=
  ∃ p : homFunctor M_fam X ⟶ F, IsMinimalPresentation f p

/-- Equivalence showing `IsMinimalPresentation f p` iff `p` is a projective cover and the
induced epimorphism `homFunctor Y ⟶ (AddSubfunctor.ker p).toFunctor` is also a projective cover. -/
theorem isMinimalPresentation_iff_ker_projectiveCover {X Y : AddSpan M_fam}
    {F : AddFunctorCat M_fam} (f : X ⟶ Y) (p : homFunctor M_fam X ⟶ F)
    (hPres : IsPresentation f p) :
    IsMinimalPresentation f p ↔
      IsProjectiveCover p ∧
        IsProjectiveCover ((AddSubfunctor.ker p).lift (homMap M_fam f)
          hPres.ker_eq_range_homMap.ge) := by
  refine ⟨fun ⟨_, hpCov, hY⟩ ↦ ⟨hpCov, ⟨?_, fun ψ hψ ↦ hY ψ (homMap_injective M_fam ?_)⟩⟩,
    fun ⟨hpCov, hqCov⟩ ↦ ⟨hPres, hpCov, fun ψ hψ ↦
      hqCov.2 ψ ?_⟩⟩
  · rw [← AddSubfunctor.range_eq_top_iff, eq_top_iff]; intro N ⟨φ, hφ⟩ _
    obtain ⟨ρ, hρ⟩ := (hPres.2 N φ).mp (AddSubfunctor.mem_ker.mp hφ)
    exact AddSubfunctor.mem_range.mpr ⟨(ρ : (homFunctor M_fam Y).1.obj N), Subtype.ext hρ⟩
  · simpa [homMap_comp] using congrArg (· ≫ (AddSubfunctor.ker p).ι) hψ
  · rw [← cancel_mono (AddSubfunctor.ker p).ι, Category.assoc, AddSubfunctor.lift_ι,
      ← homMap_comp, hψ]

/-- **Radical membership of minimal presentation maps**: if `IsMinimalPresentation f p`, then
`f ∈ TauCeti.jacobsonRadical X Y`. -/
theorem IsMinimalPresentation.mem_jacobsonRadical {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p) :
    f ∈ TauCeti.jacobsonRadical X Y := by
  rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]; intro g
  refine hMin.2.1.2 (𝟙 X - f ≫ g) ?_
  rw [homMap_sub, homMap_id, Preadditive.sub_comp, Category.id_comp, homMap_comp, Category.assoc,
    hMin.1.homMap_comp_eq_zero, comp_zero, sub_zero]

/-- **Radical invertibility** (Proposition 3.8): for any minimal presentation `(f : X ⟶ Y, p)` and
any morphism `h : Y ⟶ X`, `𝟙 X + f ≫ h` is an isomorphism in `AddSpan M_fam`. -/
theorem IsMinimalPresentation.isIso_id_add_comp {X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p) (h : Y ⟶ X) :
    IsIso (𝟙 X + f ≫ h) := by
  simpa [sub_neg_eq_add] using
    (TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp hMin.mem_jacobsonRadical) (-h)

/-- Direct sum of minimal presentations is a minimal presentation of the direct sum. -/
theorem IsMinimalPresentation.biprod {X₁ Y₁ X₂ Y₂ : AddSpan M_fam} {F₁ F₂ : AddFunctorCat M_fam}
    {f₁ : X₁ ⟶ Y₁} {p₁ : homFunctor M_fam X₁ ⟶ F₁}
    {f₂ : X₂ ⟶ Y₂} {p₂ : homFunctor M_fam X₂ ⟶ F₂}
    (h₁ : IsMinimalPresentation f₁ p₁) (h₂ : IsMinimalPresentation f₂ p₂) :
    IsMinimalPresentation (biprod.map f₁ f₂)
      ((homFunctorBiprodIso M_fam X₁ X₂).hom ≫ biprod.map p₁ p₂) := by
  let p₁₂ := (homFunctorBiprodIso M_fam X₁ X₂).hom ≫ biprod.map p₁ p₂
  have hEpi1 := h₁.1.1; have hEpi2 := h₂.1.1
  have hP1 : homMap M_fam biprod.inl ≫ p₁ = p₁₂ ≫ biprod.fst := by
    rw [← homFunctorBiprodIso_hom_fst M_fam X₁ X₂]
    dsimp [p₁₂]; rw [Category.assoc, Category.assoc, biprod.map_fst]
  have hP2 : homMap M_fam biprod.inr ≫ p₂ = p₁₂ ≫ biprod.snd := by
    rw [← homFunctorBiprodIso_hom_snd M_fam X₁ X₂]
    dsimp [p₁₂]; rw [Category.assoc, Category.assoc, biprod.map_snd]
  refine ⟨⟨inferInstance, fun N φ ↦ ?_⟩, h₁.2.1.biprod h₂.2.1, fun ψ hψ ↦ ?_⟩
  · have hzero_iff : p₁₂.hom.app N φ = 0 ↔
        p₁.hom.app N (biprod.inl ≫ φ) = 0 ∧ p₂.hom.app N (biprod.inr ≫ φ) = 0 := by
      refine ⟨fun h0 ↦ ⟨?_, ?_⟩, fun ⟨h01, h02⟩ ↦ ?_⟩
      · have h1' : p₁.hom.app N (biprod.inl ≫ φ) =
            (biprod.fst : F₁ ⊞ F₂ ⟶ F₁).hom.app N (p₁₂.hom.app N φ) :=
          congrArg (fun η : homFunctor M_fam (X₁ ⊞ X₂) ⟶ F₁ ↦ η.hom.app N φ) hP1
        rw [h1', h0, map_zero]
      · have h2' : p₂.hom.app N (biprod.inr ≫ φ) =
            (biprod.snd : F₁ ⊞ F₂ ⟶ F₂).hom.app N (p₁₂.hom.app N φ) :=
          congrArg (fun η : homFunctor M_fam (X₁ ⊞ X₂) ⟶ F₂ ↦ η.hom.app N φ) hP2
        rw [h2', h0, map_zero]
      · let w := p₁₂.hom.app N φ
        have hc1 : (biprod.fst : F₁ ⊞ F₂ ⟶ F₁).hom.app N w = 0 := by
          change (p₁₂ ≫ biprod.fst).hom.app N φ = 0; rw [← hP1]; exact h01
        have hc2 : (biprod.snd : F₁ ⊞ F₂ ⟶ F₂).hom.app N w = 0 := by
          change (p₁₂ ≫ biprod.snd).hom.app N φ = 0; rw [← hP2]; exact h02
        have htot := congrArg (fun η : F₁ ⊞ F₂ ⟶ F₁ ⊞ F₂ ↦ η.hom.app N w)
          (biprod.total (X := F₁) (Y := F₂)).symm
        rw [AddFunctorCat.hom_id_app_apply, AddFunctorCat.hom_add_app_apply,
          AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_comp_app_apply, hc1, hc2,
          map_zero, map_zero, add_zero] at htot
        exact htot
    rw [hzero_iff, h₁.1.2, h₂.1.2]
    refine ⟨fun ⟨⟨ρ₁, hr₁⟩, ⟨ρ₂, hr₂⟩⟩ ↦ ⟨biprod.desc ρ₁ ρ₂, by
        apply biprod.hom_ext'
        · rw [← Category.assoc, biprod.inl_map, Category.assoc, biprod.inl_desc, hr₁]
        · rw [← Category.assoc, biprod.inr_map, Category.assoc, biprod.inr_desc, hr₂]⟩,
      fun ⟨ρ, hr⟩ ↦
        ⟨⟨biprod.inl ≫ ρ, by rw [← Category.assoc, ← biprod.inl_map, Category.assoc, hr]⟩,
         ⟨biprod.inr ≫ ρ, by rw [← Category.assoc, ← biprod.inr_map, Category.assoc, hr]⟩⟩⟩
  · let δ := 𝟙 (Y₁ ⊞ Y₂) - ψ
    have hδ0 : biprod.map f₁ f₂ ≫ δ = 0 := by simp [δ, Preadditive.comp_sub, hψ]
    have h1 : biprod.inl ≫ δ ∈ TauCeti.jacobsonRadical Y₁ (Y₁ ⊞ Y₂) := by
      rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]; intro g
      refine h₁.2.2 (𝟙 Y₁ - (biprod.inl ≫ δ) ≫ g) ?_
      have hf : f₁ ≫ (biprod.inl ≫ δ) = 0 := by
        rw [← Category.assoc, ← biprod.inl_map, Category.assoc, hδ0, comp_zero]
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hf, zero_comp, sub_zero]
    have h2 : biprod.inr ≫ δ ∈ TauCeti.jacobsonRadical Y₂ (Y₁ ⊞ Y₂) := by
      rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]; intro g
      refine h₂.2.2 (𝟙 Y₂ - (biprod.inr ≫ δ) ≫ g) ?_
      have hf : f₂ ≫ (biprod.inr ≫ δ) = 0 := by
        rw [← Category.assoc, ← biprod.inr_map, Category.assoc, hδ0, comp_zero]
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hf, zero_comp, sub_zero]
    have hδRad : δ ∈ TauCeti.jacobsonRadical (Y₁ ⊞ Y₂) (Y₁ ⊞ Y₂) := by
      rw [show δ = biprod.fst ≫ (biprod.inl ≫ δ) + biprod.snd ≫ (biprod.inr ≫ δ) by
        rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, biprod.total,
          Category.id_comp]]
      exact AddSubgroup.add_mem _ (TauCeti.comp_mem_jacobsonRadical_left _ h1)
        (TauCeti.comp_mem_jacobsonRadical_left _ h2)
    simpa [δ] using (TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp hδRad) (𝟙 _)
end Presentations

/-- **Existence of projective covers** for every functor `F : AddFunctorCat M_fam` under
indecomposability of `M_fam`. -/
theorem exists_isProjectiveCover (hIndec : ∀ i, Indecomposable (M_fam i))
    (F : AddFunctorCat M_fam) :
    ∃ (X : AddSpan M_fam) (p : homFunctor M_fam X ⟶ F), IsProjectiveCover p := by
  classical cases nonempty_fintype κ
  let B := basicGen M_fam; let fB : Fintype (F.1.obj B) := Fintype.ofFinite (F.1.obj B)
  let X₀ : AddSpan M_fam := AddSpan.ofMult M_fam (fun _ ↦ @Fintype.card (F.1.obj B) fB)
  let eB (i : κ) : Fin (X₀.mult i) ≃ F.1.obj B := (@Fintype.equivFin (F.1.obj B) fB).symm
  let p₀ : homFunctor M_fam X₀ ⟶ F :=
    ∑ i : κ, ∑ k : Fin (X₀.mult i),
      (homFunctorHomEquiv M_fam X₀ F).symm
        (F.1.map (πBasic M_fam i ≫ ιCoord M_fam X₀ i k) (eB i k))
  have hp₀Epi : Epi p₀ := by
    rw [← AddSubfunctor.range_eq_top_iff]; apply AddSubfunctor.ext_basicGen
    ext x; simp only [AddSubfunctor.top_obj, AddSubgroup.mem_top, iff_true, AddSubfunctor.mem_range]
    let g₀ : X₀ ⟶ B := ∑ j : κ, πCoord M_fam X₀ j ((eB j).symm x) ≫ ιBasic M_fam j
    let g₀' : (homFunctor M_fam X₀).1.obj B := g₀
    refine ⟨g₀', ?_⟩; rw [hom_sum_app_apply]
    calc (∑ i : κ, (∑ k : Fin (X₀.mult i), (homFunctorHomEquiv M_fam X₀ F).symm
            (F.1.map (πBasic M_fam i ≫ ιCoord M_fam X₀ i k) (eB i k))).hom.app B g₀')
        = ∑ i : κ, ∑ k : Fin (X₀.mult i),
            F.1.map ((πBasic M_fam i ≫ ιCoord M_fam X₀ i k) ≫ g₀) (eB i k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hom_sum_app_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change F.1.map g₀ (F.1.map (πBasic M_fam i ≫ ιCoord M_fam X₀ i k) (eB i k)) =
            F.1.map ((πBasic M_fam i ≫ ιCoord M_fam X₀ i k) ≫ g₀) (eB i k)
          rw [F.1.map_comp (πBasic M_fam i ≫ ιCoord M_fam X₀ i k) g₀, ConcreteCategory.comp_apply]
      _ = ∑ i : κ, F.1.map (πBasic M_fam i ≫ ιBasic M_fam i) x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single ((eB i).symm x)]
          · have hcomp : (πBasic M_fam i ≫ ιCoord M_fam X₀ i ((eB i).symm x)) ≫ g₀ =
                πBasic M_fam i ≫ ιBasic M_fam i := by
              dsimp only [g₀]; rw [Preadditive.comp_sum, Finset.sum_eq_single i]
              · rw [Category.assoc (πBasic M_fam i),
                  ← Category.assoc (ιCoord M_fam X₀ i ((eB i).symm x)),
                  ιCoord_πCoord_same, Category.id_comp]
              · intro j _ hji
                have h0 := ιCoord_πCoord_of_ne M_fam X₀ (i := i) (j := j)
                  (k := (eB i).symm x) (l := (eB j).symm x)
                  (fun h ↦ hji (congrArg Sigma.fst h).symm)
                rw [Category.assoc (πBasic M_fam i),
                  ← Category.assoc (ιCoord M_fam X₀ i ((eB i).symm x)),
                  h0, zero_comp, comp_zero]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            rw [hcomp, Equiv.apply_symm_apply]
          · intro k _ hk
            have hcomp : (πBasic M_fam i ≫ ιCoord M_fam X₀ i k) ≫ g₀ = 0 := by
              dsimp only [g₀]; rw [Preadditive.comp_sum]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have h0 := ιCoord_πCoord_of_ne M_fam X₀ (i := i) (j := j)
                (k := k) (l := (eB j).symm x) (fun h ↦ hk (eq_of_heq (Sigma.mk.inj h).2))
              rw [Category.assoc (πBasic M_fam i), ← Category.assoc (ιCoord M_fam X₀ i k),
                h0, zero_comp, comp_zero]
            rw [hcomp, Functor.map_zero]; rfl
          · intro hk; exact absurd (Finset.mem_univ _) hk
      _ = x := by
          rw [← addCommGrpCat_sum_apply, ← Functor.map_sum, ← id_basicGen_eq_sum M_fam,
            CategoryTheory.Functor.map_id]; rfl
  have hInd : ∀ (n : ℕ) (X : AddSpan M_fam) (p : homFunctor M_fam X ⟶ F),
      Epi p → @Fintype.card (objMod M_fam X) (Fintype.ofFinite _) = n →
      ∃ (Y : AddSpan M_fam) (q : homFunctor M_fam Y ⟶ F), IsProjectiveCover q := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro X p hpEpi hcard
      by_cases hCov : IsProjectiveCover p; · exact ⟨X, p, hCov⟩
      have hnot : ¬ ∀ φ : X ⟶ X, homMap M_fam φ ≫ p = p → IsIso φ := fun h ↦ hCov ⟨hpEpi, h⟩
      push Not at hnot; obtain ⟨φ, hφp, hNotIso⟩ := hnot
      have : Finite (End X) := Finite.of_injective End.asHom fun _ _ h ↦ End.ext h
      obtain ⟨k, hk1, hidem⟩ := exists_idempotent_pow (End.of φ)
      let e : X ⟶ X := (End.of φ ^ k).asHom
      have he_idem : e ≫ e = e := congrArg End.asHom hidem
      have hep : ∀ m : ℕ, homMap M_fam (End.of φ ^ m).asHom ≫ p = p := fun m ↦ by
        induction m with
        | zero => simp [pow_zero]
        | succ m ihm =>
          rw [pow_succ, show (End.of φ ^ m * End.of φ).asHom = φ ≫ (End.of φ ^ m).asHom from rfl,
            homMap_comp, Category.assoc, hφp, ihm]
      have hNotIsoE : ¬ IsIso e := fun hIsoE ↦ by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
        have he1 : e = φ ≫ (End.of φ ^ m).asHom := by
          change (End.of φ ^ (m + 1)).asHom = _; rw [pow_succ]; rfl
        have he2 : e = (End.of φ ^ m).asHom ≫ φ := by
          change (End.of φ ^ (m + 1)).asHom = _; rw [pow_succ']; rfl
        let r : X ⟶ X := (End.of φ ^ m).asHom ≫ inv e
        let l : X ⟶ X := inv e ≫ (End.of φ ^ m).asHom
        have hφr : φ ≫ r = 𝟙 X := by rw [← Category.assoc, ← he1, IsIso.hom_inv_id]
        have hlφ : l ≫ φ = 𝟙 X := by rw [Category.assoc, ← he2, IsIso.inv_hom_id]
        have hrl : r = l := by
          rw [← Category.id_comp r, ← hlφ, Category.assoc, hφr, Category.comp_id]
        exact hNotIso ⟨⟨r, hφr, hrl ▸ hlφ⟩⟩
      have := isKrullSchmidt_addSpan M_fam hIndec
      obtain ⟨Z, i₁, r₁, hi₁r₁, hr₁i₁⟩ := IsIdempotentComplete.idempotents_split X e he_idem
      have he'_idem : (𝟙 X - e) ≫ (𝟙 X - e) = 𝟙 X - e := by
        simp [Preadditive.sub_comp, Preadditive.comp_sub, he_idem]
      obtain ⟨W, i₂, r₂, hi₂r₂, hr₂i₂⟩ :=
        IsIdempotentComplete.idempotents_split X (𝟙 X - e) he'_idem
      have htot : r₁ ≫ i₁ + r₂ ≫ i₂ = 𝟙 X := by rw [hr₁i₁, hr₂i₂]; simp
      let isoZW : Z ⊞ W ≅ X := (TauCeti.isoBiprodOfRetracts i₁ r₁ i₂ r₂ hi₁r₁ hi₂r₂ htot).symm
      let p' : homFunctor M_fam Z ⟶ F := homMap M_fam r₁ ≫ p
      have hp'Epi : Epi p' := by
        have hfact : homMap M_fam i₁ ≫ p' = p := by
          rw [← Category.assoc, ← homMap_comp, hr₁i₁]; exact hep k
        exact @epi_of_epi _ _ _ _ _ (homMap M_fam i₁) p' (hfact.symm ▸ hpEpi)
      have hWne : ∃ w : objMod M_fam W, w ≠ 0 := by
        by_contra hall; push Not at hall
        have hW0 : 𝟙 W = 0 := AddSpan.hom_ext (LinearMap.ext fun w ↦ hall w)
        have he1 : e = 𝟙 X := by
          have hr₂0 : r₂ = 0 := by rw [← Category.comp_id r₂, hW0, comp_zero]
          rw [← hr₁i₁]; simpa [hr₂0] using htot
        exact hNotIsoE (he1.symm ▸ inferInstance)
      obtain ⟨w₀, hw₀⟩ := hWne
      let fX := Fintype.ofFinite (objMod M_fam X)
      let fZ := Fintype.ofFinite (objMod M_fam Z)
      let fW := Fintype.ofFinite (objMod M_fam W)
      let isoAdd : Z.add W ≅ X := (biprodAddIso Z W).symm ≪≫ isoZW
      let eIso : objMod M_fam (Z.add W) ≃ₗ[R] objMod M_fam X :=
        LinearEquiv.ofLinearMap (AddSpan.toLinearMap isoAdd.hom) (AddSpan.toLinearMap isoAdd.inv)
          (by rw [← AddSpan.toLinearMap_comp, isoAdd.inv_hom_id, AddSpan.toLinearMap_id])
          (by rw [← AddSpan.toLinearMap_comp, isoAdd.hom_inv_id, AddSpan.toLinearMap_id])
      have hcardEq : @Fintype.card (objMod M_fam X) fX =
          @Fintype.card (objMod M_fam Z) fZ * @Fintype.card (objMod M_fam W) fW := by
        rw [← @Fintype.card_prod _ _ fZ fW]
        exact (@Fintype.card_congr _ _ (@instFintypeProd _ _ fZ fW) fX
          ((addSpanProdEquiv Z W).trans eIso).toEquiv).symm
      have hZpos : 1 ≤ @Fintype.card (objMod M_fam Z) fZ := @Fintype.card_pos _ fZ ⟨0⟩
      have hWgt : 1 < @Fintype.card (objMod M_fam W) fW :=
        @Fintype.one_lt_card_iff _ fW |>.mpr ⟨0, w₀, hw₀.symm⟩
      have hlt : @Fintype.card (objMod M_fam Z) fZ < n := by
        rw [← hcard]; change @Fintype.card (objMod M_fam Z) fZ < @Fintype.card (objMod M_fam X) fX
        rw [hcardEq]; nlinarith
      exact ih _ hlt Z p' hp'Epi rfl
  exact hInd _ X₀ p₀ hp₀Epi rfl

/-- Chosen projective cover object `projCoverObj M_fam hIndec F` (`Z_F` in the source paper). -/
noncomputable def projCoverObj (hIndec : ∀ i, Indecomposable (M_fam i))
    (F : AddFunctorCat M_fam) : AddSpan M_fam :=
  (exists_isProjectiveCover M_fam hIndec F).choose

/-- Chosen projective cover morphism `projCover M_fam hIndec F : homFunctor (projCoverObj F) ⟶ F`.
-/
noncomputable def projCover (hIndec : ∀ i, Indecomposable (M_fam i))
    (F : AddFunctorCat M_fam) : homFunctor M_fam (projCoverObj M_fam hIndec F) ⟶ F :=
  (exists_isProjectiveCover M_fam hIndec F).choose_spec.choose

theorem isProjectiveCover_projCover (hIndec : ∀ i, Indecomposable (M_fam i))
    (F : AddFunctorCat M_fam) : IsProjectiveCover (projCover M_fam hIndec F) :=
  (exists_isProjectiveCover M_fam hIndec F).choose_spec.choose_spec

/-- **Existence of minimal presentations** for every functor `F : AddFunctorCat M_fam` under
indecomposability of `M_fam`. -/
theorem exists_isMinimalPresentation (hIndec : ∀ i, Indecomposable (M_fam i))
    (F : AddFunctorCat M_fam) :
    ∃ (X Y : AddSpan M_fam) (f : X ⟶ Y) (p : homFunctor M_fam X ⟶ F),
      IsMinimalPresentation f p := by
  let X := projCoverObj M_fam hIndec F; let p := projCover M_fam hIndec F
  have hp : IsProjectiveCover p := isProjectiveCover_projCover M_fam hIndec F
  let K := (AddSubfunctor.ker p).toFunctor
  let Y := projCoverObj M_fam hIndec K; let q := projCover M_fam hIndec K
  have hq : IsProjectiveCover q := isProjectiveCover_projCover M_fam hIndec K
  let f : X ⟶ Y := (homMapEquiv M_fam X Y).symm (q ≫ (AddSubfunctor.ker p).ι)
  have hf : homMap M_fam f = q ≫ (AddSubfunctor.ker p).ι :=
    (homMapEquiv M_fam X Y).apply_symm_apply _
  have hPres : IsPresentation f p := by
    refine ⟨hp.1, fun N φ ↦ ⟨fun hφ0 ↦ ?_, ?_⟩⟩
    · obtain ⟨ρ, hρ⟩ :=
        (AddFunctorCat.epi_iff_surjective_app q).mp hq.1 N ⟨φ, AddSubfunctor.mem_ker.mpr hφ0⟩
      refine ⟨ρ, ?_⟩
      have hcomp : f ≫ ρ = (q.hom.app N ρ).1 :=
        congrArg (fun η : homFunctor M_fam Y ⟶ homFunctor M_fam X ↦ η.hom.app N ρ) hf
      exact hcomp.trans (congrArg Subtype.val hρ)
    · rintro ⟨ρ, rfl⟩
      have h0 : homMap M_fam f ≫ p = 0 := by
        rw [hf, Category.assoc]
        have hker0 : (AddSubfunctor.ker p).ι ≫ p = 0 := by
          ext M x; simp only [AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_zero_app_apply]
          exact AddSubfunctor.mem_ker.mp x.2
        rw [hker0, comp_zero]
      exact congrArg (fun η : homFunctor M_fam Y ⟶ F ↦ η.hom.app N ρ) h0
  have hlift : (AddSubfunctor.ker p).lift (homMap M_fam f) hPres.ker_eq_range_homMap.ge = q := by
    rw [← cancel_mono (AddSubfunctor.ker p).ι, AddSubfunctor.lift_ι, hf]
  exact ⟨X, Y, f, p,
    (isMinimalPresentation_iff_ker_projectiveCover f p hPres).mpr ⟨hp, hlift ▸ hq⟩⟩

end ProjectiveCoversAndPresentations

end Papers.arxiv_2603_26368
