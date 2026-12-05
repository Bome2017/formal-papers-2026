module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Wang-Maścianica, "You may implement
   this later: Cofunctors as partial implementations", arXiv:2608.27180,
   https://arxiv.org/abs/2608.27180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Products.Basic
public import Papers.arxiv_2608_27180.Defs

/-!
# Special Cases and Pointwise Cofunctor Equivalence for Partial Implementations

This module proves the special-case characterizations and pointwise cofunctor equivalence in
Sections 2 and 3 of Vincent Wang-Maścianica, *You may implement this later: Cofunctors as partial
implementations* (`arXiv:2608.27180`, `main.tex`, lines 92–101):

## Main results

- **Constant-parameter specialization** (`main.tex:92`):
  `elementsConstToProdDiscrete`, `prodDiscreteToElementsConst`,
  `PartialImplementation.toProdDiscreteFunctor`, and
  `PartialImplementation.ofBijectiveProdDiscreteFunctor`.
- **Singleton-choice specialization to ordinary functors** (`main.tex:92–96`):
  `PartialImplementation.toFunctorOfUnique` and `PartialImplementation.ofBijectiveFunctor`.
- **Equivalence with Clarke's pointwise cofunctors** (`main.tex:100`, Clarke 2021, Def. 2.4):
  `PartialImplementation.toCofunctor`, `Cofunctor.toPartialImplementation`,
  `Cofunctor.toPartialImplementation_toCofunctor`, and
  `PartialImplementation.toCofunctor_toPartialImplementation_equiv`.
-/

public section

namespace Papers.arxiv_2608_27180

open CategoryTheory

universe w w' v₁ v₂ u₁ u₂

/-! ### Section 2 Special Cases: Constant Parameters and Singleton Choices (`main.tex:92–96`) -/

section SpecialCases

variable {S : Type u₁} [Category.{v₁} S] {P : Type u₂} [Category.{v₂} P]

/-- Strict forward functor `∫_S (const Q) ⥤ S × Discrete Q` (`main.tex:92`). -/
@[expose, simps]
def elementsConstToProdDiscrete (S : Type u₁) [Category.{v₁} S] (Q : Type w) :
    ((Functor.const S).obj Q).Elements ⥤ S × Discrete Q where
  obj x := (x.obj, Discrete.mk x.val)
  map {x y} f := (f.hom, eqToHom (congrArg Discrete.mk f.map_val))
  map_id x := by
    apply Prod.ext
    · rfl
    · exact Subsingleton.elim _ _
  map_comp f g := by
    apply Prod.ext
    · rfl
    · exact Subsingleton.elim _ _

/-- Strict inverse functor `S × Discrete Q ⥤ ∫_S (const Q)` (`main.tex:92`). -/
@[expose, simps]
def prodDiscreteToElementsConst (S : Type u₁) [Category.{v₁} S] (Q : Type w) :
    S × Discrete Q ⥤ ((Functor.const S).obj Q).Elements where
  obj x := ((Functor.const S).obj Q).elementsMk x.1 x.2.as
  map f := Functor.Elements.homMk f.1 (Discrete.eq_of_hom f.2)
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

/-- `elementsConstToProdDiscrete` and `prodDiscreteToElementsConst` are strict inverses. -/
theorem elementsConstToProdDiscrete_comp_inv (S : Type u₁) [Category.{v₁} S] (Q : Type w) :
    elementsConstToProdDiscrete S Q ⋙ prodDiscreteToElementsConst S Q = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  apply Functor.Elements.hom_ext
  change f.hom = (eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y)).hom
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `prodDiscreteToElementsConst` and `elementsConstToProdDiscrete` are strict inverses. -/
theorem prodDiscreteToElementsConst_comp_hom (S : Type u₁) [Category.{v₁} S] (Q : Type w) :
    prodDiscreteToElementsConst S Q ⋙ elementsConstToProdDiscrete S Q = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  apply Prod.ext
  · change f.1 = (eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y)).1
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  · exact Subsingleton.elim _ _

/-- Constant-parameter specialization (`main.tex:92`): when every choice fibre is identified with a
global parameter type `Q` and every transport acts as the identity, a partial implementation yields
a globally parameterised functor `S × Discrete Q ⥤ P`. -/
@[expose]
def PartialImplementation.toProdDiscreteFunctor (I : PartialImplementation.{w} S P) (Q : Type w')
    (e : ∀ A : S, I.choice A ≃ Q)
    (he : ∀ {A B : S} (f : A ⟶ B) (c : I.choice A), e B (I.transport f c) = e A c) :
    S × Discrete Q ⥤ P where
  obj x := I.implObj x.1 ((e x.1).symm x.2.as)
  map {x y} f :=
    have htr : I.transport f.1 ((e x.1).symm x.2.as) = (e y.1).symm y.2.as := by
      apply (e y.1).injective
      rw [he f.1 _, _root_.Equiv.apply_symm_apply, _root_.Equiv.apply_symm_apply]
      exact Discrete.eq_of_hom f.2
    I.implement f.1 ((e x.1).symm x.2.as) ≫ eqToHom (congrArg (I.implObj y.1) htr)
  map_id x := I.implement_id_comp_eqToHom x.1 ((e x.1).symm x.2.as)
  map_comp {x y z} f g := by
    have hf : I.transport f.1 ((e x.1).symm x.2.as) = (e y.1).symm y.2.as := by
      apply (e y.1).injective
      rw [he f.1 _, _root_.Equiv.apply_symm_apply, _root_.Equiv.apply_symm_apply]
      exact Discrete.eq_of_hom f.2
    change I.implement (f.1 ≫ g.1) ((e x.1).symm x.2.as) ≫ eqToHom _ =
      (I.implement f.1 ((e x.1).symm x.2.as) ≫ eqToHom _) ≫
        (I.implement g.1 ((e y.1).symm y.2.as) ≫ eqToHom _)
    rw [I.implement_comp f.1 g.1 ((e x.1).symm x.2.as), I.implement_congr g.1 hf]
    simp only [Category.assoc, eqToHom_trans]

@[simp]
lemma PartialImplementation.toProdDiscreteFunctor_obj (I : PartialImplementation.{w} S P)
    (Q : Type w') (e : ∀ A : S, I.choice A ≃ Q)
    (he : ∀ {A B : S} (f : A ⟶ B) (c : I.choice A), e B (I.transport f c) = e A c)
    (x : S × Discrete Q) :
    (I.toProdDiscreteFunctor Q e he).obj x = I.implObj x.1 ((e x.1).symm x.2.as) :=
  rfl

/-- The globally parameterised functor induced by a constant-choice partial implementation is
bijective on objects. -/
theorem PartialImplementation.toProdDiscreteFunctor_obj_bijective
    (I : PartialImplementation.{w} S P) (Q : Type w') (e : ∀ A : S, I.choice A ≃ Q)
    (he : ∀ {A B : S} (f : A ⟶ B) (c : I.choice A), e B (I.transport f c) = e A c) :
    Function.Bijective (I.toProdDiscreteFunctor Q e he).obj := by
  let ψ : S × Discrete Q ≃ (A : S) × I.choice A :=
    { toFun := fun x ↦ ⟨x.1, (e x.1).symm x.2.as⟩
      invFun := fun x ↦ (x.1, Discrete.mk (e x.1 x.2))
      left_inv := fun ⟨A, ⟨q⟩⟩ ↦ by simp only [_root_.Equiv.apply_symm_apply]
      right_inv := fun ⟨A, c⟩ ↦ by simp only [_root_.Equiv.symm_apply_apply] }
  have hcomp : (I.toProdDiscreteFunctor Q e he).obj =
      (fun x : (A : S) × I.choice A ↦ I.implObj x.1 x.2) ∘ ψ := rfl
  rw [hcomp]
  exact I.implObj_bijective.comp ψ.bijective

/-- Conversely, any bijective-on-objects globally parameterised functor `S × Discrete Q ⥤ P`
defines a constant-choice partial implementation (`main.tex:92`). -/
@[expose]
def PartialImplementation.ofBijectiveProdDiscreteFunctor {Q : Type w}
    (F : S × Discrete Q ⥤ P) (hF : Function.Bijective F.obj) :
    PartialImplementation.{w} S P where
  choice _ := Q
  transport _ q := q
  transport_id _ _ := rfl
  transport_comp _ _ _ := rfl
  implObj A q := F.obj (A, Discrete.mk q)
  implObj_bijective := by
    let ψ : ((A : S) × Q) ≃ S × Discrete Q :=
      { toFun := fun x ↦ (x.1, Discrete.mk x.2)
        invFun := fun x ↦ ⟨x.1, x.2.as⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_⟩⟩ ↦ rfl }
    have hcomp : (fun x : (A : S) × Q ↦ F.obj (x.1, Discrete.mk x.2)) = F.obj ∘ ψ := rfl
    rw [hcomp]
    exact hF.comp ψ.bijective
  implement {A B} f q := F.map ((f, 𝟙 (Discrete.mk q)) : (A, Discrete.mk q) ⟶ (B, Discrete.mk q))
  implement_id A q := by
    simp only [eqToHom_refl]
    exact F.map_id (A, Discrete.mk q)
  implement_comp {A B C} f g q := by
    simp only [eqToHom_refl, Category.comp_id]
    let u : (A, Discrete.mk q) ⟶ (B, Discrete.mk q) := (f, 𝟙 (Discrete.mk q))
    let v : (B, Discrete.mk q) ⟶ (C, Discrete.mk q) := (g, 𝟙 (Discrete.mk q))
    have huv : u ≫ v = ((f ≫ g, 𝟙 (Discrete.mk q)) : (A, Discrete.mk q) ⟶ (C, Discrete.mk q)) := by
      apply Prod.ext
      · rfl
      · exact Subsingleton.elim _ _
    rw [← huv, F.map_comp]

/-- Recovering `F : S × Discrete Q ⥤ P` from `ofBijectiveProdDiscreteFunctor F hF`. -/
theorem PartialImplementation.ofBijectiveProdDiscreteFunctor_toProdDiscreteFunctor
    {Q : Type w} (F : S × Discrete Q ⥤ P) (hF : Function.Bijective F.obj) :
    (PartialImplementation.ofBijectiveProdDiscreteFunctor F hF).toProdDiscreteFunctor
      Q (fun _ ↦ _root_.Equiv.refl Q) (fun _ _ ↦ rfl) = F := by
  refine CategoryTheory.Functor.ext (fun ⟨A, ⟨q⟩⟩ ↦ rfl) (fun ⟨A, ⟨q₁⟩⟩ ⟨B, ⟨q₂⟩⟩ ⟨f, hq⟩ ↦ ?_)
  cases Discrete.eq_of_hom hq
  have hq' : hq = 𝟙 (Discrete.mk q₁) := Subsingleton.elim _ _
  subst hq'
  change F.map ((f, 𝟙 (Discrete.mk q₁)) : (A, Discrete.mk q₁) ⟶ (B, Discrete.mk q₁)) ≫
      eqToHom rfl =
    eqToHom rfl ≫ F.map (f, 𝟙 (Discrete.mk q₁)) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- When every choice fibre is a singleton, every transport is forced to be the unique map
(`main.tex:92`). -/
theorem PartialImplementation.transport_eq_of_subsingleton (I : PartialImplementation.{w} S P)
    [∀ A, Subsingleton (I.choice A)] {A B : S} (f : A ⟶ B) (c : I.choice A) (d : I.choice B) :
    I.transport f c = d :=
  Subsingleton.elim _ _

/-- Singleton-choice specialization (`main.tex:92–96`): when every `choice A` is a singleton,
a partial implementation reduces directly to an ordinary categorical functor `S ⥤ P` with
`F(A) = I(A, *)` and `F(f) = impl(f, *)`. -/
@[expose]
def PartialImplementation.toFunctorOfUnique (I : PartialImplementation.{w} S P)
    [∀ A, Unique (I.choice A)] : S ⥤ P where
  obj A := I.implObj A default
  map {A B} f :=
    I.implement f default ≫ eqToHom (congrArg (I.implObj B) (Subsingleton.elim _ _))
  map_id A := I.implement_id_comp_eqToHom A default
  map_comp {A B C} f g := by
    have htr : I.transport f default = default := Subsingleton.elim _ _
    rw [I.implement_comp f g default, I.implement_congr g htr]
    simp only [Category.assoc, eqToHom_trans]

@[simp]
lemma PartialImplementation.toFunctorOfUnique_obj (I : PartialImplementation.{w} S P)
    [∀ A, Unique (I.choice A)] (A : S) :
    I.toFunctorOfUnique.obj A = I.implObj A default :=
  rfl

lemma PartialImplementation.toFunctorOfUnique_map (I : PartialImplementation.{w} S P)
    [∀ A, Unique (I.choice A)] {A B : S} (f : A ⟶ B) :
    I.toFunctorOfUnique.map f =
      I.implement f default ≫ eqToHom (congrArg (I.implObj B) (Subsingleton.elim _ _)) :=
  rfl

/-- The ordinary functor obtained from a singleton-choice partial implementation is bijective on
objects. -/
theorem PartialImplementation.toFunctorOfUnique_obj_bijective (I : PartialImplementation.{w} S P)
    [∀ A, Unique (I.choice A)] :
    Function.Bijective I.toFunctorOfUnique.obj := by
  let ψ : S ≃ (A : S) × I.choice A :=
    { toFun := fun A ↦ ⟨A, default⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨A, c⟩ ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)) }
  have hcomp : I.toFunctorOfUnique.obj =
      (fun x : (A : S) × I.choice A ↦ I.implObj x.1 x.2) ∘ ψ := rfl
  rw [hcomp]
  exact I.implObj_bijective.comp ψ.bijective

/-- Conversely, every bijective-on-objects functor `F : S ⥤ P` defines a singleton-choice partial
implementation with `choice A = PUnit` (`main.tex:92–96`). -/
@[expose]
def PartialImplementation.ofBijectiveFunctor (F : S ⥤ P) (hF : Function.Bijective F.obj) :
    PartialImplementation.{w} S P where
  choice _ := PUnit.{w + 1}
  transport _ _ := PUnit.unit
  transport_id _ _ := rfl
  transport_comp _ _ _ := rfl
  implObj A _ := F.obj A
  implObj_bijective := by
    let ψ : ((A : S) × PUnit.{w + 1}) ≃ S :=
      { toFun := fun x ↦ x.1
        invFun := fun A ↦ ⟨A, PUnit.unit⟩
        left_inv := fun ⟨_, PUnit.unit⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcomp : (fun x : (A : S) × PUnit.{w + 1} ↦ F.obj x.1) = F.obj ∘ ψ := rfl
    rw [hcomp]
    exact hF.comp ψ.bijective
  implement f _ := F.map f
  implement_id A _ := by simp only [F.map_id, eqToHom_refl]
  implement_comp f g _ := by simp only [F.map_comp, eqToHom_refl, Category.comp_id]

/-- Exact round-trip: `ofBijectiveFunctor` followed by `toFunctorOfUnique` recovers `F`. -/
theorem PartialImplementation.ofBijectiveFunctor_toFunctorOfUnique
    (F : S ⥤ P) (hF : Function.Bijective F.obj) :
    @PartialImplementation.toFunctorOfUnique _ _ _ _
      (PartialImplementation.ofBijectiveFunctor.{w} F hF)
      (fun _ ↦ inferInstanceAs (Unique PUnit.{w + 1})) = F := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
  change F.map _ ≫ eqToHom rfl = eqToHom rfl ≫ F.map _ ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

end SpecialCases

/-! ### Section 3: Partial Implementations ↔ Clarke's Pointwise Cofunctors (`main.tex:100`) -/

section PointwiseEquivalence

variable {S : Type u₁} [Category.{v₁} S] {P : Type u₂} [Category.{v₂} P]

private lemma objEquiv_symm_implObj (I : PartialImplementation.{w} S P) (A : S) (c : I.choice A) :
    I.objEquiv.symm (I.implObj A c) = I.choiceFunctor.elementsMk A c := by
  rw [← I.objEquiv_apply (I.choiceFunctor.elementsMk A c)]
  exact I.objEquiv.symm_apply_apply _

private lemma implObj_objEquiv_symm (I : PartialImplementation.{w} S P) (p : P) :
    I.implObj (I.objEquiv.symm p).obj (I.objEquiv.symm p).val = p := by
  rw [← I.objEquiv_apply (I.objEquiv.symm p)]
  exact I.objEquiv.apply_symm_apply p

private lemma transport_elements_eq (I : PartialImplementation.{w} S P)
    {q : I.choiceFunctor.Elements} {B C : S} {c' : I.choice B}
    (hq : q = I.choiceFunctor.elementsMk B c') (g : B ⟶ C) :
    I.transport (eqToHom (congrArg Functor.Elements.obj hq) ≫ g) q.val = I.transport g c' := by
  cases hq
  change I.transport (eqToHom rfl ≫ g) c' = I.transport g c'
  rw [eqToHom_refl, Category.id_comp]

private lemma implement_elements_eq (I : PartialImplementation.{w} S P)
    {q : I.choiceFunctor.Elements} {B C : S} {c' : I.choice B}
    (hq : q = I.choiceFunctor.elementsMk B c') (g : B ⟶ C) :
    I.implement (eqToHom (congrArg Functor.Elements.obj hq) ≫ g) q.val =
      eqToHom (congrArg (fun x : I.choiceFunctor.Elements ↦ I.implObj x.obj x.val) hq) ≫
        I.implement g c' ≫
        eqToHom (congrArg (I.implObj C) (transport_elements_eq I hq g).symm) := by
  cases hq
  change I.implement (eqToHom rfl ≫ g) c' =
    eqToHom rfl ≫ I.implement g c' ≫ eqToHom _
  have hg : eqToHom (rfl : B = B) ≫ g = g := by rw [eqToHom_refl, Category.id_comp]
  have hstep : ∀ {g₁ g₂ : B ⟶ C} (h : g₁ = g₂),
      I.implement g₁ c' = I.implement g₂ c' ≫
        eqToHom (congrArg (I.implObj C) (by cases h; rfl)) := by
    rintro g₁ _ rfl
    simp only [eqToHom_refl, Category.comp_id]
  refine (hstep hg).trans ?_
  rw [eqToHom_refl (X := I.implObj B c')]
  exact (Category.id_comp _).symm

/-- Every partial implementation `I : PartialImplementation S P` determines a Clarke pointwise
cofunctor `S ⇸ P` (`main.tex`, Section 3, line 100; Clarke 2021, Definition 2.4). -/
noncomputable def PartialImplementation.toCofunctor (I : PartialImplementation.{w} S P) :
    Cofunctor S P where
  obj p := (I.objEquiv.symm p).obj
  cod p {B} f := I.implObj B (I.transport f (I.objEquiv.symm p).val)
  hom p {B} f :=
    eqToHom (implObj_objEquiv_symm I p).symm ≫ I.implement f (I.objEquiv.symm p).val
  obj_cod p {B} f := congrArg Functor.Elements.obj (objEquiv_symm_implObj I B _)
  cod_id p := by
    let c : I.choice (I.objEquiv.symm p).obj := (I.objEquiv.symm p).val
    change I.implObj (I.objEquiv.symm p).obj (I.transport (𝟙 _) c) = p
    rw [I.transport_id]
    exact implObj_objEquiv_symm I p
  hom_id p := by
    let c : I.choice (I.objEquiv.symm p).obj := (I.objEquiv.symm p).val
    change eqToHom _ ≫ I.implement (𝟙 _) c = eqToHom _
    rw [I.implement_id, eqToHom_trans]
  cod_comp p {B C} f g := by
    let c : I.choice (I.objEquiv.symm p).obj := (I.objEquiv.symm p).val
    have he := objEquiv_symm_implObj I B (I.transport f c)
    change I.implObj C (I.transport (f ≫ g) c) =
      I.implObj C (I.transport (eqToHom (congrArg Functor.Elements.obj he) ≫ g)
        (I.objEquiv.symm (I.implObj B (I.transport f c))).val)
    rw [transport_elements_eq I he g, I.transport_comp]
  hom_comp p {B C} f g := by
    let c : I.choice (I.objEquiv.symm p).obj := (I.objEquiv.symm p).val
    have he := objEquiv_symm_implObj I B (I.transport f c)
    change eqToHom _ ≫ I.implement (f ≫ g) c =
      (eqToHom _ ≫ I.implement f c) ≫
        (eqToHom _ ≫ I.implement (eqToHom (congrArg Functor.Elements.obj he) ≫ g)
          (I.objEquiv.symm (I.implObj B (I.transport f c))).val) ≫ eqToHom _
    rw [implement_elements_eq I he g, I.implement_comp f g c]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Object map of `PartialImplementation.toCofunctor`. -/
theorem PartialImplementation.toCofunctor_obj (I : PartialImplementation.{w} S P) (p : P) :
    I.toCofunctor.obj p = (I.objEquiv.symm p).obj := by
  rfl

/-- Object map of `PartialImplementation.toCofunctor` on `I.implObj A c`. -/
theorem PartialImplementation.toCofunctor_obj_implObj (I : PartialImplementation.{w} S P)
    (A : S) (c : I.choice A) :
    I.toCofunctor.obj (I.implObj A c) = A := by
  rw [I.toCofunctor_obj, objEquiv_symm_implObj I A c]

/-- Lift formula for `PartialImplementation.toCofunctor` evaluated at `I.implObj A c`. -/
theorem PartialImplementation.toCofunctor_lift_implObj (I : PartialImplementation.{w} S P)
    (A : S) (c : I.choice A) {B : S} (f : A ⟶ B) :
    I.toCofunctor.lift (I.implObj A c) (eqToHom (I.toCofunctor_obj_implObj A c) ≫ f) =
      ⟨I.implObj B (I.transport f c), I.implement f c⟩ := by
  have h := objEquiv_symm_implObj I A c
  have hstep : ∀ {q : I.choiceFunctor.Elements} (hq : q = I.choiceFunctor.elementsMk A c)
      (hqp : I.implObj q.obj q.val = I.implObj A c),
      (⟨I.implObj B (I.transport (eqToHom (congrArg Functor.Elements.obj hq) ≫ f) q.val),
          eqToHom hqp.symm ≫ I.implement (eqToHom (congrArg Functor.Elements.obj hq) ≫ f) q.val⟩ :
          (r : P) × (I.implObj A c ⟶ r)) =
        ⟨I.implObj B (I.transport f c), I.implement f c⟩ := by
    rintro q rfl hqp
    change (⟨I.implObj B (I.transport (eqToHom rfl ≫ f) c),
        eqToHom rfl ≫ I.implement (eqToHom rfl ≫ f) c⟩ : (r : P) × (I.implObj A c ⟶ r)) = _
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
  exact hstep h (implObj_objEquiv_symm I (I.implObj A c))

/-- Every Clarke pointwise cofunctor `Φ : Cofunctor S P` determines a canonical partial
implementation whose choice fibre over `A` is `{ p : P // Φ.obj p = A }` (`main.tex:100`). -/
@[expose]
def Cofunctor.toPartialImplementation (Φ : Cofunctor S P) :
    PartialImplementation.{u₂} S P where
  choice A := { p : P // Φ.obj p = A }
  transport {A B} f c := ⟨Φ.cod c.1 (eqToHom c.2 ≫ f), Φ.obj_cod c.1 (eqToHom c.2 ≫ f)⟩
  transport_id A c := by
    cases c with
    | mk p hp =>
      cases hp
      apply Subtype.ext
      dsimp only
      rw [eqToHom_refl, Category.id_comp, Φ.cod_id]
  transport_comp {A B C} f g c := by
    cases c with
    | mk p hp =>
      cases hp
      apply Subtype.ext
      dsimp only
      have hfg : eqToHom (rfl : Φ.obj p = Φ.obj p) ≫ (f ≫ g) = f ≫ g := by
        rw [eqToHom_refl, Category.id_comp]
      have hf : eqToHom (rfl : Φ.obj p = Φ.obj p) ≫ f = f := by
        rw [eqToHom_refl, Category.id_comp]
      have hstep : ∀ {f₁ f₂ : Φ.obj p ⟶ B} (h : f₁ = f₂),
          Φ.cod (Φ.cod p f₁) (eqToHom (Φ.obj_cod p f₁) ≫ g) =
            Φ.cod (Φ.cod p f₂) (eqToHom (Φ.obj_cod p f₂) ≫ g) := by
        rintro f₁ _ rfl; rfl
      rw [Φ.cod_congr p hfg, Φ.cod_comp p f g, hstep hf.symm]
  implObj _ c := c.1
  implObj_bijective := by
    refine ⟨?_, ?_⟩
    · rintro ⟨A₁, ⟨p₁, hp₁⟩⟩ ⟨A₂, ⟨p₂, hp₂⟩⟩ h
      dsimp only at h
      subst h
      subst hp₁
      subst hp₂
      rfl
    · intro p
      exact ⟨⟨Φ.obj p, ⟨p, rfl⟩⟩, rfl⟩
  implement {A B} f c := Φ.hom c.1 (eqToHom c.2 ≫ f)
  implement_id A c := by
    cases c with
    | mk p hp =>
      cases hp
      dsimp only
      rw [Φ.hom_congr p (by rw [eqToHom_refl, Category.id_comp]), Φ.hom_id, eqToHom_trans]
  implement_comp {A B C} f g c := by
    cases c with
    | mk p hp =>
      cases hp
      dsimp only
      have hfg : eqToHom (rfl : Φ.obj p = Φ.obj p) ≫ (f ≫ g) = f ≫ g := by
        rw [eqToHom_refl, Category.id_comp]
      have hf : eqToHom (rfl : Φ.obj p = Φ.obj p) ≫ f = f := by
        rw [eqToHom_refl, Category.id_comp]
      have hstep : ∀ {f₁ f₂ : Φ.obj p ⟶ B} (h : f₁ = f₂),
          Φ.hom p f₁ ≫ Φ.hom (Φ.cod p f₁) (eqToHom (Φ.obj_cod p f₁) ≫ g) =
            Φ.hom p f₂ ≫ Φ.hom (Φ.cod p f₂) (eqToHom (Φ.obj_cod p f₂) ≫ g) ≫
              eqToHom (by cases h; rfl) := by
        rintro f₁ _ rfl
        simp only [eqToHom_refl, Category.comp_id]
      refine (Φ.hom_congr p hfg).trans ?_
      rw [Φ.hom_comp p f g]
      have h2 := hstep hf.symm
      rw [Category.assoc, Category.assoc, ← Category.assoc (Φ.hom p f), h2]
      simp only [Category.assoc, eqToHom_trans]

private lemma toPartialImpl_lift_eq (Φ : Cofunctor S P) (p : P) {B : S}
    {q : Φ.toPartialImplementation.choiceFunctor.Elements}
    (hq : q = Φ.toPartialImplementation.choiceFunctor.elementsMk (Φ.obj p) ⟨p, rfl⟩)
    (hqp : Φ.toPartialImplementation.implObj q.obj q.val = p)
    (f : q.obj ⟶ B) :
    (⟨Φ.toPartialImplementation.implObj B (Φ.toPartialImplementation.transport f q.val),
        eqToHom hqp.symm ≫ Φ.toPartialImplementation.implement f q.val⟩ : (r : P) × (p ⟶ r)) =
      Φ.lift p (eqToHom (congrArg Functor.Elements.obj hq).symm ≫ f) := by
  cases hq
  exact congrArg (Sigma.mk (Φ.cod p (eqToHom rfl ≫ f)))
    (Category.id_comp (Φ.hom p (eqToHom rfl ≫ f)))

/-- Strict round-trip: `Cofunctor.toPartialImplementation` followed by
`PartialImplementation.toCofunctor` recovers `Φ` literally (`main.tex:100`). -/
theorem Cofunctor.toPartialImplementation_toCofunctor (Φ : Cofunctor S P) :
    Φ.toPartialImplementation.toCofunctor = Φ := by
  have hsymm : ∀ p : P,
      Φ.toPartialImplementation.objEquiv.symm p =
        Φ.toPartialImplementation.choiceFunctor.elementsMk (Φ.obj p) ⟨p, rfl⟩ := by
    intro p
    apply Φ.toPartialImplementation.objEquiv.injective
    rw [Φ.toPartialImplementation.objEquiv.apply_symm_apply,
      Φ.toPartialImplementation.objEquiv_apply]
    rfl
  refine Cofunctor.ext ?_ (fun p {B} f ↦ ?_)
  · funext p
    change (Φ.toPartialImplementation.objEquiv.symm p).obj = Φ.obj p
    rw [hsymm p]
  · exact toPartialImpl_lift_eq Φ p (hsymm p) (implObj_objEquiv_symm _ p) f

private lemma cast_elements_val_eq {S : Type u₁} [Category.{v₁} S] {F : S ⥤ Type w}
    {q : F.Elements} {A : S} {c : F.obj A} (h : q = F.elementsMk A c) :
    cast (congrArg F.obj (congrArg Functor.Elements.obj h)) q.val = c := by
  cases h
  rfl

private lemma implObj_cast_val {S : Type u₁} [Category.{v₁} S] {P : Type u₂} [Category.{v₂} P]
    (I : PartialImplementation.{w} S P) {q : I.choiceFunctor.Elements} {A : S}
    (hp : q.obj = A) :
    I.implObj A (cast (congrArg I.choice hp) q.val) = I.implObj q.obj q.val := by
  cases hp
  rfl

/-- Round-trip isomorphism on partial implementations: `I` is canonically equivalent (by a
fibrewise bijection commuting with `transport`, `implObj`, and `implement`) to
`I.toCofunctor.toPartialImplementation` (`main.tex:100`). -/
noncomputable def PartialImplementation.toCofunctor_toPartialImplementation_equiv
    (I : PartialImplementation.{w} S P) :
    PartialImplementation.Equiv I I.toCofunctor.toPartialImplementation where
  choiceEquiv A :=
    { toFun := fun c ↦
        ⟨I.implObj A c, congrArg Functor.Elements.obj (objEquiv_symm_implObj I A c)⟩
      invFun := fun p ↦
        cast (congrArg I.choice p.2) (I.objEquiv.symm p.1).val
      left_inv := fun c ↦
        cast_elements_val_eq (F := I.choiceFunctor) (objEquiv_symm_implObj I A c)
      right_inv := fun ⟨p, hp⟩ ↦ by
        apply Subtype.ext
        have hp' : (I.objEquiv.symm p).obj = A := hp
        change I.implObj A (cast (congrArg I.choice hp') (I.objEquiv.symm p).val) = p
        rw [implObj_cast_val I hp']
        exact implObj_objEquiv_symm I p }
  transport_comm {A B} f c := by
    apply Subtype.ext
    have h := objEquiv_symm_implObj I A c
    change I.implObj B (I.transport f c) =
      I.implObj B (I.transport (eqToHom (congrArg Functor.Elements.obj h) ≫ f)
        (I.objEquiv.symm (I.implObj A c)).val)
    rw [transport_elements_eq I h f]
  implObj_comm _ _ := rfl
  implement_comm {A B} f c := by
    have h := objEquiv_symm_implObj I A c
    have h1 : I.implObj B (I.transport (eqToHom (congrArg Functor.Elements.obj h) ≫ f)
        (I.objEquiv.symm (I.implObj A c)).val) = I.implObj B (I.transport f c) :=
      congrArg (I.implObj B) (transport_elements_eq I h f)
    change I.implement f c =
      eqToHom rfl ≫
        (eqToHom (implObj_objEquiv_symm I (I.implObj A c)).symm ≫
          I.implement (eqToHom (congrArg Functor.Elements.obj h) ≫ f)
            (I.objEquiv.symm (I.implObj A c)).val) ≫
        eqToHom h1
    rw [implement_elements_eq I h f]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]

end PointwiseEquivalence

end Papers.arxiv_2608_27180
