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

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Core Definitions: Partial Implementations, Cofunctors, and Discrete Opfibrations

This module formalizes the core categorical structures of Vincent Wang-Maścianica,
*You may implement this later: Cofunctors as partial implementations* (`arXiv:2608.27180`),
Sections 2–3 (`main.tex`, lines 41–111):

## Main definitions

- `Papers.arxiv_2608_27180.PartialImplementation`: a partial implementation of a specification
  category `S` in a partial-implementation category `P`, given by state-dependent choices `choice`,
  functorial transports `transport` (equations (1)–(2)), an object bijection `implObj`, and a
  choice-parameterised morphism map `implement` satisfying equations (3)–(4).
- `Papers.arxiv_2608_27180.PartialImplementation.choiceFunctor`: the copresheaf `S ⥤ Type w`
  induced by `choice` and `transport`.
- `Papers.arxiv_2608_27180.PartialImplementation.comparisonFunctor`: the bijective-on-objects
  comparison functor `q : choiceFunctor.Elements ⥤ P`.
- `Papers.arxiv_2608_27180.Cofunctor`: Clarke's pointwise definition of a cofunctor `S ⇸ P`
  (Clarke 2021, Definition 2.4; Section 3, `main.tex:100`), together with identity and composition.
- `Papers.arxiv_2608_27180.IsDiscreteOpfibration`: a functor `p : Λ ⥤ S` admitting a unique lift
  for every base morphism out of `p.obj a`, phrased via Mathlib's `Functor.IsHomLift`.
- `Papers.arxiv_2608_27180.CofunctorSpan` and `Papers.arxiv_2608_27180.IdentityOnObjectsSpan`:
  Clarke's span presentation `S ⟵[p] Λ ⟶[q] P` with `p` a discrete opfibration and `q` bijective
  on objects (Clarke 2021, Lemma 2.6; Section 3, `main.tex:102–111`).
-/

public section

namespace Papers.arxiv_2608_27180

open CategoryTheory

universe w w' v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section PartialImplementation

/-- A partial implementation of a specification category `S` in a category `P` of partial
implementations (`main.tex`, Section 2, equations (1)–(4)).

It equips each specification object `A : S` with a type `choice A` of deferred implementation
choices, functorial pushforward transports `transport f : choice A → choice B` (equations (1)–(2)),
a bijection `implObj` from pairs `(A, c)` onto `P`, and a morphism map `implement` satisfying the
identity and staged-composition laws (equations (3)–(4)). -/
structure PartialImplementation (S : Type u₁) [Category.{v₁} S]
    (P : Type u₂) [Category.{v₂} P] where
  /-- The type of partial configuration / obligation states over each specification object `A`. -/
  choice : S → Type w
  /-- Pushforward transport `f_* : choice A → choice B` along a specification morphism `f`. -/
  transport : ∀ {A B : S}, (A ⟶ B) → choice A → choice B
  /-- Equation (1) (`eq:transport-id`): identities transport choices unchanged. -/
  transport_id : ∀ (A : S) (c : choice A), transport (𝟙 A) c = c
  /-- Equation (2) (`eq:transport-compose`): transports preserve composition. -/
  transport_comp : ∀ {A B C : S} (f : A ⟶ B) (g : B ⟶ C) (c : choice A),
    transport (f ≫ g) c = transport g (transport f c)
  /-- Object mapping `I(A, c) ∈ Ob(P)` selecting the partial implementation for `(A, c)`. -/
  implObj : (A : S) → choice A → P
  /-- The object mapping `(A, c) ↦ I(A, c)` is a bijection `Ob(∫_S Choice) ↔ Ob(P)`. -/
  implObj_bijective : Function.Bijective (fun x : (A : S) × choice A ↦ implObj x.1 x.2)
  /-- Choice-parameterised morphism map `impl(f, c) : I(A, c) ⟶ I(B, f_* c)`. -/
  implement : ∀ {A B : S} (f : A ⟶ B) (c : choice A),
    implObj A c ⟶ implObj B (transport f c)
  /-- Equation (3) (`eq:implement-id`): identity specification changes induce identity
  implementation changes (modulo the transport-identity equality). -/
  implement_id : ∀ (A : S) (c : choice A),
    implement (𝟙 A) c = eqToHom (congrArg (implObj A) (transport_id A c).symm)
  /-- Equation (4) (`eq:implement-compose`): implementing a composite specification change equals
  implementing the first stage, transporting the choice, and implementing the second stage. -/
  implement_comp : ∀ {A B C : S} (f : A ⟶ B) (g : B ⟶ C) (c : choice A),
    implement (f ≫ g) c =
      implement f c ≫ implement g (transport f c) ≫
        eqToHom (congrArg (implObj C) (transport_comp f g c).symm)

namespace PartialImplementation

variable {S : Type u₁} [Category.{v₁} S] {P : Type u₂} [Category.{v₂} P]

attribute [simp] transport_id transport_comp

/-- The copresheaf `Choice : S ⥤ Type w` associated to a partial implementation
(`main.tex`, Section 2, lines 47–51). -/
@[expose, simps]
def choiceFunctor (I : PartialImplementation.{w} S P) : S ⥤ Type w where
  obj A := I.choice A
  map f := TypeCat.ofHom (fun c ↦ I.transport f c)
  map_id A := by
    ext c
    exact I.transport_id A c
  map_comp f g := by
    ext c
    exact I.transport_comp f g c

/-- Canonical bijection between the sigma type `(A : S) × I.choice A` and objects of
`I.choiceFunctor.Elements`. -/
@[expose, simps]
def sigmaEquivElements (I : PartialImplementation.{w} S P) :
    ((A : S) × I.choice A) ≃ I.choiceFunctor.Elements where
  toFun x := ⟨x.2⟩
  invFun x := ⟨x.obj, x.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The object bijection `Ob(∫_S Choice) ≃ Ob(P)` of a partial implementation. -/
noncomputable def objEquiv (I : PartialImplementation.{w} S P) :
    I.choiceFunctor.Elements ≃ P :=
  I.sigmaEquivElements.symm.trans (Equiv.ofBijective _ I.implObj_bijective)

@[simp]
lemma objEquiv_apply (I : PartialImplementation.{w} S P) (x : I.choiceFunctor.Elements) :
    I.objEquiv x = I.implObj x.obj x.val := by
  simp only [objEquiv, Equiv.trans_apply, Equiv.ofBijective_apply]
  rfl

/-- Implementing an identity morphism composed with `eqToHom` from `transport_id` yields the
identity morphism on `I.implObj A c`. -/
@[simp]
lemma implement_id_comp_eqToHom (I : PartialImplementation.{w} S P) (A : S) (c : I.choice A) :
    I.implement (𝟙 A) c ≫ eqToHom (congrArg (I.implObj A) (I.transport_id A c)) =
      𝟙 (I.implObj A c) := by
  rw [I.implement_id A c, eqToHom_trans, eqToHom_refl]

/-- Congruence lemma for `implement` along an equality of choices. -/
lemma implement_congr (I : PartialImplementation.{w} S P) {A B : S} (f : A ⟶ B)
    {c₁ c₂ : I.choice A} (hc : c₁ = c₂) :
    I.implement f c₁ =
      eqToHom (congrArg (I.implObj A) hc) ≫ I.implement f c₂ ≫
        eqToHom (congrArg (I.implObj B) (congrArg (I.transport f) hc.symm)) := by
  cases hc
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The comparison functor `q : ∫_S Choice ⥤ P` induced by a partial implementation
(`main.tex`, Section 2, line 55). -/
@[expose, simps]
def comparisonFunctor (I : PartialImplementation.{w} S P) :
    I.choiceFunctor.Elements ⥤ P where
  obj x := I.implObj x.obj x.val
  map {x y} f := I.implement f.hom x.val ≫ eqToHom (congrArg (I.implObj y.obj) f.map_val)
  map_id x := by
    cases x with
    | mk cx =>
      exact I.implement_id_comp_eqToHom _ cx
  map_comp {x y z} f g := by
    cases x with
    | mk cx =>
      cases y with
      | mk cy =>
        cases z with
        | mk cz =>
          change I.choice _ at cx cy cz
          have hf : I.transport f.hom cx = cy := f.map_val
          have hg : I.transport g.hom cy = cz := g.map_val
          have hcomp : I.transport (f.hom ≫ g.hom) cx = cz := by
            rw [I.transport_comp, hf, hg]
          change I.implement (f.hom ≫ g.hom) cx ≫ eqToHom (congrArg (I.implObj _) hcomp) =
            (I.implement f.hom cx ≫ eqToHom (congrArg (I.implObj _) hf)) ≫
              (I.implement g.hom cy ≫ eqToHom (congrArg (I.implObj _) hg))
          rw [I.implement_comp f.hom g.hom cx, I.implement_congr g.hom hf]
          simp only [Category.assoc, eqToHom_trans]

/-- The comparison functor `q : ∫_S Choice ⥤ P` is bijective on objects (`main.tex`, line 55). -/
theorem comparisonFunctor_obj_bijective (I : PartialImplementation.{w} S P) :
    Function.Bijective I.comparisonFunctor.obj := by
  have hcomp : I.comparisonFunctor.obj ∘ I.sigmaEquivElements =
      fun x : (A : S) × I.choice A ↦ I.implObj x.1 x.2 := rfl
  exact (Function.Bijective.of_comp_iff _ I.sigmaEquivElements.bijective).mp
    (hcomp.symm ▸ I.implObj_bijective)

/-- An isomorphism between two partial implementations of `S` in `P` consists of a natural
isomorphism between their choice functors that commutes strictly with `implObj` and `implement`. -/
structure Equiv (I : PartialImplementation.{w} S P) (J : PartialImplementation.{w'} S P) where
  /-- Fibrewise bijection `I.choice A ≃ J.choice A` for each specification object `A`. -/
  choiceEquiv : ∀ A : S, I.choice A ≃ J.choice A
  /-- Compatibility of the fibrewise bijections with pushforward transports. -/
  transport_comm : ∀ {A B : S} (f : A ⟶ B) (c : I.choice A),
    choiceEquiv B (I.transport f c) = J.transport f (choiceEquiv A c)
  /-- Compatibility with object assignments `implObj`. -/
  implObj_comm : ∀ (A : S) (c : I.choice A),
    J.implObj A (choiceEquiv A c) = I.implObj A c
  /-- Compatibility with morphism implementations `implement`. -/
  implement_comm : ∀ {A B : S} (f : A ⟶ B) (c : I.choice A),
    I.implement f c =
      eqToHom (implObj_comm A c).symm ≫
        J.implement f (choiceEquiv A c) ≫
        eqToHom ((congrArg (J.implObj B) (transport_comm f c)).symm.trans
          (implObj_comm B (I.transport f c)))

/-- Symmetry of partial-implementation equivalence. -/
def Equiv.symm {I : PartialImplementation.{w} S P} {J : PartialImplementation.{w'} S P}
    (e : Equiv I J) : Equiv J I where
  choiceEquiv A := (e.choiceEquiv A).symm
  transport_comm {A B} f d := by
    apply (e.choiceEquiv B).injective
    rw [e.transport_comm, _root_.Equiv.apply_symm_apply, _root_.Equiv.apply_symm_apply]
  implObj_comm A d := by
    have h := e.implObj_comm A ((e.choiceEquiv A).symm d)
    simpa only [_root_.Equiv.apply_symm_apply] using h.symm
  implement_comm {A B} f d := by
    obtain ⟨c, rfl⟩ := (e.choiceEquiv A).surjective d
    have htr : (e.choiceEquiv B).symm (J.transport f (e.choiceEquiv A c)) = I.transport f c := by
      rw [← e.transport_comm f c, _root_.Equiv.symm_apply_apply]
    have hcomm := e.implement_comm f c
    have h1 : eqToHom (e.implObj_comm A c) ≫ I.implement f c =
        J.implement f (e.choiceEquiv A c) ≫
          eqToHom ((congrArg (J.implObj B) (e.transport_comm f c)).symm.trans
            (e.implObj_comm B (I.transport f c))) := by
      rw [hcomm, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h2 : J.implement f (e.choiceEquiv A c) =
        eqToHom (e.implObj_comm A c) ≫ I.implement f c ≫
          eqToHom ((congrArg (J.implObj B) (e.transport_comm f c)).symm.trans
            (e.implObj_comm B (I.transport f c))).symm := by
      rw [← Category.assoc, h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hsymm : c = (e.choiceEquiv A).symm (e.choiceEquiv A c) :=
      (_root_.Equiv.symm_apply_apply (e.choiceEquiv A) c).symm
    rw [h2, I.implement_congr f hsymm]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end PartialImplementation

end PartialImplementation

section Cofunctor

/-- Clarke's pointwise definition of a cofunctor `S ⇸ P` (Clarke 2021, Definition 2.4;
`main.tex`, Section 3, line 100).

A cofunctor `Φ : Cofunctor S P` has a backwards object map `Φ.obj : P → S` and lifts every
specification morphism `f : Φ.obj p ⟶ B` starting at `p : P` to a target object `Φ.cod p f : P`
over `B` together with a morphism `Φ.hom p f : p ⟶ Φ.cod p f`, preserving identities and
composition. -/
structure Cofunctor (S : Type u₁) [Category.{v₁} S] (P : Type u₂) [Category.{v₂} P] where
  /-- Backwards object assignment `Φ₀ : Ob(P) → Ob(S)`. -/
  obj : P → S
  /-- Target object of the lifted morphism for `f : obj p ⟶ B` starting at `p`. -/
  cod : ∀ (p : P) {B : S}, (obj p ⟶ B) → P
  /-- Lifted morphism `Φ₁(p, f) : p ⟶ cod p f`. -/
  hom : ∀ (p : P) {B : S} (f : obj p ⟶ B), p ⟶ cod p f
  /-- Target compatibility: the codomain of a lift of `f : obj p ⟶ B` lies over `B`. -/
  obj_cod : ∀ (p : P) {B : S} (f : obj p ⟶ B), obj (cod p f) = B
  /-- Identity axiom (object part): lifting `𝟙 (obj p)` lands at `p`. -/
  cod_id : ∀ (p : P), cod p (𝟙 (obj p)) = p
  /-- Identity axiom (morphism part): lifting `𝟙 (obj p)` produces `𝟙 p`. -/
  hom_id : ∀ (p : P), hom p (𝟙 (obj p)) = eqToHom (cod_id p).symm
  /-- Composition axiom (object part): lifting `f ≫ g` lands at the iterated lift codomain. -/
  cod_comp : ∀ (p : P) {B C : S} (f : obj p ⟶ B) (g : B ⟶ C),
    cod p (f ≫ g) = cod (cod p f) (eqToHom (obj_cod p f) ≫ g)
  /-- Composition axiom (morphism part): lifting `f ≫ g` equals composing the lifted morphisms. -/
  hom_comp : ∀ (p : P) {B C : S} (f : obj p ⟶ B) (g : B ⟶ C),
    hom p (f ≫ g) =
      hom p f ≫ hom (cod p f) (eqToHom (obj_cod p f) ≫ g) ≫ eqToHom (cod_comp p f g).symm

namespace Cofunctor

variable {S : Type u₁} [Category.{v₁} S] {P : Type u₂} [Category.{v₂} P]
variable {Q : Type u₃} [Category.{v₃} Q] {R : Type u₄} [Category.{v₄} R]

attribute [simp] obj_cod cod_id

/-- The paired morphism lift `Φ₁(p, f) = (cod p f, hom p f)` in `(q : P) × (p ⟶ q)`. -/
@[expose]
def lift (Φ : Cofunctor S P) (p : P) {B : S} (f : Φ.obj p ⟶ B) : (q : P) × (p ⟶ q) :=
  ⟨Φ.cod p f, Φ.hom p f⟩

@[simp]
lemma lift_fst (Φ : Cofunctor S P) (p : P) {B : S} (f : Φ.obj p ⟶ B) :
    (Φ.lift p f).1 = Φ.cod p f :=
  rfl

@[simp]
lemma lift_snd (Φ : Cofunctor S P) (p : P) {B : S} (f : Φ.obj p ⟶ B) :
    (Φ.lift p f).2 = Φ.hom p f :=
  rfl

private lemma sigma_mk_eqToHom_symm {C : Type u₁} [Category.{v₁} C]
    {a b c : C} (h : b = c) (u : a ⟶ c) :
    (⟨b, u ≫ eqToHom h.symm⟩ : (q : C) × (a ⟶ q)) = ⟨c, u⟩ := by
  cases h
  simp only [eqToHom_refl, Category.comp_id]

/-- Congruence of `cod` along equal base morphisms. -/
theorem cod_congr (Φ : Cofunctor S P) (p : P) {B : S} {f₁ f₂ : Φ.obj p ⟶ B} (hf : f₁ = f₂) :
    Φ.cod p f₁ = Φ.cod p f₂ := by
  cases hf
  rfl

/-- Congruence of `hom` along equal base morphisms. -/
theorem hom_congr (Φ : Cofunctor S P) (p : P) {B : S} {f₁ f₂ : Φ.obj p ⟶ B} (hf : f₁ = f₂) :
    Φ.hom p f₁ = Φ.hom p f₂ ≫ eqToHom (Φ.cod_congr p hf).symm := by
  cases hf
  simp only [eqToHom_refl, Category.comp_id]

/-- Lifting `eqToHom` keeps the object fixed. -/
@[simp]
theorem cod_eqToHom (Φ : Cofunctor S P) (p : P) {B : S} (h : Φ.obj p = B) :
    Φ.cod p (eqToHom h) = p := by
  cases h
  simp only [eqToHom_refl, Φ.cod_id]

/-- Lifting `eqToHom` yields `eqToHom` on the lifted morphism. -/
theorem hom_eqToHom (Φ : Cofunctor S P) (p : P) {B : S} (h : Φ.obj p = B) :
    Φ.hom p (eqToHom h) = eqToHom (Φ.cod_eqToHom p h).symm := by
  cases h
  simp only [eqToHom_refl, Φ.hom_id]

/-- Postcomposing a base morphism with `eqToHom` does not change the lifted codomain. -/
@[simp]
theorem cod_comp_eqToHom (Φ : Cofunctor S P) (p : P) {B B' : S}
    (f : Φ.obj p ⟶ B) (h : B = B') :
    Φ.cod p (f ≫ eqToHom h) = Φ.cod p f := by
  cases h
  simp only [eqToHom_refl, Category.comp_id]

/-- Postcomposing a base morphism with `eqToHom` composes the lifted morphism with `eqToHom`. -/
theorem hom_comp_eqToHom (Φ : Cofunctor S P) (p : P) {B B' : S}
    (f : Φ.obj p ⟶ B) (h : B = B') :
    Φ.hom p (f ≫ eqToHom h) = Φ.hom p f ≫ eqToHom (Φ.cod_comp_eqToHom p f h).symm := by
  cases h
  exact Φ.hom_congr p (Category.comp_id f)

private lemma comp_cod_shift (Φ : Cofunctor S P) (Ψ : Cofunctor P Q)
    (q' : Q) {p' : P} (hq : Ψ.obj q' = p') {B C : S} (hB : Φ.obj p' = B) (g : B ⟶ C) :
    Ψ.cod q' (eqToHom hq ≫ Φ.hom p' (eqToHom hB ≫ g)) =
      Ψ.cod q' (Φ.hom (Ψ.obj q') (eqToHom (congrArg Φ.obj hq |>.trans hB) ≫ g)) := by
  cases hq
  simp only [eqToHom_refl, Category.id_comp]

private lemma comp_hom_shift (Φ : Cofunctor S P) (Ψ : Cofunctor P Q)
    (q' : Q) {p' : P} (hq : Ψ.obj q' = p') {B C : S} (hB : Φ.obj p' = B) (g : B ⟶ C) :
    Ψ.hom q' (eqToHom hq ≫ Φ.hom p' (eqToHom hB ≫ g)) =
      Ψ.hom q' (Φ.hom (Ψ.obj q') (eqToHom (congrArg Φ.obj hq |>.trans hB) ≫ g)) ≫
        eqToHom (comp_cod_shift Φ Ψ q' hq hB g).symm := by
  cases hq
  exact Ψ.hom_congr q' (Category.id_comp _)

/-- Clarke's packed identity axiom: `Φ₁(p, 𝟙 (Φ₀ p)) = ⟨p, 𝟙 p⟩` (`main.tex`, line 100). -/
theorem lift_id (Φ : Cofunctor S P) (p : P) :
    Φ.lift p (𝟙 (Φ.obj p)) = ⟨p, 𝟙 p⟩ := by
  change (⟨Φ.cod p (𝟙 (Φ.obj p)), Φ.hom p (𝟙 (Φ.obj p))⟩ : (q : P) × (p ⟶ q)) = ⟨p, 𝟙 p⟩
  rw [Φ.hom_id p, ← Category.id_comp (eqToHom (Φ.cod_id p).symm)]
  exact sigma_mk_eqToHom_symm (Φ.cod_id p) (𝟙 p)

/-- Clarke's packed composition axiom (`main.tex`, line 100). -/
theorem lift_comp (Φ : Cofunctor S P) (p : P) {B C : S} (f : Φ.obj p ⟶ B) (g : B ⟶ C) :
    Φ.lift p (f ≫ g) =
      ⟨Φ.cod (Φ.cod p f) (eqToHom (Φ.obj_cod p f) ≫ g),
        Φ.hom p f ≫ Φ.hom (Φ.cod p f) (eqToHom (Φ.obj_cod p f) ≫ g)⟩ := by
  change (⟨Φ.cod p (f ≫ g), Φ.hom p (f ≫ g)⟩ : (q : P) × (p ⟶ q)) = _
  rw [Φ.hom_comp p f g, ← Category.assoc]
  exact sigma_mk_eqToHom_symm (Φ.cod_comp p f g)
    (Φ.hom p f ≫ Φ.hom (Φ.cod p f) (eqToHom (Φ.obj_cod p f) ≫ g))

/-- Extensionality for cofunctors: two cofunctors with equal object maps and equal lifts
coincide. -/
theorem ext {Φ Ψ : Cofunctor S P} (hobj : Φ.obj = Ψ.obj)
    (hlift : ∀ (p : P) {B : S} (f : Φ.obj p ⟶ B),
      Φ.lift p f = Ψ.lift p (eqToHom (congrFun hobj p).symm ≫ f)) :
    Φ = Ψ := by
  cases Φ with
  | mk obj₁ cod₁ hom₁ obj_cod₁ cod_id₁ hom_id₁ cod_comp₁ hom_comp₁ =>
    cases Ψ with
    | mk obj₂ cod₂ hom₂ obj_cod₂ cod_id₂ hom_id₂ cod_comp₂ hom_comp₂ =>
      dsimp only at hobj
      subst hobj
      have hcod : cod₁ = cod₂ := by
        funext p B f
        have h := congrArg Sigma.fst (hlift p f)
        simpa only [lift, eqToHom_refl, Category.id_comp] using h
      subst hcod
      have hhom : hom₁ = hom₂ := by
        funext p B f
        have h := hlift p f
        rw [eqToHom_refl, Category.id_comp] at h
        simp only [lift, Sigma.mk.injEq, true_and] at h
        exact eq_of_heq h
      subst hhom
      rfl

/-- The identity cofunctor on a category `S`. -/
@[expose, simps]
def id (T : Type u₁) [Category.{v₁} T] : Cofunctor T T where
  obj A := A
  cod _ {B} _ := B
  hom _ _ f := f
  obj_cod _ {_} _ := rfl
  cod_id _ := rfl
  hom_id _ := by simp only [eqToHom_refl]
  cod_comp _ {_ _} _ _ := rfl
  hom_comp _ {_ _} _ _ := by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Composition of cofunctors `Φ : Cofunctor S P` and `Ψ : Cofunctor P Q`. -/
@[expose]
def comp (Φ : Cofunctor S P) (Ψ : Cofunctor P Q) : Cofunctor S Q where
  obj q := Φ.obj (Ψ.obj q)
  cod q {_} f := Ψ.cod q (Φ.hom (Ψ.obj q) f)
  hom q {_} f := Ψ.hom q (Φ.hom (Ψ.obj q) f)
  obj_cod q {_} f := by
    rw [Ψ.obj_cod, Φ.obj_cod]
  cod_id q := by
    rw [Ψ.cod_congr q (Φ.hom_id (Ψ.obj q)), Ψ.cod_eqToHom]
  hom_id q := by
    rw [Ψ.hom_congr q (Φ.hom_id (Ψ.obj q)), Ψ.hom_eqToHom, eqToHom_trans]
  cod_comp q {B C} f g := by
    rw [Ψ.cod_congr q (Φ.hom_comp (Ψ.obj q) f g), Ψ.cod_congr q (Category.assoc _ _ _).symm,
      Ψ.cod_comp_eqToHom, Ψ.cod_comp,
      comp_cod_shift Φ Ψ _ (Ψ.obj_cod q (Φ.hom (Ψ.obj q) f)) (Φ.obj_cod (Ψ.obj q) f) g]
  hom_comp q {B C} f g := by
    rw [Ψ.hom_congr q (Φ.hom_comp (Ψ.obj q) f g), Ψ.hom_congr q (Category.assoc _ _ _).symm,
      Ψ.hom_comp_eqToHom, Ψ.hom_comp,
      comp_hom_shift Φ Ψ _ (Ψ.obj_cod q (Φ.hom (Ψ.obj q) f)) (Φ.obj_cod (Ψ.obj q) f) g]
    simp only [Category.assoc, eqToHom_trans]

@[simp]
lemma comp_obj (Φ : Cofunctor S P) (Ψ : Cofunctor P Q) (q : Q) :
    (Φ.comp Ψ).obj q = Φ.obj (Ψ.obj q) :=
  rfl

@[simp]
lemma comp_cod (Φ : Cofunctor S P) (Ψ : Cofunctor P Q) (q : Q) {B : S} (f : Φ.obj (Ψ.obj q) ⟶ B) :
    (Φ.comp Ψ).cod q f = Ψ.cod q (Φ.hom (Ψ.obj q) f) :=
  rfl

@[simp]
lemma comp_hom (Φ : Cofunctor S P) (Ψ : Cofunctor P Q) (q : Q) {B : S} (f : Φ.obj (Ψ.obj q) ⟶ B) :
    (Φ.comp Ψ).hom q f = Ψ.hom q (Φ.hom (Ψ.obj q) f) :=
  rfl

@[simp]
theorem id_comp (Φ : Cofunctor S P) : (Cofunctor.id S).comp Φ = Φ := by
  refine Cofunctor.ext rfl (fun p {B} f ↦ ?_)
  change Φ.obj p ⟶ B at f
  change (⟨Φ.cod p f, Φ.hom p f⟩ : (q : P) × (p ⟶ q)) =
    ⟨Φ.cod p (eqToHom rfl ≫ f), Φ.hom p (eqToHom rfl ≫ f)⟩
  rw [eqToHom_refl, Category.id_comp]

@[simp]
theorem comp_id (Φ : Cofunctor S P) : Φ.comp (Cofunctor.id P) = Φ := by
  refine Cofunctor.ext rfl (fun p {B} f ↦ ?_)
  change Φ.obj p ⟶ B at f
  change (⟨Φ.cod p f, Φ.hom p f⟩ : (q : P) × (p ⟶ q)) =
    ⟨Φ.cod p (eqToHom rfl ≫ f), Φ.hom p (eqToHom rfl ≫ f)⟩
  rw [eqToHom_refl, Category.id_comp]

theorem comp_assoc (Φ : Cofunctor S P) (Ψ : Cofunctor P Q) (Θ : Cofunctor Q R) :
    (Φ.comp Ψ).comp Θ = Φ.comp (Ψ.comp Θ) := by
  refine Cofunctor.ext rfl (fun r {B} f ↦ ?_)
  change Φ.obj (Ψ.obj (Θ.obj r)) ⟶ B at f
  change (⟨Θ.cod r (Ψ.hom (Θ.obj r) (Φ.hom (Ψ.obj (Θ.obj r)) f)),
      Θ.hom r (Ψ.hom (Θ.obj r) (Φ.hom (Ψ.obj (Θ.obj r)) f))⟩ : (q : R) × (r ⟶ q)) =
    ⟨Θ.cod r (Ψ.hom (Θ.obj r) (Φ.hom (Ψ.obj (Θ.obj r)) (eqToHom rfl ≫ f))),
      Θ.hom r (Ψ.hom (Θ.obj r) (Φ.hom (Ψ.obj (Θ.obj r)) (eqToHom rfl ≫ f)))⟩
  rw [eqToHom_refl, Category.id_comp]

end Cofunctor

end Cofunctor

section DiscreteOpfibration

/-- A functor `p : Λ ⥤ S` is a *discrete opfibration* if every morphism `f : p.obj a ⟶ B` in `S`
admits a unique lift `(b, u)` starting at `a : Λ` (`main.tex`, Section 3, lines 102–110). -/
def IsDiscreteOpfibration {Λ : Type u₃} [Category.{v₃} Λ]
    {S : Type u₁} [Category.{v₁} S] (p : Λ ⥤ S) : Prop :=
  ∀ (a : Λ) {B : S} (f : p.obj a ⟶ B),
    ∃! l : (b : Λ) × (a ⟶ b), p.IsHomLift f l.2

/-- Characterization lemma unpacking `IsDiscreteOpfibration` without exposing its definition. -/
theorem isDiscreteOpfibration_iff {Λ : Type u₃} [Category.{v₃} Λ]
    {S : Type u₁} [Category.{v₁} S] (p : Λ ⥤ S) :
    IsDiscreteOpfibration p ↔
      ∀ (a : Λ) {B : S} (f : p.obj a ⟶ B),
        ∃! l : (b : Λ) × (a ⟶ b), p.IsHomLift f l.2 :=
  Iff.rfl

namespace IsDiscreteOpfibration

variable {Λ : Type u₃} [Category.{v₃} Λ] {S : Type u₁} [Category.{v₁} S]

/-- Chosen unique lift pair `(b, u)` of `f : p.obj a ⟶ B` starting at `a : Λ`. -/
noncomputable def liftPair {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B : S} (f : p.obj a ⟶ B) : (b : Λ) × (a ⟶ b) :=
  (hp a f).choose

/-- Codomain object of the unique lift of `f : p.obj a ⟶ B` starting at `a : Λ`. -/
noncomputable def liftObj {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B : S} (f : p.obj a ⟶ B) : Λ :=
  (hp.liftPair a f).1

/-- Unique lifted morphism `a ⟶ liftObj hp a f` lying over `f`. -/
noncomputable def liftHom {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B : S} (f : p.obj a ⟶ B) : a ⟶ hp.liftObj a f :=
  (hp.liftPair a f).2

/-- The chosen lift `liftHom hp a f` lifts `f` through `p`. -/
theorem liftHom_isHomLift {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B : S} (f : p.obj a ⟶ B) :
    p.IsHomLift f (hp.liftHom a f) :=
  (hp a f).choose_spec.1

/-- The codomain `liftObj hp a f` lies strictly over `B`. -/
@[simp]
theorem obj_liftObj {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B : S} (f : p.obj a ⟶ B) :
    p.obj (hp.liftObj a f) = B := by
  have := hp.liftHom_isHomLift a f
  exact IsHomLift.codomain_eq p f (hp.liftHom a f)

/-- Uniqueness of lifts in a discrete opfibration. -/
theorem liftPair_unique {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    {a b : Λ} {B : S} (f : p.obj a ⟶ B) (u : a ⟶ b) [p.IsHomLift f u] :
    (⟨b, u⟩ : (y : Λ) × (a ⟶ y)) = hp.liftPair a f :=
  (hp a f).choose_spec.2 ⟨b, u⟩ inferInstance

/-- Uniqueness of the lifted codomain object. -/
theorem liftObj_unique {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    {a b : Λ} {B : S} (f : p.obj a ⟶ B) (u : a ⟶ b) [p.IsHomLift f u] :
    b = hp.liftObj a f :=
  congrArg Sigma.fst (hp.liftPair_unique f u)

/-- Uniqueness of lifting `𝟙 (p.obj a)`. -/
@[simp]
theorem liftPair_id {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p) (a : Λ) :
    hp.liftPair a (𝟙 (p.obj a)) = ⟨a, 𝟙 a⟩ :=
  (hp.liftPair_unique (𝟙 (p.obj a)) (𝟙 a)).symm

/-- Lifting `𝟙 (p.obj a)` fixes the object `a`. -/
@[simp]
theorem liftObj_id {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p) (a : Λ) :
    hp.liftObj a (𝟙 (p.obj a)) = a :=
  congrArg Sigma.fst (hp.liftPair_id a)

private theorem sigma_snd_eq_of_eq {a : Λ} {x y : (z : Λ) × (a ⟶ z)} (heq : x = y) :
    x.2 = y.2 ≫ eqToHom (congrArg Sigma.fst heq).symm := by
  cases heq
  simp only [eqToHom_refl, Category.comp_id]

/-- Lifting `𝟙 (p.obj a)` produces `eqToHom` on the morphism. -/
theorem liftHom_id {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p) (a : Λ) :
    hp.liftHom a (𝟙 (p.obj a)) = eqToHom (hp.liftObj_id a).symm := by
  have h := sigma_snd_eq_of_eq (x := hp.liftPair a (𝟙 (p.obj a))) (y := ⟨a, 𝟙 a⟩)
    (hp.liftPair_id a)
  rw [Category.id_comp] at h
  exact h

/-- Uniqueness of lifting a composite morphism `f ≫ g`. -/
theorem liftPair_comp {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B C : S} (f : p.obj a ⟶ B) (g : B ⟶ C) :
    hp.liftPair a (f ≫ g) =
      ⟨hp.liftObj (hp.liftObj a f) (eqToHom (hp.obj_liftObj a f) ≫ g),
        hp.liftHom a f ≫ hp.liftHom (hp.liftObj a f) (eqToHom (hp.obj_liftObj a f) ≫ g)⟩ := by
  have : p.IsHomLift f (hp.liftHom a f) := hp.liftHom_isHomLift a f
  have : p.IsHomLift (eqToHom (hp.obj_liftObj a f) ≫ g)
      (hp.liftHom (hp.liftObj a f) (eqToHom (hp.obj_liftObj a f) ≫ g)) :=
    hp.liftHom_isHomLift _ _
  have : p.IsHomLift g (hp.liftHom (hp.liftObj a f) (eqToHom (hp.obj_liftObj a f) ≫ g)) :=
    IsHomLift.of_commsq p g _ (hp.obj_liftObj a f) (hp.obj_liftObj _ _) (by
      have hfac := IsHomLift.fac' p (eqToHom (hp.obj_liftObj a f) ≫ g)
        (hp.liftHom (hp.liftObj a f) (eqToHom (hp.obj_liftObj a f) ≫ g))
      simp only [eqToHom_refl, Category.id_comp, Category.assoc] at hfac
      rw [hfac, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  exact (hp.liftPair_unique (f ≫ g)
    (hp.liftHom a f ≫ hp.liftHom (hp.liftObj a f) (eqToHom (hp.obj_liftObj a f) ≫ g))).symm

/-- Object-level functoriality of `liftObj` under composition. -/
theorem liftObj_comp {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B C : S} (f : p.obj a ⟶ B) (g : B ⟶ C) :
    hp.liftObj a (f ≫ g) =
      hp.liftObj (hp.liftObj a f) (eqToHom (hp.obj_liftObj a f) ≫ g) :=
  congrArg Sigma.fst (hp.liftPair_comp a f g)

/-- Morphism-level functoriality of `liftHom` under composition. -/
theorem liftHom_comp {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B C : S} (f : p.obj a ⟶ B) (g : B ⟶ C) :
    hp.liftHom a (f ≫ g) =
      hp.liftHom a f ≫ hp.liftHom (hp.liftObj a f) (eqToHom (hp.obj_liftObj a f) ≫ g) ≫
        eqToHom (hp.liftObj_comp a f g).symm := by
  have h := sigma_snd_eq_of_eq (hp.liftPair_comp a f g)
  rw [Category.assoc] at h
  exact h

/-- Any morphism in the total category of a discrete opfibration equals the unique lift of its
base projection. -/
theorem eq_liftPair_of_map {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    {a b : Λ} (u : a ⟶ b) :
    (⟨b, u⟩ : (y : Λ) × (a ⟶ y)) = hp.liftPair a (p.map u) :=
  hp.liftPair_unique (p.map u) u

/-- Any morphism `u : a ⟶ b` equals `liftHom hp a (p.map u)` composed with `eqToHom`. -/
theorem liftHom_of_map {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    {a b : Λ} (u : a ⟶ b) :
    hp.liftHom a (p.map u) = u ≫ eqToHom (hp.liftObj_unique (p.map u) u) :=
  sigma_snd_eq_of_eq (x := hp.liftPair a (p.map u)) (y := ⟨b, u⟩) (hp.eq_liftPair_of_map u).symm

/-- Any lift `u : a ⟶ b` of `f : p.obj a ⟶ B` agrees with `liftHom hp a f` up to `eqToHom`. -/
theorem liftHom_unique {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    {a b : Λ} {B : S} (f : p.obj a ⟶ B) (u : a ⟶ b) [p.IsHomLift f u] :
    hp.liftHom a f = u ≫ eqToHom (hp.liftObj_unique f u) :=
  sigma_snd_eq_of_eq (x := hp.liftPair a f) (y := ⟨b, u⟩) (hp.liftPair_unique f u).symm

/-- Congruence of `liftObj` along equal base morphisms. -/
theorem liftObj_congr {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B : S} {f₁ f₂ : p.obj a ⟶ B} (hf : f₁ = f₂) :
    hp.liftObj a f₁ = hp.liftObj a f₂ := by
  cases hf
  rfl

/-- Congruence of `liftHom` along equal base morphisms. -/
theorem liftHom_congr {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (a : Λ) {B : S} {f₁ f₂ : p.obj a ⟶ B} (hf : f₁ = f₂) :
    hp.liftHom a f₁ = hp.liftHom a f₂ ≫ eqToHom (hp.liftObj_congr a hf).symm := by
  cases hf
  simp only [eqToHom_refl, Category.comp_id]

/-- Transport of `liftObj` along an equality of starting objects in `Λ`. -/
theorem liftObj_eq_of_eq {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    {a a' : Λ} (ha : a' = a) {B : S} (f : p.obj a ⟶ B) :
    hp.liftObj a' (eqToHom (congrArg p.obj ha) ≫ f) = hp.liftObj a f := by
  cases ha
  exact hp.liftObj_congr a (by rw [eqToHom_refl, Category.id_comp])

/-- Transport of `liftHom` along an equality of starting objects in `Λ`. -/
theorem liftHom_eq_of_eq {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    {a a' : Λ} (ha : a' = a) {B : S} (f : p.obj a ⟶ B) :
    hp.liftHom a' (eqToHom (congrArg p.obj ha) ≫ f) =
      eqToHom ha ≫ hp.liftHom a f ≫ eqToHom (hp.liftObj_eq_of_eq ha f).symm := by
  cases ha
  refine (hp.liftHom_congr a (by rw [eqToHom_refl, Category.id_comp])).trans ?_
  rw [eqToHom_refl (X := a)]
  exact (Category.id_comp _).symm

end IsDiscreteOpfibration

end DiscreteOpfibration

section CofunctorSpan

/-- Clarke's span presentation of a cofunctor `S ⇸ P` (Clarke 2021, Lemma 2.6;
`main.tex`, Section 3, lines 102–111): a span `S ⟵[p] Λ ⟶[q] P` where `p` is a discrete
opfibration and `q` is bijective on objects. -/
structure CofunctorSpan (S : Type u₁) [Category.{v₁} S]
    (P : Type u₂) [Category.{v₂} P] where
  /-- Apex category `Λ`. -/
  Apex : Type u₃
  /-- Category structure on the apex `Λ`. -/
  [apexCategory : Category.{v₃} Apex]
  /-- Left leg `p : Λ ⥤ S`. -/
  proj : Apex ⥤ S
  /-- Right leg `q : Λ ⥤ P`. -/
  interp : Apex ⥤ P
  /-- The left leg `p` is a discrete opfibration. -/
  isDiscreteOpfibration_proj : IsDiscreteOpfibration proj
  /-- The right leg `q` is bijective on objects. -/
  bijective_interp_obj : Function.Bijective interp.obj

/-- Canonical category instance on the apex of a `CofunctorSpan`. -/
instance CofunctorSpan.instCategoryApex {S : Type u₁} [Category.{v₁} S]
    {P : Type u₂} [Category.{v₂} P] (sp : CofunctorSpan.{v₁, v₂, v₃, u₁, u₂, u₃} S P) :
    Category.{v₃} sp.Apex :=
  sp.apexCategory

/-- An isomorphism between two cofunctor spans `S ⟵ Λ₁ ⟶ P` and `S ⟵ Λ₂ ⟶ P` is a strict
isomorphism of apex categories commuting strictly with both span legs. -/
structure CofunctorSpan.Iso {S : Type u₁} [Category.{v₁} S] {P : Type u₂} [Category.{v₂} P]
    (sp₁ : CofunctorSpan.{v₁, v₂, v₃, u₁, u₂, u₃} S P)
    (sp₂ : CofunctorSpan.{v₁, v₂, v₄, u₁, u₂, u₄} S P) where
  /-- Forward apex functor `Λ₁ ⥤ Λ₂`. -/
  hom : sp₁.Apex ⥤ sp₂.Apex
  /-- Inverse apex functor `Λ₂ ⥤ Λ₁`. -/
  inv : sp₂.Apex ⥤ sp₁.Apex
  /-- Left inverse law `hom ⋙ inv = 𝟭 Λ₁`. -/
  hom_inv_id : hom ⋙ inv = 𝟭 sp₁.Apex
  /-- Right inverse law `inv ⋙ hom = 𝟭 Λ₂`. -/
  inv_hom_id : inv ⋙ hom = 𝟭 sp₂.Apex
  /-- Strict commutation with the left (discrete opfibration) legs. -/
  hom_comp_proj : hom ⋙ sp₂.proj = sp₁.proj
  /-- Strict commutation with the right (bijective-on-objects) legs. -/
  hom_comp_interp : hom ⋙ sp₂.interp = sp₁.interp

/-- An identity-on-objects cofunctor span `S ⟵[p] Λ ⟶[q] P`, where `Ob(Λ) = Ob(P)` and
`q.obj = id` (`main.tex`, Section 3, line 109). -/
structure IdentityOnObjectsSpan (S : Type u₁) [instS : Category.{v₁} S]
    (P : Type u₂) [instP : Category.{v₂} P] where
  /-- Category structure on the apex with object type `P`. -/
  apexCat : Category.{v₃} P
  /-- Left leg `p : Λ ⥤ S` (using `apexCat` on the domain). -/
  proj : @Functor P apexCat S instS
  /-- Right leg `q : Λ ⥤ P` (using `apexCat` on the domain). -/
  interp : @Functor P apexCat P instP
  /-- The left leg is a discrete opfibration. -/
  isDiscreteOpfibration_proj : @IsDiscreteOpfibration P apexCat S instS proj
  /-- The right leg is literally the identity on objects. -/
  interp_obj_eq_id : interp.obj = _root_.id

end CofunctorSpan

end Papers.arxiv_2608_27180
