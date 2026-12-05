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

public import Papers.arxiv_2607_25460.PointedEndofunctor
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Constructive Initial Algebras for Special Endofunctors

This module formalizes Section 5 (excluding Corollary 5.9, ,
which appears in `PointedSpecialMonadicity.lean`) of Benno van den Berg, *Initial algebras from
constructive ordinals* (`arXiv:2607.25460`, `ordinals.tex`), proving
the existence of initial special algebras via special algebraic chains, the index category `S(β)`,
and special progressive iterations over constructive ordinals.

## Main declarations and source correspondence

-  (Definition 5.1): `SpecialEndofunctor`, `SpecialAlgebra`,
  `SpecialAlgebra.Hom`, `SpecialAlgebra.instCategory`, `SpecialAlgebra.forget`,
  `SpecialAlgebra.toPointedAlgebraFunctor`, `SpecialAlgebra.toAlgebraFunctor` (special
  endofunctors `(F, G, η, σ, τ)` and special algebras `(A, a)` with `σ_A ≫ F(a) ≫ a = τ_A ≫ a`).
-  (Definition 5.2): `SpecialAlgebraicChain`,
  `SpecialAlgebraicChain.diagStep`, `SpecialAlgebraicChain.diagStep_eq_sigma`,
  `SpecialAlgebraicChain.Hom`, `SpecialAlgebraicChain.instCategory`,
  `SpecialAlgebraicChain.Hom.diagStep_comm`, `SpecialAlgebraicChain.constChain`.
-  (Definition 5.3): `ShapeS`, `ShapeS.instCategory`, `SmallShapeS`
  (index category `S(β)` on `(⇓ β) ⊕ { p : (⇓ β) × (⇓ β) // p.1.1 < p.2.1 }` with parallel arrows
  `0, 1` into singletons and composition by `min`).
-  (Lemma 5.4): `SpecialAlgebraicChain.stepDiagram`,
  `SpecialAlgebraicChain.stepCocone`.
-  (Definition 5.5):
  `SpecialAlgebraicChain.IsSpecialProgressiveIteration`, `SpecialAlgebraicChain.restrict`,
  `SpecialAlgebraicChain.IsSpecialProgressiveIteration.restrict`.
-  (Proposition 5.6):
  `SpecialAlgebraicChain.isInitial_of_isSpecialProgressiveIteration`.
-  (Proposition 5.7): `globalSpecialProgressiveChain`,
  `isSpecialProgressiveIteration_globalSpecialProgressiveChain`,
  `existsUnique_specialProgressiveIteration`.
-  (Theorem 5.8): `exists_isInitial_specialAlgebra`,
  `exists_isInitial_specialAlgebra_omega_type`.

## Formalization notes

None in this module (Theorem 5.8 holds unconditionally at `λ = Ord.zero`; see
`PointedSpecialMonadicity.lean` and `ZeroLimitCounterexamples.lean` for Corollary 5.9).
-/

public section

universe w v u

namespace Papers.arxiv_2607_25460

open CategoryTheory Limits
private lemma eta_nat {C : Type u} [Category.{v} C] {F : C ⥤ C} (η : 𝟭 C ⟶ F) {X Y : C}
    (f : X ⟶ Y) : f ≫ η.app Y = η.app X ≫ F.map f := η.naturality f
private lemma sigma_nat {C : Type u} [Category.{v} C] {F G : C ⥤ C} (σ : G ⟶ F ⋙ F)
    {X Y : C} (f : X ⟶ Y) : G.map f ≫ σ.app Y = σ.app X ≫ F.map (F.map f) := σ.naturality f
private lemma tau_nat {C : Type u} [Category.{v} C] {F G : C ⥤ C} (τ : G ⟶ F) {X Y : C}
    (f : X ⟶ Y) : G.map f ≫ τ.app Y = τ.app X ≫ F.map f := τ.naturality f

/-! ### Special endofunctors and their algebras -/
section SpecialAlgebras
variable {C : Type u} [Category.{v} C]

/-- A special endofunctor tuple `(F, G, η, σ, τ)` on a category `C` (Section 5). -/
structure SpecialEndofunctor (C : Type u) [Category.{v} C] where
  /-- Underlying endofunctor `F : C ⥤ C`. -/ F : C ⥤ C
  /-- Auxiliary endofunctor `G : C ⥤ C`. -/ G : C ⥤ C
  /-- Pointing natural transformation `η : 𝟭 C ⟶ F`. -/ η : 𝟭 C ⟶ F
  /-- Double-step natural transformation `σ : G ⟶ F ⋙ F`. -/ σ : G ⟶ F ⋙ F
  /-- Single-step natural transformation `τ : G ⟶ F`. -/ τ : G ⟶ F

/-- Definition : a *special algebra* `(A, a)` for `(F, G, η, σ, τ)`
is a pointed `(F, η)`-algebra satisfying `σ_A ≫ F(a) ≫ a = τ_A ≫ a`. -/
structure SpecialAlgebra (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F)
    extends PointedAlgebra F η where
  /-- Special algebra compatibility `σ_a ≫ F(str) ≫ str = τ_a ≫ str`. -/
  special : σ.app a ≫ F.map str ≫ str = τ.app a ≫ str

namespace SpecialAlgebra
attribute [reassoc (attr := simp)] special

/-- A morphism of special `(F, G, η, σ, τ)`-algebras is a morphism of underlying `F`-algebras. -/
@[ext] structure Hom {F G : C ⥤ C} {η : 𝟭 C ⟶ F} {σ : G ⟶ F ⋙ F} {τ : G ⟶ F}
    (A₀ A₁ : SpecialAlgebra F G η σ τ) where
  /-- Underlying morphism between carriers. -/ f : A₀.a ⟶ A₁.a
  /-- Algebra homomorphism compatibility `F(f) ≫ A₁.str = A₀.str ≫ f`. -/
  h : F.map f ≫ A₁.str = A₀.str ≫ f := by cat_disch

attribute [reassoc (attr := simp)] Hom.h

/-- Category structure on special `(F, G, η, σ, τ)`-algebras. -/
instance instCategory (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) :
    Category (SpecialAlgebra F G η σ τ) where
  Hom := Hom; id _ := { f := 𝟙 _ }; comp f g := { f := f.f ≫ g.f }

section
variable {F G : C ⥤ C} {η : 𝟭 C ⟶ F} {σ : G ⟶ F ⋙ F} {τ : G ⟶ F}
@[ext] lemma ext {A B : SpecialAlgebra F G η σ τ} {f g : A ⟶ B} (w : f.f = g.f) : f = g := Hom.ext w
@[simp] lemma id_f (A : SpecialAlgebra F G η σ τ) : (𝟙 A : A ⟶ A).f = 𝟙 A.a := rfl
@[simp] lemma comp_f {A₀ A₁ A₂ : SpecialAlgebra F G η σ τ} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) :
    (f ≫ g).f = f.f ≫ g.f := rfl
end

/-- Forgetful functor from special algebras to `C`. -/
@[expose, simps] def forget (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) :
    SpecialAlgebra F G η σ τ ⥤ C where obj A := A.a; map f := f.f

/-- Full subcategory inclusion from special algebras into pointed `(F, η)`-algebras. -/
@[expose, simps] def toPointedAlgebraFunctor (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F)
    (τ : G ⟶ F) : SpecialAlgebra F G η σ τ ⥤ PointedAlgebra F η where
  obj A := A.toPointedAlgebra; map f := { f := f.f, h := f.h }

/-- Full subcategory inclusion from special algebras into `F`-algebras. -/
@[expose, simps] def toAlgebraFunctor (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) :
    SpecialAlgebra F G η σ τ ⥤ Endofunctor.Algebra F where
  obj A := A.toAlgebra; map f := { f := f.f, h := f.h }
end SpecialAlgebra
end SpecialAlgebras

/-! ### Index category `S(β)` -/

/-- Definition : objects of the index category `S(β)`, consisting of
singletons `inl γ` (`γ < β`) and strict pairs `inr ⟨(δ, δ'), hδδ'⟩` (`δ < δ' < β`). -/
@[ext]
structure ShapeS (β : Ord.{w}) : Type (w + 1) where
  /-- Underlying element of `(⇓ β) ⊕ { p : (⇓ β) × (⇓ β) // p.1.1 < p.2.1 }`. -/
  toSum : Sum (Ord.Downset β) { p : Ord.Downset β × Ord.Downset β // p.1.1 < p.2.1 }

namespace ShapeS

/-- Singleton object `γ < β` in `S(β)`. -/
abbrev mkSingle {β : Ord.{w}} (γ : Ord.{w}) (hγ : γ < β) : ShapeS β := ⟨Sum.inl ⟨γ, hγ⟩⟩
/-- Pair object `(δ, δ')` with `δ < δ' < β` in `S(β)`. -/
abbrev mkPair {β : Ord.{w}} (δ δ' : Ord.{w}) (hδδ' : δ < δ') (hδ'β : δ' < β) : ShapeS β :=
  ⟨Sum.inr ⟨(⟨δ, Ord.lt_trans hδδ' hδ'β⟩, ⟨δ', hδ'β⟩), hδδ'⟩⟩

/-- Non-identity arrow condition in `S(β)`: either `(i)` `x = inl δ`, `y = inl γ` with `δ < γ`,
or `(ii)` `x = inr ⟨(δ, δ'), _⟩`, `y = inl γ` with `δ' ≤ γ`. -/
@[expose] def IsNonId {β : Ord.{w}} (x y : ShapeS β) : Prop :=
  match x.toSum, y.toSum with
  | Sum.inl δ, Sum.inl γ => δ.1 < γ.1
  | Sum.inr p, Sum.inl γ => p.1.2.1 ≤ γ.1
  | _, Sum.inr _ => False

lemma not_isNonId_self {β : Ord.{w}} (x : ShapeS β) : ¬ IsNonId x x := by
  rcases x with ⟨γ | p⟩; exacts [Ord.lt_irrefl γ.1, id]
lemma isNonId_trans {β : Ord.{w}} {x y z : ShapeS β}
    (hxy : IsNonId x y) (hyz : IsNonId y z) : IsNonId x z := by
  rcases x with ⟨δ | p⟩ <;> rcases y with ⟨γ | q⟩ <;> rcases z with ⟨ε | r⟩
  all_goals first | exact Ord.lt_trans hxy hyz | exact le_of_lt (Ord.lt_of_le_of_lt hxy hyz) |
    exact False.elim hxy | exact False.elim hyz

/-- Morphisms in `S(β)` (Definition ): identity on every object, and
two parallel arrows `0` (`false`) and `1` (`true`) for `δ < γ` or `(δ, δ')` with `δ' ≤ γ`. -/
structure Hom {β : Ord.{w}} (x y : ShapeS β) : Type w where
  /-- Label `0` (`false`) or `1` (`true`), lifted to `Type w`. -/ tag : ULift.{w} Bool
  /-- Either a non-identity arrow into a singleton `inl γ`, or `x = y` with `tag = 1`. -/
  cond : IsNonId x y ∨ (x = y ∧ tag.down = true)

theorem comp_cond {β : Ord.{w}} {x y z : ShapeS β} (f : Hom x y) (g : Hom y z) :
    IsNonId x z ∨ (x = z ∧ (f.tag.down && g.tag.down) = true) := by
  rcases f.cond with hxy | ⟨rfl, hf⟩
  · rcases g.cond with hyz | ⟨rfl, _⟩; exacts [Or.inl (isNonId_trans hxy hyz), Or.inl hxy]
  · rcases g.cond with hyz | ⟨rfl, hg⟩; exacts [Or.inl hyz, Or.inr ⟨rfl, by simp [hf, hg]⟩]

/-- Category structure on `S(β)` with composition computed by `min` (`&&`)
(Definition ). -/
instance instCategory (β : Ord.{w}) : Category.{w} (ShapeS β) where
  Hom := Hom; id _ := ⟨⟨true⟩, Or.inr ⟨rfl, rfl⟩⟩
  comp f g := ⟨⟨f.tag.down && g.tag.down⟩, comp_cond f g⟩
  id_comp f := by rcases f with ⟨⟨_ | _⟩, _⟩ <;> rfl
  comp_id f := by rcases f with ⟨⟨_ | _⟩, _⟩ <;> rfl
  assoc f g h := by
    rcases f with ⟨⟨_ | _⟩, _⟩ <;> rcases g with ⟨⟨_ | _⟩, _⟩ <;> rcases h with ⟨⟨_ | _⟩, _⟩ <;> rfl

@[ext] lemma hom_ext {β : Ord.{w}} {x y : ShapeS β} {f g : x ⟶ y} (h : f.tag.down = g.tag.down) :
    f = g := by rcases f with ⟨⟨tf⟩, _⟩; rcases g with ⟨⟨tg⟩, _⟩; cases h; rfl
theorem eq_of_not_isNonId {β : Ord.{w}} {x y : ShapeS β} (f : x ⟶ y) (h : ¬ IsNonId x y) :
    x = y := by rcases f.cond with hni | ⟨heq, _⟩; exacts [False.elim (h hni), heq]
theorem hom_self_eq_id {β : Ord.{w}} {x : ShapeS β} (f : x ⟶ x) : f = 𝟙 x := by
  ext; rcases f.cond with hni | ⟨_, hf⟩; exacts [False.elim (not_isNonId_self x hni), hf]

/-- Morphism `0 : inl δ ⟶ inl γ` in `S(β)` for `δ < γ < β`. -/
@[expose] def singleHomZero {β : Ord.{w}} {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    mkSingle δ (Ord.lt_trans hδγ hγβ) ⟶ mkSingle γ hγβ := ⟨⟨false⟩, Or.inl hδγ⟩
/-- Morphism `1 : inl δ ⟶ inl γ` in `S(β)` for `δ < γ < β`. -/
@[expose] def singleHomOne {β : Ord.{w}} {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    mkSingle δ (Ord.lt_trans hδγ hγβ) ⟶ mkSingle γ hγβ := ⟨⟨true⟩, Or.inl hδγ⟩
/-- Morphism `0 : inr (δ, δ') ⟶ inl γ` in `S(β)` for `δ < δ' ≤ γ < β`. -/
@[expose] def pairHomZero {β : Ord.{w}} {δ δ' γ : Ord.{w}} (hδδ' : δ < δ') (hδ'γ : δ' ≤ γ)
    (hγβ : γ < β) : mkPair δ δ' hδδ' (Ord.lt_of_le_of_lt hδ'γ hγβ) ⟶ mkSingle γ hγβ :=
  ⟨⟨false⟩, Or.inl hδ'γ⟩
/-- Morphism `1 : inr (δ, δ') ⟶ inl γ` in `S(β)` for `δ < δ' ≤ γ < β`. -/
@[expose] def pairHomOne {β : Ord.{w}} {δ δ' γ : Ord.{w}} (hδδ' : δ < δ') (hδ'γ : δ' ≤ γ)
    (hγβ : γ < β) : mkPair δ δ' hδδ' (Ord.lt_of_le_of_lt hδ'γ hγβ) ⟶ mkSingle γ hγβ :=
  ⟨⟨true⟩, Or.inl hδ'γ⟩

@[simp] lemma id_tag {β : Ord.{w}} (x : ShapeS β) : (𝟙 x : x ⟶ x).tag = ⟨true⟩ := rfl
@[simp] lemma comp_tag {β : Ord.{w}} {x y z : ShapeS β} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).tag = ⟨f.tag.down && g.tag.down⟩ := rfl
@[simp] lemma singleHomZero_tag {β : Ord.{w}} {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (singleHomZero hδγ hγβ).tag = ⟨false⟩ := rfl
@[simp] lemma singleHomOne_tag {β : Ord.{w}} {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (singleHomOne hδγ hγβ).tag = ⟨true⟩ := rfl
@[simp] lemma pairHomZero_tag {β : Ord.{w}} {δ δ' γ : Ord.{w}} (hδδ' : δ < δ') (hδ'γ : δ' ≤ γ)
    (hγβ : γ < β) : (pairHomZero hδδ' hδ'γ hγβ).tag = ⟨false⟩ := rfl
@[simp] lemma pairHomOne_tag {β : Ord.{w}} {δ δ' γ : Ord.{w}} (hδδ' : δ < δ') (hδ'γ : δ' ≤ γ)
    (hγβ : γ < β) : (pairHomOne hδδ' hδ'γ hγβ).tag = ⟨true⟩ := rfl
instance instSmall (β : Ord.{w}) : Small.{w} (ShapeS β) :=
  small_of_injective (f := ShapeS.toSum) fun _ _ h ↦ ShapeS.ext h

end ShapeS

/-- A `w`-small copy `Shrink.{w} (ShapeS β)` of `ShapeS β`. -/
structure SmallShapeS (β : Ord.{w}) : Type w where
  /-- Underlying `w`-shrunk element of `ShapeS β`. -/ val : Shrink.{w} (ShapeS β)

namespace SmallShapeS

noncomputable instance instCategory (β : Ord.{w}) : Category.{w} (SmallShapeS β) where
  Hom a b :=
    ShapeS.Hom ((equivShrink.{w} (ShapeS β)).symm a.val) ((equivShrink.{w} (ShapeS β)).symm b.val)
  id _ := ⟨⟨true⟩, Or.inr ⟨rfl, rfl⟩⟩
  comp f g := ⟨⟨f.tag.down && g.tag.down⟩, ShapeS.comp_cond f g⟩
  id_comp f := by rcases f with ⟨⟨_ | _⟩, _⟩ <;> rfl
  comp_id f := by rcases f with ⟨⟨_ | _⟩, _⟩ <;> rfl
  assoc f g h := by
    rcases f with ⟨⟨_ | _⟩, _⟩ <;> rcases g with ⟨⟨_ | _⟩, _⟩ <;> rcases h with ⟨⟨_ | _⟩, _⟩ <;> rfl

private lemma eqToHom_tag_down {β : Ord.{w}} {x y : ShapeS β} (h : x = y) :
    (eqToHom h : x ⟶ y).tag.down = true := by subst h; rfl
private lemma small_eqToHom_tag_down {β : Ord.{w}} {a b : SmallShapeS β} (h : a = b) :
    (eqToHom h : a ⟶ b).tag.down = true := by subst h; rfl
private lemma small_id_tag_down {β : Ord.{w}} (a : SmallShapeS β) :
    (𝟙 a : a ⟶ a).tag.down = true := rfl
private lemma small_comp_tag_down {β : Ord.{w}} {a b c : SmallShapeS β} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).tag.down = (f.tag.down && g.tag.down) := rfl

/-- Equivalence of categories between `ShapeS β` and `SmallShapeS β`. -/
noncomputable def equivalence (β : Ord.{w}) : ShapeS β ≌ SmallShapeS β :=
  let e := equivShrink.{w} (ShapeS β)
  let toSmall : ShapeS β ⥤ SmallShapeS β :=
    { obj := fun x ↦ ⟨e x⟩
      map := fun {x y} f ↦ show ShapeS.Hom (e.symm (e x)) (e.symm (e y)) from
        (eqToHom (e.symm_apply_apply x) : e.symm (e x) ⟶ x) ≫ f ≫
          (eqToHom (e.symm_apply_apply y).symm : y ⟶ e.symm (e y))
      map_id := fun _ ↦ ShapeS.hom_ext (by simp [small_id_tag_down])
      map_comp := fun _ _ ↦ ShapeS.hom_ext (by
        simp [small_comp_tag_down, eqToHom_tag_down]) }
  let fromSmall : SmallShapeS β ⥤ ShapeS β :=
    { obj := fun a ↦ e.symm a.val, map := fun f ↦ f,
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  { functor := toSmall, inverse := fromSmall
    unitIso := NatIso.ofComponents (fun x ↦ eqToIso (e.symm_apply_apply x).symm)
      (naturality := fun _ ↦ ShapeS.hom_ext (by
        dsimp only [toSmall, fromSmall]; simp [eqToHom_tag_down]))
    counitIso := NatIso.ofComponents
      (fun a ↦ eqToIso (congrArg SmallShapeS.mk (e.apply_symm_apply a.val)))
      (naturality := fun _ ↦ ShapeS.hom_ext (by
        dsimp only [toSmall, fromSmall]
        simp [small_comp_tag_down, eqToHom_tag_down, small_eqToHom_tag_down]))
    functor_unitIso_comp := fun _ ↦ ShapeS.hom_ext (by
      dsimp only [toSmall]
      simp [small_comp_tag_down, small_id_tag_down, eqToHom_tag_down, small_eqToHom_tag_down]) }

theorem hasColimitsOfShape_shapeS {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{w, w} C] (β : Ord.{w}) : HasColimitsOfShape (ShapeS β) C :=
  hasColimitsOfShape_of_equivalence (equivalence β).symm

end SmallShapeS

/-! ### Special algebraic chains -/

section SpecialChains

variable {C : Type u} [Category.{v} C]

/-- Definition : a *special algebraic chain* of length `α` for
`(F, G, η, σ, τ)` is a pointed algebraic chain `(X, x)` satisfying
`σ_{X_δ} ≫ F(x_δ^γ) ≫ x_γ^β = τ_{X_δ} ≫ x_δ^β` for all `δ < γ < β < α`. -/
structure SpecialAlgebraicChain (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F)
    (α : Ord.{w}) extends PointedAlgebraicChain F η α where
  /-- Special fork condition `σ_{X_δ} ≫ F(x_δ^γ) ≫ x_γ^β = τ_{X_δ} ≫ x_δ^β`. -/
  special : ∀ {δ γ β : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) (hβα : β < α),
    σ.app (obj δ (Ord.lt_trans (Ord.lt_trans hδγ hγβ) hβα)) ≫
      F.map (step hδγ (Ord.lt_trans hγβ hβα)) ≫ step hγβ hβα =
      τ.app (obj δ (Ord.lt_trans (Ord.lt_trans hδγ hγβ) hβα)) ≫ step (Ord.lt_trans hδγ hγβ) hβα

namespace SpecialAlgebraicChain

/-- Shorthand for transitivity of `<` on `Ord`. -/
abbrev ltt {a b c : Ord.{w}} (h1 : a < b) (h2 : b < c) : a < c := Ord.lt_trans h1 h2
/-- Shorthand for `a < b → b ≤ c → a < c` on `Ord`. -/
abbrev ltl {a b c : Ord.{w}} (h1 : a < b) (h2 : b ≤ c) : a < c := Ord.lt_of_lt_of_le h1 h2
/-- Shorthand for `a ≤ b → b < c → a < c` on `Ord`. -/
abbrev llt {a b c : Ord.{w}} (h1 : a ≤ b) (h2 : b < c) : a < c := Ord.lt_of_le_of_lt h1 h2

attribute [reassoc (attr := simp)] special

section

variable {F G : C ⥤ C} {η : 𝟭 C ⟶ F} {σ : G ⟶ F ⋙ F} {τ : G ⟶ F}

/-- Diagonal step morphism `x_{δ,γ}^β : G X_δ ⟶ X_β` for `δ < γ < β < α`, defined as
`τ_{X_δ} ≫ x_δ^β` (and equal to `σ_{X_δ} ≫ F(x_δ^γ) ≫ x_γ^β`). -/
@[expose] def diagStep {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {δ γ β : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) (hβα : β < α) :
    G.obj (X.obj δ (ltt (ltt hδγ hγβ) hβα)) ⟶ X.obj β hβα :=
  τ.app (X.obj δ (ltt (ltt hδγ hγβ) hβα)) ≫ X.step (ltt hδγ hγβ) hβα

/-- Alternative fork expression `x_{δ,γ}^β = σ_{X_δ} ≫ F(x_δ^γ) ≫ x_γ^β`. -/
theorem diagStep_eq_sigma {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {δ γ β : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) (hβα : β < α) :
    X.diagStep hδγ hγβ hβα = σ.app (X.obj δ (ltt (ltt hδγ hγβ) hβα)) ≫
        F.map (X.step hδγ (ltt hγβ hβα)) ≫ X.step hγβ hβα := (X.special hδγ hγβ hβα).symm

@[reassoc] lemma diagStep_comp {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {ζ ε δ γ : Ord.{w}} (hζε : ζ < ε) (hεδ : ε < δ) (hδγ : δ < γ) (hγα : γ < α) :
    X.diagStep hζε hεδ (ltt hδγ hγα) ≫ X.map (le_of_lt hδγ) hγα =
      X.diagStep hζε (ltt hεδ hδγ) hγα := by
  dsimp [diagStep]; rw [Category.assoc, X.step_comp (ltt hζε hεδ) hδγ hγα]

end

/-- Constant special algebraic chain of length `α` induced by a special `(F, G)`-algebra. -/
abbrev constChain (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F)
    (α : Ord.{w}) (Y : SpecialAlgebra F G η σ τ) : SpecialAlgebraicChain F G η σ τ α where
  toPointedAlgebraicChain := PointedAlgebraicChain.constChain F η α Y.toPointedAlgebra
  special _ _ _ := Y.special

/-- Definition : morphisms of special algebraic chains of length `α`. -/
@[ext]
structure Hom {F G : C ⥤ C} {η : 𝟭 C ⟶ F} {σ : G ⟶ F ⋙ F} {τ : G ⟶ F} {α : Ord.{w}}
    (X Y : SpecialAlgebraicChain F G η σ τ α) where
  /-- Component morphisms `φ_β : X_β ⟶ Y_β` for `β < α`. -/
  app : ∀ (β : Ord.{w}) (hβ : β < α), X.obj β hβ ⟶ Y.obj β hβ
  /-- Naturality square `X_γ^β ≫ φ_β = φ_γ ≫ Y_γ^β` for `γ ≤ β < α`. -/
  naturality : ∀ {γ β : Ord.{w}} (hγβ : γ ≤ β) (hβ : β < α),
    X.map hγβ hβ ≫ app β hβ = app γ (llt hγβ hβ) ≫ Y.map hγβ hβ
  /-- Algebra step compatibility `x_γ^β ≫ φ_β = F(φ_γ) ≫ y_γ^β` for `γ < β < α`. -/
  step_comm : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
    X.step hγβ hβ ≫ app β hβ = F.map (app γ (ltt hγβ hβ)) ≫ Y.step hγβ hβ

attribute [reassoc (attr := simp)] Hom.naturality Hom.step_comm

/-- Category structure on special algebraic chains of length `α`
(Definition ). -/
instance instCategory (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) (α : Ord.{w}) :
    Category (SpecialAlgebraicChain F G η σ τ α) where
  Hom := Hom
  id X := { app := fun β hβ ↦ 𝟙 (X.obj β hβ), naturality := fun _ _ ↦ by simp,
            step_comm := fun _ _ ↦ by simp }
  comp f g := { app := fun β hβ ↦ f.app β hβ ≫ g.app β hβ
                naturality := fun hγβ hβ ↦ by
                  rw [← Category.assoc, f.naturality hγβ hβ, Category.assoc, g.naturality hγβ hβ,
                    Category.assoc]
                step_comm := fun hγβ hβ ↦ by
                  rw [← Category.assoc, f.step_comm hγβ hβ, Category.assoc, g.step_comm hγβ hβ,
                    F.map_comp, Category.assoc] }
  id_comp _ := by ext; exact Category.id_comp _
  comp_id _ := by ext; exact Category.comp_id _
  assoc _ _ _ := by ext; exact Category.assoc _ _ _

section

variable {F G : C ⥤ C} {η : 𝟭 C ⟶ F} {σ : G ⟶ F ⋙ F} {τ : G ⟶ F}

@[simp] lemma id_app {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α) (β : Ord.{w})
    (hβ : β < α) : (𝟙 X : X ⟶ X).app β hβ = 𝟙 (X.obj β hβ) := rfl
@[simp] lemma comp_app {α : Ord.{w}} {X Y Z : SpecialAlgebraicChain F G η σ τ α}
    (f : X ⟶ Y) (g : Y ⟶ Z) (β : Ord.{w}) (hβ : β < α) :
    (f ≫ g).app β hβ = f.app β hβ ≫ g.app β hβ := rfl

/-- Diagonal step compatibility `x_{δ,γ}^β ≫ φ_β = G(φ_δ) ≫ y_{δ,γ}^β`
(equation on line 566 of `ordinals.tex`). -/
@[reassoc (attr := simp)]
theorem Hom.diagStep_comm {α : Ord.{w}} {X Y : SpecialAlgebraicChain F G η σ τ α} (φ : X ⟶ Y)
    {δ γ β : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) (hβα : β < α) :
    X.diagStep hδγ hγβ hβα ≫ φ.app β hβα =
      G.map (φ.app δ (ltt (ltt hδγ hγβ) hβα)) ≫ Y.diagStep hδγ hγβ hβα := by
  dsimp [diagStep]; rw [Category.assoc, φ.step_comm (ltt hδγ hγβ) hβα, ← Category.assoc,
    ← tau_nat τ (φ.app δ _), Category.assoc]

/-- Construct a morphism of special algebraic chains from components satisfying `step_comm`. -/
def Hom.mkOfStepComm {α : Ord.{w}} {X Y : SpecialAlgebraicChain F G η σ τ α}
    (app : ∀ (β : Ord.{w}) (hβ : β < α), X.obj β hβ ⟶ Y.obj β hβ)
    (hstep_comm : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
      X.step hγβ hβ ≫ app β hβ = F.map (app γ (ltt hγβ hβ)) ≫ Y.step hγβ hβ) : X ⟶ Y where
  app := app
  naturality hγβ hβ := PointedAlgebraicChain.Hom.naturality_of_step_comm
    (X := X.toPointedAlgebraicChain) (Y := Y.toPointedAlgebraicChain) app hstep_comm hγβ hβ
  step_comm := hstep_comm

/-! ### Diagrams and cocones from special chains -/

section StepDiagram

attribute [local instance] Classical.propDecidable

/-- Strictly ordered pairs `(δ, γ)` of elements in `⇓ β`. -/
abbrev Pair (β : Ord.{w}) := { p : Ord.Downset β × Ord.Downset β // p.1.1 < p.2.1 }

/-- Object assignment of `X.stepDiagram hβα : ShapeS β ⥤ C`. -/
abbrev stepDiagramObj {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) (x : ShapeS β) : C :=
  match x.toSum with
  | Sum.inl γ => F.obj (X.obj γ.1 (ltl γ.2 hβα))
  | Sum.inr p => G.obj (X.obj p.1.1.1 (ltl p.1.1.2 hβα))

/-- Action on morphisms `f : x ⟶ y` in `S(β)` of `X.stepDiagram hβα`. -/
@[expose] noncomputable def stepDiagramMap {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) {x y : ShapeS β} (f : x ⟶ y) :
    X.stepDiagramObj hβα x ⟶ X.stepDiagramObj hβα y := if hni : ShapeS.IsNonId x y then
    match x, y with
    | ⟨Sum.inl δ⟩, ⟨Sum.inl γ⟩ =>
      if f.tag.down then F.map (X.map (le_of_lt hni) (ltl γ.2 hβα))
      else X.step hni (ltl γ.2 hβα) ≫ η.app (X.obj γ.1 (ltl γ.2 hβα))
    | ⟨Sum.inr p⟩, ⟨Sum.inl γ⟩ =>
      have hδγ : p.1.1.1 < γ.1 := ltl p.2 hni
      if f.tag.down then
        σ.app (X.obj p.1.1.1 (ltl p.1.1.2 hβα)) ≫ F.map (X.step hδγ (ltl γ.2 hβα))
      else τ.app (X.obj p.1.1.1 (ltl p.1.1.2 hβα)) ≫
        X.step hδγ (ltl γ.2 hβα) ≫ η.app (X.obj γ.1 (ltl γ.2 hβα))
    | x, ⟨Sum.inr _⟩ => by cases x with | mk s => cases s <;> exact False.elim hni
  else eqToHom (by have heq : x = y := ShapeS.eq_of_not_isNonId f hni; subst heq; rfl)

lemma stepDiagramMap_singleZero {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    X.stepDiagramMap hβα (ShapeS.singleHomZero hδγ hγβ) =
      X.step hδγ (ltl hγβ hβα) ≫ η.app (X.obj γ (ltl hγβ hβα)) := by
  unfold stepDiagramMap; split_ifs with hni; · rfl
  · exact False.elim (hni hδγ)
lemma stepDiagramMap_singleOne {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    X.stepDiagramMap hβα (ShapeS.singleHomOne hδγ hγβ) =
      F.map (X.map (le_of_lt hδγ) (ltl hγβ hβα)) := by
  unfold stepDiagramMap; split_ifs with hni; · rfl
  · exact False.elim (hni hδγ)
lemma stepDiagramMap_pairZero {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) {δ δ' γ : Ord.{w}} (hδδ' : δ < δ') (hδ'γ : δ' ≤ γ) (hγβ : γ < β) :
    X.stepDiagramMap hβα (ShapeS.pairHomZero hδδ' hδ'γ hγβ) =
      τ.app (X.obj δ (ltl (ltt hδδ' (llt hδ'γ hγβ)) hβα)) ≫
        X.step (ltl hδδ' hδ'γ) (ltl hγβ hβα) ≫ η.app (X.obj γ (ltl hγβ hβα)) := by
  unfold stepDiagramMap; split_ifs with hni; · rfl
  · exact False.elim (hni hδ'γ)
lemma stepDiagramMap_pairOne {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) {δ δ' γ : Ord.{w}} (hδδ' : δ < δ') (hδ'γ : δ' ≤ γ) (hγβ : γ < β) :
    X.stepDiagramMap hβα (ShapeS.pairHomOne hδδ' hδ'γ hγβ) =
      σ.app (X.obj δ (ltl (ltt hδδ' (llt hδ'γ hγβ)) hβα)) ≫
        F.map (X.step (ltl hδδ' hδ'γ) (ltl hγβ hβα)) := by
  unfold stepDiagramMap; split_ifs with hni; · rfl
  · exact False.elim (hni hδ'γ)
lemma stepDiagramMap_id {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) (x : ShapeS β) :
    X.stepDiagramMap hβα (𝟙 x) = 𝟙 (X.stepDiagramObj hβα x) := by
  dsimp [stepDiagramMap]; rw [dite_eq_right (ShapeS.not_isNonId_self x)]

lemma stepDiagramMap_comp {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) {x y z : ShapeS β} (f : x ⟶ y) (g : y ⟶ z) :
    X.stepDiagramMap hβα (f ≫ g) = X.stepDiagramMap hβα f ≫ X.stepDiagramMap hβα g := by
  by_cases hxy : ShapeS.IsNonId x y
  · by_cases hyz : ShapeS.IsNonId y z
    · have hxz : ShapeS.IsNonId x z := ShapeS.isNonId_trans hxy hyz
      rcases x with ⟨δ | p⟩ <;> rcases y with ⟨ε | q⟩ <;> rcases z with ⟨γ | r⟩
      all_goals first | exact False.elim hxy | exact False.elim hyz | dsimp only [stepDiagramObj]
      · have hxy' : δ.1 < ε.1 := hxy; have hyz' : ε.1 < γ.1 := hyz; have hxz' : δ.1 < γ.1 := hxz
        rcases f with ⟨⟨_ | _⟩, _⟩ <;> rcases g with ⟨⟨_ | _⟩, _⟩ <;>
          simp only [stepDiagramMap, ShapeS.comp_tag, dite_eq_left hxy, dite_eq_left hyz,
            dite_eq_left hxz, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        · rw [Category.assoc, ← Category.assoc (η.app _), X.pointed hyz' _,
            X.step_comp_assoc hxy' hyz' _]
        · rw [Category.assoc, ← eta_nat η (X.map (le_of_lt hyz') _), X.step_comp_assoc hxy' hyz' _]
        · rw [← Category.assoc, X.step_natural hxy' hyz' _]
        · rw [← F.map_comp, ← X.map_comp]
      · have hpε : p.1.1.1 < ε.1 := ltl p.2 hxy
        rcases f with ⟨⟨_ | _⟩, _⟩ <;> rcases g with ⟨⟨_ | _⟩, _⟩ <;>
          simp only [stepDiagramMap, ShapeS.comp_tag, dite_eq_left hxy, dite_eq_left hyz,
            dite_eq_left hxz, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        · rw [Category.assoc, Category.assoc, ← Category.assoc (η.app _), X.pointed hyz _,
            X.step_comp_assoc hpε hyz _]
        · rw [Category.assoc, Category.assoc, ← eta_nat η (X.map (le_of_lt hyz) _),
            X.step_comp_assoc hpε hyz _]
        · rw [Category.assoc, ← Category.assoc (F.map _), ← Category.assoc (σ.app _),
            X.special hpε hyz (ltl γ.2 hβα), Category.assoc]
        · rw [Category.assoc, ← F.map_comp, X.step_comp hpε hyz _]
    · have hyz_eq : y = z := ShapeS.eq_of_not_isNonId g hyz; subst hyz_eq
      rw [ShapeS.hom_self_eq_id g, Category.comp_id, stepDiagramMap_id, Category.comp_id]
  · have hxy_eq : x = y := ShapeS.eq_of_not_isNonId f hxy; subst hxy_eq
    rw [ShapeS.hom_self_eq_id f, Category.id_comp, stepDiagramMap_id, Category.id_comp]

/-- Lemma  (diagram): for `β ≤ α`, the diagram `S(β) ⥤ C`
sending `γ ↦ F X_γ` and `(δ, δ') ↦ G X_δ`. -/
noncomputable abbrev stepDiagram {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) : ShapeS β ⥤ C where
  obj := X.stepDiagramObj hβα; map := X.stepDiagramMap hβα
  map_id := X.stepDiagramMap_id hβα; map_comp := X.stepDiagramMap_comp hβα

/-- Construct a cocone on `X.stepDiagram hβα` from compatibility on `0` and `1` arrows. -/
noncomputable abbrev coconeOfStepDiagram {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β ≤ α) (pt : C)
    (legSingle : ∀ γ : Ord.Downset β, F.obj (X.obj γ.1 (ltl γ.2 hβα)) ⟶ pt)
    (legPair : ∀ p : Pair β, G.obj (X.obj p.1.1.1 (ltl p.1.1.2 hβα)) ⟶ pt)
    (hSingleZero : ∀ {δ γ : Ord.Downset β} (hδγ : δ.1 < γ.1),
      (X.step hδγ (ltl γ.2 hβα) ≫ η.app (X.obj γ.1 (ltl γ.2 hβα))) ≫ legSingle γ = legSingle δ)
    (hSingleOne : ∀ {δ γ : Ord.Downset β} (hδγ : δ.1 < γ.1),
      F.map (X.map (le_of_lt hδγ) (ltl γ.2 hβα)) ≫ legSingle γ = legSingle δ)
    (hPairZero : ∀ (p : Pair β) (γ : Ord.Downset β) (hδ'γ : p.1.2.1 ≤ γ.1),
      (τ.app (X.obj p.1.1.1 (ltl p.1.1.2 hβα)) ≫
        X.step (ltl p.2 hδ'γ) (ltl γ.2 hβα) ≫ η.app (X.obj γ.1 (ltl γ.2 hβα))) ≫
        legSingle γ = legPair p)
    (hPairOne : ∀ (p : Pair β) (γ : Ord.Downset β) (hδ'γ : p.1.2.1 ≤ γ.1),
      (σ.app (X.obj p.1.1.1 (ltl p.1.1.2 hβα)) ≫ F.map (X.step (ltl p.2 hδ'γ) (ltl γ.2 hβα))) ≫
        legSingle γ = legPair p) : Cocone (X.stepDiagram hβα) where
  pt := pt
  ι :=
    { app := fun x ↦ match x with | ⟨Sum.inl γ⟩ => legSingle γ | ⟨Sum.inr p⟩ => legPair p
      naturality := fun {x y} f ↦ by
        dsimp; rw [Category.comp_id]
        by_cases hxy : ShapeS.IsNonId x y
        · rcases x with ⟨δ | p⟩ <;> rcases y with ⟨γ | q⟩
          all_goals try exact False.elim hxy
          · dsimp [stepDiagramMap]; rw [dite_eq_left hxy]
            rcases f with ⟨⟨_ | _⟩⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte]
            exacts [hSingleZero hxy, hSingleOne hxy]
          · dsimp [stepDiagramMap]; rw [dite_eq_left hxy]
            rcases f with ⟨⟨_ | _⟩⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte]
            exacts [hPairZero p γ hxy, hPairOne p γ hxy]
        · have heq : x = y := ShapeS.eq_of_not_isNonId f hxy; subst heq
          rw [ShapeS.hom_self_eq_id f, stepDiagramMap_id, Category.id_comp] }

/-- Lemma  (cocone): for `β < α`, the cocone on
`X.stepDiagram (le_of_lt hβα)` with vertex `X_β` and legs `x_γ^β` and `x_{δ,δ'}^β`. -/
noncomputable abbrev stepCocone {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β < α) : Cocone (X.stepDiagram (le_of_lt hβα)) :=
  X.coconeOfStepDiagram (le_of_lt hβα) (X.obj β hβα)
    (fun γ ↦ X.step γ.2 hβα) (fun p ↦ X.diagStep p.2 p.1.2.2 hβα)
    (fun {δ γ} hδγ ↦ by rw [Category.assoc, X.pointed γ.2 hβα, X.step_comp hδγ γ.2 hβα])
    (fun {δ γ} hδγ ↦ X.step_natural hδγ γ.2 hβα)
    (fun p γ hδ'γ ↦ by dsimp [diagStep]; rw [Category.assoc, Category.assoc, X.pointed γ.2 hβα,
      X.step_comp (ltl p.2 hδ'γ) γ.2 hβα])
    (fun p γ hδ'γ ↦ by rw [Category.assoc]; exact X.special (ltl p.2 hδ'γ) γ.2 hβα)

end StepDiagram

/-! ### Special progressive iterations & restriction -/

/-- Definition : a special algebraic chain `(X, x)` of length
`α` is a *special progressive iteration* if for each `β < α`, `X.stepCocone hβα` is a colimit. -/
def IsSpecialProgressiveIteration {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α) : Prop :=
  ∀ {β : Ord.{w}} (hβα : β < α), Nonempty (IsColimit (X.stepCocone hβα))

/-- Restriction of a special algebraic chain along `β ≤ α`. -/
abbrev restrict {α β : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α) (hβα : β ≤ α) :
    SpecialAlgebraicChain F G η σ τ β where
  toPointedAlgebraicChain := X.toPointedAlgebraicChain.restrict hβα
  special hδγ hγβ hβ := X.special hδγ hγβ (ltl hβ hβα)

@[simp] lemma diagStep_restrict {α β : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    (hβα : β ≤ α) {δ γ ε : Ord.{w}} (hδγ : δ < γ) (hγε : γ < ε) (hεβ : ε < β) :
    (X.restrict hβα).diagStep hδγ hγε hεβ = X.diagStep hδγ hγε (ltl hεβ hβα) := rfl

/-- Restriction of a morphism of special algebraic chains along `β ≤ α`. -/
abbrev Hom.restrict {α β : Ord.{w}} {X Y : SpecialAlgebraicChain F G η σ τ α}
    (φ : X ⟶ Y) (hβα : β ≤ α) : X.restrict hβα ⟶ Y.restrict hβα where
  app γ hγ := φ.app γ (ltl hγ hβα)
  naturality hδγ hγ := φ.naturality hδγ (ltl hγ hβα)
  step_comm hδγ hγ := φ.step_comm hδγ (ltl hγ hβα)

/-- Restricting a special progressive iteration along `β ≤ α` yields a special progressive
iteration. -/
theorem IsSpecialProgressiveIteration.restrict {α β : Ord.{w}}
    {X : SpecialAlgebraicChain F G η σ τ α} (hX : X.IsSpecialProgressiveIteration) (hβα : β ≤ α) :
    (X.restrict hβα).IsSpecialProgressiveIteration := fun hγβ ↦ by
  rcases hX (ltl hγβ hβα) with ⟨hc⟩
  refine ⟨IsColimit.equivIsoColimit (Cocone.ext (Iso.refl _) fun s ↦ ?_) hc⟩
  rcases s with ⟨δ | p⟩ <;> simp only [Iso.refl_hom, Category.comp_id]

end

end SpecialAlgebraicChain

/-! ### Initiality of special progressive iterations -/

section Initiality

variable {F G : C ⥤ C} {η : 𝟭 C ⟶ F} {σ : G ⟶ F ⋙ F} {τ : G ⟶ F}

private lemma stepCocone_hom_ext {α : Ord.{w}} (X : SpecialAlgebraicChain F G η σ τ α)
    {β : Ord.{w}} (hβα : β < α) (hX : Nonempty (IsColimit (X.stepCocone hβα)))
    {Z : C} {f g : X.obj β hβα ⟶ Z}
    (h1 : ∀ {δ : Ord.{w}} (hδβ : δ < β), X.step hδβ hβα ≫ f = X.step hδβ hβα ≫ g)
    (h2 : ∀ {δ δ' : Ord.{w}} (hδδ' : δ < δ') (hδ'β : δ' < β),
      X.diagStep hδδ' hδ'β hβα ≫ f = X.diagStep hδδ' hδ'β hβα ≫ g) : f = g := by
  obtain ⟨hc⟩ := hX; refine hc.hom_ext fun s ↦ ?_; rcases s with ⟨δ | p⟩
  exacts [h1 δ.2, h2 p.2 p.1.2.2]

/-- Cocone on `X.stepDiagram (le_of_lt hβα₁)` with vertex `Y.obj β hβα₂` induced by a prefix
morphism `φ : X.restrict (le_of_lt hβα₁) ⟶ Y.restrict (le_of_lt hβα₂)`. -/
private noncomputable def coconeOfPrefixHom {α₁ α₂ : Ord.{w}}
    (X : SpecialAlgebraicChain F G η σ τ α₁) (Y : SpecialAlgebraicChain F G η σ τ α₂)
    {β : Ord.{w}} (hβα₁ : β < α₁) (hβα₂ : β < α₂)
    (φ : X.restrict (le_of_lt hβα₁) ⟶ Y.restrict (le_of_lt hβα₂)) :
    Cocone (X.stepDiagram (le_of_lt hβα₁)) := X.coconeOfStepDiagram (le_of_lt hβα₁) (Y.obj β hβα₂)
    (fun δ ↦ F.map (φ.app δ.1 δ.2) ≫ Y.step δ.2 hβα₂)
    (fun p ↦ G.map (φ.app p.1.1.1 p.1.1.2) ≫ Y.diagStep p.2 p.1.2.2 hβα₂)
    (fun {ε δ} hεδ ↦ by
      rw [Category.assoc, ← Category.assoc (η.app _), ← eta_nat η (φ.app δ.1 δ.2),
        Category.assoc, ← Category.assoc (X.step _ _), φ.step_comm hεδ δ.2, Category.assoc]
      dsimp only [SpecialAlgebraicChain.restrict]
      rw [Y.pointed δ.2 hβα₂, Y.step_comp hεδ δ.2 hβα₂])
    (fun {ε δ} hεδ ↦ by
      rw [← Category.assoc, ← F.map_comp, φ.naturality (le_of_lt hεδ) δ.2,
        F.map_comp, Category.assoc, Y.step_natural hεδ δ.2 hβα₂])
    (fun p δ hδ'δ ↦ by
      dsimp [SpecialAlgebraicChain.diagStep]
      rw [Category.assoc, Category.assoc, ← Category.assoc (η.app _), ← eta_nat η (φ.app δ.1 δ.2),
        Category.assoc, ← Category.assoc (X.step _ _), φ.step_comm _ δ.2, Category.assoc]
      dsimp only [SpecialAlgebraicChain.restrict]
      rw [Y.pointed δ.2 hβα₂, Y.step_comp _ δ.2 hβα₂, ← Category.assoc,
        ← tau_nat τ (φ.app p.1.1.1 p.1.1.2), Category.assoc])
    (fun p δ hδ'δ ↦ by
      rw [Y.diagStep_eq_sigma]; simp only [Category.assoc]
      rw [← Category.assoc (F.map _), ← F.map_comp, φ.step_comm _ δ.2]
      dsimp only [SpecialAlgebraicChain.restrict]
      rw [F.map_comp, ← Category.assoc (σ.app _), ← Category.assoc (σ.app _), ← Functor.comp_map]
      erw [← sigma_nat]; rcases hδ'δ.lt_or_eq with hlt | heq
      · rw [← Y.step_comp p.2 hlt (Ord.lt_trans δ.2 hβα₂), F.map_comp]; simp only [Category.assoc]
        rw [Y.step_natural hlt δ.2 hβα₂]
      · cases Subtype.ext heq; simp only [Category.assoc])

private theorem subsingleton_hom_of_isSpecialProgressiveIteration {α : Ord.{w}}
    {X Y : SpecialAlgebraicChain F G η σ τ α} (hX : X.IsSpecialProgressiveIteration) :
    Subsingleton (X ⟶ Y) where
  allEq φ ψ := SpecialAlgebraicChain.Hom.ext (funext fun β ↦ funext fun hβα ↦
    Ord.lt_induction (ψ := fun γ : Ord.{w} ↦ ∀ (hγα : γ < α), φ.app γ hγα = ψ.app γ hγα)
      (fun γ ih hγα ↦ stepCocone_hom_ext X hγα (hX hγα)
        (fun hδγ ↦ by rw [φ.step_comm hδγ hγα, ψ.step_comm hδγ hγα, ih _ hδγ _])
        (fun hδδ' hδ'γ ↦ by rw [φ.diagStep_comm hδδ' hδ'γ hγα, ψ.diagStep_comm hδδ' hδ'γ hγα,
          ih _ (Ord.lt_trans hδδ' hδ'γ) _])) β hβα)

private abbrev SpecialPrefixIH {α : Ord.{w}} (X Y : SpecialAlgebraicChain F G η σ τ α)
    (β : Ord.{w}) : Sort _ :=
  ∀ (γ : Ord.{w}), γ < β → ∀ (hγα : γ ≤ α), X.restrict hγα ⟶ Y.restrict hγα

private noncomputable def specialPrefixApp {α : Ord.{w}}
    {X Y : SpecialAlgebraicChain F G η σ τ α} (hX : X.IsSpecialProgressiveIteration)
    {β : Ord.{w}} (ih : SpecialPrefixIH X Y β) (hβα : β ≤ α) (γ : Ord.{w}) (hγβ : γ < β) :
    (X.restrict hβα).obj γ hγβ ⟶ (Y.restrict hβα).obj γ hγβ :=
  let hγα : γ < α := Ord.lt_of_lt_of_le hγβ hβα
  (hX hγα).some.desc (coconeOfPrefixHom X Y hγα hγα (ih γ hγβ (le_of_lt hγα)))

private theorem specialPrefixApp_step {α : Ord.{w}} {X Y : SpecialAlgebraicChain F G η σ τ α}
    (hX : X.IsSpecialProgressiveIteration) {β : Ord.{w}} (ih : SpecialPrefixIH X Y β)
    (hβα : β ≤ α) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    X.step hδγ (Ord.lt_of_lt_of_le hγβ hβα) ≫ specialPrefixApp hX ih hβα γ hγβ =
      F.map ((ih γ hγβ (le_of_lt (Ord.lt_of_lt_of_le hγβ hβα))).app δ hδγ) ≫
        Y.step hδγ (Ord.lt_of_lt_of_le hγβ hβα) :=
  (hX (Ord.lt_of_lt_of_le hγβ hβα)).some.fac _ (ShapeS.mkSingle δ hδγ)

private theorem specialPrefixApp_coh {α : Ord.{w}} {X Y : SpecialAlgebraicChain F G η σ τ α}
    (hX : X.IsSpecialProgressiveIteration) {β : Ord.{w}} (ih : SpecialPrefixIH X Y β)
    (hβα : β ≤ α) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ (le_of_lt (Ord.lt_of_lt_of_le hγβ hβα))).app δ hδγ =
      specialPrefixApp hX ih hβα δ (Ord.lt_trans hδγ hγβ) := by
  let hγα : γ < α := Ord.lt_of_lt_of_le hγβ hβα; let hδα : δ < α := Ord.lt_trans hδγ hγα
  have : Subsingleton (X.restrict (le_of_lt hδα) ⟶ Y.restrict (le_of_lt hδα)) :=
    subsingleton_hom_of_isSpecialProgressiveIteration (hX.restrict (le_of_lt hδα))
  have heqHom : (ih γ hγβ (le_of_lt hγα)).restrict (le_of_lt hδγ) =
      ih δ (Ord.lt_trans hδγ hγβ) (le_of_lt hδα) := Subsingleton.elim _ _
  refine stepCocone_hom_ext X hδα (hX hδα)
    (fun hεδ ↦ by rw [(ih γ hγβ (le_of_lt hγα)).step_comm hεδ hδγ,
      congrArg (fun f ↦ f.app _ hεδ) heqHom,
      specialPrefixApp_step hX ih hβα hεδ (Ord.lt_trans hδγ hγβ)])
    (fun hζξ hξδ ↦ by
      have hdc := (ih γ hγβ (le_of_lt hγα)).diagStep_comm hζξ hξδ hδγ
      simp only [SpecialAlgebraicChain.diagStep_restrict] at hdc
      rw [hdc, congrArg (fun f ↦ f.app _ (Ord.lt_trans hζξ hξδ)) heqHom]
      dsimp [SpecialAlgebraicChain.diagStep]
      rw [Category.assoc, specialPrefixApp_step hX ih hβα (Ord.lt_trans hζξ hξδ)
        (Ord.lt_trans hδγ hγβ), ← Category.assoc, tau_nat, Category.assoc])

private noncomputable def specialPrefixStep {α : Ord.{w}} {X Y : SpecialAlgebraicChain F G η σ τ α}
    (hX : X.IsSpecialProgressiveIteration) (β : Ord.{w}) (ih : SpecialPrefixIH X Y β)
    (hβα : β ≤ α) : X.restrict hβα ⟶ Y.restrict hβα :=
  SpecialAlgebraicChain.Hom.mkOfStepComm (specialPrefixApp hX ih hβα) fun hδγ hγβ ↦ by
    rw [specialPrefixApp_step hX ih hβα hδγ hγβ, specialPrefixApp_coh hX ih hβα hδγ hγβ]

private noncomputable def specialPrefixHom {α : Ord.{w}} {X Y : SpecialAlgebraicChain F G η σ τ α}
    (hX : X.IsSpecialProgressiveIteration) :
    ∀ (β : Ord.{w}) (hβα : β ≤ α), X.restrict hβα ⟶ Y.restrict hβα :=
  WellFounded.fix (C := fun β ↦ ∀ (hβα : β ≤ α), X.restrict hβα ⟶ Y.restrict hβα)
    Ord.wellFounded_lt (specialPrefixStep hX)

end Initiality

/-- Proposition : every special progressive iteration
`(X, x)` of `(F, G, η, σ, τ)` over `α` is initial in `SpecialAlgebraicChain F G η σ τ α`. -/
theorem SpecialAlgebraicChain.isInitial_of_isSpecialProgressiveIteration
    {F G : C ⥤ C} {η : 𝟭 C ⟶ F} {σ : G ⟶ F ⋙ F} {τ : G ⟶ F} {α : Ord.{w}}
    {X : SpecialAlgebraicChain F G η σ τ α} (hX : X.IsSpecialProgressiveIteration)
    (Y : SpecialAlgebraicChain F G η σ τ α) : Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y) := by
  have : Subsingleton (X ⟶ Y) := subsingleton_hom_of_isSpecialProgressiveIteration hX
  let φ : X.restrict le_rfl ⟶ Y.restrict le_rfl := specialPrefixHom hX α le_rfl
  exact ⟨⟨{ app := φ.app, naturality := φ.naturality, step_comm := φ.step_comm }⟩, inferInstance⟩

/-! ### Existence and uniqueness of special progressive iterations -/
section Existence
attribute [local instance] Classical.propDecidable
private abbrev lts (δ : Ord.{w}) : δ < Ord.succ δ := Ord.lt_succ_iff.2 le_rfl
private abbrev lti {δ γ : Ord.{w}} (h : δ < γ) : δ < Ord.succ γ := Ord.lt_succ_iff.2 (Or.inl h)
private lemma les (δ : Ord.{w}) : δ ≤ Ord.succ δ := le_of_lt (lts δ)
private lemma lso {δ γ : Ord.{w}} (hδγ : δ < γ) : δ ≤ Ord.succ γ := le_of_lt (lti hδγ)
/-- Induction hypothesis up to `β` for constructing special progressive iterations. -/
abbrev SpecialChainIH {C : Type u} [Category.{v} C] (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F)
    (τ : G ⟶ F) (β : Ord.{w}) : Type (max u v (w + 1)) :=
  ∀ (γ : Ord.{w}), γ < β →
    { X : SpecialAlgebraicChain F G η σ τ (Ord.succ γ) // X.IsSpecialProgressiveIteration }
section ExistenceHelpers
variable {F G : C ⥤ C} {η : 𝟭 C ⟶ F} {σ : G ⟶ F ⋙ F} {τ : G ⟶ F}
private noncomputable def specialChainIsoOfProgressive {α : Ord.{w}}
    {X Y : SpecialAlgebraicChain F G η σ τ α}
    (hX : X.IsSpecialProgressiveIteration) (hY : Y.IsSpecialProgressiveIteration) : X ≅ Y :=
  { hom := (SpecialAlgebraicChain.isInitial_of_isSpecialProgressiveIteration hX Y).1.some
    inv := (SpecialAlgebraicChain.isInitial_of_isSpecialProgressiveIteration hY X).1.some
    hom_inv_id := @Subsingleton.elim _
      (SpecialAlgebraicChain.isInitial_of_isSpecialProgressiveIteration hX X).2 _ _
    inv_hom_id := @Subsingleton.elim _
      (SpecialAlgebraicChain.isInitial_of_isSpecialProgressiveIteration hY Y).2 _ _ }
open SpecialAlgebraicChain
private abbrev ltne {δ β : Ord.{w}} (h : δ < Ord.succ β) (hne : δ ≠ β) : δ < β :=
  Or.resolve_right (Ord.lt_succ_iff.1 h) hne
private abbrev lt3 {a b c d : Ord.{w}} (h1 : a < b) (h2 : b < c) (h3 : c < d) : a < d :=
  ltt (ltt h1 h2) h3
section WithIH
variable {β : Ord.{w}} (ih : SpecialChainIH F G η σ τ β)
private noncomputable abbrev spihObj {γ : Ord.{w}} (hγβ : γ < β) : C :=
  (ih γ hγβ).1.obj γ (lts γ)
private noncomputable def spihIso {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    @Iso (SpecialAlgebraicChain F G η σ τ δ) _
      ((ih δ (ltt hδγ hγβ)).1.restrict (les δ)) ((ih γ hγβ).1.restrict (lso hδγ)) :=
  specialChainIsoOfProgressive
    (IsSpecialProgressiveIteration.restrict (ih δ (ltt hδγ hγβ)).2 (les δ))
    (IsSpecialProgressiveIteration.restrict (ih γ hγβ).2 (lso hδγ))
private noncomputable def spihBridge {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    spihObj ih (ltt hδγ hγβ) ⟶ (ih γ hγβ).1.obj δ (lti hδγ) :=
  ((ih δ (ltt hδγ hγβ)).2 (lts δ)).some.desc (coconeOfPrefixHom (ih δ (ltt hδγ hγβ)).1
    (ih γ hγβ).1 (lts δ) (lti hδγ) (spihIso ih hδγ hγβ).hom)
private theorem spihBridge_step {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (ih δ (ltt hδγ hγβ)).1.step hεδ (lts δ) ≫ spihBridge ih hδγ hγβ =
      F.map ((spihIso ih hδγ hγβ).hom.app ε hεδ) ≫ (ih γ hγβ).1.step hεδ (lti hδγ) :=
  ((ih δ (ltt hδγ hγβ)).2 (lts δ)).some.fac _ (ShapeS.mkSingle ε hεδ)
private theorem spihBridge_diagStep {ζ ε δ γ : Ord.{w}} (hζε : ζ < ε) (hεδ : ε < δ)
    (hδγ : δ < γ) (hγβ : γ < β) : (ih δ (ltt hδγ hγβ)).1.diagStep hζε hεδ (lts δ) ≫
      spihBridge ih hδγ hγβ = G.map ((spihIso ih hδγ hγβ).hom.app ζ (ltt hζε hεδ)) ≫
        (ih γ hγβ).1.diagStep hζε hεδ (lti hδγ) := by
  dsimp [diagStep]; rw [Category.assoc, spihBridge_step ih (ltt hζε hεδ) hδγ hγβ,
    ← Category.assoc, ← tau_nat τ _, Category.assoc]
private noncomputable def spihInvAt {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ).1.obj δ (lti hδγ) ⟶ spihObj ih (ltt hδγ hγβ) :=
  ((ih γ hγβ).2 (lti hδγ)).some.desc (coconeOfPrefixHom (ih γ hγβ).1
    (ih δ (ltt hδγ hγβ)).1 (lti hδγ) (lts δ) (spihIso ih hδγ hγβ).inv)
private theorem spihInvAt_step {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ).1.step hεδ (lti hδγ) ≫ spihInvAt ih hδγ hγβ =
      F.map ((spihIso ih hδγ hγβ).inv.app ε hεδ) ≫ (ih δ (ltt hδγ hγβ)).1.step hεδ (lts δ) :=
  ((ih γ hγβ).2 (lti hδγ)).some.fac _ (ShapeS.mkSingle ε hεδ)
private theorem spihInvAt_diagStep {ζ ε δ γ : Ord.{w}} (hζε : ζ < ε) (hεδ : ε < δ)
    (hδγ : δ < γ) (hγβ : γ < β) : (ih γ hγβ).1.diagStep hζε hεδ (lti hδγ) ≫
      spihInvAt ih hδγ hγβ = G.map ((spihIso ih hδγ hγβ).inv.app ζ (ltt hζε hεδ)) ≫
        (ih δ (ltt hδγ hγβ)).1.diagStep hζε hεδ (lts δ) := by
  dsimp [diagStep]; rw [Category.assoc, spihInvAt_step ih (ltt hζε hεδ) hδγ hγβ,
    ← Category.assoc, ← tau_nat τ _, Category.assoc]
private lemma spihIso_hom_inv {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (spihIso ih hδγ hγβ).hom.app ε hεδ ≫ (spihIso ih hδγ hγβ).inv.app ε hεδ = 𝟙 _ :=
  congrArg (fun g ↦ g.app _ hεδ) (spihIso ih hδγ hγβ).hom_inv_id
private lemma spihIso_inv_hom {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (spihIso ih hδγ hγβ).inv.app ε hεδ ≫ (spihIso ih hδγ hγβ).hom.app ε hεδ = 𝟙 _ :=
  congrArg (fun g ↦ g.app _ hεδ) (spihIso ih hδγ hγβ).inv_hom_id
private theorem spihBridge_invAt {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    spihBridge ih hδγ hγβ ≫ spihInvAt ih hδγ hγβ = 𝟙 (spihObj ih (ltt hδγ hγβ)) :=
  stepCocone_hom_ext _ _ ((ih δ (ltt hδγ hγβ)).2 (lts δ))
    (fun hεδ ↦ by rw [Category.comp_id, ← Category.assoc, spihBridge_step ih hεδ hδγ hγβ,
      Category.assoc, spihInvAt_step ih hεδ hδγ hγβ, ← Category.assoc, ← F.map_comp,
      spihIso_hom_inv ih hεδ hδγ hγβ, F.map_id, Category.id_comp])
    (fun hζε hεδ ↦ by rw [Category.comp_id, ← Category.assoc,
      spihBridge_diagStep ih hζε hεδ hδγ hγβ, Category.assoc,
      spihInvAt_diagStep ih hζε hεδ hδγ hγβ, ← Category.assoc, ← G.map_comp,
      spihIso_hom_inv ih (ltt hζε hεδ) hδγ hγβ, G.map_id, Category.id_comp])
private theorem spihInvAt_bridge {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    spihInvAt ih hδγ hγβ ≫ spihBridge ih hδγ hγβ = 𝟙 ((ih γ hγβ).1.obj δ (lti hδγ)) :=
  stepCocone_hom_ext _ _ ((ih γ hγβ).2 (lti hδγ))
    (fun hεδ ↦ by rw [Category.comp_id, ← Category.assoc, spihInvAt_step ih hεδ hδγ hγβ,
      Category.assoc, spihBridge_step ih hεδ hδγ hγβ, ← Category.assoc, ← F.map_comp,
      spihIso_inv_hom ih hεδ hδγ hγβ, F.map_id, Category.id_comp])
    (fun hζε hεδ ↦ by rw [Category.comp_id, ← Category.assoc, spihInvAt_diagStep ih hζε hεδ hδγ hγβ,
      Category.assoc, spihBridge_diagStep ih hζε hεδ hδγ hγβ, ← Category.assoc, ← G.map_comp,
      spihIso_inv_hom ih (ltt hζε hεδ) hδγ hγβ, G.map_id, Category.id_comp])
private theorem spihIso_hom_app_comp {ζ ε δ γ : Ord.{w}} (hζε : ζ < ε) (hεδ : ε < δ)
    (hδγ : δ < γ) (hγβ : γ < β) : (spihIso ih hεδ (ltt hδγ hγβ)).hom.app ζ hζε ≫
      (spihIso ih hδγ hγβ).hom.app ζ (ltt hζε hεδ) =
      (spihIso ih (ltt hεδ hδγ) hγβ).hom.app ζ hζε := by
  have := (isInitial_of_isSpecialProgressiveIteration
    (IsSpecialProgressiveIteration.restrict (ih ε (lt3 hεδ hδγ hγβ)).2 (les ε))
    (((ih γ hγβ).1.restrict (lso hδγ)).restrict (le_of_lt hεδ))).2
  exact congrArg (fun f ↦ f.app ζ hζε) (Subsingleton.elim
    ((spihIso ih hεδ (ltt hδγ hγβ)).hom ≫ (spihIso ih hδγ hγβ).hom.restrict (le_of_lt hεδ))
    { app := fun ξ hξ ↦ (spihIso ih (ltt hεδ hδγ) hγβ).hom.app ξ hξ
      naturality := fun h1 h2 ↦ (spihIso ih (ltt hεδ hδγ) hγβ).hom.naturality h1 h2
      step_comm := fun h1 h2 ↦ (spihIso ih (ltt hεδ hδγ) hγβ).hom.step_comm h1 h2 })
private theorem spihBridge_comp {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    spihBridge ih hεδ (ltt hδγ hγβ) ≫ (spihIso ih hδγ hγβ).hom.app ε hεδ =
      spihBridge ih (ltt hεδ hδγ) hγβ :=
  stepCocone_hom_ext _ _ ((ih ε (lt3 hεδ hδγ hγβ)).2 (lts ε))
    (fun hζε ↦ by rw [← Category.assoc, spihBridge_step ih hζε hεδ (ltt hδγ hγβ), Category.assoc,
      (spihIso ih hδγ hγβ).hom.step_comm hζε hεδ, ← Category.assoc, ← F.map_comp,
      spihBridge_step ih hζε (ltt hεδ hδγ) hγβ, spihIso_hom_app_comp ih hζε hεδ hδγ hγβ])
    (fun hηζ hζε ↦ by
      have hdc := (spihIso ih hδγ hγβ).hom.diagStep_comm hηζ hζε hεδ
      simp only [diagStep_restrict] at hdc
      rw [← Category.assoc, spihBridge_diagStep ih hηζ hζε hεδ (ltt hδγ hγβ), Category.assoc, hdc,
        ← Category.assoc, ← G.map_comp, spihBridge_diagStep ih hηζ hζε (ltt hεδ hδγ) hγβ,
        spihIso_hom_app_comp ih (ltt hηζ hζε) hεδ hδγ hγβ])
private theorem spihBridge_nat {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    spihBridge ih hεδ (ltt hδγ hγβ) ≫
        (ih δ (ltt hδγ hγβ)).1.map (le_of_lt hεδ) (lts δ) ≫ spihBridge ih hδγ hγβ =
      spihBridge ih (ltt hεδ hδγ) hγβ ≫ (ih γ hγβ).1.map (le_of_lt hεδ) (lti hδγ) :=
  stepCocone_hom_ext _ _ ((ih ε (lt3 hεδ hδγ hγβ)).2 (lts ε))
    (fun hζε ↦ by rw [← Category.assoc, spihBridge_step ih hζε hεδ (ltt hδγ hγβ), Category.assoc,
      ← Category.assoc ((ih _ _).1.step hζε _), (ih _ _).1.step_comp hζε hεδ (lts δ),
      spihBridge_step ih (ltt hζε hεδ) hδγ hγβ, ← Category.assoc, ← F.map_comp,
      spihIso_hom_app_comp ih hζε hεδ hδγ hγβ, ← Category.assoc ((ih _ _).1.step hζε _),
      spihBridge_step ih hζε (ltt hεδ hδγ) hγβ, Category.assoc,
      (ih γ hγβ).1.step_comp hζε hεδ (lti hδγ)])
    (fun hηζ hζε ↦ by rw [← Category.assoc, spihBridge_diagStep ih hηζ hζε hεδ (ltt hδγ hγβ),
      Category.assoc, ← Category.assoc ((ih _ _).1.diagStep _ _ _),
      (ih _ _).1.diagStep_comp hηζ hζε hεδ (lts δ),
      spihBridge_diagStep ih hηζ (ltt hζε hεδ) hδγ hγβ, ← Category.assoc, ← G.map_comp,
      spihIso_hom_app_comp ih (ltt hηζ hζε) hεδ hδγ hγβ,
      ← Category.assoc ((ih _ _).1.diagStep _ _ _),
      spihBridge_diagStep ih hηζ hζε (ltt hεδ hδγ) hγβ, Category.assoc,
      (ih γ hγβ).1.diagStep_comp hηζ hζε hεδ (lti hδγ)])

private noncomputable def spihMapPre {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγβ : γ < β) :
    spihObj ih (llt hδγ hγβ) ⟶ spihObj ih hγβ :=
  if h : δ = γ then eqToHom (by subst h; rfl)
  else spihBridge ih (lt_of_le_of_ne hδγ h) hγβ ≫ (ih γ hγβ).1.map hδγ (lts γ)
private theorem spihMapPre_eq {δ γ : Ord.{w}} (hlt : δ < γ) (hγβ : γ < β) :
    spihMapPre ih (le_of_lt hlt) hγβ =
      spihBridge ih hlt hγβ ≫ (ih γ hγβ).1.map (le_of_lt hlt) (lts γ) := by
  simp [spihMapPre, ne_of_lt hlt]
private theorem spihMapPre_id {γ : Ord.{w}} (hγβ : γ < β) :
    spihMapPre ih le_rfl hγβ = 𝟙 (spihObj ih hγβ) := by
  unfold spihMapPre; rw [dite_eq_left rfl]; exact eqToHom_refl _ rfl
private theorem spihMapPre_comp {ε δ γ : Ord.{w}} (hεδ : ε ≤ δ) (hδγ : δ ≤ γ) (hγβ : γ < β) :
    spihMapPre ih (le_trans hεδ hδγ) hγβ =
      spihMapPre ih hεδ (llt hδγ hγβ) ≫ spihMapPre ih hδγ hγβ := by
  rcases hεδ.lt_or_eq with h1 | rfl
  · rcases hδγ.lt_or_eq with h2 | rfl
    · rw [spihMapPre_eq ih (ltt h1 h2) hγβ, spihMapPre_eq ih h1 (llt hδγ hγβ),
        spihMapPre_eq ih h2 hγβ, Category.assoc (spihBridge ih h1 _),
        ← Category.assoc ((ih _ _).1.map _ _), ← Category.assoc (spihBridge ih h1 _),
        spihBridge_nat ih h1 h2 hγβ, Category.assoc, ← (ih γ hγβ).1.map_comp]
    · rw [spihMapPre_id, Category.comp_id]
  · rw [spihMapPre_id, Category.id_comp]

private noncomputable def spihStepPre {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    F.obj (spihObj ih (ltt hδγ hγβ)) ⟶ spihObj ih hγβ :=
  F.map (spihBridge ih hδγ hγβ) ≫ (ih γ hγβ).1.step hδγ (lts γ)
private theorem spihStepPre_nat {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    F.map (spihMapPre ih (le_of_lt hεδ) (ltt hδγ hγβ)) ≫ spihStepPre ih hδγ hγβ =
      spihStepPre ih (ltt hεδ hδγ) hγβ := by
  dsimp [spihStepPre]; rw [spihMapPre_eq ih hεδ (ltt hδγ hγβ), F.map_comp, ← F.map_comp,
    ← Category.assoc (F.map _), ← F.map_comp, Category.assoc (spihBridge ih hεδ _),
    spihBridge_nat ih hεδ hδγ hγβ, F.map_comp, Category.assoc,
    (ih γ hγβ).1.step_natural hεδ hδγ (lts γ)]
private theorem spihStepPre_comp {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    spihStepPre ih hεδ (ltt hδγ hγβ) ≫ spihMapPre ih (le_of_lt hδγ) hγβ =
      spihStepPre ih (ltt hεδ hδγ) hγβ := by
  dsimp [spihStepPre]; rw [spihMapPre_eq ih hδγ hγβ, ← Category.assoc,
    Category.assoc (F.map (spihBridge ih hεδ _)), spihBridge_step ih hεδ hδγ hγβ, ← Category.assoc,
    ← F.map_comp, spihBridge_comp ih hεδ hδγ hγβ, Category.assoc,
    (ih γ hγβ).1.step_comp hεδ hδγ (lts γ)]
private theorem spihStepPre_pointed {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    η.app (spihObj ih (ltt hδγ hγβ)) ≫ spihStepPre ih hδγ hγβ =
      spihMapPre ih (le_of_lt hδγ) hγβ := by
  dsimp [spihStepPre]; rw [← Category.assoc, ← eta_nat η (spihBridge ih hδγ hγβ), Category.assoc,
    (ih γ hγβ).1.pointed hδγ (lts γ), spihMapPre_eq ih hδγ hγβ]
private theorem spihStepPre_special {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    σ.app (spihObj ih (lt3 hεδ hδγ hγβ)) ≫
      F.map (spihStepPre ih hεδ (ltt hδγ hγβ)) ≫ spihStepPre ih hδγ hγβ =
      τ.app (spihObj ih (lt3 hεδ hδγ hγβ)) ≫ spihStepPre ih (ltt hεδ hδγ) hγβ := by
  dsimp [spihStepPre]; rw [F.map_comp, Category.assoc, ← Category.assoc (σ.app _),
    ← sigma_nat σ (spihBridge ih hεδ (ltt hδγ hγβ)), Category.assoc, ← Category.assoc (F.map _),
    ← F.map_comp, spihBridge_step ih hεδ hδγ hγβ, F.map_comp, Category.assoc,
    ← Category.assoc (σ.app _), ← sigma_nat σ ((spihIso ih hδγ hγβ).hom.app ε hεδ)]
  simp only [Category.assoc]; rw [← Category.assoc, ← G.map_comp, spihBridge_comp ih hεδ hδγ hγβ,
    (ih γ hγβ).1.special hεδ hδγ (lts γ), ← Category.assoc]; erw [tau_nat]; rw [Category.assoc]

private noncomputable abbrev spihChain : SpecialAlgebraicChain F G η σ τ β where
  obj _ hγ := spihObj ih hγ; map := spihMapPre ih; map_id _ hγ := spihMapPre_id ih hγ
  map_comp := spihMapPre_comp ih; step := spihStepPre ih; step_natural := spihStepPre_nat ih
  step_comp := spihStepPre_comp ih; pointed := spihStepPre_pointed ih
  special := spihStepPre_special ih
private noncomputable abbrev spihDiag : ShapeS β ⥤ C := (spihChain ih).stepDiagram le_rfl

private theorem spihIso_inv_hom_app {ζ ε δ γ : Ord.{w}} (hζε : ζ < ε) (hεδ : ε < δ)
    (hδγ : δ < γ) (hγβ : γ < β) : (spihIso ih (ltt hεδ hδγ) hγβ).inv.app ζ hζε ≫
      (spihIso ih hεδ (ltt hδγ hγβ)).hom.app ζ hζε =
      (spihIso ih hδγ hγβ).inv.app ζ (ltt hζε hεδ) := by
  have := (isInitial_of_isSpecialProgressiveIteration
    (IsSpecialProgressiveIteration.restrict
      (IsSpecialProgressiveIteration.restrict (ih γ hγβ).2 (lso (ltt hεδ hδγ))) (le_rfl : ε ≤ ε))
    ((ih δ (ltt hδγ hγβ)).1.restrict (lso hεδ))).2
  exact congrArg (fun g ↦ g.app ζ hζε) (Subsingleton.elim
    ((spihIso ih (ltt hεδ hδγ) hγβ).inv.restrict (le_rfl : ε ≤ ε) ≫
      (spihIso ih hεδ (ltt hδγ hγβ)).hom)
    { app := fun ξ hξ ↦ (spihIso ih hδγ hγβ).inv.app ξ (ltt hξ hεδ)
      naturality := fun h1 h2 ↦ (spihIso ih hδγ hγβ).inv.naturality h1 (ltt h2 hεδ)
      step_comm := fun h1 h2 ↦ (spihIso ih hδγ hγβ).inv.step_comm h1 (ltt h2 hεδ) })
private theorem spihInvAt_comp_bridge {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    spihInvAt ih (ltt hεδ hδγ) hγβ ≫ spihBridge ih hεδ (ltt hδγ hγβ) =
      (spihIso ih hδγ hγβ).inv.app ε hεδ :=
  stepCocone_hom_ext _ _ ((ih γ hγβ).2 (lti (ltt hεδ hδγ)))
    (fun hζε ↦ by
      rw [← Category.assoc, spihInvAt_step ih hζε (ltt hεδ hδγ) hγβ, Category.assoc,
        spihBridge_step ih hζε hεδ (ltt hδγ hγβ), ← Category.assoc, ← F.map_comp,
        spihIso_inv_hom_app ih hζε hεδ hδγ hγβ]
      exact ((spihIso ih hδγ hγβ).inv.step_comm hζε hεδ).symm)
    (fun hηζ hζε ↦ by
      have hdc := ((spihIso ih hδγ hγβ).inv.diagStep_comm hηζ hζε hεδ).symm
      simp only [diagStep_restrict] at hdc
      rw [← Category.assoc, spihInvAt_diagStep ih hηζ hζε (ltt hεδ hδγ) hγβ, Category.assoc,
        spihBridge_diagStep ih hηζ hζε hεδ (ltt hδγ hγβ), ← Category.assoc, ← G.map_comp,
        spihIso_inv_hom_app ih (ltt hηζ hζε) hεδ hδγ hγβ, hdc])
private theorem spihInvAt_nat {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ).1.map (le_of_lt hεδ) (lti hδγ) ≫ spihInvAt ih hδγ hγβ =
      spihInvAt ih (ltt hεδ hδγ) hγβ ≫ spihMapPre ih (le_of_lt hεδ) (ltt hδγ hγβ) :=
  stepCocone_hom_ext _ _ ((ih γ hγβ).2 (lti (ltt hεδ hδγ)))
    (fun hζε ↦ by rw [← Category.assoc, (ih γ hγβ).1.step_comp hζε hεδ (lti hδγ),
      spihInvAt_step ih (ltt hζε hεδ) hδγ hγβ, ← Category.assoc,
      spihInvAt_step ih hζε (ltt hεδ hδγ) hγβ, Category.assoc,
      spihMapPre_eq ih hεδ (ltt hδγ hγβ), ← Category.assoc ((ih _ _).1.step hζε _),
      spihBridge_step ih hζε hεδ (ltt hδγ hγβ), Category.assoc,
      (ih _ _).1.step_comp hζε hεδ (lts δ), ← Category.assoc, ← F.map_comp,
      spihIso_inv_hom_app ih hζε hεδ hδγ hγβ])
    (fun hηζ hζε ↦ by rw [← Category.assoc, (ih γ hγβ).1.diagStep_comp hηζ hζε hεδ (lti hδγ),
      spihInvAt_diagStep ih hηζ (ltt hζε hεδ) hδγ hγβ, ← Category.assoc,
      spihInvAt_diagStep ih hηζ hζε (ltt hεδ hδγ) hγβ, Category.assoc,
      spihMapPre_eq ih hεδ (ltt hδγ hγβ), ← Category.assoc ((ih _ _).1.diagStep _ _ _),
      spihBridge_diagStep ih hηζ hζε hεδ (ltt hδγ hγβ), Category.assoc,
      (ih _ _).1.diagStep_comp hηζ hζε hεδ (lts δ), ← Category.assoc, ← G.map_comp,
      spihIso_inv_hom_app ih (ltt hηζ hζε) hεδ hδγ hγβ])
omit η σ β ih in
private lemma tau_nat_assoc {X Y Z : C} (f : X ⟶ Y) (g : F.obj Y ⟶ Z) :
    G.map f ≫ τ.app Y ≫ g = τ.app X ≫ F.map f ≫ g := by
  rw [← Category.assoc, tau_nat, Category.assoc]
omit η τ β ih in
private lemma sigma_nat_assoc {X Y Z : C} (f : X ⟶ Y) (g : F.obj (F.obj Y) ⟶ Z) :
    G.map f ≫ σ.app Y ≫ g = σ.app X ≫ F.map (F.map f) ≫ g := by
  rw [← Category.assoc, sigma_nat, Category.assoc]

omit F G η σ τ β ih in
private noncomputable def natIsoOfShapeS {γ : Ord.{w}} (D₁ D₂ : ShapeS γ ⥤ C)
    (app : ∀ s : ShapeS γ, D₁.obj s ≅ D₂.obj s)
    (hSZ : ∀ {ε δ : Ord.Downset γ} (hxy : ε.1 < δ.1),
      D₁.map (ShapeS.singleHomZero hxy δ.2) ≫ (app (ShapeS.mkSingle δ.1 δ.2)).hom =
        (app (ShapeS.mkSingle ε.1 ε.2)).hom ≫ D₂.map (ShapeS.singleHomZero hxy δ.2))
    (hSO : ∀ {ε δ : Ord.Downset γ} (hxy : ε.1 < δ.1),
      D₁.map (ShapeS.singleHomOne hxy δ.2) ≫ (app (ShapeS.mkSingle δ.1 δ.2)).hom =
        (app (ShapeS.mkSingle ε.1 ε.2)).hom ≫ D₂.map (ShapeS.singleHomOne hxy δ.2))
    (hPZ : ∀ {p : Pair γ} {δ : Ord.Downset γ} (hxy : p.1.2.1 ≤ δ.1),
      D₁.map (ShapeS.pairHomZero p.2 hxy δ.2) ≫ (app (ShapeS.mkSingle δ.1 δ.2)).hom =
        (app (ShapeS.mkPair p.1.1.1 p.1.2.1 p.2 p.1.2.2)).hom ≫
          D₂.map (ShapeS.pairHomZero p.2 hxy δ.2))
    (hPO : ∀ {p : Pair γ} {δ : Ord.Downset γ} (hxy : p.1.2.1 ≤ δ.1),
      D₁.map (ShapeS.pairHomOne p.2 hxy δ.2) ≫ (app (ShapeS.mkSingle δ.1 δ.2)).hom =
        (app (ShapeS.mkPair p.1.1.1 p.1.2.1 p.2 p.1.2.2)).hom ≫
          D₂.map (ShapeS.pairHomOne p.2 hxy δ.2)) : D₁ ≅ D₂ :=
  NatIso.ofComponents app (naturality := fun {x y} f ↦ by
    rcases x with ⟨ε | p⟩ <;> rcases y with ⟨δ | q⟩
    · by_cases hxy : ε.1 < δ.1
      · rcases f with ⟨⟨_ | _⟩, _⟩; exacts [hSZ hxy, hSO hxy]
      · cases (ShapeS.eq_of_not_isNonId f hxy : (⟨Sum.inl ε⟩ : ShapeS γ) = ⟨Sum.inl δ⟩)
        rw [ShapeS.hom_self_eq_id f, Functor.map_id, Functor.map_id,
          Category.id_comp, Category.comp_id]
    · cases (ShapeS.eq_of_not_isNonId f id : (⟨Sum.inl ε⟩ : ShapeS γ) = ⟨Sum.inr q⟩)
    · by_cases hxy : p.1.2.1 ≤ δ.1
      · rcases f with ⟨⟨_ | _⟩, _⟩; exacts [hPZ hxy, hPO hxy]
      · cases (ShapeS.eq_of_not_isNonId f hxy : (⟨Sum.inr p⟩ : ShapeS γ) = ⟨Sum.inl δ⟩)
    · cases (ShapeS.eq_of_not_isNonId f id : (⟨Sum.inr p⟩ : ShapeS γ) = ⟨Sum.inr q⟩)
      rw [ShapeS.hom_self_eq_id f, Functor.map_id, Functor.map_id,
        Category.id_comp, Category.comp_id])

private theorem spihIso_inv_app_eq_invAt {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ)
    (hγβ : γ < β) : (spihIso ih hδγ hγβ).inv.app ε hεδ =
      spihInvAt ih (ltt hεδ hδγ) hγβ ≫ spihBridge ih hεδ (ltt hδγ hγβ) := by
  have hinv := spihIso_hom_inv ih hεδ hδγ hγβ
  calc (spihIso ih hδγ hγβ).inv.app ε hεδ
      = (spihInvAt ih (ltt hεδ hδγ) hγβ ≫ spihBridge ih (ltt hεδ hδγ) hγβ) ≫
          (spihIso ih hδγ hγβ).inv.app ε hεδ := by rw [spihInvAt_bridge, Category.id_comp]
    _ = spihInvAt ih (ltt hεδ hδγ) hγβ ≫
          (spihBridge ih hεδ (ltt hδγ hγβ) ≫ (spihIso ih hδγ hγβ).hom.app ε hεδ) ≫
          (spihIso ih hδγ hγβ).inv.app ε hεδ := by rw [spihBridge_comp, Category.assoc]
    _ = spihInvAt ih (ltt hεδ hδγ) hγβ ≫ spihBridge ih hεδ (ltt hδγ hγβ) := by
          rw [Category.assoc, hinv, Category.comp_id]

variable [HasColimitsOfSize.{w, w} C]
attribute [local instance] SmallShapeS.hasColimitsOfShape_shapeS

private noncomputable abbrev spihColimit : C := colimit (spihDiag ih)
private noncomputable def spihStepTo {γ : Ord.{w}} (hγβ : γ < β) :
    F.obj (spihObj ih hγβ) ⟶ spihColimit ih := colimit.ι (spihDiag ih) (ShapeS.mkSingle γ hγβ)
private noncomputable def spihDiagStepTo {δ δ' : Ord.{w}} (hδδ' : δ < δ') (hδ'β : δ' < β) :
    G.obj (spihObj ih (ltt hδδ' hδ'β)) ⟶ spihColimit ih :=
  colimit.ι (spihDiag ih) (ShapeS.mkPair δ δ' hδδ' hδ'β)
private theorem spihStepTo_nat_zero {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (spihStepPre ih hδγ hγβ ≫ η.app (spihObj ih hγβ)) ≫ spihStepTo ih hγβ =
      spihStepTo ih (ltt hδγ hγβ) := by
  rw [← (spihChain ih).stepDiagramMap_singleZero le_rfl hδγ hγβ]
  exact colimit.w (spihDiag ih) (ShapeS.singleHomZero hδγ hγβ)
private theorem spihStepTo_nat_one {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    F.map (spihMapPre ih (le_of_lt hδγ) hγβ) ≫ spihStepTo ih hγβ = spihStepTo ih (ltt hδγ hγβ) := by
  rw [← (spihChain ih).stepDiagramMap_singleOne le_rfl hδγ hγβ]
  exact colimit.w (spihDiag ih) (ShapeS.singleHomOne hδγ hγβ)
private theorem spihPairTo_nat_zero {δ δ' γ : Ord.{w}} (hδδ' : δ < δ') (hδ'γ : δ' ≤ γ)
    (hγβ : γ < β) : (τ.app (spihObj ih (ltt hδδ' (llt hδ'γ hγβ))) ≫
      spihStepPre ih (ltl hδδ' hδ'γ) hγβ ≫ η.app (spihObj ih hγβ)) ≫
      spihStepTo ih hγβ = spihDiagStepTo ih hδδ' (llt hδ'γ hγβ) := by
  rw [← (spihChain ih).stepDiagramMap_pairZero le_rfl hδδ' hδ'γ hγβ]
  exact colimit.w (spihDiag ih) (ShapeS.pairHomZero hδδ' hδ'γ hγβ)
private theorem spihPairTo_nat_one {δ δ' γ : Ord.{w}} (hδδ' : δ < δ') (hδ'γ : δ' ≤ γ)
    (hγβ : γ < β) : (σ.app (spihObj ih (ltt hδδ' (llt hδ'γ hγβ))) ≫
      F.map (spihStepPre ih (ltl hδδ' hδ'γ) hγβ)) ≫
      spihStepTo ih hγβ = spihDiagStepTo ih hδδ' (llt hδ'γ hγβ) := by
  rw [← (spihChain ih).stepDiagramMap_pairOne le_rfl hδδ' hδ'γ hγβ]
  exact colimit.w (spihDiag ih) (ShapeS.pairHomOne hδδ' hδ'γ hγβ)
private noncomputable def spihMapTo {γ : Ord.{w}} (hγβ : γ < β) :
    spihObj ih hγβ ⟶ spihColimit ih := η.app (spihObj ih hγβ) ≫ spihStepTo ih hγβ
private theorem spihMapTo_step {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    spihStepPre ih hδγ hγβ ≫ spihMapTo ih hγβ = spihStepTo ih (ltt hδγ hγβ) :=
  (Category.assoc _ _ _).symm.trans (spihStepTo_nat_zero ih hδγ hγβ)

private noncomputable abbrev spExtendObj (γ : Ord.{w}) (hγ : γ < Ord.succ β) : C :=
  if h : γ = β then spihColimit ih else spihObj ih (ltne hγ h)
private lemma spExtendObj_eq {γ : Ord.{w}} (hγ : γ < Ord.succ β) (h : γ = β) :
    spExtendObj ih γ hγ = spihColimit ih := dite_eq_left h
private lemma spExtendObj_ne {γ : Ord.{w}} (hγ : γ < Ord.succ β) (h : γ ≠ β) :
    spExtendObj ih γ hγ = spihObj ih (ltne hγ h) := dite_eq_right h

private noncomputable def spExtendMap {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β) :
    spExtendObj ih δ (llt hδγ hγ) ⟶ spExtendObj ih γ hγ := if hγeq : γ = β then
    if hδeq : δ = β then eqToHom (by rw [spExtendObj_eq ih _ hδeq, spExtendObj_eq ih _ hγeq])
    else eqToHom (spExtendObj_ne ih _ hδeq) ≫ spihMapTo ih (ltne (llt hδγ hγ) hδeq) ≫
      eqToHom (spExtendObj_eq ih _ hγeq).symm
  else let hγlt : γ < β := ltne hγ hγeq
    eqToHom (spExtendObj_ne ih _ (ne_of_lt (llt hδγ hγlt))) ≫ spihMapPre ih hδγ hγlt ≫
      eqToHom (spExtendObj_ne ih _ hγeq).symm
private lemma spExtendMap_eq_eq {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β)
    (hδeq : δ = β) (hγeq : γ = β) : spExtendMap ih hδγ hγ =
    eqToHom (by rw [spExtendObj_eq ih _ hδeq, spExtendObj_eq ih _ hγeq]) := by
  dsimp [spExtendMap]; rw [dite_eq_left hγeq, dite_eq_left hδeq]
private lemma spExtendMap_ne_eq {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β)
    (hδeq : δ ≠ β) (hγeq : γ = β) : spExtendMap ih hδγ hγ = eqToHom (spExtendObj_ne ih _ hδeq) ≫
      spihMapTo ih (ltne (llt hδγ hγ) hδeq) ≫ eqToHom (spExtendObj_eq ih _ hγeq).symm := by
  dsimp [spExtendMap]; rw [dite_eq_left hγeq, dite_eq_right hδeq]
private lemma spExtendMap_ne_ne {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β)
    (hγeq : γ ≠ β) : spExtendMap ih hδγ hγ =
    eqToHom (spExtendObj_ne ih _ (ne_of_lt (llt hδγ (ltne hγ hγeq)))) ≫
      spihMapPre ih hδγ (ltne hγ hγeq) ≫ eqToHom (spExtendObj_ne ih _ hγeq).symm := by
  dsimp [spExtendMap]; rw [dite_eq_right hγeq]
private lemma spExtendMap_id (γ : Ord.{w}) (hγ : γ < Ord.succ β) :
    spExtendMap ih (le_refl γ) hγ = 𝟙 (spExtendObj ih γ hγ) := by
  by_cases hγeq : γ = β; · rw [spExtendMap_eq_eq ih (le_refl γ) hγ hγeq hγeq, eqToHom_refl]
  · rw [spExtendMap_ne_ne ih (le_refl γ) hγ hγeq, spihMapPre_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
private noncomputable def spExtendStep {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β) :
    F.obj (spExtendObj ih δ (ltt hδγ hγ)) ⟶ spExtendObj ih γ hγ := if hγeq : γ = β then
    let hδlt : δ < β := hγeq ▸ hδγ
    eqToHom (congrArg F.obj (spExtendObj_ne ih _ (ne_of_lt hδlt))) ≫
      spihStepTo ih hδlt ≫ eqToHom (spExtendObj_eq ih _ hγeq).symm
  else let hγlt : γ < β := ltne hγ hγeq
    eqToHom (congrArg F.obj (spExtendObj_ne ih _ (ne_of_lt (ltt hδγ hγlt)))) ≫
      spihStepPre ih hδγ hγlt ≫ eqToHom (spExtendObj_ne ih _ hγeq).symm
private lemma spExtendStep_eq {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β)
    (hγeq : γ = β) : spExtendStep ih hδγ hγ =
    eqToHom (congrArg F.obj (spExtendObj_ne ih _ (ne_of_lt (hγeq ▸ hδγ)))) ≫
      spihStepTo ih (hγeq ▸ hδγ) ≫ eqToHom (spExtendObj_eq ih _ hγeq).symm := by
  dsimp [spExtendStep]; rw [dite_eq_left hγeq]
private lemma spExtendStep_ne {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β)
    (hγeq : γ ≠ β) : spExtendStep ih hδγ hγ =
    eqToHom (congrArg F.obj (spExtendObj_ne ih _ (ne_of_lt (ltt hδγ (ltne hγ hγeq))))) ≫
      spihStepPre ih hδγ (ltne hγ hγeq) ≫ eqToHom (spExtendObj_ne ih _ hγeq).symm := by
  dsimp [spExtendStep]; rw [dite_eq_right hγeq]
private lemma spExtendStep_natural {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ)
    (hγ : γ < Ord.succ β) :
    F.map (spExtendMap ih (le_of_lt hεδ) (ltt hδγ hγ)) ≫ spExtendStep ih hδγ hγ =
      spExtendStep ih (ltt hεδ hδγ) hγ := by
  by_cases hγeq : γ = β
  · have hδlt : δ < β := hγeq ▸ hδγ
    rw [spExtendMap_ne_ne ih _ _ (ne_of_lt hδlt), spExtendStep_eq ih _ _ hγeq,
      spExtendStep_eq ih _ _ hγeq]
    simp only [F.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]; congr 1; rw [← Category.assoc, spihStepTo_nat_one ih hεδ hδlt]
  · have hγlt : γ < β := ltne hγ hγeq
    rw [spExtendMap_ne_ne ih _ _ (ne_of_lt (ltt hδγ hγlt)), spExtendStep_ne ih _ _ hγeq,
      spExtendStep_ne ih _ _ hγeq]
    simp only [F.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]; congr 1; rw [← Category.assoc, spihStepPre_nat ih hεδ hδγ hγlt]
private lemma spExtendStep_comp {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ)
    (hγ : γ < Ord.succ β) :
    spExtendStep ih hεδ (ltt hδγ hγ) ≫ spExtendMap ih (le_of_lt hδγ) hγ =
      spExtendStep ih (ltt hεδ hδγ) hγ := by
  by_cases hγeq : γ = β
  · have hδlt : δ < β := hγeq ▸ hδγ
    rw [spExtendStep_ne ih _ _ (ne_of_lt hδlt), spExtendMap_ne_eq ih _ _ (ne_of_lt hδlt) hγeq,
      spExtendStep_eq ih _ _ hγeq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1; rw [← Category.assoc]; congr 1; exact spihMapTo_step ih hεδ hδlt
  · have hγlt : γ < β := ltne hγ hγeq
    rw [spExtendStep_ne ih _ _ (ne_of_lt (ltt hδγ hγlt)), spExtendMap_ne_ne ih _ _ hγeq,
      spExtendStep_ne ih _ _ hγeq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1; rw [← Category.assoc, spihStepPre_comp ih hεδ hδγ hγlt]
private lemma spExtend_pointed {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β) :
    η.app (spExtendObj ih δ (ltt hδγ hγ)) ≫ spExtendStep ih hδγ hγ =
      spExtendMap ih (le_of_lt hδγ) hγ := by
  by_cases hγeq : γ = β
  · have hδlt : δ < β := hγeq ▸ hδγ
    rw [spExtendStep_eq ih hδγ hγ hγeq, spExtendMap_ne_eq ih (le_of_lt hδγ) hγ (ne_of_lt hδlt) hγeq,
      ← Category.assoc, ← eqToHom_map F (spExtendObj_ne ih _ (ne_of_lt hδlt)),
      ← eta_nat η (eqToHom (spExtendObj_ne ih _ (ne_of_lt hδlt)))]
    dsimp [spihMapTo]; simp only [Category.assoc]
  · have hγlt : γ < β := ltne hγ hγeq; have hδlt : δ < β := ltt hδγ hγlt
    rw [spExtendStep_ne ih hδγ hγ hγeq, spExtendMap_ne_ne ih (le_of_lt hδγ) hγ hγeq,
      ← Category.assoc, ← eqToHom_map F (spExtendObj_ne ih _ (ne_of_lt hδlt)),
      ← eta_nat η (eqToHom (spExtendObj_ne ih _ (ne_of_lt hδlt)))]
    simp only [Category.assoc]; congr 1; rw [← Category.assoc, spihStepPre_pointed ih hδγ hγlt]
private lemma spExtend_special {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ)
    (hγ : γ < Ord.succ β) : σ.app (spExtendObj ih ε (lt3 hεδ hδγ hγ)) ≫
      F.map (spExtendStep ih hεδ (ltt hδγ hγ)) ≫ spExtendStep ih hδγ hγ =
      τ.app (spExtendObj ih ε (lt3 hεδ hδγ hγ)) ≫ spExtendStep ih (ltt hεδ hδγ) hγ := by
  by_cases hγeq : γ = β
  · have hδlt : δ < β := hγeq ▸ hδγ; have hεlt : ε < β := ltt hεδ hδlt
    rw [spExtendStep_ne ih hεδ _ (ne_of_lt hδlt), spExtendStep_eq ih hδγ hγ hγeq,
      spExtendStep_eq ih (ltt hεδ hδγ) hγ hγeq, F.map_comp, F.map_comp,
      ← eqToHom_map F (spExtendObj_ne ih _ (ne_of_lt hεlt)), Category.assoc,
      ← Category.assoc (σ.app _), ← sigma_nat σ (eqToHom (spExtendObj_ne ih _ (ne_of_lt hεlt))),
      ← Category.assoc (τ.app _), ← tau_nat τ (eqToHom (spExtendObj_ne ih _ (ne_of_lt hεlt)))]
    simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (F.map _), ← Category.assoc (σ.app _), ← Category.assoc (τ.app _),
      ← Category.assoc (σ.app _), spihPairTo_nat_one ih hεδ le_rfl hδlt,
      ← spihStepTo_nat_zero ih hεδ hδlt, ← Category.assoc (τ.app _),
      spihPairTo_nat_zero ih hεδ le_rfl hδlt]
  · have hγlt : γ < β := ltne hγ hγeq; have hεlt : ε < β := lt3 hεδ hδγ hγlt
    rw [spExtendStep_ne ih hεδ _ (ne_of_lt (ltt hδγ hγlt)), spExtendStep_ne ih hδγ hγ hγeq,
      spExtendStep_ne ih (ltt hεδ hδγ) hγ hγeq, F.map_comp, F.map_comp,
      ← eqToHom_map F (spExtendObj_ne ih _ (ne_of_lt hεlt)), Category.assoc,
      ← Category.assoc (σ.app _), ← sigma_nat σ (eqToHom (spExtendObj_ne ih _ (ne_of_lt hεlt))),
      ← Category.assoc (τ.app _), ← tau_nat τ (eqToHom (spExtendObj_ne ih _ (ne_of_lt hεlt)))]
    simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (F.map _), ← Category.assoc (σ.app _), ← Category.assoc (τ.app _),
      spihStepPre_special ih hεδ hδγ hγlt]
private noncomputable abbrev spExtendChainSucc : SpecialAlgebraicChain F G η σ τ (Ord.succ β) where
  obj := spExtendObj ih; map := spExtendMap ih; map_id := spExtendMap_id ih
  map_comp hδγ hγβ hβ := PointedAlgebraicChain.map_comp_of_step
    (spExtendMap_id ih) (spExtendStep_comp ih) (spExtend_pointed ih) hδγ hγβ hβ
  step := spExtendStep ih; step_natural := spExtendStep_natural ih
  step_comp := spExtendStep_comp ih; pointed := spExtend_pointed ih; special := spExtend_special ih
private noncomputable def spExtendDiagIsoLt {γ : Ord.{w}} (hγlt : γ < β) (hγs : γ < Ord.succ β) :
    (ih γ hγlt).1.stepDiagram (les γ) ≅ (spExtendChainSucc ih).stepDiagram (le_of_lt hγs) :=
  let hObjEq (δ : Ord.Downset γ) :
      spihObj ih (ltt δ.2 hγlt) = spExtendObj ih δ.1 (ltl δ.2 (le_of_lt hγs)) :=
    (spExtendObj_ne ih (ltl δ.2 (le_of_lt hγs)) (ne_of_lt (ltt δ.2 hγlt))).symm
  let compIso (δ : Ord.Downset γ) : (ih γ hγlt).1.obj δ.1 (lti δ.2) ≅
      spExtendObj ih δ.1 (ltl δ.2 (le_of_lt hγs)) :=
    { hom := spihInvAt ih δ.2 hγlt, inv := spihBridge ih δ.2 hγlt,
      hom_inv_id := spihInvAt_bridge ih δ.2 hγlt,
      inv_hom_id := spihBridge_invAt ih δ.2 hγlt } ≪≫ eqToIso (hObjEq δ)
  natIsoOfShapeS ((ih γ hγlt).1.stepDiagram (les γ))
    ((spExtendChainSucc ih).stepDiagram (le_of_lt hγs))
    (fun | ⟨Sum.inl δ⟩ => F.mapIso (compIso δ) | ⟨Sum.inr p⟩ => G.mapIso (compIso p.1.1))
    (fun {ε δ} hxy ↦ by
      dsimp only [stepDiagram, Functor.mapIso_hom, compIso, Iso.trans_hom, eqToIso.hom]
      rw [stepDiagramMap_singleZero, stepDiagramMap_singleZero,
        show (spExtendChainSucc ih).step _ _ = spExtendStep ih _ _ from rfl,
        spExtendStep_ne ih hxy _ (ne_of_lt (ltt δ.2 hγlt)), F.map_comp, F.map_comp]
      simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (η.app _), ← eta_nat η (spihInvAt ih δ.2 hγlt),
        Category.assoc (spihInvAt _ _ _)]
      erw [← Category.assoc _ (spihInvAt ih δ.2 hγlt), spihInvAt_step ih hxy _ hγlt]
      rw [Category.assoc, eta_nat η (eqToHom _), eqToHom_map, spihIso_inv_app_eq_invAt, F.map_comp]
      dsimp [spihStepPre]; simp only [Category.assoc])
    (fun {ε δ} hxy ↦ by
      dsimp only [stepDiagram, Functor.mapIso_hom, compIso, Iso.trans_hom, eqToIso.hom]
      rw [stepDiagramMap_singleOne, stepDiagramMap_singleOne,
        show (spExtendChainSucc ih).map _ _ = spExtendMap ih _ _ from rfl,
        spExtendMap_ne_ne ih (le_of_lt hxy) _ (ne_of_lt (ltt δ.2 hγlt)),
        F.map_comp, F.map_comp, F.map_comp, F.map_comp]
      simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (F.map ((ih γ hγlt).1.map _ _)), ← F.map_comp,
        spihInvAt_nat ih hxy δ.2 hγlt, F.map_comp, Category.assoc])
    (fun {p δ} hxy ↦ by
      dsimp only [stepDiagram, Functor.mapIso_hom, compIso, Iso.trans_hom, eqToIso.hom]
      rw [stepDiagramMap_pairZero, stepDiagramMap_pairZero,
        show (spExtendChainSucc ih).step _ _ = spExtendStep ih _ _ from rfl,
        spExtendStep_ne ih (ltl p.2 hxy) _ (ne_of_lt (ltt δ.2 hγlt)), G.map_comp, F.map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (G.map (eqToHom _)), tau_nat τ (eqToHom _),
        ← Category.assoc (G.map _), ← Category.assoc (G.map _), tau_nat τ (spihInvAt _ _ _)]
      simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (η.app _), ← eta_nat η (spihInvAt ih δ.2 hγlt),
        Category.assoc (spihInvAt _ _ _)]
      erw [← Category.assoc _ (spihInvAt ih δ.2 hγlt), spihInvAt_step ih (ltl p.2 hxy) _ hγlt]
      rw [Category.assoc, eta_nat η (eqToHom _), eqToHom_map, spihIso_inv_app_eq_invAt, F.map_comp]
      dsimp [spihStepPre]; simp only [Category.assoc])
    (fun {p δ} hxy ↦ by
      dsimp only [stepDiagram, Functor.mapIso_hom, compIso, Iso.trans_hom, eqToIso.hom]
      rw [stepDiagramMap_pairOne, stepDiagramMap_pairOne,
        show (spExtendChainSucc ih).step _ _ = spExtendStep ih _ _ from rfl,
        spExtendStep_ne ih (ltl p.2 hxy) _ (ne_of_lt (ltt δ.2 hγlt)),
        G.map_comp, F.map_comp, F.map_comp, F.map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (G.map (eqToHom _)), sigma_nat σ (eqToHom _),
        ← Category.assoc (G.map _), ← Category.assoc (G.map _), sigma_nat σ (spihInvAt _ _ _)]
      simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (F.map _), ← F.map_comp]; erw [spihInvAt_step ih (ltl p.2 hxy) _ hγlt]
      rw [F.map_comp, Category.assoc, spihIso_inv_app_eq_invAt, F.map_comp, F.map_comp]
      dsimp [spihStepPre]; rw [F.map_comp]; simp only [Category.assoc])
end WithIH
variable [HasColimitsOfSize.{w, w} C]
attribute [local instance] SmallShapeS.hasColimitsOfShape_shapeS
private noncomputable def spExtendDiagIsoTop {γ : Ord.{w}} (ih : SpecialChainIH F G η σ τ γ)
    (hγs : γ < Ord.succ γ) : spihDiag ih ≅ (spExtendChainSucc ih).stepDiagram (le_of_lt hγs) :=
  let hObjEq (δ : Ord.Downset γ) :
      spihObj ih δ.2 = spExtendObj ih δ.1 (ltl δ.2 (le_of_lt hγs)) :=
    (spExtendObj_ne ih (ltl δ.2 (le_of_lt hγs)) (ne_of_lt δ.2)).symm
  natIsoOfShapeS (spihDiag ih) ((spExtendChainSucc ih).stepDiagram (le_of_lt hγs))
    (fun | ⟨Sum.inl δ⟩ => F.mapIso (eqToIso (hObjEq δ))
         | ⟨Sum.inr p⟩ => G.mapIso (eqToIso (hObjEq p.1.1)))
    (fun {ε δ} hxy ↦ by
      dsimp only [stepDiagram, spihDiag, Functor.mapIso_hom, eqToIso.hom]
      rw [stepDiagramMap_singleZero, stepDiagramMap_singleZero,
        show (spExtendChainSucc ih).step _ _ = spExtendStep ih _ _ from rfl,
        spExtendStep_ne ih hxy _ (ne_of_lt δ.2)]
      simp only [Category.assoc, eqToHom_map, eta_nat, F.map_comp]
      rw [← Category.assoc (eqToHom _), eta_nat η (eqToHom _)]
      simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
    (fun {ε δ} hxy ↦ by
      dsimp only [stepDiagram, spihDiag, Functor.mapIso_hom, eqToIso.hom]
      rw [stepDiagramMap_singleOne, stepDiagramMap_singleOne,
        show (spExtendChainSucc ih).map _ _ = spExtendMap ih _ _ from rfl,
        spExtendMap_ne_ne ih (le_of_lt hxy) _ (ne_of_lt δ.2), F.map_comp, F.map_comp]
      simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
    (fun {p δ} hxy ↦ by
      dsimp only [stepDiagram, spihDiag, Functor.mapIso_hom, eqToIso.hom]
      rw [stepDiagramMap_pairZero, stepDiagramMap_pairZero,
        show (spExtendChainSucc ih).step _ _ = spExtendStep ih _ _ from rfl,
        spExtendStep_ne ih (ltl p.2 hxy) _ (ne_of_lt δ.2), tau_nat_assoc]
      simp only [Category.assoc, eqToHom_map, eta_nat, F.map_comp]
      rw [← Category.assoc (eqToHom _), eta_nat η (eqToHom _)]
      simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
    (fun {p δ} hxy ↦ by
      dsimp only [stepDiagram, spihDiag, Functor.mapIso_hom, eqToIso.hom]
      rw [stepDiagramMap_pairOne, stepDiagramMap_pairOne,
        show (spExtendChainSucc ih).step _ _ = spExtendStep ih _ _ from rfl,
        spExtendStep_ne ih (ltl p.2 hxy) _ (ne_of_lt δ.2), F.map_comp, F.map_comp, sigma_nat_assoc]
      simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
private theorem spExtendChainSucc_isSpecialProgressiveIteration (β : Ord.{w})
    (ih : SpecialChainIH F G η σ τ β) : (spExtendChainSucc ih).IsSpecialProgressiveIteration := by
  intro γ hγs; by_cases hγeq : γ = β
  · subst hγeq; let diagIso := spExtendDiagIsoTop ih hγs
    refine ⟨(IsColimit.equivOfNatIsoOfIso diagIso _ _ (Cocone.ext
      (eqToIso (by dsimp [Cocone.precompose]; exact (spExtendObj_eq ih hγs rfl).symm))
      (fun s ↦ by {
        rcases s with ⟨δ | p⟩
        · dsimp [Cocone.precompose, diagIso, spExtendDiagIsoTop, natIsoOfShapeS, stepCocone,
            stepDiagramObj, spihDiag]
          rw [spExtendStep_eq ih δ.2 hγs rfl, eqToHom_map F]; exact (Category.assoc _ _ _).trans rfl
        · dsimp [Cocone.precompose, diagIso, spExtendDiagIsoTop, natIsoOfShapeS, stepCocone,
            stepDiagramObj, diagStep, spihDiag]
          change (G.map (eqToHom _) ≫ spihDiagStepTo ih p.2 p.1.2.2) ≫ eqToHom _ = _
          rw [Category.assoc, ← spihPairTo_nat_zero ih p.2 le_rfl p.1.2.2,
            ← Category.assoc (G.map _), ← Category.assoc (G.map _), ← Category.assoc (G.map _),
            tau_nat τ (eqToHom _)]
          simp only [Category.assoc]
          rw [← Category.assoc (spihStepPre _ _ _), ← Category.assoc _ (spihStepTo _ _),
            spihStepTo_nat_zero ih p.2 p.1.2.2,
            spExtendStep_eq ih (ltt p.2 p.1.2.2) hγs rfl, eqToHom_map F] })))
      (colimit.isColimit (spihDiag ih))⟩
  · have hγlt : γ < β := ltne hγs hγeq; obtain ⟨hc⟩ := (ih γ hγlt).2 (lts γ)
    let diagIso := spExtendDiagIsoLt ih hγlt hγs
    refine ⟨(IsColimit.equivOfNatIsoOfIso diagIso _ _ (Cocone.ext
      (eqToIso (by dsimp [Cocone.precompose]; exact (spExtendObj_ne ih hγs hγeq).symm))
      (fun s ↦ by {
        rcases s with ⟨δ | p⟩
        · let hObjEq := spExtendObj_ne ih (ltl δ.2 (le_of_lt hγs)) (ne_of_lt (ltt δ.2 hγlt))
          dsimp [Cocone.precompose, diagIso, spExtendDiagIsoLt, natIsoOfShapeS, stepCocone,
            stepDiagramObj]
          change (F.map (eqToHom hObjEq ≫ spihBridge ih δ.2 hγlt) ≫
            (ih γ hγlt).1.step δ.2 _) ≫ eqToHom (spExtendObj_ne ih hγs hγeq).symm = _
          rw [spExtendStep_ne ih δ.2 hγs hγeq, F.map_comp, eqToHom_map]
          dsimp [spihStepPre]; simp only [Category.assoc]
        · let hObjEq := spExtendObj_ne ih (ltl p.1.1.2 (le_of_lt hγs)) (ne_of_lt (ltt p.1.1.2 hγlt))
          dsimp [Cocone.precompose, diagIso, spExtendDiagIsoLt, natIsoOfShapeS, stepCocone,
            stepDiagramObj, diagStep]
          change (G.map (eqToHom hObjEq ≫ spihBridge ih p.1.1.2 hγlt) ≫
            τ.app ((ih γ hγlt).1.obj p.1.1.1 (lti p.1.1.2)) ≫
            (ih γ hγlt).1.step (ltt p.2 p.1.2.2) _) ≫ eqToHom (spExtendObj_ne ih hγs hγeq).symm = _
          rw [spExtendStep_ne ih (ltt p.2 p.1.2.2) hγs hγeq,
            G.map_comp (eqToHom hObjEq) (spihBridge ih p.1.1.2 hγlt),
            Category.assoc (G.map (eqToHom hObjEq)),
            ← Category.assoc (G.map (spihBridge ih p.1.1.2 hγlt)),
            tau_nat τ (spihBridge ih p.1.1.2 hγlt)]
          simp only [Category.assoc]
          rw [← Category.assoc (G.map (eqToHom hObjEq)), tau_nat τ (eqToHom hObjEq),
            eqToHom_map F hObjEq]
          dsimp [spihStepPre]; simp only [Category.assoc] }))) hc⟩
end ExistenceHelpers
variable [HasColimitsOfSize.{w, w} C]
private noncomputable def globalSpecialChainSucc (F G : C ⥤ C) (η : 𝟭 C ⟶ F)
    (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) (β : Ord.{w}) :
    { X : SpecialAlgebraicChain F G η σ τ (Ord.succ β) // X.IsSpecialProgressiveIteration } :=
  WellFounded.fix Ord.wellFounded_lt (fun (β : Ord.{w}) (ih : SpecialChainIH F G η σ τ β) ↦
    ⟨spExtendChainSucc ih, spExtendChainSucc_isSpecialProgressiveIteration β ih⟩) β
/-- Canonical special progressive iteration of `(F, G, η, σ, τ)` over any constructive ordinal
`α : Ord.{w}` (Proposition ). -/
noncomputable def globalSpecialProgressiveChain (F G : C ⥤ C) (η : 𝟭 C ⟶ F)
    (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) (α : Ord.{w}) : SpecialAlgebraicChain F G η σ τ α :=
  (globalSpecialChainSucc F G η σ τ α).1.restrict (les α)
theorem isSpecialProgressiveIteration_globalSpecialProgressiveChain (F G : C ⥤ C)
    (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) (α : Ord.{w}) :
    (globalSpecialProgressiveChain F G η σ τ α).IsSpecialProgressiveIteration :=
  SpecialAlgebraicChain.IsSpecialProgressiveIteration.restrict
    (X := (globalSpecialChainSucc F G η σ τ α).1) (globalSpecialChainSucc F G η σ τ α).2 (les α)
/-- Proposition : for every ordinal `α`, there exists a special
progressive iteration over `α`, and any two special progressive iterations over `α` are uniquely
isomorphic. -/
theorem existsUnique_specialProgressiveIteration (F G : C ⥤ C) (η : 𝟭 C ⟶ F)
    (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) (α : Ord.{w}) :
    (∃ X : SpecialAlgebraicChain F G η σ τ α, X.IsSpecialProgressiveIteration) ∧
      ∀ {X Y : SpecialAlgebraicChain F G η σ τ α},
        X.IsSpecialProgressiveIteration → Y.IsSpecialProgressiveIteration →
        Nonempty (X ≅ Y) ∧ Subsingleton (X ⟶ Y) := ⟨⟨globalSpecialProgressiveChain F G η σ τ α,
    isSpecialProgressiveIteration_globalSpecialProgressiveChain F G η σ τ α⟩, fun {_ Y} hX hY ↦
      ⟨⟨specialChainIsoOfProgressive hX hY⟩,
        (SpecialAlgebraicChain.isInitial_of_isSpecialProgressiveIteration hX Y).2⟩⟩
end Existence
/-! ### Constructive Initial Algebra Theorem -/
section Convergence
open SpecialAlgebraicChain
attribute [local instance] SmallDownset.hasColimitsOfShape_downset
variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
/-- Theorem : if `λ` is a limit ordinal and both `F` and `G`
preserve colimits of shape `⇓ λ`, then `SpecialAlgebra F G η σ τ` has an initial object. -/
theorem exists_isInitial_specialAlgebra (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam)
    (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F)
    [PreservesColimitsOfShape (Ord.Downset lam) F]
    [PreservesColimitsOfShape (Ord.Downset lam) G] :
    ∃ I : SpecialAlgebra F G η σ τ, Nonempty (IsInitial I) := by
  let X := globalSpecialProgressiveChain F G η σ τ lam
  have hX : X.IsSpecialProgressiveIteration :=
    isSpecialProgressiveIteration_globalSpecialProgressiveChain F G η σ τ lam
  let Iobj : C := colimit X.toFunctor
  let ι {γ : Ord.{w}} (hγ : γ < lam) : X.obj γ hγ ⟶ Iobj := colimit.ι X.toFunctor ⟨γ, hγ⟩
  let colFI := isColimitOfPreserves F (colimit.isColimit X.toFunctor)
  let colGI := isColimitOfPreserves G (colimit.isColimit X.toFunctor)
  let witness (β : Ord.Downset lam) : { α : Ord.{w} // β.1 < α ∧ α < lam } :=
    let hex := hlam β.1 β.2 β.1 β.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).1⟩
  let hLeg (β : Ord.Downset lam) : F.obj (X.obj β.1 β.2) ⟶ Iobj :=
    X.step (witness β).2.1 (witness β).2.2 ≫ ι (witness β).2.2
  have hhLeg_eq : ∀ {β α : Ord.{w}} (hβα : β < α) (hal : α < lam),
      hLeg ⟨β, Ord.lt_trans hβα hal⟩ = X.step hβα hal ≫ ι hal := fun {β α} hβα hal ↦ by
    let w := witness ⟨β, Ord.lt_trans hβα hal⟩
    obtain ⟨α'', ha''l, hwα'', hαα''⟩ := hlam w.1 w.2.2 α hal
    have hw1 := (colimit.w X.toFunctor (homOfLE (le_of_lt hwα'') :
      (⟨w.1, w.2.2⟩ : Ord.Downset lam) ⟶ ⟨α'', ha''l⟩)).symm
    have hw2 := (colimit.w X.toFunctor (homOfLE (le_of_lt hαα'') :
      (⟨α, hal⟩ : Ord.Downset lam) ⟶ ⟨α'', ha''l⟩)).symm
    dsimp [hLeg, ι]; rw [hw1, hw2, ← Category.assoc, ← Category.assoc,
      X.step_comp w.2.1 hwα'' ha''l, X.step_comp hβα hαα'' ha''l]
  let cocFI : Cocone (X.toFunctor ⋙ F) :=
    { pt := Iobj
      ι := { app := hLeg
             naturality := fun {γ β} f ↦ by
               dsimp; rw [Category.comp_id]; rcases (leOfHom f).lt_or_eq with hlt | heq
               · let w := witness β
                 have h1 := hhLeg_eq (Ord.lt_trans hlt w.2.1) w.2.2; dsimp [hLeg] at h1 ⊢
                 rw [← Category.assoc, X.step_natural hlt w.2.1 w.2.2, h1]
               · subst heq; rw [X.map_id, F.map_id, Category.id_comp] } }
  let istr : F.obj Iobj ⟶ Iobj := colFI.desc cocFI
  have histr_sq : ∀ {β α : Ord.{w}} (hβα : β < α) (hal : α < lam),
      F.map (ι (Ord.lt_trans hβα hal)) ≫ istr = X.step hβα hal ≫ ι hal := fun hβα hal ↦ by
    have hfac := colFI.fac cocFI ⟨_, Ord.lt_trans hβα hal⟩; dsimp [cocFI] at hfac
    rw [hfac, hhLeg_eq hβα hal]
  let I : SpecialAlgebra F G η σ τ :=
    { a := Iobj
      str := istr
      unit := colimit.hom_ext fun ⟨γ, hγl⟩ ↦ by
        obtain ⟨α, hal, hγα, _⟩ := hlam γ hγl γ hγl
        rw [Category.comp_id, ← Category.assoc, eta_nat η (ι hγl), Category.assoc, histr_sq hγα hal,
          ← Category.assoc, X.pointed hγα hal]
        exact colimit.w X.toFunctor
          (homOfLE (le_of_lt hγα) : (⟨γ, hγl⟩ : Ord.Downset lam) ⟶ ⟨α, hal⟩)
      special := colGI.hom_ext fun ⟨δ, hδl⟩ ↦ by
        obtain ⟨γ, hγl, hδγ, _⟩ := hlam δ hδl δ hδl
        obtain ⟨β, hβl, hγβ, _⟩ := hlam γ hγl γ hγl; dsimp [Iobj]
        rw [← Category.assoc, ← Category.assoc (G.map _), sigma_nat σ (ι hδl), tau_nat τ (ι hδl),
          Category.assoc, ← Category.assoc (F.map _), ← F.map_comp, histr_sq hδγ hγl,
          F.map_comp, Category.assoc, histr_sq hγβ hβl, X.special_assoc hδγ hγβ hβl,
          Category.assoc, histr_sq (Ord.lt_trans hδγ hγβ) hβl] }
  let descOf (Y : SpecialAlgebra F G η σ τ) : I ⟶ Y :=
    let φ : X ⟶ constChain F G η σ τ lam Y :=
      (isInitial_of_isSpecialProgressiveIteration hX (constChain F G η σ τ lam Y)).1.some
    let cocY : Cocone X.toFunctor :=
      ⟨Y.a, ⟨fun β ↦ φ.app β.1 β.2, fun _ ↦ by simp⟩⟩
    { f := colimit.desc X.toFunctor cocY
      h := colFI.hom_ext fun ⟨β, hβl⟩ ↦ by
        dsimp [I]; obtain ⟨α, hal, hβα, _⟩ := hlam β hβl β hβl
        rw [← Category.assoc, ← Category.assoc (F.map _), histr_sq hβα hal,
          Category.assoc (X.step hβα hal), colimit.ι_desc cocY ⟨α, hal⟩, ← F.map_comp,
          colimit.ι_desc cocY ⟨β, hβl⟩]; exact (φ.step_comm hβα hal).symm }
  refine ⟨I, ⟨@IsInitial.ofUnique _ _ I fun Y ↦ ⟨⟨descOf Y⟩, fun ψ ↦ ?_⟩⟩⟩
  have hInitChain := isInitial_of_isSpecialProgressiveIteration hX (constChain F G η σ τ lam Y)
  ext ⟨β, hβl⟩; change ι hβl ≫ ψ.f = ι hβl ≫ (descOf Y).f; dsimp [descOf]; rw [colimit.ι_desc]
  let ψChain : X ⟶ constChain F G η σ τ lam Y := Hom.mkOfStepComm (fun γ hγ ↦ ι hγ ≫ ψ.f)
    fun {γ β} hδγ hγ ↦ by
      change X.step hδγ hγ ≫ ι hγ ≫ ψ.f = F.map (ι _ ≫ ψ.f) ≫ Y.str
      rw [F.map_comp, Category.assoc, ψ.h, ← Category.assoc (X.step _ _), ← histr_sq hδγ hγ]
      simp only [Category.assoc]; rfl
  exact congrArg (fun g ↦ g.app β hβl) (hInitChain.2.allEq ψChain hInitChain.1.some)
/-- Non-vacuity witness for `exists_isInitial_specialAlgebra`: in `Type 0`, for `Ord.omega` and
any `⇓ Ord.omega`-cocontinuous `(F, G, η, σ, τ)`, the hypotheses of
`exists_isInitial_specialAlgebra` hold and yield an initial special algebra. -/
theorem exists_isInitial_specialAlgebra_omega_type (F G : Type 0 ⥤ Type 0) (η : 𝟭 (Type 0) ⟶ F)
    (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) [PreservesColimitsOfShape (Ord.Downset Ord.omega.{0}) F]
    [PreservesColimitsOfShape (Ord.Downset Ord.omega.{0}) G] :
    ∃ I : SpecialAlgebra F G η σ τ, Nonempty (IsInitial I) :=
  exists_isInitial_specialAlgebra Ord.omega.{0} Ord.isLimitOrdinal_omega.{0} F G η σ τ
end Convergence
end SpecialChains
end Papers.arxiv_2607_25460
