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

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Papers.arxiv_2607_25460.AdamekTheorem
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Constructive Initial Algebras for Pointed Endofunctors

This module formalizes Section 4 (excluding Corollary 4.10, ,
which appears in `PointedSpecialMonadicity.lean`) of Benno van den Berg, *Initial algebras from
constructive ordinals* (`arXiv:2607.25460`), proving the existence of initial algebras for
pointed endofunctors `(F, η)` via pointed algebraic chains, the index category `D(β)`, and
pointed progressive iterations over constructive ordinals.

## Main declarations

- `PointedAlgebra`, `PointedAlgebra.Hom`, `PointedAlgebra.instCategory`, `PointedAlgebra.forget`,
  `PointedAlgebra.toAlgebraFunctor`: pointed algebras `(A, a)` for `(F, η)` satisfying
  `η_A ≫ a = 𝟙 A` (Section 4).
- `PointedAlgebraicChain`, `PointedAlgebraicChain.Hom`, `PointedAlgebraicChain.instCategory`:
  pointed algebraic chains of length `α` and their morphisms.
- `PointedAlgebraicChain.map_comp_of_step`, `PointedAlgebraicChain.Hom.naturality_of_step_comm`:
  redundancy of functoriality and naturality.
- `ShapeD`, `SmallShapeD`: index category `D(β)` on `Ord.Downset β` with parallel morphisms
  `0, 1 : δ ⟶ γ` for `δ < γ` and composition by `min`.
- `PointedAlgebraicChain.stepDiagram`, `PointedAlgebraicChain.stepCocone`: diagram `D(β) ⥤ C` and
  cocone with vertex `X_β` from a pointed chain.
- `PointedAlgebraicChain.IsPointedProgressiveIteration`: pointed progressive iterations over `α`.
- `PointedAlgebraicChain.restrict`, `PointedAlgebraicChain.IsPointedProgressiveIteration.restrict`:
  restriction along `β ≤ α`.
- `PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration`: initiality of pointed
  progressive iterations in `PointedAlgebraicChain F η α`.
- `globalPointedProgressiveChain`, `existsUnique_pointedProgressiveIteration`: existence and
  uniqueness of pointed progressive iterations.
- `exists_isInitial_pointedAlgebra`, `exists_isInitial_pointedAlgebra_omega_type`: initial algebra
  existence for `⇓ λ`-cocontinuous pointed endofunctors (Theorem 4.9, ).

## Source correspondence

All labels refer to `ordinals.tex` (`arXiv:2607.25460`):
- : `PointedAlgebraicChain`, `PointedAlgebraicChain.Hom`,
  `PointedAlgebraicChain.instCategory`
- : `PointedAlgebraicChain.map_comp_of_step`,
  `PointedAlgebraicChain.Hom.naturality_of_step_comm`
- : `ShapeD`, `ShapeD.instCategory`, `SmallShapeD`
- : `PointedAlgebraicChain.stepDiagram`,
  `PointedAlgebraicChain.stepCocone`
- : `PointedAlgebraicChain.IsPointedProgressiveIteration`
- : `PointedAlgebraicChain.restrict`,
  `PointedAlgebraicChain.IsPointedProgressiveIteration.restrict`
- :
  `PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration`
- : `globalPointedProgressiveChain`,
  `existsUnique_pointedProgressiveIteration`
- : `exists_isInitial_pointedAlgebra`

## Formalization notes

None in this module (Theorem 4.9 holds unconditionally at `λ = Ord.zero`; see
`PointedSpecialMonadicity.lean` and `ZeroLimitCounterexamples.lean` for Corollary 4.10).
-/

public section

universe w v u

namespace Papers.arxiv_2607_25460

open CategoryTheory Limits

private lemma eta_naturality {C : Type u} [Category.{v} C] {F : C ⥤ C} (η : 𝟭 C ⟶ F)
    {X Y : C} (f : X ⟶ Y) : f ≫ η.app Y = η.app X ≫ F.map f :=
  η.naturality f

/-! ### Pointed endofunctor algebras (Section 4) -/

section PointedAlgebras

variable {C : Type u} [Category.{v} C]

/-- An algebra `(A, a)` for a pointed endofunctor `(F, η)` satisfying `η_A ≫ a = 𝟙 A`. -/
structure PointedAlgebra (F : C ⥤ C) (η : 𝟭 C ⟶ F) extends Endofunctor.Algebra F where
  /-- Pointed algebra unit law `η_a ≫ str = 𝟙 a`. -/
  unit : η.app a ≫ str = 𝟙 a

namespace PointedAlgebra

attribute [reassoc (attr := simp)] unit

/-- A morphism of pointed `(F, η)`-algebras is a morphism of underlying `F`-algebras. -/
@[ext]
structure Hom {F : C ⥤ C} {η : 𝟭 C ⟶ F} (A₀ A₁ : PointedAlgebra F η) where
  /-- Underlying morphism between carriers. -/
  f : A₀.a ⟶ A₁.a
  /-- Algebra homomorphism compatibility `F(f) ≫ A₁.str = A₀.str ≫ f`. -/
  h : F.map f ≫ A₁.str = A₀.str ≫ f := by cat_disch

attribute [reassoc (attr := simp)] Hom.h

/-- Category structure on pointed `(F, η)`-algebras. -/
instance instCategory (F : C ⥤ C) (η : 𝟭 C ⟶ F) : Category (PointedAlgebra F η) where
  Hom := Hom
  id _ := { f := 𝟙 _ }
  comp f g := { f := f.f ≫ g.f }

@[ext] lemma ext {F : C ⥤ C} {η : 𝟭 C ⟶ F} {A B : PointedAlgebra F η} {f g : A ⟶ B}
    (w : f.f = g.f) : f = g := Hom.ext w
@[simp] lemma id_f {F : C ⥤ C} {η : 𝟭 C ⟶ F} (A : PointedAlgebra F η) :
    (𝟙 A : A ⟶ A).f = 𝟙 A.a := rfl
@[simp] lemma comp_f {F : C ⥤ C} {η : 𝟭 C ⟶ F} {A₀ A₁ A₂ : PointedAlgebra F η}
    (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) : (f ≫ g).f = f.f ≫ g.f := rfl

/-- Forgetful functor from pointed `(F, η)`-algebras to `C`. -/
@[expose, simps]
def forget (F : C ⥤ C) (η : 𝟭 C ⟶ F) : PointedAlgebra F η ⥤ C where
  obj A := A.a
  map f := f.f

/-- Full subcategory inclusion from pointed `(F, η)`-algebras into `F`-algebras. -/
@[expose, simps]
def toAlgebraFunctor (F : C ⥤ C) (η : 𝟭 C ⟶ F) : PointedAlgebra F η ⥤ Endofunctor.Algebra F where
  obj A := A.toAlgebra
  map f := { f := f.f, h := f.h }

end PointedAlgebra

end PointedAlgebras

/-! ### Index category `D(β)` -/

/-- Definition : objects of the index category `D(β)` (`Ord.Downset β`). -/
@[ext]
structure ShapeD (β : Ord.{w}) : Type (w + 1) where
  /-- Underlying strict ancestor `γ < β` in `Ord.Downset β`. -/
  toDownset : Ord.Downset β

namespace ShapeD

/-- Construct an object of `ShapeD β` from `γ` and `hγ : γ < β`. -/
abbrev mkOfLt {β : Ord.{w}} (γ : Ord.{w}) (hγ : γ < β) : ShapeD β := ⟨⟨γ, hγ⟩⟩
/-- Underlying ordinal `γ` of an object of `ShapeD β`. -/
abbrev val {β : Ord.{w}} (x : ShapeD β) : Ord.{w} := x.toDownset.1
/-- Proof `x.val < β`. -/
abbrev lt {β : Ord.{w}} (x : ShapeD β) : x.val < β := x.toDownset.2

/-- Morphisms in `D(β)` (Definition ): an identity morphism (`tag = true`)
for `x = y`, and two parallel morphisms `0` (`tag = false`) and `1` (`tag = true`) for `x < y`. -/
structure Hom {β : Ord.{w}} (x y : ShapeD β) : Type w where
  /-- Label `0` (`false`) or `1` (`true`), lifted to `Type w`. -/
  tag : ULift.{w} Bool
  /-- Either `x < y` (allowing both `0` and `1`) or `x = y` with `tag = 1`. -/
  cond : x.val < y.val ∨ (x = y ∧ tag.down = true)

theorem comp_cond {β : Ord.{w}} {x y z : ShapeD β} (f : Hom x y) (g : Hom y z) :
    x.val < z.val ∨ (x = z ∧ (f.tag.down && g.tag.down) = true) := by
  rcases f.cond with hxy | ⟨rfl, hf⟩
  · rcases g.cond with hyz | ⟨rfl, _⟩
    · exact Or.inl (Ord.lt_trans hxy hyz)
    · exact Or.inl hxy
  · rcases g.cond with hyz | ⟨rfl, hg⟩
    · exact Or.inl hyz
    · exact Or.inr ⟨rfl, by simp [hf, hg]⟩

/-- Category structure on `D(β)` with composition computed by `min` (`&&`)
(Definition ). -/
instance instCategory (β : Ord.{w}) : Category.{w} (ShapeD β) where
  Hom := Hom
  id _ := ⟨⟨true⟩, Or.inr ⟨rfl, rfl⟩⟩
  comp f g := ⟨⟨f.tag.down && g.tag.down⟩, comp_cond f g⟩
  id_comp f := by rcases f with ⟨⟨t⟩, _⟩; cases t <;> rfl
  comp_id f := by rcases f with ⟨⟨t⟩, _⟩; cases t <;> rfl
  assoc f g h := by
    rcases f with ⟨⟨tf⟩, _⟩; rcases g with ⟨⟨tg⟩, _⟩; rcases h with ⟨⟨th⟩, _⟩
    cases tf <;> cases tg <;> cases th <;> rfl

@[ext] lemma hom_ext {β : Ord.{w}} {x y : ShapeD β} {f g : x ⟶ y} (h : f.tag.down = g.tag.down) :
    f = g := by rcases f with ⟨⟨tf⟩, _⟩; rcases g with ⟨⟨tg⟩, _⟩; cases h; rfl

theorem eq_of_not_lt {β : Ord.{w}} {δ γ : ShapeD β} (f : δ ⟶ γ) (h : ¬ δ.val < γ.val) : δ = γ := by
  rcases f.cond with hlt | ⟨heq, _⟩
  · exact False.elim (h hlt)
  · exact heq

theorem hom_self_eq_id {β : Ord.{w}} {x : ShapeD β} (f : x ⟶ x) : f = 𝟙 x := by
  ext; rcases f.cond with hlt | ⟨_, hf⟩
  · exact False.elim (Ord.lt_irrefl x.val hlt)
  · exact hf

/-- Morphism `0 : x ⟶ y` in `D(β)` for `x < y`. -/
@[expose] def homZero {β : Ord.{w}} {x y : ShapeD β} (hxy : x.val < y.val) : x ⟶ y :=
  ⟨⟨false⟩, Or.inl hxy⟩
/-- Morphism `1 : x ⟶ y` in `D(β)` for `x < y`. -/
@[expose] def homOne {β : Ord.{w}} {x y : ShapeD β} (hxy : x.val < y.val) : x ⟶ y :=
  ⟨⟨true⟩, Or.inl hxy⟩

@[simp] lemma id_tag {β : Ord.{w}} (x : ShapeD β) : (𝟙 x : x ⟶ x).tag = ⟨true⟩ := rfl
@[simp] lemma comp_tag {β : Ord.{w}} {x y z : ShapeD β} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).tag = ⟨f.tag.down && g.tag.down⟩ := rfl
@[simp] lemma homZero_tag {β : Ord.{w}} {x y : ShapeD β} (hxy : x.val < y.val) :
    (homZero hxy).tag = ⟨false⟩ := rfl
@[simp] lemma homOne_tag {β : Ord.{w}} {x y : ShapeD β} (hxy : x.val < y.val) :
    (homOne hxy).tag = ⟨true⟩ := rfl

instance instSmall (β : Ord.{w}) : Small.{w} (ShapeD β) :=
  small_of_injective (f := ShapeD.toDownset) fun _ _ h ↦ ShapeD.ext h

end ShapeD

/-- A `w`-small copy `Shrink.{w} (ShapeD β)` of `ShapeD β`. -/
structure SmallShapeD (β : Ord.{w}) : Type w where
  /-- Underlying `w`-shrunk element of `ShapeD β`. -/
  val : Shrink.{w} (ShapeD β)

namespace SmallShapeD

noncomputable instance instCategory (β : Ord.{w}) : Category.{w} (SmallShapeD β) where
  Hom a b :=
    ShapeD.Hom ((equivShrink.{w} (ShapeD β)).symm a.val) ((equivShrink.{w} (ShapeD β)).symm b.val)
  id _ := ⟨⟨true⟩, Or.inr ⟨rfl, rfl⟩⟩
  comp f g := ⟨⟨f.tag.down && g.tag.down⟩, ShapeD.comp_cond f g⟩
  id_comp f := by rcases f with ⟨⟨t⟩, _⟩; cases t <;> rfl
  comp_id f := by rcases f with ⟨⟨t⟩, _⟩; cases t <;> rfl
  assoc f g h := by
    rcases f with ⟨⟨tf⟩, _⟩; rcases g with ⟨⟨tg⟩, _⟩; rcases h with ⟨⟨th⟩, _⟩
    cases tf <;> cases tg <;> cases th <;> rfl

private abbrev toHom {β : Ord.{w}} {a b : SmallShapeD β} (f : a ⟶ b) :
    ShapeD.Hom ((equivShrink.{w} (ShapeD β)).symm a.val)
      ((equivShrink.{w} (ShapeD β)).symm b.val) := f
private lemma eqToHom_tag {β : Ord.{w}} {x y : ShapeD β} (h : x = y) :
    (eqToHom h : x ⟶ y).tag = ⟨true⟩ := by subst h; rfl
private lemma small_hom_ext {β : Ord.{w}} {a b : SmallShapeD β} {f g : a ⟶ b}
    (h : (toHom f).tag = (toHom g).tag) : f = g := ShapeD.hom_ext (congrArg ULift.down h)
private lemma small_id_tag {β : Ord.{w}} (a : SmallShapeD β) : (toHom (𝟙 a)).tag = ⟨true⟩ := rfl
private lemma small_comp_tag {β : Ord.{w}} {a b c : SmallShapeD β} (f : a ⟶ b) (g : b ⟶ c) :
    (toHom (f ≫ g)).tag = ⟨(toHom f).tag.down && (toHom g).tag.down⟩ := rfl
private lemma small_eqToHom_tag {β : Ord.{w}} {a b : SmallShapeD β} (h : a = b) :
    (toHom (eqToHom h : a ⟶ b)).tag = ⟨true⟩ := by subst h; rfl
private lemma small_eqToHom_tag_down {β : Ord.{w}} {a b : SmallShapeD β} (h : a = b) :
    (toHom (eqToHom h : a ⟶ b)).tag.down = true := by subst h; rfl

/-- Equivalence of categories between `ShapeD β` and `SmallShapeD β`. -/
noncomputable def equivalence (β : Ord.{w}) : ShapeD β ≌ SmallShapeD β :=
  let e := equivShrink.{w} (ShapeD β)
  let toSmall : ShapeD β ⥤ SmallShapeD β :=
    { obj := fun x ↦ ⟨e x⟩
      map := fun {x y} f ↦
        show ShapeD.Hom (e.symm (e x)) (e.symm (e y)) from
          (eqToHom (e.symm_apply_apply x) : e.symm (e x) ⟶ x) ≫ f ≫
            (eqToHom (e.symm_apply_apply y).symm : y ⟶ e.symm (e y))
      map_id := fun _ ↦ small_hom_ext (by simp [small_id_tag])
      map_comp := fun _ _ ↦ small_hom_ext (by simp [small_comp_tag, eqToHom_tag]) }
  let fromSmall : SmallShapeD β ⥤ ShapeD β :=
    { obj := fun a ↦ e.symm a.val, map := fun f ↦ toHom f,
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  { functor := toSmall
    inverse := fromSmall
    unitIso := NatIso.ofComponents (fun x ↦ eqToIso (e.symm_apply_apply x).symm) fun _ ↦
      ShapeD.hom_ext (by dsimp [toSmall, fromSmall]; simp [eqToHom_tag])
    counitIso := NatIso.ofComponents
      (fun a ↦ eqToIso (congrArg SmallShapeD.mk (e.apply_symm_apply a.val))) fun _ ↦
      small_hom_ext (by
        dsimp [toSmall, fromSmall]; simp [small_comp_tag, eqToHom_tag, small_eqToHom_tag])
    functor_unitIso_comp := fun _ ↦
      small_hom_ext (by
        dsimp [toSmall]; simp [small_id_tag, small_comp_tag, eqToHom_tag, small_eqToHom_tag_down]) }

theorem hasColimitsOfShape_shapeD {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{w, w} C] (β : Ord.{w}) : HasColimitsOfShape (ShapeD β) C :=
  hasColimitsOfShape_of_equivalence (equivalence β).symm

end SmallShapeD

/-! ### Pointed algebraic chains -/

section PointedChains

variable {C : Type u} [Category.{v} C]

/-- Definition : a *pointed algebraic chain* of length `α` for `(F, η)`
is an algebraic chain `(X, x)` satisfying `η_{X_γ} ≫ x_γ^β = X_γ^β` for all `γ < β < α`. -/
structure PointedAlgebraicChain (F : C ⥤ C) (η : 𝟭 C ⟶ F) (α : Ord.{w})
    extends AlgebraicChain F α where
  /-- Pointed triangle: `η_{X_γ} ≫ x_γ^β = X_γ^β` for `γ < β < α`. -/
  pointed : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
    η.app (obj γ (Ord.lt_trans hγβ hβ)) ≫ step hγβ hβ = map (le_of_lt hγβ) hβ

namespace PointedAlgebraicChain

attribute [reassoc (attr := simp)] pointed

/-- Constant pointed algebraic chain of length `α` induced by a pointed `(F, η)`-algebra. -/
abbrev constChain (F : C ⥤ C) (η : 𝟭 C ⟶ F) (α : Ord.{w}) (Y : PointedAlgebra F η) :
    PointedAlgebraicChain F η α where
  toAlgebraicChain := AlgebraicChain.constChain F α Y.toAlgebra
  pointed _ _ := Y.unit

/-- Remark  (1): functoriality `X_δ^γ ≫ X_γ^β = X_δ^β`
follows from identity preservation together with the `step_comp` and `pointed` triangles. -/
theorem map_comp_of_step {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    {obj : ∀ β : Ord.{w}, β < α → C}
    {map : ∀ {γ β : Ord.{w}} (hγβ : γ ≤ β) (hβ : β < α),
      (obj γ (Ord.lt_of_le_of_lt hγβ hβ) ⟶ obj β hβ)}
    {step : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
      (F.obj (obj γ (Ord.lt_trans hγβ hβ)) ⟶ obj β hβ)}
    (hmap_id : ∀ (β : Ord.{w}) (hβ : β < α), map le_rfl hβ = 𝟙 (obj β hβ))
    (hstep_comp : ∀ {δ γ β : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) (hβ : β < α),
      step hδγ (Ord.lt_trans hγβ hβ) ≫ map (le_of_lt hγβ) hβ = step (Ord.lt_trans hδγ hγβ) hβ)
    (hpointed : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
      η.app (obj γ (Ord.lt_trans hγβ hβ)) ≫ step hγβ hβ = map (le_of_lt hγβ) hβ)
    {δ γ β : Ord.{w}} (hδγ : δ ≤ γ) (hγβ : γ ≤ β) (hβ : β < α) :
    map (le_trans hδγ hγβ) hβ = map hδγ (Ord.lt_of_le_of_lt hγβ hβ) ≫ map hγβ hβ := by
  rcases hδγ.lt_or_eq with h1 | rfl
  · rcases hγβ.lt_or_eq with h2 | rfl
    · rw [← hpointed (Ord.lt_trans h1 h2) hβ, ← hpointed h1 (Ord.lt_trans h2 hβ),
        Category.assoc, hstep_comp h1 h2 hβ]
    · rw [hmap_id, Category.comp_id]
  · rw [hmap_id, Category.id_comp]

/-- Definition : morphisms of pointed algebraic chains of length `α`. -/
@[ext]
structure Hom {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}} (X Y : PointedAlgebraicChain F η α) where
  /-- Component morphisms `φ_β : X_β ⟶ Y_β` for `β < α`. -/
  app : ∀ (β : Ord.{w}) (hβ : β < α), X.obj β hβ ⟶ Y.obj β hβ
  /-- Naturality square `X_γ^β ≫ φ_β = φ_γ ≫ Y_γ^β` for `γ ≤ β < α`. -/
  naturality : ∀ {γ β : Ord.{w}} (hγβ : γ ≤ β) (hβ : β < α),
    X.map hγβ hβ ≫ app β hβ = app γ (Ord.lt_of_le_of_lt hγβ hβ) ≫ Y.map hγβ hβ
  /-- Algebra step compatibility `x_γ^β ≫ φ_β = F(φ_γ) ≫ y_γ^β` for `γ < β < α`. -/
  step_comm : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
    X.step hγβ hβ ≫ app β hβ = F.map (app γ (Ord.lt_trans hγβ hβ)) ≫ Y.step hγβ hβ

attribute [reassoc (attr := simp)] Hom.naturality Hom.step_comm

/-- Category structure on pointed algebraic chains of length `α`
(Definition ). -/
instance instCategory (F : C ⥤ C) (η : 𝟭 C ⟶ F) (α : Ord.{w}) :
    Category (PointedAlgebraicChain F η α) where
  Hom := Hom
  id X := { app := fun β hβ ↦ 𝟙 (X.obj β hβ), naturality := fun _ _ ↦ by simp,
            step_comm := fun _ _ ↦ by simp }
  comp f g :=
    { app := fun β hβ ↦ f.app β hβ ≫ g.app β hβ
      naturality := fun hγβ hβ ↦ by
        rw [← Category.assoc, f.naturality hγβ hβ, Category.assoc, g.naturality hγβ hβ,
          Category.assoc]
      step_comm := fun hγβ hβ ↦ by
        rw [← Category.assoc, f.step_comm hγβ hβ, Category.assoc, g.step_comm hγβ hβ,
          F.map_comp, Category.assoc] }
  id_comp _ := by ext; exact Category.id_comp _
  comp_id _ := by ext; exact Category.comp_id _
  assoc _ _ _ := by ext; exact Category.assoc _ _ _

@[simp] lemma id_app {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) (β : Ord.{w}) (hβ : β < α) :
    (𝟙 X : X ⟶ X).app β hβ = 𝟙 (X.obj β hβ) := rfl
@[simp] lemma comp_app {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    {X Y Z : PointedAlgebraicChain F η α} (f : X ⟶ Y) (g : Y ⟶ Z) (β : Ord.{w}) (hβ : β < α) :
    (f ≫ g).app β hβ = f.app β hβ ≫ g.app β hβ := rfl

/-- Remark  (2): naturality `X_γ^β ≫ φ_β = φ_γ ≫ Y_γ^β`
follows from `step_comm` and naturality of `η`. -/
theorem Hom.naturality_of_step_comm {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    {X Y : PointedAlgebraicChain F η α}
    (app : ∀ (β : Ord.{w}) (hβ : β < α), X.obj β hβ ⟶ Y.obj β hβ)
    (hstep_comm : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
      X.step hγβ hβ ≫ app β hβ = F.map (app γ (Ord.lt_trans hγβ hβ)) ≫ Y.step hγβ hβ)
    {γ β : Ord.{w}} (hγβ : γ ≤ β) (hβ : β < α) :
    X.map hγβ hβ ≫ app β hβ = app γ (Ord.lt_of_le_of_lt hγβ hβ) ≫ Y.map hγβ hβ := by
  rcases hγβ.lt_or_eq with hlt | rfl
  · rw [← X.pointed hlt hβ, ← Y.pointed hlt hβ, Category.assoc, hstep_comm hlt hβ,
      ← Category.assoc, ← eta_naturality η (app γ _), Category.assoc]
  · rw [X.map_id, Y.map_id, Category.id_comp, Category.comp_id]

/-- Construct a morphism of pointed algebraic chains from components satisfying `step_comm`
(Remark ). -/
def Hom.mkOfStepComm {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    {X Y : PointedAlgebraicChain F η α}
    (app : ∀ (β : Ord.{w}) (hβ : β < α), X.obj β hβ ⟶ Y.obj β hβ)
    (hstep_comm : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
      X.step hγβ hβ ≫ app β hβ = F.map (app γ (Ord.lt_trans hγβ hβ)) ≫ Y.step hγβ hβ) :
    X ⟶ Y where
  app := app
  naturality hγβ hβ := Hom.naturality_of_step_comm app hstep_comm hγβ hβ
  step_comm hγβ hβ := hstep_comm hγβ hβ

/-! ### Diagrams and cocones from pointed chains -/

section StepDiagram

attribute [local instance] Classical.propDecidable

/-- Action on morphisms `f : δ ⟶ γ` in `D(β)` of `X.stepDiagram hβα`. -/
@[expose] noncomputable def stepDiagramMap {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) {β : Ord.{w}} (hβα : β ≤ α) {δ γ : ShapeD β} (f : δ ⟶ γ) :
    F.obj (X.obj δ.val (Ord.lt_of_lt_of_le δ.lt hβα)) ⟶
      F.obj (X.obj γ.val (Ord.lt_of_lt_of_le γ.lt hβα)) :=
  if hδγ : δ.val < γ.val then
    if f.tag.down then F.map (X.map (le_of_lt hδγ) (Ord.lt_of_lt_of_le γ.lt hβα))
    else X.step hδγ (Ord.lt_of_lt_of_le γ.lt hβα) ≫
      η.app (X.obj γ.val (Ord.lt_of_lt_of_le γ.lt hβα))
  else eqToHom (by have hdeq : δ = γ := ShapeD.eq_of_not_lt f hδγ; subst hdeq; rfl)

lemma stepDiagramMap_homZero {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) {β : Ord.{w}} (hβα : β ≤ α) {δ γ : ShapeD β}
    (hδγ : δ.val < γ.val) :
    X.stepDiagramMap hβα (ShapeD.homZero hδγ) =
      X.step hδγ (Ord.lt_of_lt_of_le γ.lt hβα) ≫
        η.app (X.obj γ.val (Ord.lt_of_lt_of_le γ.lt hβα)) := by
  dsimp [stepDiagramMap]; rw [dite_eq_left hδγ]
lemma stepDiagramMap_homOne {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) {β : Ord.{w}} (hβα : β ≤ α)
    {δ γ : ShapeD β} (hδγ : δ.val < γ.val) :
    X.stepDiagramMap hβα (ShapeD.homOne hδγ) =
      F.map (X.map (le_of_lt hδγ) (Ord.lt_of_lt_of_le γ.lt hβα)) := by
  dsimp [stepDiagramMap]; rw [dite_eq_left hδγ]
lemma stepDiagramMap_id {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) {β : Ord.{w}} (hβα : β ≤ α) (γ : ShapeD β) :
    X.stepDiagramMap hβα (𝟙 γ) =
      𝟙 (F.obj (X.obj γ.val (Ord.lt_of_lt_of_le γ.lt hβα))) := by
  dsimp [stepDiagramMap]; rw [dite_eq_right (Ord.lt_irrefl γ.val)]

lemma stepDiagramMap_comp {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) {β : Ord.{w}} (hβα : β ≤ α)
    {ε δ γ : ShapeD β} (f : ε ⟶ δ) (g : δ ⟶ γ) :
    X.stepDiagramMap hβα (f ≫ g) = X.stepDiagramMap hβα f ≫ X.stepDiagramMap hβα g := by
  by_cases hεδ : ε.val < δ.val
  · by_cases hδγ : δ.val < γ.val
    · have hεγ : ε.val < γ.val := Ord.lt_trans hεδ hδγ
      dsimp [stepDiagramMap]
      rw [dite_eq_left hεγ, dite_eq_left hεδ, dite_eq_left hδγ]
      rcases f with ⟨⟨_ | _⟩⟩ <;> rcases g with ⟨⟨_ | _⟩⟩ <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      · rw [Category.assoc, ← Category.assoc (η.app _), X.pointed hδγ _,
          X.step_comp_assoc hεδ hδγ _]
      · rw [Category.assoc, ← eta_naturality η (X.map (le_of_lt hδγ) _),
          X.step_comp_assoc hεδ hδγ _]
      · rw [← Category.assoc, X.step_natural hεδ hδγ _]
      · rw [← F.map_comp, ← X.map_comp]
    · have hdeq : δ = γ := ShapeD.eq_of_not_lt g hδγ; subst hdeq
      rw [ShapeD.hom_self_eq_id g, Category.comp_id, stepDiagramMap_id, Category.comp_id]
  · have heeq : ε = δ := ShapeD.eq_of_not_lt f hεδ; subst heeq
    rw [ShapeD.hom_self_eq_id f, Category.id_comp, stepDiagramMap_id, Category.id_comp]

/-- Lemma  (diagram): for `β ≤ α`, the diagram `D(β) ⥤ C` sending
`γ ↦ F X_γ`, `(0 : δ ⟶ γ) ↦ x_δ^γ ≫ η_{X_γ}`, and `(1 : δ ⟶ γ) ↦ F(X_δ^γ)`. -/
noncomputable abbrev stepDiagram {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) {β : Ord.{w}} (hβα : β ≤ α) : ShapeD β ⥤ C where
  obj γ := F.obj (X.obj γ.val (Ord.lt_of_lt_of_le γ.lt hβα))
  map f := X.stepDiagramMap hβα f
  map_id γ := X.stepDiagramMap_id hβα γ
  map_comp f g := X.stepDiagramMap_comp hβα f g

/-- Construct a cocone on `X.stepDiagram hβα` from compatibility on `0` and `1` morphisms. -/
noncomputable abbrev coconeOfStepDiagram {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) {β : Ord.{w}} (hβα : β ≤ α)
    (pt : C) (leg : ∀ γ : ShapeD β, F.obj (X.obj γ.val (Ord.lt_of_lt_of_le γ.lt hβα)) ⟶ pt)
    (hZero : ∀ {δ γ : ShapeD β} (hδγ : δ.val < γ.val),
      (X.step hδγ (Ord.lt_of_lt_of_le γ.lt hβα) ≫
        η.app (X.obj γ.val (Ord.lt_of_lt_of_le γ.lt hβα))) ≫ leg γ = leg δ)
    (hOne : ∀ {δ γ : ShapeD β} (hδγ : δ.val < γ.val),
      F.map (X.map (le_of_lt hδγ) (Ord.lt_of_lt_of_le γ.lt hβα)) ≫ leg γ = leg δ) :
    Cocone (X.stepDiagram hβα) where
  pt := pt
  ι :=
    { app := leg
      naturality := fun {δ γ} f ↦ by
        dsimp; rw [Category.comp_id]
        by_cases hδγ : δ.val < γ.val
        · dsimp [stepDiagramMap]; rw [dite_eq_left hδγ]
          rcases f with ⟨⟨_ | _⟩⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hZero hδγ
          · exact hOne hδγ
        · have hdeq : δ = γ := ShapeD.eq_of_not_lt f hδγ; subst hdeq
          rw [ShapeD.hom_self_eq_id f, stepDiagramMap_id, Category.id_comp] }

/-- Lemma  (cocone): for `β < α`, the cocone on
`X.stepDiagram (le_of_lt hβα)` with vertex `X_β` and legs `x_γ^β : F X_γ ⟶ X_β`. -/
@[expose, simps!]
noncomputable def stepCocone {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) {β : Ord.{w}} (hβα : β < α) :
    Cocone (X.stepDiagram (le_of_lt hβα)) :=
  X.coconeOfStepDiagram (le_of_lt hβα) (X.obj β hβα) (fun γ ↦ X.step γ.lt hβα)
    (fun {δ γ} hδγ ↦ by rw [Category.assoc, X.pointed γ.lt hβα, X.step_comp hδγ γ.lt hβα])
    (fun {δ γ} hδγ ↦ X.step_natural hδγ γ.lt hβα)

end StepDiagram

/-! ### Pointed progressive iterations & restriction
( & ) -/

/-- Definition : a pointed algebraic chain `(X, x)` of length `α` is
a *pointed progressive iteration* if for each `β < α`, `X.stepCocone hβα` is a colimit cocone. -/
def IsPointedProgressiveIteration {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    (X : PointedAlgebraicChain F η α) : Prop :=
  ∀ {β : Ord.{w}} (hβα : β < α), Nonempty (IsColimit (X.stepCocone hβα))

/-- Lemma  (restriction of chains). -/
abbrev restrict {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α β : Ord.{w}}
    (X : PointedAlgebraicChain F η α) (hβα : β ≤ α) :
    PointedAlgebraicChain F η β where
  toAlgebraicChain := X.toAlgebraicChain.restrict hβα
  pointed hδγ hγ := X.pointed hδγ (Ord.lt_of_lt_of_le hγ hβα)

/-- Restriction of a morphism of pointed algebraic chains along `β ≤ α`. -/
abbrev Hom.restrict {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α β : Ord.{w}}
    {X Y : PointedAlgebraicChain F η α} (φ : X ⟶ Y) (hβα : β ≤ α) :
    X.restrict hβα ⟶ Y.restrict hβα where
  app γ hγ := φ.app γ (Ord.lt_of_lt_of_le hγ hβα)
  naturality hδγ hγ := φ.naturality hδγ (Ord.lt_of_lt_of_le hγ hβα)
  step_comm hδγ hγ := φ.step_comm hδγ (Ord.lt_of_lt_of_le hγ hβα)

/-- Lemma : restricting a pointed progressive iteration
along `β ≤ α` yields a pointed progressive iteration. -/
theorem IsPointedProgressiveIteration.restrict {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α β : Ord.{w}}
    {X : PointedAlgebraicChain F η α} (hX : X.IsPointedProgressiveIteration) (hβα : β ≤ α) :
    (X.restrict hβα).IsPointedProgressiveIteration :=
  fun hγβ ↦ hX (Ord.lt_of_lt_of_le hγβ hβα)

/-! ### Initiality of pointed progressive iterations -/

private theorem subsingleton_hom_of_isPointedProgressiveIteration {F : C ⥤ C} {η : 𝟭 C ⟶ F}
    {α : Ord.{w}} {X Y : PointedAlgebraicChain F η α} (hX : X.IsPointedProgressiveIteration) :
    Subsingleton (X ⟶ Y) where
  allEq φ ψ :=
    Hom.ext (funext fun β ↦ funext fun hβα ↦
      Ord.lt_induction
        (ψ := fun γ : Ord.{w} ↦ ∀ (hγα : γ < α), φ.app γ hγα = ψ.app γ hγα)
        (fun γ ih hγα ↦ by
          rcases hX hγα with ⟨hc⟩
          refine hc.hom_ext fun δ ↦ ?_
          dsimp [stepCocone]
          rw [φ.step_comm δ.lt hγα, ψ.step_comm δ.lt hγα, ih δ.val δ.lt (Ord.lt_trans δ.lt hγα)])
        β hβα)

private noncomputable def pointedPrefixHom {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    {X Y : PointedAlgebraicChain F η α} (hX : X.IsPointedProgressiveIteration) :
    ∀ (β : Ord.{w}) (hβα : β ≤ α), X.restrict hβα ⟶ Y.restrict hβα :=
  WellFounded.fix (C := fun β ↦ ∀ (hβα : β ≤ α), X.restrict hβα ⟶ Y.restrict hβα)
    Ord.wellFounded_lt fun β ih hβα ↦
    let appAt (γ : Ord.{w}) (hγβ : γ < β) :
        (X.restrict hβα).obj γ hγβ ⟶ (Y.restrict hβα).obj γ hγβ :=
      let hγα : γ < α := Ord.lt_of_lt_of_le hγβ hβα
      let φγ := ih γ hγβ (le_of_lt hγα)
      (hX hγα).some.desc (X.coconeOfStepDiagram (le_of_lt hγα) (Y.obj γ hγα)
        (fun δ ↦ F.map (φγ.app δ.val δ.lt) ≫ Y.step δ.lt hγα)
        (fun {ε δ} hεδ ↦ by
          rw [Category.assoc, ← Category.assoc (η.app _), ← eta_naturality η (φγ.app δ.val δ.lt),
            Category.assoc, ← Category.assoc (X.step _ _), φγ.step_comm hεδ δ.lt, Category.assoc]
          dsimp only [restrict]; rw [Y.pointed δ.lt hγα, Y.step_comp hεδ δ.lt hγα])
        (fun {ε δ} hεδ ↦ by
          rw [← Category.assoc, ← F.map_comp, φγ.naturality (le_of_lt hεδ) δ.lt,
            F.map_comp, Category.assoc, Y.step_natural hεδ δ.lt hγα]))
    have happAt_step {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
        X.step hδγ (Ord.lt_of_lt_of_le hγβ hβα) ≫ appAt γ hγβ =
          F.map ((ih γ hγβ (le_of_lt (Ord.lt_of_lt_of_le hγβ hβα))).app δ hδγ) ≫
            Y.step hδγ (Ord.lt_of_lt_of_le hγβ hβα) :=
      (hX (Ord.lt_of_lt_of_le hγβ hβα)).some.fac _ (ShapeD.mkOfLt δ hδγ)
    have hcoh {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
        (ih γ hγβ (le_of_lt (Ord.lt_of_lt_of_le hγβ hβα))).app δ hδγ =
          appAt δ (Ord.lt_trans hδγ hγβ) := by
      let hγα : γ < α := Ord.lt_of_lt_of_le hγβ hβα
      let hδα : δ < α := Ord.lt_trans hδγ hγα
      have : Subsingleton (X.restrict (le_of_lt hδα) ⟶ Y.restrict (le_of_lt hδα)) :=
        subsingleton_hom_of_isPointedProgressiveIteration (hX.restrict (le_of_lt hδα))
      have heqHom : (ih γ hγβ (le_of_lt hγα)).restrict (le_of_lt hδγ) =
          ih δ (Ord.lt_trans hδγ hγβ) (le_of_lt hδα) := Subsingleton.elim _ _
      rcases hX hδα with ⟨hc⟩
      refine hc.hom_ext fun ε ↦ ?_; dsimp [stepCocone]
      have h1 : (ih γ hγβ (le_of_lt hγα)).app ε.val (Ord.lt_trans ε.lt hδγ) =
          (ih δ (Ord.lt_trans hδγ hγβ) (le_of_lt hδα)).app ε.val ε.lt :=
        congrArg (fun f ↦ f.app ε.val ε.lt) heqHom
      rw [(ih γ hγβ (le_of_lt hγα)).step_comm ε.lt hδγ, h1, happAt_step ε.lt (Ord.lt_trans hδγ hγβ)]
    Hom.mkOfStepComm appAt fun hδγ hγβ ↦ by rw [happAt_step hδγ hγβ, hcoh hδγ hγβ]

/-- Proposition : every pointed progressive iteration `(X, x)`
of `(F, η)` over `α` is initial in the category `PointedAlgebraicChain F η α`. -/
theorem isInitial_of_isPointedProgressiveIteration {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    {X : PointedAlgebraicChain F η α} (hX : X.IsPointedProgressiveIteration)
    (Y : PointedAlgebraicChain F η α) :
    Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y) := by
  have : Subsingleton (X ⟶ Y) := subsingleton_hom_of_isPointedProgressiveIteration hX
  let φ : X.restrict le_rfl ⟶ Y.restrict le_rfl := pointedPrefixHom hX α le_rfl
  exact ⟨⟨{ app := φ.app, naturality := φ.naturality, step_comm := φ.step_comm }⟩, inferInstance⟩

end PointedAlgebraicChain

/-! ### Existence and uniqueness of pointed progressive iterations
(`Proposition `) -/

section Existence

attribute [local instance] Classical.propDecidable

variable {C : Type u} [Category.{v} C]

private lemma le_succ_ord (δ : Ord.{w}) : δ ≤ Ord.succ δ :=
  Ord.le_def.mpr (Or.inl (Ord.lt_succ_iff.2 le_rfl))
private lemma lt_succ_of_lt_ord {δ γ : Ord.{w}} (hδγ : δ < γ) : δ ≤ Ord.succ γ :=
  Ord.le_def.mpr (Or.inl (Ord.lt_succ_iff.2 (Or.inl hδγ)))

private noncomputable def pointedChainIsoOfProgressive {F : C ⥤ C} {η : 𝟭 C ⟶ F} {α : Ord.{w}}
    {X Y : PointedAlgebraicChain F η α}
    (hX : X.IsPointedProgressiveIteration) (hY : Y.IsPointedProgressiveIteration) : X ≅ Y := by
  have h1 := PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration hX Y
  have h2 := PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration hY X
  have : Subsingleton (X ⟶ X) :=
    (PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration hX X).2
  have : Subsingleton (Y ⟶ Y) :=
    (PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration hY Y).2
  exact { hom := h1.1.some, inv := h2.1.some,
          hom_inv_id := Subsingleton.elim _ _, inv_hom_id := Subsingleton.elim _ _ }

private abbrev PointedChainIH (F : C ⥤ C) (η : 𝟭 C ⟶ F) (β : Ord.{w}) : Type (max u v (w + 1)) :=
  ∀ (γ : Ord.{w}), γ < β →
    { X : PointedAlgebraicChain F η (Ord.succ γ) // X.IsPointedProgressiveIteration }
private abbrev pihObj {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {γ : Ord.{w}} (hγβ : γ < β) : C :=
  (ih γ hγβ).1.obj γ (Ord.lt_succ_iff.2 le_rfl)

private noncomputable def pihIso {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (ih δ (Ord.lt_trans hδγ hγβ)).1.restrict (le_succ_ord δ) ≅
      (ih γ hγβ).1.restrict (lt_succ_of_lt_ord hδγ) :=
  pointedChainIsoOfProgressive
    (PointedAlgebraicChain.IsPointedProgressiveIteration.restrict
      (ih δ (Ord.lt_trans hδγ hγβ)).2 (le_succ_ord δ))
    (PointedAlgebraicChain.IsPointedProgressiveIteration.restrict
      (ih γ hγβ).2 (lt_succ_of_lt_ord hδγ))

private noncomputable def pihBridge {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    pihObj ih (Ord.lt_trans hδγ hγβ) ⟶
      (ih γ hγβ).1.obj δ (Ord.lt_succ_iff.2 (Or.inl hδγ)) :=
  let coc := (ih δ (Ord.lt_trans hδγ hγβ)).1.coconeOfStepDiagram
    (le_of_lt (Ord.lt_succ_iff.2 le_rfl))
    ((ih γ hγβ).1.obj δ (Ord.lt_succ_iff.2 (Or.inl hδγ)))
    (fun ε ↦ F.map ((pihIso ih hδγ hγβ).hom.app ε.val ε.lt) ≫
      (ih γ hγβ).1.step ε.lt (Ord.lt_succ_iff.2 (Or.inl hδγ)))
    (fun {ζ ε} hζε ↦ by
      rw [Category.assoc, ← Category.assoc (η.app _),
        ← eta_naturality η ((pihIso ih hδγ hγβ).hom.app ε.val ε.lt), Category.assoc,
        ← Category.assoc ((ih δ _).1.step _ _),
        (pihIso ih hδγ hγβ).hom.step_comm hζε ε.lt, Category.assoc]
      dsimp only [PointedAlgebraicChain.restrict]
      rw [(ih γ hγβ).1.pointed ε.lt (Ord.lt_succ_iff.2 (Or.inl hδγ)),
        (ih γ hγβ).1.step_comp hζε ε.lt _])
    (fun {ζ ε} hζε ↦ by
      rw [← Category.assoc, ← F.map_comp,
        (pihIso ih hδγ hγβ).hom.naturality (le_of_lt hζε) ε.lt, F.map_comp, Category.assoc,
        (ih γ hγβ).1.step_natural hζε ε.lt _])
  ((ih δ (Ord.lt_trans hδγ hγβ)).2 (hβα := Ord.lt_succ_iff.2 le_rfl)).some.desc coc

private theorem pihBridge_step {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (ih δ (Ord.lt_trans hδγ hγβ)).1.step hεδ (Ord.lt_succ_iff.2 le_rfl) ≫ pihBridge ih hδγ hγβ =
      F.map ((pihIso ih hδγ hγβ).hom.app ε hεδ) ≫
        (ih γ hγβ).1.step hεδ (Ord.lt_succ_iff.2 (Or.inl hδγ)) :=
  ((ih δ (Ord.lt_trans hδγ hγβ)).2 (hβα := Ord.lt_succ_iff.2 le_rfl)).some.fac _
    (ShapeD.mkOfLt ε hεδ)

private noncomputable def pihInvAt {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ).1.obj δ (Ord.lt_succ_iff.2 (Or.inl hδγ)) ⟶ pihObj ih (Ord.lt_trans hδγ hγβ) :=
  let coc := (ih γ hγβ).1.coconeOfStepDiagram
    (le_of_lt (Ord.lt_succ_iff.2 (Or.inl hδγ)))
    (pihObj ih (Ord.lt_trans hδγ hγβ))
    (fun ε ↦ F.map ((pihIso ih hδγ hγβ).inv.app ε.val ε.lt) ≫
      (ih δ (Ord.lt_trans hδγ hγβ)).1.step ε.lt (Ord.lt_succ_iff.2 le_rfl))
    (fun {ζ ε} hζε ↦ by
      rw [Category.assoc, ← Category.assoc (η.app _),
        ← eta_naturality η ((pihIso ih hδγ hγβ).inv.app ε.val ε.lt), Category.assoc,
        ← Category.assoc ((ih γ hγβ).1.step _ _),
        (pihIso ih hδγ hγβ).inv.step_comm hζε ε.lt, Category.assoc]
      dsimp only [PointedAlgebraicChain.restrict]
      rw [(ih δ _).1.pointed ε.lt (Ord.lt_succ_iff.2 le_rfl),
        (ih δ _).1.step_comp hζε ε.lt _])
    (fun {ζ ε} hζε ↦ by
      rw [← Category.assoc, ← F.map_comp,
        (pihIso ih hδγ hγβ).inv.naturality (le_of_lt hζε) ε.lt, F.map_comp, Category.assoc,
        (ih δ _).1.step_natural hζε ε.lt _])
  ((ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 (Or.inl hδγ))).some.desc coc

private theorem pihInvAt_step {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ).1.step hεδ (Ord.lt_succ_iff.2 (Or.inl hδγ)) ≫ pihInvAt ih hδγ hγβ =
      F.map ((pihIso ih hδγ hγβ).inv.app ε hεδ) ≫
        (ih δ (Ord.lt_trans hδγ hγβ)).1.step hεδ (Ord.lt_succ_iff.2 le_rfl) :=
  ((ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 (Or.inl hδγ))).some.fac _ (ShapeD.mkOfLt ε hεδ)

private theorem pihBridge_invAt {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    pihBridge ih hδγ hγβ ≫ pihInvAt ih hδγ hγβ = 𝟙 (pihObj ih (Ord.lt_trans hδγ hγβ)) := by
  obtain ⟨hc⟩ := (ih δ (Ord.lt_trans hδγ hγβ)).2 (hβα := Ord.lt_succ_iff.2 le_rfl)
  refine hc.hom_ext fun ε ↦ ?_
  dsimp [PointedAlgebraicChain.stepCocone]
  rw [Category.comp_id, ← Category.assoc, pihBridge_step ih ε.lt hδγ hγβ, Category.assoc,
    pihInvAt_step ih ε.lt hδγ hγβ, ← Category.assoc, ← F.map_comp]
  have hid : (pihIso ih hδγ hγβ).hom.app ε.val ε.lt ≫
      (pihIso ih hδγ hγβ).inv.app ε.val ε.lt = 𝟙 _ :=
    congrArg (fun g ↦ g.app ε.val ε.lt) (pihIso ih hδγ hγβ).hom_inv_id
  rw [hid, F.map_id, Category.id_comp]

private theorem pihInvAt_bridge {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    pihInvAt ih hδγ hγβ ≫ pihBridge ih hδγ hγβ =
      𝟙 ((ih γ hγβ).1.obj δ (Ord.lt_succ_iff.2 (Or.inl hδγ))) := by
  obtain ⟨hc⟩ := (ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 (Or.inl hδγ))
  refine hc.hom_ext fun ε ↦ ?_
  dsimp [PointedAlgebraicChain.stepCocone]
  rw [Category.comp_id, ← Category.assoc, pihInvAt_step ih ε.lt hδγ hγβ, Category.assoc,
    pihBridge_step ih ε.lt hδγ hγβ, ← Category.assoc, ← F.map_comp]
  have hid : (pihIso ih hδγ hγβ).inv.app ε.val ε.lt ≫
      (pihIso ih hδγ hγβ).hom.app ε.val ε.lt = 𝟙 _ :=
    congrArg (fun g ↦ g.app ε.val ε.lt) (pihIso ih hδγ hγβ).inv_hom_id
  rw [hid, F.map_id, Category.id_comp]

private theorem pihIso_hom_app_comp {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ζ ε δ γ : Ord.{w}}
    (hζε : ζ < ε) (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (pihIso ih hεδ (Ord.lt_trans hδγ hγβ)).hom.app ζ hζε ≫
      (pihIso ih hδγ hγβ).hom.app ζ (Ord.lt_trans hζε hεδ) =
      (pihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.app ζ hζε := by
  have : Subsingleton
      ((ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).1.restrict (le_succ_ord ε) ⟶
        ((ih γ hγβ).1.restrict (lt_succ_of_lt_ord hδγ)).restrict (le_of_lt hεδ)) :=
    (PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration
      (PointedAlgebraicChain.IsPointedProgressiveIteration.restrict
        (ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).2 (le_succ_ord ε)) _).2
  have hhom : (pihIso ih hεδ (Ord.lt_trans hδγ hγβ)).hom ≫
      ((pihIso ih hδγ hγβ).hom.restrict (le_of_lt hεδ)) =
      { app := fun ξ hξ ↦ (pihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.app ξ hξ
        naturality := fun h1 h2 ↦ (pihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.naturality h1 h2
        step_comm := fun h1 h2 ↦ (pihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.step_comm h1 h2 } :=
    Subsingleton.elim _ _
  exact congrArg (fun f ↦ f.app ζ hζε) hhom

private theorem pihBridge_comp {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    pihBridge ih hεδ (Ord.lt_trans hδγ hγβ) ≫ (pihIso ih hδγ hγβ).hom.app ε hεδ =
      pihBridge ih (Ord.lt_trans hεδ hδγ) hγβ := by
  obtain ⟨hc⟩ := (ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).2
    (hβα := Ord.lt_succ_iff.2 le_rfl)
  refine hc.hom_ext fun ζ ↦ ?_
  dsimp [PointedAlgebraicChain.stepCocone]
  rw [← Category.assoc, pihBridge_step ih ζ.lt hεδ (Ord.lt_trans hδγ hγβ), Category.assoc,
    (pihIso ih hδγ hγβ).hom.step_comm ζ.lt hεδ, ← Category.assoc,
    ← F.map_comp, pihBridge_step ih ζ.lt (Ord.lt_trans hεδ hδγ) hγβ,
    pihIso_hom_app_comp ih ζ.lt hεδ hδγ hγβ]

private theorem pihBridge_nat {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    pihBridge ih hεδ (Ord.lt_trans hδγ hγβ) ≫
        (ih δ (Ord.lt_trans hδγ hγβ)).1.map (le_of_lt hεδ) (Ord.lt_succ_iff.2 le_rfl) ≫
        pihBridge ih hδγ hγβ =
      pihBridge ih (Ord.lt_trans hεδ hδγ) hγβ ≫
        (ih γ hγβ).1.map (le_of_lt hεδ) (Ord.lt_succ_iff.2 (Or.inl hδγ)) := by
  obtain ⟨hc⟩ := (ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).2
    (hβα := Ord.lt_succ_iff.2 le_rfl)
  refine hc.hom_ext fun ζ ↦ ?_
  dsimp [PointedAlgebraicChain.stepCocone]
  rw [← Category.assoc, pihBridge_step ih ζ.lt hεδ (Ord.lt_trans hδγ hγβ), Category.assoc,
    ← Category.assoc ((ih δ (Ord.lt_trans hδγ hγβ)).1.step ζ.lt _),
    (ih δ (Ord.lt_trans hδγ hγβ)).1.step_comp ζ.lt hεδ (Ord.lt_succ_iff.2 le_rfl),
    pihBridge_step ih (Ord.lt_trans ζ.lt hεδ) hδγ hγβ, ← Category.assoc, ← F.map_comp,
    pihIso_hom_app_comp ih ζ.lt hεδ hδγ hγβ,
    ← Category.assoc ((ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).1.step ζ.lt _),
    pihBridge_step ih ζ.lt (Ord.lt_trans hεδ hδγ) hγβ, Category.assoc,
    (ih γ hγβ).1.step_comp ζ.lt hεδ (Ord.lt_succ_iff.2 (Or.inl hδγ))]

private noncomputable def pihMapPre {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγβ : γ < β) :
    pihObj ih (Ord.lt_of_le_of_lt hδγ hγβ) ⟶ pihObj ih hγβ :=
  if h : δ = γ then eqToHom (by subst h; rfl)
  else pihBridge ih (lt_of_le_of_ne hδγ h) hγβ ≫ (ih γ hγβ).1.map hδγ (Ord.lt_succ_iff.2 le_rfl)
private theorem pihMapPre_eq {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hlt : δ < γ) (hγβ : γ < β) :
    pihMapPre ih (le_of_lt hlt) hγβ =
      pihBridge ih hlt hγβ ≫ (ih γ hγβ).1.map (le_of_lt hlt) (Ord.lt_succ_iff.2 le_rfl) := by
  simp [pihMapPre, ne_of_lt hlt]
private theorem pihMapPre_id {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {γ : Ord.{w}} (hγβ : γ < β) :
    pihMapPre ih le_rfl hγβ = 𝟙 (pihObj ih hγβ) := by
  unfold pihMapPre; rw [dite_eq_left rfl]; exact eqToHom_refl (pihObj ih hγβ) rfl

private theorem pihMapPre_comp {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε ≤ δ) (hδγ : δ ≤ γ) (hγβ : γ < β) :
    pihMapPre ih (le_trans hεδ hδγ) hγβ =
      pihMapPre ih hεδ (Ord.lt_of_le_of_lt hδγ hγβ) ≫ pihMapPre ih hδγ hγβ := by
  rcases hεδ.lt_or_eq with h1 | rfl
  · rcases hδγ.lt_or_eq with h2 | rfl
    · rw [pihMapPre_eq ih (Ord.lt_trans h1 h2) hγβ, pihMapPre_eq ih h1 (Ord.lt_of_le_of_lt hδγ hγβ),
        pihMapPre_eq ih h2 hγβ, Category.assoc (pihBridge ih h1 _),
        ← Category.assoc ((ih δ _).1.map _ _), ← Category.assoc (pihBridge ih h1 _),
        pihBridge_nat ih h1 h2 hγβ, Category.assoc, ← (ih γ hγβ).1.map_comp]
    · rw [pihMapPre_id, Category.comp_id]
  · rw [pihMapPre_id, Category.id_comp]

private noncomputable def pihStepPre {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    F.obj (pihObj ih (Ord.lt_trans hδγ hγβ)) ⟶ pihObj ih hγβ :=
  F.map (pihBridge ih hδγ hγβ) ≫ (ih γ hγβ).1.step hδγ (Ord.lt_succ_iff.2 le_rfl)
private theorem pihStepPre_nat {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    F.map (pihMapPre ih (le_of_lt hεδ) (Ord.lt_trans hδγ hγβ)) ≫ pihStepPre ih hδγ hγβ =
      pihStepPre ih (Ord.lt_trans hεδ hδγ) hγβ := by
  dsimp [pihStepPre]
  rw [pihMapPre_eq ih hεδ (Ord.lt_trans hδγ hγβ), F.map_comp, ← F.map_comp,
    ← Category.assoc (F.map _), ← F.map_comp, Category.assoc (pihBridge ih hεδ _),
    pihBridge_nat ih hεδ hδγ hγβ, F.map_comp, Category.assoc,
    (ih γ hγβ).1.step_natural hεδ hδγ (Ord.lt_succ_iff.2 le_rfl)]
private theorem pihStepPre_comp {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    pihStepPre ih hεδ (Ord.lt_trans hδγ hγβ) ≫ pihMapPre ih (le_of_lt hδγ) hγβ =
      pihStepPre ih (Ord.lt_trans hεδ hδγ) hγβ := by
  dsimp [pihStepPre]
  rw [pihMapPre_eq ih hδγ hγβ, ← Category.assoc, Category.assoc (F.map (pihBridge ih hεδ _)),
    pihBridge_step ih hεδ hδγ hγβ, ← Category.assoc, ← F.map_comp,
    pihBridge_comp ih hεδ hδγ hγβ, Category.assoc,
    (ih γ hγβ).1.step_comp hεδ hδγ (Ord.lt_succ_iff.2 le_rfl)]
private theorem pihStepPre_pointed {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    η.app (pihObj ih (Ord.lt_trans hδγ hγβ)) ≫ pihStepPre ih hδγ hγβ =
      pihMapPre ih (le_of_lt hδγ) hγβ := by
  dsimp [pihStepPre]
  rw [← Category.assoc, ← eta_naturality η (pihBridge ih hδγ hγβ), Category.assoc,
    (ih γ hγβ).1.pointed hδγ (Ord.lt_succ_iff.2 le_rfl), pihMapPre_eq ih hδγ hγβ]

/-- The pointed algebraic chain of length `β` assembled from the induction hypothesis `ih`. -/
private noncomputable abbrev pihChain {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) : PointedAlgebraicChain F η β where
  obj _ hγ := pihObj ih hγ
  map := pihMapPre ih
  map_id _ hγ := pihMapPre_id ih hγ
  map_comp := pihMapPre_comp ih
  step := pihStepPre ih
  step_natural := pihStepPre_nat ih
  step_comp := pihStepPre_comp ih
  pointed := pihStepPre_pointed ih

private noncomputable abbrev pihDiag {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) : ShapeD β ⥤ C :=
  (pihChain ih).stepDiagram le_rfl

private theorem pihIso_inv_hom_app {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ζ ε δ γ : Ord.{w}}
    (hζε : ζ < ε) (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (pihIso ih (Ord.lt_trans hεδ hδγ) hγβ).inv.app ζ hζε ≫
        (pihIso ih hεδ (Ord.lt_trans hδγ hγβ)).hom.app ζ hζε =
      (pihIso ih hδγ hγβ).inv.app ζ (Ord.lt_trans hζε hεδ) := by
  have hinv_comp :
      ((pihIso ih (Ord.lt_trans hεδ hδγ) hγβ).inv.restrict (le_rfl : ε ≤ ε)) ≫
        (pihIso ih hεδ (Ord.lt_trans hδγ hγβ)).hom =
        { app := fun ξ hξ ↦ (pihIso ih hδγ hγβ).inv.app ξ (Ord.lt_trans hξ hεδ)
          naturality := fun h1 h2 ↦
            (pihIso ih hδγ hγβ).inv.naturality h1 (Ord.lt_trans h2 hεδ)
          step_comm := fun h1 h2 ↦
            (pihIso ih hδγ hγβ).inv.step_comm h1 (Ord.lt_trans h2 hεδ) } := by
    have : Subsingleton
        (((ih γ hγβ).1.restrict (lt_succ_of_lt_ord (Ord.lt_trans hεδ hδγ))).restrict
            (le_rfl : ε ≤ ε) ⟶
          (ih δ (Ord.lt_trans hδγ hγβ)).1.restrict (lt_succ_of_lt_ord hεδ)) :=
      (PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration
        (PointedAlgebraicChain.IsPointedProgressiveIteration.restrict
          (PointedAlgebraicChain.IsPointedProgressiveIteration.restrict
            (ih γ hγβ).2 (lt_succ_of_lt_ord (Ord.lt_trans hεδ hδγ)))
          (le_rfl : ε ≤ ε)) _).2
    exact Subsingleton.elim _ _
  exact congrArg (fun g ↦ g.app ζ hζε) hinv_comp

private theorem pihInvAt_comp_bridge {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    pihInvAt ih (Ord.lt_trans hεδ hδγ) hγβ ≫ pihBridge ih hεδ (Ord.lt_trans hδγ hγβ) =
      (pihIso ih hδγ hγβ).inv.app ε hεδ := by
  obtain ⟨hc⟩ := (ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 (Or.inl (Ord.lt_trans hεδ hδγ)))
  refine hc.hom_ext fun ζ ↦ ?_
  dsimp [PointedAlgebraicChain.stepCocone]
  rw [← Category.assoc, pihInvAt_step ih ζ.lt (Ord.lt_trans hεδ hδγ) hγβ, Category.assoc,
    pihBridge_step ih ζ.lt hεδ (Ord.lt_trans hδγ hγβ), ← Category.assoc, ← F.map_comp,
    pihIso_inv_hom_app ih ζ.lt hεδ hδγ hγβ]
  exact ((pihIso ih hδγ hγβ).inv.step_comm ζ.lt hεδ).symm

private theorem pihInvAt_nat {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ).1.map (le_of_lt hεδ) (Ord.lt_succ_iff.2 (Or.inl hδγ)) ≫ pihInvAt ih hδγ hγβ =
      pihInvAt ih (Ord.lt_trans hεδ hδγ) hγβ ≫
        pihMapPre ih (le_of_lt hεδ) (Ord.lt_trans hδγ hγβ) := by
  obtain ⟨hc⟩ := (ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 (Or.inl (Ord.lt_trans hεδ hδγ)))
  refine hc.hom_ext fun ζ ↦ ?_
  dsimp [PointedAlgebraicChain.stepCocone]
  rw [← Category.assoc, (ih γ hγβ).1.step_comp ζ.lt hεδ (Ord.lt_succ_iff.2 (Or.inl hδγ)),
    pihInvAt_step ih (Ord.lt_trans ζ.lt hεδ) hδγ hγβ, ← Category.assoc,
    pihInvAt_step ih ζ.lt (Ord.lt_trans hεδ hδγ) hγβ, Category.assoc,
    pihMapPre_eq ih hεδ (Ord.lt_trans hδγ hγβ),
    ← Category.assoc ((ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).1.step ζ.lt _),
    pihBridge_step ih ζ.lt hεδ (Ord.lt_trans hδγ hγβ), Category.assoc,
    (ih δ (Ord.lt_trans hδγ hγβ)).1.step_comp ζ.lt hεδ (Ord.lt_succ_iff.2 le_rfl),
    ← Category.assoc, ← F.map_comp, pihIso_inv_hom_app ih ζ.lt hεδ hδγ hγβ]

variable [HasColimitsOfSize.{w, w} C]

private noncomputable abbrev pihColimit {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) : C :=
  have : HasColimitsOfShape (ShapeD β) C := SmallShapeD.hasColimitsOfShape_shapeD β
  colimit (pihDiag ih)
private noncomputable def pihStepTo {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {γ : Ord.{w}} (hγβ : γ < β) :
    F.obj (pihObj ih hγβ) ⟶ pihColimit ih :=
  have : HasColimitsOfShape (ShapeD β) C := SmallShapeD.hasColimitsOfShape_shapeD β
  colimit.ι (pihDiag ih) (ShapeD.mkOfLt γ hγβ)

private theorem pihStepTo_nat_zero {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (pihStepPre ih hδγ hγβ ≫ η.app (pihObj ih hγβ)) ≫ pihStepTo ih hγβ =
      pihStepTo ih (Ord.lt_trans hδγ hγβ) := by
  have : HasColimitsOfShape (ShapeD β) C := SmallShapeD.hasColimitsOfShape_shapeD β
  dsimp [pihStepTo, pihColimit]
  rw [← (pihChain ih).stepDiagramMap_homZero le_rfl
    (δ := ShapeD.mkOfLt δ (Ord.lt_trans hδγ hγβ)) (γ := ShapeD.mkOfLt γ hγβ) hδγ]
  exact colimit.w (pihDiag ih) (ShapeD.homZero
    (x := ShapeD.mkOfLt δ (Ord.lt_trans hδγ hγβ)) (y := ShapeD.mkOfLt γ hγβ) hδγ)

private theorem pihStepTo_nat_one {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    F.map (pihMapPre ih (le_of_lt hδγ) hγβ) ≫ pihStepTo ih hγβ =
      pihStepTo ih (Ord.lt_trans hδγ hγβ) := by
  have : HasColimitsOfShape (ShapeD β) C := SmallShapeD.hasColimitsOfShape_shapeD β
  dsimp [pihStepTo, pihColimit]
  rw [← (pihChain ih).stepDiagramMap_homOne le_rfl
    (δ := ShapeD.mkOfLt δ (Ord.lt_trans hδγ hγβ)) (γ := ShapeD.mkOfLt γ hγβ) hδγ]
  exact colimit.w (pihDiag ih) (ShapeD.homOne
    (x := ShapeD.mkOfLt δ (Ord.lt_trans hδγ hγβ)) (y := ShapeD.mkOfLt γ hγβ) hδγ)

/-- Definition `X_γ^β := η_{X_γ} ≫ x_γ^β` in the successor construction
(proof of Proposition ). -/
private noncomputable def pihMapTo {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {γ : Ord.{w}} (hγβ : γ < β) :
    pihObj ih hγβ ⟶ pihColimit ih :=
  η.app (pihObj ih hγβ) ≫ pihStepTo ih hγβ
private theorem pihMapTo_step {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    pihStepPre ih hδγ hγβ ≫ pihMapTo ih hγβ = pihStepTo ih (Ord.lt_trans hδγ hγβ) := by
  dsimp [pihMapTo]; rw [← Category.assoc]; exact pihStepTo_nat_zero ih hδγ hγβ
private theorem pihMapTo_comp {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    pihMapPre ih (le_of_lt hδγ) hγβ ≫ pihMapTo ih hγβ = pihMapTo ih (Ord.lt_trans hδγ hγβ) := by
  rw [← pihStepPre_pointed ih hδγ hγβ, Category.assoc, pihMapTo_step ih hδγ hγβ]; rfl

private noncomputable abbrev pExtendObj {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) (γ : Ord.{w}) (hγ : γ < Ord.succ β) : C :=
  if h : γ = β then pihColimit ih
  else pihObj ih (Or.resolve_right (Ord.lt_succ_iff.1 hγ) h)
private lemma pExtendObj_eq {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {γ : Ord.{w}} (hγ : γ < Ord.succ β) (h : γ = β) :
    pExtendObj ih γ hγ = pihColimit ih := dite_eq_left h
private lemma pExtendObj_ne {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {γ : Ord.{w}} (hγ : γ < Ord.succ β) (h : γ ≠ β) :
    pExtendObj ih γ hγ = pihObj ih (Or.resolve_right (Ord.lt_succ_iff.1 hγ) h) := dite_eq_right h

private noncomputable def pExtendMap {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β) :
    pExtendObj ih δ (Ord.lt_of_le_of_lt hδγ hγ) ⟶ pExtendObj ih γ hγ :=
  if hγeq : γ = β then
    if hδeq : δ = β then eqToHom (by rw [pExtendObj_eq ih _ hδeq, pExtendObj_eq ih _ hγeq])
    else
      let hδlt : δ < β := Or.resolve_right (Ord.lt_succ_iff.1 (Ord.lt_of_le_of_lt hδγ hγ)) hδeq
      eqToHom (pExtendObj_ne ih _ hδeq) ≫ pihMapTo ih hδlt ≫ eqToHom (pExtendObj_eq ih _ hγeq).symm
  else
    let hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    let hδeq : δ ≠ β := ne_of_lt (Ord.lt_of_le_of_lt hδγ hγlt)
    eqToHom (pExtendObj_ne ih _ hδeq) ≫ pihMapPre ih hδγ hγlt ≫
      eqToHom (pExtendObj_ne ih _ hγeq).symm
private lemma pExtendMap_eq_eq {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β)
    (hδeq : δ = β) (hγeq : γ = β) :
    pExtendMap ih hδγ hγ = eqToHom (by rw [pExtendObj_eq ih _ hδeq, pExtendObj_eq ih _ hγeq]) := by
  dsimp [pExtendMap]; rw [dite_eq_left hγeq, dite_eq_left hδeq]
private lemma pExtendMap_ne_eq {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β)
    (hδeq : δ ≠ β) (hγeq : γ = β) :
    pExtendMap ih hδγ hγ = eqToHom (pExtendObj_ne ih _ hδeq) ≫
      pihMapTo ih (Or.resolve_right (Ord.lt_succ_iff.1 (Ord.lt_of_le_of_lt hδγ hγ)) hδeq) ≫
      eqToHom (pExtendObj_eq ih _ hγeq).symm := by
  dsimp [pExtendMap]; rw [dite_eq_left hγeq, dite_eq_right hδeq]
private lemma pExtendMap_ne_ne {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β)
    (hγeq : γ ≠ β) :
    pExtendMap ih hδγ hγ = eqToHom (pExtendObj_ne ih _ (ne_of_lt (Ord.lt_of_le_of_lt hδγ
      (Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq)))) ≫
      pihMapPre ih hδγ (Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq) ≫
      eqToHom (pExtendObj_ne ih _ hγeq).symm := by
  dsimp [pExtendMap]; rw [dite_eq_right hγeq]
private lemma pExtendMap_id {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) (γ : Ord.{w}) (hγ : γ < Ord.succ β) :
    pExtendMap ih (le_refl γ) hγ = 𝟙 (pExtendObj ih γ hγ) := by
  by_cases hγeq : γ = β
  · rw [pExtendMap_eq_eq ih (le_refl γ) hγ hγeq hγeq, eqToHom_refl]
  · rw [pExtendMap_ne_ne ih (le_refl γ) hγ hγeq, pihMapPre_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]

private noncomputable def pExtendStep {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β) :
    F.obj (pExtendObj ih δ (Ord.lt_trans hδγ hγ)) ⟶ pExtendObj ih γ hγ :=
  if hγeq : γ = β then
    let hδlt : δ < β := hγeq ▸ hδγ
    eqToHom (congrArg F.obj (pExtendObj_ne ih _ (ne_of_lt hδlt))) ≫
      pihStepTo ih hδlt ≫ eqToHom (pExtendObj_eq ih _ hγeq).symm
  else
    let hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    eqToHom (congrArg F.obj (pExtendObj_ne ih _ (ne_of_lt (Ord.lt_trans hδγ hγlt)))) ≫
      pihStepPre ih hδγ hγlt ≫ eqToHom (pExtendObj_ne ih _ hγeq).symm
private lemma pExtendStep_eq {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β)
    (hγeq : γ = β) :
    pExtendStep ih hδγ hγ =
      eqToHom (congrArg F.obj (pExtendObj_ne ih _ (ne_of_lt (hγeq ▸ hδγ)))) ≫
        pihStepTo ih (hγeq ▸ hδγ) ≫ eqToHom (pExtendObj_eq ih _ hγeq).symm := by
  dsimp [pExtendStep]; rw [dite_eq_left hγeq]
private lemma pExtendStep_ne {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β)
    (hγeq : γ ≠ β) :
    pExtendStep ih hδγ hγ = eqToHom (congrArg F.obj (pExtendObj_ne ih _ (ne_of_lt (Ord.lt_trans hδγ
      (Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq))))) ≫
      pihStepPre ih hδγ (Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq) ≫
      eqToHom (pExtendObj_ne ih _ hγeq).symm := by
  dsimp [pExtendStep]; rw [dite_eq_right hγeq]

private lemma pExtendStep_natural {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ)
    (hγ : γ < Ord.succ β) :
    F.map (pExtendMap ih (le_of_lt hεδ) (Ord.lt_trans hδγ hγ)) ≫ pExtendStep ih hδγ hγ =
      pExtendStep ih (Ord.lt_trans hεδ hδγ) hγ := by
  by_cases hγeq : γ = β
  · have hδlt : δ < β := hγeq ▸ hδγ
    rw [pExtendMap_ne_ne ih _ _ (ne_of_lt hδlt), pExtendStep_eq ih _ _ hγeq,
      pExtendStep_eq ih _ _ hγeq]
    simp only [F.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    congr 1; rw [← Category.assoc, pihStepTo_nat_one ih hεδ hδlt]
  · have hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    rw [pExtendMap_ne_ne ih _ _ (ne_of_lt (Ord.lt_trans hδγ hγlt)),
      pExtendStep_ne ih _ _ hγeq, pExtendStep_ne ih _ _ hγeq]
    simp only [F.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    congr 1; rw [← Category.assoc, pihStepPre_nat ih hεδ hδγ hγlt]

private lemma pExtendStep_comp {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ)
    (hγ : γ < Ord.succ β) :
    pExtendStep ih hεδ (Ord.lt_trans hδγ hγ) ≫ pExtendMap ih (le_of_lt hδγ) hγ =
      pExtendStep ih (Ord.lt_trans hεδ hδγ) hγ := by
  by_cases hγeq : γ = β
  · have hδlt : δ < β := hγeq ▸ hδγ
    rw [pExtendStep_ne ih _ _ (ne_of_lt hδlt), pExtendMap_ne_eq ih _ _ (ne_of_lt hδlt) hγeq,
      pExtendStep_eq ih _ _ hγeq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1; rw [← Category.assoc]; congr 1; exact pihMapTo_step ih hεδ hδlt
  · have hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    rw [pExtendStep_ne ih _ _ (ne_of_lt (Ord.lt_trans hδγ hγlt)),
      pExtendMap_ne_ne ih _ _ hγeq, pExtendStep_ne ih _ _ hγeq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1; rw [← Category.assoc, pihStepPre_comp ih hεδ hδγ hγlt]

private lemma pExtend_pointed {F : C ⥤ C} {η : 𝟭 C ⟶ F} {β : Ord.{w}}
    (ih : PointedChainIH F η β) {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β) :
    η.app (pExtendObj ih δ (Ord.lt_trans hδγ hγ)) ≫ pExtendStep ih hδγ hγ =
      pExtendMap ih (le_of_lt hδγ) hγ := by
  by_cases hγeq : γ = β
  · have hδlt : δ < β := hγeq ▸ hδγ
    rw [pExtendStep_eq ih hδγ hγ hγeq,
      pExtendMap_ne_eq ih (le_of_lt hδγ) hγ (ne_of_lt hδlt) hγeq, ← Category.assoc,
      ← eqToHom_map F (pExtendObj_ne ih _ (ne_of_lt hδlt)),
      ← eta_naturality η (eqToHom (pExtendObj_ne ih _ (ne_of_lt hδlt)))]
    dsimp [pihMapTo]; simp only [Category.assoc]
  · have hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    have hδlt : δ < β := Ord.lt_trans hδγ hγlt
    rw [pExtendStep_ne ih hδγ hγ hγeq, pExtendMap_ne_ne ih (le_of_lt hδγ) hγ hγeq,
      ← Category.assoc, ← eqToHom_map F (pExtendObj_ne ih _ (ne_of_lt hδlt)),
      ← eta_naturality η (eqToHom (pExtendObj_ne ih _ (ne_of_lt hδlt)))]
    simp only [Category.assoc]
    congr 1; rw [← Category.assoc, pihStepPre_pointed ih hδγ hγlt]

private noncomputable abbrev pExtendChainSucc (F : C ⥤ C) (η : 𝟭 C ⟶ F) (β : Ord.{w})
    (ih : PointedChainIH F η β) : PointedAlgebraicChain F η (Ord.succ β) where
  obj := pExtendObj ih
  map := pExtendMap ih
  map_id := pExtendMap_id ih
  map_comp hδγ hγβ hβ := PointedAlgebraicChain.map_comp_of_step
    (pExtendMap_id ih) (pExtendStep_comp ih) (pExtend_pointed ih) hδγ hγβ hβ
  step := pExtendStep ih
  step_natural := pExtendStep_natural ih
  step_comp := pExtendStep_comp ih
  pointed := pExtend_pointed ih

private theorem pExtendChainSucc_isPointedProgressiveIteration (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (β : Ord.{w}) (ih : PointedChainIH F η β) :
    (pExtendChainSucc F η β ih).IsPointedProgressiveIteration := by
  intro γ hγs
  by_cases hγeq : γ = β
  · subst hγeq
    have : HasColimitsOfShape (ShapeD γ) C := SmallShapeD.hasColimitsOfShape_shapeD γ
    have hObjEq (δ : ShapeD γ) :
        pihObj ih δ.lt = pExtendObj ih δ.val (Ord.lt_of_lt_of_le δ.lt (le_of_lt hγs)) :=
      (pExtendObj_ne ih (Ord.lt_of_lt_of_le δ.lt (le_of_lt hγs)) (ne_of_lt δ.lt)).symm
    let diagIso : pihDiag ih ≅ (pExtendChainSucc F η γ ih).stepDiagram (le_of_lt hγs) :=
      NatIso.ofComponents (F := pihDiag ih)
        (G := (pExtendChainSucc F η γ ih).stepDiagram (le_of_lt hγs))
        (fun δ ↦ eqToIso (congrArg F.obj (hObjEq δ))) fun {ε δ} f ↦ by
          by_cases hεδ : ε.val < δ.val
          · dsimp [PointedAlgebraicChain.stepDiagramMap]; rw [dite_eq_left hεδ, dite_eq_left hεδ]
            rcases f with ⟨⟨_ | _⟩⟩ <;> dsimp
            · rw [pExtendStep_ne ih hεδ _ (ne_of_lt δ.lt)]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              rw [← eqToHom_map F (hObjEq δ), ← eta_naturality η (eqToHom (hObjEq δ))]
            · rw [pExtendMap_ne_ne ih (le_of_lt hεδ) _ (ne_of_lt δ.lt), F.map_comp,
                F.map_comp, eqToHom_map, eqToHom_map]
              simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          · have heeq : ε = δ := ShapeD.eq_of_not_lt f hεδ; subst heeq
            rw [ShapeD.hom_self_eq_id f, Functor.map_id, Functor.map_id,
              Category.id_comp, Category.comp_id]
    let isoCoc : (Cocone.precompose diagIso.inv).obj (colimit.cocone (pihDiag ih)) ≅
        (pExtendChainSucc F η γ ih).stepCocone hγs :=
      Cocone.ext (eqToIso (pExtendObj_eq ih hγs rfl).symm) fun δ ↦ by
        dsimp [Cocone.precompose, diagIso, PointedAlgebraicChain.stepCocone]
        rw [pExtendStep_eq ih δ.lt hγs rfl, Category.assoc]; rfl
    exact ⟨(IsColimit.equivOfNatIsoOfIso diagIso _ _ isoCoc) (colimit.isColimit (pihDiag ih))⟩
  · have hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγs) hγeq
    obtain ⟨hc⟩ := (ih γ hγlt).2 (hβα := Ord.lt_succ_iff.2 le_rfl)
    have hObjEq (δ : ShapeD γ) :
        pihObj ih (Ord.lt_trans δ.lt hγlt) =
          pExtendObj ih δ.val (Ord.lt_of_lt_of_le δ.lt (le_of_lt hγs)) :=
      (pExtendObj_ne ih (Ord.lt_of_lt_of_le δ.lt (le_of_lt hγs))
        (ne_of_lt (Ord.lt_trans δ.lt hγlt))).symm
    let compIso (δ : ShapeD γ) :
        (ih γ hγlt).1.obj δ.val (Ord.lt_succ_iff.2 (Or.inl δ.lt)) ≅
          pExtendObj ih δ.val (Ord.lt_of_lt_of_le δ.lt (le_of_lt hγs)) :=
      { hom := pihInvAt ih δ.lt hγlt, inv := pihBridge ih δ.lt hγlt,
        hom_inv_id := pihInvAt_bridge ih δ.lt hγlt,
        inv_hom_id := pihBridge_invAt ih δ.lt hγlt } ≪≫ eqToIso (hObjEq δ)
    let diagIso : (ih γ hγlt).1.stepDiagram (le_of_lt (Ord.lt_succ_iff.2 le_rfl)) ≅
        (pExtendChainSucc F η β ih).stepDiagram (le_of_lt hγs) :=
      NatIso.ofComponents
        (F := (ih γ hγlt).1.stepDiagram (le_of_lt (Ord.lt_succ_iff.2 le_rfl)))
        (G := (pExtendChainSucc F η β ih).stepDiagram (le_of_lt hγs))
        (fun δ ↦ F.mapIso (compIso δ)) fun {ε δ} f ↦ by
          by_cases hεδ : ε.val < δ.val
          · have hδβ : δ.val < β := Ord.lt_trans δ.lt hγlt
            dsimp [PointedAlgebraicChain.stepDiagramMap, compIso]
            rw [dite_eq_left hεδ, dite_eq_left hεδ]
            rcases f with ⟨⟨_ | _⟩⟩ <;> dsimp
            · have hδs : δ.val < Ord.succ β := Ord.lt_of_lt_of_le δ.lt (le_of_lt hγs)
              rw [pExtendStep_ne ih hεδ hδs (ne_of_lt hδβ), F.map_comp, F.map_comp,
                Category.assoc, ← Category.assoc (η.app _),
                ← eta_naturality η (pihInvAt ih δ.lt hγlt), Category.assoc,
                ← Category.assoc ((ih γ hγlt).1.step _ _), pihInvAt_step ih hεδ δ.lt hγlt,
                Category.assoc, Category.assoc, ← eta_naturality η (eqToHom (hObjEq δ)),
                eqToHom_map, ← Category.assoc (eqToHom _), ← Category.assoc (eqToHom _),
                eqToHom_trans, eqToHom_refl, Category.id_comp]
              dsimp [pihStepPre]
              simp only [← Category.assoc, ← F.map_comp, pihInvAt_comp_bridge ih hεδ δ.lt hγlt]
            · rw [pExtendMap_ne_ne ih (le_of_lt hεδ) _ (ne_of_lt hδβ), F.map_comp,
                F.map_comp, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map,
                ← Category.assoc (F.map ((ih γ hγlt).1.map _ _)), ← F.map_comp,
                pihInvAt_nat ih hεδ δ.lt hγlt, F.map_comp]
              simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
                Category.id_comp]
          · have heeq : ε = δ := ShapeD.eq_of_not_lt f hεδ; subst heeq
            rw [ShapeD.hom_self_eq_id f, Functor.map_id, Functor.map_id,
              Category.id_comp, Category.comp_id]
    let isoCoc : (Cocone.precompose diagIso.inv).obj
        ((ih γ hγlt).1.stepCocone (Ord.lt_succ_iff.2 le_rfl)) ≅
        (pExtendChainSucc F η β ih).stepCocone hγs :=
      Cocone.ext (eqToIso (pExtendObj_ne ih hγs hγeq).symm) fun δ ↦ by
        dsimp [Cocone.precompose, diagIso, compIso, PointedAlgebraicChain.stepCocone]
        change (F.map (eqToHom (hObjEq δ).symm ≫ pihBridge ih δ.lt hγlt) ≫
          (ih γ hγlt).1.step δ.lt _) ≫ eqToHom (pExtendObj_ne ih hγs hγeq).symm = _
        rw [pExtendStep_ne ih δ.lt hγs hγeq, F.map_comp, eqToHom_map]
        dsimp [pihStepPre]; simp only [Category.assoc]
    exact ⟨(IsColimit.equivOfNatIsoOfIso diagIso _ _ isoCoc) hc⟩

private noncomputable def globalPointedChainSucc (F : C ⥤ C) (η : 𝟭 C ⟶ F) :
    ∀ (β : Ord.{w}),
      { X : PointedAlgebraicChain F η (Ord.succ β) // X.IsPointedProgressiveIteration } :=
  WellFounded.fix Ord.wellFounded_lt fun β ih ↦
    ⟨pExtendChainSucc F η β ih, pExtendChainSucc_isPointedProgressiveIteration F η β ih⟩

/-- Canonical pointed progressive iteration of `(F, η)` over any constructive ordinal `α : Ord.{w}`
(Proposition ). -/
noncomputable def globalPointedProgressiveChain (F : C ⥤ C) (η : 𝟭 C ⟶ F) (α : Ord.{w}) :
    PointedAlgebraicChain F η α :=
  (globalPointedChainSucc F η α).1.restrict (le_succ_ord α)

theorem isPointedProgressiveIteration_globalPointedProgressiveChain
    (F : C ⥤ C) (η : 𝟭 C ⟶ F) (α : Ord.{w}) :
    (globalPointedProgressiveChain F η α).IsPointedProgressiveIteration :=
  PointedAlgebraicChain.IsPointedProgressiveIteration.restrict
    (X := (globalPointedChainSucc F η α).1) (globalPointedChainSucc F η α).2 (le_succ_ord α)

/-- Proposition : for every ordinal `α`, there exists
a pointed progressive iteration of `(F, η)` over `α`, and any two pointed progressive iterations
over `α` are uniquely isomorphic. -/
theorem existsUnique_pointedProgressiveIteration (F : C ⥤ C) (η : 𝟭 C ⟶ F) (α : Ord.{w}) :
    (∃ X : PointedAlgebraicChain F η α, X.IsPointedProgressiveIteration) ∧
      ∀ {X Y : PointedAlgebraicChain F η α},
        X.IsPointedProgressiveIteration → Y.IsPointedProgressiveIteration →
        Nonempty (X ≅ Y) ∧ Subsingleton (X ⟶ Y) :=
  ⟨⟨globalPointedProgressiveChain F η α,
    isPointedProgressiveIteration_globalPointedProgressiveChain F η α⟩, fun {_ Y} hX hY ↦
    ⟨⟨pointedChainIsoOfProgressive hX hY⟩,
      (PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration hX Y).2⟩⟩

end Existence

/-! ### Constructive Initial Algebra Theorem for Pointed Endofunctors -/

section Convergence

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]

/-- Theorem : if `λ` is a limit ordinal and `F : C ⥤ C` preserves
colimits of shape `⇓ λ`, then the pointed endofunctor `(F, η)` admits an initial algebra. -/
theorem exists_isInitial_pointedAlgebra (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam)
    (F : C ⥤ C) (η : 𝟭 C ⟶ F) [PreservesColimitsOfShape (Ord.Downset lam) F] :
    ∃ I : PointedAlgebra F η, Nonempty (IsInitial I) := by
  have : HasColimitsOfShape (Ord.Downset lam) C := SmallDownset.hasColimitsOfShape_downset lam
  let X := globalPointedProgressiveChain F η lam
  have hX : X.IsPointedProgressiveIteration :=
    isPointedProgressiveIteration_globalPointedProgressiveChain F η lam
  let Iobj : C := colimit X.toFunctor
  let colFI : IsColimit (F.mapCocone (colimit.cocone X.toFunctor)) :=
    isColimitOfPreserves F (colimit.isColimit X.toFunctor)
  let witness : ∀ (β : Ord.Downset lam), { α : Ord.{w} // β.1 < α ∧ α < lam } := fun β ↦
    let hex := hlam β.1 β.2 β.1 β.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).1⟩
  let hLeg : ∀ (β : Ord.Downset lam), F.obj (X.obj β.1 β.2) ⟶ Iobj := fun β ↦
    X.step (witness β).2.1 (witness β).2.2 ≫
      colimit.ι X.toFunctor ⟨(witness β).1, (witness β).2.2⟩
  have hhLeg_eq : ∀ {β α : Ord.{w}} (hβα : β < α) (hal : α < lam),
      hLeg ⟨β, Ord.lt_trans hβα hal⟩ = X.step hβα hal ≫ colimit.ι X.toFunctor ⟨α, hal⟩ := by
    intro β α hβα hal
    let w := witness ⟨β, Ord.lt_trans hβα hal⟩
    obtain ⟨α'', ha''l, hwα'', hαα''⟩ := hlam w.1 w.2.2 α hal
    have hw1 : colimit.ι X.toFunctor ⟨w.1, w.2.2⟩ =
        X.map (le_of_lt hwα'') ha''l ≫ colimit.ι X.toFunctor ⟨α'', ha''l⟩ :=
      (colimit.w X.toFunctor (homOfLE (le_of_lt hwα'') :
        (⟨w.1, w.2.2⟩ : Ord.Downset lam) ⟶ ⟨α'', ha''l⟩)).symm
    have hw2 : colimit.ι X.toFunctor ⟨α, hal⟩ =
        X.map (le_of_lt hαα'') ha''l ≫ colimit.ι X.toFunctor ⟨α'', ha''l⟩ :=
      (colimit.w X.toFunctor (homOfLE (le_of_lt hαα'') :
        (⟨α, hal⟩ : Ord.Downset lam) ⟶ ⟨α'', ha''l⟩)).symm
    dsimp [hLeg]
    rw [hw1, hw2, ← Category.assoc, ← Category.assoc,
      X.step_comp w.2.1 hwα'' ha''l, X.step_comp hβα hαα'' ha''l]
  let cocFI : Cocone (X.toFunctor ⋙ F) :=
    Cocone.mk Iobj
      { app := hLeg, naturality := fun {γ β} f ↦ by
          dsimp; rw [Category.comp_id]
          rcases (leOfHom f).lt_or_eq with hlt | heq
          · let w := witness β
            rw [hhLeg_eq (Ord.lt_trans hlt w.2.1) w.2.2]; dsimp [hLeg]
            rw [← Category.assoc, X.step_natural hlt w.2.1 w.2.2]
          · subst heq; rw [X.map_id, F.map_id, Category.id_comp] }
  let istr : F.obj Iobj ⟶ Iobj := colFI.desc cocFI
  have histr_sq : ∀ {β α : Ord.{w}} (hβα : β < α) (hal : α < lam),
      F.map (colimit.ι X.toFunctor ⟨β, Ord.lt_trans hβα hal⟩) ≫ istr =
        X.step hβα hal ≫ colimit.ι X.toFunctor ⟨α, hal⟩ := fun hβα hal ↦ by
    have hfac := colFI.fac cocFI ⟨_, Ord.lt_trans hβα hal⟩
    dsimp [cocFI] at hfac; rw [hfac, hhLeg_eq hβα hal]
  let I : PointedAlgebra F η :=
    { a := Iobj, str := istr
      unit := colimit.hom_ext fun ⟨γ, hγl⟩ ↦ by
        obtain ⟨α, hal, hγα, _⟩ := hlam γ hγl γ hγl
        rw [Category.comp_id, ← Category.assoc, eta_naturality η (colimit.ι X.toFunctor ⟨γ, hγl⟩),
          Category.assoc, histr_sq hγα hal, ← Category.assoc, X.pointed hγα hal,
          colimit.w X.toFunctor (homOfLE (le_of_lt hγα) :
            (⟨γ, hγl⟩ : Ord.Downset lam) ⟶ ⟨α, hal⟩)] }
  let descOf : ∀ (Y : PointedAlgebra F η), I ⟶ Y := fun Y ↦
    let φ : X ⟶ PointedAlgebraicChain.constChain F η lam Y :=
      (PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration hX
        (PointedAlgebraicChain.constChain F η lam Y)).1.some
    let cocY : Cocone X.toFunctor :=
      Cocone.mk Y.a
        { app := fun β ↦ φ.app β.1 β.2, naturality := fun {γ β} f ↦ by
            dsimp; rw [Category.comp_id]
            have hnat := φ.naturality (leOfHom f) β.2
            rw [Category.comp_id] at hnat; exact hnat }
    { f := colimit.desc X.toFunctor cocY
      h := colFI.hom_ext fun ⟨β, hβl⟩ ↦ by
        dsimp [I]; obtain ⟨α, hal, hβα, _⟩ := hlam β hβl β hβl
        rw [← Category.assoc, ← Category.assoc (F.map _), histr_sq hβα hal,
          Category.assoc (X.step hβα hal), colimit.ι_desc cocY ⟨α, hal⟩, ← F.map_comp,
          colimit.ι_desc cocY ⟨β, hβl⟩]
        exact (φ.step_comm hβα hal).symm }
  refine ⟨I, ⟨@IsInitial.ofUnique _ _ I fun Y ↦ ⟨⟨descOf Y⟩, fun ψ ↦ ?_⟩⟩⟩
  have hInitChain := PointedAlgebraicChain.isInitial_of_isPointedProgressiveIteration hX
    (PointedAlgebraicChain.constChain F η lam Y)
  ext ⟨β, hβl⟩
  change colimit.ι X.toFunctor ⟨β, hβl⟩ ≫ ψ.f = colimit.ι X.toFunctor ⟨β, hβl⟩ ≫ (descOf Y).f
  dsimp [descOf]; rw [colimit.ι_desc]
  let ψChain : X ⟶ PointedAlgebraicChain.constChain F η lam Y :=
    { app := fun γ hγ ↦ colimit.ι X.toFunctor ⟨γ, hγ⟩ ≫ ψ.f
      naturality := fun {γ β} hδγ hγ ↦ by
        change X.map hδγ hγ ≫ colimit.ι X.toFunctor ⟨β, hγ⟩ ≫ ψ.f =
          (colimit.ι X.toFunctor ⟨γ, Ord.lt_of_le_of_lt hδγ hγ⟩ ≫ ψ.f) ≫ 𝟙 Y.a
        rw [Category.comp_id, ← Category.assoc, colimit.w X.toFunctor (homOfLE hδγ :
          (⟨γ, Ord.lt_of_le_of_lt hδγ hγ⟩ : Ord.Downset lam) ⟶ ⟨β, hγ⟩)]
      step_comm := fun {γ β} hδγ hγ ↦ by
        change X.step hδγ hγ ≫ colimit.ι X.toFunctor ⟨β, hγ⟩ ≫ ψ.f =
          F.map (colimit.ι X.toFunctor ⟨γ, Ord.lt_trans hδγ hγ⟩ ≫ ψ.f) ≫ Y.str
        rw [F.map_comp, Category.assoc, ψ.h, ← Category.assoc]
        dsimp only [I]; rw [← Category.assoc, histr_sq hδγ hγ] }
  exact congrArg (fun g ↦ g.app β hβl) (hInitChain.2.allEq ψChain hInitChain.1.some)

/-- Non-vacuity witness for `exists_isInitial_pointedAlgebra`: in `Type 0` (which has small
colimits), for the limit ordinal `Ord.omega` and any `⇓ Ord.omega`-cocontinuous pointed
endofunctor `(F, η)` on `Type 0` (e.g. `F X = Option X` with `η.app X = Option.some`), the
hypotheses of `exists_isInitial_pointedAlgebra` are jointly satisfied and yield an initial
pointed `(F, η)`-algebra. -/
theorem exists_isInitial_pointedAlgebra_omega_type
    (F : Type 0 ⥤ Type 0) (η : 𝟭 (Type 0) ⟶ F)
    [PreservesColimitsOfShape (Ord.Downset Ord.omega.{0}) F] :
    ∃ I : PointedAlgebra F η, Nonempty (IsInitial I) :=
  exists_isInitial_pointedAlgebra Ord.omega.{0} Ord.isLimitOrdinal_omega.{0} F η

end Convergence
end PointedChains
end Papers.arxiv_2607_25460
