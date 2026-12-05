module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kiyoshi Hashimoto, Alexanna Little
   Berg, Priyaa Varshinee Srinivasan, "Categorical Message Passing Language (CaMPL) for
   programmers", arXiv:2605.09491, https://arxiv.org/abs/2605.09491. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Fin

/-!
# Linearly Distributive Categories and Linear Actegories

This module formalizes the categorical structures underlying the message-passing logic of CaMPL
as described in Section 1 of *Categorical Message Passing Language (CaMPL) for programmers*
(`arXiv:2605.09491`, lines 180–194):

- `ParMonoidalStruct`: a second monoidal structure `(⅋, ⊥)` (cotensor / par) on a category.
- `LinearlyDistributiveCategory`: a category equipped with tensor `(⊗, ⊤)` and par `(⅋, ⊥)`
  monoidal structures connected by natural linear distributors `δL` and `δR` (not required to be
  isomorphisms).
- `LinearActegory`: a monoidal category `M` acting covariantly (`MonoidalLeftAction M X`) and
  contravariantly (`MonoidalLeftAction Mᵒᵖ X`) on a linearly distributive category `X`, with
  action distributors and the `Put ⊣ Get` message-passing adjunction.
- `plugCompose`: linear cut composition built from the linear distributor `δR`.
- `BoolAlgObj`: a concrete non-degenerate family of linearly distributive categories and linear
  actegories over any `BooleanAlgebra B`, instantiated on `Finset (Fin 2)` to witness that `⊗ ≠ ⅋`,
  the covariant and contravariant actions are distinct, and `δL` and `δR` are not isomorphisms.

All definitions and theorems live inside `namespace Papers.arxiv_2605_09491` and are proved
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped MonoidalLeftAction

universe u v u₁ v₁ u₂ v₂

/-- A secondary monoidal structure `(⅋, ⊥)` (par / cotensor) on a category `X`, kept distinct from
the primary `MonoidalCategory X` tensor structure `(⊗, ⊤)`. -/
class ParMonoidalStruct (X : Type u) [Category.{v} X] where
  /-- The par (cotensor) product on objects. -/
  parObj : X → X → X
  /-- The par monoidal unit `⊥`. -/
  parUnit : X
  /-- Left whiskering for the par product. -/
  parWhiskerLeft (A : X) {B C : X} (f : B ⟶ C) : parObj A B ⟶ parObj A C
  /-- Right whiskering for the par product. -/
  parWhiskerRight {A B : X} (f : A ⟶ B) (C : X) : parObj A C ⟶ parObj B C
  /-- Bifunctorial action of par on morphisms. -/
  parHom {A₁ B₁ A₂ B₂ : X} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) : parObj A₁ A₂ ⟶ parObj B₁ B₂ :=
    parWhiskerRight f A₂ ≫ parWhiskerLeft B₁ g
  /-- Associator isomorphism `(A ⅋ B) ⅋ C ≅ A ⅋ (B ⅋ C)`. -/
  parAssoc (A B C : X) : parObj (parObj A B) C ≅ parObj A (parObj B C)
  /-- Left unitor isomorphism `⊥ ⅋ A ≅ A`. -/
  parLeftUnitor (A : X) : parObj parUnit A ≅ A
  /-- Right unitor isomorphism `A ⅋ ⊥ ≅ A`. -/
  parRightUnitor (A : X) : parObj A parUnit ≅ A
  /-- Decomposition of `parHom` into right and left whiskering. -/
  parHom_def {A₁ B₁ A₂ B₂ : X} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
      parHom f g = parWhiskerRight f A₂ ≫ parWhiskerLeft B₁ g := by
    cat_disch
  /-- Left whiskering preserves identities. -/
  parWhiskerLeft_id (A B : X) : parWhiskerLeft A (𝟙 B) = 𝟙 (parObj A B) := by
    cat_disch
  /-- Right whiskering preserves identities. -/
  parWhiskerRight_id (A B : X) : parWhiskerRight (𝟙 A) B = 𝟙 (parObj A B) := by
    cat_disch
  /-- Bifunctoriality of `parHom` with respect to composition. -/
  parHom_comp {A₁ B₁ C₁ A₂ B₂ C₂ : X} (f₁ : A₁ ⟶ B₁) (f₂ : B₁ ⟶ C₁)
      (g₁ : A₂ ⟶ B₂) (g₂ : B₂ ⟶ C₂) :
      parHom (f₁ ≫ f₂) (g₁ ≫ g₂) = parHom f₁ g₁ ≫ parHom f₂ g₂ := by
    cat_disch
  /-- Naturality of the par associator. -/
  parAssoc_naturality {A₁ A₂ B₁ B₂ C₁ C₂ : X}
      (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) (h : C₁ ⟶ C₂) :
      parHom (parHom f g) h ≫ (parAssoc A₂ B₂ C₂).hom =
        (parAssoc A₁ B₁ C₁).hom ≫ parHom f (parHom g h) := by
    cat_disch
  /-- Naturality of the par left unitor. -/
  parLeftUnitor_naturality {A B : X} (f : A ⟶ B) :
      parWhiskerLeft parUnit f ≫ (parLeftUnitor B).hom = (parLeftUnitor A).hom ≫ f := by
    cat_disch
  /-- Naturality of the par right unitor. -/
  parRightUnitor_naturality {A B : X} (f : A ⟶ B) :
      parWhiskerRight f parUnit ≫ (parRightUnitor B).hom = (parRightUnitor A).hom ≫ f := by
    cat_disch
  /-- Pentagon coherence identity for the par monoidal structure. -/
  par_pentagon (A B C D : X) :
      parWhiskerRight (parAssoc A B C).hom D ≫ (parAssoc A (parObj B C) D).hom ≫
          parWhiskerLeft A (parAssoc B C D).hom =
        (parAssoc (parObj A B) C D).hom ≫ (parAssoc A B (parObj C D)).hom := by
    cat_disch
  /-- Triangle coherence identity for the par monoidal structure. -/
  par_triangle (A B : X) :
      (parAssoc A parUnit B).hom ≫ parWhiskerLeft A (parLeftUnitor B).hom =
        parWhiskerRight (parRightUnitor A).hom B := by
    cat_disch

/-- A linearly distributive category (Cockett–Seely 1997, cited in `arXiv:2605.09491` §1):
a category equipped with tensor `(⊗, ⊤)` and par `(⅋, ⊥)` monoidal structures linked by
natural linear distributors `δL` and `δR`, which need not be isomorphisms. -/
class LinearlyDistributiveCategory (X : Type u) [Category.{v} X] [MonoidalCategory X]
    extends ParMonoidalStruct X where
  /-- Left linear distributor `A ⊗ (B ⅋ C) ⟶ (A ⊗ B) ⅋ C`. -/
  distL (A B C : X) : A ⊗ parObj B C ⟶ parObj (A ⊗ B) C
  /-- Right linear distributor `(A ⅋ B) ⊗ C ⟶ A ⅋ (B ⊗ C)`. -/
  distR (A B C : X) : parObj A B ⊗ C ⟶ parObj A (B ⊗ C)
  /-- Naturality of `distL`. -/
  distL_naturality {A₁ A₂ B₁ B₂ C₁ C₂ : X}
      (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) (h : C₁ ⟶ C₂) :
      (f ⊗ₘ parHom g h) ≫ distL A₂ B₂ C₂ = distL A₁ B₁ C₁ ≫ parHom (f ⊗ₘ g) h := by
    cat_disch
  /-- Naturality of `distR`. -/
  distR_naturality {A₁ A₂ B₁ B₂ C₁ C₂ : X}
      (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) (h : C₁ ⟶ C₂) :
      (parHom f g ⊗ₘ h) ≫ distR A₂ B₂ C₂ = distR A₁ B₁ C₁ ≫ parHom f (g ⊗ₘ h) := by
    cat_disch
  /-- Tensor-unit coherence for `distL`. -/
  distL_tensorUnit (B C : X) :
      distL (𝟙_ X) B C ≫ parWhiskerRight (λ_ B).hom C = (λ_ (parObj B C)).hom := by
    cat_disch
  /-- Tensor-unit coherence for `distR`. -/
  distR_tensorUnit (A B : X) :
      distR A B (𝟙_ X) ≫ parWhiskerLeft A (ρ_ B).hom = (ρ_ (parObj A B)).hom := by
    cat_disch
  /-- Par-unit coherence for `distL`. -/
  distL_parUnit (A B : X) :
      (A ◁ (parRightUnitor B).inv) ≫ distL A B parUnit ≫ (parRightUnitor (A ⊗ B)).hom =
        𝟙 (A ⊗ B) := by
    cat_disch
  /-- Par-unit coherence for `distR`. -/
  distR_parUnit (B C : X) :
      ((parLeftUnitor B).inv ▷ C) ≫ distR parUnit B C ≫ (parLeftUnitor (B ⊗ C)).hom =
        𝟙 (B ⊗ C) := by
    cat_disch
  /-- Tensor-associativity coherence for `distL`. -/
  distL_assoc (A B C D : X) :
      (α_ A B (parObj C D)).hom ≫ (A ◁ distL B C D) ≫ distL A (B ⊗ C) D =
        distL (A ⊗ B) C D ≫ parWhiskerRight (α_ A B C).hom D := by
    cat_disch
  /-- Tensor-associativity coherence for `distR`. -/
  distR_assoc (A B C D : X) :
      (distR A B C ▷ D) ≫ distR A (B ⊗ C) D ≫ parWhiskerLeft A (α_ B C D).hom =
        (α_ (parObj A B) C D).hom ≫ distR A B (C ⊗ D) := by
    cat_disch
  /-- Par-associativity coherence for `distL`. -/
  distL_parAssoc (A B C D : X) :
      (A ◁ (parAssoc B C D).hom) ≫ distL A B (parObj C D) =
        distL A (parObj B C) D ≫ parWhiskerRight (distL A B C) D ≫
          (parAssoc (A ⊗ B) C D).hom := by
    cat_disch
  /-- Par-associativity coherence for `distR`. -/
  distR_parAssoc (A B C D : X) :
      ((parAssoc A B C).inv ▷ D) ≫ distR (parObj A B) C D =
        distR A (parObj B C) D ≫ parWhiskerLeft A (distR B C D) ≫
          (parAssoc A B (C ⊗ D)).inv := by
    cat_disch
  /-- Mixed interchange coherence between `distL` and `distR`. -/
  distL_distR_compat (A B C D : X) :
      (α_ A (parObj B C) D).inv ≫ (distL A B C ▷ D) ≫ distR (A ⊗ B) C D =
        (A ◁ distR B C D) ≫ distL A B (C ⊗ D) := by
    cat_disch

/-- A linear actegory (Cockett–Pastro 2007, cited in `arXiv:2605.09491` §1): a monoidal category
`M` acting covariantly (`Put`) and contravariantly (`Get`) on a linearly distributive category `X`,
equipped with action distributors over `⅋`/`⊗` and the `Put ⊣ Get` message-passing adjunction. -/
class LinearActegory (M : Type u₁) (X : Type u₂)
    [Category.{v₁} M] [MonoidalCategory M]
    [Category.{v₂} X] [MonoidalCategory X] [LinearlyDistributiveCategory X]
    [MonoidalLeftAction M X] [MonoidalLeftAction Mᵒᵖ X] where
  /-- Left distributor of the covariant action (`Put`) over par (`⅋`). -/
  covDistL (m : M) (A B : X) :
      m ⊙ₗ (ParMonoidalStruct.parObj A B) ⟶ ParMonoidalStruct.parObj (m ⊙ₗ A) B
  /-- Right distributor of the covariant action (`Put`) over par (`⅋`). -/
  covDistR (m : M) (A B : X) :
      m ⊙ₗ (ParMonoidalStruct.parObj A B) ⟶ ParMonoidalStruct.parObj A (m ⊙ₗ B)
  /-- Left distributor of the contravariant action (`Get`) over tensor (`⊗`). -/
  contraDistL (m : M) (A B : X) :
      ((Opposite.op m) ⊙ₗ A) ⊗ B ⟶ (Opposite.op m) ⊙ₗ (A ⊗ B)
  /-- Right distributor of the contravariant action (`Get`) over tensor (`⊗`). -/
  contraDistR (m : M) (A B : X) :
      A ⊗ ((Opposite.op m) ⊙ₗ B) ⟶ (Opposite.op m) ⊙ₗ (A ⊗ B)
  /-- Counit of the `Put ⊣ Get` adjunction: passing a message of type `m` forward. -/
  msgPass (m : M) (A : X) : m ⊙ₗ ((Opposite.op m) ⊙ₗ A) ⟶ A
  /-- Unit of the `Put ⊣ Get` adjunction. -/
  msgCoPass (m : M) (A : X) : A ⟶ (Opposite.op m) ⊙ₗ (m ⊙ₗ A)
  /-- Naturality of `covDistL`. -/
  covDistL_naturality {m₁ m₂ : M} {A₁ A₂ B₁ B₂ : X}
      (f : m₁ ⟶ m₂) (g : A₁ ⟶ A₂) (h : B₁ ⟶ B₂) :
      (f ⊙ₗₘ ParMonoidalStruct.parHom g h) ≫ covDistL m₂ A₂ B₂ =
        covDistL m₁ A₁ B₁ ≫ ParMonoidalStruct.parHom (f ⊙ₗₘ g) h := by
    cat_disch
  /-- Naturality of `contraDistL`. -/
  contraDistL_naturality {m₁ m₂ : M} {A₁ A₂ B₁ B₂ : X}
      (f : m₂ ⟶ m₁) (g : A₁ ⟶ A₂) (h : B₁ ⟶ B₂) :
      ((f.op ⊙ₗₘ g) ⊗ₘ h) ≫ contraDistL m₂ A₂ B₂ =
        contraDistL m₁ A₁ B₁ ≫ (f.op ⊙ₗₘ (g ⊗ₘ h)) := by
    cat_disch
  /-- Naturality of `msgPass` in the channel object `A`. -/
  msgPass_naturality (m : M) {A B : X} (f : A ⟶ B) :
      (m ⊴ₗ ((Opposite.op m) ⊴ₗ f)) ≫ msgPass m B = msgPass m A ≫ f := by
    cat_disch
  /-- Naturality of `msgCoPass` in the channel object `A`. -/
  msgCoPass_naturality (m : M) {A B : X} (f : A ⟶ B) :
      f ≫ msgCoPass m B = msgCoPass m A ≫ ((Opposite.op m) ⊴ₗ (m ⊴ₗ f)) := by
    cat_disch
  /-- First triangle identity of the `Put ⊣ Get` adjunction. -/
  msg_triangle_left (m : M) (A : X) :
      (m ⊴ₗ msgCoPass m A) ≫ msgPass m (m ⊙ₗ A) = 𝟙 (m ⊙ₗ A) := by
    cat_disch
  /-- Second triangle identity of the `Put ⊣ Get` adjunction. -/
  msg_triangle_right (m : M) (A : X) :
      msgCoPass m ((Opposite.op m) ⊙ₗ A) ≫ ((Opposite.op m) ⊴ₗ msgPass m A) =
        𝟙 ((Opposite.op m) ⊙ₗ A) := by
    cat_disch

/-- Categorical linear cut (`plug` composition) in a linearly distributive category:
plugs `f : A ⟶ B ⅋ C` into `g : C ⊗ D ⟶ E` along the shared channel `C` via `distR`. -/
def plugCompose {X : Type u} [Category.{v} X] [MonoidalCategory X]
    [LinearlyDistributiveCategory X] {A B C D E : X}
    (f : A ⟶ ParMonoidalStruct.parObj B C) (g : C ⊗ D ⟶ E) :
    A ⊗ D ⟶ ParMonoidalStruct.parObj B E :=
  (f ▷ D) ≫ LinearlyDistributiveCategory.distR B C D ≫ ParMonoidalStruct.parWhiskerLeft B g

/-- Symmetric left linear cut in a linearly distributive category using `distL`:
plugs `f : D ⟶ B ⅋ C` into `g : A ⊗ B ⟶ E` along the shared channel `B` via `distL`. -/
def plugComposeLeft {X : Type u} [Category.{v} X] [MonoidalCategory X]
    [LinearlyDistributiveCategory X] {A B C D E : X}
    (f : D ⟶ ParMonoidalStruct.parObj B C) (g : A ⊗ B ⟶ E) :
    A ⊗ D ⟶ ParMonoidalStruct.parObj E C :=
  (A ◁ f) ≫ LinearlyDistributiveCategory.distL A B C ≫ ParMonoidalStruct.parWhiskerRight g C

/-- Left-hand cut with the tensor identity simplifies to `distR` followed by whiskering. -/
theorem plugCompose_id_left {X : Type u} [Category.{v} X] [MonoidalCategory X]
    [LinearlyDistributiveCategory X] {B C D E : X} (g : C ⊗ D ⟶ E) :
    plugCompose (𝟙 (ParMonoidalStruct.parObj B C)) g =
      LinearlyDistributiveCategory.distR B C D ≫ ParMonoidalStruct.parWhiskerLeft B g := by
  simp [plugCompose]

/-- Right-hand cut with the tensor identity simplifies to right whiskering followed by `distR`. -/
theorem plugCompose_id_right {X : Type u} [Category.{v} X] [MonoidalCategory X]
    [LinearlyDistributiveCategory X] {A B C D : X}
    (f : A ⟶ ParMonoidalStruct.parObj B C) :
    plugCompose f (𝟙 (C ⊗ D)) = (f ▷ D) ≫ LinearlyDistributiveCategory.distR B C D := by
  simp [plugCompose, ParMonoidalStruct.parWhiskerLeft_id]

/-- Sending a message of type `m` along `Put(m | A)` and immediately receiving it along
`Get(m | B)` composes via `msgPass`. -/
theorem msgPass_comp_cov {M : Type u₁} {X : Type u₂}
    [Category.{v₁} M] [MonoidalCategory M]
    [Category.{v₂} X] [MonoidalCategory X] [LinearlyDistributiveCategory X]
    [MonoidalLeftAction M X] [MonoidalLeftAction Mᵒᵖ X] [LinearActegory M X]
    (m : M) {A B : X} (f : A ⟶ B) :
    (m ⊴ₗ ((Opposite.op m) ⊴ₗ f)) ≫ LinearActegory.msgPass m B =
      LinearActegory.msgPass m A ≫ f :=
  LinearActegory.msgPass_naturality m f

/-!
## Concrete Non-Degenerate Linear Actegory from a Boolean Algebra

Any Boolean algebra `B` induces a thin linearly distributive category `BoolAlgObj B` with
tensor `⊓` (unit `⊤`), par `⊔` (unit `⊥`), covariant action `m ⊙ x = m ⊓ x`, and contravariant
action `m ⊘ x = mᶜ ⊔ x` (Heyting/Boolean implication `m ⇨ x`). Whenever `B` is nontrivial (such
as `Finset (Fin 2)`), `⊗ ≠ ⅋`, the covariant and contravariant actions differ, and the linear
distributors `distL` and `distR` are provably non-isomorphisms, realizing the non-isomorphism
remark in `arXiv:2605.09491` §1 (line 194).
-/

/-- Objects of the thin category associated to a Boolean algebra `B`. -/
@[ext]
structure BoolAlgObj (B : Type u) where
  /-- The underlying element of the Boolean algebra. -/
  val : B
deriving DecidableEq

/-- Preorder on `BoolAlgObj B` inherited from `B`. -/
instance instPreorderBoolAlgObj {B : Type u} [Preorder B] : Preorder (BoolAlgObj B) where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans

/-- Partial order on `BoolAlgObj B` inherited from `B`. -/
instance instPartialOrderBoolAlgObj {B : Type u} [PartialOrder B] :
    PartialOrder (BoolAlgObj B) where
  le_antisymm _ _ h₁ h₂ := BoolAlgObj.ext (le_antisymm h₁ h₂)

/-- Thin category structure on `BoolAlgObj B` for any Boolean algebra `B`. -/
instance instSmallCategoryBoolAlgObj {B : Type u} [Preorder B] :
    SmallCategory (BoolAlgObj B) :=
  Preorder.smallCategory (BoolAlgObj B)

/-- Extract the underlying inequality from a morphism in `BoolAlgObj B`. -/
theorem boolAlgObj_le_of_hom {B : Type u} [Preorder B] {x y : BoolAlgObj B} (f : x ⟶ y) :
    x.val ≤ y.val :=
  f.down.down

/-- Construct a morphism in `BoolAlgObj B` from an inequality in `B`. -/
@[expose]
def boolAlgObjHomOfLe {B : Type u} [Preorder B] {x y : BoolAlgObj B} (h : x.val ≤ y.val) :
    x ⟶ y :=
  homOfLE h

/-- Tensor monoidal structure `(⊓, ⊤)` on `BoolAlgObj B`. -/
instance instMonoidalCategoryBoolAlgObj {B : Type u} [BooleanAlgebra B] :
    MonoidalCategory (BoolAlgObj B) where
  tensorObj x y := ⟨x.val ⊓ y.val⟩
  whiskerLeft x _ _ f := homOfLE (inf_le_inf_left x.val f.down.down)
  whiskerRight f y := homOfLE (inf_le_inf_right y.val f.down.down)
  tensorHom f g := homOfLE (inf_le_inf f.down.down g.down.down)
  tensorUnit := ⟨⊤⟩
  associator x y z :=
    { hom := homOfLE (by simp [inf_assoc])
      inv := homOfLE (by simp [inf_assoc]) }
  leftUnitor x :=
    { hom := homOfLE (by simp)
      inv := homOfLE (by simp) }
  rightUnitor x :=
    { hom := homOfLE (by simp)
      inv := homOfLE (by simp) }
  tensorHom_def _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Linearly distributive category structure on `BoolAlgObj B` with tensor `(⊓, ⊤)` and par
`(⊔, ⊥)`. -/
instance instLinearlyDistributiveCategoryBoolAlgObj {B : Type u} [BooleanAlgebra B] :
    LinearlyDistributiveCategory (BoolAlgObj B) where
  parObj x y := ⟨x.val ⊔ y.val⟩
  parUnit := ⟨⊥⟩
  parWhiskerLeft x _ _ f := homOfLE (sup_le_sup_left f.down.down x.val)
  parWhiskerRight f y := homOfLE (sup_le_sup_right f.down.down y.val)
  parHom f g := homOfLE (sup_le_sup f.down.down g.down.down)
  parAssoc x y z :=
    { hom := homOfLE (by simp [sup_assoc])
      inv := homOfLE (by simp [sup_assoc]) }
  parLeftUnitor x :=
    { hom := homOfLE (by simp)
      inv := homOfLE (by simp) }
  parRightUnitor x :=
    { hom := homOfLE (by simp)
      inv := homOfLE (by simp) }
  distL x y z := homOfLE (by
    change x.val ⊓ (y.val ⊔ z.val) ≤ (x.val ⊓ y.val) ⊔ z.val
    rw [inf_sup_left]
    exact sup_le_sup_left inf_le_right _)
  distR x y z := homOfLE (by
    change (x.val ⊔ y.val) ⊓ z.val ≤ x.val ⊔ (y.val ⊓ z.val)
    rw [inf_sup_right]
    exact sup_le_sup_right inf_le_left _)
  parHom_def _ _ := Subsingleton.elim _ _
  parWhiskerLeft_id _ _ := Subsingleton.elim _ _
  parWhiskerRight_id _ _ := Subsingleton.elim _ _
  parHom_comp _ _ _ _ := Subsingleton.elim _ _
  parAssoc_naturality _ _ _ := Subsingleton.elim _ _
  parLeftUnitor_naturality _ := Subsingleton.elim _ _
  parRightUnitor_naturality _ := Subsingleton.elim _ _
  par_pentagon _ _ _ _ := Subsingleton.elim _ _
  par_triangle _ _ := Subsingleton.elim _ _
  distL_naturality _ _ _ := Subsingleton.elim _ _
  distR_naturality _ _ _ := Subsingleton.elim _ _
  distL_tensorUnit _ _ := Subsingleton.elim _ _
  distR_tensorUnit _ _ := Subsingleton.elim _ _
  distL_parUnit _ _ := Subsingleton.elim _ _
  distR_parUnit _ _ := Subsingleton.elim _ _
  distL_assoc _ _ _ _ := Subsingleton.elim _ _
  distR_assoc _ _ _ _ := Subsingleton.elim _ _
  distL_parAssoc _ _ _ _ := Subsingleton.elim _ _
  distR_parAssoc _ _ _ _ := Subsingleton.elim _ _
  distL_distR_compat _ _ _ _ := Subsingleton.elim _ _

/-- Contravariant monoidal action `m ⊘ x = mᶜ ⊔ x` of `(BoolAlgObj B)ᵒᵖ` on `BoolAlgObj B`. -/
instance instMonoidalLeftActionOpBoolAlgObj {B : Type u} [BooleanAlgebra B] :
    MonoidalLeftAction (BoolAlgObj B)ᵒᵖ (BoolAlgObj B) where
  actionObj m x := ⟨m.unop.valᶜ ⊔ x.val⟩
  actionHomLeft {m₁ m₂} f x := homOfLE (by
    change m₁.unop.valᶜ ⊔ x.val ≤ m₂.unop.valᶜ ⊔ x.val
    exact sup_le_sup_right (compl_le_compl f.unop.down.down) x.val)
  actionHomRight m _ _ g := homOfLE (sup_le_sup_left g.down.down m.unop.valᶜ)
  actionHom f g := homOfLE (sup_le_sup (compl_le_compl f.unop.down.down) g.down.down)
  actionAssocIso m₁ m₂ x :=
    { hom := homOfLE (by
        change (m₁.unop.val ⊓ m₂.unop.val)ᶜ ⊔ x.val ≤ m₁.unop.valᶜ ⊔ (m₂.unop.valᶜ ⊔ x.val)
        rw [compl_inf, sup_assoc])
      inv := homOfLE (by
        change m₁.unop.valᶜ ⊔ (m₂.unop.valᶜ ⊔ x.val) ≤ (m₁.unop.val ⊓ m₂.unop.val)ᶜ ⊔ x.val
        rw [compl_inf, sup_assoc]) }
  actionUnitIso x :=
    { hom := homOfLE (by
        change (⊤ : B)ᶜ ⊔ x.val ≤ x.val
        simp)
      inv := homOfLE (by
        change x.val ≤ (⊤ : B)ᶜ ⊔ x.val
        simp) }
  actionHom_def := by intros; exact Subsingleton.elim _ _
  actionHomRight_id := by intros; exact Subsingleton.elim _ _
  id_actionHomLeft := by intros; exact Subsingleton.elim _ _
  actionHom_comp := by intros; exact Subsingleton.elim _ _
  actionAssocIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  actionUnitIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  whiskerLeft_actionHomLeft := by intros; exact Subsingleton.elim _ _
  whiskerRight_actionHomLeft := by intros; exact Subsingleton.elim _ _
  associator_actionHom := by intros; exact Subsingleton.elim _ _
  leftUnitor_actionHom := by intros; exact Subsingleton.elim _ _
  rightUnitor_actionHom := by intros; exact Subsingleton.elim _ _

/-- Linear actegory structure on `BoolAlgObj B` for any Boolean algebra `B`, with covariant action
`Put` given by `m ⊓ x` and contravariant action `Get` given by `mᶜ ⊔ x`. -/
instance instLinearActegoryBoolAlgObj {B : Type u} [BooleanAlgebra B] :
    LinearActegory (BoolAlgObj B) (BoolAlgObj B) where
  covDistL m x y := homOfLE (by
    change m.val ⊓ (x.val ⊔ y.val) ≤ (m.val ⊓ x.val) ⊔ y.val
    rw [inf_sup_left]
    exact sup_le_sup_left inf_le_right _)
  covDistR m x y := homOfLE (by
    change m.val ⊓ (x.val ⊔ y.val) ≤ x.val ⊔ (m.val ⊓ y.val)
    rw [inf_sup_left]
    exact sup_le_sup_right inf_le_right _)
  contraDistL m x y := homOfLE (by
    change (m.valᶜ ⊔ x.val) ⊓ y.val ≤ m.valᶜ ⊔ (x.val ⊓ y.val)
    rw [inf_sup_right]
    exact sup_le_sup_right inf_le_left _)
  contraDistR m x y := homOfLE (by
    change x.val ⊓ (m.valᶜ ⊔ y.val) ≤ m.valᶜ ⊔ (x.val ⊓ y.val)
    rw [inf_sup_left]
    exact sup_le_sup_right inf_le_right _)
  msgPass m x := homOfLE (by
    change m.val ⊓ (m.valᶜ ⊔ x.val) ≤ x.val
    rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
    exact inf_le_right)
  msgCoPass m x := homOfLE (by
    change x.val ≤ m.valᶜ ⊔ (m.val ⊓ x.val)
    rw [sup_inf_left, compl_sup_eq_top, top_inf_eq]
    exact le_sup_right)
  covDistL_naturality := by intros; exact Subsingleton.elim _ _
  contraDistL_naturality := by intros; exact Subsingleton.elim _ _
  msgPass_naturality := by intros; exact Subsingleton.elim _ _
  msgCoPass_naturality := by intros; exact Subsingleton.elim _ _
  msg_triangle_left := by intros; exact Subsingleton.elim _ _
  msg_triangle_right := by intros; exact Subsingleton.elim _ _

/-- De Morgan duality for the `BoolAlgObj B` linear actegory: negating `Put(m | x)` yields
`Get(m | xᶜ)`. -/
theorem boolAlgObj_compl_put {B : Type u} [BooleanAlgebra B] (m x : BoolAlgObj B) :
    (⟨(m ⊙ₗ x).valᶜ⟩ : BoolAlgObj B) = (Opposite.op m) ⊙ₗ (⟨x.valᶜ⟩ : BoolAlgObj B) := by
  ext
  change (m.val ⊓ x.val)ᶜ = m.valᶜ ⊔ x.valᶜ
  exact compl_inf

/-- De Morgan duality for `BoolAlgObj B`: negating `Get(m | x)` yields `Put(m | xᶜ)`. -/
theorem boolAlgObj_compl_get {B : Type u} [BooleanAlgebra B] (m x : BoolAlgObj B) :
    (⟨((Opposite.op m) ⊙ₗ x).valᶜ⟩ : BoolAlgObj B) = m ⊙ₗ (⟨x.valᶜ⟩ : BoolAlgObj B) := by
  ext
  change (m.valᶜ ⊔ x.val)ᶜ = m.val ⊓ x.valᶜ
  rw [compl_sup, compl_compl]

/-- Non-degeneracy witness on the 4-element Boolean algebra `Finset (Fin 2)`: the left linear
distributor `distL` is strictly NOT an isomorphism (`arXiv:2605.09491` §1, line 194). -/
theorem boolAlg_distL_not_isIso :
    ¬ IsIso (LinearlyDistributiveCategory.distL
      (X := BoolAlgObj (Finset (Fin 2))) ⟨∅⟩ ⟨∅⟩ ⟨{0}⟩) := by
  intro hIso
  have hinv := boolAlgObj_le_of_hom (inv (LinearlyDistributiveCategory.distL
    (X := BoolAlgObj (Finset (Fin 2))) ⟨∅⟩ ⟨∅⟩ ⟨{0}⟩))
  have h0 : (0 : Fin 2) ∈ ((∅ ⊓ ∅) ⊔ ({0} : Finset (Fin 2))) := by simp
  have h1 : (0 : Fin 2) ∈ (∅ ⊓ (∅ ⊔ ({0} : Finset (Fin 2)))) := hinv h0
  simp at h1

/-- Non-degeneracy witness on `Finset (Fin 2)`: the right linear distributor `distR` is strictly
NOT an isomorphism. -/
theorem boolAlg_distR_not_isIso :
    ¬ IsIso (LinearlyDistributiveCategory.distR
      (X := BoolAlgObj (Finset (Fin 2))) ⟨{0}⟩ ⟨∅⟩ ⟨∅⟩) := by
  intro hIso
  have hinv := boolAlgObj_le_of_hom (inv (LinearlyDistributiveCategory.distR
    (X := BoolAlgObj (Finset (Fin 2))) ⟨{0}⟩ ⟨∅⟩ ⟨∅⟩))
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) ⊔ (∅ ⊓ ∅) := by simp
  have h1 : (0 : Fin 2) ∈ (({0} ⊔ ∅) ⊓ (∅ : Finset (Fin 2))) := hinv h0
  simp at h1

/-- Non-degeneracy witness on `Finset (Fin 2)`: tensor `⊗` and par `⅋` are genuinely distinct. -/
theorem boolAlg_tensor_ne_par :
    (⟨{0}⟩ : BoolAlgObj (Finset (Fin 2))) ⊗ ⟨{1}⟩ ≠
      ParMonoidalStruct.parObj (⟨{0}⟩ : BoolAlgObj (Finset (Fin 2))) ⟨{1}⟩ := by
  intro h
  have hval : ({0} : Finset (Fin 2)) ⊓ {1} = {0} ⊔ {1} := congrArg BoolAlgObj.val h
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) ⊓ {1} := by
    rw [hval]
    simp
  simp at h0

/-- Non-degeneracy witness on `Finset (Fin 2)`: the covariant action (`Put`) and contravariant
action (`Get`) are genuinely distinct. -/
theorem boolAlg_put_ne_get :
    ((⟨{0}⟩ : BoolAlgObj (Finset (Fin 2))) ⊙ₗ (⟨∅⟩ : BoolAlgObj (Finset (Fin 2)))) ≠
      ((Opposite.op (⟨{0}⟩ : BoolAlgObj (Finset (Fin 2)))) ⊙ₗ
        (⟨∅⟩ : BoolAlgObj (Finset (Fin 2)))) := by
  intro h
  have hval : ({0} : Finset (Fin 2)) ⊓ ∅ = ({0} : Finset (Fin 2))ᶜ ⊔ ∅ :=
    congrArg BoolAlgObj.val h
  have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) ⊓ ∅ := by
    rw [hval]
    simp
  simp at h1

end Papers.arxiv_2605_09491
